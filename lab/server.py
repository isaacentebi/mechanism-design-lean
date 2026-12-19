"""HTTP interface for the Lean checker and a local Ollama process."""

import json
import mimetypes
import os
import traceback
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from urllib.parse import urlsplit

from .grade import CHECKER, grade, panel
from .market import ROOT
from .models import DEFAULT, available, trial
from .reading import EXAMPLES, ai_reading, reading

STATIC = Path(__file__).parent / "static"


def respond(path, data):
    if path == "/api/panel":
        return panel(data)
    if path == "/api/read":
        return (
            ai_reading(data["text"], data.get("model", DEFAULT)) if data.get("ai") else reading(data["text"])
        )
    if path == "/api/grade":
        return grade(data["spec"], data.get("repaired", False), data.get("error"))
    if path == "/api/test":
        # Recompute the decision. Trials cannot supply their own labels or verdicts.
        result = grade(data["spec"], data.get("repaired", False))
        if result["id"] != data["id"]:
            raise ValueError("This result has changed. Check the rules again before running a trial.")
        return trial(
            result, int(data["case"]), int(data["seed"]), data["model"], data.get("briefing", "menu")
        )
    raise ValueError("Unknown operation.")


class Handler(BaseHTTPRequestHandler):
    def send(self, code, body, mime="application/json"):
        if mime == "application/json":
            body = json.dumps(body, ensure_ascii=False).encode()
        self.send_response(code)
        self.send_header("Content-Type", mime + "; charset=utf-8")
        self.send_header("Content-Length", str(len(body)))
        self.send_header("Cache-Control", "no-cache")
        self.end_headers()
        try:
            self.wfile.write(body)
        except (BrokenPipeError, ConnectionResetError):
            pass

    def do_GET(self):
        path = urlsplit(self.path).path
        if path == "/api/examples":
            return self.send(200, EXAMPLES)
        if path == "/api/status":
            try:
                models = available()
            except RuntimeError:
                models = {}
            return self.send(200, dict(lean=CHECKER.exists(), models=models, default=DEFAULT))
        if path == "/api/study":
            rows = []
            for name in ("decisions", "rules"):
                source = ROOT / "trials" / (name + ".jsonl")
                if source.exists():
                    rows.extend(
                        {"briefing": "menu", **json.loads(x)} for x in source.read_text().splitlines()
                    )
            return self.send(200, rows)
        filename = "index.html" if path == "/" else path[1:]
        if filename in {p.name for p in STATIC.iterdir() if p.is_file()}:
            p = STATIC / filename
            return self.send(
                200, p.read_bytes(), mimetypes.guess_type(p.name)[0] or "application/octet-stream"
            )
        return self.send(404, dict(error="Page not found."))

    def do_POST(self):
        try:
            body = json.loads(self.rfile.read(int(self.headers.get("Content-Length", "0"))))
            result = respond(urlsplit(self.path).path, body)
        except (ValueError, TypeError, KeyError, AttributeError, IndexError) as err:
            return self.send(400, dict(error=str(err)))
        except RuntimeError as err:
            return self.send(502, dict(error=str(err)))
        except Exception:
            traceback.print_exc()
            return self.send(500, dict(error="This run could not finish. No grade was issued."))
        return self.send(200, result)


def main():
    address = ("127.0.0.1", int(os.getenv("VOHRA_PORT", "8796")))
    if not CHECKER.exists():
        raise SystemExit("Run lake build checkIC first.")
    with ThreadingHTTPServer(address, Handler) as server:
        server.serve_forever()
