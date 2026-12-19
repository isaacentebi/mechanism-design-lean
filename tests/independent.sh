#!/usr/bin/env bash
# Run after lake build. Check every theorem and its dependencies with Nanoda.
set -euo pipefail
cd "$(dirname "$0")/.."
# Free Lean's imported environment before starting the independent checker.
dump=$(mktemp)
trap 'rm -f "$dump"' EXIT
lake env lean --run tests/Export.lean > "$dump"
"$(lean --print-prefix)/bin/nanoda_bin" <(cat <<'JSON'
{
  "use_stdin": true,
  "num_threads": 4,
  "stack_size_bytes": 134217728,
  "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
  "unpermitted_axiom_hard_error": true,
  "nat_extension": true,
  "string_extension": true,
  "pp_to_stdout": true,
  "print_success_message": true
}
JSON
) < "$dump"
