#!/usr/bin/env bash
# Run after lake build. Pass every audited result and its dependencies to Nanoda.
set -euo pipefail
cd "$(dirname "$0")/.."
mapfile -t roots < <(awk '/^#print axioms / { print "Vohra." $3 }' Audit.lean)
echo "Checking ${#roots[@]} named results and their dependencies with Nanoda."
lake env leanexport Vohra -- "${roots[@]}" |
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
)
