#!/usr/bin/env bash
# Rebuild the proofs, repeat the book examples and compare the saved results.
set -euo pipefail
cd "$(dirname "$0")/.."
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT

lake build
lake env lean Audit.lean > "$d/axioms.txt"
tail -1 "$d/axioms.txt"
run=.lake/build/bin/checkIC
"$run" > "$d/examples.txt"
# Do the text files give the same answers as the three built-in tables?
for example in 11 5 9; do
  "$run" "examples/$example.txt" > "$d/parsed-$example"
  awk -v n="$example" '/^Example / {show = $2 == n; next} show && NF' "$d/examples.txt" |
    diff -u - "$d/parsed-$example"
  rm "$d/parsed-$example"
done
"$run" examples/11.txt 1 0 0 > "$d/changed-prices.txt"
"$run" examples/4.2.12.txt > "$d/planes.txt"
"$run" examples/6.30.txt 0 9/64 41/128 > "$d/budget.txt"
"$run" examples/13.txt 0 1/4 3/2 > "$d/observed.txt"
"$run" examples/13.txt 0 1/4 5/4 > "$d/interim.txt"
for version in base shifted flat; do
  "$run" --profiles "examples/13-$version.txt" > "$d/13-$version.txt"
done
"$run" examples/5-six.txt > "$d/six.txt"
"$run" --profiles examples/5.4.6.txt > "$d/ascending.txt"
t="$d/vcg.in"
sed '/^rule /s/ 1$/ 0/' examples/5.4.6.txt >"$t"
"$run" --profiles "$t" > "$d/ascending-vcg.txt"
rm "$t"
python3 tests/checker.py >"$d/crosscheck.txt"
python3 tests/profiles.py >"$d/profiles.txt"
python3 -B tests/information.py >"$d/information.txt"
python3 -B tests/lines.py >"$d/lines.txt"
cat "$d/crosscheck.txt" "$d/profiles.txt"

diff -rq evidence "$d"
python3 -B tests/conditional.py
python3 -B -m unittest discover -s tests -p 'test_*.py'
echo "The audit and all checker results match the published evidence."
