#!/usr/bin/env bash
# Read-only search over one or more local Mathlib checkouts.
set -euo pipefail
if (( $# == 0 )); then set -- .lake/packages/mathlib; fi
for directory in "$@"; do (
  cd "$directory"
  echo "Mathlib $(git rev-parse HEAD)"
  for query in 'Klain|Crelle|Yetter|bimedian|medial parallelogram|equifacial|disphenoid|reversible tetra|regge|tetrahedr|pseudoface' 'Heron.?quartic|hedronomet|Gerber|orthocentric (tetra|simplex)|congruent face pairs|tetrahedal|1906[.]12224|2112[.]14918|1903[.]04929|2204[.]08089'; do
    echo "$query"
    status=0
    rg --no-heading --no-ignore --sort path -ni "$query" Mathlib Archive Counterexamples docs || status=$?
    if (( status > 1 )); then exit "$status"; fi
    if (( status == 1 )); then echo 'No matches'; fi
  done
  echo 'Positive controls'
  rg -l -i 'Pythagoras|Heron' Mathlib/Geometry/Euclidean | sort | head -8
) done
