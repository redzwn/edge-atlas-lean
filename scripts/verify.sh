#!/usr/bin/env bash
# Full local verification. Run with --quick to skip replays and independent checking.
# Adapted from the redzwn/bang-lean verification workflow, with new Atlas
# targets, per-module replays, pin checks and isolated checker probes.
set -euo pipefail
cd "$(dirname "$0")/.."
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
fail() { echo "FAILED $*" >&2; exit 1; }
case "${1:-}" in ""|--quick) ;; *) fail "usage: scripts/verify.sh [--quick]" ;; esac

lake env lean --version
pin=$(sed -n 's/^rev = "\(.*\)"/\1/p' lakefile.toml)
echo "Pinned Mathlib $pin"
lake build Atlas 2>&1 | tee "$tmp/log"
grep -Eq 'warning:|error:' "$tmp/log" && fail "build diagnostics"
[[ $(git -C .lake/packages/mathlib rev-parse HEAD) == "$pin" ]] || fail "Mathlib revision"
git -C .lake/packages/mathlib diff --quiet HEAD -- || fail "tracked Mathlib source changes"
echo "Mathlib HEAD and tracked files match the pin"
if grep -nE '\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|sorryAx|extern|run_tac)\b' Atlas.lean Atlas/*.lean; then
  fail "unexpected source token"
fi
echo 'Source scan passed'
# Avoid repeated Lake startup for the individual replays.
export PATH="$(lake env printenv PATH)"
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
lean scripts/Audit.lean
lean scripts/Statements.lean > "$tmp/current"
diff -u scripts/statements.expected "$tmp/current"
sed -n 's/^#check @//p' scripts/Statements.lean | diff -u scripts/targets.txt -
echo "Matched $(grep -c '^#check' scripts/Statements.lean) theorem statements and $(grep -c '^#print' scripts/Statements.lean) definitions"
if [[ ${1:-} == --quick ]]; then echo "Quick checks passed"; exit 0; fi
echo 'Replaying project modules one at a time'
# The barrel has no declarations. Giving leanchecker the prefix Atlas
# would launch all submodules in parallel on a memory-limited machine.
if grep -Ev "^(module$|public import Atlas\.[A-Za-z]+$|$)" Atlas.lean; then fail "unexpected barrel content"; fi
for f in Atlas/*.lean; do
  m=${f%.lean}
  leanchecker -v "${m//\//.}"
done

check_export() {
  local name=$1 module=$2
  shift 2
  leanexport "$module" -- "$@" > "$tmp/$name.export" || return 2
  [[ -s "$tmp/$name.export" ]] || return 3
  printf '{"export_file_path":"%s","permitted_axioms":["propext","Classical.choice","Quot.sound"],"unpermitted_axiom_hard_error":true,"nat_extension":true,"string_extension":true,"print_success_message":true,"pp_to_stdout":true,"print_axioms":true,"num_threads":3}\n' "$tmp/$name.export" > "$tmp/$name.json"
  nanoda_bin "$tmp/$name.json"
}
mapfile -t targets < scripts/targets.txt
echo "nanoda independent type check of ${#targets[@]} targets with dependencies"
check_export main Atlas "${targets[@]}" 2>&1 | tee "$tmp/nanoda"
grep -Eq 'Checked [1-9][0-9]* declarations with no errors' "$tmp/nanoda" || fail nanoda

# Compile probes in an isolated temporary directory. Rejection must be for
# the requested reason. An invocation failure alone is not evidence.
probe() (
  cd "$tmp"
  export LEAN_PATH="$tmp:$LEAN_PATH"
  cat > "Probe$1.lean"
  lean "Probe$1.lean" -o "Probe$1.olean" > "$1.compile" 2>&1
  if check_export "$1" "Probe$1" bad > "$1.out" 2>&1; then fail "accepted $1"; fi
  grep -qi 'unpermitted axiom' "$1.out" || { cat "$1.out"; fail "wrong failure for $1"; }
  echo "Rejected $1 probe"
)
probe Hole <<'X'
theorem bad : 1+1 = 3 := by sorry
X
probe ExtraAxiom <<'X'
axiom fabricated : False
theorem bad : 1+1 = 3 := fabricated.elim
X
probe Native <<'X'
theorem bad : 2^10 = 1024 := by native_decide
X
sed 's/^#check @Atlas.klain$/#check @Atlas.klain_iff/' scripts/Statements.lean > "$tmp/Swap.lean"
lean "$tmp/Swap.lean" > "$tmp/swap"
if cmp -s scripts/statements.expected "$tmp/swap"; then fail "accepted a statement swap"; fi
echo 'Rejected statement swap'
sha256sum Atlas.lean Atlas/*.lean lean-toolchain lakefile.toml lake-manifest.json scripts/{Audit.lean,Statements.lean,targets.txt,statements.expected,verify.sh}
echo 'All checks passed'
