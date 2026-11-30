#!/usr/bin/env sh
set -eu

SCRIPT_DIR="$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)"
TOOLCHAIN_BIN="${ELAN_HOME:-$HOME/.elan}/toolchains/leanprover--lean4---v4.33.1/bin"
if [ -d "$TOOLCHAIN_BIN" ]; then
  PATH="$TOOLCHAIN_BIN:$PATH"
  export PATH
fi

cd "$SCRIPT_DIR"

echo "[buchholz-beeper-lean] Building BuchholzBeeper with --wfail..."
lake build --wfail

TMP_DIR="$(mktemp -d)"
cleanup() {
  rm -rf "$TMP_DIR"
}
trap cleanup EXIT

cat > "$TMP_DIR/ExtractTm.lean" <<'EOF'
import BuchholzBeeper.Main

def main (args : List String) : IO Unit := do
  match args with
  | [out59, out60] =>
    IO.FS.writeFile out59 BuchholzBeeper.pairedDetour59Tm
    IO.FS.writeFile out60 BuchholzBeeper.pairedContext60Tm
  | _ =>
    throw <| IO.userError "usage: ExtractTm <out59> <out60>"
EOF

OUT59="$TMP_DIR/paired-detour59.tm"
OUT60="$TMP_DIR/paired-context60.tm"

echo "[buchholz-beeper-lean] Extracting pairedDetour59Tm and pairedContext60Tm..."
lake env lean --run "$TMP_DIR/ExtractTm.lean" "$OUT59" "$OUT60"

EV59="$SCRIPT_DIR/../machines/paired-detour59.tm"
EV60="$SCRIPT_DIR/../machines/paired-context60.tm"

cmp -s "$OUT59" "$EV59"
cmp -s "$OUT60" "$EV60"

SHA59_EXPECTED="c274a6cd5ae85a1d5add844ab98acf5dd6b79ee1e44c4dccab78ea0790266a70"
SHA60_EXPECTED="a0c1405e664c33a69c35523a131d37a024bf312fc7663b5d1b1898013ef4e45b"

SHA59_ACTUAL="$(sha256sum "$OUT59" | awk '{print $1}')"
SHA60_ACTUAL="$(sha256sum "$OUT60" | awk '{print $1}')"

if [ "$SHA59_ACTUAL" != "$SHA59_EXPECTED" ]; then
  echo "ERROR: paired-detour59.tm SHA-256 mismatch: got $SHA59_ACTUAL expected $SHA59_EXPECTED" >&2
  exit 1
fi
if [ "$SHA60_ACTUAL" != "$SHA60_EXPECTED" ]; then
  echo "ERROR: paired-context60.tm SHA-256 mismatch: got $SHA60_ACTUAL expected $SHA60_EXPECTED" >&2
  exit 1
fi

echo "[buchholz-beeper-lean] Byte-identical & SHA-256 verified:"
echo "  paired-detour59.tm  ($SHA59_ACTUAL)"
echo "  paired-context60.tm ($SHA60_ACTUAL)"

cat > "$TMP_DIR/CheckAxioms.lean" <<'EOF'
import BuchholzBeeper.Main
#print axioms BuchholzBeeper.parse_pairedDetour59
#print axioms BuchholzBeeper.buchholz59_beeps_infinitely_often
#print axioms BuchholzBeeper.buchholz59_beeps_infinitely_many_times
#print axioms BuchholzBeeper.buchholz59_not_eventuallySilent
#print axioms BuchholzBeeper.buchholz59_not_finiteEventTimes
#print axioms BuchholzBeeper.buchholz59_pi11_cabi_independent_infinitely_often
#print axioms BuchholzBeeper.buchholz59_pi11_cabi_independent_infinitely_many_times
#print axioms BuchholzBeeper.buchholz59_pi11_cabi_independent_notEventuallySilent
#print axioms BuchholzBeeper.buchholz60_pi11_cabi_independent_infinitely_often
#print axioms BuchholzBeeper.pi11_cabi_sound
#print axioms BuchholzBeeper.pi11_cabi_consistent
EOF

AXIOM_OUT="$TMP_DIR/axioms.txt"
lake env lean "$TMP_DIR/CheckAxioms.lean" > "$AXIOM_OUT"
python3 - "$AXIOM_OUT" <<'PY'
import re
import sys

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
with open(sys.argv[1], "r", encoding="utf-8") as f:
    raw = f.read()
entries = re.findall(
    r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|(does not depend on any axioms))",
    raw,
)
assert len(entries) == 11, f"Expected 11 #print axioms entries, got {len(entries)}: {raw}"
for name, axs_str, no_ax in entries:
    if no_ax:
        continue
    axs = {a.strip() for a in axs_str.split(",") if a.strip()}
    bad = axs - ALLOWED
    assert not bad, f"Disallowed axiom(s) {bad} for {name}: {axs}"
print("[buchholz-beeper-lean] Kernel axioms verified: only [propext, Classical.choice, Quot.sound].")
PY
