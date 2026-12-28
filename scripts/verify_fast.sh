#!/usr/bin/env bash
set -euo pipefail

REPO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$REPO_ROOT"

echo "=== [1/4] Scanning .lean sources for forbidden tokens & Spec/Challenge parity ==="
python3 - <<'PY'
import pathlib, re, sys

root = pathlib.Path(".").resolve()
forbidden = [
    ("sorry", r"\bsorry\b"),
    ("axiom", r"\baxiom\b"),
    ("native_decide", r"\bnative_decide\b"),
    ("bv_decide", r"\bbv_decide\b"),
    ("ofReduceBool", r"\bofReduceBool\b"),
    ("trustCompiler", r"\btrustCompiler\b"),
]

def strip_comments(text: str) -> str:
    no_block = re.sub(r"/-[\s\S]*?-/", "", text)
    return "\n".join(re.sub(r"--.*$", "", ln) for ln in no_block.splitlines())

lean_files = [
    p for p in root.rglob("*.lean")
    if ".lake" not in p.parts and p.name not in ("Challenge.lean", "AxiomCheck.lean")
]
violations = []
for p in lean_files:
    code = strip_comments(p.read_text(encoding="utf-8"))
    for name, pat in forbidden:
        if re.search(pat, code):
            violations.append(f"{p} (matched {name})")

if violations:
    print("ERROR: Forbidden tokens found:", *violations, sep="\n  - ", file=sys.stderr)
    sys.exit(1)
print(f"OK: 0 sorry, 0 axiom, 0 native_decide/ofReduceBool across {len(lean_files)} proof modules.")

chal_raw = (root / "Challenge.lean").read_text(encoding="utf-8").replace("\r\n", "\n")
spec_raw = (root / "Spec.lean").read_text(encoding="utf-8").replace("\r\n", "\n")
if re.search(r"(?m)^\s*(public\s+)?import\b", strip_comments(chal_raw)):
    print("ERROR: Challenge.lean must have zero imports!", file=sys.stderr)
    sys.exit(1)

pat = re.compile(r"(?ms)^namespace Spec\b.*?^end Spec\b")
m_spec, m_chal = pat.search(spec_raw), pat.search(chal_raw)
if not m_spec or not m_chal or m_spec.group(0) != m_chal.group(0):
    print("ERROR: 'namespace Spec ... end Spec' mismatch between Spec.lean and Challenge.lean!", file=sys.stderr)
    sys.exit(1)
print("OK: Challenge.lean has zero imports and byte-for-byte Spec parity.")
PY

echo "=== [2/4] Building all targets sequentially (low-RAM throttled) ==="
bash "$REPO_ROOT/scripts/build_safe.sh" Spec Challenge KernelKit Solution SanityChecks

echo "=== [3/4] Auditing transitive kernel axiom footprint ==="
AXIOM_OUT="$(lake env lean "$REPO_ROOT/scripts/AxiomCheck.lean" 2>&1)"
echo "$AXIOM_OUT"

python3 - "$AXIOM_OUT" <<'PY'
import re, sys

out = sys.argv[1]
if re.search(r"sorryAx|ofReduceBool|trustCompiler", out):
    print("ERROR: Non-standard or unverified kernel axioms detected!", file=sys.stderr)
    sys.exit(1)
permitted = {"propext", "Classical.choice", "Quot.sound"}
matches = re.findall(r"depends on axioms: \[([^\]]*)\]", out)
if not matches:
    print("ERROR: Could not parse '#print axioms' output.", file=sys.stderr)
    sys.exit(1)
for grp in matches:
    for ax in [x.strip() for x in grp.split(",") if x.strip()]:
        if ax not in permitted:
            print(f"ERROR: Unpermitted axiom '{ax}' detected!", file=sys.stderr)
            sys.exit(1)
print("=== [4/4] ALL CHECKS PASSED: Zero sorry, zero native_decide, standard axioms only. ===")
PY
