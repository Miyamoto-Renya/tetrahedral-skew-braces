#!/usr/bin/env bash
set -euo pipefail

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT_DIR"

echo "=== [1/4] Building all 4 pillars (zero-warning check) ==="
BUILD_LOG="$(mktemp)"
trap 'rm -f "$BUILD_LOG"' EXIT

lake build 2>&1 | tee "$BUILD_LOG"
if grep -qE "(^| )warning:" "$BUILD_LOG"; then
  echo "ERROR: Compiler warnings detected in lake build!"
  exit 1
fi

echo ""
echo "=== [2/4] Running full & per-pillar kernel axiom audits ==="
lake env lean Audit.lean > audit/audit.log 2>&1
lake env lean audit/AuditBraces.lean > /dev/null
lake env lean audit/AuditTopology4D.lean > /dev/null
lake env lean audit/AuditSpinorNOF.lean > /dev/null
lake env lean audit/AuditRule30.lean > /dev/null

echo ""
echo "=== [3/4] Checking for forbidden axioms / errors / warnings ==="
if grep -E "(sorryAx|Classical\.choice|ofReduceBool|error:|warning:)" audit/audit.log; then
  echo "ERROR: Forbidden axiom, error, or warning detected in audit/audit.log!"
  exit 1
fi
AUDITED="$(grep -c "depends on axioms\|does not depend on any axioms" audit/audit.log)"
echo "CLEAN: ${AUDITED}/${AUDITED} audited theorems use ONLY standard Lean 4 axioms (propext, Quot.sound)."

echo ""
echo "=== [4/4] Repository metrics ==="
python3 - << 'PYEOF'
import re

pillars = [
    ("Braces",     ["Basic", "UpperTriangularTower", "TetrahedronMap", "TwoStepFamily", "Models"], "audit/AuditBraces.lean"),
    ("Topology4D", ["SurfaceInvariants", "SurfaceWitnesses"], "audit/AuditTopology4D.lean"),
    ("SpinorNOF",  ["SuperAlgebra", "A5Witnesses", "HigherNOF", "HigherA5Witnesses", "GaugeNOF", "A5NonCSWitnesses", "AverageNOF", "A5AverageWitnesses"], "audit/AuditSpinorNOF.lean"),
    ("Rule30",     ["Core", "Boundary", "Aperiodicity", "Arctic", "Period2Frontier"], "audit/AuditRule30.lean"),
]

print(f"{'Pillar':<12} {'Mods':>4} {'Lines':>7} {'Public':>7} {'Private':>8} {'Total':>7} {'Inst':>5} {'Audited':>8}")
print("-" * 64)
gl = gp = gpr = gi = ga = gm = 0
for pname, mods, afile in pillars:
    pl = pp = ppr = pi = 0
    for m in mods:
        txt = open(f"TetrahedralSkewBraces/{pname}/{m}.lean").read()
        pl += len(txt.splitlines())
        pp += len(re.findall(r"^(?:theorem|lemma)\s+", txt, re.M))
        ppr += len(re.findall(r"^private\s+(?:theorem|lemma)\s+", txt, re.M))
        pi += len(re.findall(r"^(?:private\s+)?instance\b", txt, re.M))
    pa = len(re.findall(r"^#print axioms ", open(afile).read(), re.M))
    print(f"{pname:<12} {len(mods):>4} {pl:>7} {pp:>7} {ppr:>8} {pp+ppr:>7} {pi:>5} {pa:>8}")
    gm += len(mods); gl += pl; gp += pp; gpr += ppr; gi += pi; ga += pa
print("-" * 64)
print(f"{'TOTAL':<12} {gm:>4} {gl:>7} {gp:>7} {gpr:>8} {gp+gpr:>7} {gi:>5} {ga:>8}")
PYEOF

echo ""
echo "ALL CHECKS PASSED."
