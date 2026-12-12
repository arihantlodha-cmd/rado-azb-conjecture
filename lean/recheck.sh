#!/bin/sh
# Re-check Lean certificates one pair at a time: gunzip the LRAT, run Lean on the module, delete the plain copy.
# Usage: ./recheck.sh            (all pairs with a .lrat.gz)
#        ./recheck.sh 37 4       (one pair)
cd "$(dirname "$0")" || exit 1
check() {
  a=$1; b=$2; gz="certs/r_${a}_${b}.lrat.gz"; mod="Radolean/Certs/R_${a}_${b}.lean"
  [ -f "$gz" ] || { echo "a=$a b=$b: no certificate"; return; }
  gunzip -kf "$gz"
  if nice -n 10 lake env lean "$mod" >/dev/null 2>&1; then echo "a=$a b=$b: OK"; else echo "a=$a b=$b: FAILED"; fi
  rm -f "certs/r_${a}_${b}.lrat"
}
if [ $# -eq 2 ]; then check "$1" "$2"; exit; fi
for gz in certs/r_*_*.lrat.gz; do
  ab=${gz#certs/r_}; ab=${ab%.lrat.gz}; check "${ab%_*}" "${ab#*_}"
done
