#!/bin/sh
# gzip the LRAT of every pair already VERIFIED by Lean (marker certs/r_a_b.ok); restore with gunzip -k to re-check.
cd "$HOME/open-problem-hunt/radolean/certs" || exit 1
for ok in r_*.ok; do
  base=${ok%.ok}
  [ -f "$base.lrat" ] && nice -n 15 gzip -6 "$base.lrat"
done
