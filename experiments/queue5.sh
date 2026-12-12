#!/bin/sh
# Lean-certify a=56..60 one value at a time, compressing after each; stop if disk gets low.
cd "$HOME/open-problem-hunt/radolean"
for a in 56 57 58 59 60; do
  avail=$(df -g "$HOME" | tail -1 | awk '{print $4}')
  if [ "$avail" -lt 6 ]; then echo "stopping at a=$a: only ${avail}G free" >> certify.log; break; fi
  nice -n 10 python3 certify.py $a $a
  ./compress_certs.sh
done
