#!/bin/sh
# Lean-certify a=51..55 one value at a time, compressing after each; stop if disk gets low.
cd "$HOME/open-problem-hunt/radolean"
for a in 51 52 53 54 55; do
  avail=$(df -g "$HOME" | tail -1 | awk '{print $4}')
  if [ "$avail" -lt 6 ]; then echo "stopping at a=$a: only ${avail}G free" >> certify.log; break; fi
  nice -n 10 python3 certify.py $a $a
  ./compress_certs.sh
done
