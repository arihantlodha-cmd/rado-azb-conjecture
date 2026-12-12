#!/bin/sh
# Lean-certify Conjecture 1.1 for a = 65..72, one a at a time; gzip LRATs after each a; stop if free disk < 6 GB.
cd "$HOME/open-problem-hunt/radolean" || exit 1
for a in 65 66 67 68 69 70 71 72; do
  free=$(df -g "$HOME" | awk 'NR==2{print $4}')
  if [ "$free" -lt 6 ]; then echo "stop: disk ${free}G before a=$a" >> certify.log; exit 0; fi
  nice -n 15 python3 certify.py $a $a
  sh compress_certs.sh
  echo "queue7: a=$a done $(date '+%H:%M')" >> certify.log
done
echo "queue7: finished" >> certify.log
