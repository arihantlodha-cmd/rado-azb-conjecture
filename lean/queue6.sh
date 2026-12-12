#!/bin/sh
# Lean-certify Conjecture 1.1 for a = 61..68, one a at a time; gzip LRATs after each a; stop if free disk < 6 GB.
cd "$HOME/open-problem-hunt/radolean" || exit 1
for a in 61 62 63 64 65 66 67 68; do
  free=$(df -g "$HOME" | awk 'NR==2{print $4}')
  if [ "$free" -lt 6 ]; then echo "stop: disk ${free}G before a=$a" >> certify.log; exit 0; fi
  nice -n 15 python3 certify.py $a $a
  sh compress_certs.sh
  echo "queue6: a=$a done $(date '+%H:%M')" >> certify.log
done
echo "queue6: finished" >> certify.log
