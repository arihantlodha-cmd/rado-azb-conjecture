#!/bin/sh
cd "$HOME/open-problem-hunt/radolean" || exit 1
start=$(wc -l < certify.log)
while pgrep -f "[q]ueue6.sh" >/dev/null; do
  if tail -n +"$start" certify.log | grep -qE "FAILED|NOT UNSAT|stop:"; then break; fi
  sleep 60
done
date; tail -n +"$start" certify.log | grep -E "FAILED|NOT UNSAT|stop:|queue6" | tail -12
