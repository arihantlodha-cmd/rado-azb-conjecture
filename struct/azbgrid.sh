#!/bin/sh
cd "$HOME/open-problem-hunt/rado/struct" || exit 1
while pgrep -f "[w]lsweep.py" >/dev/null; do sleep 30; done
nice -n 15 python3 azbrange2.py 20,3,50 20,7,60 20,9,85 25,4,60 25,9,80 25,11,110 31,7,70 31,12,100 31,5,130 37,8,80 37,10,120 37,13,160 40,7,90 40,9,170 20,3,30 25,7,40 31,7,45 37,8,50 > azbgrid.log 2>&1
echo done >> azbgrid.log
