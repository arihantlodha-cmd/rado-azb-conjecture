#!/bin/sh
cd "$HOME/open-problem-hunt/rado/struct" || exit 1
nice -n 15 python3 wlsweep.py A > wlsweepA.log 2>&1
nice -n 15 python3 wlsweep.py B > wlsweepB.log 2>&1
echo done >> wlsweepB.log
