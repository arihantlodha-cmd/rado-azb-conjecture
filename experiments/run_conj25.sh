#!/bin/sh
cd "$HOME/open-problem-hunt/rado"
nice -n 18 python3 conjcheck_m.py 25 30 > conjcheck_m_25.log 2>&1
