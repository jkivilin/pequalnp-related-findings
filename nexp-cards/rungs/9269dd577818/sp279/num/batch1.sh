#!/bin/bash
# Project 279: batch of isotropic searches (run under fate). Output: num/batch1.out
cd /home/jussi/sources/pequalnp/side-project279_workdir
{
timeout 1200 python3 -I num/fast.py trace 3 4 120 | tail -1
timeout 2400 python3 -I num/fast.py diag 4 4 9 | tail -1
timeout 2400 python3 -I num/fast.py trace 4 4 6 | tail -1
timeout 2400 python3 -I num/fast.py trace 3 5 6 | tail -1
timeout 2400 python3 -I num/fast.py mix 4 4 6 | tail -1
timeout 2400 python3 -I num/fast.py mix 3 4 12 | tail -1
date +%H:%M
} > num/batch1.out 2>&1
