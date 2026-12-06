#!/bin/bash
# Regenerate the p in (300,500) instances into ../out/<p> (run from a scratch copy of this directory; mkdir ../out/<p> first).
# p = 317 was made by mk_v2.py 317 285 0 1993/2000 99999 1750 50 41 ../out/317 12,8,8 (no b split). Parameters found by search.py (T = 50).
set -e
python3 mk_v2.py 349 314 0 49841/50000 99999 2300 50 48 ../out/349 8,8,8,8,4
python3 mk_v2.py 373 336 0 49851/50000 99999 1900 50 43 ../out/373 8,8,7,7
python3 mk_v2.py 389 350 0 49857/50000 99999 2125 50 46 ../out/389 7,7,7,7,6
python3 mk_v2.py 397 357 0 2493/2500 99999 2575 50 50 ../out/397 7,7,7,7,7,6
python3 mk_v2.py 421 379 0 12467/12500 99999 2575 50 50 ../out/421 7,7,7,7,7,6
python3 mk_v2.py 461 415 0 99759/100000 99999 2675 50 51 ../out/461 7,7,7,7,7,7
for p in 349 373 389 397 421 461; do python3 split_b.py $p ../out/$p; done
python3 cc_pieces.py 389 350 0 49857/50000 99999 2125 50 ../out/389 4
python3 cc_pieces.py 397 357 0 2493/2500 99999 2575 50 ../out/397 6
python3 cc_pieces.py 421 379 0 12467/12500 99999 2575 50 ../out/421 6
python3 cc_pieces.py 461 415 0 99759/100000 99999 2675 50 ../out/461 6
python3 split_b0.py 461 ../out/461
python3 br_all.py
