#!/bin/bash
# Bar 2 count: every PngSuite valid file (suite dir listing, name not starting with x, not PngSuite.png)
# joined with its row in runs/f1/f1_table.tsv; prints file + Pillow verdict, MISSING if no row.
S=../20261206-producer-vp-l3/pngsuite
for f in $(ls $S | grep '\.png$' | grep -v '^x' | grep -vx PngSuite.png); do
  v=$(awk -F'\t' -v f="$f" '$1=="pngsuite" && $2==f {print $4}' runs/f1/f1_table.tsv); echo "$f ${v:-MISSING}"; done
