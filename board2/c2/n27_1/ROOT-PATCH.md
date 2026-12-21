# 27.1 root patch (board, igc-c2) — for lead installation in IGBlueprint/S27Arrival.lean

Additive leading import (allowed by check-frozen):
```
import IGBlueprint.Lib.N27_1Assembly
```
`N27_1Assembly` imports `N27_1Hyp`, which imports S22, S23, S24Coordinate, S25Interior and S26Inverse. The
original declarations n22_1, n23_1, n24_3, n25_6 and n26_1 are therefore in scope in S27Arrival. The only
byte change in the frozen body is the `sorry` token of n27_1 (`:= by` kept):
```
  exact Lib.N27_1.n27_1_of
    (fun p U m hp hU => n22_1 p U m hp hU) (fun p hp hq => n23_1 p hp hq)
    (fun c k m hk hc hm => n24_3 c k m hk hc hm) (fun k hk => n25_6 k hk)
    (fun k hk U m hu => n26_1 k hk U m hu) k hk
```
with `theorem n27_1_of (h22 : H22) (h23 : H23) (h24 : H24) (h25 : H25) (h26 : H26) (k : ℝ) (hk : flowing k) :
Goal k`, which is standard-only. The inherited sorryAx carriers are then exactly the five declared ancestors.
Import-cycle check to do before install: none of S22/S23/S24Coordinate/S25Interior/S26Inverse imports S27*.
