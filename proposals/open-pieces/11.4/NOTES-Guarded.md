# 11.4: `Guarded` against the labels (paper check, 23 December)

Result: yes, `Guarded` as in your comment of 18:59 UTC holds for the labels, with the family and the gates of your
comment of 19:14 UTC. PAPER ONLY: nothing below is compiled. Units of L. Heights are measured towards the end.

## Constants of one member
- Gates: +-{0,4,7,8,9,11,12,13,14,15,16,20} (all <= 40; `coversGates` holds; `SchemeStmt` only asks that SOME gates exist).
  Gate h, margin .1: once above h+.1 (from the box outwards) the model never returns below h-.1.
- Box patch |height| < .5. Level of the cut (discs up to the LAST visit): mid broad 9.8, edge broad 13.8, longer 16.5 (all <= 19).
  Last patch: near 8, near 12, near 16. Offsets a,b in {0,1}, min(a,b)=0, T=max(a,b).
- Disc radius: so small that the height varies by at most eps=.02 between centre and point. NEW condition on `rho`, free to add.
- `Tight`: rho_t = min(margin,1)/16, |level| < 30. N, H, delta: from compactness, as before.

## 1. The four steps. d = (shift of T) - (shift of S): redraw d in {0,1}, side d in {0,-1}. a=b=1 (not declared) gives d=0.
- lane: broad has n=M+2, longer n=K+2, M <= K; patches k <= M are the same sets. Holds.
- reach: patch n-2 is disc M, centre p(M-1), and it contains the model point where the cut is met (chain property). So its
  points are >= cut - 2 eps: 9.76 > 9.75 = 8+7/4; 13.76 > 13.75 = 12+7/4. The box patch cannot be patch n-2: p(0) is in the
  box, at height < .5, so M >= 1 (and a chain with one disc cannot reach the cut at this radius).
- off, T's non-final patches (box patch of S and of T included): the curves are far, so ALL non-final patches are disjoint
  in closure (`clear_pair`; level condition |D+o-h|+31 <= 40 with o in {0,1}).
- off, T's free end, at height >= n_T + d in S's frame. S's non-final patches lie below:
  redraw: cut 9.8 < 10.9, gate 11: stays <= 11.1; 11.12 < 12 <= 12+d.
  side: cut 13.8 < 13.9, gate 14: stays <= 14.1; 14.12 < 15 <= 16+d. (Gate 15 alone gives 15.12 > 15: gate 14 is needed.)
- rise, T in discs (later disc = farther out along the model):
  | case | wanted, in T's frame: above -> stays above | gate | centre above -> stays above |
  | redraw d=0 | 9.25 -> 8.75 | 9 | 9.23 > 9.1 -> 8.9, point 8.88 > 8.75 |
  | redraw d=1 | 8.25 -> 7.75 | 8 | 8.23 > 8.1 -> 7.9, point 7.88 > 7.75 |
  | side d=0 | 13.25 -> 12.75 | 13 | 13.23 > 13.1 -> 12.9, point 12.88 > 12.75 |
  | side d=-1 | 14.25 -> 13.75 | 14 | 14.23 > 14.1 -> 13.9, point 13.88 > 13.75 |
  u cannot be in the box patch (height < .5). v in the free end: 12 > 8.75, 16 > 14.75. u in the free end: so is v.

## The other clauses with the new cuts
- `narrower`: after the last visit of 9.8 the discs of the longer chain lie above 9.76, inside near 8. Holds.
- `Through`: after the last visit of n the follower stays above n > n-1; banks unchanged.
- `Clear` (7, 11), `Apart`, `OffTube`, label margins: follow from the same disjointness, from n >= 8, or are untouched.

## 2. `TightLong` is enough
The only users of the closeness of the longer tube are the two `held_long` steps of `apart_of_tight` (Clear and the mixed
clause), and there the curve is u or v of a realized triple, which passes the longer test (`fits .. true`). `cell_tight`
gives `TightOne` (broad) and `TightLong`. `guarded.off` needs no more. The form in `N11_4SchemeRootStmt.lean` is too strong
(agreed). That file's `apart_of_tight` was compiled with the old form and over older modules; with `TightLong` it is in the draft only.

## Still to do in Lean (no constant conflicts)
- `exists_tubes`: separate the cut from the level of the last patch, export "disc M contains the cut point", add the eps
  condition on the radius. `tubeOf` users are generic in the two levels, as far as I read them.
- Routes (`midRoute`, `Routed`): not re-checked against the longer broad chain; they were never compiled.
