# StartHit (s3 JEPair.lean 884cfebc4d21, l.1079): paper proof, not compiled

StartHit holds because its case is a null event (line 1 through the force mark). Steps:
1. Tail. `phys J H = phys I (A.part T0 1)` by `Closes.comm`. So `phys I (A.part T0 1) = phys I A`; lifts of one path differ by 2πik,
   the common finish gives k = 0, simplicity of A gives T0 = 0. Hence Φc(J.force i) = I.force i.
2. Edge. By `Reads`, Φc(y i) for y near J.force lies on a force segment (Re = 0) or on line 1 (A1.part 0 T, or its 2πi shift).
   So `OldForce` can fail only if A1 passes through I.force i or (I.force - 2π) i.
3. Null. `follows` (edge clause, t > 0): a rational-root edge line from x carries A1 around that point z.
   x = z: z is the start of the simple line but interior on A1, impossible. |z - c| > ε: `line_ae` (line in the closed ball).
   Else: z a.s. not on the line: `edge_ae` + `N79Edges.line_graph` + on `N6_3.seeded w` (same law by `chordal_more`, mark 0 below z)
   `N5_2.ae_chordal_avoid_right_mark` / `_left_mark`; needs only crit q = q/2-4 < cum, not cum > -2.
4. cum at z (`N5_2.cum_right_lim` / `cum_left_lim`, u = (height + θ χ)/λ; u = -1 on the driver arc, 1 - r/λ on the force arc,
   shift -k r/λ in period k): z = force: r/λ-2 from below, -2 from above. z = force-2π: -2 from below, r/λ-2 from above. All > crit.
5. Transfer to K J by `ae_given`.

Test r < qλ/2: true there; the positive-probability contacts of line 1 with the force arc have `phys J H ≠ phys I A`, so they
belong to `StartHitStopped` (covered by MeetStart).
