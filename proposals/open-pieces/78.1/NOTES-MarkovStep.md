# Piece C4 (item 19a): the Markov step of the two crossings. PAPER statement, not in Lean.

## Objects
j held colour, i = !j moving; q = x_j; e, S as in E3; γ_i the seed flow ray (`flowRayLaw`), aux_i; L_b = aux_b then the tail of x_b
(= `line e x γ b`); δ with `TrueData`; k a level, U = `(obs e δ x γ).region`, stub = x_1 up to capacity u-k; everything on `Base`.
Field of the held path: for each lens l of the gap of q (`pairComponents`) an independent field H_l with the word of the
colour i (`paired p.q p.word`, resp. p.swap.word), with x_i in l = graphPath H_l. This is OrderedResampling itself; l_e is the
lens which holds the seed of i.

## Clauses (all given q alone; aux_j is in the gap of q on the other side of x_i, and when q misses q+1 it lies in l_e)
(a0) ONE FIELD. The law of the triple (x_i, aux_i, aux_j) is that of (graphPath H, two flow lines of the SAME H from the two
     chart seeds: aux_i at angle 0 of H (gap zero with x_i, IG.tex 34571), aux_j at the angle of x_j relative to x_i; each
     stopped at its first hit of the lens boundary or of graphPath H). The experiment draws the two in the two sides of x_i.
     (`rayAngle` in `flowRayLaw` only turns `bankL`, `bankR`, normalised to the second colour, into colour j.)
Then condition on aux_j (a flow line of H, a local set). In (a)-(c) "the field" is H off L_i ∪ q ∪ aux_j, with the banks of aux_j.
(a)  LINE LOCAL. L_i (aux_i, continued along x_i to the pole) is a local set of H, and the field off L_i ∪ q ∪ aux_j is the
     Dirichlet field of the complement plus the harmonic function with the boundary values of `TrueData` (`leftValue`,
     `rightValue`, `colour`, one `-r` per turn) and the banks of aux_j. Its law does not depend on x_i otherwise.
(b)  SAME PATH. In the chambers of U cut by q and L_i, x_i up to its first hit of the receiver is the flow line of the field
     of (a) from its entry; after the hit it is the recorded tail of L_i. Conversely a draw of the chamber flow lines which
     passes `Tests` continues along the recorded tail to the pole. U and `I.region` exclude aux_j already. A contact of x_i
     with aux_j before arrival is a failure and `Tests` rejects it (`ordered`: first contact with `I.oneEdge` is the
     landing); after arrival `Base` has it on the tail.
(c)  STUB. For i = first colour, (a) and (b) still hold after conditioning also on the stub: the field off stub ∪ L_i ∪ q ∪
     aux_j has the banks of the stub added (`I.word`), and x_i after the stub is its flow line. For j = first colour the stub
     lies in q. The level u is read from the data, which holds the tail of x_i, so "capacity u-k" is no stopping level for H
     alone: condition on the data first, then stop the chamber line of (b).
Consequence (what 23 takes): for w = (data I, held crossing) and κ w = the draw of `FlowPart` w from the fields of (c),
   R{(data, held) in A, moving in B, success} = ∫_A κ w (B ∩ Tests w) d rho0,  where rho0 = law of (data, held) before the
   tests, the data taken with L_i = the seed line continued along x_i (it exists also off success). This is not the
   pushforward of `obs` with `line e x γ i` off success; the two agree on success.

## Member and supplier per clause (suppliers by their docstrings; none of the statements was checked to fit)
| clause | member (the object that shows it is satisfiable) | paper | supplier in the repo |
| (a0) | Ω = field H_l on the lens; the three lines are maps of H_l; other lenses independent | IG I 1.1-1.2 two-flank graph at a cut; lem:windowgraph; prop:proper | chordal coupled law (`coupled`, `paired`), 22.1 (compact exits), 24.3 (seed chart, disintegration) |
| (a)  | L_i as countably many stopped graphs: initial graph of aux_i to first boundary approach, local continuation tests, then from the closing end the actual graphs in later disks | lem:annobserver proof; lem:recordwindow at accumulated records | 22.1, 28.3-28.4 (the field determines the rays; dense family at once), 33.2 (stopped exploration is local with split mean); no statement for the union: MISSING |
| (b)  | the two samples: x_i itself and the chamber draw G_D of `FlowPart`; compare at a first split | lem:freshpair, lem:twogates | 27.3 (first contact, both visits fresh, persistence), 28.2 (two visits), 62.4 (terminal comparison), the library `actual_stopped_arc_extend` (samples agreeing on an arc go on together) |
| (c)  | stopping time of x_i's own graph; the fields of the chambers after it | 35522 capacity cuts | 22.1 (at a positive marked stop: Dirichlet field on the whole open complement), 2.2 (stopping times) |
Words missing for Lean: (W1) the joint law of a boundary flow line and a seed flow line of ONE field in a lens (`flowRayLaw`
keeps only the ray; its field is `maximal ...` before `.map Prod.fst`, not related to H_l); (W2) "local set" for a line from
a seed to the pole. (b) and (c) can be said with `FlowPart`, `graphPath`, `I.word` once (W1), (W2) exist.

## Tests on paper (r = p.r, critical angle πκ/(4-κ), λ' = π√κ/4)
* κ ≤ 2: lines from a seed do not touch themselves; all of (a0)-(c) are boundary Markov properties; nothing special.
* 2 < κ ≤ 8/3: x_i may touch the boundary of its lens (both sides if d is small); L_i is simple. In (a) the complement has
  many components; the datum is read only in those of U met by x_i. (b) uses heights, not simplicity: a contact with matched
  height merges, with another height bounces or crosses, and `Tests` asks the matched one.
* 8/3 < κ < 4: the seed flow line may touch and cycle around its seed before its end. `Base` and `rayGood` keep only a simple
  END (`simpleEnd`); the bubbles so made are bounded by L_i alone and x_i cannot enter them (it merges at the first hit).
  (a) must be for the self-touching line; 22.1 covers each stopped graph, the union needs care (this is the hard part of (a)).
* r < qλ/2 = 2λ' (a line touches its own next copy): q and q+1 touch, the gap of q is a chain of lenses; L_i may touch L_i+1.
  l_e is one lens; (b) crosses the chain through `I.disks`; the first hit of L_i may be on a copy with another turn: its height
  differs by a multiple of r, so `Tests` (receiver with the lift) rejects it.
Not tested: that the datum of (a) equals `TrueData` also on the faces of L_i which U does not see (nothing reads them).
## Second look: PIECE-C4.md 0a3a0e1b7894: clause block OK (paper). Two precisions for the proof, no new reading needed:
(i) in (a0) each aux is a line of the H of the lens which holds ITS seed: in a chain (q touching q+1) aux_j may sit in another
lens than l_e, and is then independent of (x_i, aux_i). (ii) "the angle of x_j relative to x_i" is that of the copy of q
(q or q+1) which bounds the side of aux_j; the two differ by r/chi (the side in `rayAngle`).
