# Nodes 35.3 and 42.2: state on 22 December 2026

**Both nodes are unfinished.** This branch is `team/lead-stage` at 19debceb plus this text and the folder
`roots/`. Nothing here changes `main` or a frozen statement.

- "Proved" means: a theorem in `IGBlueprint/Lib` whose module compiled, with no `sorry` and no axiom in its text. The
  modules were compiled one by one in separate working copies; there was no full build of this branch.
  The axioms were printed for `N35_3Cuts`, `N35_3Small`, `N42_2_Prefix` and `N42_2_MoveFinal` (only `propext`,
  `Classical.choice`, `Quot.sound`). For the other modules only the text was checked: none of them names a node, and
  below them `sorry` occurs only in the three files of `External` and in `S40Gaps`, `S45Driver`, `S46Strip`.
  Please print the axioms again after the merge.
- "Compiled" means: a root file in `roots/` compiles and derives the node (or the piece) from the pieces stated
  in it, which carry `sorry`. A root says nothing about the truth of its open pieces. After compiling, only comments
  were changed in these copies.
- To take over only what belongs to these two nodes: `IGBlueprint/Lib/N35_3*.lean` and
  `IGBlueprint/Lib/N42_2_*.lean`. Of all modules they import, only modules with these two prefixes are missing on
  `main`. They were not compiled on top of the present `main`.

## 35.3, targets agree until they separate

| Step | State | Where |
|---|---|---|
| node from 14 pieces and 35.2 | compiled | `roots/35.3/HandoverCheck.lean`, `root_35_3` |
| 13 of the 14 pieces | proved, words of the root | `N35_3Sums`, `Circular`, `PoleField`, `PolePush`, `DiskField`, `DiskPush`, `Lower`, `BaseRead`, `BuildRead`, `Transfer`, `PhysicalLimit`, `Max`, `SplitAt` |
| `menu35`, the 14th, from `disk_disk35` and `chord_disk35` | proved | `N35_3MenuTurn`, `menu35_of_disks` |
| `disk_turn35`, moving the pole | proved | `N35_3DiskTurn` |
| `disk_disk35` from seven pieces | compiled | `roots/35.3/AdvanceRoot.lean` |
| six of them: `driver35` `start35` `cutParam35` `cutExtend35` `hullSmall35` `clearance35` | proved, words of the root | `N35_3Cuts`, `N35_3Small` |
| `chord_disk35` from seven pieces | compiled | `roots/35.3/ChordAdvanceRoot.lean` |
| four of them: `driver35` `start35` `cutExtend35` `hullSmall35` | proved, the same as above | `N35_3Cuts`, `N35_3Small` |
| `capFollow35` from `driver35`, `hullSmall35`, `cutOrder35`, `step35` | compiled | `roots/35.3/CapFollowRoot.lean` |

**Open**

1. `capFollow35`, the hard piece of `disk_disk35`. In its root the walk along the time interval is proved. Open there:
   - `cutOrder35`: deterministic, close to `cutParam35` and `cutExtend35`.
   - `step35`: the probability. The root also states `stop35`, `rebase35` and `zero35`, which are meant to give
     `step35`. **The derivation of `step35` from them is not written.**
2. `chordCapFollow35`, the hard piece of `chord_disk35`.
3. `cutParamPole35`, `clearancePole35`: deterministic, for `chord_disk35`.
4. The last assembly of `n35_3` in the frozen file from the modules above.

**`capFollow35` and `chordCapFollow35` are one argument.** Both say that two branches of one field agree until their
targets separate. In the first the follower is a radial branch, in the second the chordal graph. One general
form should be proved once.

**How sure the open statements are.** `menu35` was refereed and found true. `disk_disk35`,
`chord_disk35` and everything below them were not refereed. They were only read on paper. `disk_disk35`, `chord_disk35` and the pieces of `CapFollowRoot.lean` were read by someone
who did not write them; the two deterministic pole pieces and `chordCapFollow35` only by their author.

Reading of `disk_disk35`, `chord_disk35` and `capFollow35`, no counterexample found:
- 4 < K < 6, 6 ≤ K < 8, K ≥ 8: the merged partial sums of the circular word lie in (-2, K-4) for every target, so
  every merged mark has Bessel dimension above 1, with one continuation and no principal value. For K ≥ 8 the paths
  fill the cap, which changes nothing.
- Time 0: the cap sits at the seed. A mark inside the cap is a force point of both branches with the same merged weight.
- A pocket that closes inside the cap contains neither target. The other target keeps a positive distance from the cap.
- At the separation time and later nothing is asked.
- `chord_disk35` assumes only a legal word. With `interiorGraph` this gives `branching`:
  `branching_of_circular` in `N35_3TurnWord`.
- Source: `prop:finiteinterior` in the text (IG IV, 1.13 and 1.14).

**Planned route for `step35`** (on paper): at a rational radial time p use the domain Markov property of the branch to v, and of the
branch to u at the record stop where it has covered the same cut (`stop35`). The two new charts differ by an
automorphism of the disk that carries boundary data, field and inverse maps (`rebase35`). Then both branches start
from one field, and node 24.1 in one common half-plane window gives a common first piece (`zero35`).
Equal laws of the two first pieces are not enough: the two readings of the same field must be equal. Nothing may be conditioned
on the last common cut, since it is not a stopping time of one branch. Two points to settle: `zero35` asks that the
word at the cut is legal, while `Partner35` gives this only for the second word; in `rebase35` one multiple of 2π in the
lift must serve both the field identity and the harmonic identity.

## 42.2

| Step | State | Where |
|---|---|---|
| node from ten pieces | compiled | `roots/42.2/RootCheck.lean`, `root_42_2` |
| `junction422` `permits422` `active422` `signed422` `avoid422` `first422` `carry422` | proved, words of the root | `N42_2_Junction`, `Permits`, `Active`, `SignedField`, `Avoid`, `First`, `Carry` |
| `kernel422` | proved, without the hypotheses `hu` and `hp` of the root | `N42_2_Kernel` |
| `move422` | proved from one more hypothesis, `h353` | `N42_2_MoveFinal`, `N42_2_Prefix` |

All ten statements were refereed and found true.

**Open**

1. `caps422`: the retained tip chord is a prefix of the old path. No Lean is written.
2. `h353` in `move422`: the third and fourth part of node 35.3, for branching words. Once `n35_3` is proved:
   `fun c hc V s t g hg => (n35_3 K c hK hc V s t g hg).2.2`.
3. The assembly of `n42_2`: the last theorem of the root, with the modules in place of the pieces and the shorter call of
   `kernel422`.

**Notes for `caps422`** (a plan, nothing in it is compiled or checked). Work in the original inward chart. Let J be the inclusion
of the tip chart there, A the launch with the old word and the identity chart, B the launch with the tip word and J⁻¹.
1. Under the law of the steps the pair (graph of the old word at the signed field, signed field) has the paired law, by `Fits422`.
2. For each valid nest node 4.1 applied to A and A gives a measurable reader G.
3. Node 4.1 applied to A and B moves the agreement from A to B for the same G.
4. For countably many fixed nests: almost surely each prefix of the tip chord before its end lies in the inner part of one
   nest where B is valid and matches A. Clean422 keeps the prefix off the old trace and the real segment between
   its extreme real contacts.
5. A and B need the same marks in the window; marks of weight zero do not change the paired law.
6. On a nest where B is valid the local field of B at the tip field is the local field of A at the signed field, by induction
   over the finite list of operations.
7. `Kernel422` and step 3, conditioned on the record: G reads the piece of B from the local field of B.

Then intersect over the nests; by step 4 the prefix of the tip chord is a prefix of the old path. The work is in steps 4, 6 and 7;
no module supplies them yet.
