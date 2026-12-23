import IGBlueprint.Lib.S2_RedrawRoot
import IGBlueprint.Lib.S2_N11_4WalkRoot
import IGBlueprint.Lib.S2_N11_4Protected
import IGBlueprint.Lib.S2_WallChangeA

/-!
# Node 11.4: the clause missing in `Admissible`

`Admissible` (valid and `Modelled`) lets labels through for which the lower bounds of the tube tests fail:

1. a patch of a shield tube, not its last one, arches over the channel of the middle above `11L` and
   comes down beside it: the redrawn middle cannot pass;
2. a patch of the longer tube of the middle arches over the channel of a shield above the level
   where `Models.clear` stops, and comes down on the side of the wall: the shield cannot pass;
3. a tube whose patches before the last go on above the level where its neighbour is already free
   (a broad middle held up to `12L` beside shields free beyond `11L`; a shield held up to `15.9L`
   beside a longer middle free beyond `15L`): the free end of the neighbour closes the channel.

In each case two walks (or two middles) with one record give the test mass zero and positive mass,
which no factor with a reference kernel of the record allows (`Root11_4R.null_of_null`).

`Guard e L s S n t T`: the tube `S`, of nominal level `n`, moved by `s`, beside the curves which
follow the tube `T` moved by `t`. The curve of `S` is the tested one, those of `T` are its banks.

* `reach`: the last patch but one of `S` lies beyond `(n + 7/4) L`: the tube is held one further
  band and three quarters beyond its nominal level before it opens out;
* `off`: a curve in `T` meets no closed patch of `S` other than the last, at any level, with its
  free end as well;
* `rise`: a curve in `T` which has been beyond `(n + 5/4) L` stays beyond `(n + 3/4) L`.

Levels are those of `S`: `s + ...`. Only curves in the closed half-plane count (`c.trace ⊆ closure half`).
Nothing is asked of a last patch, and nothing of the curves of `T` beyond `(n + 5/4) L` except not to
come back and to stay off the closed patches of `S`.

`Guarded`: `Guard` for the broad middle beside each active shield (the redrawing), for each active
shield beside the longer middle (the sides), and `lane`: the longer tube of a middle begins inside
the broad one, patch by patch, so that the buffered route of `Models.routed`, which is given in the
longer tube, has its buffer in the broad one.

`AdmFix`: `Admissible` with the clause. `AdmFix.redraw`, `AdmFix.walk`, `AdmFix.zero`,
`AdmFix.protected`: it gives the four texts of `Admissible` in the files of 11.4.
`Guarded.redraw₂`: the declared triple read from its second middle. `Guard.forced`: every curve in
`S` reaches `(n + 7/4) L` at a point of its last patch but one.

Not here: the statements with `AdmFix` in place of `Admissible`; that such labels exist. The paper
argument for both is on paper.
-/

set_option autoImplicit false

noncomputable section

open Set MeasureTheory Filter Topology

namespace IGBlueprint.Lib.N11_4Fix

open IGBlueprint IGBlueprint.Lib.N11_4

/-- The tube `S` of nominal level `n`, moved by `s`, is guarded beside the curves which follow the
tube `T` moved by `t`. -/
structure Guard (e : End) (L s : ℝ) (S : Tube) (n t : ℝ) (T : Tube) : Prop where
  reach : 2 ≤ S.n ∧ patchAt e s S (S.n - 2) ⊆ e.near (s + (n + 7 / 4) * L)
  off : ∀ c, T.follows c → c.trace ⊆ closure half → ∀ k, k + 1 < S.n →
    Disjoint (movedTo e t c).trace (closure (patchAt e s S k))
  rise : ∀ c, T.follows c → c.trace ⊆ closure half →
    ∀ u ∈ unitInterval, ∀ v ∈ unitInterval, u ≤ v →
      (movedTo e t c).run u ∈ e.near (s + (n + 5 / 4) * L) →
      (movedTo e t c).run v ∈ e.near (s + (n + 3 / 4) * L)

/-- The clause on the labels of one end. -/
structure Guarded (A : Labels) (p : Profile) (e : End) (L : ℝ) : Prop where
  lane : ∀ i, (A.mid i).broad.n ≤ (A.mid i).longer.n ∧
    ∀ k, k + 1 < (A.mid i).broad.n → (A.mid i).longer.patch k ⊆ (A.mid i).broad.patch k
  redraw : ∀ i h j a b, A.fits i h j a b → ∀ s, e.wallValue (p.wall s) ≠ 0 →
    Guard e L (a * L) (A.mid i).broad 8 (((max a b : ℕ) : ℝ) * L) (A.edge h s).broad
  side : ∀ i h j a b, A.fits i h j a b → ∀ s, e.wallValue (p.wall s) ≠ 0 →
    Guard e L (((max a b : ℕ) : ℝ) * L) (A.edge h s).broad 12 (a * L) (A.mid i).longer

/-- `Admissible` with the clause. -/
def AdmFix (p : Profile) (L : ℝ) (A : Scheme) : Prop :=
  ((∀ e, (A e).valid p e L) ∧ ∀ e, Modelled (A e) p e L) ∧ ∀ e, Guarded (A e) p e L

variable {p : Profile} {L : ℝ} {A : Scheme}

/-- The text of `S2_RedrawRoot` (`RedrawStmt`, `RedrawDensity`). -/
theorem AdmFix.redraw (h : AdmFix p L A) : IGBlueprint.Root11_4R.Admissible p L A := h.1

/-- The text of `S2_N11_4WalkRoot` (`SideStmt`, `WalkStmtW`). -/
theorem AdmFix.walk (h : AdmFix p L A) : IGBlueprint.Lib.N11_4.Admissible p L A := h.1

/-- The text of `S2_WallChangeA` (`WallChangeStmt` and the pieces of `redraw_record`). -/
theorem AdmFix.zero (h : AdmFix p L A) : IGBlueprint.R11w.Redrawn.Admissible0 p L A := h.1

/-- The text of `S2_N11_4Protected`, which asks besides that the shield labels are used. -/
theorem AdmFix.protected (h : AdmFix p L A)
    (hu : ∀ e, IGBlueprint.Lib.N11_4Protected.ShieldsUsed (A e) p e) :
    IGBlueprint.Lib.N11_4Protected.Admissible p L A := ⟨h.1.1, h.1.2, hu⟩

theorem AdmFix.guarded (h : AdmFix p L A) (e : End) : Guarded (A e) p e L := h.2 e

/-- The declared triple read from its second middle: the broad tube of the second middle, at its
own offset, beside the same shields. This is the tube of the test of the redrawn middle. -/
theorem Guarded.redraw₂ {B : Labels} {e : End} (hv : B.valid p e L) (g : Guarded B p e L)
    {i : Fin B.m} {h : Fin B.w} {j : Fin B.m} {a b : ℕ} (hf : B.fits i h j a b) (s : Side)
    (hs : e.wallValue (p.wall s) ≠ 0) :
    Guard e L (b * L) (B.mid j).broad 8 (((max a b : ℕ) : ℝ) * L) (B.edge h s).broad := by
  have h := g.redraw j h i b a ((hv.2.2 i j h a b).1 hf) s hs
  rwa [max_comm] at h

/-- The same for the sides: each active shield beside the longer tube of the second middle. -/
theorem Guarded.side₂ {B : Labels} {e : End} (hv : B.valid p e L) (g : Guarded B p e L)
    {i : Fin B.m} {h : Fin B.w} {j : Fin B.m} {a b : ℕ} (hf : B.fits i h j a b) (s : Side)
    (hs : e.wallValue (p.wall s) ≠ 0) :
    Guard e L (((max a b : ℕ) : ℝ) * L) (B.edge h s).broad 12 (b * L) (B.mid j).longer := by
  have h := g.side j h i b a ((hv.2.2 i j h a b).1 hf) s hs
  rwa [max_comm] at h

/-- Every curve which follows `S` has a point of its part in the last patch but one, and this point,
moved by `s`, lies beyond `(n + 7/4) L`: the tube cannot be left before that level. -/
theorem Guard.forced {e : End} {s n t : ℝ} {S T : Tube} (g : Guard e L s S n t T) {c : Curve}
    (hc : S.follows c) :
    ∃ u ∈ unitInterval, c.run u ∈ S.patch (S.n - 2) ∧
      dilation (Real.exp (e.sign * s)) (c.run u) ∈ e.near (s + (n + 7 / 4) * L) := by
  obtain ⟨a, ⟨a0, a1, amono⟩, hc⟩ := hc
  have hn : 2 ≤ S.n := g.reach.1
  have nonneg : ∀ i, i ≤ S.n → 0 ≤ a i := by
    intro i
    induction i with
    | zero => exact fun _ => a0.ge
    | succ i ih => exact fun h => (ih (by omega)).trans (amono i (by omega))
  have le_one : ∀ j i, i + j = S.n → a i ≤ 1 := by
    intro j
    induction j with
    | zero => intro i h; rw [Nat.add_zero] at h; rw [h, a1]
    | succ j ih => exact fun i h => (amono i (by omega)).trans (ih (i+1) (by omega))
  have hi : S.n - 2 < S.n := by omega
  have h1 : a (S.n - 2) ≤ 1 := le_one 2 (S.n - 2) (by omega)
  have hm : c.run (a (S.n - 2)) ∈ S.patch (S.n - 2) := by
    apply hc _ hi
    rw [N15_1.trace_part c (nonneg _ hi.le) (amono _ hi) (le_one 1 (S.n - 2 + 1) (by omega))]
    exact ⟨_, ⟨le_rfl, amono _ hi⟩, rfl⟩
  exact ⟨a (S.n - 2), ⟨nonneg _ hi.le, h1⟩, hm, g.reach.2 ⟨_, hm, rfl⟩⟩

end IGBlueprint.Lib.N11_4Fix
