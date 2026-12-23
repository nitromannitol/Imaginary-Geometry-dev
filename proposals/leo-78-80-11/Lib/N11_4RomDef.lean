import IGBlueprint.Lib.N11_4AdmFix
import IGBlueprint.Lib.S2_N11_4FreeModel
import IGBlueprint.Lib.N11_4RomCht
import IGBlueprint.Lib.N11_4RomMod

/-!
# Node 11.4, the room lemma: the statement and its two open steps

`RoomStmt`: a chord between two shields (`redraw`), or between a wall and the longer middle (`walk s`), which starts at the tip of a
recorded crossing, leaves room (`Tube.room`, the frozen words) in the broad tube of its box, with one `δ` for all pairs of banks which
follow the tubes of their labels, for every `L ≥ 64`. The labels have the clause `Guarded` (`N11_4AdmFix`) and the clause
`Kept`, which is new.

`Kept`: a tube does not double back in its own last band. `Guarded` alone does not give room for a shield beside the longer middle:
a shield tube which rises beyond `12 L`, comes down to `11.5 L`, and rises again below its own arch can leave the arch only through
its last patch at levels between `11 L` and `12 L`, and there a longer middle may bar the way as closely as it likes.

The two open steps:
* `TrackStep` (plane geometry): the route of `Models.routed` is a `Track`, uniformly;
* `ReadStep` (order along the banks): the two halves of the line read the banks in order.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex

namespace IGBlueprint.R11w.Rom

open IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Fix

/-- The new clause: once a patch of a broad tube, not the last one, meets the levels beyond `n + 1/2`, the later ones lie beyond `n`. -/
structure Kept (A : Labels) (p : Profile) (e : End) (L : ℝ) : Prop where
  mid : ∀ i, Stay e L 8 (A.mid i).broad
  edge : ∀ j s, e.wallValue (p.wall s) ≠ 0 → Stay e L 12 (A.edge j s).broad

/-- `AdmFix` with the new clause. -/
def AdmKept (p : Profile) (L : ℝ) (A : Scheme) : Prop := AdmFix p L A ∧ ∀ e, Kept (A e) p e L

/-- The nominal level of the broad tube of a box. -/
def lev : Shape → ℝ
  | .walk _ => 12
  | _ => 8

/-- A box at an active end, with labels which are used. -/
structure Site (J : Junction) (κ : Shape) : Prop where
  ok : J.OK
  guard : Guarded J.A J.p J.e J.L
  kept : Kept J.A J.p J.e J.L
  shape : κ ≠ .free
  allows : J.allows κ
  active : ∃ s, J.e.wallValue (J.p.wall s) ≠ 0
  mid : ∃ c, Uses (J.A.mid J.i) J.e c
  edge : ∀ s, J.e.wallValue (J.p.wall s) ≠ 0 → ∃ c, Uses (J.A.edge J.h s) J.e c

/-- A middle beside a walk follows its longer tube (the test of a side). -/
def LongFlanks (J : Junction) (κ : Shape) (x : ArrChord) : Prop :=
  ∀ s t, κ = .walk s → t ≠ s → J.midPiece.X.uses J.e true (zoomEnd J.e (x.D + J.midPiece.off) (x.c t))

/-- **The room lemma.** -/
def RoomStmt : Prop := ∀ (J : Junction) (κ : Shape), 64 ≤ J.L → Site J κ → ∀ (r : Side → ℝ) (N₀ : ℕ) (B₀ : ℝ),
  ∃ δ > 0, ∀ x : ArrChord, x.OK J κ r N₀ B₀ → LongFlanks J κ x → (J.box κ).X.broad.room (x.zoomed J κ) r δ

/-- Open step 1. The route from the tip, up to the last patch but one, is a `Track` with constants which do not depend on the chord. -/
def TrackStep : Prop := ∀ (J : Junction) (κ : Shape), 64 ≤ J.L → Site J κ → ∀ (r : Side → ℝ) (N₀ : ℕ) (B₀ : ℝ),
  ∃ c₀ ℓ ε' ε : ℝ, 0 < ℓ ∧ 0 < ε ∧ ℓ ≤ ε' ∧ 2 * ε' ≤ ε ∧ ε' ≤ 1 / 2 ∧ ℓ < c₀ / 2 ∧ ε' < c₀ / 2 ∧
    ∀ x : ArrChord, x.OK J κ r N₀ B₀ → LongFlanks J κ x →
      ∃ (lam : ℝ → ℂ) (u₀ : ℝ) (al : ℕ → ℝ), Track c₀ ℓ ε' ε (J.box κ).X.broad (x.zoomed J κ) lam u₀ al

/-- Open step 2. The readings of the two banks, with closed sets which do not depend on the chord. -/
def ReadStep : Prop := ∀ (J : Junction) (κ : Shape), 64 ≤ J.L → Site J κ → ∀ (r : Side → ℝ) (N₀ : ℕ) (B₀ : ℝ),
  ∃ Hi Lo : Side → Set Sph, (∀ s, IsClosed (Hi s)) ∧ (∀ s, IsClosed (Lo s)) ∧ (∀ s : Side, Disjoint (Hi s) (Lo s.opp)) ∧
    ∀ x : ArrChord, x.OK J κ r N₀ B₀ → LongFlanks J κ x →
      ∃ y z : Side → ℝ, Reads J.e J.L (lev κ) Hi Lo (x.zoomed J κ) r y z

/-- `reach` in the frame of the tube itself. -/
theorem reach_own {e : End} {L s n t : ℝ} {S T : Tube} (g : Guard e L s S n t T) :
    S.patch (S.n - 2) ⊆ e.near ((n + 7 / 4) * L) := fun w hw => by
  have h1 : dilation (Real.exp (e.sign * s)) w ∈ e.near (s + (n + 7 / 4) * L) := g.reach.2 ⟨w, hw, rfl⟩
  have h2 := (N11_4F.near_dil e (-s) (s + (n + 7 / 4) * L) w).1 (by
    rw [show -(e.sign * -s) = e.sign * s by ring]; exact h1)
  rwa [show s + (n + 7 / 4) * L + -s = (n + 7 / 4) * L by ring] at h2

/-- What the clauses say about the tube of the box, in its own frame. -/
theorem site_tube {J : Junction} {κ : Shape} (h : Site J κ) :
    2 ≤ (J.box κ).X.broad.n ∧ J.e.near (lev κ * J.L) ⊆ (J.box κ).X.broad.patch ((J.box κ).X.broad.n - 1) ∧
      (J.box κ).X.broad.patch ((J.box κ).X.broad.n - 2) ⊆ J.e.near ((lev κ + 7 / 4) * J.L) ∧
      Stay J.e J.L (lev κ) (J.box κ).X.broad := by
  obtain ⟨s₀, hs₀⟩ := h.active
  cases κ with
  | redraw =>
    have g := h.guard.redraw J.i J.h J.j J.a J.b h.ok.fits s₀ hs₀
    exact ⟨g.reach.1, (h.ok.models.midThrough J.i).1.ends.2.1, reach_own g, h.kept.mid J.i⟩
  | walk s =>
    have hs : J.e.wallValue (J.p.wall s) ≠ 0 := h.allows
    have g := h.guard.side J.i J.h J.j J.a J.b h.ok.fits s hs
    exact ⟨g.reach.1, (h.ok.models.edgeThrough J.h s hs).ends.2.1, reach_own g, h.kept.edge J.h s hs⟩
  | free => exact (h.shape rfl).elim

/-- **The assembly.** -/
theorem room_of_steps (h1 : TrackStep) (h2 : ReadStep) : RoomStmt := by
  intro J κ hL hs r N₀ B₀
  obtain ⟨c₀, ℓ, ε', ε, a1, a2, a3, a4, a5, a6, a7, htrack⟩ := h1 J κ hL hs r N₀ B₀
  obtain ⟨Hi, Lo, b1, b2, b3, hread⟩ := h2 J κ hL hs r N₀ B₀
  obtain ⟨t1, t2, t3, t4⟩ := site_tube hs
  obtain ⟨η, K, hη, hK, hlane⟩ := lane_of_track a1 a2 a3 a4 a5 a6 a7
  obtain ⟨δ, hδ, hroom⟩ := chart_room hL t2 t4 b1 b2 b3 hη hK
  refine ⟨δ, hδ, fun x hx hlong => ?_⟩
  obtain ⟨lam, u₀, al, hT⟩ := htrack x hx hlong
  obtain ⟨y, z, hR⟩ := hread x hx hlong
  obtain ⟨γ, al', hl⟩ := hlane _ _ lam u₀ al hT
  refine hroom _ r γ al' y z hx.good hl hR (t3 ?_) ?_
  · have e : (J.box κ).X.broad.n - 2 + 1 = (J.box κ).X.broad.n - 1 := by omega
    refine hl.patch _ (by omega) 1 ⟨?_, ?_⟩ _ (hl.up 1 ⟨one_pos, le_rfl⟩).le ?_
    · have := hl.mono ((J.box κ).X.broad.n - 2) (by omega)
      rwa [e, hl.last] at this
    · rw [e, hl.last]
    · rw [sub_self, norm_zero]; positivity
  · have h3 : (x.zoomed J κ).f pole = J.e.turn (pt 0) := hx.goal
    rw [h3]
    show low _ (J.e.turn (J.e.turn (pt 0)))
    have : J.e.turn (J.e.turn (pt 0)) = pt 0 := by
      cases J.e
      · rfl
      · exact N3_2.exchange_exchange _
    rw [this]; exact Or.inl rfl

end IGBlueprint.R11w.Rom
