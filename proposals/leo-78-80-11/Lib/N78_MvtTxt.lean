import IGBlueprint.Lib.N78_MvaBnk

/-!
# Node 78.1: the values on the sides of the lines, with the merge clause at a point visited for the first time

`TiesOnce`, `CutValuedOnce`, `LinesValuedOnce`: `Ties'`, `CutValued'`, `LinesValuedBank` with one more hypothesis in the merge clause: the seed line `L`
was not at the merge point before (`∀ v ∈ Ico 0 t, L.run v ≠ L.run t`). Nothing else is changed. The ties are used only where this holds, and without it
one would need that the merge point is no double point of the seed line for `8/3 < q` (`N78_Mvs.NoDoubleStep`). `LinesValuedBank.once`: the old words
give the new ones.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3

variable (p : PairParameters)

/-- `Ties'` with a weaker merge clause: the seed line `L` is at the merge point for the first time. -/
def TiesOnce (q θ : ℝ) (T : Set ℂ) (g : ℂ → ℝ) (X X' L Cn Lh : Curve) (zm : ℂ) (γm : Ray) (zh : ℂ) (γh : Ray) : Prop :=
  StartTie q T g X' 0 ∧
  SeedTie q T g L 0 ∧ SeedTie q T g Lh θ ∧
  -- a line of angle 0 which meets a wall away from the origin splits the sides there
  (∀ y : ℝ, y ≠ 0 → LandTie q T g X' 0 y ∧ JoinTie q T g X' X' (pt (y : ℂ))) ∧
  (∀ y, GapLands zm γm y → LandTie q T g L 0 y ∧ StartTie q T g Cn 0 ∧
    ∀ y' : ℝ, y' ≠ 0 → (y' ∉ uIcc 0 y → LandTie q T g Cn 0 y') ∧ JoinTie q T g Cn Cn (pt (y' : ℂ))) ∧
  (∀ y, GapLands zh γh y → LandTie q T g Lh θ y) ∧
  JoinTie q T g L Cn L.finish ∧
  (∀ t ∈ Ico (0 : ℝ) 1, L.run t = X'.finish → L.run t ≠ L.finish → L.run '' Icc t 1 ⊆ X.trace →
    (∀ v ∈ Ico (0 : ℝ) t, L.run v ≠ L.run t) →
    CuspTie q T g X' L X'.finish ∧ CuspTie q T g L X' X'.finish ∧ JoinTie q T g X' L X'.finish)

/-- `CutValued'` with `TiesOnce`. -/
def CutValuedOnce (j σ : Bool) (zm zh : ℂ) (Cn : HField → Curve) (C : Set Sph) : Prop :=
  let w := movingWord p j
  let K := fun h : HField =>
    let L := seedCurve p.q w zm 0 h
    let Lh := seedCurve p.q w zh (turn p j σ) h
    let X := graphPath p.q w h
    ((seedLine p.q w zm 0 h, Cn h, seedLine p.q w zh (turn p j σ) h),
      X.through (C ∪ L.trace ∪ (Cn h).trace ∪ Lh.trace))
  let T := fun k : (Ray × Curve × Ray) × Curve => lineSet zm zh k.1 ∪ k.2.finiteTrace
  ∃ g : (Ray × Curve × Ray) × Curve → ℂ → ℝ, LocalLines (w.field p.q) id K T g ∧
    ∀ᵐ h ∂w.field p.q, WallValues p.q w (T (K h)) (g (K h)) ∧
      SideValues p.q (T (K h)) (g (K h)) (Ray.limitPath hWin zm (K h).1.1) 0 ∧
      SideValues p.q (T (K h)) (g (K h)) (K h).1.2.1 0 ∧
      SideValues p.q (T (K h)) (g (K h)) (Ray.limitPath hWin zh (K h).1.2.2) (turn p j σ) ∧
      SideValues p.q (T (K h)) (g (K h)) (K h).2 0 ∧
      TiesOnce p.q (turn p j σ) (T (K h)) (g (K h)) (graphPath p.q w h) (K h).2 (Ray.limitPath hWin zm (K h).1.1)
        (K h).1.2.1 (Ray.limitPath hWin zh (K h).1.2.2) zm (K h).1.1 zh (K h).1.2.2

/-- **`LinesValuedBank` with `TiesOnce`**: the text which is proved. -/
def LinesValuedOnce : Prop :=
  ∀ p : PairParameters, p.good → ∀ (j σ : Bool) (zm zh : ℂ), zm ∈ H → zh ∈ H →
    ∃ Cn : HField → Curve, Continued' p j σ zm zh Cn ∧ ∀ C : Set Sph, IsClosed C → CutValuedOnce p j σ zm zh Cn C

/-- The old ties give the new ones. -/
theorem Ties'.once {q θ : ℝ} {T : Set ℂ} {g : ℂ → ℝ} {X X' L Cn Lh : Curve} {zm : ℂ} {γm : Ray} {zh : ℂ} {γh : Ray}
    (h : Ties' q θ T g X X' L Cn Lh zm γm zh γh) : TiesOnce q θ T g X X' L Cn Lh zm γm zh γh := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, fun t ht e hne hs _ => h8 t ht e hne hs⟩

/-- **The old words give the new ones.** -/
theorem LinesValuedBank.once (h : LinesValuedBank) : LinesValuedOnce := fun p hp j σ zm zh hm hh => by
  obtain ⟨Cn, h1, h2⟩ := h p hp j σ zm zh hm hh
  refine ⟨Cn, h1, fun C hC => ?_⟩
  obtain ⟨g, hg, hv⟩ := h2 C hC
  exact ⟨g, hg, hv.mono fun _ a => ⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2.1, a.2.2.2.2.2.once⟩⟩

/-- It contains `LinesLocal'`, with the same continuation. -/
theorem linesLocal'_of_once (h : LinesValuedOnce) : LinesLocal' := fun p hp j σ zm zh hm hh => by
  obtain ⟨Cn, hC, hcut⟩ := h p hp j σ zm zh hm hh
  refine ⟨Cn, hC, fun C hCc => ?_⟩
  obtain ⟨g, hg, hv⟩ := hcut C hCc
  exact ⟨g, hg, hv.mono fun _ h => h.1⟩

end IGBlueprint.E3
