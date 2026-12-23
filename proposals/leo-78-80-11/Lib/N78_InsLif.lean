import IGBlueprint.Lib.N78_1FinCutF
import IGBlueprint.Lib.N78_1FinCutS
import IGBlueprint.Lib.N78_SexOpg

/-!
# Node 78.1: `first_lift_ae`, `second_exists_ae` over the common words

The two statements of `Cuts.lean` ask for every level `s`. At a level with a single tip they are proved here without other hypotheses (`…_single`); no `SingleTips P u`
is used. In their exact words they follow from `TipStep`, the single tip at every level, which is node 77.1 (`first_lift_ae_of`, `second_exists_ae_of`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N78_Ins

open IGBlueprint IGBlueprint.Lib IGBlueprint.E3
open IGBlueprint.Lib.N78_CrossPath (startPt Lifted)
open IGBlueprint.Lib.N78_SexFin (CutOf PairOf TipStep OnceAt)

variable (p : PairParameters) (P : Measure DirectedPair)

/-- The second path visits the mark once, at each level with a single tip. -/
theorem onceAt_single (hp : p.good) (hP : OrderedResampling p P) (s : ℝ) (hs1 : ∀ᵐ x ∂P, singleTip x.1 s) : OnceAt P s := by
  obtain ⟨Z, hZm, hZ⟩ := N78_SexOpg.openPointStep_generic hp hP s hs1
  filter_upwards [hZ, N78_SexDbl.doublePointStep p P hp hP Z hZm (hZ.mono fun x hx => hx.1)] with x h2 h3 I hI
  rw [h2.2 I hI]; exact h3

/-- The second path misses the tip, at each level with a single tip. -/
theorem tip_off_single (hp : p.good) (hP : OrderedResampling p P) (s : ℝ) (hs1 : ∀ᵐ x ∂P, singleTip x.1 s) :
    ∀ᵐ x ∂P, (orderedPrefix x.1 s).finish ∉ x.2.trace := by
  have hgeo := N77_5Rlv.geometry_ae p hp P hP
  have hm : Measurable fun A : Curve => pt (N77_5RayMeas.rayη A s) :=
    OnePoint.continuous_coe.measurable.comp ((continuous_eval_const s).measurable.comp N77_5RayMeas.measurable_rayη)
  have htip : ∀ {A : Curve}, A ∈ properCurves → stubGeometry A → (orderedPrefix A s).finish = pt (N77_5RayMeas.rayη A s) := fun hA hg => by
    rw [N77_5RayMeas.rayη_eq hA hg]
    exact N27_1.PrefixState.finish_prefixTo hg.2.1 s
  have hoff := N77_5Tips.tip_notMem p hp P hP hm.aemeasurable (fun A => singleTip A s) (by
    filter_upwards [hgeo] with x hx hs
    obtain ⟨z, hz, hfin, htimes⟩ := N77_5Tips.tip_data hx.1.1 hx.2.1 hs
    have hmem : (coordinateRay x.1).capTime x.1 s ∈ x.1.times (pt z) := by rw [htimes]; rfl
    exact ⟨z, hz, (htip hx.1 hx.2.1).symm.trans hfin, ⟨_, hmem.1, hmem.2⟩, N77_5Tips.once_of_times htimes⟩)
  filter_upwards [hoff, hgeo, hs1] with x hx hg hs
  rw [htip hg.1 hg.2.1]; exact hx hs

/-- `second_exists_ae` at a level with a single tip. -/
theorem second_exists_ae_single (hp : p.good) (hP : OrderedResampling p P) (δ : Decor)
    (J : Measure DirectedPair) (hJ : ∃ A, J = P.restrict A) (e : Exp) (S : Source p J e) (s : ℝ) (hs1 : ∀ᵐ x ∂P, singleTip x.1 s) :
    ∀ᵐ ω ∂S.μ, Base e (S.X ω) (S.Γ ω) → DecorGood p e δ (S.X ω) (S.Γ ω) →
      ∀ I, E1Cut (obs e δ (S.X ω) (S.Γ ω)) (S.X ω) s I → ∀ n : ℤ, ∀ a₁ a₂ : ℝ, ∀ β₁ : ℝ → ℂ,
        Lifted (turn I n) false (S.X ω).1 a₁ a₂ β₁ → ∃ b₁ b₂ : ℝ, ∃ β₂ : ℝ → ℂ,
          Lifted (turn I n) true (S.X ω).2 b₁ b₂ β₂ := by
  have hX : ∀ᵐ x ∂P, PairOf (liftA x) (liftB x) x s ∧ (orderedPrefix x.1 s).finish ∉ x.2.trace ∧
      ∀ I : AnnularCut, CutOf I x.1 s → ∃ t : ℝ, x.2.times (startPt I true) = {t} := by
    filter_upwards [hP.2.1, N77_5Rlv.geometry_ae p hp P hP, hs1, N77_1Fin.lifts_ordered p P hP, tip_off_single p P hp hP s hs1, onceAt_single p P hp hP s hs1]
      with x h1 h2 h3 h4 h5 h6 using ⟨⟨h1.1, h1.2, h2.2.1, h3, h4⟩, h5, h6⟩
  have hX' : ∀ᵐ x ∂S.μ.map S.X, PairOf (liftA x) (liftB x) x s ∧ (orderedPrefix x.1 s).finish ∉ x.2.trace ∧
      ∀ I : AnnularCut, CutOf I x.1 s → ∃ t : ℝ, x.2.times (startPt I true) = {t} := by
    rw [S.law]
    obtain ⟨A, rfl⟩ := hJ
    exact ae_restrict_of_ae hX
  filter_upwards [ae_of_ae_map S.hX hX'] with ω h hB hDg I hI n a₁ a₂ β₁ l1
  exact N78_SexFin.second_exists N78_SexSid.sideStep N78_SexMrk.markStep N78_SexFin.orderStep h.1 h.2.1 h.2.2 hB hDg (shift_marked hI n) l1

/-- **`first_lift_ae`** (`Cuts.lean`) in its words, from 77.1. -/
theorem first_lift_ae_of (h771 : TipStep) (p : PairParameters) (P : Measure DirectedPair) (hp : p.good)
    (hP : OrderedResampling p P) (δ : Decor) (hm : ∀ e, Measurable (δ e))
    (J : Measure DirectedPair) (hJ : ∃ A, J = P.restrict A) (e : Exp) (S : Source p J e) (s : ℝ) :
    ∀ᵐ ω ∂S.μ, Base e (S.X ω) (S.Γ ω) → DecorGood p e δ (S.X ω) (S.Γ ω) →
      ∀ I, E1Cut (obs e δ (S.X ω) (S.Γ ω)) (S.X ω) s I → ∃ n : ℤ, ∃ a₁ a₂ : ℝ, ∃ β₁ : ℝ → ℂ,
        Lifted (turn I n) false (S.X ω).1 a₁ a₂ β₁ ∧
        ∀ u ∈ Ioc (0:ℝ) 1, ∀ y ∈ Icc ((turn I n).force - fullTurn) (turn I n).force,
          β₁ u ≠ (y : ℂ) * Complex.I :=
  N78_FlfFin.first_lift_ae_of_single p P hp hP δ hm J hJ e S s (h771 p P hp hP s)

/-- **`second_exists_ae`** (`Cuts.lean`) in its words, from 77.1. -/
theorem second_exists_ae_of (h771 : TipStep) (p : PairParameters) (P : Measure DirectedPair) (hp : p.good)
    (hP : OrderedResampling p P) (δ : Decor) (hm : ∀ e, Measurable (δ e))
    (J : Measure DirectedPair) (hJ : ∃ A, J = P.restrict A) (e : Exp) (S : Source p J e) (s : ℝ) :
    ∀ᵐ ω ∂S.μ, Base e (S.X ω) (S.Γ ω) → DecorGood p e δ (S.X ω) (S.Γ ω) →
      ∀ I, E1Cut (obs e δ (S.X ω) (S.Γ ω)) (S.X ω) s I → ∀ n : ℤ, ∀ a₁ a₂ : ℝ, ∀ β₁ : ℝ → ℂ,
        Lifted (turn I n) false (S.X ω).1 a₁ a₂ β₁ → ∃ b₁ b₂ : ℝ, ∃ β₂ : ℝ → ℂ,
          Lifted (turn I n) true (S.X ω).2 b₁ b₂ β₂ :=
  second_exists_ae_single p P hp hP δ J hJ e S s (h771 p P hp hP s)

end IGBlueprint.Lib.N78_Ins
