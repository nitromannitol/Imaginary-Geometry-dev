import IGBlueprint.Lib.N21_1PairMarkedCond
import IGBlueprint.Lib.N21_1PairExtendedPath

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal Real

namespace IGBlueprint.Lib.N21_1Pair

/-- Extra mark velocities are globally bounded Lipschitz extensions of
the cotangents away from their poles. Their contribution to the driver
is the scalar drift. -/
structure MarkedPairDrifts (ι : Type*) [Fintype ι] where
  driver : MarkedPairState ι → ℝ
  marks : MarkedPairState ι → (ι → ℝ)
  Ldriver : ℝ≥0
  Lmarks : ℝ≥0
  Mdriver : ℝ≥0
  Mmarks : ℝ≥0
  driver_lip : LipschitzWith Ldriver driver
  marks_lip : LipschitzWith Lmarks marks
  driver_bound : ∀ v, |driver v| ≤ Mdriver
  marks_bound : ∀ v, ‖marks v‖ ≤ Mmarks

/-- The extended original-clock double-contact equations including all
remaining lifted angles. Only the two adjacent nonnegative gaps have
singular drift. -/
structure MarkedPairPath {ι : Type*} [Fintype ι] (q μ l r : ℝ) (rem : ℝ → ℝ)
    (dr : MarkedPairDrifts ι) (B : Angle) (V : ℝ≥0 → MarkedPairState ι) (T : ℝ≥0) : Prop where
  nonneg : ∀ t ≤ T, 0 ≤ (V t).1 ∧ 0 ≤ (V t).2.1
  pos : ∀ᵐ u ∂volume.restrict (Icc 0 (T:ℝ)), 0 < (V u.toNNReal).1 ∧ 0 < (V u.toNNReal).2.1
  intX : IntervalIntegrable (fun u : ℝ => ((V u.toNNReal).1)⁻¹) volume 0 T
  intY : IntervalIntegrable (fun u : ℝ => ((V u.toNNReal).2.1)⁻¹) volume 0 T
  eq : ∀ t ≤ T,
    let I := ∫ u in (0:ℝ)..t, 2/(V u.toNNReal).1+rem (V u.toNNReal).1
    let J := ∫ u in (0:ℝ)..t, 2/(V u.toNNReal).2.1+rem (V u.toNNReal).2.1
    let K := ∫ u in (0:ℝ)..t, dr.driver (V u.toNNReal)
    (V t).1 = (V 0).1+Real.sqrt q*B t+q*μ*t+(1+r/2)*I-l/2*J+K ∧
    (V t).2.1 = (V 0).2.1-Real.sqrt q*B t-q*μ*t+(1+l/2)*J-r/2*I-K ∧
    (V t).2.2.1 = (V 0).2.2.1+Real.sqrt q*B t+q*μ*t+r/2*I-l/2*J+K ∧
    (V t).2.2.2 = (V 0).2.2.2+∫ u in (0:ℝ)..t, dr.marks (V u.toNNReal)

/-- A finite restriction preserves the marked equations. -/
theorem MarkedPairPath.restrict {ι : Type*} [Fintype ι] {q μ l r : ℝ} {rem : ℝ → ℝ}
    {dr : MarkedPairDrifts ι} {B : Angle} {V : ℝ≥0 → MarkedPairState ι} {T S : ℝ≥0}
    (h : MarkedPairPath q μ l r rem dr B V T) (hS : S ≤ T) :
    MarkedPairPath q μ l r rem dr B V S := by
  have hsub : uIcc (0:ℝ) (S:ℝ) ⊆ uIcc 0 (T:ℝ) := by
    rw [uIcc_of_le (show 0 ≤ (S:ℝ) from S.2),uIcc_of_le (show 0 ≤ (T:ℝ) from T.2)]
    exact Icc_subset_Icc_right (NNReal.coe_le_coe.2 hS)
  exact ⟨fun t ht => h.nonneg t (ht.trans hS),
    ae_mono (Measure.restrict_mono (Icc_subset_Icc_right (NNReal.coe_le_coe.2 hS)) le_rfl) h.pos,
    h.intX.mono_set hsub,h.intY.mono_set hsub,fun t ht => h.eq t (ht.trans hS)⟩

/-- The extra smooth driver primitive can be included in the driving
path for deterministic width estimates. The original-clock Brownian
input remains unchanged in the stochastic marked equations. -/
theorem MarkedPairPath.toExtendedPairPath {ι : Type*} [Fintype ι] {q μ l r : ℝ} (hq : 0 < q)
    {rem : ℝ → ℝ} {dr : MarkedPairDrifts ι} {B : Angle} {V : ℝ≥0 → MarkedPairState ι} {T : ℝ≥0}
    (h : MarkedPairPath q μ l r rem dr B V T) :
    ExtendedPairPath q μ l r rem
      (fun t => B t+(∫ u in (0:ℝ)..t, dr.driver (V u.toNNReal))/Real.sqrt q)
      (fun t => (V t).1) (fun t => (V t).2.1) (fun t => (V t).2.2.1) T := by
  refine ⟨h.nonneg,h.pos,h.intX,h.intY,?_⟩
  intro t ht
  obtain ⟨hx,hy,hw,_⟩ := h.eq t ht
  have hne := (Real.sqrt_pos.2 hq).ne'
  dsimp only at hx hy hw ⊢
  have he : Real.sqrt q*(B t+(∫ u in (0:ℝ)..t, dr.driver (V u.toNNReal))/Real.sqrt q) =
      Real.sqrt q*B t+(∫ u in (0:ℝ)..t, dr.driver (V u.toNNReal)) := by rw [mul_add,mul_div_cancel₀ _ hne]
  rw [he]
  exact ⟨by rw [hx]; ring,by rw [hy]; ring,by rw [hw]; ring⟩

/-- The deterministic clock-width growth survives every bounded smooth
additional drift. -/
theorem MarkedPairPath.width_growth {ι : Type*} [Fintype ι] {q μ l r : ℝ} (hq : 0 < q)
    {rem : ℝ → ℝ} {dr : MarkedPairDrifts ι} {B : Angle} {V : ℝ≥0 → MarkedPairState ι} {T : ℝ≥0}
    (h : MarkedPairPath q μ l r rem dr B V T) (hV : Continuous V) (hRc : Continuous rem)
    (hRp : ∀ x > 0, 1/x ≤ 2/x+rem x) (t : ℝ≥0) (ht : t ≤ T) :
    ((V 0).1+(V 0).2.1)^2+8*(t:ℝ) ≤ ((V t).1+(V t).2.1)^2 ∧ (V 0).1+(V 0).2.1 ≤ (V t).1+(V t).2.1 :=
  (h.toExtendedPairPath hq).width_growth hV.fst hV.snd.fst hRc hRp t ht

end IGBlueprint.Lib.N21_1Pair
