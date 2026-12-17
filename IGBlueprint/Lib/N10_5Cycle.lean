import IGBlueprint.Lib.N10_5Band
import IGBlueprint.Lib.StrongMarkov

/-!
# Node 10.5, case (d): the bad phases and the restart

* `bad_growth`: **the growth of `G` while the group is not small** (`D ≥ q₀ Y`) is at most
  `2 D(0)/q₀` once `G ≥ 2 D(0)/q₀`, pathwise. There `Y ≤ D/q₀ ≤ D(0)/q₀ ≤ G/2`, so the left point
  is at distance at least `G/2` from the driver and moves at speed at most `4/G`, and the time and
  the right growth are bounded by `band_bound`. No estimate on the left point is needed.
* `hist_strong_markov_lintegral`: the strong Markov property of the killed history for
  functionals, weighted by a variable measurable at the stopping time.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N10_5

open N2_6

variable {nL nR : ℕ}

section Path

variable {Ω : Type*} {S : Proc Ω nL nR} {ω : Ω}

/-- **The growth of `G = P - M` while `D ≥ q₀ Y` and `G ≥ 2D(0)/q₀` is at most `2D(0)/q₀`.** -/
theorem bad_growth (h : S.Path ω) {i0 iP : Fin nR} (hi0 : ∀ i, i0 ≤ i) (hiP : ∀ i, i ≤ iP)
    (jM : Fin nL) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < S.ζ ω) {q0 : ℝ} (hq0 : 0 < q0)
    (hD0 : 0 < S.xR iP - S.xR i0) :
    (∫⁻ s in {s : ℝ | s ∈ Icc 0 (t : ℝ) ∧ q0 * (S.VR iP s.toNNReal ω - S.W s.toNNReal ω) ≤
        S.VR iP s.toNNReal ω - S.VR i0 s.toNNReal ω ∧
        2 * (S.xR iP - S.xR i0) / q0 ≤ S.VR iP s.toNNReal ω - S.VL jM s.toNNReal ω},
      ENNReal.ofReal (2 / (S.VR iP s.toNNReal ω - S.W s.toNNReal ω) +
        2 / (S.W s.toNNReal ω - S.VL jM s.toNNReal ω))) ≤
      ENNReal.ofReal (2 * (S.xR iP - S.xR i0) / q0) := by
  set D0 := S.xR iP - S.xR i0 with hD0def
  have hlt : ∀ s ∈ Icc (0 : ℝ) t, (s.toNNReal : ℝ≥0∞) < S.ζ ω := fun s hs =>
    lt_of_le_of_lt (ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 hs.2)) ht
  have hR0 : ∀ i, S.VR i 0 ω = S.xR i := h.2.2.1
  have hband := band_bound h hi0 hiP ht hq0 hD0
  -- the set is measurable
  have hAm : MeasurableSet {s : ℝ | s ∈ Icc 0 (t : ℝ) ∧
      q0 * (S.VR iP s.toNNReal ω - S.W s.toNNReal ω) ≤
        S.VR iP s.toNNReal ω - S.VR i0 s.toNNReal ω ∧
      2 * D0 / q0 ≤ S.VR iP s.toNNReal ω - S.VL jM s.toNNReal ω} := by
    have hsub : MapsTo (fun s : ℝ => s.toNNReal) (Icc 0 (t : ℝ))
        {u : ℝ≥0 | (u : ℝ≥0∞) < S.ζ ω} := fun s hs => hlt s hs
    have hW := h.2.2.2.1.comp continuous_real_toNNReal.continuousOn hsub
    have hP := (h.2.2.2.2.2.1 iP).comp continuous_real_toNNReal.continuousOn hsub
    have hV := (h.2.2.2.2.2.1 i0).comp continuous_real_toNNReal.continuousOn hsub
    have hM := (h.2.2.2.2.1 jM).comp continuous_real_toNNReal.continuousOn hsub
    have hc : ContinuousOn (fun s : ℝ => min (S.VR iP s.toNNReal ω - S.VR i0 s.toNNReal ω -
        q0 * (S.VR iP s.toNNReal ω - S.W s.toNNReal ω))
        (S.VR iP s.toNNReal ω - S.VL jM s.toNNReal ω - 2 * D0 / q0)) (Icc 0 (t : ℝ)) :=
      ContinuousOn.inf ((hP.sub hV).sub (continuousOn_const.mul (hP.sub hW)))
        ((hP.sub hM).sub continuousOn_const)
    have := hc.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Ici (a := (0 : ℝ)))
    refine this.measurableSet.congr ?_
    ext s
    simp only [mem_inter_iff, mem_preimage, mem_Ici, le_min_iff, mem_ofPred_eq, sub_nonneg]
  calc _ ≤ ∫⁻ s in {s : ℝ | s ∈ Icc 0 (t : ℝ) ∧
          q0 * (S.VR iP s.toNNReal ω - S.W s.toNNReal ω) ≤
            S.VR iP s.toNNReal ω - S.VR i0 s.toNNReal ω ∧
          2 * D0 / q0 ≤ S.VR iP s.toNNReal ω - S.VL jM s.toNNReal ω},
        ENNReal.ofReal (1 / q0) * ENNReal.ofReal (2 * q0 /
          (S.VR iP s.toNNReal ω - S.W s.toNNReal ω) + 2 * q0 ^ 2 / D0) := by
        refine setLIntegral_mono' hAm fun s hs => ?_
        obtain ⟨hsI, hq, hG⟩ := hs
        have hsζ := hlt s hsI
        set W := S.W s.toNNReal ω
        set V := S.VR i0 s.toNNReal ω
        set P := S.VR iP s.toNNReal ω
        set M := S.VL jM s.toNNReal ω
        have hDle : P - V ≤ D0 := by
          have := right_gap_le h (hi0 iP) (zero_le (a := s.toNNReal)) hsζ
          rw [hR0 iP, hR0 i0] at this
          exact this
        have hYle : P - W ≤ D0 / q0 := by
          rw [le_div_iff₀ hq0]; linarith
        have hWM : D0 / q0 ≤ W - M := by
          have e : 2 * D0 / q0 = 2 * (D0 / q0) := by ring
          linarith
        have hDq : 0 < D0 / q0 := div_pos hD0 hq0
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have e1 : 2 / (P - W) = 1 / q0 * (2 * q0 / (P - W)) := by
          rw [mul_div_assoc', one_div, show q0⁻¹ * (2 * q0) = 2 by field_simp]
        have e2 : 2 / (W - M) ≤ 1 / q0 * (2 * q0 ^ 2 / D0) := by
          rw [show 1 / q0 * (2 * q0 ^ 2 / D0) = 2 / (D0 / q0) by field_simp]
          exact div_le_div_of_nonneg_left zero_le_two hDq hWM
        rw [mul_add, e1]
        linarith
    _ ≤ ∫⁻ s in {s : ℝ | s ∈ Icc 0 (t : ℝ) ∧
          q0 * (S.VR iP s.toNNReal ω - S.W s.toNNReal ω) ≤
            S.VR iP s.toNNReal ω - S.VR i0 s.toNNReal ω},
        ENNReal.ofReal (1 / q0) * ENNReal.ofReal (2 * q0 /
          (S.VR iP s.toNNReal ω - S.W s.toNNReal ω) + 2 * q0 ^ 2 / D0) :=
        lintegral_mono_set fun s hs => ⟨hs.1, hs.2.1⟩
    _ = ENNReal.ofReal (1 / q0) * ∫⁻ s in {s : ℝ | s ∈ Icc 0 (t : ℝ) ∧
          q0 * (S.VR iP s.toNNReal ω - S.W s.toNNReal ω) ≤
            S.VR iP s.toNNReal ω - S.VR i0 s.toNNReal ω},
        ENNReal.ofReal (2 * q0 / (S.VR iP s.toNNReal ω - S.W s.toNNReal ω) + 2 * q0 ^ 2 / D0) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (1 / q0) * ENNReal.ofReal (2 * D0) := mul_le_mul' le_rfl hband
    _ = ENNReal.ofReal (2 * D0 / q0) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring

end Path

/-! ### The strong Markov property for functionals -/

section Restart

open InteractingSLE.LawUnique IGBlueprint.Lib.StageMarkov IGBlueprint.Lib.StrongMarkov

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {a : ℝ} {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ}

/-- **The strong Markov property of the killed history for functionals.** For a stopping time `T`,
an event `A ∈ 𝓕_T` inside `{0 < T < ζ}`, a weight `X` measurable for `𝓕_T` and a functional `f`
of histories, `E[X f(history after T); A] = E[X ∫ f d(histLaw at the positions at T); A]`. -/
theorem hist_strong_markov_lintegral (ha : 0 < a) {xL : Fin nL → ℝ} {xR : Fin nR → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {VL : Fin nL → ℝ≥0 → Ω → ℝ} {VR : Fin nR → ℝ≥0 → Ω → ℝ} {B : ℝ≥0 → Ω → ℝ}
    {ζ : Ω → ℝ≥0∞} (hE : InteractingSLE.IsIntegratedSLEEvolution a xL xR ρL ρR P 𝓕 W VL VR B ζ)
    (hW : Measurable (Function.uncurry W)) (hL : ∀ i, Measurable (Function.uncurry (VL i)))
    (hR : ∀ j, Measurable (Function.uncurry (VR j))) (hζ : Measurable ζ)
    {T : Ω → ℝ≥0} (hT : IsStoppingTime 𝓕 fun ω => (T ω : WithTop ℝ≥0)) (hTm : Measurable T)
    {A : Set Ω} (hA : MeasurableSet[hT.measurableSpace] A)
    (hAT : ∀ ω ∈ A, (T ω : ℝ≥0∞) < ζ ω ∧ 0 < T ω)
    {f : HistorySpace nL nR → ℝ≥0∞} (hf : Measurable f) {X : Ω → ℝ≥0∞}
    (hX : Measurable[hT.measurableSpace] X) :
    ∫⁻ ω in A, X ω * f (shiftHistAt W VL VR ζ T ω) ∂P =
      ∫⁻ ω in A, X ω * ∫⁻ x, f x ∂(histLaw a ρL ρR (startAtT W VL VR T ω)) ∂P := by
  have hm := hT.measurableSpace_le
  have hsh := measurable_shiftHistAt hW hL hR hζ hTm
  have hst := measurable_startAtT hW hL hR hTm
  have hκ : Measurable fun ω => histLaw a ρL ρR (startAtT W VL VR T ω) :=
    (measurable_histLaw ha).comp hst
  have hκf : Measurable fun ω => ∫⁻ x, f x ∂(histLaw a ρL ρR (startAtT W VL VR T ω)) :=
    (Measure.measurable_lintegral hf).comp hκ
  have hfs : Measurable fun ω => f (shiftHistAt W VL VR ζ T ω) := hf.comp hsh
  -- on every event of `𝓕_T` inside `A`
  have hset : ∀ C : Set Ω, MeasurableSet[hT.measurableSpace] C →
      ∫⁻ ω in A ∩ C, f (shiftHistAt W VL VR ζ T ω) ∂P =
        ∫⁻ ω in A ∩ C, ∫⁻ x, f x ∂(histLaw a ρL ρR (startAtT W VL VR T ω)) ∂P := by
    intro C hC
    have hAC : MeasurableSet[hT.measurableSpace] (A ∩ C) := hA.inter hC
    have hACm : MeasurableSet (A ∩ C) := hm _ hAC
    have heq : (P.restrict (A ∩ C)).map (shiftHistAt W VL VR ζ T) =
        (P.restrict (A ∩ C)).bind fun ω => histLaw a ρL ρR (startAtT W VL VR T ω) := by
      ext U hU
      rw [Measure.map_apply hsh hU, Measure.bind_apply hU hκ.aemeasurable,
        Measure.restrict_apply (hsh hU), inter_comm]
      exact hist_strong_markov_of_joint ha hE hW hL hR hζ hT hTm hAC
        (fun ω hω => hAT ω hω.1) hU
    rw [← lintegral_map hf hsh, heq, Measure.lintegral_bind hκ.aemeasurable hf.aemeasurable]
  -- as measures on `𝓕_T`
  have hν : ((P.restrict A).withDensity fun ω => f (shiftHistAt W VL VR ζ T ω)).trim hm =
      ((P.restrict A).withDensity fun ω =>
        ∫⁻ x, f x ∂(histLaw a ρL ρR (startAtT W VL VR T ω))).trim hm := by
    refine @Measure.ext _ hT.measurableSpace _ _ fun C hC => ?_
    rw [trim_measurableSet_eq hm hC, trim_measurableSet_eq hm hC,
      withDensity_apply _ (hm _ hC), withDensity_apply _ (hm _ hC),
      Measure.restrict_restrict (hm _ hC), inter_comm]
    exact hset C hC
  have h1 : ∫⁻ ω, X ω ∂(((P.restrict A).withDensity fun ω =>
      f (shiftHistAt W VL VR ζ T ω)).trim hm) = ∫⁻ ω, X ω ∂(((P.restrict A).withDensity fun ω =>
        ∫⁻ x, f x ∂(histLaw a ρL ρR (startAtT W VL VR T ω))).trim hm) := by rw [hν]
  rw [lintegral_trim hm hX, lintegral_trim hm hX,
    lintegral_withDensity_eq_lintegral_mul _ hfs (hX.mono hm le_rfl),
    lintegral_withDensity_eq_lintegral_mul _ hκf (hX.mono hm le_rfl)] at h1
  simp only [Pi.mul_apply] at h1
  calc ∫⁻ ω in A, X ω * f (shiftHistAt W VL VR ζ T ω) ∂P
      = ∫⁻ ω in A, f (shiftHistAt W VL VR ζ T ω) * X ω ∂P :=
        lintegral_congr fun ω => mul_comm _ _
    _ = ∫⁻ ω in A, (∫⁻ x, f x ∂(histLaw a ρL ρR (startAtT W VL VR T ω))) * X ω ∂P := h1
    _ = _ := lintegral_congr fun ω => mul_comm _ _

/-- **One step of the iteration.** If the functional has mean at most `c` under the law restarted
from every position reached at `T` on `A`, then the weighted mean after `T` is at most `c` times
the weight. -/
theorem hist_strong_markov_le (ha : 0 < a) {xL : Fin nL → ℝ} {xR : Fin nR → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {VL : Fin nL → ℝ≥0 → Ω → ℝ} {VR : Fin nR → ℝ≥0 → Ω → ℝ} {B : ℝ≥0 → Ω → ℝ}
    {ζ : Ω → ℝ≥0∞} (hE : InteractingSLE.IsIntegratedSLEEvolution a xL xR ρL ρR P 𝓕 W VL VR B ζ)
    (hW : Measurable (Function.uncurry W)) (hL : ∀ i, Measurable (Function.uncurry (VL i)))
    (hR : ∀ j, Measurable (Function.uncurry (VR j))) (hζ : Measurable ζ)
    {T : Ω → ℝ≥0} (hT : IsStoppingTime 𝓕 fun ω => (T ω : WithTop ℝ≥0)) (hTm : Measurable T)
    {A : Set Ω} (hA : MeasurableSet[hT.measurableSpace] A)
    (hAT : ∀ ω ∈ A, (T ω : ℝ≥0∞) < ζ ω ∧ 0 < T ω)
    {f : HistorySpace nL nR → ℝ≥0∞} (hf : Measurable f) {X : Ω → ℝ≥0∞}
    (hX : Measurable[hT.measurableSpace] X) {c : ℝ≥0∞}
    (hc : ∀ ω ∈ A, ∫⁻ x, f x ∂(histLaw a ρL ρR (startAtT W VL VR T ω)) ≤ c) :
    ∫⁻ ω in A, X ω * f (shiftHistAt W VL VR ζ T ω) ∂P ≤ c * ∫⁻ ω in A, X ω ∂P := by
  have hm := hT.measurableSpace_le
  rw [hist_strong_markov_lintegral ha hE hW hL hR hζ hT hTm hA hAT hf hX,
    ← lintegral_const_mul'' _ (hX.mono hm le_rfl).aemeasurable]
  refine setLIntegral_mono_ae ((hX.mono hm le_rfl).const_mul c).aemeasurable
    (ae_of_all _ fun ω hω => ?_)
  rw [mul_comm c]
  exact mul_le_mul' le_rfl (hc ω hω)

end Restart

end IGBlueprint.Lib.N10_5
