import IGBlueprint.Lib.N29_8FinProc

/-!
# Node 29.8: the mean process and the exterior covariance

`Fib.meanProc`, `Fib.extCov`: the two hypotheses of node 29.4 on the field, from the conditional law at rational ray
times.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N29_8Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_4Fin

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {J : ℚ → MeasurableSpace Ω}
  {I : Ω → Set ℝ} {Z : Ω → ℝ → ℂ} {f : Ω → HField} {q b : ℝ} {w : Word} {W : Ω → ℝ≥0 → ℝ} {M : ℚ → Ω → HField}

/-- A conditional expectation read off set integrals over the events inside a known event. -/
theorem cond_on [IsFiniteMeasure P] {G : MeasurableSpace Ω} (hG : G ≤ mΩ) {E : Set Ω} (hE : MeasurableSet[G] E) {Y g g' : Ω → ℝ}
    (hY : Integrable Y P) (hg' : Measurable[G] g') (hgg : ∀ᵐ ω ∂P, ω ∈ E → g' ω = g ω) (hi : IntegrableOn g E P)
    (hint : ∀ S, MeasurableSet[G] S → S ⊆ E → ∫ ω in S, g ω ∂P = ∫ ω in S, Y ω ∂P) :
    ∀ᵐ ω ∂P, ω ∈ E → condExp G P Y ω = g ω := by
  have hEm := hG _ hE
  have h0 : Integrable (E.indicator g') P := by
    rw [integrable_indicator_iff hEm]
    exact hi.congr ((ae_restrict_iff' hEm).2 (hgg.mono fun ω h1 h2 => (h1 h2).symm))
  have h1 : E.indicator g' =ᵐ[P] condExp G P (E.indicator Y) := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hG (hY.indicator hEm) (fun _ _ _ => h0.integrableOn) (fun S hS _ => ?_)
      (hg'.indicator hE).stronglyMeasurable.aestronglyMeasurable
    rw [setIntegral_indicator hEm, setIntegral_indicator hEm, ← hint _ (hS.inter hE) inter_subset_right]
    exact setIntegral_congr_ae ((hG _ hS).inter hEm) (hgg.mono fun ω h1 h2 => h1 h2.2)
  filter_upwards [h1, condExp_indicator hY hE, hgg] with ω h2 h3 h4 h5
  rw [← h4 h5]
  rw [h3, indicator_of_mem h5, indicator_of_mem h5] at h2
  exact h2.symm

section
variable (h : Fib P J I Z f q w b W M) [IsProbabilityMeasure P] (hw : w.legal)
include h hw

/-- **First two moments over known events on which the test survives.** -/
theorem Fib.mom_int (u : ℝ≥0) {φ : HTest} (hL : MemLp (fun ω => f ω φ) 2 P) {S : Set Ω}
    (hS : MeasurableSet[obsF h.obs u] S) (hs : ∀ ω ∈ S, (pth I Z ω).survives φ u) :
    IntegrableOn (fun ω => Mm I Z q w b W ω u φ) S P ∧
    IntegrableOn (fun ω => Mm I Z q w b W ω u φ ^ 2 + Vv I Z u φ ω) S P ∧
    ∫ ω in S, Mm I Z q w b W ω u φ ∂P = ∫ ω in S, f ω φ ∂P ∧
    ∫ ω in S, (Mm I Z q w b W ω u φ ^ 2 + Vv I Z u φ ω) ∂P = ∫ ω in S, f ω φ ^ 2 ∂P := by
  obtain ⟨m, v, hm, hv, he⟩ := h.mom_meas hw u φ
  have hle := (obsF h.obs).le u
  have hSm : MeasurableSet S := hle _ hS
  have he' : ∀ᵐ ω ∂P.restrict S, m ω = Mm I Z q w b W ω u φ ∧ v ω = Vv I Z u φ ω :=
    (ae_restrict_iff' hSm).2 (he.mono fun ω h1 h2 => h1 (hs ω h2))
  refine mix_moments (hL.restrict S) ⟨m, hm.mono hle le_rfl, he'.mono fun ω h1 => h1.1.symm⟩
    ⟨v, hv.mono hle le_rfl, he'.mono fun ω h1 => h1.2.symm⟩ ?_ fun l => ?_
  · refine (ae_restrict_iff' hSm).2 (ae_of_all _ fun ω h1 => ?_)
    exact green_nonneg (ext_open (h.val ω) u) (ext_sub_H (h.val ω) u) φ (hs ω h1)
  · have hT : ST (obsF h.obs) fun _ => u := isStoppingTime_const _ u
    have h1 := h.law_at hw hT (S := S) (by
      rw [IsStoppingTime.measurableSpace_const]; exact hS) (l • φ) fun ω h2 => surv_smul (hs ω h2) l
    simp only [h.ch_smul] at h1
    rw [← h1]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    show _ = cis (f ω (l • φ))
    rw [map_smul, smul_eq_mul]

/-- **The force mean is the conditional mean.** -/
theorem Fib.meanProc (hL : ∀ φ : HTest, MemLp (fun ω => f ω φ) 2 P) :
    IsMeanProcess P (obsF h.obs) (pth I Z) f (Mm I Z q w b W) := by
  intro u φ
  obtain ⟨m, v, hm, -, he⟩ := h.mom_meas hw u φ
  have hE := h.surv_F u φ
  have h1 := cond_on ((obsF h.obs).le u) hE ((hL φ).integrable one_le_two) hm (g := fun ω => Mm I Z q w b W ω u φ)
    (he.mono fun ω h1 h2 => (h1 h2).1) (h.mom_int hw u (hL φ) hE fun ω h2 => h2).1
    fun S hS hSE => (h.mom_int hw u (hL φ) hS fun ω h2 => hSE h2).2.2.1
  filter_upwards [h1] with ω h2 h3
  exact (h2 h3).symm

/-- The conditional second moments. -/
theorem Fib.secMom (hL : ∀ φ : HTest, MemLp (fun ω => f ω φ) 2 P) (u : ℝ≥0) (φ : HTest) :
    ∀ᵐ ω ∂P, (pth I Z ω).survives φ u → condExp (obsF h.obs u) P (fun ω => f ω φ ^ 2) ω =
      Mm I Z q w b W ω u φ ^ 2 + Vv I Z u φ ω := by
  obtain ⟨m, v, hm, hv, he⟩ := h.mom_meas hw u φ
  have hE := h.surv_F u φ
  exact cond_on ((obsF h.obs).le u) hE (hL φ).integrable_sq ((hm.pow_const 2).add hv)
    (g := fun ω => Mm I Z q w b W ω u φ ^ 2 + Vv I Z u φ ω)
    (he.mono fun ω h1 h2 => by
      show m ω ^ 2 + v ω = _
      rw [(h1 h2).1, (h1 h2).2]) (h.mom_int hw u (hL φ) hE fun ω h2 => h2).2.1
    fun S hS hSE => (h.mom_int hw u (hL φ) hS fun ω h2 => hSE h2).2.2.2

/-- **The exterior covariance is the conditional covariance.** -/
theorem Fib.extCov (hL : ∀ φ : HTest, MemLp (fun ω => f ω φ) 2 P) :
    ExteriorCovariance P (obsF h.obs) (pth I Z) f (Mm I Z q w b W) := by
  intro u φ ψ
  have i1 := (hL φ).integrable_sq
  have i2 := (hL ψ).integrable_sq
  have i3 := (hL (φ + ψ)).integrable_sq
  have e : (fun y => f y φ * f y ψ) =
      (2 : ℝ)⁻¹ • ((fun y => f y (φ + ψ) ^ 2) - ((fun y => f y φ ^ 2) + fun y => f y ψ ^ 2)) := by
    funext y
    simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, map_add, smul_eq_mul]; ring
  filter_upwards [h.secMom hw hL u φ, h.secMom hw hL u ψ, h.secMom hw hL u (φ + ψ),
    condExp_smul (m := obsF h.obs u) (μ := P) (2 : ℝ)⁻¹
      ((fun y => f y (φ + ψ) ^ 2) - ((fun y => f y φ ^ 2) + fun y => f y ψ ^ 2)),
    condExp_sub (m := obsF h.obs u) i3 (i1.add i2), condExp_add (m := obsF h.obs u) i1 i2]
    with ω h1 h2 h3 h4 h5 h6 h7 h8
  rw [e, h4, Pi.smul_apply, h5, Pi.sub_apply, h6, Pi.add_apply, h1 h7, h2 h8, h3 (surv_add h7 h8),
    h.mm_add ω h7 h8, h.vv_add, smul_eq_mul]
  ring

end

end IGBlueprint.Lib.N29_8Fin
