import IGBlueprint.Lib.N22_1FinPieces

/-!
# Node 22.1: the conditional law of the proper field at one stop

For a stop `τ` of the plane ray whose trace stays in a compact part of `O`, and a lift `M` of the
conditional mean which represents the mean of the ray lifted by `n`, there is a field `G` which is
grounded for the lifted ray and such that, on the event that the proper field matches `M`, the
characters of the proper field given the past at `τ` are those of a Green field off the trace with
mean `G` (`exists_key`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real ContDiff

namespace IGBlueprint.Lib.N22_1Fin

open IGBlueprint QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm
  IGBlueprint.Lib.N21_3 IGBlueprint.Lib.N21_3Fin

variable {U O : Window} {m : ℂ → ℝ} {p : Seed} {ν : Measure (PlanePair p)}

/-- the event that the proper field matches the lift `M` -/
def sel (M : PlanePair p → PlaneField) (x : PlanePair p × Fld U) : ℂ :=
  if lev M x = 0 then 1 else 0

theorem norm_sel (M : PlanePair p → PlaneField) (x : PlanePair p × Fld U) : ‖sel M x‖ ≤ 1 := by
  unfold sel
  by_cases h : lev M x = 0
  · rw [ite_eq_left h, norm_one]
  · rw [ite_eq_right h, norm_zero]; exact zero_le_one

theorem aesm_ind {Ω : Type} {F : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {w : Ω → ℂ} (hw : AEStronglyMeasurable[F] w P) {S : Set Ω} (hS : MeasurableSet[F] S) :
    AEStronglyMeasurable[F] (S.indicator w) P := by
  refine ⟨S.indicator (hw.mk w), ?_, ?_⟩
  · have h : Measurable[F] (S.indicator (hw.mk w)) :=
      hw.stronglyMeasurable_mk.measurable.indicator hS
    exact h.stronglyMeasurable
  · filter_upwards [hw.ae_eq_mk] with x hx
    by_cases h1 : x ∈ S
    · rw [indicator_of_mem h1, indicator_of_mem h1, hx]
    · rw [indicator_of_notMem h1, indicator_of_notMem h1]

section Key

variable (hp : p.good) (hJ : PlanePrescription p ν) (hsnd : ν.map Prod.snd = wpField p.r)
  (hU : properData U m) (hOU : insideCompactly O U) (h0 : (0 : ℂ) ∈ points O)
include hp hU hOU h0 hsnd hJ

theorem aesm_sel {τ : PlaneRay → ℝ} {M : PlanePair p → PlaneField} {n : PlanePair p → ℤ}
    (h : StopData ν τ M n) : AEStronglyMeasurable (sel (U := U) M) (paste ν hp hU O) := by
  have hlev := aem_lev (U := U) hp hJ hsnd hU hOU ⟨0, h0⟩ h
  have h1 : Measurable fun j : ℤ => if j = 0 then (1 : ℂ) else 0 := measurable_of_countable _
  exact (h1.comp_aemeasurable hlev).aestronglyMeasurable

/-- **The conditional characters at one stop.** -/
theorem key_char {K : Set ℂ} (hK : IsCompact K) (hKne : (interior K).Nonempty)
    (hKO : K ⊆ points O) {ψ : ℂ → ℝ} (hψ : plateau (points O) U ψ 1) {τ : PlaneRay → ℝ}
    {M : PlanePair p → PlaneField} {n : PlanePair p → ℤ} (h : StopData ν τ M n)
    (hτ : ∀ᵐ x ∂ν, x.1.trace (τ x.1) ⊆ K) {G : PlanePair p → Fld U}
    (hG : ∀ᵐ x ∂ν, IsGrd (x.1.addIndex (n x)) p (τ x.1) m (pl_smooth hψ) (M x) (G x))
    (φ : Test U) :
    AEStronglyMeasurable[Fst ν τ] (fun x => G x φ) ν ∧
    AEStronglyMeasurable[Fst ν τ] (fun x => greenCov (points U \ x.1.trace (τ x.1)) φ φ) ν ∧
    ∀ w : PlanePair p → ℂ, AEStronglyMeasurable[Fst ν τ] w ν → (∃ C, ∀ᵐ x ∂ν, ‖w x‖ ≤ C) →
      ∫ x, cis (x.2 φ) * (w x.1 * sel M x) ∂paste ν hp hU O =
        ∫ x, charGaussian (G x.1 φ) (greenCov (points U \ x.1.1.trace (τ x.1.1)) φ φ) *
          (w x.1 * sel M x) ∂paste ν hp hU O := by
  have := hJ.1
  have := paste_prob hp hJ hsnd hU hOU ⟨0, h0⟩
  have hO : (points O).Nonempty := ⟨0, h0⟩
  have hOU' : points O ⊆ points U := subset_closure.trans hOU.2
  have hfst := paste_fst hp hJ hsnd hU hOU hO
  have hF := fst_le (ν := ν) τ
  obtain ⟨P⟩ := exists_pieces hp hJ hU hOU hK hKO h hτ φ
  have hlim := piece_lim hp hJ hU hOU hKO hψ h hτ P
  have hvm : ∀ k, AEStronglyMeasurable[Fst ν τ] (P.val m M k) ν := fun k => by
    refine AEStronglyMeasurable.add ?_ ?_
    · exact aesm_index (P.mι k) fun j => mean_aesm (F := hist τ) h.green (P.χ k j)
    · exact aesm_index (f := fun j (_ : PlanePair p) => ∫ z, m z * toW U (P.ξ k j) z) (P.mι k)
        fun j => aestronglyMeasurable_const
  have hem : ∀ k, AEStronglyMeasurable[Fst ν τ] (fun x => P.ex k (P.ι k x)) ν := fun k =>
    aesm_index (f := fun j (_ : PlanePair p) => P.ex k j) (P.mι k)
      fun j => aestronglyMeasurable_const
  refine ⟨aesm_of_tendsto hvm ?_, ?_, fun w hw hC => ?_⟩
  · filter_upwards [hlim, hG] with x h1 h2 using h1.2.2 _ h2
  · have h1 : AEStronglyMeasurable[Fst ν τ]
        (fun x => -(greenCov (points U \ x.1.trace (τ x.1)) φ φ / 2)) ν :=
      aesm_of_tendsto hem (hlim.mono fun x h1 => h1.1)
    refine (h1.const_mul (-2)).congr (Eventually.of_forall fun x => ?_)
    show -2 * -(greenCov (points U \ x.1.trace (τ x.1)) φ φ / 2) = _
    ring
  obtain ⟨C, hC⟩ := hC
  have hwQ : AEStronglyMeasurable (fun x : PlanePair p × Fld U => w x.1) (paste ν hp hU O) :=
    ((hw.mono hF).mono_ac hfst).comp_measurable measurable_fst
  have hCQ := ae_of_ae_map measurable_fst.aemeasurable (hfst.ae_le hC)
  have hsel := aesm_sel hp hJ hsnd hU hOU h0 h
  let WW : PlanePair p × Fld U → ℂ := fun x => w x.1 * sel M x
  have hWm : AEStronglyMeasurable WW (paste ν hp hU O) := hwQ.mul hsel
  have hWC : ∀ᵐ x ∂paste ν hp hU O, ‖WW x‖ ≤ C := hCQ.mono fun x hx => by
    show ‖w x.1 * sel M x‖ ≤ C
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (norm_sel M x)).trans hx
  have hcism : ∀ φ : Test U, AEStronglyMeasurable (fun x : PlanePair p × Fld U => cis (x.2 φ))
      (paste ν hp hU O) := fun φ =>
    ((N21_2Fin.measurable_cis_pair φ).comp measurable_snd).aestronglyMeasurable
  -- the pieces inserted
  let R : ℕ → PlanePair p × Fld U → ℂ := fun k x => (Real.exp (P.ex k (P.ι k x.1)) : ℂ) *
    cis (x.2 (toW U (P.χ k (P.ι k x.1)) + toW U (P.ξ k (P.ι k x.1))))
  have hιQ : ∀ k, Measurable fun x : PlanePair p × Fld U => P.ι k x.1 := fun k =>
    ((P.mι k).mono hF le_rfl).comp measurable_fst
  have hRm : ∀ k, AEStronglyMeasurable (R k) (paste ν hp hU O) := fun k => by
    exact aesm_index (F := inferInstance) (f := fun j (x : PlanePair p × Fld U) =>
      (Real.exp (P.ex k j) : ℂ) * cis (x.2 (toW U (P.χ k j) + toW U (P.ξ k j)))) (hιQ k)
      fun j => (hcism _).const_mul _
  have hRb : ∀ k, ∀ᵐ x ∂paste ν hp hU O, ‖R k x‖ ≤ Real.exp 2 := fun k => by
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable (hfst.ae_le hlim)] with x hx
    show ‖_ * _‖ ≤ _
    rw [norm_mul, norm_cis1, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos
      (Real.exp_pos _)]
    exact Real.exp_le_exp.2 (hx.2.1 k)
  have hRW : ∀ k, ∀ᵐ x ∂paste ν hp hU O, ‖R k x * WW x‖ ≤ Real.exp 2 * C := fun k => by
    filter_upwards [hRb k, hWC] with x h1 h2
    rw [norm_mul]
    exact mul_le_mul h1 h2 (norm_nonneg _) (Real.exp_pos _).le
  have hint1 : Integrable (fun x : PlanePair p × Fld U => cis (x.2 φ) * WW x) (paste ν hp hU O) :=
    Integrable.of_bound ((hcism φ).mul hWm) C (hWC.mono fun x hx => by
      rw [norm_mul, norm_cis1, one_mul]; exact hx)
  have claim1 : ∀ k, ∫ x, cis (x.2 φ) * WW x ∂paste ν hp hU O =
      ∫ x, R k x * WW x ∂paste ν hp hU O := fun k => by
    refine integral_fibers (hιQ k) hint1
      (Integrable.of_bound ((hRm k).mul hWm) _ (hRW k)) fun j => ?_
    have hj : MeasurableSet {x : PlanePair p × Fld U | P.ι k x.1 = j} := hιQ k
      (measurableSet_singleton j)
    let w' : PlanePair p → ℂ := {x | P.ι k x = j}.indicator w
    have hS : MeasurableSet[Fst ν τ] {x | P.ι k x = j} := P.mι k (measurableSet_singleton j)
    have hw' : AEStronglyMeasurable[Fst ν τ] w' ν := aesm_ind hw hS
    have hC' : ∀ᵐ x ∂ν, ‖w' x‖ ≤ C := hC.mono fun x hx =>
      (norm_indicator_le_norm_self _ _).trans hx
    have hθ : ∀ᵐ x ∂ν, w' x ≠ 0 → tsupport (P.θ k j).1 ⊆ x.1.outside (τ x.1) := by
      filter_upwards [P.good] with x hx hne
      have h1 : P.ι k x = j := by
        by_contra h1
        exact hne (indicator_of_notMem (show x ∉ {x | P.ι k x = j} from h1) _)
      rw [← h1]; exact (hx k).1
    have h1 := paste_sel hp hJ hsnd hU hOU hO h0 hK hKne hKO h hτ hw' hC' (P.θ k j) hθ
      (toW U (P.χ k j) + toW U (P.ξ k j)) 0
    rw [← P.sum k j] at h1
    have e1 : ∀ g : PlanePair p × Fld U → ℂ, ∫ x in {x : PlanePair p × Fld U | P.ι k x.1 = j},
        g x * WW x ∂paste ν hp hU O = ∫ x, g x * (w' x.1 * if lev M x = 0 then 1 else 0)
          ∂paste ν hp hU O := fun g => by
      rw [← integral_indicator hj]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      show indicator _ _ x = g x * (w' x.1 * if lev M x = 0 then 1 else 0)
      by_cases hx : P.ι k x.1 = j
      · rw [indicator_of_mem (show x ∈ {x : PlanePair p × Fld U | P.ι k x.1 = j} from hx)]
        rw [show w' x.1 = w x.1 from indicator_of_mem (show x.1 ∈ {x | P.ι k x = j} from hx) _]
        rfl
      · rw [indicator_of_notMem (show x ∉ {x : PlanePair p × Fld U | P.ι k x.1 = j} from hx)]
        rw [show w' x.1 = 0 from indicator_of_notMem (show x.1 ∉ {x | P.ι k x = j} from hx) _]
        ring
    refine (e1 fun x => cis (x.2 φ)).trans (h1.trans ?_)
    rw [← integral_const_mul]
    refine Eq.trans ?_ (setIntegral_congr_fun (f := fun x => ((Real.exp (P.ex k j) : ℂ) *
      cis (x.2 (toW U (P.χ k j) + toW U (P.ξ k j)))) * WW x) hj fun x hx => ?_)
    · refine Eq.trans ?_ (e1 fun x => (Real.exp (P.ex k j) : ℂ) *
        cis (x.2 (toW U (P.χ k j) + toW U (P.ξ k j)))).symm
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      exact (mul_assoc _ _ _).symm
    · show _ = R k x * WW x
      simp only [R]
      rw [show P.ι k x.1 = j from hx]
  -- the limit
  have hchi := lim_chi hp hJ h (χ := P.χ) P.mι (P.good.mono fun x hx k => (hx k).2)
  have hxi := lim_xi hU (ξ := fun k j => toW U (P.ξ k j)) fun k j => by
    rw [coe_toW (P.sξ k j)]; exact P.gξ k j
  have hxiQ : ∀ᵐ x ∂paste ν hp hU O, ∀ ι : ℕ → ℕ, Tendsto (fun k =>
      x.2 (toW U (P.ξ k (ι k))) - ∫ z, m z * toW U (P.ξ k (ι k)) z) atTop (𝓝 0) := by
    rw [← paste_snd hp hJ hsnd hU hOU hO] at hxi
    exact ae_of_ae_map measurable_snd.aemeasurable hxi
  have hlimR : ∀ᵐ x ∂paste ν hp hU O, Tendsto (fun k => R k x * WW x) atTop
      (𝓝 (charGaussian (G x.1 φ) (greenCov (points U \ x.1.1.trace (τ x.1.1)) φ φ) * WW x)) := by
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable (hfst.ae_le hlim),
      ae_of_ae_map measurable_fst.aemeasurable (hfst.ae_le hG),
      ae_of_ae_map measurable_fst.aemeasurable (hfst.ae_le hchi), hxiQ,
      lev_spec hp hJ hsnd hU hOU hO h0 h] with x h1 h2 h3 h4 h5
    obtain ⟨l, hl, hlev, -⟩ := h5
    by_cases hx0 : lev M x = 0
    · refine Tendsto.mul_const _ ?_
      have h6 : Tendsto (fun k => x.2 (toW U (P.χ k (P.ι k x.1)) + toW U (P.ξ k (P.ι k x.1))))
          atTop (𝓝 (G x.1 φ)) := by
        have h7 := ((h1.2.2 _ h2).add h3).add (h4 fun k => P.ι k x.1)
        rw [add_zero, add_zero] at h7
        refine h7.congr fun k => ?_
        have h8 := hl _ (P.sχ k (P.ι k x.1))
        rw [hx0] at hlev
        have h9 : (l : ℝ) = -(nIdx p.r (fun k => dif Prod.snd M (nearTest k) x.1) : ℝ) := by
          have : l = -(nIdx p.r fun k => dif Prod.snd M (nearTest k) x.1) := by omega
          exact_mod_cast this
        rw [map_add, h8, h9]
        unfold Pieces.val rest dif
        ring
      have h10 := ((Complex.continuous_ofReal.comp Real.continuous_exp).tendsto _).comp h1.1
      have h11 := (continuous_cis'.tendsto _).comp h6
      refine (h10.mul h11).trans_eq ?_
      congr 1
      show ((Real.exp _ : ℝ) : ℂ) * cis _ = charGaussian _ _
      unfold cis charGaussian
      rw [Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      push_cast; ring
    · have : WW x = 0 := by
        show w x.1 * sel M x = 0
        unfold sel; rw [ite_eq_right hx0, mul_zero]
      simp only [this, mul_zero]
      exact tendsto_const_nhds
  have h9 := tendsto_integral_of_dominated_convergence (fun _ => Real.exp 2 * C)
    (fun k => (hRm k).mul hWm) (integrable_const _) hRW hlimR
  refine tendsto_nhds_unique ?_ h9
  refine tendsto_const_nhds.congr fun k => ?_
  exact claim1 k

end Key

end IGBlueprint.Lib.N22_1Fin
