import IGBlueprint.Lib.N19_4FinSup
import MoT.S04B3AB

/-!
# 4.B3a, part C: the harmonic function `x^{1-2a}`, stopped in a band

`x^p`, `p = 1 - 2a`, is harmonic for the Bessel process of drift `a`. `stopped`: Itô's formula in expectation between the times `1/2` and `1`,
stopped when the path leaves `[ε, N]`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open InteractingSLE InteractingSLE.Bessel InteractingSLE.LocalTime
open scoped NNReal ENNReal

namespace MoT.S04B3A

/-- A `C²` function which is `x^p` on `[ε, ∞)`. -/
theorem exists_test (p : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ f f' f'' : ℝ → ℝ, (∀ x, HasDerivAt f (f' x) x) ∧ (∀ x, HasDerivAt f' (f'' x) x) ∧
    Continuous f'' ∧ ∀ x, ε ≤ x → f x = x ^ p ∧ f' x = p * x ^ (p - 1) ∧ f'' x = p * (p - 1) * x ^ (p - 2) := by
  set g : ℝ → ℝ := fun x => p * (p - 1) * (max x ε) ^ (p - 2) with hg
  have cg : Continuous g := continuous_const.mul
    ((continuous_id.max continuous_const).rpow_const fun x => Or.inl (hε.trans_le (le_max_right _ _)).ne')
  set f1 : ℝ → ℝ := fun x => p * ε ^ (p - 1) + ∫ y in ε..x, g y with hf1
  have d1 : ∀ x, HasDerivAt f1 (g x) x := fun x => (cg.integral_hasStrictDerivAt ε x).hasDerivAt.const_add _
  have c1 : Continuous f1 := continuous_iff_continuousAt.2 fun x => (d1 x).continuousAt
  set f0 : ℝ → ℝ := fun x => ε ^ p + ∫ y in ε..x, f1 y with hf0
  have d0 : ∀ x, HasDerivAt f0 (f1 x) x := fun x => (c1.integral_hasStrictDerivAt ε x).hasDerivAt.const_add _
  have e1 : ∀ x, ε ≤ x → f1 x = p * x ^ (p - 1) := fun x hx => by
    have : ∫ y in ε..x, g y = p * x ^ (p - 1) - p * ε ^ (p - 1) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y => p * y ^ (p - 1)) (fun y hy => ?_) (cg.intervalIntegrable _ _)
      rw [uIcc_of_le hx] at hy
      have := (Real.hasDerivAt_rpow_const (x := y) (p := p - 1) (Or.inl (hε.trans_le hy.1).ne')).const_mul p
      refine this.congr_deriv ?_
      show _ = p * (p - 1) * (max y ε) ^ (p - 2)
      rw [max_eq_left hy.1, show p - 1 - 1 = p - 2 by ring]; ring
    simp only [hf1, this]; ring
  have e0 : ∀ x, ε ≤ x → f0 x = x ^ p := fun x hx => by
    have : ∫ y in ε..x, f1 y = x ^ p - ε ^ p := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y => y ^ p) (fun y hy => ?_) (c1.intervalIntegrable _ _)
      rw [uIcc_of_le hx] at hy
      rw [e1 y hy.1]
      exact Real.hasDerivAt_rpow_const (Or.inl (hε.trans_le hy.1).ne')
    simp only [hf0, this]; ring
  exact ⟨f0, f1, g, d0, d1, cg, fun x hx => ⟨e0 x hx, e1 x hx, by simp only [hg, max_eq_left hx]⟩⟩

/-- The path cut off to `[ε, N]`. -/
def cut (ε N x : ℝ) : ℝ := max ε (min x N)

theorem cut_eq {ε N x : ℝ} (h1 : ε ≤ x) (h2 : x ≤ N) : cut ε N x = x := by rw [cut, min_eq_left h2, max_eq_right h1]

theorem cut_mem {ε N : ℝ} (h : ε ≤ N) (x : ℝ) : cut ε N x ∈ Icc ε N := ⟨le_max_left _ _, max_le h (min_le_right _ _)⟩

/-- The first of the two times. -/
def hf : ℝ≥0 := 1 / 2

theorem hf_le : hf ≤ 1 := by rw [hf]; exact half_le_self zero_le_one

theorem hf_pos : 0 < hf := by rw [hf]; positivity

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

/-- The event that the path stays in `[ε, N]` from `1/2` to `u`, for paths in `G`. -/
def band (X : ℝ≥0 → Ω → ℝ) (G : Set Ω) (ε N : ℝ) (u : ℝ≥0) : Set Ω := {ω | hf ≤ u → ω ∈ G ∧ ∀ r ∈ Icc hf u, X r ω ∈ Icc ε N}

omit mΩ in
theorem band_anti (X : ℝ≥0 → Ω → ℝ) (G : Set Ω) (ε N : ℝ) : Antitone (band X G ε N) := fun _ _ huv _ hω hu =>
  ⟨(hω (hu.trans huv)).1, fun r hr => (hω (hu.trans huv)).2 r ⟨hr.1, hr.2.trans huv⟩⟩

theorem mem_dense {x : ℝ≥0 → ℝ} (hx : Continuous x) {s t : ℝ≥0} (h : s ≤ t) {K : Set ℝ} (hK : IsClosed K) (H : ∀ k, x (dq h k) ∈ K) :
    ∀ r ∈ Icc s t, x r ∈ K := by
  have : Nonempty (Icc s t) := ⟨⟨s, le_rfl, h⟩⟩
  exact fun r hr => DenseRange.induction_on (TopologicalSpace.denseRange_denseSeq (Icc s t)) (p := fun v : Icc s t => x v ∈ K)
    ⟨r, hr⟩ (hK.preimage (hx.comp continuous_subtype_val)) H

theorem measurableSet_band {𝓕 : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → ℝ} (hX : ∀ t, Measurable[𝓕 t] (X t)) {G : Set Ω}
    (hG : MeasurableSet[𝓕 0] G) (hc : ∀ ω ∈ G, Continuous (X · ω)) (ε N : ℝ) (u : ℝ≥0) : MeasurableSet[𝓕 u] (band X G ε N u) := by
  by_cases h : hf ≤ u
  · have : band X G ε N u = G ∩ ⋂ k, X (dq h k) ⁻¹' Icc ε N := by
      ext ω
      simp only [band, mem_ofPred_eq, h, true_imp_iff, mem_inter_iff, mem_iInter, mem_preimage]
      exact and_congr_right fun hω => ⟨fun H k => H _ (dq_mem h k), mem_dense (hc ω hω) h isClosed_Icc⟩
    rw [this]
    exact (𝓕.mono zero_le _ hG).inter (MeasurableSet.iInter fun k => ((hX _).mono (𝓕.mono (dq_mem h k).2) le_rfl) measurableSet_Icc)
  · convert MeasurableSet.univ using 1
    exact eq_univ_of_forall fun ω hu => absurd hu h

/-- The time at which the path leaves the band. -/
def exitT (X : ℝ≥0 → Ω → ℝ) (G : Set Ω) (ε N : ℝ) (ω : Ω) : ℝ≥0 := lifetime (band X G ε N) hf 1 ω

omit mΩ in
theorem exitT_mem (X : ℝ≥0 → Ω → ℝ) (G : Set Ω) (ε N : ℝ) (ω : Ω) : exitT X G ε N ω ∈ Icc hf 1 := ⟨le_lifetimeOf _ _ _, lifetimeOf_le hf_le⟩

omit mΩ in
/-- Up to the exit the path stays in the band. -/
theorem in_band {X : ℝ≥0 → Ω → ℝ} {G : Set Ω} {ε N : ℝ} {ω : Ω} (hc : Continuous (X · ω)) (hlt : hf < exitT X G ε N ω) :
    ∀ r ∈ Icc hf (exitT X G ε N ω), X r ω ∈ Icc ε N := by
  have h1 : ∀ r ∈ Ico hf (exitT X G ε N ω), X r ω ∈ Icc ε N := fun r hr =>
    ((of_lt_lifetimeOf (A := fun u => ω ∈ band X G ε N u) (fun u v huv hv => band_anti X G ε N huv hv) hr.1 hr.2) hr.1).2 r ⟨hr.1, le_rfl⟩
  intro r hr
  have h2 : r ∈ closure (Ico hf (exitT X G ε N ω)) := by rwa [closure_Ico hlt.ne]
  exact closure_minimal (s := Ico hf (exitT X G ε N ω)) (t := (X · ω) ⁻¹' Icc ε N) h1 (isClosed_Icc.preimage hc) h2

variable {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ} {a : ℝ} {B X : ℝ≥0 → Ω → ℝ}

omit [IsProbabilityMeasure P] in
theorem tanaka (h : Bes 𝓕 a B X P) (G : Set Ω) {ε N : ℝ} (hε : 0 < ε) (hN : ε ≤ N) :
    ∀ᵐ ω ∂P, IsTanakaPath 1 0 (N + a / ε) hf (exitT X G ε N ω) (fun u => cut ε N (X u ω)) (B · ω) (fun _ => 0)
      (fun u => a / cut ε N (X u ω)) := by
  filter_upwards [h.path] with ω hω
  have ha := h.pos.1
  set ρ := exitT X G ε N ω with hρ
  obtain ⟨r1, r2⟩ := exitT_mem X G ε N ω
  have cc : Continuous fun u => cut ε N (X u ω) := continuous_const.max (hω.1.min continuous_const)
  have cpos : ∀ u, 0 < cut ε N (X u ω) := fun u => hε.trans_le (cut_mem hN _).1
  have cb : Continuous fun r : ℝ => a / cut ε N (X r.toNNReal ω) :=
    continuous_const.div (cc.comp continuous_real_toNNReal) fun r => (cpos _).ne'
  have r1' : (hf : ℝ) ≤ ρ := NNReal.coe_le_coe.2 r1
  refine ⟨cc.continuousOn, (h.cont ω).continuousOn, continuousOn_const, cb.intervalIntegrable _ _, fun u hu => ?_, monotoneOn_const,
    fun _ _ _ _ _ _ => rfl, fun u _ => ?_, ?_, ?_⟩
  · rcases hu.1.eq_or_lt with e | e
    · rw [← e]; simp
    · have hb := in_band hω.1 (e.trans_le hu.2)
      have hb1 := hb u hu
      have hb2 := hb hf ⟨le_rfl, r1⟩
      have e1 : X u ω = 0 + B u ω + ∫ r in (0 : ℝ)..u, a / X r.toNNReal ω := hω.2.2.2.2 u
      have e2 : X hf ω = 0 + B hf ω + ∫ r in (0 : ℝ)..hf, a / X r.toNNReal ω := hω.2.2.2.2 hf
      have e3 := intervalIntegral.integral_interval_sub_left (hω.intervalIntegrable_div u) (hω.intervalIntegrable_div hf)
      have e4 : ∫ r in (hf : ℝ)..u, a / cut ε N (X r.toNNReal ω) = ∫ r in (hf : ℝ)..u, a / X r.toNNReal ω := by
        refine intervalIntegral.integral_congr fun r hr => ?_
        rw [uIcc_of_le (NNReal.coe_le_coe.2 hu.1)] at hr
        have hr' : r.toNNReal ∈ Icc hf ρ := ⟨Real.le_toNNReal_iff_coe_le' (hf_pos) |>.2 hr.1, (Real.toNNReal_le_iff_le_coe.2 hr.2).trans hu.2⟩
        have := hb _ hr'
        simp only [cut_eq this.1 this.2]
      simp only [cut_eq hb1.1 hb1.2, cut_eq hb2.1 hb2.2]
      rw [e4, ← e3, e1, e2]; ring
  · rw [abs_of_pos (cpos u)]
    exact (cut_mem hN _).2.trans (le_add_of_nonneg_right (div_pos ha hε).le)
  · have h1 : ∫ r in (hf : ℝ)..ρ, |a / cut ε N (X r.toNNReal ω)| ≤ ∫ _r in (hf : ℝ)..ρ, a / ε := by
      refine intervalIntegral.integral_mono_on r1' (cb.abs.intervalIntegrable _ _) intervalIntegrable_const fun r _ => ?_
      rw [abs_of_pos (div_pos ha (cpos _))]
      exact div_le_div_of_nonneg_left ha.le hε (cut_mem hN _).1
    refine h1.trans ?_
    rw [intervalIntegral.integral_const, smul_eq_mul]
    have h2 : (ρ : ℝ) - hf ≤ 1 := by
      have : (ρ : ℝ) ≤ 1 := by exact_mod_cast r2
      linarith [hf.coe_nonneg]
    have h3 := mul_le_mul_of_nonneg_right h2 (div_pos ha hε).le
    linarith
  · rw [sub_zero]; exact add_nonneg (hε.le.trans hN) (div_pos ha hε).le

/-- **The harmonic function, stopped at the exit from `[ε, N]`.** -/
theorem stopped (h : Bes 𝓕 a B X P) {G : Set Ω} (hG : MeasurableSet[𝓕 0] G) (hc : ∀ ω ∈ G, Continuous (X · ω)) {ε N : ℝ} (hε : 0 < ε) (hN : ε ≤ N) :
    Integrable (fun ω => cut ε N (X (exitT X G ε N ω) ω) ^ (1 - 2 * a) - cut ε N (X hf ω) ^ (1 - 2 * a)) P ∧
      ∫ ω, (cut ε N (X (exitT X G ε N ω) ω) ^ (1 - 2 * a) - cut ε N (X hf ω) ^ (1 - 2 * a)) ∂P = 0 := by
  obtain ⟨f, f', f'', d0, d1, c2, H⟩ := exists_test (1 - 2 * a) hε
  have hB := isFilteredPreBrownian_of_isFilteredBrownianReal h.bm
  have hX : ∀ u, Measurable[𝓕 u] fun ω => cut ε N (X u ω) := fun u => measurable_const.max ((h.adapted u).min measurable_const)
  have h𝒢 := fun u => measurableSet_band (𝓕 := 𝓕) h.adapted hG hc ε N u
  have hp := tanaka h G hε hN
  have e : ∀ ω, f (cut ε N (X (exitT X G ε N ω) ω)) - f (cut ε N (X hf ω)) =
      cut ε N (X (exitT X G ε N ω) ω) ^ (1 - 2 * a) - cut ε N (X hf ω) ^ (1 - 2 * a) := fun ω => by
    rw [(H _ (cut_mem hN _).1).1, (H _ (cut_mem hN _).1).1]
  have h1 := integrable_limitS (X := fun u ω => cut ε N (X u ω)) hf_le hX h𝒢 (band_anti X G ε N)
    (continuous_iff_continuousAt.2 fun x => (d0 x).continuousAt) hp
  have h2 := integral_sub_eq_of_isTanakaPath (X := fun u ω => cut ε N (X u ω)) hB hf_le hX h𝒢 (band_anti X G ε N) d0 d1 c2 hp
  refine ⟨h1.congr (ae_of_all _ e), ?_⟩
  rw [← integral_congr_ae (ae_of_all _ e)]
  refine h2.trans ?_
  have e2 : ∀ ω, (∫ r in (hf : ℝ)..(lifetime (band X G ε N) hf 1 ω), f' (cut ε N (X r.toNNReal ω)) * (a / cut ε N (X r.toNNReal ω))) =
      -(1 / 2) * ∫ r in (hf : ℝ)..(lifetime (band X G ε N) hf 1 ω), f'' (cut ε N (X r.toNNReal ω)) := fun ω => by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun r _ => ?_
    have hx := (cut_mem hN (X r.toNNReal ω)).1
    have hx0 := hε.trans_le hx
    show f' (cut ε N (X r.toNNReal ω)) * (a / cut ε N (X r.toNNReal ω)) = -(1 / 2) * f'' (cut ε N (X r.toNNReal ω))
    rw [(H _ hx).2.1, (H _ hx).2.2, show (1 : ℝ) - 2 * a - 1 = (1 - 2 * a - 2) + 1 by ring, Real.rpow_add_one hx0.ne']
    field_simp
    ring
  simp only [e2, zero_mul, add_zero, integral_const_mul]
  ring

end MoT.S04B3A
