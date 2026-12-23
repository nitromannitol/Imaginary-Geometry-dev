import IGBlueprint.Lib.N30_5FinMkMesh2

/-!
# Node 30.5: conditional normality at a stopping time between the ends of the cells of a mesh (`MeshNor`)

The means `c q` read along the mesh `q` have characters which converge in `L¹` on `E` (`cell_bound`, `cell_eps`, and the
sum of the squares of the increments of the variance tends to zero); `exists_subseq_lim` gives the mean given `G`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N30_5Fin
open IGBlueprint

theorem abs_le_eps_four (y : ℝ) {ε : ℝ} (hε : 0 < ε) : |y| ≤ ε + y ^ 4 / ε ^ 3 := by
  by_cases h : |y| ≤ ε
  · have : 0 ≤ y ^ 4 / ε ^ 3 := by positivity
    linarith
  · push Not at h
    have h1 : |y| ≤ y ^ 4 / ε ^ 3 := by
      rw [le_div_iff₀ (by positivity), show y ^ 4 = |y| * |y| ^ 3 by rw [← pow_succ', (by decide : Even 4).pow_abs]]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hε.le h.le 3) (abs_nonneg _)
    linarith

theorem le_eps_sq (y : ℝ) {ε : ℝ} (hε : 0 < ε) : y ≤ ε + y ^ 2 / ε := by
  rw [← sub_nonneg, show ε + y ^ 2 / ε - y = (ε ^ 2 + y ^ 2 - y * ε) / ε by field_simp]
  refine div_nonneg ?_ hε.le
  nlinarith [sq_nonneg (y - ε), sq_nonneg (y + ε)]

section Cell
variable {Ω : Type} {L H : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The error of one cell, in terms of the square of the increment of the variance. -/
theorem cell_eps (hLH : L ≤ H) (hH : H ≤ mΩ) {B C : Set Ω} (hBm : MeasurableSet B) (hBC : B ⊆ C)
    (hC : MeasurableSet[L] C) {Y a b v w : Ω → ℝ} {Λ : ℝ} (hY : AEMeasurable Y P)
    (ha : Measurable[L] a) (hv : Measurable[L] v) (hb : Measurable[H] b) (hw : Measurable[H] w)
    (hvw : ∀ᵐ x ∂P, x ∈ C → 0 ≤ w x ∧ w x ≤ v x ∧ v x ≤ Λ)
    (hL : ∀ t : ℝ, ∀ᵐ x ∂P, x ∈ C → (P[fun y => cis (t * Y y) | L]) x = charGaussian (t * a x) (t ^ 2 * v x))
    (hHc : ∀ t : ℝ, ∀ᵐ x ∂P, x ∈ C → (P[fun y => cis (t * Y y) | H]) x = charGaussian (t * b x) (t ^ 2 * w x))
    (t : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∫ x in B, (2 * |Real.sin (t * (b x - a x) / 2)| + t ^ 2 * (v x - w x) / 2) ∂P ≤
      (2 + t ^ 2 / 2) * ε * P.real B +
        (2 / ε ^ 3 * (2 * t ^ 2 * Real.exp (2 * t ^ 2 * Λ)) ^ 2 + t ^ 2 / 2 / ε) * ∫ x in C, (v x - w x) ^ 2 ∂P := by
  have hCm : MeasurableSet C := hH _ (hLH _ hC)
  have ha' := ha.mono (hLH.trans hH) le_rfl
  have hv' := hv.mono (hLH.trans hH) le_rfl
  have hb' := hb.mono hH le_rfl
  have hw' := hw.mono hH le_rfl
  have hr := (ae_restrict_iff' hCm).2 hvw
  have hrB := (ae_restrict_iff' hBm).2 (hvw.mono fun x hx hxB => hx (hBC hxB))
  have h1 : Integrable (fun x => 2 / ε ^ 3 * Real.sin (t * (b x - a x) / 2) ^ 4) (P.restrict C) := by
    refine Integrable.const_mul (Integrable.of_bound (C := 1) (Measurable.aestronglyMeasurable (by fun_prop))
      (Eventually.of_forall fun x => ?_)) _
    rw [norm_pow, Real.norm_eq_abs]
    exact pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one _)
  have h2 : Integrable (fun x => t ^ 2 / 2 / ε * (v x - w x) ^ 2) (P.restrict C) := by
    refine Integrable.const_mul (Integrable.of_bound (C := Λ ^ 2) (Measurable.aestronglyMeasurable (by fun_prop)) ?_) _
    filter_upwards [hr] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (by linarith) (by linarith) 2
  have h3 := h1.add h2
  have h3B : Integrable (fun x => 2 / ε ^ 3 * Real.sin (t * (b x - a x) / 2) ^ 4 + t ^ 2 / 2 / ε * (v x - w x) ^ 2)
      (P.restrict B) := IntegrableOn.mono_set (t := C) h3 hBC
  have h4 : ∫ x in B, (2 * |Real.sin (t * (b x - a x) / 2)| + t ^ 2 * (v x - w x) / 2) ∂P ≤
      ∫ x in B, ((2 + t ^ 2 / 2) * ε + (2 / ε ^ 3 * Real.sin (t * (b x - a x) / 2) ^ 4 +
        t ^ 2 / 2 / ε * (v x - w x) ^ 2)) ∂P := by
    refine integral_mono_of_nonneg ?_ ((integrable_const _).add h3B) ?_
    · filter_upwards [hrB] with x hx
      have := mul_nonneg (sq_nonneg t) (sub_nonneg.2 hx.2.1)
      exact add_nonneg (by positivity) (by linarith)
    · refine Eventually.of_forall fun x => ?_
      have h5 := abs_le_eps_four (Real.sin (t * (b x - a x) / 2)) hε
      have h6 := mul_le_mul_of_nonneg_left (le_eps_sq (v x - w x) hε) (show 0 ≤ t ^ 2 / 2 by positivity)
      calc _ = 2 * |Real.sin (t * (b x - a x) / 2)| + t ^ 2 / 2 * (v x - w x) := by ring
        _ ≤ 2 * (ε + Real.sin (t * (b x - a x) / 2) ^ 4 / ε ^ 3) + t ^ 2 / 2 * (ε + (v x - w x) ^ 2 / ε) :=
          add_le_add (mul_le_mul_of_nonneg_left h5 zero_le_two) h6
        _ = _ := by ring
  have h7 : ∫ x in B, (2 / ε ^ 3 * Real.sin (t * (b x - a x) / 2) ^ 4 + t ^ 2 / 2 / ε * (v x - w x) ^ 2) ∂P ≤
      ∫ x in C, (2 / ε ^ 3 * Real.sin (t * (b x - a x) / 2) ^ 4 + t ^ 2 / 2 / ε * (v x - w x) ^ 2) ∂P :=
    setIntegral_mono_set h3 (Eventually.of_forall fun x => by positivity) (Eventually.of_forall fun x hx => hBC hx)
  have h8 := mul_le_mul_of_nonneg_left (integral_sin_four hLH hH hC hY ha hv hb hw hvw hL hHc t)
    (show 0 ≤ 2 / ε ^ 3 by positivity)
  rw [integral_add (integrable_const _) h3B, integral_const, measureReal_restrict_apply_univ, smul_eq_mul] at h4
  rw [integral_add h1 h2, integral_const_mul, integral_const_mul] at h7
  linarith

end Cell

/-- **A stopping time between the two ends of a cell.** -/
theorem meshNor : MeshNor := by
  intro Ω G mΩ P _ N L H E C B Y V Y' VL VH Λ hG hLH hH hE hC hB hEU hdisj hBC hGB hLB hY hY' hκ hL hHn hV hVL hVH
    hord hVB hsum hlim
  choose κ hκm hκ using hκ
  choose a ha haE using hL
  choose b hb hbE using hHn
  have hEm : MeasurableSet[mΩ] E := hG _ hE
  have hBm : ∀ q k, MeasurableSet[mΩ] (B q k) := fun q k => hG _ (hB q k)
  have hCm : MeasurableSet[mΩ] C := hH 0 0 _ (hLH 0 0 _ (hC 0 0))
  have hVE : ∀ᵐ x ∂P, x ∈ E → 0 ≤ V x ∧ V x ≤ Λ := by
    filter_upwards [ae_all_iff.2 (hord 0), ae_all_iff.2 (hVB 0)] with x h1 h2 hx
    rw [hEU 0] at hx
    obtain ⟨k, -, hk⟩ := mem_iUnion₂.1 hx
    obtain ⟨h3, h4, h5⟩ := h1 k (hBC 0 k hk)
    exact ⟨h3.trans (h2 k hk).1, (h2 k hk).2.trans h5⟩
  -- the means along the mesh
  let c : ℕ → Ω → ℝ := fun q x => ∑ k ∈ Finset.range (N q), ((B q k).indicator (a q k) x + (B q k).indicator (κ q k) x)
  have hc : ∀ q, Measurable[G] (c q) := fun q => by
    have h1 : ∀ k, Measurable[G] ((B q k).indicator (a q k)) := fun k =>
      measurable_indicator_of_inter (hB q k) (hLB q k) (ha q k)
    let := G
    exact Finset.measurable_sum _ fun k _ => (h1 k).add ((hκm q k).indicator (hB q k))
  have hcB : ∀ q, ∀ k ∈ Finset.range (N q), ∀ x ∈ B q k, c q x = a q k x + κ q k x := fun q k hk x hx => by
    simp only [c]
    rw [Finset.sum_eq_single_of_mem k hk fun j _ hj => ?_, indicator_of_mem hx, indicator_of_mem hx]
    have : x ∉ B q j := fun h => (hdisj q j k hj).le_bot ⟨h, hx⟩
    rw [indicator_of_notMem this, indicator_of_notMem this, add_zero]
  -- the sum of the squares
  let S : ℕ → ℝ := fun q => ∑ k ∈ Finset.range (N q), ∫ x in C, (VL q k x - VH q k x) ^ 2 ∂P
  have hVL' : ∀ q k, Measurable[mΩ] (VL q k) := fun q k => (hVL q k).mono ((hLH q k).trans (hH q k)) le_rfl
  have hVH' : ∀ q k, Measurable[mΩ] (VH q k) := fun q k => (hVH q k).mono (hH q k) le_rfl
  have hdi : ∀ q k, Integrable (fun x => (VL q k x - VH q k x) ^ 2) (P.restrict C) := fun q k => by
    refine Integrable.of_bound (C := Λ ^ 2) (((hVL' q k).sub (hVH' q k)).pow_const 2).aestronglyMeasurable ?_
    filter_upwards [(ae_restrict_iff' hCm).2 (hord q k)] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hS : Tendsto S atTop (𝓝 0) := by
    suffices h : Tendsto (fun q => ∫ x in C, ∑ k ∈ Finset.range (N q), (VL q k x - VH q k x) ^ 2 ∂P) atTop
        (𝓝 (∫ x in C, (0 : ℝ) ∂P)) by
      rw [integral_zero] at h
      exact h.congr fun q => integral_finsetSum _ fun k _ => hdi q k
    refine tendsto_integral_of_dominated_convergence (fun _ => Λ ^ 2)
      (fun q => (integrable_finsetSum _ fun k _ => hdi q k).aestronglyMeasurable) (integrable_const _) (fun q => ?_)
      ((ae_restrict_iff' hCm).2 hlim)
    filter_upwards [(ae_restrict_iff' hCm).2 (hsum q)] with x hx
    rwa [Real.norm_of_nonneg (Finset.sum_nonneg fun k _ => sq_nonneg _)]
  -- the error of the mesh
  let e : ℝ → ℕ → Ω → ℝ := fun t q x =>
    ‖(P[fun y => cis (t * Y y) | G]) x - charGaussian (t * c q x) (t ^ 2 * V x)‖
  have hV' : Measurable[mΩ] V := hV.mono hG le_rfl
  have hc' : ∀ q, Measurable[mΩ] (c q) := fun q => (hc q).mono hG le_rfl
  have hVr := (ae_restrict_iff' hEm).2 hVE
  have hei : ∀ t q, IntegrableOn (e t q) E P := fun t q => by
    refine (Integrable.sub integrable_condExp.integrableOn (Integrable.of_bound (C := 1) ?_ ?_)).norm
    · have h2 : Continuous fun p : ℝ × ℝ => charGaussian p.1 p.2 := by unfold charGaussian; fun_prop
      exact (h2.measurable.comp ((measurable_const.mul (hc' q)).prodMk
        (measurable_const.mul hV'))).aestronglyMeasurable
    · filter_upwards [hVr] with x hx
      rw [charG_cis, norm_mul, norm_cisR, one_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
        Real.exp_le_one_iff]
      have := mul_nonneg (sq_nonneg t) hx.1
      linarith
  have hR : ∀ (t : ℝ) q (ε : ℝ), 0 < ε → ∫ x in E, e t q x ∂P ≤ (2 + t ^ 2 / 2) * ε +
      (2 / ε ^ 3 * (2 * t ^ 2 * Real.exp (2 * t ^ 2 * Λ)) ^ 2 + t ^ 2 / 2 / ε) * S q := fun t q ε hε => by
    have hpd : Set.Pairwise (↑(Finset.range (N q))) (Function.onFun Disjoint (B q)) := fun i _ j _ hij => hdisj q i j hij
    have h1 : ∫ x in E, e t q x ∂P = ∑ k ∈ Finset.range (N q), ∫ x in B q k, e t q x ∂P := by
      have h := hei t q
      rw [hEU q] at h ⊢
      exact integral_biUnion_finset _ (fun k _ => hBm q k) hpd fun k hk =>
        h.mono_set (subset_biUnion_of_mem (u := B q) (Finset.mem_coe.2 hk))
    have h2 : ∑ k ∈ Finset.range (N q), P.real (B q k) ≤ 1 := by
      rw [← measureReal_biUnion_finset hpd fun k _ => hBm q k]
      exact measureReal_le_one
    rw [h1]
    have h3 : ∀ k ∈ Finset.range (N q), ∫ x in B q k, e t q x ∂P ≤ (2 + t ^ 2 / 2) * ε * P.real (B q k) +
        (2 / ε ^ 3 * (2 * t ^ 2 * Real.exp (2 * t ^ 2 * Λ)) ^ 2 + t ^ 2 / 2 / ε) *
          ∫ x in C, (VL q k x - VH q k x) ^ 2 ∂P := fun k hk => by
      refine le_trans (le_of_eq ?_) ((cell_bound hG (hLH q k) (hH q k) (hB q k) (hBC q k) (hGB q k) (hLB q k) hY (hY' q k)
        (hκm q k) (hκ q k) (ha q k) (hVL q k) (hb q k) (hVH q k) hV (hord q k) (hVB q k) t (hbE q k t)).trans
        (cell_eps (hLH q k) (hH q k) (hBm q k) (hBC q k) (hC q k) (hY' q k) (ha q k) (hVL q k) (hb q k) (hVH q k)
          (hord q k) (haE q k) (hbE q k) t hε))
      refine setIntegral_congr_fun (hBm q k) fun x hx => ?_
      simp only [e, hcB q k hk x hx]
    refine (Finset.sum_le_sum h3).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    exact add_le_add (mul_le_of_le_one_right (by positivity) h2) le_rfl
  have hR0 : ∀ t : ℝ, Tendsto (fun q => ∫ x in E, e t q x ∂P) atTop (𝓝 0) := fun t => by
    rw [Metric.tendsto_atTop']
    intro η hη
    have hA : 0 < 2 + t ^ 2 / 2 := by positivity
    set ε := η / (2 * (2 + t ^ 2 / 2)) with hεd
    have hε : 0 < ε := by positivity
    have h1 := hS.const_mul (2 / ε ^ 3 * (2 * t ^ 2 * Real.exp (2 * t ^ 2 * Λ)) ^ 2 + t ^ 2 / 2 / ε)
    rw [mul_zero] at h1
    obtain ⟨n, hn⟩ := eventually_atTop.1 (h1.eventually (gt_mem_nhds (half_pos hη)))
    refine ⟨n, fun q hq => ?_⟩
    have h2 := hR t q ε hε
    have h3 := hn q hq.le
    have h4 : (2 + t ^ 2 / 2) * ε = η / 2 := by rw [hεd]; field_simp
    rw [Real.dist_0_eq_abs, abs_of_nonneg (integral_nonneg fun x => norm_nonneg _)]
    linarith
  -- the limit of the characters
  let m : ℝ → Ω → ℂ := fun t x => (P[fun y => cis (t * Y y) | G]) x * (Real.exp (t ^ 2 * V x / 2) : ℂ)
  have hexp : ∀ t : ℝ, ∀ᵐ x ∂P.restrict E, ‖(Real.exp (t ^ 2 * V x / 2) : ℂ)‖ ≤ Real.exp (t ^ 2 * Λ / 2) := fun t => by
    filter_upwards [hVr] with x hx
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
    have := mul_le_mul_of_nonneg_left hx.2 (sq_nonneg t)
    linarith
  have hmi : ∀ t, Integrable (m t) (P.restrict E) := fun t =>
    Integrable.mul_bdd (c := Real.exp (t ^ 2 * Λ / 2)) integrable_condExp.integrableOn
      (Complex.measurable_ofReal.comp (Real.measurable_exp.comp
        ((measurable_const.mul hV').div_const 2))).aestronglyMeasurable (hexp t)
  have hkey : ∀ t : ℝ, Tendsto (fun q => ∫ x in E, ‖cis (t * c q x) - m t x‖ ∂P) atTop (𝓝 0) := fun t => by
    have h1 := (hR0 t).const_mul (Real.exp (t ^ 2 * Λ / 2))
    rw [mul_zero] at h1
    refine squeeze_zero (fun q => integral_nonneg fun x => norm_nonneg _) (fun q => ?_) h1
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (Eventually.of_forall fun x => norm_nonneg _) ((hei t q).const_mul _) ?_
    filter_upwards [hexp t] with x hx
    have h2 : cis (t * c q x) - m t x = -((Real.exp (t ^ 2 * V x / 2) : ℂ) *
        ((P[fun y => cis (t * Y y) | G]) x - charGaussian (t * c q x) (t ^ 2 * V x))) := by
      have h3 : (Real.exp (t ^ 2 * V x / 2) : ℂ) * (Real.exp (-(t ^ 2 * V x / 2)) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, ← Real.exp_add]; simp
      simp only [m]
      rw [charG_cis]
      linear_combination (-cis (t * c q x)) * h3
    simp only [h2, norm_neg, norm_mul, e]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
  obtain ⟨φ, -, d, hd, -, hdm⟩ := exists_subseq_lim (μ := P.restrict E) hG hc hmi hkey
  refine ⟨d, hd, fun t => ?_⟩
  filter_upwards [(ae_restrict_iff' hEm).1 (hdm t)] with x hx hxE
  rw [charG_cis, ← hx hxE, mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
  simp

end IGBlueprint.Lib.N30_5Fin
