import IGBlueprint.Lib.RadialFlow
import IGBlueprint.Lib.RadSew

/-!
A boundary point whose radial Loewner flow avoids the driving point up to time `L` has a whole
neighbourhood (in the disk) inside the radial domain at time `L`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Complex Metric
open scoped NNReal ENNReal Real ComplexConjugate

namespace IGBlueprint.Lib.N36_3

open IGBlueprint IGBlueprint.Lib

/-- Radial retraction onto the disk of radius `a`. -/
def clampD (a : ℝ) (u : ℂ) : ℂ := ((a / max a ‖u‖ : ℝ) : ℂ) * u

theorem clampD_norm_le {a : ℝ} (ha : 0 < a) (u : ℂ) : ‖clampD a u‖ ≤ a := by
  have hM : 0 < max a ‖u‖ := lt_max_of_lt_left ha
  rw [clampD, norm_mul, norm_real, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div,
    div_le_iff₀ hM]
  exact mul_le_mul_of_nonneg_left (le_max_right _ _) ha.le

theorem clampD_of_le {a : ℝ} (ha : 0 < a) {u : ℂ} (hu : ‖u‖ ≤ a) : clampD a u = u := by
  rw [clampD, max_eq_left hu, div_self ha.ne', ofReal_one, one_mul]

theorem clampD_dist_le {a : ℝ} (ha : 0 < a) (u v : ℂ) :
    ‖clampD a u - clampD a v‖ ≤ 2 * ‖u - v‖ := by
  set Mu := max a ‖u‖ with hMu
  set Mv := max a ‖v‖ with hMv
  have hu : 0 < Mu := lt_max_of_lt_left ha
  have hv : 0 < Mv := lt_max_of_lt_left ha
  have e : clampD a u - clampD a v =
      ((a / Mu : ℝ) : ℂ) * (u - v) + ((a / Mu - a / Mv : ℝ) : ℂ) * v := by
    simp only [clampD, ← hMu, ← hMv, ofReal_sub]; ring
  have h1 : ‖((a / Mu : ℝ) : ℂ) * (u - v)‖ ≤ ‖u - v‖ := by
    rw [norm_mul, norm_real, Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_left (norm_nonneg _) ((div_le_one hu).2 (le_max_left _ _))
  have h2 : ‖((a / Mu - a / Mv : ℝ) : ℂ) * v‖ ≤ ‖u - v‖ := by
    have hM : |Mv - Mu| ≤ ‖u - v‖ := by
      have h := abs_max_sub_max_le_abs ‖v‖ ‖u‖ a
      rw [max_comm ‖v‖, max_comm ‖u‖] at h
      refine h.trans ?_
      rw [norm_sub_rev]
      exact abs_norm_sub_norm_le _ _
    have e2 : a / Mu - a / Mv = a / Mu * ((Mv - Mu) / Mv) := by
      rw [div_sub_div _ _ hu.ne' hv.ne', div_mul_div_comm]; congr 1; ring
    rw [norm_mul, norm_real, Real.norm_eq_abs, e2, abs_mul, abs_div (Mv - Mu),
      abs_of_nonneg (show 0 ≤ a / Mu by positivity), abs_of_pos hv]
    have h3 : a / Mu ≤ 1 := (div_le_one hu).2 (le_max_left _ _)
    have h4 : ‖v‖ / Mv ≤ 1 := (div_le_one hv).2 (le_max_right _ _)
    have e3 : a / Mu * (|Mv - Mu| / Mv) * ‖v‖ = (a / Mu) * (‖v‖ / Mv) * |Mv - Mu| := by ring
    rw [e3]
    calc a / Mu * (‖v‖ / Mv) * |Mv - Mu| ≤ 1 * 1 * ‖u - v‖ :=
          mul_le_mul (mul_le_mul h3 h4 (by positivity) zero_le_one) hM (abs_nonneg _)
            (by norm_num)
      _ = ‖u - v‖ := by ring
  rw [e, two_mul]
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

/-- The radial field written with the driving point `e`. -/
def fld (e x : ℂ) : ℂ := x * ((e + x) / (e - x))

theorem radQ_field_eq (w : ℝ) (x : ℂ) : x * radQ (x * cis (-w)) = fld (cis w) x := by
  have h : cis (-w) = (cis w)⁻¹ := by
    unfold cis; rw [ofReal_neg, neg_mul, exp_neg]
  have h0 : cis w ≠ 0 := exp_ne_zero _
  rw [fld, radQ, h]
  congr 1
  field_simp

theorem fld_lip {e x y : ℂ} {a : ℝ} (ha : 0 < a) (he : ‖e‖ = 1) (hx : a ≤ ‖e - x‖)
    (hy : a ≤ ‖e - y‖) : ‖fld e x - fld e y‖ ≤ (1 + 2 / (a * a)) * ‖x - y‖ := by
  have hx0 : e - x ≠ 0 := norm_pos_iff.1 (ha.trans_le hx)
  have hy0 : e - y ≠ 0 := norm_pos_iff.1 (ha.trans_le hy)
  have id : ∀ z : ℂ, e - z ≠ 0 → fld e z = -z - 2 * e + 2 * e ^ 2 / (e - z) := fun z hz => by
    rw [fld]; field_simp; ring
  have e1 : fld e x - fld e y =
      -(x - y) + 2 * e ^ 2 * (x - y) / ((e - x) * (e - y)) := by
    rw [id x hx0, id y hy0]; field_simp; ring
  have h2 : ‖2 * e ^ 2 * (x - y) / ((e - x) * (e - y))‖ ≤ 2 / (a * a) * ‖x - y‖ := by
    rw [norm_div, norm_mul, norm_mul, norm_mul, norm_pow, he, one_pow, mul_one, RCLike.norm_two,
      div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_left (by positivity) (mul_pos ha ha)
      (mul_le_mul hx hy ha.le (norm_nonneg _))
  rw [e1, add_mul, one_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ h2)
  rw [norm_neg]

theorem fld_bound {e x : ℂ} {a : ℝ} (ha : 0 < a) (he : ‖e‖ = 1) (hx : a ≤ ‖e - x‖)
    (hx1 : ‖x‖ ≤ 1 + a) : ‖fld e x‖ ≤ 3 + a + 2 / a := by
  have hx0 : e - x ≠ 0 := norm_pos_iff.1 (ha.trans_le hx)
  have id : fld e x = -x - 2 * e + 2 * e ^ 2 / (e - x) := by
    rw [fld]; field_simp; ring
  have h1 : ‖2 * e ^ 2 / (e - x)‖ ≤ 2 / a := by
    rw [norm_div, norm_mul, norm_pow, he, one_pow, mul_one, RCLike.norm_two]
    exact div_le_div_of_nonneg_left zero_le_two ha hx
  have h2 : ‖-x - 2 * e‖ ≤ ‖x‖ + 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_neg, norm_mul, he, mul_one, RCLike.norm_two]
  rw [id]
  refine (norm_add_le _ _).trans ?_
  linarith

theorem re_conj_fld {e x : ℂ} (he : ‖e‖ = 1) (hx : e - x ≠ 0) :
    x.re * (fld e x).re + x.im * (fld e x).im =
      normSq x * (1 - normSq x) / normSq (e - x) := by
  have he' : e.re * e.re + e.im * e.im = 1 := by
    rw [← normSq_apply, normSq_eq_norm_sq, he, one_pow]
  have hr : ((e + x) / (e - x)).re = (1 - normSq x) / normSq (e - x) := by
    rw [div_re, ← add_div]
    congr 1
    simp only [add_re, sub_re, add_im, sub_im, normSq_apply]
    linear_combination he'
  have key : x.re * (fld e x).re + x.im * (fld e x).im = normSq x * ((e + x) / (e - x)).re := by
    rw [fld, mul_re, mul_im, normSq_apply]; ring
  rw [key, hr, mul_div_assoc]

/-- The flow of a neighbourhood of a boundary point which is not swallowed. -/
theorem flow_nbhd {W : Angle} (hW : Continuous W) (L : ℝ≥0) {y : ℝ → ℂ}
    (hyc : ContinuousOn y (Icc 0 (L : ℝ))) (hy1 : ∀ r ∈ Icc (0 : ℝ) L, ‖y r‖ = 1)
    (hyne : ∀ r ∈ Icc (0 : ℝ) L, y r ≠ cis (W r.toNNReal))
    (hyd : ∀ r ∈ Icc (0 : ℝ) L, HasDerivWithinAt y (y r * radQ (y r * cis (-W r.toNNReal)))
      (Icc 0 (L : ℝ)) r) :
    ∃ ρ > 0, ∀ z ∈ IGBlueprint.D, dist z (y 0) < ρ → z ∈ radialDomain W L := by
  have h0L : (0 : ℝ) ≤ L := L.coe_nonneg
  set e : ℝ → ℂ := fun r => cis (W r.toNNReal) with he
  have hec : Continuous e := continuous_exp.comp ((continuous_ofReal.comp
    (hW.comp continuous_real_toNNReal)).mul continuous_const)
  have he1 : ∀ r, ‖e r‖ = 1 := fun r => norm_exp_ofReal_mul_I _
  obtain ⟨x0, hx0, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 h0L)
    ((hec.continuousOn.sub hyc).norm)
  set δ := ‖e x0 - y x0‖ with hδ
  have hδ0 : 0 < δ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm (hyne x0 hx0)))
  set a := δ / 2 with haδ
  have ha : 0 < a := half_pos hδ0
  have hclc : Continuous (clampD a) := by
    have : LipschitzWith 2 (clampD a) := LipschitzWith.of_dist_le_mul fun u v => by
      rw [dist_eq_norm, dist_eq_norm, NNReal.coe_ofNat]; exact clampD_dist_le ha u v
    exact this.continuous
  set P : ℝ → ℂ → ℂ := fun r x => y r + clampD a (x - y r) with hP
  have hPe : ∀ r ∈ Icc (0 : ℝ) L, ∀ x, a ≤ ‖e r - P r x‖ := fun r hr x => by
    have h1 : δ ≤ ‖e r - y r‖ := hmin hr
    have h2 := clampD_norm_le ha (x - y r)
    have h3 := norm_sub_norm_le (e r - y r) (clampD a (x - y r))
    rw [sub_sub] at h3
    change a ≤ ‖e r - (y r + clampD a (x - y r))‖
    linarith
  have hP1 : ∀ r ∈ Icc (0 : ℝ) L, ∀ x, ‖P r x‖ ≤ 1 + a := fun r hr x =>
    (norm_add_le _ _).trans (add_le_add (hy1 r hr).le (clampD_norm_le ha _))
  set G : ℝ → ℂ → ℂ := fun r x => P r x * radQ (P r x * cis (-W r.toNNReal)) with hG
  have hGf : ∀ r x, G r x = fld (e r) (P r x) := fun r x => radQ_field_eq _ _
  set M : ℝ := 3 + a + 2 / a with hM
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  set k : ℝ := 2 * (1 + 2 / (a * a)) with hk
  have hk0 : 0 ≤ k := by rw [hk]; positivity
  have hlip : ∀ r ∈ Icc (0 : ℝ) L, LipschitzWith ⟨k, hk0⟩ (G r) := fun r hr =>
    LipschitzWith.of_dist_le_mul fun u v => by
      rw [dist_eq_norm, dist_eq_norm, hGf, hGf]
      refine (fld_lip ha (he1 r) (hPe r hr u) (hPe r hr v)).trans ?_
      have h1 : ‖P r u - P r v‖ ≤ 2 * ‖u - v‖ := by
        have e1 : P r u - P r v = clampD a (u - y r) - clampD a (v - y r) := by
          simp only [hP]; ring
        have e2 : u - y r - (v - y r) = u - v := by ring
        rw [e1, ← e2]; exact clampD_dist_le ha _ _
      change _ ≤ k * ‖u - v‖
      calc (1 + 2 / (a * a)) * ‖P r u - P r v‖ ≤ (1 + 2 / (a * a)) * (2 * ‖u - v‖) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = k * ‖u - v‖ := by rw [hk]; ring
  set ρ : ℝ := a * Real.exp (-(k * L)) with hρ
  have hρ0 : 0 < ρ := mul_pos ha (Real.exp_pos _)
  refine ⟨ρ, hρ0, fun z hz hzd => ?_⟩
  have hPL : IsPicardLindelof G (tmin := 0) (tmax := (L : ℝ)) ⟨0, le_rfl, h0L⟩ z
      ⟨M * L, mul_nonneg hM0 h0L⟩ 0 ⟨M, hM0⟩ ⟨k, hk0⟩ :=
    { lipschitzOnWith := fun t ht => (hlip t ht).lipschitzOnWith
      continuousOn := fun x _ => by
        have hPc : ContinuousOn (fun r => P r x) (Icc 0 (L : ℝ)) :=
          hyc.add (hclc.comp_continuousOn (continuousOn_const.sub hyc))
        have : ContinuousOn (fun r => fld (e r) (P r x)) (Icc 0 (L : ℝ)) := by
          refine hPc.mul ((hec.continuousOn.add hPc).div (hec.continuousOn.sub hPc) fun r hr => ?_)
          exact norm_pos_iff.1 (ha.trans_le (hPe r hr x))
        exact this.congr fun r _ => hGf r x
      norm_le := fun t ht x _ => by
        change ‖G t x‖ ≤ M
        rw [hGf]
        exact fld_bound ha (he1 t) (hPe t ht x) (hP1 t ht x)
      mul_max_le := by
        change M * max ((L : ℝ) - 0) (0 - 0) ≤ M * L - 0
        rw [sub_zero, sub_self, max_eq_left h0L, sub_zero] }
  obtain ⟨α, hα0, -, hαd⟩ := pl_exists_mem hPL (mem_closedBall_self (NNReal.coe_nonneg _))
  replace hα0 : α 0 = z := hα0
  have hαc : ContinuousOn α (Icc 0 (L : ℝ)) := fun r hr => (hαd r hr).continuousWithinAt
  have hyG : ∀ r ∈ Icc (0 : ℝ) L, HasDerivWithinAt y (G r (y r)) (Icc 0 (L : ℝ)) r := by
    intro r hr
    have e1 : P r (y r) = y r := by
      simp only [hP, sub_self]
      rw [clampD_of_le ha (by rw [norm_zero]; exact ha.le), add_zero]
    simp only [hG, e1]
    exact hyd r hr
  have hIci : ∀ (f f' : ℝ → ℂ), (∀ r ∈ Icc (0 : ℝ) L, HasDerivWithinAt f (f' r) (Icc 0 (L : ℝ)) r) →
      ∀ r ∈ Ico (0 : ℝ) L, HasDerivWithinAt f (f' r) (Ici r) r := fun f f' h r hr =>
    (h r (Ico_subset_Icc_self hr)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hr)
  have hclose : ∀ r ∈ Icc (0 : ℝ) L, ‖α r - y r‖ ≤ a := by
    intro r hr
    have h := dist_le_of_trajectories_ODE_of_mem (v := G) (s := fun _ => (univ : Set ℂ))
      (K := ⟨k, hk0⟩) (f := α) (g := y) (a := 0) (b := (L : ℝ)) (δ := dist z (y 0))
      (fun t ht => (hlip t (Ico_subset_Icc_self ht)).lipschitzOnWith)
      hαc (hIci α _ hαd) (fun _ _ => mem_univ _) hyc (hIci y _ hyG) (fun _ _ => mem_univ _)
      (by rw [hα0]) r hr
    rw [dist_eq_norm] at h
    refine h.trans ?_
    change dist z (y 0) * Real.exp (k * (r - 0)) ≤ a
    rw [sub_zero]
    calc dist z (y 0) * Real.exp (k * r) ≤ ρ * Real.exp (k * L) :=
          mul_le_mul hzd.le (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hr.2 hk0))
            (Real.exp_pos _).le hρ0.le
      _ = a := by
          rw [hρ, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have hPα : ∀ r ∈ Icc (0 : ℝ) L, P r (α r) = α r := fun r hr => by
    simp only [hP]
    rw [clampD_of_le ha (hclose r hr)]; ring
  have hαd' : ∀ r ∈ Icc (0 : ℝ) L,
      HasDerivWithinAt α (α r * radQ (α r * cis (-W r.toNNReal))) (Icc 0 (L : ℝ)) r := by
    intro r hr
    have h := hαd r hr
    simp only [hG, hPα r hr] at h
    exact h
  have hne : ∀ r ∈ Icc (0 : ℝ) L, e r - α r ≠ 0 := fun r hr => by
    have h := hPe r hr (α r)
    rw [hPα r hr] at h
    exact norm_pos_iff.1 (ha.trans_le h)
  -- the solution stays in the disk
  set h : ℝ → ℝ := fun r => 1 - ((α r).re * (α r).re + (α r).im * (α r).im) with hh
  set c : ℝ → ℝ := fun r => -(2 * normSq (α r) / normSq (e r - α r)) with hc
  have hhd : ∀ r ∈ Icc (0 : ℝ) L, HasDerivWithinAt h (c r * h r) (Icc 0 (L : ℝ)) r := by
    intro r hr
    have hd := hαd' r hr
    rw [radQ_field_eq] at hd
    have hre := reCLM.hasFDerivAt.comp_hasDerivWithinAt r hd
    have him := imCLM.hasFDerivAt.comp_hasDerivWithinAt r hd
    simp only [Function.comp_def, reCLM_apply, imCLM_apply] at hre him
    have := ((hre.mul hre).add (him.mul him)).const_sub 1
    refine this.congr_deriv ?_
    have key := re_conj_fld (he1 r) (hne r hr)
    have e2 : h r = 1 - normSq (α r) := by rw [normSq_apply]
    change -((fld (e r) (α r)).re * (α r).re + (α r).re * (fld (e r) (α r)).re +
      ((fld (e r) (α r)).im * (α r).im + (α r).im * (fld (e r) (α r)).im)) = c r * h r
    have e3 : c r * h r = -2 * (normSq (α r) * (1 - normSq (α r)) / normSq (e r - α r)) := by
      rw [e2]; simp only [hc]; ring
    rw [e3, ← key]; ring
  have hcc : ContinuousOn c (Icc 0 (L : ℝ)) := by
    refine ((continuousOn_const.mul (continuous_normSq.comp_continuousOn hαc)).div
      (continuous_normSq.comp_continuousOn (hec.continuousOn.sub hαc)) fun r hr => ?_).neg
    exact (normSq_pos.2 (hne r hr)).ne'
  set ct : ℝ → ℝ := IccExtend h0L (restrict (Icc 0 (L : ℝ)) c) with hct
  have hctc : Continuous ct := hcc.restrict.Icc_extend'
  have hctv : ∀ r ∈ Icc (0 : ℝ) L, ct r = c r := fun r hr => by
    rw [hct, IccExtend_of_mem h0L _ hr]; rfl
  set C : ℝ → ℝ := fun r => ∫ u in (0 : ℝ)..r, ct u with hC
  have hCd : ∀ r, HasDerivAt C (ct r) r := fun r =>
    (hctc.integral_hasStrictDerivAt 0 r).hasDerivAt
  set g : ℝ → ℝ := fun r => h r * Real.exp (-C r) with hg
  have hgd : ∀ r ∈ Icc (0 : ℝ) L, HasDerivWithinAt g 0 (Icc 0 (L : ℝ)) r := by
    intro r hr
    have := (hhd r hr).mul ((hCd r).neg.exp.hasDerivWithinAt (s := Icc 0 (L : ℝ)))
    refine this.congr_deriv ?_
    simp only [hctv r hr, Pi.neg_apply]; ring
  have hgc : ∀ r ∈ Icc (0 : ℝ) L, g r = g 0 :=
    constant_of_has_deriv_right_zero (fun r hr => (hgd r hr).continuousWithinAt) fun r hr =>
      (hgd r (Ico_subset_Icc_self hr)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hr)
  have hαD : MapsTo α (Icc 0 (L : ℝ)) IGBlueprint.D := by
    intro r hr
    have hz1 : ‖z‖ < 1 := by simpa [IGBlueprint.D] using hz
    have h00 : 0 < h 0 := by
      have : h 0 = 1 - ‖z‖ ^ 2 := by
        rw [← normSq_eq_norm_sq, normSq_apply]; simp only [hh, hα0]
      rw [this]
      exact sub_pos.2 (pow_lt_one₀ (norm_nonneg _) hz1 two_ne_zero)
    have hg0 : 0 < g 0 := mul_pos h00 (Real.exp_pos _)
    rw [← hgc r hr] at hg0
    have hpos : 0 < h r := pos_of_mul_pos_left hg0 (Real.exp_pos _).le
    have h2 : ‖α r‖ ^ 2 < 1 := by
      rw [← normSq_eq_norm_sq, normSq_apply]
      simp only [hh] at hpos
      linarith
    have h3 : ‖α r‖ < 1 := by
      by_contra h4
      exact absurd h2 (not_lt.2 (one_le_pow₀ (not_lt.1 h4)))
    simpa [IGBlueprint.D] using h3
  exact ⟨α, hα0, hαD, hαd'⟩

end IGBlueprint.Lib.N36_3
