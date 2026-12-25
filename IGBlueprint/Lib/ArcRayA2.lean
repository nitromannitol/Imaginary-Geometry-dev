import IGBlueprint.Lib.ArcRayA

/-! # A simple arc from 0 is the prefix of a canonical ray: group A, second part

`openedArc`: the circle over the new part of the arc is one open arc, with both ends over `α u`.
`smallRight`: as the end falls to a fixed start, the length of this arc tends to 0. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.ArcRay
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N24_3Fin (Hull capOf ext Trans DiskStep Fam F J kr mem_punc)

/-! ## Angles -/

theorem cis_periodic : Function.Periodic cis (2 * π) := fun x => by
  unfold cis
  rw [show ((x + 2 * π : ℝ) : ℂ) * Complex.I = (x : ℂ) * Complex.I + 2 * π * Complex.I by push_cast; ring,
    Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

theorem cis_continuous : Continuous cis := by unfold cis; fun_prop

theorem cis_norm (x : ℝ) : ‖cis x‖ = 1 := Complex.norm_exp_ofReal_mul_I x

theorem cis_ne (x : ℝ) : cis x ≠ 0 := Complex.exp_ne_zero _

/-- Every point of the circle has an angle in a given half open turn. -/
theorem exists_angle (c : ℝ) {z : ℂ} (hz : ‖z‖ = 1) : ∃ t ∈ Ico c (c + 2 * π), cis t = z := by
  refine ⟨toIcoMod Real.two_pi_pos c z.arg, toIcoMod_mem_Ico _ _ _, ?_⟩
  rw [← self_sub_toIcoDiv_zsmul, cis_periodic.sub_zsmul_eq]
  have h := Complex.norm_mul_exp_arg_mul_I z
  rwa [hz, Complex.ofReal_one, one_mul] at h

theorem cis_dist (s t : ℝ) : ‖cis s - cis t‖ ≤ |s - t| := by
  have h : cis s - cis t = cis t * (Complex.exp (Complex.I * ((s - t : ℝ) : ℂ)) - 1) := by
    unfold cis
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    push_cast; ring
  rw [h, norm_mul, cis_norm, one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

/-! ## Piece 3 -/

/-- The parameter of the arc along the circle is a continuous function of the angle. -/
theorem exists_param (h1 : Hulls) {α : ℝ → ℂ} (hα : Arc α) {v : ℝ} (hv : v ∈ Ioc (0 : ℝ) 1) :
    ∃ r : ℝ → ℝ, Continuous r ∧ ∀ θ, r θ ∈ Icc 0 v ∧ α (r θ) = F (Kp α v) (cis θ) := by
  have hK := (h1 α hα v hv).1
  let e : Icc (0 : ℝ) 1 → ℂ := fun t => α t
  have he : IsClosedEmbedding e := Continuous.isClosedEmbedding (continuousOn_iff_continuous_restrict.1 hα.cont)
    fun s t h => Subtype.ext (hα.inj s.2 t.2 h)
  have hex : ∀ θ : ℝ, ∃ s : Icc (0 : ℝ) 1, (s : ℝ) ∈ Icc 0 v ∧ e s = F (Kp α v) (cis θ) := fun θ => by
    obtain ⟨s, hs, h⟩ : F (Kp α v) (cis θ) ∈ α '' Icc 0 v := hK.F_circle (cis_norm θ)
    exact ⟨⟨s, hs.1, hs.2.trans hv.2⟩, hs, h⟩
  choose s hs hsF using hex
  have hc : Continuous fun θ => F (Kp α v) (cis θ) :=
    hK.F_cont.comp_continuous cis_continuous fun θ => ⟨by simpa using (cis_norm θ).le, cis_ne θ⟩
  have hs' : Continuous s := by
    refine he.isEmbedding.continuous_iff.2 ?_
    have h : e ∘ s = fun θ => F (Kp α v) (cis θ) := funext hsF
    rw [h]; exact hc
  exact ⟨fun θ => s θ, continuous_subtype_val.comp hs', fun θ => ⟨hs θ, hsF θ⟩⟩

/-- **Piece 3.** -/
theorem openedArc (h1 : Hulls) (h2 : Accesses) : OpenedArc := by
  intro α hα u v hu huv hv
  have hv' : v ∈ Ioc (0 : ℝ) 1 := ⟨hu.trans huv, hv⟩
  obtain ⟨x, y, ha⟩ := h2 α hα
  obtain ⟨r, hr, hrF⟩ := exists_param h1 hα hv'
  have hπ := Real.pi_pos
  have hI : ∀ {s : ℝ}, s ∈ Icc 0 v → s ∈ Icc (0 : ℝ) 1 := fun hs => ⟨hs.1, hs.2.trans hv⟩
  have hval : ∀ θ : ℝ, ∀ s ∈ Icc 0 v, F (Kp α v) (cis θ) = α s → r θ = s := fun θ s hs h =>
    hα.inj (hI (hrF θ).1) (hI hs) ((hrF θ).2.trans h)
  have hper : ∀ θ : ℝ, r (θ + 2 * π) = r θ := fun θ =>
    hval _ _ (hrF θ).1 (by rw [cis_periodic θ, (hrF θ).2])
  obtain ⟨c, -, hc⟩ := exists_angle 0 (ha.root_norm v hv')
  obtain ⟨t, ht, htx⟩ := exists_angle c (ha.tip_norm v hv')
  have hrc : r c = 0 := hval c 0 ⟨le_rfl, hv'.1.le⟩ (by rw [hc, ha.root v hv', hα.zero])
  have hrt : r t = v := hval t v ⟨hv'.1.le, le_rfl⟩ (by rw [htx, ha.tip v hv'])
  have hrc' : r (c + 2 * π) = 0 := by rw [hper, hrc]
  have hct : c < t := lt_of_le_of_ne ht.1 fun h => by rw [← h, hrc] at hrt; exact hv'.1.ne hrt
  obtain ⟨a, ⟨ha1, ha2⟩, hra⟩ := intermediate_value_Ioo hct.le hr.continuousOn
    (show u ∈ Ioo (r c) (r t) by rw [hrc, hrt]; exact ⟨hu, huv⟩)
  obtain ⟨b, ⟨hb1, hb2⟩, hrb⟩ := intermediate_value_Ioo' ht.2.le hr.continuousOn
    (show u ∈ Ioo (r (c + 2 * π)) (r t) by rw [hrc', hrt]; exact ⟨hu, huv⟩)
  -- no third angle over `α u`
  have honly : ∀ θ ∈ Ico c (c + 2 * π), r θ = u → θ = a ∨ θ = b := by
    intro θ hθ hθu
    by_contra! hne
    have hf := fibre_le h1 hα hv' (r := u) ⟨hu.le, huv.le⟩
    have hm : ∀ s : ℝ, r s = u → cis s ∈ {z : ℂ | ‖z‖ = 1 ∧ F (Kp α v) z = α u} := fun s hs =>
      ⟨cis_norm s, by rw [← (hrF s).2, hs]⟩
    have hd : ∀ s s' : ℝ, s ∈ Ico c (c + 2 * π) → s' ∈ Ico c (c + 2 * π) → s ≠ s' → cis s ≠ cis s' :=
      fun s s' hs hs' h he => h (SectorSeparation.eq_of_cis_eq he (by linarith [hs.2, hs'.1])
        (by linarith [hs'.2, hs.1]))
    have hA : a ∈ Ico c (c + 2 * π) := ⟨ha1.le, ha2.trans ht.2⟩
    have hB : b ∈ Ico c (c + 2 * π) := ⟨(hct.trans hb1).le, hb2⟩
    have h3 : ({cis a, cis b, cis θ} : Set ℂ).encard = 3 := encard_eq_three.2
      ⟨_, _, _, hd a b hA hB (ha2.trans hb1).ne, hd a θ hA hθ (Ne.symm hne.1), hd b θ hB hθ (Ne.symm hne.2), rfl⟩
    have h4 : ({cis a, cis b, cis θ} : Set ℂ) ⊆ {z : ℂ | ‖z‖ = 1 ∧ F (Kp α v) z = α u} := by
      rintro z (rfl | rfl | rfl)
      exacts [hm a hra, hm b hrb, hm θ hθu]
    have h5 := (encard_le_encard h4).trans hf
    rw [h3] at h5
    have h6 : (3 : ℕ) ≤ 2 := by exact_mod_cast h5
    omega
  have hin : ∀ θ ∈ Ioo a b, u < r θ := by
    intro θ hθ
    by_contra! h
    obtain ⟨s, hs, hsu⟩ := isPreconnected_Ioo.intermediate_value hθ ⟨ha2, hb1⟩ hr.continuousOn
      ⟨h, by rw [hrt]; exact huv.le⟩
    rcases honly s ⟨(ha1.trans hs.1).le, hs.2.trans hb2⟩ hsu with h' | h'
    · exact hs.1.ne' h'
    · exact hs.2.ne h'
  have hleft : ∀ θ ∈ Ico c a, r θ < u := by
    intro θ hθ
    by_contra! h
    obtain ⟨s, hs, hsu⟩ := isPreconnected_Ico.intermediate_value (left_mem_Ico.2 ha1) hθ hr.continuousOn
      ⟨by rw [hrc]; exact hu.le, h⟩
    rcases honly s ⟨hs.1, hs.2.trans (ha2.trans ht.2)⟩ hsu with h' | h'
    · exact hs.2.ne h'
    · exact (hs.2.trans (ha2.trans hb1)).ne h'
  have hright : ∀ θ ∈ Ioc b (c + 2 * π), r θ < u := by
    intro θ hθ
    by_contra! h
    obtain ⟨s, hs, hsu⟩ := isPreconnected_Ioc.intermediate_value (right_mem_Ioc.2 hb2) hθ hr.continuousOn
      ⟨by rw [hrc']; exact hu.le, h⟩
    have hs2 : s < c + 2 * π := lt_of_le_of_ne hs.2 fun he => by rw [he, hrc'] at hsu; exact hu.ne hsu
    rcases honly s ⟨(hct.trans (hb1.trans hs.1)).le, hs2⟩ hsu with h' | h'
    · exact ((ha2.trans hb1).trans hs.1).ne' h'
    · exact hs.1.ne' h'
  refine ⟨a, b, ha2.trans hb1, by linarith, by rw [← (hrF a).2, hra], by rw [← (hrF b).2, hrb], fun θ hθ => ?_⟩
  have hiff : F (Kp α v) (cis θ) ∈ α '' Ioc u v ↔ u < r θ := by
    constructor
    · rintro ⟨s, hs, h⟩
      rw [hval θ s ⟨hu.le.trans hs.1.le, hs.2⟩ h.symm]; exact hs.1
    · exact fun h => ⟨r θ, ⟨h, (hrF θ).1.2⟩, (hrF θ).2⟩
  rw [hiff]
  refine ⟨fun h => ?_, hin θ⟩
  have h7 : a < θ := lt_of_le_of_ne hθ.1 fun he => by rw [← he, hra] at h; exact lt_irrefl _ h
  refine ⟨h7, ?_⟩
  by_contra! hbθ
  rcases le_or_gt θ (c + 2 * π) with h8 | h8
  · rcases hbθ.eq_or_lt with he | hl
    · rw [← he, hrb] at h; exact lt_irrefl _ h
    · exact lt_asymm h (hright θ ⟨hl, h8⟩)
  · have h9 := hper (θ - 2 * π)
    rw [sub_add_cancel] at h9
    rw [h9] at h
    rcases (show θ - 2 * π ≤ a by linarith [hθ.2]).eq_or_lt with he | hl
    · rw [he, hra] at h; exact lt_irrefl _ h
    · exact lt_asymm h (hleft _ ⟨by linarith, hl⟩)

/-! ## Piece 7 -/

theorem re_quot (A p : ℂ) : ((A + p) / (A - p)).re = (‖A‖ ^ 2 - ‖p‖ ^ 2) / ‖A - p‖ ^ 2 := by
  rw [Complex.div_re, ← add_div, Complex.sq_norm, Complex.sq_norm, Complex.sq_norm]
  congr 1
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
  ring

/-- If a map of the disk which fixes 0 sends an arc of the circle `δ`-close to one point of the circle, the arc has
length at most `4 π δ`. -/
theorem arc_short {P : ℂ → ℂ} (hd : DifferentiableOn ℂ P (ball 0 1)) (hc : ContinuousOn P (closedBall 0 1))
    (hP : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖P z‖ ≤ 1) (h0 : P 0 = 0) {ξ : ℂ} (hξ : ‖ξ‖ = 1) {δ : ℝ} (hδ : 0 < δ) {a b : ℝ}
    (hab : a ≤ b) (hba : b ≤ a + 2 * π) (h : ∀ θ ∈ Ioo a b, ‖P (cis θ) - ξ‖ < δ) : b - a ≤ 4 * π * δ := by
  have hπ := Real.pi_pos
  let A : ℂ := ((1 + δ : ℝ) : ℂ) * ξ
  have hA : ‖A‖ = 1 + δ := by
    simp only [A]
    rw [norm_mul, hξ, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hne : ∀ z : ℂ, ‖z‖ ≤ 1 → A - P z ≠ 0 := fun z hz he => by
    have h2 := hP z hz
    rw [← sub_eq_zero.1 he, hA] at h2; linarith
  let g : ℂ → ℂ := fun z => (A + P z) / (A - P z)
  have hgc : ContinuousOn g (closedBall 0 1) :=
    (continuousOn_const.add hc).div (continuousOn_const.sub hc) fun z hz => hne z (by simpa using hz)
  have hgd : DiffContOnCl ℂ g (ball 0 |(1 : ℝ)|) := by
    rw [abs_one]
    refine ⟨((differentiableOn_const A).add hd).div ((differentiableOn_const A).sub hd)
      fun z hz => hne z (by simpa using (mem_ball_zero_iff.1 hz).le), ?_⟩
    rw [closure_ball _ one_ne_zero]; exact hgc
  have hA0 : A ≠ 0 := by rw [← norm_pos_iff, hA]; linarith
  have hg0 : g 0 = 1 := by
    simp only [g]; rw [h0, add_zero, sub_zero, div_self hA0]
  have hsph : sphere (0 : ℂ) 1 ⊆ closedBall 0 1 := sphere_subset_closedBall
  have hci : CircleIntegrable g 0 1 := ContinuousOn.circleIntegrable zero_le_one (hgc.mono hsph)
  have hmean : Real.circleAverage (fun z => (g z).re) 0 1 = 1 := by
    have h3 := Complex.reCLM.circleAverage_comp_comm hci
    rw [hgd.circleAverage, hg0] at h3
    exact h3.trans (by simp)
  let k : ℝ → ℝ := fun θ => (g (cis (θ + a))).re
  have hcm : ∀ θ : ℝ, circleMap 0 1 θ = cis θ := fun θ => by simp [circleMap, cis]
  have hint : ∫ θ in (0 : ℝ)..2 * π, k θ = 2 * π := by
    rw [Real.circleAverage_eq_integral_add a, smul_eq_mul, inv_mul_eq_iff_eq_mul₀ (by positivity), mul_one] at hmean
    simp only [hcm] at hmean
    exact hmean
  have hkc : Continuous k := by
    refine Complex.continuous_re.comp
      (hgc.comp_continuous (cis_continuous.comp (continuous_id.add continuous_const)) ?_)
    intro θ
    simpa using (cis_norm (θ + a)).le
  have hform : ∀ θ, k θ = ((1 + δ) ^ 2 - ‖P (cis (θ + a))‖ ^ 2) / ‖A - P (cis (θ + a))‖ ^ 2 := fun θ => by
    show ((A + P (cis (θ + a))) / (A - P (cis (θ + a)))).re = _
    rw [re_quot, hA]
  have hsq : ∀ θ : ℝ, ‖P (cis (θ + a))‖ ^ 2 ≤ 1 := fun θ =>
    pow_le_one₀ (norm_nonneg _) (hP _ (cis_norm _).le)
  have hk0 : ∀ θ, 0 ≤ k θ := fun θ => by
    rw [hform]
    exact div_nonneg (by nlinarith [hsq θ]) (sq_nonneg _)
  have hk1 : ∀ θ ∈ Ioo 0 (b - a), 1 / (2 * δ) ≤ k θ := fun θ hθ => by
    have h4 := h (θ + a) ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    have h5 : ‖A - P (cis (θ + a))‖ ≤ 2 * δ := by
      have h6 : A - P (cis (θ + a)) = (δ : ℂ) * ξ - (P (cis (θ + a)) - ξ) := by
        simp only [A]; push_cast; ring
      have h7 := norm_sub_le ((δ : ℂ) * ξ) (P (cis (θ + a)) - ξ)
      rw [norm_mul, hξ, mul_one, Complex.norm_real, Real.norm_of_nonneg hδ.le] at h7
      rw [h6]; linarith
    have h8 : 0 < ‖A - P (cis (θ + a))‖ := norm_pos_iff.2 (hne _ (cis_norm _).le)
    have h9 : ‖A - P (cis (θ + a))‖ ^ 2 ≤ (2 * δ) ^ 2 := pow_le_pow_left₀ h8.le h5 2
    rw [hform, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [hsq θ, mul_pos hδ hδ, mul_pos (mul_pos hδ hδ) hδ, mul_nonneg hδ.le (sub_nonneg.2 (hsq θ))]
  have h10 : ∫ _ in (0 : ℝ)..(b - a), 1 / (2 * δ) ≤ ∫ θ in (0 : ℝ)..(b - a), k θ :=
    intervalIntegral.integral_mono_on_of_le_Ioo (by linarith) intervalIntegrable_const (hkc.intervalIntegrable _ _) hk1
  have h11 : ∫ θ in (0 : ℝ)..(b - a), k θ ≤ ∫ θ in (0 : ℝ)..2 * π, k θ :=
    intervalIntegral.integral_mono_interval le_rfl (by linarith) (by linarith)
      (Eventually.of_forall hk0) (hkc.intervalIntegrable _ _)
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one_div] at h10
  rw [hint] at h11
  have h12 := h10.trans h11
  rw [div_le_iff₀ (by positivity)] at h12
  linarith

/-- **Piece 7.** -/
theorem smallRight (h1 : Hulls) (htl : TipLimit) (h3 : OpenedArc) : SmallRight := by
  intro α x y P hα ha hP u hu ε hε
  have hu' : u ∈ Ioc (0 : ℝ) 1 := ⟨hu.1, hu.2.le⟩
  have hK := (h1 α hα u hu').1
  obtain ⟨δ, hδ, hlim⟩ := Metric.tendsto_nhdsWithin_nhds.1 (htl α x y hα ha u hu) (ε / 16) (by positivity)
  refine ⟨δ, hδ, fun v huv hv hvδ z w hz hw hPz hPw => ?_⟩
  have hop := hP.opened u v hu.1 huv hv
  have huv' : u < v := by
    obtain ⟨r, hr, -⟩ := (hop z hz).1 hPz
    exact hr.1.trans_le hr.2
  have t := hP.trans u v hu.1 huv hv
  have hK₂ := (h1 α hα v ⟨hu.1.trans huv', hv⟩).1
  obtain ⟨a, b, hab, hba, -, -, hiff⟩ := h3 α hα u v hu.1 huv' hv
  have hclose : ∀ θ ∈ Ioo a b, ‖P u v (cis θ) - x u‖ < ε / 16 := by
    intro θ hθ
    have h4 := (hiff θ ⟨hθ.1.le, hθ.2.le.trans hba.le⟩).2 hθ
    have h5 := (hop (cis θ) (cis_norm θ)).2 h4
    obtain ⟨r, hr, hre⟩ := h4
    have h6 : N24_3Fin.J (Kp α u) (α r) = P u v (cis θ) := by
      rw [hre, ← t.rel (cis θ) (cis_norm θ).le (cis_ne θ)]
      exact hK.J_F (mem_punc.2 ⟨h5, t.ne _ (cis_norm θ).le (cis_ne θ)⟩)
    have h7 := hlim (x := r) hr.1 (by
      rw [Real.dist_eq, abs_of_pos (sub_pos.2 hr.1)]; linarith [hr.2])
    rwa [h6, dist_eq_norm] at h7
  have hlen := arc_short (t.diff hK hK₂) t.cont (fun z hz => t.le hz) t.zero (ha.tip_norm u hu')
    (δ := ε / 16) (by positivity) hab.le hba.le hclose
  have hang : ∀ z : ℂ, ‖z‖ = 1 → ‖P u v z‖ < 1 → ∃ θ ∈ Ioo a b, cis θ = z := by
    intro z hz hPz
    obtain ⟨θ, hθ, rfl⟩ := exists_angle a hz
    exact ⟨θ, (hiff θ ⟨hθ.1, hθ.2.le⟩).1 ((hop _ hz).1 hPz), rfl⟩
  obtain ⟨s, hs, rfl⟩ := hang z hz hPz
  obtain ⟨s', hs', rfl⟩ := hang w hw hPw
  refine (cis_dist s s').trans_lt ?_
  have h8 : |s - s'| < b - a := by
    rw [abs_lt]; constructor <;> linarith [hs.1, hs.2, hs'.1, hs'.2]
  have h9 := Real.pi_lt_four
  nlinarith

end IGBlueprint.Lib.ArcRay
