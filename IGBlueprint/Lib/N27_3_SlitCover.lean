import IGBlueprint.Lib.N27_3ArmNest

/-! A listed nest around the image of a compact set that may meet a short flat
interval around zero, pushed through a collar map. Used for the slit transition
of node 27.3. -/

set_option autoImplicit false
noncomputable section
open Set Topology Complex Filter Metric

namespace IGBlueprint.Lib.N27_3
open IGBlueprint IGBlueprint.Lib.N4_1 IGBlueprint.Lib.N5_2 IGBlueprint.Lib.N27_4

/-- Three nested rational mushrooms around a compact set meeting the real line
in a short interval. -/
theorem exists_flat_mushrooms {K : Set ℂ} (hKc : IsCompact K)
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hKH : ∀ z ∈ K, z ∈ H ∨ z ∈ Complex.ofReal '' Ioo (-δ₀) δ₀)
    {r_free : ℝ} (hr : δ₀ < r_free) :
    ∃ m₁ m₂ m₃ : MushroomSpec,
      m₁.valid ∧ m₂.valid ∧ m₃.valid ∧
      m₁.strictlyWithin m₂ ∧ m₂.strictlyWithin m₃ ∧
      δ₀ < (m₁.δ : ℝ) ∧ (m₃.δ : ℝ) < r_free ∧
      K ∩ H ⊆ m₁.insideSet := by
  -- Pick three rational collar widths `0 < δ₁ < δ₂ < δ₃ < r_free`.
  obtain ⟨δ₃, hδ₃0, hδ₃_lt⟩ := exists_rat_btwn hr
  obtain ⟨δ₂, hδ₂0, hδ₂_lt⟩ := exists_rat_btwn hδ₃0
  obtain ⟨δ₁, hδ₁0, hδ₁_lt⟩ := exists_rat_btwn hδ₂0
  have hδ₁_pos : (0 : ℝ) < δ₁ := hδ₀.trans hδ₁0
  have hδ₂_pos : (0 : ℝ) < δ₂ := hδ₀.trans hδ₂0
  have hδ₃_pos : (0 : ℝ) < δ₃ := hδ₀.trans hδ₃0
  -- Outside `|z.re| < δ₁`, `K` is a compact subset of `H`, so `z.im` attains a positive minimum!
  let K_out : Set ℂ := K ∩ {z : ℂ | (δ₁ : ℝ) ≤ |z.re|}
  have hKout_cpt : IsCompact K_out :=
    hKc.inter_right (isClosed_le continuous_const (continuous_abs.comp Complex.continuous_re))
  have hmin_im : ∃ h0 : ℝ, 0 < h0 ∧ ∀ z ∈ K_out, h0 ≤ z.im := by
    rcases K_out.eq_empty_or_nonempty with hEmp | hNe
    · exact ⟨1, one_pos, fun z hz => by rw [hEmp] at hz; exact hz.elim⟩
    · obtain ⟨z₀, hz₀, hmin⟩ := hKout_cpt.exists_isMinOn hNe Complex.continuous_im.continuousOn
      have hz₀H : z₀ ∈ H := by
        rcases hKH z₀ hz₀.1 with h | ⟨t, ht, he⟩
        · exact h
        · have h1 : (δ₁ : ℝ) ≤ |z₀.re| := hz₀.2
          rw [← he, Complex.ofReal_re] at h1
          exact absurd (abs_lt.2 ht) (not_lt.2 (hδ₁0.le.trans h1))
      exact ⟨z₀.im, hz₀H, fun z hz => hmin hz⟩
  obtain ⟨h0, hh0_pos, hh0_le⟩ := hmin_im
  -- Upper bound on `|z.re|` and `z.im` over compact `K`.
  obtain ⟨M, hM⟩ := hKc.isBounded.subset_closedBall (0 : ℂ)
  let B : ℝ := max (max M (δ₃ : ℝ)) h0 + 1
  have hB_pos : 0 < B := by positivity
  -- Choose rational `0 < hN₃ < hN₂ < hN₁ < h0`, `L₃ < L₂ < L₁ < -B`, `B < R₁ < R₂ < R₃`, `B < hT₁ < hT₂ < hT₃`.
  obtain ⟨hN₁, hhN₁_pos, hhN₁_lt⟩ := exists_rat_btwn hh0_pos
  obtain ⟨hN₂, hhN₂_pos, hhN₂_lt⟩ := exists_rat_btwn hhN₁_pos
  obtain ⟨hN₃, hhN₃_pos, hhN₃_lt⟩ := exists_rat_btwn hhN₂_pos
  obtain ⟨L₁, hL₁1, hL₁2⟩ := exists_rat_btwn (show -B - 1 < -B by linarith)
  obtain ⟨L₂, hL₂1, hL₂2⟩ := exists_rat_btwn (show (L₁ : ℝ) - 1 < (L₁ : ℝ) by linarith)
  obtain ⟨L₃, hL₃1, hL₃2⟩ := exists_rat_btwn (show (L₂ : ℝ) - 1 < (L₂ : ℝ) by linarith)
  obtain ⟨R₁, hR₁1, hR₁2⟩ := exists_rat_btwn (show B < B + 1 by linarith)
  obtain ⟨R₂, hR₂1, hR₂2⟩ := exists_rat_btwn (show (R₁ : ℝ) < (R₁ : ℝ) + 1 by linarith)
  obtain ⟨R₃, hR₃1, hR₃2⟩ := exists_rat_btwn (show (R₂ : ℝ) < (R₂ : ℝ) + 1 by linarith)
  obtain ⟨hT₁, hhT₁1, hhT₁2⟩ := exists_rat_btwn (show B < B + 1 by linarith)
  obtain ⟨hT₂, hhT₂1, hhT₂2⟩ := exists_rat_btwn (show (hT₁ : ℝ) < (hT₁ : ℝ) + 1 by linarith)
  obtain ⟨hT₃, hhT₃1, hhT₃2⟩ := exists_rat_btwn (show (hT₂ : ℝ) < (hT₂ : ℝ) + 1 by linarith)
  let m₁ : MushroomSpec := ⟨δ₁, hN₁, L₁, R₁, hT₁⟩
  let m₂ : MushroomSpec := ⟨δ₂, hN₂, L₂, R₂, hT₂⟩
  let m₃ : MushroomSpec := ⟨δ₃, hN₃, L₃, R₃, hT₃⟩
  have hB_ge_M : M ≤ B - 1 := by dsimp [B]; linarith [le_max_left M (δ₃ : ℝ), le_max_left (max M (δ₃ : ℝ)) h0]
  have hB_ge_δ₃ : (δ₃ : ℝ) ≤ B - 1 := by dsimp [B]; linarith [le_max_right M (δ₃ : ℝ), le_max_left (max M (δ₃ : ℝ)) h0]
  have hB_ge_h0 : h0 ≤ B - 1 := by dsimp [B]; linarith [le_max_right (max M (δ₃ : ℝ)) h0]
  refine ⟨m₁, m₂, m₃,
    ⟨hδ₁_pos, hhN₁_pos, by linarith, by linarith, by linarith⟩,
    ⟨hδ₂_pos, hhN₂_pos, by linarith, by linarith, by linarith⟩,
    ⟨hδ₃_pos, hhN₃_pos, by linarith, by linarith, by linarith⟩,
    ⟨hδ₁_lt, hhN₂_lt, hL₂2, hR₂1, hhT₂1⟩,
    ⟨hδ₂_lt, hhN₃_lt, hL₃2, hR₃1, hhT₃1⟩,
    hδ₁0, hδ₃_lt, ?_⟩
  intro z ⟨hzK, hzH⟩
  have hnorm : ‖z‖ ≤ M := by simpa [Metric.mem_closedBall, dist_zero_right] using hM hzK
  have hre_bd : |z.re| ≤ M := (Complex.abs_re_le_norm z).trans hnorm
  have him_bd : z.im ≤ M := (le_abs_self z.im).trans ((Complex.abs_im_le_norm z).trans hnorm)
  by_cases hstem : |z.re| < (δ₁ : ℝ)
  · left
    exact ⟨(abs_lt.1 hstem).1, (abs_lt.1 hstem).2, hzH, by linarith⟩
  · right
    have hKout : z ∈ K_out := ⟨hzK, not_lt.1 hstem⟩
    exact ⟨by linarith [(abs_le.1 hre_bd).1], by linarith [(abs_le.1 hre_bd).2],
      lt_of_lt_of_le hhN₁_lt (hh0_le z hKout), by linarith⟩

/-- The pushed version of the three mushrooms. -/
theorem exists_flat_pushed_nest {q : ℂ → ℂ} {r ρ : ℝ} (hq : CollarMap q r) (hρ : 0 < ρ)
    (hρr : ρ ≤ r) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hδρ : δ₀ < ρ) {K : Set ℂ} (hK : IsCompact K)
    (hKH : ∀ z ∈ K, z ∈ H ∨ z ∈ Complex.ofReal '' Ioo (-δ₀) δ₀) :
    ∃ N : Nest, N.valid ∧ q '' K ⊆ capRel N.inner ∧
      closure (points N.outer.inside) ⊆ q '' (H ∪ Complex.ofReal '' Ioo (-ρ) ρ) := by
  obtain ⟨m₁, m₂, m₃, hv₁, hv₂, hv₃, h12, h23, h0, h3, hcov⟩ :=
    exists_flat_mushrooms hK hδ₀ hKH hδρ
  have hδ12 : (m₁.δ : ℝ) < m₂.δ := by exact_mod_cast h12.1
  have hδ23 : (m₂.δ : ℝ) < m₃.δ := by exact_mod_cast h23.1
  have hC₁ := IGBlueprint.Lib.N27_4.MushroomSpec.toCap_valid hv₁
  have hC₂ := IGBlueprint.Lib.N27_4.MushroomSpec.toCap_valid hv₂
  have hC₃ := IGBlueprint.Lib.N27_4.MushroomSpec.toCap_valid hv₃
  have hsmall (C : Cap) (hr : C.r < ρ) (hl : -ρ < C.l) : C.flat ⊆ Ioo (-ρ) ρ :=
    fun x hx => ⟨lt_of_lt_of_le hl hx.1, lt_of_le_of_lt hx.2 hr⟩
  have hsm : Ioo (-ρ) ρ ⊆ Ioo (-r) r := Ioo_subset_Ioo (neg_le_neg hρr) hρr
  have hcl (C : Cap) (hC : C.valid) (hf : C.flat ⊆ Ioo (-ρ) ρ) :
      closure (points C.inside) ⊆ H ∪ Complex.ofReal '' Ioo (-ρ) ρ :=
    (closure_points_subset hC).trans (union_subset_union_right _ (image_mono hf))
  have hU : IsOpen (H ∪ Metric.ball (0 : ℂ) r) := isOpen_halfPlane.union Metric.isOpen_ball
  have himg (C : Cap) (hC : C.valid) (hf : C.flat ⊆ Ioo (-ρ) ρ) :=
    image_cap_valid (C := C) hC hU hq.diff
      ((hcl C hC hf).trans (union_subset_union_right _ (by
        rintro _ ⟨t, ht, rfl⟩
        exact ofReal_mem_ball (hsm ht))))
      (hq.inj.mono ((hcl C hC hf).trans (union_subset_union_right _ (image_mono hsm))))
      hq.mapsH hq.zero (fun x hx => (hq.real x (hsm (hf hx))).1)
      (hq.mono.mono (hf.trans hsm)) (fun x hx => (hq.real x (hsm (hf hx))).2)
  have hf₁ : m₁.toCap.flat ⊆ Ioo (-ρ) ρ :=
    hsmall _ (show (m₁.δ : ℝ) < ρ by linarith) (show -ρ < -(m₁.δ : ℝ) by linarith)
  have hf₂ : m₂.toCap.flat ⊆ Ioo (-ρ) ρ :=
    hsmall _ (show (m₂.δ : ℝ) < ρ by linarith) (show -ρ < -(m₂.δ : ℝ) by linarith)
  have hf₃ : m₃.toCap.flat ⊆ Ioo (-ρ) ρ :=
    hsmall _ (show (m₃.δ : ℝ) < ρ by linarith) (show -ρ < -(m₃.δ : ℝ) by linarith)
  obtain ⟨ho₁, hD₁, -, -, hI₁, -⟩ := himg _ hC₁ hf₁
  obtain ⟨ho₂, hD₂, hF₂, hi₂, hI₂, hE₂⟩ := himg _ hC₂ hf₂
  obtain ⟨ho₃, hD₃, hF₃, hi₃, hI₃, hE₃⟩ := himg _ hC₃ hf₃
  have hlr (C D : Cap) (hC : C.valid) (hD : D.valid) (h : C.within D)
      (hfD : D.flat ⊆ Ioo (-ρ) ρ) (ho : IsOpen (q '' points C.inside))
      (ho' : IsOpen (q '' points D.inside)) :
      (imageCap D q ho').l < (imageCap C q ho).l ∧ (imageCap C q ho).r < (imageCap D q ho').r := by
    have h1 : C.l ≤ C.r := (hC.1.trans hC.2.1).le
    have h2 : D.l ≤ D.r := (hD.1.trans hD.2.1).le
    have hDl : D.l ∈ Ioo (-r) r := hsm (hfD ⟨le_rfl, h2⟩)
    have hDr : D.r ∈ Ioo (-r) r := hsm (hfD ⟨h2, le_rfl⟩)
    have hCl : C.l ∈ Ioo (-r) r :=
      ⟨hDl.1.trans h.1, lt_of_le_of_lt h1 (h.2.1.trans hDr.2)⟩
    have hCr : C.r ∈ Ioo (-r) r :=
      ⟨lt_of_lt_of_le (hDl.1.trans h.1) h1, h.2.1.trans hDr.2⟩
    exact ⟨hq.mono hDl hCl h.1, hq.mono hCr hDr h.2.1⟩
  have hw12 := IGBlueprint.Lib.N27_4.MushroomSpec.toCap_within hv₁ hv₂ h12
  have hw23 := IGBlueprint.Lib.N27_4.MushroomSpec.toCap_within hv₂ hv₃ h23
  refine ⟨⟨imageCap m₁.toCap q ho₁, imageCap m₂.toCap q ho₂, imageCap m₃.toCap q ho₃⟩,
    ⟨hD₁, hD₂, hD₃, ?_, ?_⟩, ?_, ?_⟩
  · have h := hlr _ _ hC₁ hC₂ hw12 hf₂ ho₁ ho₂
    exact mapped_cap_within hC₂ hw12 hF₂ hi₂ hI₁ hI₂ hE₂ h.1 h.2
  · have h := hlr _ _ hC₂ hC₃ hw23 hf₃ ho₂ ho₃
    exact mapped_cap_within hC₃ hw23 hF₃ hi₃ hI₂ hI₃ hE₃ h.1 h.2
  · rintro _ ⟨z, hz, rfl⟩
    rcases hKH z hz with hzH | ⟨t, ht, rfl⟩
    · exact Or.inl (mem_image_of_mem q (show z ∈ points m₁.toCap.inside from hcov ⟨hz, hzH⟩))
    · have htδ : |t| < (m₁.δ : ℝ) := (abs_lt.2 ht).trans h0
      obtain ⟨ht1, ht2⟩ := abs_lt.1 htδ
      have hl : -(m₁.δ : ℝ) ∈ Ioo (-r) r :=
        hsm (hf₁ ⟨le_rfl, (hC₁.1.trans hC₁.2.1).le⟩)
      have hr' : (m₁.δ : ℝ) ∈ Ioo (-r) r :=
        hsm (hf₁ ⟨(hC₁.1.trans hC₁.2.1).le, le_rfl⟩)
      have htr : t ∈ Ioo (-r) r := ⟨hl.1.trans ht1, ht2.trans hr'.2⟩
      refine Or.inr ⟨(q (t : ℂ)).re, ⟨hq.mono hl htr ht1, hq.mono htr hr' ht2⟩, ?_⟩
      exact Complex.ext (by simp) (by simp [(hq.real t htr).1])
  · have hc : IsCompact (q '' closure (points m₃.toCap.inside)) :=
      (isCompact_closure_points hC₃).image_of_continuousOn
        (hq.diff.continuousOn.mono ((hcl _ hC₃ hf₃).trans (union_subset_union_right _ (by
          rintro _ ⟨t, ht, rfl⟩
          exact ofReal_mem_ball (hsm ht)))))
    refine (closure_minimal (show points (imageCap m₃.toCap q ho₃).inside ⊆ _ from
      image_mono subset_closure) hc.isClosed).trans (image_mono (hcl _ hC₃ hf₃))

/-- Listed coverage of the pushed compact, avoiding a point outside the image
and finitely many boundary points. -/
theorem slit_nest {q : ℂ → ℂ} {r : ℝ} (hq : CollarMap q r) {δ₀ ρ : ℝ} (hδ₀ : 0 < δ₀)
    (hδρ : δ₀ < ρ) (hρr : ρ ≤ r) {K : Set ℂ} (hK : IsCompact K)
    (hKH : ∀ z ∈ K, z ∈ H ∨ z ∈ Complex.ofReal '' Ioo (-δ₀) δ₀)
    {E : Set ℝ} (hE : ∀ t ∈ Ioo (-ρ) ρ, (q t).re ∉ E) {w₀ : ℂ} (hw : w₀ ∈ H)
    (hwq : w₀ ∉ q '' H) :
    ∃ N ∈ listedNests, q '' K ⊆ capRel N.inner ∧
      closure (points N.outer.inside) ⊆ q '' (H ∪ Complex.ofReal '' Ioo (-ρ) ρ) ∧
      w₀ ∉ closure (points N.outer.inside) ∧ ∀ x ∈ Ioo N.outer.l N.outer.r, x ∉ E := by
  have hρ : 0 < ρ := hδ₀.trans hδρ
  obtain ⟨M, hM, hKM, hMS⟩ := exists_flat_pushed_nest hq hρ hρr hδ₀ hδρ hK hKH
  set S : Set ℂ := q '' (H ∪ Complex.ofReal '' Ioo (-ρ) ρ) with hS
  have hrel : ∀ w ∈ S, ∃ ε > 0, Metric.ball w ε ∩ upperClosed ⊆ S :=
    fun w hw => collar_image_relOpen hq hρr hw
  choose! ε hε hball using hrel
  set O : Set ℂ := ⋃ w ∈ S, Metric.ball w (ε w) with hOdef
  have hO : IsOpen O := isOpen_biUnion fun _ _ => Metric.isOpen_ball
  have hSO : S ⊆ O := fun w hw => mem_iUnion₂.2 ⟨w, hw, Metric.mem_ball_self (hε w hw)⟩
  have hOS : O ∩ upperClosed ⊆ S := by
    rintro x ⟨hx, hxu⟩
    obtain ⟨w, hw, hxw⟩ := mem_iUnion₂.1 hx
    exact hball w hw ⟨hxw, hxu⟩
  have hqK : IsCompact (q '' K) := by
    refine hK.image_of_continuousOn (hq.diff.continuousOn.mono fun z hz => ?_)
    rcases hKH z hz with h | ⟨t, ht, rfl⟩
    · exact Or.inl h
    · exact Or.inr (ofReal_mem_ball
        (Ioo_subset_Ioo (neg_le_neg (hδρ.le.trans hρr)) (hδρ.le.trans hρr) ht))
  obtain ⟨N, hN, h1, h2⟩ := exists_listed hM hqK hKM hO (hMS.trans hSO)
  have h2' : closure (points N.outer.inside) ⊆ S := h2.trans hOS
  refine ⟨N, hN, h1, h2', fun hwc => ?_, fun x hx hxE => ?_⟩
  · obtain ⟨u, hu | ⟨t, ht, rfl⟩, he⟩ := h2' hwc
    · exact hwq ⟨u, hu, he⟩
    · have htr : t ∈ Ioo (-r) r := Ioo_subset_Ioo (neg_le_neg hρr) hρr ht
      have him := (hq.real t htr).1
      rw [he] at him
      exact (show 0 < w₀.im from hw).ne' him
  · have hN' := (valid_of_listed hN).2.2.1
    obtain ⟨u, hu | ⟨t, ht, rfl⟩, he⟩ := h2' (arm_flat_closure hN' (Ioo_subset_Icc_self hx))
    · have h3 : 0 < (q u).im := hq.mapsH hu
      rw [he, Complex.ofReal_im] at h3
      exact lt_irrefl 0 h3
    · have h3 := hE t ht
      rw [he, Complex.ofReal_re] at h3
      exact h3 hxE

end IGBlueprint.Lib.N27_3
