import IGBlueprint.Lib.N5_2FinA

/-!
# Node 5.2, final assembly, part B: a countable family of univalent maps

* `exists_family`: one countable family of maps `Sym 1` approximates each of them uniformly on a
  given closed smaller disc;
* `squeeze`: closeness on a closed disc gives the two inclusions of images;
* `exists_transition`: the transition map `F⁻¹ ∘ q`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N5_2Fin

open IGBlueprint

/-! ### A countable approximating family -/

theorem sym_id : Sym 1 id :=
  ⟨one_pos, differentiableOn_id, injOn_id _, fun x _ => by simp, fun _ _ h => h, rfl⟩

/-- **A countable family.** -/
theorem exists_family {r : ℝ} (hr : r < 1) : ∃ q : ℕ → ℂ → ℂ, (∀ n, Sym 1 (q n)) ∧
    ∀ F, Sym 1 F → ∀ ε : ℝ, 0 < ε → ∃ n, ∀ z ∈ closedBall (0 : ℂ) r, ‖q n z - F z‖ < ε := by
  have : CompactSpace (closedBall (0 : ℂ) r) := isCompact_iff_compactSpace.1
    (isCompact_closedBall _ _)
  let res : {F : ℂ → ℂ // Sym 1 F} → C(closedBall (0 : ℂ) r, ℂ) := fun F =>
    ⟨fun z => F.1 z, F.2.diff.continuousOn.comp_continuous continuous_subtype_val
      fun z => closedBall_subset_ball hr z.2⟩
  obtain ⟨t, htc, hts, hcl⟩ := TopologicalSpace.exists_countable_dense_subset (range res)
  have htne : t.Nonempty := by
    have h1 : res ⟨id, sym_id⟩ ∈ closure t := hcl (mem_range_self _)
    rcases t.eq_empty_or_nonempty with h | h
    · rw [h, closure_empty] at h1
      exact absurd h1 (notMem_empty _)
    · exact h
  obtain ⟨f, hf⟩ := htc.exists_eq_range htne
  have hfr : ∀ n, ∃ F, res F = f n := fun n => hts (hf ▸ mem_range_self n)
  choose q hq using hfr
  refine ⟨fun n => (q n).1, fun n => (q n).2, fun F hF ε hε => ?_⟩
  obtain ⟨g, hgt, hgd⟩ := Metric.mem_closure_iff.1 (hcl (mem_range_self (⟨F, hF⟩ :
    {F : ℂ → ℂ // Sym 1 F}))) ε hε
  rw [hf] at hgt
  obtain ⟨n, rfl⟩ := hgt
  refine ⟨n, fun z hz => ?_⟩
  have h1 := (ContinuousMap.dist_lt_iff hε).1 hgd ⟨z, hz⟩
  rw [← hq n, dist_comm, dist_eq_norm] at h1
  exact h1

/-- **Closeness gives the two inclusions of images.** -/
theorem squeeze {F : ℂ → ℂ} (hF : Sym 1 F) {ρ r₁ r₃ : ℝ} (hρ : 0 < ρ) (h1 : ρ < r₁) (h13 : r₁ < r₃)
    (h3 : r₃ < 1) : ∃ ε : ℝ, 0 < ε ∧ ∀ q, Sym 1 q →
      (∀ z ∈ closedBall (0 : ℂ) r₃, ‖q z - F z‖ < ε) →
      F '' closedBall 0 ρ ⊆ q '' ball 0 r₁ ∧ q '' closedBall 0 r₃ ⊆ F '' ball 0 1 := by
  have hFc : ContinuousOn F (closedBall 0 r₃) :=
    hF.diff.continuousOn.mono (closedBall_subset_ball h3)
  -- distance of the compact image to the complement
  have hFo : IsOpen (F '' ball 0 1) := by
    have hinj := hF.inj
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨z, hz, rfl⟩
    have hd := (hF.hasDerivAt hz)
    have hs := (hF.diff.analyticAt (isOpen_ball.mem_nhds hz)).hasStrictDerivAt
    have hm := hs.map_nhds_eq (hF.deriv_ne hz)
    rw [← hm]
    exact image_mem_map (isOpen_ball.mem_nhds hz)
  obtain ⟨δ₁, hδ₁, hδ₁'⟩ := ((isCompact_closedBall (0 : ℂ) r₃).image_of_continuousOn
    hFc).exists_thickening_subset_open hFo (image_mono (closedBall_subset_ball h3))
  -- the separation of `F` between the disc of radius `ρ` and nearby circles
  set s := (r₁ - ρ) / 2 with hsdef
  have hs : 0 < s := by rw [hsdef]; linarith
  have hK : IsCompact ((closedBall (0 : ℂ) ρ) ×ˢ (sphere (0 : ℂ) s)) :=
    (isCompact_closedBall _ _).prod (isCompact_sphere _ _)
  have hin : ∀ p ∈ (closedBall (0 : ℂ) ρ) ×ˢ (sphere (0 : ℂ) s), p.1 + p.2 ∈ ball (0 : ℂ) 1 := by
    rintro ⟨a, b⟩ ⟨ha, hb⟩
    rw [mem_ball_zero_iff]
    have ha' : ‖a‖ ≤ ρ := mem_closedBall_zero_iff.1 ha
    have hb' : ‖b‖ = s := mem_sphere_zero_iff_norm.1 hb
    calc ‖a + b‖ ≤ ‖a‖ + ‖b‖ := norm_add_le _ _
      _ < 1 := by rw [hb']; linarith
  have hin1 : ∀ p ∈ (closedBall (0 : ℂ) ρ) ×ˢ (sphere (0 : ℂ) s), p.1 ∈ ball (0 : ℂ) 1 :=
    fun p hp => mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hp.1).trans_lt (by linarith))
  have hcont : ContinuousOn (fun p : ℂ × ℂ => ‖F (p.1 + p.2) - F p.1‖)
      ((closedBall (0 : ℂ) ρ) ×ˢ (sphere (0 : ℂ) s)) :=
    ((hF.diff.continuousOn.comp (continuous_fst.add continuous_snd).continuousOn hin).sub
      (hF.diff.continuousOn.comp continuous_fst.continuousOn hin1)).norm
  have hne : ((closedBall (0 : ℂ) ρ) ×ˢ (sphere (0 : ℂ) s)).Nonempty :=
    ⟨(0, (s : ℂ)), mem_closedBall_self hρ.le, by simp [abs_of_pos hs]⟩
  obtain ⟨p₀, hp₀, hmin⟩ := hK.exists_isMinOn hne hcont
  set m := ‖F (p₀.1 + p₀.2) - F p₀.1‖ with hm
  have hmpos : 0 < m := by
    refine norm_pos_iff.2 (sub_ne_zero.2 fun he => ?_)
    have h2 := hF.inj (hin p₀ hp₀) (hin1 p₀ hp₀) he
    have h3 : p₀.2 = 0 := by
      have := congrArg (fun z => z - p₀.1) h2
      simpa using this
    have h4 := mem_sphere_zero_iff_norm.1 hp₀.2
    rw [h3, norm_zero] at h4
    linarith
  refine ⟨min δ₁ (m / 5), lt_min hδ₁ (by positivity), fun q hq hc => ⟨?_, ?_⟩⟩
  · rintro _ ⟨z, hz, rfl⟩
    have hz' : ‖z‖ ≤ ρ := mem_closedBall_zero_iff.1 hz
    have hsub : closedBall z s ⊆ ball (0 : ℂ) r₁ := by
      intro w hw
      rw [mem_ball_zero_iff]
      have h1 : ‖w - z‖ ≤ s := mem_closedBall_iff_norm.1 hw
      calc ‖w‖ = ‖(w - z) + z‖ := by rw [sub_add_cancel]
        _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
        _ < r₁ := by linarith
    have hsub1 : closedBall z s ⊆ ball (0 : ℂ) 1 := hsub.trans (ball_subset_ball (by linarith))
    have hr₃ : ∀ w ∈ closedBall z s, w ∈ closedBall (0 : ℂ) r₃ := fun w hw =>
      ball_subset_closedBall (ball_subset_ball h13.le (hsub hw))
    have hzz : z ∈ closedBall z s := mem_closedBall_self hs.le
    have hdcc : DiffContOnCl ℂ q (ball z s) := by
      refine DifferentiableOn.diffContOnCl ?_
      rw [closure_ball _ hs.ne']
      exact hq.diff.mono hsub1
    have hb := hdcc.ball_subset_image_closedBall hs (ε := 3 * m / 5) (fun w hw => ?_) ?_
    · have h2 : F z ∈ ball (q z) (3 * m / 5 / 2) := by
        rw [mem_ball, dist_comm, dist_eq_norm]
        calc ‖q z - F z‖ < m / 5 := (hc z (hr₃ z hzz)).trans_le (min_le_right _ _)
          _ ≤ _ := by linarith
      obtain ⟨w, hw, hwe⟩ := hb h2
      exact ⟨w, hsub hw, hwe⟩
    · have hwc : w ∈ closedBall z s := sphere_subset_closedBall hw
      have h1 := hmin (show (z, w - z) ∈ (closedBall (0 : ℂ) ρ) ×ˢ (sphere (0 : ℂ) s) from
        ⟨hz, by rw [mem_sphere_zero_iff_norm]; exact mem_sphere_iff_norm.1 hw⟩)
      have h2 : m ≤ ‖F w - F z‖ := by
        have : ‖F (z + (w - z)) - F z‖ = ‖F w - F z‖ := by rw [add_sub_cancel]
        rw [← this]
        exact h1
      have h3 := (hc w (hr₃ w hwc)).trans_le (min_le_right _ _)
      have h4 := (hc z (hr₃ z hzz)).trans_le (min_le_right _ _)
      have h5 : F w - F z = (q w - q z) - (q w - F w) + (q z - F z) := by ring
      have h6 : ‖F w - F z‖ ≤ ‖q w - q z‖ + ‖q w - F w‖ + ‖q z - F z‖ := by
        rw [h5]
        exact (norm_add_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
      linarith
    · -- `q` is not constant near `z`
      have hev : ∀ᶠ w in 𝓝[≠] z, q w ≠ q z := by
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
          (closedBall_mem_nhds z hs)] with w hw hwb he
        exact hw (hq.inj (hsub1 hwb) (hsub1 hzz) he)
      exact hev.frequently.filter_mono nhdsWithin_le_nhds
  · rintro _ ⟨z, hz, rfl⟩
    refine hδ₁' (Metric.mem_thickening_iff.2 ⟨F z, mem_image_of_mem _ hz, ?_⟩)
    rw [dist_eq_norm]
    exact (hc z hz).trans_le (min_le_left _ _)

/-- **The transition map `F⁻¹ ∘ q`**, on a disc slightly larger than `r₃`. -/
theorem exists_transition {F q : ℂ → ℂ} (hF : Sym 1 F) (hq : Sym 1 q) {r₃ : ℝ} (h0 : 0 < r₃)
    (h3 : r₃ < 1) (hsub : q '' closedBall 0 r₃ ⊆ F '' ball 0 1) :
    ∃ (T : ℂ → ℂ) (R : ℝ), r₃ < R ∧ R ≤ 1 ∧ Sym R T ∧
      ∀ z ∈ ball (0 : ℂ) R, T z ∈ ball (0 : ℂ) 1 ∧ F (T z) = q z := by
  have hinv : ∀ z ∈ ball (0 : ℂ) 1, Function.invFunOn F (ball 0 1) (F z) = z := fun _ hz =>
    hF.inj.leftInvOn_invFunOn hz
  have hdinv : DifferentiableOn ℂ (Function.invFunOn F (ball 0 1)) (F '' ball 0 1) :=
    SmallGammaGeodesics.CC.differentiableOn_leftInv isOpen_ball hF.diff hF.inj hinv
  have hFo : IsOpen (F '' ball 0 1) := by
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨z, hz, rfl⟩
    have hs := (hF.diff.analyticAt (isOpen_ball.mem_nhds hz)).hasStrictDerivAt
    rw [← hs.map_nhds_eq (hF.deriv_ne hz)]
    exact image_mem_map (isOpen_ball.mem_nhds hz)
  -- an open neighbourhood of the closed disc on which the transition map lives
  have hOo : IsOpen (ball (0 : ℂ) 1 ∩ q ⁻¹' (F '' ball 0 1)) :=
    hq.diff.continuousOn.isOpen_inter_preimage isOpen_ball hFo
  have hKO : closedBall (0 : ℂ) r₃ ⊆ ball (0 : ℂ) 1 ∩ q ⁻¹' (F '' ball 0 1) := fun z hz =>
    ⟨closedBall_subset_ball h3 hz, hsub (mem_image_of_mem _ hz)⟩
  obtain ⟨δ, hδ, hδ'⟩ := (isCompact_closedBall (0 : ℂ) r₃).exists_thickening_subset_open hOo hKO
  rw [thickening_closedBall hδ h0.le] at hδ'
  set R := min (δ + r₃) 1 with hR
  have hRO : ball (0 : ℂ) R ⊆ ball (0 : ℂ) 1 ∩ q ⁻¹' (F '' ball 0 1) :=
    (ball_subset_ball (min_le_left _ _)).trans hδ'
  have hR0 : 0 < R := lt_min (by linarith) one_pos
  have hT : ∀ z ∈ ball (0 : ℂ) R, Function.invFunOn F (ball 0 1) (q z) ∈ ball (0 : ℂ) 1 ∧
      F (Function.invFunOn F (ball 0 1) (q z)) = q z := fun z hz =>
    ⟨Function.invFunOn_mem (hRO hz).2, Function.invFunOn_eq (hRO hz).2⟩
  refine ⟨fun z => Function.invFunOn F (ball 0 1) (q z), R, lt_min (by linarith) h3,
    min_le_right _ _, ⟨hR0, ?_, ?_, ?_, ?_, ?_⟩, hT⟩
  · exact hdinv.comp (hq.diff.mono fun z hz => (hRO hz).1) fun z hz => (hRO hz).2
  · intro z hz w hw he
    have h1 := congrArg F he
    simp only [(hT z hz).2, (hT w hw).2] at h1
    exact hq.inj (hRO hz).1 (hRO hw).1 h1
  · intro x hx
    have hxb := Sym.mem_ball_real.2 hx
    obtain ⟨h1, h2⟩ := hT x hxb
    have h3 : (F (Function.invFunOn F (ball 0 1) (q x))).im = 0 := by
      rw [h2]
      exact hq.real x (hx.trans_le (min_le_right _ _))
    -- the preimage of a real point is real, by symmetry of the image sides
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact absurd h3 (hF.down h1 hlt).ne
    · exact absurd h3 (hF.up _ h1 hgt).ne'
  · intro z hz hzi
    obtain ⟨h1, h2⟩ := hT z hz
    have h3 : 0 < (F (Function.invFunOn F (ball 0 1) (q z))).im := by
      rw [h2]
      exact hq.up z (hRO hz).1 hzi
    by_contra hle
    rcases (not_lt.1 hle).lt_or_eq with hlt | heq
    · exact absurd h3 (not_lt.2 (hF.down h1 hlt).le)
    · have h4 : Function.invFunOn F (ball 0 1) (q z) =
          ((Function.invFunOn F (ball 0 1) (q z)).re : ℂ) :=
        Complex.ext (by simp) (by simpa using heq)
      rw [h4] at h1 h3
      exact absurd (hF.real _ (Sym.mem_ball_real.1 h1)) h3.ne'
  · show Function.invFunOn F (ball 0 1) (q 0) = 0
    rw [hq.zero]
    have := hinv 0 (mem_ball_self one_pos)
    rwa [hF.zero] at this

end IGBlueprint.Lib.N5_2Fin
