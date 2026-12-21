
/-- At a finite dyadic protection stop the accumulated coordinate
variation is bounded by its cutoff. -/
theorem diskPointStop_variation {q b : ℝ} (hq : 0<q) {a : CircleWord} {r : Radial} {B : Angle}
    (hs : r.solves q (b/Real.sqrt q) a B) {z : ℂ} {ρ n : ℝ} (hz : z∈D) (hρ : ρ<1) (hzn : ‖z‖≤ρ)
    (hn : 0≤n) (T : ℝ≥0) :
    let σ := diskPointStop a q b r B z ρ n T
    ∫ u in (0:ℝ)..σ,‖diskCoordDensity a q b r z u‖≤n := by
  let σ := diskPointStop a q b r B z ρ n T
  have ⟨hLife,hzσ,hNorm⟩ := diskPointStop_survives (q := q) (b := b) (n := n) a r B hs.1.1 hz hρ hzn T
  have hi := (diskCoordAt_eq_integral hq hs hLife hzσ).1.norm
  have hBefore (s : ℝ≥0) (hst : s<σ) : (∫ u in (0:ℝ)..s,‖diskCoordDensity a q b r z u‖)≤n := by
    obtain ⟨j,k,h1,h2⟩ := exists_nnreal_dyad_btwn hst
    have hGood := diskDyadStop_good_before T (diskPointBad a q b r B z ρ n) j k h2
    have hh : (∫ u in (0:ℝ)..dyad j k,‖diskCoordDensity a q b r z u‖)≤n :=
      le_of_not_gt (fun h => hGood (Or.inr (Or.inr (Or.inr (Or.inr h)))))
    have hd0 : (0:ℝ)≤(dyad j k:ℝ) := (dyad j k).2
    rw [intervalIntegral.integral_of_le (show (0:ℝ)≤(s:ℝ) from s.2)]
    rw [intervalIntegral.integral_of_le hd0] at hh
    apply le_trans _ hh
    apply setIntegral_mono_set (hi.1.mono_set (Ioc_subset_Ioc_right (by exact_mod_cast h2.le)))
      (ae_of_all _ fun u => norm_nonneg _)
    exact ae_of_all _ fun _ hu => ⟨hu.1,hu.2.trans (by exact_mod_cast h1.le)⟩
  by_cases hσ : σ=0
  · change (∫ u in (0:ℝ)..(σ:ℝ),‖diskCoordDensity a q b r z u‖)≤n
    rw [hσ]
    simpa using hn
  have hi' : IntervalIntegrable (fun u => ‖diskCoordDensity a q b r z u‖) volume 0 (σ:ℝ) := hi
  have hiC := intervalIntegral.continuousOn_primitive_interval' hi' left_mem_uIcc
  have hc : ContinuousOn (fun s : ℝ≥0 => ∫ u in (0:ℝ)..s,‖diskCoordDensity a q b r z u‖) (Icc 0 σ) := by
    have he : ContinuousOn (fun s : ℝ => ∫ u in (0:ℝ)..s,‖diskCoordDensity a q b r z u‖) (Icc 0 (σ:ℝ)) := by
      simpa only [uIcc_of_le (show (0:ℝ)≤(σ:ℝ) from σ.2)] using hiC
    exact he.comp NNReal.continuous_coe.continuousOn (fun s (hs : s∈Icc 0 σ) => ⟨s.2,by exact_mod_cast hs.2⟩)
  have hm : σ∈closure (Ico (0:ℝ≥0) σ) := by rw [closure_Ico (Ne.symm hσ)];exact right_mem_Icc.2 zero_le
  exact ContinuousWithinAt.closure_le hm ((hc σ (right_mem_Icc.2 zero_le)).mono Ico_subset_Icc_self) continuousWithinAt_const
    (fun s (hs : s∈Ico 0 σ) => hBefore s hs.2)

/-- The Brownian coordinate is also bounded at every clock through the
finite stop, by continuity and dense dyadic sampling. -/
theorem diskPointStop_brownian (a : CircleWord) (q b : ℝ) (r : Radial) (B : Angle) (hB : Continuous B)
    {z : ℂ} {ρ n : ℝ} (hB0 : |B 0|≤n) (T : ℝ≥0) :
    let σ := diskPointStop a q b r B z ρ n T
    ∀ t≤σ,|B t|≤n := by
  let σ := diskPointStop a q b r B z ρ n T
  have hBefore (s : ℝ≥0) (hs : s<σ) : |B s|≤n := by
    by_contra! h
    have hN : ∀ᶠ (t : ℝ≥0) in 𝓝 s, n < |B t| := ((continuous_abs.comp hB).continuousAt.eventually (Ioi_mem_nhds h))
    obtain ⟨ε,hε,hεs⟩ := Metric.eventually_nhds_iff.1 hN
    let δ : ℝ≥0 := (ε/2).toNNReal
    have hδ : 0<δ := Real.toNNReal_pos.2 (half_pos hε)
    obtain ⟨j,k,h1,h2⟩ := exists_nnreal_dyad_btwn (show s < min σ (s+δ) from lt_min hs (lt_add_of_pos_right _ hδ))
    have hdist : dist (dyad j k) s<ε := by
      rw [NNReal.dist_eq,abs_of_nonneg (sub_nonneg.2 (by exact_mod_cast h1.le))]
      have hh := h2.trans_le (min_le_right _ _)
      have hδe : (δ:ℝ)=ε/2 := Real.coe_toNNReal _ (half_pos hε).le
      have hh' : (dyad j k:ℝ)<(s:ℝ)+δ := by exact_mod_cast hh
      rw [hδe] at hh'
      linarith
    exact diskDyadStop_good_before T (diskPointBad a q b r B z ρ n) j k (h2.trans_le (min_le_left _ _))
      (Or.inr (Or.inr (Or.inr (Or.inl (hεs hdist)))))
  change ∀ t≤σ,|B t|≤n
  intro t ht
  rcases ht.lt_or_eq with h|rfl
  · exact hBefore t h
  by_cases hσ : σ=0
  · simpa [hσ] using hB0
  have hm : σ∈closure (Ico (0:ℝ≥0) σ) := by rw [closure_Ico (Ne.symm hσ)];exact right_mem_Icc.2 zero_le
  exact ContinuousWithinAt.closure_le hm (continuous_abs.comp hB).continuousWithinAt continuousWithinAt_const (fun u (hu : u∈Ico 0 σ) => hBefore u hu.2)
