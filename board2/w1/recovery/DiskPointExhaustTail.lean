
/-- Any strictly live finite cut at a surviving point is eventually
covered by protection levels with sufficiently large compact bounds. -/
theorem diskPointStop_eq_horizon {q b : ℝ} (hq : 0<q) {a : CircleWord} {r : Radial} {B : Angle}
    (hs : r.solves q (b/Real.sqrt q) a B) {z : ℂ} {T : ℝ≥0} (hT : (T:ℝ≥0∞)<r.life)
    (hz : z∈r.dom T) {ρ n : ℝ} (hρ : ‖r.g T z‖≤ρ)
    (hV : (∫ u in (0:ℝ)..T,‖diskCoordDensity a q b r z u‖)≤n)
    (hB : ∀ t≤T,|B t|≤n) : diskPointStop a q b r B z ρ n T=T := by
  apply le_antisymm (diskDyadStop_le _ _) (le_diskDyadStop_of_good _ _ le_rfl ?_)
  intro j k hlt
  let t := dyad j k
  have ht : t≤T := hlt.le
  have hz' := radial_dom_subset_before ht hz
  have hn : ‖r.g t z‖≤ρ := by
    obtain ⟨y,hy⟩ := hz
    have he : r.g t z=y t := by
      have h := radialMap_toNNReal hy (u := (t:ℝ)) ⟨t.2,by exact_mod_cast ht⟩
      change radialMap r.W t z=y (t:ℝ)
      simpa only [Real.toNNReal_coe] using h
    rw [he]
    exact (norm_diskSol_le hy ⟨t.2,by exact_mod_cast ht⟩).trans (radialMap_eq hy ▸ hρ)
  have hi := (diskCoordAt_eq_integral hq hs hT.le hz).1.norm
  have hv : (∫ u in (0:ℝ)..t,‖diskCoordDensity a q b r z u‖)≤n := by
    rw [intervalIntegral.integral_of_le (show (0:ℝ)≤(T:ℝ) from T.2)] at hV
    rw [intervalIntegral.integral_of_le (show (0:ℝ)≤(t:ℝ) from t.2)]
    exact (setIntegral_mono_set hi.1 (ae_of_all _ fun u => norm_nonneg _)
      (ae_of_all _ fun _ hu => ⟨hu.1,hu.2.trans (by exact_mod_cast ht)⟩)).trans hV
  have hl : ¬r.life≤(t:ℝ≥0∞) := not_le_of_gt ((ENNReal.coe_le_coe.2 ht).trans_lt hT)
  unfold diskPointBad
  push_neg
  exact ⟨lt_of_not_ge hl,hz',hn,hB t ht,hv⟩
