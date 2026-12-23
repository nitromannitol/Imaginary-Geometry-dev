import IGBlueprint.Lib.N31_5FinTu

/-!
# Node 31.5, step `Dense`: common isolated visits are dense in a common arc

`isolated_of_fresh`: a fresh visit is isolated in the history up to a slightly later rational live time.
`dense : Dense`: the fresh intervals of a fine ray are dense (`Fine.exists_fresh`). Inside a fresh interval of the first
ray, the change of time `Match` along the common arc gives an interval of the second ray, which contains a fresh interval.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N31_5Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_2Fin (Fine IsPath)

/-- A fresh visit is isolated in the history up to a slightly later rational live time. -/
theorem isolated_of_fresh {a : Passage} {i : ℝ} (h : a.fresh i) :
    ∃ q : ℚ, (q : ℝ) ∈ a.I ∧ i < q ∧ a.isolatedIn (a.I ∩ Iic (q : ℝ)) i := by
  obtain ⟨hl, hi, hf⟩ := h
  have hl' := hl
  obtain ⟨d, hd, hdI, hc, hinj, -⟩ := hl'
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show i < i + d by linarith)
  refine ⟨q, hdI ⟨by linarith, hq2.le⟩, hq1, hl, ⟨hi.1, hq1.le⟩, fun N hN hcl => ?_⟩
  have hsub : a.pos '' ((a.I ∩ Iic (q : ℝ)) \ N) ⊆
      a.pos '' ((a.I ∩ Iic i) \ N) ∪ a.pos '' (Icc i q \ interior N) := by
    rintro _ ⟨r, ⟨⟨h1, h2⟩, h3⟩, rfl⟩
    rcases le_total r i with h4 | h4
    · exact .inl ⟨r, ⟨⟨h1, h4⟩, h3⟩, rfl⟩
    · exact .inr ⟨r, ⟨⟨h4, h2⟩, fun h5 => h3 (interior_subset h5)⟩, rfl⟩
  have hs : Icc i (q : ℝ) ⊆ Icc (i - d) (i + d) := Icc_subset_Icc (by linarith) hq2.le
  have hK : IsCompact (a.pos '' (Icc i q \ interior N)) :=
    (isCompact_Icc.diff isOpen_interior).image_of_continuousOn (hc.mono (sdiff_subset.trans hs))
  have h1 := closure_mono hsub hcl
  rw [closure_union, hK.isClosed.closure_eq] at h1
  rcases h1 with h1 | ⟨r, hr, h2⟩
  · exact hf N hN h1
  · have h3 : r = i := hinj (hs hr.1) ⟨by linarith, by linarith⟩ h2
    exact hr.2 (h3 ▸ mem_interior_iff_mem_nhds.2 hN)

/-- **Step 2.** -/
theorem dense : Dense := by
  intro U U' z z' γ γ' k θ θ' hF hF' a b s t u v hal i hi N hN
  have hPa : IsPath a := hF.isPath
  have hPb : IsPath b := hF'.isPath
  obtain ⟨σ, hσ⟩ := exists_match hal (hPa.cont.mono hal.2.2.1) (hPb.cont.mono hal.2.2.2.1)
  obtain ⟨hst, huv, hI, hJ, -⟩ := hal
  -- a small interval around the visit
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 (inter_mem hN (Ioo_mem_nhds hi.1 hi.2))
  have hball : ∀ r ∈ Ioo (i - ε) (i + ε), r ∈ N ∩ Ioo s t := fun r hr =>
    hb (by rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1, hr.2])
  have hiε : i ∈ Ioo (i - ε) (i + ε) := ⟨by linarith, by linarith⟩
  -- a fresh interval of the first ray
  obtain ⟨r, w, h1, h2, h3, -, -, hfa⟩ := hF.exists_fresh (p := .flow k 0 0) (θ := θ) (j := 0) (s₀ := i - ε) (s := i)
    (hI (Ioo_subset_Icc_self hi)) (by linarith)
  have hsub : Icc r w ⊆ Ioo (i - ε) (i + ε) := fun x hx => ⟨h1.trans_le hx.1, (hx.2.trans_lt h3).trans hiε.2⟩
  have hsub' : Icc r w ⊆ Icc s t := fun x hx => Ioo_subset_Icc_self (hball x (hsub hx)).2
  have hr : r ∈ Icc s t := hsub' ⟨le_rfl, h2.le⟩
  have hw : w ∈ Icc s t := hsub' ⟨h2.le, le_rfl⟩
  have hne : min (σ r) (σ w) < max (σ r) (σ w) := by
    refine min_lt_max.2 ?_
    rcases lt_or_gt_of_ne huv with h | h
    · exact (hσ.up h hr hw h2).ne
    · exact (hσ.down h hr hw h2).ne'
  have hmem : ∀ x ∈ Icc r w, σ x ∈ uIoo u v := fun x hx => hσ.maps huv (hball x (hsub hx)).2
  have hmax : max (σ r) (σ w) ∈ b.I := by
    rcases max_choice (σ r) (σ w) with h | h <;> rw [h]
    · exact hJ (uIoo_subset_uIcc_self (hmem r ⟨le_rfl, h2.le⟩))
    · exact hJ (uIoo_subset_uIcc_self (hmem w ⟨h2.le, le_rfl⟩))
  -- a fresh interval of the second ray inside its image
  obtain ⟨r', w', k1, k2, k3, -, -, hfb⟩ := hF'.exists_fresh (p := .flow k 0 0) (θ := θ') (j := 0) hmax hne
  have hiv := intermediate_value_uIcc (hσ.cont.mono (by rwa [uIcc_of_le h2.le]) : ContinuousOn σ (uIcc r w))
  obtain ⟨i', hi', hij⟩ := hiv (show r' ∈ uIcc (σ r) (σ w) from ⟨k1.le, (k2.trans k3).le⟩)
  rw [uIcc_of_le h2.le] at hi'
  have hi'' := hball i' (hsub hi')
  refine ⟨i', hi''.1, hi''.2, mem_of_superset (Ioo_mem_nhds (hsub hi').1 (hsub hi').2) fun x hx => (hball x hx).1,
    σ i', hmem i' hi', (hσ.pos i' (hsub' hi')).symm, isolated_of_fresh (hfa i' hi'), isolated_of_fresh ?_⟩
  rw [hij]
  exact hfb r' ⟨le_rfl, k2.le⟩

end IGBlueprint.Lib.N31_5Fin
