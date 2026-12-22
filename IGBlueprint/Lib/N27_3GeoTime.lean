import IGBlueprint.Lib.N27_3GeoHull

/-! A rational time just after the first line reaches the meeting point, at which the starting
point of the second line is still alive (node 27.3). -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal ENNReal
open QuantumZipper (H IsForwardSol)

namespace IGBlueprint.Lib.N27_3

theorem exists_contact_time {a : Stage} (hgen : a.generated) (hW : Continuous a.W)
    (hW0 : a.W 0 = 0) (hinj : InjOn a.η {u : ℝ≥0 | (u : ℝ≥0∞) ≤ a.life}) {x y : ℝ}
    (hxy : y - x ≠ 0)
    (hmiss : ∀ τ : ℝ≥0, (τ : ℝ≥0∞) < a.life → a.η τ ≠ ((y - x : ℝ) : ℂ))
    {a₁ : Passage} (A : LiveParam a₁) (hAη : A.η = fun t => a.η t + (x : ℂ))
    (hAl : A.life = a.life) (h0 : a₁.pos 0 = (x : ℂ)) {B : ℝ → ℂ} {s t T : ℝ} (hs : 0 < s)
    (hsT : s < T) (hT1 : T < 1) (ht : 0 < t) (hsH : 0 < (a₁.pos s).im)
    (hBc : ContinuousOn B (Icc 0 t)) (hB0 : B 0 = y) (hBH : ∀ u ∈ Ioc 0 t, 0 < (B u).im)
    (hmeet : a₁.pos s = B t)
    (hfresh : ∀ u ∈ Ioo 0 t, ∀ v ∈ Icc 0 T, B u ≠ a₁.pos v) :
    ∃ q : ℚ≥0, A.q s < (q : ℝ≥0) ∧ (q : ℝ≥0) < A.q T ∧ ((q : ℝ≥0) : ℝ≥0∞) < a.life ∧
      (∃ v, IsForwardSol a.toDrive.realDriver ((y - x : ℝ) : ℂ) (q : ℝ≥0) v) ∧
      (∀ τ, A.q s ≤ τ → τ ≤ (q : ℝ≥0) → 0 < (a.η τ).im) := by
  have hηc : Continuous a.η := N4_3Start.eta_continuous hgen
  have hsI : s ∈ Ico (0 : ℝ) 1 := ⟨hs.le, hsT.trans hT1⟩
  have hTI : T ∈ Ico (0 : ℝ) 1 := ⟨(hs.trans hsT).le, hT1⟩
  set p : ℝ≥0 := A.q s with hp
  have hplife : (p : ℝ≥0∞) < a.life := hAl ▸ A.onto.mapsTo hsI
  have hTlife : (A.q T : ℝ≥0∞) < a.life := hAl ▸ A.onto.mapsTo hTI
  have hpT : p < A.q T := A.mono hsI hTI hsT
  have hηA : ∀ v ∈ Ico (0 : ℝ) 1, a.η (A.q v) = a₁.pos v - x := by
    intro v hv
    have h := A.pos v hv
    rw [hAη] at h
    exact eq_sub_of_add_eq h
  have hηp : a.η p = B t - x := by rw [hp, hηA s hsI, hmeet]
  have hpim : 0 < (a.η p).im := by
    rw [hηp, ← hmeet]
    simpa using hsH
  -- every real point before the contact lies short of the second starting point
  have hbefore : ∀ u ≤ p, (a.η u).im = 0 → (a.η u).re / (y - x) < 1 := by
    intro τ hτ hτim
    have hτp : τ < p := by
      refine lt_of_le_of_ne hτ fun h => ?_
      rw [h] at hτim
      exact hpim.ne' hτim
    have hτlife : (τ : ℝ≥0∞) < a.life := (ENNReal.coe_lt_coe.2 hτp).trans hplife
    rcases lt_trichotomy ((a.η τ).re / (y - x)) 1 with h | h | h
    · exact h
    · have h1 : (a.η τ).re = y - x := by rwa [div_eq_one_iff_eq hxy] at h
      exact absurd (Complex.ext (by simpa using h1) (by simpa using hτim)) (hmiss τ hτlife)
    exfalso
    refine not_mem_after_real_beyond (S := (fun u => B u - (x : ℂ)) '' Ioc 0 t) hgen hW hW0 hinj
      hxy hτp hplife.le hτim h
      (fun u hu => hmiss u ((ENNReal.coe_le_coe.2 hu).trans_lt hτlife))
      ?_ ?_ ?_ ?_ ?_
    · exact isPreconnected_Ioc.image _ ((hBc.mono Ioc_subset_Icc_self).sub continuousOn_const)
    · rintro z ⟨u, hu, rfl⟩
      change 0 < (B u - (x : ℂ)).im
      simpa using hBH u hu
    · rw [disjoint_left]
      rintro z ⟨u, hu, rfl⟩ ⟨w, hw, he⟩
      have hwlife : (w : ℝ≥0∞) < a.life := (ENNReal.coe_le_coe.2 hw.2).trans_lt hτlife
      obtain ⟨v, hv, hvw⟩ := A.onto.surjOn (show w ∈ {r : ℝ≥0 | (r : ℝ≥0∞) < A.life} by
        rw [hAl]; exact hwlife)
      have hvs : v < s := by
        refine (A.mono.lt_iff_lt hv hsI).1 ?_
        rw [hvw]
        exact hw.2.trans_lt hτp
      have he' : B u = a₁.pos v := by
        have h := hηA v hv
        rw [hvw, he] at h
        exact sub_left_injective h
      rcases hu.2.lt_or_eq with hut | hut
      · exact hfresh u ⟨hu.1, hut⟩ v ⟨hv.1, (hvs.trans hsT).le⟩ he'
      · rw [hut, ← hmeet] at he'
        exact hvs.ne' (A.simple hsI hv he')
    · have hlim : Tendsto (fun u => B u - (x : ℂ)) (𝓝[Ioc 0 t] 0) (𝓝 (((y - x : ℝ)) : ℂ)) := by
        have h := ((hBc 0 ⟨le_rfl, ht.le⟩).mono Ioc_subset_Icc_self).tendsto
        rw [hB0] at h
        rw [Complex.ofReal_sub]
        exact h.sub_const _
      have : (𝓝[Ioc 0 t] (0 : ℝ)).NeBot := by
        refine mem_closure_iff_nhdsWithin_neBot.1 ?_
        rw [closure_Ioc ht.ne]
        exact ⟨le_rfl, ht.le⟩
      exact mem_closure_of_tendsto hlim
        (eventually_nhdsWithin_of_forall fun u hu => mem_image_of_mem _ hu)
    · exact ⟨t, ⟨ht, le_rfl⟩, hηp.symm⟩
  -- a rational time slightly after the contact
  have hev : ∀ᶠ τ in 𝓝 p, 0 < (a.η τ).im ∧ τ < A.q T := by
    refine Filter.Eventually.and ?_ (gt_mem_nhds hpT)
    exact (Complex.continuous_im.comp hηc).continuousAt.tendsto.eventually (lt_mem_nhds hpim)
  obtain ⟨d, hd, hdb⟩ := Metric.eventually_nhds_iff.1 hev
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show (p : ℝ) < p + d by linarith)
  have hr0 : (0 : ℚ) ≤ r := by
    have h : (0 : ℝ) ≤ (r : ℝ) := p.coe_nonneg.trans hr1.le
    exact_mod_cast h
  set q : ℚ≥0 := ⟨r, hr0⟩ with hq
  have hqr : ((q : ℝ≥0) : ℝ) = (r : ℝ) := by
    rw [hq]
    rfl
  have hpq : p < (q : ℝ≥0) := by
    rw [← NNReal.coe_lt_coe, hqr]
    exact hr1
  have hnear : ∀ τ, p ≤ τ → τ ≤ (q : ℝ≥0) → 0 < (a.η τ).im ∧ τ < A.q T := by
    intro τ h1 h2
    refine hdb ?_
    have h1' : (p : ℝ) ≤ τ := NNReal.coe_le_coe.2 h1
    have h2' : (τ : ℝ) ≤ r := hqr ▸ NNReal.coe_le_coe.2 h2
    rw [NNReal.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  have hqT : (q : ℝ≥0) < A.q T := (hnear _ hpq.le le_rfl).2
  have hqlife : ((q : ℝ≥0) : ℝ≥0∞) < a.life := (ENNReal.coe_lt_coe.2 hqT).trans hTlife
  refine ⟨q, hpq, hqT, hqlife, ?_, fun τ h1 h2 => (hnear τ h1 h2).1⟩
  refine alive_of_no_real_beyond hgen hW hW0 hqlife.le hxy fun u hu hu0 => ?_
  rcases le_or_gt u p with h | h
  · exact hbefore u h hu0
  · exact absurd hu0 (hnear u h.le hu).1.ne'

end IGBlueprint.Lib.N27_3
