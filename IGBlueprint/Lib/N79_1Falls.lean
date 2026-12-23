import IGBlueprint.Lib.N79_1RingEdge
import IGBlueprint.Lib.RingGrowth
import IGBlueprint.Lib.RingGrowthGrow

/-!
# Strict fall of the modulus

`same_hull`: a later time of a generated ray adds to the unbounded complement. `ringMap_of`: a map of a ring onto the disk
minus a compact set, inner circle into the set, is a ring map. `smaller_modulus`: a larger hole has a strictly smaller
modulus (strictness from `RingGrowth.goalGrow`).
-/

set_option autoImplicit false

open Set Filter Topology Metric Complex
open IGBlueprint.Lib.N30_1FinKoebe (Ann)
open IGBlueprint.Lib.RingGrowth

namespace IGBlueprint.Lib.N79_1RingEdge

open IGBlueprint

/-- A time of a generated ray which does not add to the unbounded complement is the same time. -/
theorem same_hull {e : PlaneRay} (hg : e.generated) {t : ℝ} {j : RawCurve} (hj : Curve.ofRaw j = e.prefixTo t)
    {s1 s2 : unitInterval} (h : connectedComponentIn (j '' Iic s1)ᶜ pole = connectedComponentIn (j '' Iic s2)ᶜ pole) :
    j '' Iic s1 = j '' Iic s2 ∧ j s1 = j s2 := by
  have hgeo := hg t
  rw [IGBlueprint.Lib.N26_1.prefixTo_eq_ofRaw_of_geometricTo hgeo] at hj
  set q := IGBlueprint.Lib.N30_1PrefixParts.prefixRaw e.η 0 t hgeo.2.2.1 hgeo.1 with hq
  have hm : matchCost j q = 0 := IGBlueprint.Lib.matchCost_eq_zero_of_ofRaw_eq hj
  obtain ⟨u1, e1, i1⟩ := IGBlueprint.Lib.N26_1.exists_match_prefix_image hm s1
  obtain ⟨u2, e2, i2⟩ := IGBlueprint.Lib.N26_1.exists_match_prefix_image hm s2
  have hi : connectedComponentIn (q '' Iic u1)ᶜ pole = connectedComponentIn (q '' Iic u2)ᶜ pole := by
    rw [← i1, ← i2, h]
  suffices u1 = u2 by exact ⟨by rw [i1, i2, this], by rw [e1, e2, this]⟩
  set K : ℝ → Set ℂ := fun σ => e.trace σ with hK
  have h0K : ∀ σ, (0 : ℂ) ∈ K σ := fun σ => mem_insert _ _
  have hmono : ∀ σ σ', σ ≤ σ' → K σ ⊆ K σ' := fun σ σ' h =>
    insert_subset_insert (image_mono (Iic_subset_Iic.2 h))
  have hq0 : ∀ v : unitInterval, (v : ℝ) ≤ 0 → q v = pt 0 := by
    intro v hv
    show pt (IGBlueprint.Lib.N30_1PrefixParts.prefixParam e.η 0 t v) = pt 0
    simp [IGBlueprint.Lib.N30_1PrefixParts.prefixParam, hv]
  have hq1 : ∀ v : unitInterval, 0 < (v : ℝ) → q v = pt (e.η (t + Real.log v)) := by
    intro v hv
    show pt (IGBlueprint.Lib.N30_1PrefixParts.prefixParam e.η 0 t v) = _
    simp [IGBlueprint.Lib.N30_1PrefixParts.prefixParam, not_le.2 hv]
  have himg : ∀ u : unitInterval, 0 < (u : ℝ) → q '' Iic u = pt '' K (t + Real.log u) := by
    intro u hu
    apply Subset.antisymm
    · rintro _ ⟨v, hv, rfl⟩
      rcases le_or_gt (v : ℝ) 0 with h0 | h0
      · exact ⟨0, h0K _, (hq0 v h0).symm⟩
      · exact ⟨_, mem_insert_of_mem _ (mem_image_of_mem _
          (add_le_add le_rfl (Real.log_le_log h0 hv))), (hq1 v h0).symm⟩
    · rintro _ ⟨z, hz, rfl⟩
      rcases hz with rfl | ⟨σ, hσ, rfl⟩
      · exact ⟨0, unitInterval.nonneg', hq0 0 le_rfl⟩
      · have hle : Real.exp (σ - t) ≤ u := by
          rw [← Real.le_log_iff_exp_le hu]
          have : σ ≤ t + Real.log u := hσ
          linarith
        let v : unitInterval := ⟨Real.exp (σ - t), (Real.exp_pos _).le, hle.trans u.2.2⟩
        refine ⟨v, hle, ?_⟩
        rw [hq1 v (Real.exp_pos _)]
        show pt (e.η (t + Real.log (Real.exp (σ - t)))) = pt (e.η σ)
        rw [Real.log_exp, add_sub_cancel]
  have hdisk : ∀ σ ≤ t, IGBlueprint.reciprocalDisk (K σ) σ (e.inv σ) := fun σ hσ => (hgeo.2.2.2 σ hσ).2.1.1
  have key : ∀ a b : unitInterval, a < b →
      connectedComponentIn (q '' Iic a)ᶜ pole = connectedComponentIn (q '' Iic b)ᶜ pole → False := by
    intro a b hab h
    have hb : 0 < (b : ℝ) := a.2.1.trans_lt hab
    set s2 : ℝ := t + Real.log b with hs2
    have h2t : s2 ≤ t := by
      have := Real.log_nonpos b.2.1 b.2.2
      linarith
    obtain ⟨s1, h12, hKK⟩ : ∃ s1 < s2, IGBlueprint.unboundedComp (K s1) = IGBlueprint.unboundedComp (K s2) := by
      unfold IGBlueprint.unboundedComp
      rcases a.2.1.lt_or_eq with ha | ha
      · refine ⟨t + Real.log a, add_lt_add_right (Real.log_lt_log ha hab) t, ?_⟩
        rw [himg a ha, himg b hb] at h
        exact h
      · refine ⟨s2 - 1, by linarith, Subset.antisymm ?_ ?_⟩
        · have hsub : pt '' K (s2 - 1) ⊆ q '' Iic b := by
            rw [himg b hb]
            exact image_mono (hmono _ _ (by linarith))
          have h2 : q '' Iic a ⊆ pt '' K (s2 - 1) := by
            rintro _ ⟨v, hv, rfl⟩
            have hv0 : (v : ℝ) ≤ 0 := by
              have : (v : ℝ) ≤ a := hv
              linarith
            exact ⟨0, h0K _, (hq0 v hv0).symm⟩
          have h3 := connectedComponentIn_mono pole (compl_subset_compl.2 h2)
          rw [h, himg b hb] at h3
          exact h3
        · exact connectedComponentIn_mono pole (compl_subset_compl.2 (image_mono (hmono _ _ (by linarith))))
    have d1 := hdisk s1 (h12.le.trans h2t)
    have d1' : IGBlueprint.reciprocalDisk (K s2) s1 (e.inv s1) := by
      unfold IGBlueprint.reciprocalDisk at d1 ⊢
      rwa [hKK] at d1
    exact h12.ne (IGBlueprint.Lib.N26_1.reciprocalDisk_time_unique (h0K s2) d1' (hdisk s2 h2t))
  rcases lt_trichotomy u1 u2 with h' | h' | h'
  · exact (key u1 u2 h' hi).elim
  · exact h'
  · exact (key u2 u1 h' hi.symm).elim

/-- A map of a ring onto the disk minus a compact set, with the inner circle going into the set, is a ring map. -/
theorem ringMap_of {K : Set ℂ} {m : ℝ} {F : ℂ → ℂ} (hm : 0 < m) (hK : IsCompact K) (hKs : K ⊆ ball 0 1)
    (hd : DifferentiableOn ℂ F (Ann (Real.exp (-m)) 1)) (hb : BijOn F (Ann (Real.exp (-m)) 1) (ball 0 1 \ K))
    (hin : ∀ z : ℂ, ‖z‖ = Real.exp (-m) → ∃ w ∈ K, Tendsto F (𝓝[Ann (Real.exp (-m)) 1] z) (𝓝 w)) :
    RingMap K m F := by
  set r0 := Real.exp (-m) with hr0
  set U := Ann r0 1 with hU
  have hr00 : 0 < r0 := Real.exp_pos _
  have hr1 : r0 < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hUo : IsOpen U := isOpen_ann _ _
  have back : ∀ ρ < (1 : ℝ), ∃ r < (1 : ℝ), ∀ z ∈ U, r < ‖F z‖ → ρ < ‖z‖ := by
    intro ρ hρ
    by_contra h
    push Not at h
    have : ∀ n : ℕ, ∃ z ∈ U, 1 - 1 / ((n : ℝ) + 1) < ‖F z‖ ∧ ‖z‖ ≤ ρ := fun n => by
      have h0 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      exact h (1 - 1 / ((n : ℝ) + 1)) (by linarith)
    choose z hz h1 h2 using this
    obtain ⟨x, -, φ, hφ, hx⟩ := (isCompact_closedBall (0 : ℂ) ρ).tendsto_subseq (x := z)
      fun n => mem_closedBall_zero_iff.2 (h2 n)
    have hxρ : ‖x‖ ≤ ρ := le_of_tendsto' hx.norm fun n => h2 _
    have hxr : r0 ≤ ‖x‖ := ge_of_tendsto' hx.norm fun n => (hz _).1.le
    have hlim : Tendsto (fun n => ‖F (z (φ n))‖) atTop (𝓝 1) := by
      have l : Tendsto (fun n : ℕ => 1 - 1 / ((φ n : ℝ) + 1)) atTop (𝓝 1) := by
        have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop
        simpa using this.const_sub 1
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le l tendsto_const_nhds (fun n => (h1 _).le) fun n => ?_
      exact (mem_ball_zero_iff.1 (hb.mapsTo (hz _)).1).le
    obtain ⟨w, hw, hwl⟩ : ∃ w ∈ ball (0 : ℂ) 1, Tendsto (fun n => F (z (φ n))) atTop (𝓝 w) := by
      rcases hxr.lt_or_eq with hlt | heq
      · have hxU : x ∈ U := ⟨hlt, hxρ.trans_lt hρ⟩
        exact ⟨F x, (hb.mapsTo hxU).1, (hd.continuousOn.continuousAt (hUo.mem_nhds hxU)).tendsto.comp hx⟩
      · obtain ⟨w, hwK, hw⟩ := hin x heq.symm
        refine ⟨w, hKs hwK, hw.comp (tendsto_nhdsWithin_iff.2 ⟨hx, Eventually.of_forall fun n => hz _⟩)⟩
    have := tendsto_nhds_unique hwl.norm hlim
    rw [mem_ball_zero_iff, this] at hw
    exact lt_irrefl _ hw
  refine ⟨hm, hd, hb, fun ε hε => ?_, back⟩
  obtain ⟨k, hk0, hk1, hkK⟩ : ∃ k : ℝ, 0 ≤ k ∧ k < 1 ∧ ∀ w ∈ K, ‖w‖ ≤ k := by
    rcases K.eq_empty_or_nonempty with h | h
    · exact ⟨0, le_rfl, one_pos, by simp [h]⟩
    · obtain ⟨w, hw, hmax⟩ := hK.exists_isMaxOn h continuous_norm.continuousOn
      exact ⟨‖w‖, norm_nonneg _, mem_ball_zero_iff.1 (hKs hw), fun v hv => hmax hv⟩
  set c := max (1 - ε) ((1 + k) / 2) with hc
  have hc1 : c < 1 := max_lt (by linarith) (by linarith)
  have hkc : k < c := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hc0 : 0 ≤ c := by linarith
  have hS : sphere (0 : ℂ) c ⊆ ball 0 1 \ K := fun w hw => by
    rw [mem_sphere_zero_iff_norm] at hw
    exact ⟨mem_ball_zero_iff.2 (hw ▸ hc1), fun h => absurd (hkK w h) (by rw [hw]; exact not_le.2 hkc)⟩
  set G := Function.invFunOn F U with hG
  have hGd : DifferentiableOn ℂ G (ball 0 1 \ K) := differentiableOn_inv hUo hd hb
  have hGF : ∀ z ∈ U, G (F z) = z := fun z hz => hb.injOn.leftInvOn_invFunOn hz
  have hGm : ∀ w ∈ ball (0 : ℂ) 1 \ K, G w ∈ U := fun w hw => hb.surjOn.mapsTo_invFunOn hw
  have hFG : ∀ w ∈ ball (0 : ℂ) 1 \ K, F (G w) = w := fun w hw => hb.surjOn.rightInvOn_invFunOn hw
  have hT : IsCompact (G '' sphere (0 : ℂ) c) := (isCompact_sphere _ _).image_of_continuousOn (hGd.continuousOn.mono hS)
  have hnorm : ∀ t : ℝ, 0 ≤ t → ‖(t : ℂ)‖ = t := fun t ht => by rw [norm_real, Real.norm_of_nonneg ht]
  have hTn : (G '' sphere (0 : ℂ) c).Nonempty := ⟨_, (c : ℂ), mem_sphere_zero_iff_norm.2 (hnorm c hc0), rfl⟩
  obtain ⟨z1, hz1, hz1max⟩ := hT.exists_isMaxOn hTn continuous_norm.continuousOn
  have hz1U : z1 ∈ U := by
    obtain ⟨w, hw, rfl⟩ := hz1
    exact hGm w (hS hw)
  set ρ1 := (max ‖z1‖ r0 + 1) / 2 with hρ1
  have hmax1 : max ‖z1‖ r0 < 1 := max_lt hz1U.2 hr1
  have hρ11 : ρ1 < 1 := by linarith
  have hz1ρ : ‖z1‖ < ρ1 := lt_of_le_of_lt (le_max_left _ _) (by linarith)
  have hr0ρ : r0 < ρ1 := lt_of_le_of_lt (le_max_right _ _) (by linarith)
  refine ⟨ρ1, hρ11, fun z hz hzρ => ?_⟩
  set O : Set ℂ := {z : ℂ | ρ1 < ‖z‖ ∧ ‖z‖ < 1} with hO
  have hOU : O ⊆ U := fun y hy => ⟨hr0ρ.trans hy.1, hy.2⟩
  have hOpre : IsPreconnected O := isPreconnected_annulus (hr00.trans hr0ρ).le
  have hf : ContinuousOn (fun y => ‖F y‖) O := (hd.continuousOn.mono hOU).norm
  have hne : ∀ y ∈ O, ‖F y‖ ≠ c := by
    intro y hy h
    have h1 : y ∈ G '' sphere (0 : ℂ) c := ⟨F y, mem_sphere_zero_iff_norm.2 h, hGF y (hOU hy)⟩
    exact absurd (hz1max h1) (not_le.2 (hz1ρ.trans hy.1))
  obtain ⟨z0, hz0, hz0c⟩ : ∃ z0 ∈ O, c < ‖F z0‖ := by
    obtain ⟨r, hr, hb'⟩ := back ρ1 hρ11
    set t : ℝ := (max (max r c) 0 + 1) / 2 with ht
    have hm1 : max (max r c) 0 < 1 := max_lt (max_lt hr hc1) one_pos
    have ht0 : 0 ≤ t := by have := le_max_right (max r c) 0; linarith
    have ht1 : t < 1 := by linarith
    have htr : r < t := lt_of_le_of_lt ((le_max_left r c).trans (le_max_left _ 0)) (by linarith)
    have htc : c < t := lt_of_le_of_lt ((le_max_right r c).trans (le_max_left _ 0)) (by linarith)
    have htm : (t : ℂ) ∈ ball (0 : ℂ) 1 \ K := by
      refine ⟨mem_ball_zero_iff.2 (by rw [hnorm t ht0]; exact ht1), fun h => ?_⟩
      have := hkK _ h
      rw [hnorm t ht0] at this
      linarith
    have h1 : r < ‖F (G t)‖ := by rw [hFG _ htm, hnorm t ht0]; exact htr
    refine ⟨G t, ⟨hb' _ (hGm _ htm) h1, (hGm _ htm).2⟩, ?_⟩
    rw [hFG _ htm, hnorm t ht0]
    exact htc
  have hzO : z ∈ O := ⟨hzρ, hz.2⟩
  have hgt : c < ‖F z‖ := by
    rcases (hne z hzO).lt_or_gt with h | h
    · obtain ⟨y, hy, e⟩ := hOpre.intermediate_value hzO hz0 hf ⟨h.le, hz0c.le⟩
      exact absurd e (hne y hy)
    · exact h
  exact lt_of_le_of_lt (le_max_left _ _) hgt

/-- A larger hole has a strictly smaller modulus. -/
theorem smaller_modulus {A B : Set ℂ} {a b : ℝ} {f g : ℂ → ℂ} (hf : RingMap A a f) (hg : RingMap B b g) (hAB : A ⊆ B)
    (hne : ¬ B ⊆ A) (hBsub : B ⊆ ball 0 1) : b < a := by
  set U := Ann (Real.exp (-a)) 1 with hU
  set V := Ann (Real.exp (-b)) 1 with hV
  set h : ℂ → ℂ := Function.invFunOn f U ∘ g with hh
  have hsub : ball (0 : ℂ) 1 \ B ⊆ ball 0 1 \ A := sdiff_subset_sdiff_right hAB
  have hmem : ∀ z ∈ V, g z ∈ ball (0 : ℂ) 1 \ A := fun z hz => hsub (hg.bij.mapsTo hz)
  have hfh : ∀ z ∈ V, f (h z) = g z := fun z hz => hf.bij.surjOn.rightInvOn_invFunOn (hmem z hz)
  have hmaps : MapsTo h V U := fun z hz => hf.bij.surjOn.mapsTo_invFunOn (hmem z hz)
  have hdiff : DifferentiableOn ℂ h V :=
    (differentiableOn_inv (isOpen_ann _ _) hf.diff hf.bij).comp hg.diff hmem
  have hout : ∀ ε > 0, ∃ ρ < 1, ∀ z ∈ V, ρ < ‖z‖ → 1 - ε < ‖h z‖ := by
    intro ε hε
    obtain ⟨r, hr, hr'⟩ := hf.back (1 - ε) (by linarith)
    obtain ⟨ρ, hρ, hρ'⟩ := hg.out (1 - r) (by linarith)
    refine ⟨ρ, hρ, fun z hz hzρ => hr' _ (hmaps hz) ?_⟩
    rw [hfh z hz]
    have := hρ' z hz hzρ
    linarith
  have hexp : ∀ c : ℝ, 0 < c → Real.exp (-c) < 1 := fun c hc => Real.exp_lt_one_iff.2 (by linarith)
  obtain ⟨hle, heq⟩ := goalGrow _ _ h (Real.exp_pos (-b)) (hexp b hg.pos) (Real.exp_pos (-a)) hdiff hmaps hout
  have hba : b ≤ a := by
    have := Real.exp_le_exp.1 hle
    linarith
  refine lt_of_le_of_ne hba fun he => hne fun x hx => ?_
  obtain ⟨c, hc, hcz⟩ := heq (by rw [he])
  by_contra hxA
  have hx1 : x ∈ ball (0 : ℂ) 1 \ A := ⟨hBsub hx, hxA⟩
  obtain ⟨y, hy, rfl⟩ := hf.bij.surjOn hx1
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp at hc
  have hzV : c⁻¹ * y ∈ V := by
    rw [hV, he]
    have hn : ‖c⁻¹ * y‖ = ‖y‖ := by rw [norm_mul, norm_inv, hc, inv_one, one_mul]
    exact ⟨hn.symm ▸ hy.1, hn.symm ▸ hy.2⟩
  have h1 : h (c⁻¹ * y) = y := (hcz hzV).trans (mul_inv_cancel_left₀ hc0 y)
  have h2 := hfh _ hzV
  rw [h1] at h2
  exact (hg.bij.mapsTo hzV).2 (h2 ▸ hx)

end IGBlueprint.Lib.N79_1RingEdge
