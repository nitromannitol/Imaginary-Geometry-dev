import IGBlueprint.Lib.N23_1CutPolarity
import IGBlueprint.Lib.N21_1

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N23_1
open IGBlueprint IGBlueprint.Lib SW RadSew WinDet

/-- The pole can be chosen from a fixed rational grid while avoiding
both an intervening force angle and the specified circle access. -/
theorem exists_rat_avoids_two {a b : ℝ} (hab : a < b) (hb : b-a < 2*π) (v w : ℝ) :
    ∃ x : ℚ, a < x ∧ (x : ℝ) < b ∧ AvoidsMod x v ∧ AvoidsMod x w := by
  obtain ⟨x,hax,hxb,hx⟩ := exists_rat_avoids hab hb v
  by_cases h : AvoidsMod x w
  · exact ⟨x,hax,hxb,hx,h⟩
  obtain ⟨z,hxz,hzb,hz⟩ := exists_rat_avoids hxb (by linarith) v
  refine ⟨z,hax.trans hxz,hzb,hz,?_⟩
  intro j hj
  obtain ⟨i,hi⟩ : ∃ i : ℤ, (x : ℝ) = w+2*π*i := by simpa [AvoidsMod] using h
  have hd : (z : ℝ)-(x : ℝ) = 2*π*((j : ℝ)-i) := by rw [hj,hi]; ring
  have hpos : 0 < (z : ℝ)-(x : ℝ) := by linarith
  have hlt : (z : ℝ)-(x : ℝ) < 2*π := by linarith
  have hpi := Real.pi_pos
  have hji : (0 : ℤ) < j-i := by
    exact_mod_cast (show (0 : ℝ) < (j : ℝ)-i from by
      by_contra! hn
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hpi.le hn])
  have hj1 : j-i < 1 := by
    exact_mod_cast (show (j : ℝ)-i < 1 from by
      by_contra! hn
      nlinarith [mul_nonneg hpi.le (sub_nonneg.2 hn)])
  omega

/-- An avoids-mod angle differs from the specified original disk
boundary point. -/
theorem cis_ne_of_avoids_arg {x : ℝ} {z : ℂ} (hz : z ∈ circle)
    (h : AvoidsMod x (Complex.arg z)) : cis x ≠ z := by
  have hArg : cis (Complex.arg z) = z := by
    exact OnePoint.coe_injective (SectorSeparation.eq_cpt_arg
      (show pt z ∈ unitCircle from ⟨z,hz,rfl⟩))
  intro he
  rw [← hArg,← N21_1.cis_sub_eq_one_iff,N21_1.cis_eq_one_iff] at he
  obtain ⟨k,hk⟩ := he
  exact h k (by linarith)

/-- Countably many initially chosen target-avoiding chart windows
prevent a first visit to a specified original circle point. -/
theorem no_first_circle_hit {W V : Angle} (hc : Continuous W) (htip : Continuous (radialTip W))
    (hgen : ∀ t, diskGenerated W t) {y : ℂ} (hy : y ∈ circle) (hy0 : y ≠ cis (W 0))
    (hshort : ∀ s pole : ℚ, 0 ≤ s → ∀ k : ℤ, ∀ n : ℕ,
      let s' := (s : ℝ).toNNReal
      let Z := cutAccess s' y W
      AvoidsMod pole (V s') → Z ∈ circle → Z ≠ cis pole → Z ≠ cis (W s') →
      ∀ T : ℝ, 0 < T → T < 1 →
      (∀ a ∈ Icc 0 T, Yp (1/((n : ℝ)+1)/4) ((pole : ℝ)-wOf W s' 0-2*π*k)
        (wOf W s') a ∈ Icc (1/((n : ℝ)+1)) (2*π-1/((n : ℝ)+1))) →
      ∀ u : ℝ≥0, (u : ℝ) ≤ T → diskGenerated (shiftW W s') u ∧ radialTip (shiftW W s') u ≠ Z) :
    ∀ t : ℝ≥0, radialTip W t ≠ y := by
  intro t₀ ht₀
  let S := {t : ℝ≥0 | radialTip W t = y}
  have hS : IsClosed S := isClosed_eq htip continuous_const
  have hSb : BddBelow S := ⟨0,fun _ _ => bot_le⟩
  let t := sInf S
  have htS : t ∈ S := hS.csInf_mem ⟨t₀,ht₀⟩ hSb
  have hhit : radialTip W t = y := htS
  have ht : 0 < t := pos_iff_ne_zero.2 fun h => by
    rw [h,radialTip_at_zero (hgen 0)] at hhit
    exact hy0 hhit.symm
  have hnot {a : ℝ≥0} (ha : a < t) : radialTip W a ≠ y := fun he =>
    (not_le_of_gt ha) (csInf_le hSb (show a ∈ S from he))
  let g : ℝ → ℝ := fun r => W r.toNNReal
  have hg : Continuous g := continuous_toNNReal_comp hc
  have huc := (isCompact_Icc (a := (0 : ℝ)) (b := (t : ℝ)+2)).uniformContinuousOn_of_continuous hg.continuousOn
  obtain ⟨ε,hε,hεc⟩ := Metric.uniformContinuousOn_iff.1 huc (π/8) (by positivity)
  obtain ⟨τ,hτ0,hτ⟩ := exists_rat_btwn (show (0 : ℝ) < min ε (min 1 (π/16)) by positivity)
  have hτε : (τ : ℝ) < ε := hτ.trans_le (min_le_left _ _)
  have hτ1 : (τ : ℝ) < 1 := hτ.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hτπ : (τ : ℝ) ≤ π/16 := hτ.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨s,hs,hst⟩ := exists_rat_btwn (show max 0 ((t : ℝ)-τ) < (t : ℝ) by
    exact max_lt ht (sub_lt_self _ hτ0))
  have hs0 : 0 ≤ (s : ℝ) := (le_max_left _ _).trans hs.le
  have hsq : (0 : ℚ) ≤ s := by exact_mod_cast hs0
  let s' := (s : ℝ).toNNReal
  have hs' : (s' : ℝ) = s := Real.coe_toNNReal _ hs0
  have hst' : s' < t := by rw [← NNReal.coe_lt_coe,hs']; exact hst
  have hnot' : ∀ a ≤ s', radialTip W a ≠ y := fun a ha => hnot (ha.trans_lt hst')
  obtain ⟨z,⟨hz,hzy⟩,hunique⟩ := exists_unique_access_before_hit hc htip hgen hst'.le hy hnot' hhit
  have hu : {a ∈ circle | radialInv W s' a = y}.Subsingleton :=
    fun a ha b hb => (hunique a ha).trans (hunique b hb).symm
  have hread : cutAccess s' y W = z := accessRead_stopped_eq hc (hgen s') hz hzy hu
  have hz0 : z ≠ cis (W s') := by
    intro h
    rw [h] at hzy
    exact hnot' s' le_rfl hzy
  let r := t-s'
  have hrest : s'+r = t := add_tsub_cancel_of_le hst'.le
  have hrτ : (r : ℝ) ≤ τ := by
    have h := congrArg NNReal.toReal hrest
    push_cast at h
    rw [hs'] at h
    linarith [(le_max_right 0 ((t : ℝ)-τ)).trans hs.le]
  have hcl : ∀ v ∈ Icc (0 : ℝ) τ, |W (s'+v.toNNReal)-W s'| < π/8 := by
    intro v hv
    have h1 : (s : ℝ) ∈ Icc (0 : ℝ) ((t : ℝ)+2) := ⟨hs0,by linarith⟩
    have h2 : (s : ℝ)+v ∈ Icc (0 : ℝ) ((t : ℝ)+2) := ⟨by linarith [hv.1],by linarith [hv.2]⟩
    have hdist : dist ((s : ℝ)+v) s < ε := by
      rw [Real.dist_eq,add_sub_cancel_left,abs_of_nonneg hv.1]
      exact hv.2.trans_lt hτε
    have h := hεc _ h2 _ h1 hdist
    rw [Real.dist_eq] at h
    change |W (((s : ℝ)+v).toNNReal)-W s'| < π/8 at h
    have he : ((s : ℝ)+v).toNNReal = s'+v.toNNReal := by
      rw [← hs',RadSew.toNNReal_add hv.1]
    rwa [he] at h
  let W' := shiftW W s'
  have hW'c : ContinuousOn (fun a : ℝ => W' a.toNNReal) (Icc 0 (τ : ℝ)) :=
    (continuous_toNNReal_comp (continuous_shiftW hc s')).continuousOn
  obtain ⟨pole,hp1,hp2,hpv,hpz⟩ := exists_rat_avoids_two
    (show W s'-π-π/8 < W s'-π+π/8 by linarith [Real.pi_pos])
    (by linarith [Real.pi_pos]) (V s') (Complex.arg z)
  have hpole : |(pole : ℝ)-(W s'-π)| < π/8 :=
    abs_lt.2 ⟨by linarith,by linarith⟩
  obtain ⟨θ,hθ0,hθd⟩ := pole_exists hτ0.le hW'c (show (0 : ℝ) < 1/2 by norm_num) (pole : ℝ)
  have hθb : ∀ a ∈ Icc (0 : ℝ) τ, |θ a-pole| ≤ π/8 := by
    intro a ha
    have hb : ∀ v ∈ Ico (0 : ℝ) (τ : ℝ), ‖clampF (fun a => W' a.toNNReal) (1/2) v (θ v)‖ ≤ 2 := by
      intro v _
      rw [Real.norm_eq_abs]
      exact (clampF_abs_le _ (show (0 : ℝ) < 1/2 by norm_num) v (θ v)).trans
        (by norm_num : (1 : ℝ)/(1/2) ≤ 2)
    have h := norm_image_sub_le_of_norm_deriv_le_segment' (f := θ) hθd hb a ha
    rw [Real.norm_eq_abs,hθ0,sub_zero] at h
    linarith [ha.2]
  have hsepk : ∀ a ∈ Icc (0 : ℝ) τ, 1/2 ≤ Real.sin ((W' a.toNNReal-θ a)/2) := by
    intro a ha
    apply sin_ge_half
    have he : W' a.toNNReal-θ a-π = (W (s'+a.toNNReal)-W s') + ((W s'-π)-pole) + (pole-θ a) := by
      simp only [W',shiftW]; ring
    rw [he]
    calc |(W (s'+a.toNNReal)-W s') + ((W s'-π)-pole) + (pole-θ a)|
      ≤ |W (s'+a.toNNReal)-W s'| + |(W s'-π)-pole| + |pole-θ a| := abs_add_three _ _ _
      _ < π/8+π/8+π/8 := by
        rw [abs_sub_comm ((W s'-π)) pole,abs_sub_comm (pole : ℝ) (θ a)]
        linarith [hcl a ha,hθb a ha]
      _ = 3*π/8 := by ring
  have hpole' := pole_of_clamp (W := W') hθd hsepk
  have hsep : ∀ a ∈ Icc (0 : ℝ) τ, Real.sin ((θ a-W' a.toNNReal)/2) ≠ 0 := by
    intro a ha
    rw [show (θ a-W' a.toNNReal)/2 = -((W' a.toNNReal-θ a)/2) by ring,Real.sin_neg]
    have h := hsepk a ha
    intro h0
    linarith
  obtain ⟨k,n,hkn⟩ := pole_canon (w := wOf W s') (continuous_wOf hc s') hτ0.le hθ0 hpole' hsep
  have hin := fun a ha => (hkn a ha).2
  have hloc := hshort s pole hsq k n
  change AvoidsMod pole (V s') → cutAccess s' y W ∈ circle → cutAccess s' y W ≠ cis pole →
    cutAccess s' y W ≠ cis (W s') → _ at hloc
  rw [hread] at hloc
  obtain ⟨hgenr,hmiss⟩ := hloc hpv hz (Ne.symm (cis_ne_of_avoids_arg hz hpz)) hz0 τ hτ0 hτ1 hin r hrτ
  have htread := hhit
  rw [← hrest,radialTip_add hc (hgen s').1 hgenr.1] at htread
  have hzcl := closure_mono (show radialDomain W' r ⊆ D from fun _ h => RadSew.radialDomain_subset_D h)
    (N20_2.radialTip_mem_closure hgenr)
  have hnorm : ‖radialTip W' r‖ ≤ 1 := by
    rwa [D,closure_ball _ one_ne_zero,mem_closedBall_zero_iff] at hzcl
  rcases hnorm.lt_or_eq with hD | hC
  · have hm := (hgen s').2.2.1.mapsTo (mem_ball_zero_iff.2 hD)
    change radialInv W s' (radialTip W' r) ∈ radialDomain W s' at hm
    rw [htread] at hm
    have hyD := mem_ball_zero_iff.1 (RadSew.radialDomain_subset_D hm)
    rw [mem_sphere_zero_iff_norm.1 hy] at hyD
    linarith
  · exact hmiss (hunique _ ⟨mem_sphere_zero_iff_norm.2 hC,htread⟩)

end IGBlueprint.Lib.N23_1
