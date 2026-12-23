import IGBlueprint.Lib.N72_0FinJrc
import IGBlueprint.Lib.N46_3FinCut
import IGBlueprint.Lib.N36_2FinBra
import IGBlueprint.Lib.N61_2FinBas

/-!
# Node 72.0: no cut time for `8 ≤ K` (deterministic part)

`Ncc c`: the past and the future of the curve `c` meet, at each time and near the time. A curve with the cuts of node 46.3 has this property (`ncc_of_cut`),
and so has each first part. `ncc_tip`: if the opened path has the property, so has the radial path before the exit.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_0Fin.Ncu

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N24_1Fin
open IGBlueprint.Lib.N46_3Fin (Cut Vis Jd)
open IGBlueprint.Lib.N36_2Fin (NC run_iso)
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N72_0Fin.Loj

local notation "I" => unitInterval

/-- The past and the future meet near each time. -/
def Ncc (c : Curve) : Prop := ∀ s v : ℝ, 0 < s → s < v → v ≤ 1 → ∃ a ∈ Ico 0 s, ∃ b ∈ Ioc s v, c.run a = c.run b

theorem ball_sub (x : ℂ) : IsPreconnected (closedBall (0:ℂ) 1 \ {x}) := by
  have h1 : IsPreconnected (ball (0:ℂ) 1 \ {x}) := by
    by_cases hx : x ∈ ball (0:ℂ) 1
    · set h := (Homeomorph.unitBall : ℂ ≃ₜ ball (0:ℂ) 1)
      have h2 : ball (0:ℂ) 1 \ {x} = (fun z => (h z : ℂ)) '' {h.symm ⟨x, hx⟩}ᶜ := by
        ext y
        constructor
        · rintro ⟨hy, hyx⟩
          refine ⟨h.symm ⟨y, hy⟩, fun e => hyx ?_, by simp⟩
          exact congrArg Subtype.val (h.symm.injective e)
        · rintro ⟨z, hz, rfl⟩
          refine ⟨(h z).2, fun e => hz ?_⟩
          show z = _
          rw [← h.symm_apply_apply z]; exact congrArg h.symm (Subtype.ext e)
      rw [h2]
      exact (isConnected_compl_singleton_of_one_lt_rank (by simp) _).isPreconnected.image _ (continuous_subtype_val.comp h.continuous).continuousOn
    · rw [sdiff_singleton_eq_self hx]; exact (convex_ball (0:ℂ) 1).isPreconnected
  refine h1.subset_closure (sdiff_subset_sdiff_left ball_subset_closedBall) ?_
  rintro y ⟨hy, hyx⟩
  rw [mem_closure_iff_nhds]
  intro N hN
  have h2 : y ∈ closure (ball (0:ℂ) 1) := by rw [closure_ball _ one_ne_zero]; exact hy
  obtain ⟨z, hz, hz1⟩ := mem_closure_iff_nhds.1 h2 (N ∩ {x}ᶜ) (inter_mem hN (isOpen_compl_singleton.mem_nhds hyx))
  exact ⟨z, hz.1, hz1, hz.2⟩

theorem jd_sub {P : Region} (h : Jd P) (q : Sph) : IsPreconnected (closure P \ {q}) := by
  obtain ⟨-, g, hc, hi, -, h2⟩ := h
  rw [← h2]
  by_cases hq : q ∈ g '' closedBall 0 1
  · obtain ⟨x, hx, rfl⟩ := hq
    have : g '' closedBall 0 1 \ {g x} = g '' (closedBall 0 1 \ {x}) := by
      ext y
      constructor
      · rintro ⟨⟨z, hz, rfl⟩, hy⟩; exact ⟨z, ⟨hz, fun e => hy (congrArg g e)⟩, rfl⟩
      · rintro ⟨z, ⟨hz, hzx⟩, rfl⟩; exact ⟨⟨z, hz, rfl⟩, fun e => hzx (hi hz hx e)⟩
    rw [this]
    exact (ball_sub x).image _ (hc.mono sdiff_subset)
  · rw [sdiff_singleton_eq_self hq]
    exact (convex_closedBall (0:ℂ) 1).isPreconnected.image _ hc

/-- **Cuts give no cut time.** -/
theorem ncc_of_cut {c : Curve} (h : Cut c) : Ncc c := by
  intro s v hs hsv hv
  by_contra hn
  push Not at hn
  obtain ⟨t, ht, y, P, F, V⟩ := h.vis s v hs.le hsv hv
  have hcc := N17_2Window.continuous_run c
  have hA : IsClosed (c.run '' Icc 0 s) := (isCompact_Icc.image hcc).isClosed
  have hB : IsClosed (c.run '' Icc s t) := (isCompact_Icc.image hcc).isClosed
  have hAB : c.run '' Icc 0 s ∩ c.run '' Icc s t ⊆ {c.run s} := by
    rintro _ ⟨⟨a, ha, rfl⟩, ⟨b, hb, e⟩⟩
    rcases ha.2.lt_or_eq with h1 | rfl
    · rcases hb.1.lt_or_eq with h2 | rfl
      · exact absurd e.symm (hn a ⟨ha.1, h1⟩ b ⟨h2, hb.2.trans ht.2.le⟩)
      · exact e.symm
    · rfl
  have h1 := jd_sub V.pj (c.run s)
  rw [← V.past, ← Icc_union_Icc_eq_Icc hs.le ht.1.le, image_union] at h1
  have h0 : c.run 0 ≠ c.run s := fun e => by
    have : s ∈ c.times (pt 0) := ⟨⟨hs.le, (hsv.trans_le hv).le⟩, e.symm.trans h.start⟩
    rw [h.zero] at this; exact hs.ne' this
  have h2 : c.run t ≠ c.run s := fun e => by
    have h3 : t ∈ c.times (pt y) := V.time ▸ mem_singleton t
    have : s ∈ c.times (pt y) := ⟨⟨hs.le, (hsv.trans_le hv).le⟩, e.symm.trans h3.2⟩
    rw [V.time] at this; exact ht.1.ne this
  obtain ⟨z, hz, hz1, hz2⟩ := isPreconnected_closed_iff.1 h1 _ _ hA hB (fun x hx => hx.1)
    ⟨c.run 0, ⟨Or.inl ⟨0, ⟨le_rfl, hs.le⟩, rfl⟩, h0⟩, ⟨0, ⟨le_rfl, hs.le⟩, rfl⟩⟩
    ⟨c.run t, ⟨Or.inr ⟨t, ⟨ht.1.le, le_rfl⟩, rfl⟩, h2⟩, ⟨t, ⟨ht.1.le, le_rfl⟩, rfl⟩⟩
  exact hz.2 (hAB ⟨hz1, hz2⟩)

theorem Ncc.part {c : Curve} (h : Ncc c) {τ : ℝ} (hτ : τ ∈ I) : Ncc (c.part 0 τ) := by
  intro s v hs hsv hv
  have hr : ∀ u ∈ I, (c.part 0 τ).run u = c.run (τ * u) := fun u hu => N17_1Fin.part_run c hτ hu
  rcases hτ.1.eq_or_lt with h0 | h0
  · refine ⟨0, ⟨le_rfl, hs⟩, v, ⟨hsv, le_rfl⟩, ?_⟩
    rw [hr 0 ⟨le_rfl, zero_le_one⟩, hr v ⟨(hs.trans hsv).le, hv⟩, ← h0, zero_mul, zero_mul]
  obtain ⟨a, ha, b, hb, e⟩ := h (τ * s) (τ * v) (mul_pos h0 hs) (mul_lt_mul_of_pos_left hsv h0) (by nlinarith [hτ.2, hs.trans hsv])
  have k1 : a / τ < s := (div_lt_iff₀ h0).2 (by rw [mul_comm]; exact ha.2)
  have k2 : s < b / τ := (lt_div_iff₀ h0).2 (by rw [mul_comm]; exact hb.1)
  have k3 : b / τ ≤ v := (div_le_iff₀ h0).2 (by rw [mul_comm]; exact hb.2)
  have k4 : 0 ≤ a / τ := div_nonneg ha.1 h0.le
  refine ⟨a / τ, ⟨k4, k1⟩, b / τ, ⟨k2, k3⟩, ?_⟩
  rw [hr _ ⟨k4, (k1.trans (hsv.trans_le hv)).le⟩, hr _ ⟨(hs.trans k2).le, k3.trans hv⟩, mul_div_cancel₀ _ h0.ne', mul_div_cancel₀ _ h0.ne']
  exact e

/-- The tip moves in each interval. -/
theorem tip_moves {W : Angle} (hA : AllGen W) {s t : ℝ≥0} (hst : s < t) : ∃ u ∈ Icc s t, radialTip W u ≠ radialTip W s := by
  by_contra hn
  push Not at hn
  have hd : ∀ t, radialDomain W t = connectedComponentIn (D \ radialTip W '' Icc 0 t) 0 := fun t => (hA.gen0 t).2.2.2.2.2
  have e : radialDomain W s = radialDomain W t := by
    rw [hd, hd]
    congr 2
    refine Subset.antisymm (image_mono (Icc_subset_Icc_right hst.le)) ?_
    rintro _ ⟨u, hu, rfl⟩
    rcases le_total u s with h5 | h5
    · exact ⟨u, ⟨hu.1, h5⟩, rfl⟩
    · exact ⟨s, ⟨zero_le, le_rfl⟩, (hn u ⟨h5, hu.2⟩).symm⟩
  have h1 : s + (t - s) = t := add_tsub_cancel_of_le hst.le
  have hW : Continuous (RadSew.shiftW W s) := hA.cont.comp (by fun_prop)
  refine N20_1.radialDomain_ne_D hW (tsub_pos_of_lt hst) (Subset.antisymm (fun z hz => RadSew.radialDomain_subset_D hz) fun x hx => ?_)
  have h2 := radialInv_spec (W := W) (T := s) (hA.cont.comp continuous_real_toNNReal).continuousOn hx
  have h3 : radialInv W s x ∈ radialDomain W (s + (t - s)) := by rw [h1, ← e]; exact h2.1
  have h4 := (RadSew.mem_radialDomain_add_iff.1 h3).2
  rwa [h2.2] at h4

/-- The past and the future of the tip meet near each time before `δ`. -/
def Nct (δ : ℝ≥0) (W : Angle) : Prop := ∀ s v : ℝ≥0, 0 < s → s < v → v ≤ δ → ∃ a < s, ∃ b ∈ Ioc s v, radialTip W a = radialTip W b

theorem inv_injOn {o : Opening} (hz : 0 < o.z.im) : InjOn o.inv {v | v ≠ o.poleImage} := fun a ha b hb e => by
  rw [← f_inv hz ha, ← f_inv hz hb, e]

/-- **From the opened path to the radial path.** -/
theorem ncc_tip {o : Opening} {r : Radial} (h : Reg o r) (hA : AllGen r.W) (g : Geo o) (hc : Ncc (o.cut r)) {δ : ℝ≥0} (hδ : δ < o.time r) : Nct δ r.W := by
  obtain ⟨hT, -, -, hne⟩ := h.exit_spec g.z_big g.R_pos
  set T := o.time r with hTd
  have hT' : (0:ℝ) < T := hT
  set F : ℝ → Sph := fun t => pt (o.inv (r.tip ((T : ℝ) * t).toNNReal)) with hF
  have hle : ∀ u ∈ I, ((T : ℝ) * u).toNNReal ≤ T := fun u hu =>
    Real.toNNReal_le_iff_le_coe.2 (mul_le_of_le_one_right T.coe_nonneg hu.2)
  have hFc : ContinuousOn F I := continuousOn_iff_continuous_domRestrict.2 (continuous_open h g)
  have hinj := inv_injOn (o := o) g.z_pos
  have hFi : ∀ u ∈ I, ∀ w ∈ I, F u = F w → r.tip ((T : ℝ) * u).toNNReal = r.tip ((T : ℝ) * w).toNNReal := fun u hu w hw e =>
    hinj (hne _ (hle u hu)) (hne _ (hle w hw)) (OnePoint.coe_injective e)
  have hNC : NC F := fun a ha b hb hab => by
    obtain ⟨u, hu, h1⟩ := tip_moves hA (s := ((T : ℝ) * a).toNNReal) (t := ((T : ℝ) * b).toNNReal)
      ((Real.toNNReal_lt_toNNReal_iff (mul_pos hT' (ha.1.trans_lt hab))).2 (mul_lt_mul_of_pos_left hab hT'))
    have h2 : (T : ℝ) * a ≤ u := Real.toNNReal_le_iff_le_coe.1 hu.1
    have h3 : (u : ℝ) ≤ T * b := (Real.le_toNNReal_iff_coe_le (mul_nonneg hT'.le hb.1)).1 hu.2
    have h4 : (u : ℝ) / T ∈ Icc a b := ⟨(le_div_iff₀ hT').2 (by rw [mul_comm]; exact h2), (div_le_iff₀ hT').2 (by rw [mul_comm]; exact h3)⟩
    refine ⟨_, h4, fun e => h1 ?_⟩
    have h5 := hFi _ ⟨ha.1.trans h4.1, h4.2.trans hb.2⟩ a ha e
    rwa [mul_div_cancel₀ _ hT'.ne', Real.toNNReal_coe] at h5
  obtain ⟨e, he⟩ := run_iso hFc hNC
  have he' : ∀ t : I, (o.cut r).run (e t) = F t := he
  intro s v hs hsv hv
  have hvT : v < T := hv.trans_lt hδ
  have ms : (s : ℝ) / T ∈ I := ⟨by positivity, (div_le_one hT').2 (by exact_mod_cast (hsv.trans hvT).le)⟩
  have mv : (v : ℝ) / T ∈ I := ⟨by positivity, (div_le_one hT').2 (by exact_mod_cast hvT.le)⟩
  have k0 : (⟨0, by simp⟩ : I) < ⟨_, ms⟩ := show (0:ℝ) < s / T from div_pos hs hT'
  have k1 : (⟨_, ms⟩ : I) < ⟨_, mv⟩ := show (s:ℝ) / T < v / T from div_lt_div_of_pos_right hsv hT'
  obtain ⟨a, ha, b, hb, hab⟩ := hc (e ⟨_, ms⟩) (e ⟨_, mv⟩) ((e _).2.1.trans_lt (e.lt_iff_lt.2 k0)) (e.lt_iff_lt.2 k1) (e _).2.2
  obtain ⟨a', ha'⟩ := e.surjective ⟨a, ha.1, ha.2.le.trans (e _).2.2⟩
  obtain ⟨b', hb'⟩ := e.surjective ⟨b, (e _).2.1.trans hb.1.le, hb.2.trans (e _).2.2⟩
  have c1 : a' < ⟨_, ms⟩ := e.lt_iff_lt.1 (by rw [ha']; exact ha.2)
  have c2 : ⟨_, ms⟩ < b' := e.lt_iff_lt.1 (by rw [hb']; exact hb.1)
  have c3 : b' ≤ ⟨_, mv⟩ := e.le_iff_le.1 (by rw [hb']; exact hb.2)
  have e1 : F a' = F b' := by rw [← he', ← he', ha', hb']; exact hab
  have d1 : (T:ℝ) * a' < s := by have : (a':ℝ) < s / T := c1; rwa [lt_div_iff₀ hT', mul_comm] at this
  have d2 : (s:ℝ) < T * b' := by have : (s:ℝ) / T < b' := c2; rwa [div_lt_iff₀ hT', mul_comm] at this
  have d3 : (T:ℝ) * b' ≤ v := by have : (b':ℝ) ≤ v / T := c3; rwa [le_div_iff₀ hT', mul_comm] at this
  refine ⟨((T:ℝ) * a').toNNReal, (Real.toNNReal_lt_iff_lt_coe (mul_nonneg hT'.le a'.2.1)).2 d1, ((T:ℝ) * b').toNNReal,
    ⟨Real.lt_toNNReal_iff_coe_lt.2 d2, Real.toNNReal_le_iff_le_coe.2 d3⟩, hFi _ a'.2 _ b'.2 e1⟩

end IGBlueprint.Lib.N72_0Fin.Ncu
