import IGBlueprint.Lib.N28_2Defs
import IGBlueprint.Lib.N28_2AccessBoundary
import IGBlueprint.Lib.N28_2AccessLog
import IGBlueprint.Lib.N28_1CollisionGap
import IGBlueprint.Lib.N24_5H

/-! Node 28.2, access: the deterministic half. Immediate hits after the
record time force the room beside the closing loop. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex Function
open LQGMetric.JordanMap InteractingSLE.WangWu
open scoped NNReal

namespace IGBlueprint.Lib.N28_2
open IGBlueprint IGBlueprint.Lib.N74_1Ray IGBlueprint.Lib.SphereTopology

theorem cis_inj_near {x y : ℝ} (h : cis x = cis y) (hlt : |x - y| < 2 * Real.pi) : x = y := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  have h1 : (x : ℂ) = y + n * (2 * Real.pi) := by
    apply mul_right_cancel₀ Complex.I_ne_zero
    rw [hn]; ring
  have h2 : x = y + n * (2 * Real.pi) := by exact_mod_cast h1
  have h3 : n = 0 := by
    by_contra hne
    have h4 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hne
    have h5 : x - y = n * (2 * Real.pi) := by linarith
    rw [h5, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at hlt
    nlinarith [Real.pi_pos]
  rw [h2, h3]; simp

theorem isPreconnected_compl_closedBall (c : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    IsPreconnected (closedBall c r)ᶜ := by
  have h : (closedBall c r)ᶜ =
      (fun q : ℝ × ℝ => c + (q.1 : ℂ) * cis q.2) '' (Ioi r ×ˢ univ) := by
    ext z
    constructor
    · intro hz
      rw [mem_compl_iff, mem_closedBall, not_le, dist_eq_norm] at hz
      refine ⟨(‖z - c‖, arg (z - c)), ⟨hz, mem_univ _⟩, ?_⟩
      change c + (‖z - c‖ : ℂ) * Complex.exp ((arg (z - c) : ℂ) * I) = z
      rw [Complex.norm_mul_exp_arg_mul_I]; ring
    · rintro ⟨⟨a, b⟩, ⟨ha, -⟩, rfl⟩
      have ha' : r < a := ha
      rw [mem_compl_iff, mem_closedBall, not_le, dist_eq_norm, add_sub_cancel_left,
        norm_mul, cis, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (hr.trans ha'.le)]
      exact ha'
  rw [h]
  exact (isPreconnected_Ioi.prod isPreconnected_univ).image _
    (by unfold cis; fun_prop)

/-- A connected part of an arc meeting both halves passes through the cut. -/
theorem mem_of_preconnected_arc {η : ℝ → ℂ} {p q m : ℝ} (hηc : Continuous η)
    (hinj : InjOn η (Icc p q)) (hm : m ∈ Icc p q) {Q : Set ℂ} (hQ : IsPreconnected Q)
    (hsub : Q ⊆ η '' Icc p q) (h1 : ∃ v ∈ Icc p m, η v ∈ Q) (h2 : ∃ v ∈ Icc m q, η v ∈ Q) :
    η m ∈ Q := by
  obtain ⟨v1, hv1, hv1Q⟩ := h1
  obtain ⟨v2, hv2, hv2Q⟩ := h2
  have hcov : Q ⊆ η '' Icc p m ∪ η '' Icc m q := by
    rw [← image_union, Icc_union_Icc_eq_Icc hm.1 hm.2]; exact hsub
  obtain ⟨z, hzQ, ⟨a, ha, haz⟩, ⟨b, hb, hbz⟩⟩ := isPreconnected_closed_iff.1 hQ
    (η '' Icc p m) (η '' Icc m q) (isCompact_Icc.image hηc).isClosed
    (isCompact_Icc.image hηc).isClosed hcov
    ⟨η v1, hv1Q, mem_image_of_mem η hv1⟩ ⟨η v2, hv2Q, mem_image_of_mem η hv2⟩
  have hab : a = b := hinj ⟨ha.1, ha.2.trans hm.2⟩ ⟨hm.1.trans hb.1, hb.2⟩ (haz.trans hbz.symm)
  have ham : a = m := le_antisymm ha.2 (hab ▸ hb.1)
  rw [← ham, haz]; exact hzQ

/-- An arc ending at the image of the middle point cannot hold both sides. -/
theorem not_both_sides {η G : ℝ → ℂ} {p q e w x : ℝ} (hηc : Continuous η) (hGc : Continuous G)
    (hinj : InjOn η (Icc p q)) (hpq : p ≤ q) (he : e = p ∨ e = q) (hx : 0 < x)
    (hGe : G w = η e) (hGi : InjOn G (Icc (w - x) (w + x)))
    (hsub : ∀ θ ∈ Icc (w - x) (w + x), G θ ∈ η '' Icc p q) : False := by
  have hwm : w ∈ Icc (w - x) (w + x) := ⟨by linarith, by linarith⟩
  have hl : w - x ∈ Icc (w - x) (w + x) := ⟨le_rfl, by linarith⟩
  have hr : w + x ∈ Icc (w - x) (w + x) := ⟨by linarith, le_rfl⟩
  have hsl : Icc (w - x) w ⊆ Icc (w - x) (w + x) := Icc_subset_Icc_right (by linarith)
  have hsr : Icc w (w + x) ⊆ Icc (w - x) (w + x) := Icc_subset_Icc_left (by linarith)
  have hQl : IsPreconnected (G '' Icc (w - x) w) := isPreconnected_Icc.image _ hGc.continuousOn
  have hQr : IsPreconnected (G '' Icc w (w + x)) := isPreconnected_Icc.image _ hGc.continuousOn
  have hsubl : G '' Icc (w - x) w ⊆ η '' Icc p q := by
    rintro _ ⟨θ, hθ, rfl⟩; exact hsub θ (hsl hθ)
  have hsubr : G '' Icc w (w + x) ⊆ η '' Icc p q := by
    rintro _ ⟨θ, hθ, rfl⟩; exact hsub θ (hsr hθ)
  obtain ⟨v1, hv1, hv1e⟩ := hsub _ hr
  obtain ⟨v2, hv2, hv2e⟩ := hsub _ hl
  have hwl : G w ∈ G '' Icc (w - x) w := mem_image_of_mem G ⟨by linarith, le_rfl⟩
  have hwr : G w ∈ G '' Icc w (w + x) := mem_image_of_mem G ⟨le_rfl, by linarith⟩
  have hll : η v2 ∈ G '' Icc (w - x) w := hv2e ▸ mem_image_of_mem G ⟨le_rfl, by linarith⟩
  have hrr : η v1 ∈ G '' Icc w (w + x) := hv1e ▸ mem_image_of_mem G ⟨by linarith, le_rfl⟩
  have hfin1 : η v1 ∈ G '' Icc (w - x) w → False := by
    rintro ⟨θ, hθ, h⟩
    have := hGi (hsl hθ) hr (h.trans hv1e)
    linarith [hθ.2]
  have hfin2 : η v2 ∈ G '' Icc w (w + x) → False := by
    rintro ⟨θ, hθ, h⟩
    have := hGi (hsr hθ) hl (h.trans hv2e)
    linarith [hθ.1]
  rcases he with rfl | rfl
  · rcases le_total v1 v2 with h | h
    · exact hfin1 (mem_of_preconnected_arc hηc hinj hv1 hQl hsubl
        ⟨e, ⟨le_rfl, hv1.1⟩, hGe ▸ hwl⟩ ⟨v2, ⟨h, hv2.2⟩, hll⟩)
    · exact hfin2 (mem_of_preconnected_arc hηc hinj hv2 hQr hsubr
        ⟨e, ⟨le_rfl, hv2.1⟩, hGe ▸ hwr⟩ ⟨v1, ⟨h, hv1.2⟩, hrr⟩)
  · rcases le_total v1 v2 with h | h
    · exact hfin2 (mem_of_preconnected_arc hηc hinj hv2 hQr hsubr
        ⟨v1, ⟨hv1.1, h⟩, hrr⟩ ⟨e, ⟨hv2.2, le_rfl⟩, hGe ▸ hwr⟩)
    · exact hfin1 (mem_of_preconnected_arc hηc hinj hv1 hQl hsubl
        ⟨v2, ⟨hv2.1, h⟩, hll⟩ ⟨e, ⟨hv1.2, le_rfl⟩, hGe ▸ hwl⟩)

theorem exists_near_notMem {η : ℝ → ℂ} {S : Set ℂ} {s : ℝ} (hηc : Continuous η)
    (hS : IsCompact S) (h : η s ∉ S) : ∃ τ > 0, ∀ y, |y - s| < τ → η y ∉ S := by
  obtain ⟨τ, hτ, hb⟩ := Metric.isOpen_iff.1 (hS.isClosed.isOpen_compl.preimage hηc) s h
  exact ⟨τ, hτ, fun y hy => hb (by rwa [mem_ball, Real.dist_eq])⟩

/-- Immediate hits after `t` give the room of node 28.2. -/
theorem room_of_hits {e : PlaneRay} (hg : e.generated) {lg : ℝ → ℂ} {T c u t : ℝ}
    (hl : ContinuousOn lg (Iic (T + 1))) (hli : InjOn lg (Iic (T + 1)))
    (hle : ∀ x ≤ T + 1, Complex.exp (lg x) = e.η x)
    (hb : Before e c u t) (htT : t ≤ T) (hinj : InjOn e.η (Icc t T)) (hint : e.intervalRule t)
    (hhit : ∀ δ > 0, ∃ h : ℝ≥0, 0 < h ∧ (h : ℝ) < δ ∧ (e.inward t).tip h ∈ circle) :
    Room e c u t T := by
  obtain ⟨hcu, ⟨hut, hηut, hinjut, h0C, h0unb, hdom⟩, hinjc⟩ := hb
  set C : Set ℂ := e.η '' Icc u t with hCd
  have hηc : Continuous e.η := IGBlueprint.Lib.N24_5.continuous_η_of_generated hg
  obtain ⟨δ0, hδ0, hgap⟩ := IGBlueprint.Lib.N28_1CollisionGap.exists_collision_gap
    (η := e.η) (l := lg) (s := c) (T := T + 1) (hl.mono Icc_subset_Iic_self)
    (hli.mono Icc_subset_Iic_self) (fun x hx => hle x hx.2)
  -- the later time `S`
  obtain ⟨S, hTS, hSinj⟩ : ∃ S, T < S ∧ InjOn e.η (Icc t S) := by
    have hTW : e.η T ∉ e.η '' Icc t (T - δ0 / 2) := by
      rintro ⟨z, hz, h⟩
      have := hinj ⟨hz.1, by linarith [hz.2]⟩ ⟨htT, le_rfl⟩ h
      linarith [hz.2]
    obtain ⟨τ, hτ, hτW⟩ := exists_near_notMem hηc (isCompact_Icc.image hηc) hTW
    set d : ℝ := min τ (min (δ0 / 2) 1) / 2 with hd
    have hd0 : 0 < d := by
      have : 0 < min τ (min (δ0 / 2) 1) := lt_min hτ (lt_min (by linarith) one_pos)
      linarith
    have hdτ : d < τ := by linarith [min_le_left τ (min (δ0 / 2) 1)]
    have hdδ : d ≤ δ0 / 2 := by
      linarith [(min_le_right τ (min (δ0 / 2) 1)).trans (min_le_left (δ0 / 2) 1)]
    have hd1 : d ≤ 1 := by
      linarith [(min_le_right τ (min (δ0 / 2) 1)).trans (min_le_right (δ0 / 2) 1)]
    have key : ∀ x ∈ Icc t (T + d), ∀ y ∈ Icc t (T + d), x < y → e.η x ≠ e.η y := by
      intro x hx y hy hxy h
      by_cases hyT : y ≤ T
      · exact hxy.ne (hinj ⟨hx.1, by linarith⟩ ⟨hy.1, hyT⟩ h)
      rw [not_le] at hyT
      have h1 := hgap x ⟨by linarith [hx.1], by linarith [hx.2]⟩ y
        ⟨by linarith [hy.1], by linarith [hy.2]⟩ hxy h
      refine hτW y ?_ ⟨x, ⟨hx.1, by linarith [hy.2]⟩, h⟩
      rw [abs_of_pos (by linarith)]; linarith [hy.2]
    refine ⟨T + d, by linarith, fun x hx y hy h => ?_⟩
    rcases lt_trichotomy x y with hxy | hxy | hxy
    · exact absurd h (key x hx y hy hxy)
    · exact hxy
    · exact absurd h.symm (key y hy x hx hxy)
  -- the clamp `S ≤ T + 1`
  obtain ⟨S, hTS, hS1, hSinj⟩ : ∃ S, T < S ∧ S ≤ T + 1 ∧ InjOn e.η (Icc t S) :=
    ⟨min S (T + 1), lt_min hTS (by linarith), min_le_right _ _,
      hSinj.mono (Icc_subset_Icc_right (min_le_left _ _))⟩
  have htS : t < S := htT.trans_lt hTS
  obtain ⟨δ1, hδ1, hδ1a, hδ1b, hno⟩ : ∃ δ1 > 0, δ1 ≤ δ0 / 2 ∧ δ1 ≤ t - u ∧
      ∀ v ∈ Ioc (t - δ1) t, ∀ y ∈ Ioc t S, e.η y ≠ e.η v := by
    have htW : e.η t ∉ e.η '' Icc (t + δ0 / 2) S := by
      rintro ⟨z, hz, h⟩
      have := hSinj ⟨by linarith [hz.1], hz.2⟩ ⟨le_rfl, htS.le⟩ h
      linarith [hz.1]
    obtain ⟨τ, hτ, hτW⟩ := exists_near_notMem hηc (isCompact_Icc.image hηc) htW
    set δ1 : ℝ := min τ (min (δ0 / 2) (t - u)) with hδ
    have h1 : δ1 ≤ τ := min_le_left _ _
    have h2 : δ1 ≤ δ0 / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have h3 : δ1 ≤ t - u := (min_le_right _ _).trans (min_le_right _ _)
    refine ⟨δ1, lt_min hτ (lt_min (by linarith) (by linarith)), h2, h3, ?_⟩
    intro v hv y hy h
    rcases hv.2.lt_or_eq with hvt | hvt
    · have h4 := hgap v ⟨by linarith [hv.1], by linarith⟩ y
        ⟨by linarith [hy.1], by linarith [hy.2]⟩ (hvt.trans hy.1) h.symm
      by_cases h5 : y < t + δ0 / 2
      · linarith [hv.1]
      refine hτW v ?_ ⟨y, ⟨not_lt.1 h5, hy.2⟩, h⟩
      rw [abs_of_neg (by linarith)]; linarith [hv.1]
    · rw [hvt] at h
      have := hSinj ⟨hy.1.le, hy.2⟩ ⟨le_rfl, htS.le⟩ h
      linarith [hy.1]
  -- the retained access
  have hnr : ¬e.repeats t S := by
    rintro ⟨x, hx, h⟩
    exact hx.2.ne (hSinj ⟨hx.1, hx.2.le⟩ ⟨htS.le, le_rfl⟩ h)
  have hret := hint.2.1 S htS hnr hSinj
  set d : ℝ≥0 := (S - t).toNNReal with hdd
  have hdr : (d : ℝ) = S - t := Real.coe_toNNReal _ (by linarith)
  set se : Side := if e.X t = 0 then .left else .right with hse
  obtain ⟨ε, hε, hnear, x, -, hx⟩ := hret
  set σ : ℝ := se.sign with hσd
  have hσ : σ = 1 ∨ σ = -1 := by
    rcases h : se with _ | _
    · right; rw [hσd, h]; rfl
    · left; rw [hσd, h]; rfl
  have hσa : |σ| = 1 := by rcases hσ with h | h <;> simp [h]
  set r : Radial := e.inward t with hr
  -- the boundary map of the loop
  have hC : IsJordanCurve C :=
    IGBlueprint.Lib.N30_1RayLoops.isJordanCurve_image_loop hut hηc.continuousOn hinjut hηut
  have h0in : (0 : ℂ) ∈ jordanIn C := by
    have h1 : (0 : ℂ) ∈ Cᶜ := h0C
    rw [compl_eq_jordanIn_union_jordanOut] at h1
    rcases h1 with h | h
    · exact h
    · exact absurd (IGBlueprint.Lib.N30_1RayLoops.pt_mem_unboundedComp_of_jordanOut hC h) h0unb
  have htip := atTip_of_generated hg t
  obtain ⟨hFc, hFi, hFs, hFv⟩ :=
    jordan_recip hC h0C h0in (zero_mem_trace e t) htip.1 hdom
  set F : ℂ → ℂ := recip (e.inv t) with hFd
  have hG : ∀ z ∈ sphere (0 : ℂ) 1, e.inv t (pt z) = pt (F z)⁻¹ ∧ (F z)⁻¹ ∈ C := by
    intro z hz
    have h1 : F z ∈ Inv.inv '' C := hFs ▸ mem_image_of_mem F hz
    obtain ⟨q, hq, hqF⟩ := h1
    have hq0 : q ≠ 0 := fun h => h0C (h ▸ hq)
    have hFz0 : F z ≠ 0 := hqF ▸ inv_ne_zero hq0
    obtain ⟨hn0, hv⟩ := hFv z (sphere_subset_closedBall hz)
    have hnp : e.inv t (pt z) ≠ pole := by
      intro h
      rw [h, invert_pole] at hv
      exact hFz0 (hv.symm.trans rfl)
    obtain ⟨y, hy⟩ := OnePoint.ne_infty_iff_exists.1 hnp
    have hy0 : y ≠ 0 := by
      rintro rfl
      exact hn0 hy.symm
    have hv' : y⁻¹ = F z := by
      rw [← hy] at hv
      change value (invert (pt y)) = F z at hv
      rwa [invert_pt_of_ne hy0] at hv
    refine ⟨?_, ?_⟩
    · rw [← hv', inv_inv]; exact hy.symm
    · rw [← hqF, inv_inv]; exact hq
  have hcis : ∀ θ, cis θ ∈ sphere (0 : ℂ) 1 := fun θ => by
    rw [mem_sphere_zero_iff_norm, cis, Complex.norm_exp_ofReal_mul_I]
  set G : ℝ → ℂ := fun θ => (F (cis θ))⁻¹ with hGd
  have hGc : Continuous G := by
    have h1 : Continuous fun θ => F (cis θ) :=
      (hFc.mono sphere_subset_closedBall).comp_continuous (by unfold cis; fun_prop) hcis
    refine h1.inv₀ (fun θ h => ?_)
    have h2 := (hG _ (hcis θ)).2
    rw [h, inv_zero] at h2
    exact h0C h2
  have hGcis : ∀ θ θ', G θ = G θ' → cis θ = cis θ' := fun θ θ' h =>
    hFi (sphere_subset_closedBall (hcis θ)) (sphere_subset_closedBall (hcis θ'))
      (inv_injective h)
  set w : ℝ := e.w t with hwd
  have hGw : G w = e.η t := by
    have h1 := (hG _ (hcis w)).1
    have h2 : e.inv t (pt (cis w)) = pt (e.η t) := htip.2
    exact OnePoint.coe_injective (h1.symm.trans h2)
  have hGne : ∀ y : ℝ, y ≠ 0 → |y| < 2 * Real.pi → G (w + y) ≠ G w := by
    intro y hy hlt h
    have := cis_inj_near (hGcis _ _ h) (by rwa [add_sub_cancel_left])
    exact hy (by linarith)
  -- the two ends of the loop
  set δ : ℝ := min (δ1 / 2) ((t - u) / 3) with hδd
  have hδ0' : 0 < δ := lt_min (by linarith) (by linarith)
  have hδa : δ ≤ δ1 / 2 := min_le_left _ _
  have hδb : δ ≤ (t - u) / 3 := min_le_right _ _
  set A1 : Set ℂ := e.η '' Icc u (u + δ) with hA1
  set A2 : Set ℂ := e.η '' Icc (t - δ) t with hA2
  have hinj1 : InjOn e.η (Icc u (u + δ)) :=
    hinjut.mono (Icc_subset_Ico_right (by linarith))
  have hinj2 : InjOn e.η (Icc (t - δ) t) := by
    have key : ∀ v ∈ Ico (t - δ) t, e.η v ≠ e.η t := by
      intro v hv h
      have := hinjut ⟨by linarith [hv.1], hv.2⟩ ⟨le_rfl, hut⟩ (h.trans hηut.symm)
      linarith [hv.1]
    intro a ha b hb h
    rcases ha.2.lt_or_eq with ha' | ha' <;> rcases hb.2.lt_or_eq with hb' | hb'
    · exact hinjut ⟨by linarith [ha.1], ha'⟩ ⟨by linarith [hb.1], hb'⟩ h
    · exact absurd (hb' ▸ h) (key a ⟨ha.1, ha'⟩)
    · exact absurd (ha' ▸ h.symm) (key b ⟨hb.1, hb'⟩)
    · rw [ha', hb']
  have hA12 : ∀ z, z ∈ A1 → z ∈ A2 → z = e.η u := by
    rintro z ⟨a, ha, rfl⟩ ⟨b, hb, h⟩
    rcases hb.2.lt_or_eq with hb' | hb'
    · have := hinjut ⟨by linarith [hb.1], hb'⟩ ⟨ha.1, by linarith [ha.2]⟩ h
      linarith [hb.1, ha.2]
    · rw [← h, hb', hηut]
  obtain ⟨x1, hx10, hx1ε, hx1π, hx1A⟩ : ∃ x1 > 0, x1 < ε ∧ x1 < Real.pi ∧
      ∀ y, |y| ≤ x1 → G (w + y) ∈ A1 ∪ A2 := by
    have hK0 : G w ∉ e.η '' Icc (u + δ) (t - δ) := by
      rw [hGw, ← hηut]
      rintro ⟨v, hv, h⟩
      have := hinjut ⟨by linarith [hv.1], by linarith [hv.2]⟩ ⟨le_rfl, hut⟩ h
      linarith [hv.1]
    obtain ⟨τ, hτ, hτW⟩ := exists_near_notMem hGc (isCompact_Icc.image hηc) hK0
    have h0 : 0 < min τ (min ε Real.pi) := lt_min hτ (lt_min hε.1 Real.pi_pos)
    have h1 := min_le_left τ (min ε Real.pi)
    have h2 := (min_le_right τ (min ε Real.pi)).trans (min_le_left ε Real.pi)
    have h3 := (min_le_right τ (min ε Real.pi)).trans (min_le_right ε Real.pi)
    refine ⟨min τ (min ε Real.pi) / 2, by linarith, by linarith, by linarith, fun y hy => ?_⟩
    have h4 : G (w + y) ∉ e.η '' Icc (u + δ) (t - δ) :=
      hτW (w + y) (by rw [add_sub_cancel_left]; linarith)
    obtain ⟨v, hv, h⟩ := (hG _ (hcis (w + y))).2
    change e.η v = G (w + y) at h
    rcases le_or_gt v (u + δ) with h5 | h5
    · exact Or.inl ⟨v, ⟨hv.1, h5⟩, h⟩
    rcases le_or_gt (t - δ) v with h6 | h6
    · exact Or.inr ⟨v, ⟨h6, hv.2⟩, h⟩
    exact absurd ⟨v, ⟨h5.le, h6.le⟩, h⟩ h4
  have hside : ∀ s : ℝ, |s| = 1 →
      (∀ y ∈ Ioc 0 x1, G (w + s * y) ∈ A1) ∨ (∀ y ∈ Ioc 0 x1, G (w + s * y) ∈ A2) := by
    intro s hs
    have hys : ∀ y ∈ Ioc 0 x1, |s * y| = y := fun y hy => by
      rw [abs_mul, hs, one_mul, abs_of_pos hy.1]
    set P : Set ℂ := (fun y => G (w + s * y)) '' Ioc 0 x1 with hP
    have hPc : IsPreconnected P := isPreconnected_Ioc.image _
      (hGc.comp (by fun_prop : Continuous fun y : ℝ => w + s * y)).continuousOn
    have hsub : P ⊆ A1 ∪ A2 := by
      rintro _ ⟨y, hy, rfl⟩
      exact hx1A _ (by rw [hys y hy]; exact hy.2)
    have hdis : ∀ z ∈ P, z ∈ A1 → z ∉ A2 := by
      rintro _ ⟨y, hy, rfl⟩ h1 h2
      have h3 := hA12 _ h1 h2
      refine hGne (s * y) ?_ ?_ (h3.trans (hηut.trans hGw.symm))
      · intro h; have := hys y hy; rw [h, abs_zero] at this; linarith [hy.1]
      · rw [hys y hy]; linarith [hy.2, Real.pi_pos]
    have hcl1 : IsClosed A1 := (isCompact_Icc.image hηc).isClosed
    have hcl2 : IsClosed A2 := (isCompact_Icc.image hηc).isClosed
    rcases (P ∩ A2).eq_empty_or_nonempty with h2 | h2
    · left
      intro y hy
      have hm : G (w + s * y) ∈ P := mem_image_of_mem _ hy
      refine (hsub hm).resolve_right (fun h => ?_)
      exact (eq_empty_iff_forall_notMem.1 h2 _) ⟨hm, h⟩
    rcases (P ∩ A1).eq_empty_or_nonempty with h1 | h1
    · right
      intro y hy
      have hm : G (w + s * y) ∈ P := mem_image_of_mem _ hy
      refine (hsub hm).resolve_left (fun h => ?_)
      exact (eq_empty_iff_forall_notMem.1 h1 _) ⟨hm, h⟩
    obtain ⟨z, hz, hz1, hz2⟩ := isPreconnected_closed_iff.1 hPc A1 A2 hcl1 hcl2 hsub h1 h2
    exact absurd hz2 (hdis z hz hz1)
  -- the immediate hits select the early side
  have hearly : ∀ y ∈ Ioc 0 x1, G (w + σ * y) ∈ A1 := by
    refine (hside σ hσa).resolve_right (fun h2 => ?_)
    set W : Set ℂ := (fun y => G (w + σ * y)) '' Icc x1 (2 * Real.pi - ε) with hW
    have hWc : IsCompact W := isCompact_Icc.image
      (hGc.comp (by fun_prop : Continuous fun y : ℝ => w + σ * y))
    have htW : e.η t ∉ W := by
      rintro ⟨y, hy, h⟩
      have hy0 : 0 < y := hx10.trans_le hy.1
      have habs : |σ * y| = y := by rw [abs_mul, hσa, one_mul, abs_of_pos hy0]
      refine hGne (σ * y) ?_ ?_ (h.trans hGw.symm)
      · intro h0; rw [h0, abs_zero] at habs; linarith
      · rw [habs]; linarith [hy.2, hε.1]
    obtain ⟨τ, hτ, hτW⟩ := exists_near_notMem hηc hWc htW
    have h0 : 0 < min τ (min (S - t) (δ0 / 2)) :=
      lt_min hτ (lt_min (by linarith) (by linarith))
    obtain ⟨h, hh0, hhlt, hhc⟩ := hhit _ h0
    have h1 : (h : ℝ) < τ := hhlt.trans_le (min_le_left _ _)
    have h3 : (h : ℝ) < S - t :=
      hhlt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have h4 : (h : ℝ) < δ0 / 2 :=
      hhlt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hhd : h ∈ Ioc 0 d := by
      refine ⟨hh0, ?_⟩
      rw [← NNReal.coe_le_coe, hdr]; exact h3.le
    obtain ⟨hxm, hxt⟩ := hx h ⟨hhd, hhc⟩
    have hstep := ((hg S).2.2.2 t htS.le).2.2.2 h (by linarith)
    have hGh : G (w + σ * x h) = e.η (t + h) := by
      have e1 := (hG _ (hcis (w + σ * x h))).1
      have e2 : e.inv t (pt (r.tip h)) = pt (e.η (t + h)) := hstep.2.1
      rw [show r.tip h = cis (w + σ * x h) from hxt] at e2
      exact OnePoint.coe_injective (e1.symm.trans e2)
    have hxx : x h ∈ Ioc 0 x1 := by
      refine ⟨hxm.1, le_of_lt (lt_of_not_ge fun hge => ?_)⟩
      have h5 : x h ≤ 2 * Real.pi - ε := hxm.2.le
      refine hτW (t + h) ?_ ⟨x h, ⟨hge, h5⟩, hGh⟩
      rw [add_sub_cancel_left, abs_of_nonneg h.coe_nonneg]; exact h1
    obtain ⟨v, hv, hve⟩ := h2 _ hxx
    rw [hGh] at hve
    have hpos : (0 : ℝ) < h := by exact_mod_cast hh0
    rcases hv.2.lt_or_eq with hvt | hvt
    · have := hgap v ⟨by linarith [hv.1], by linarith⟩ (t + h)
        ⟨by linarith, by linarith⟩ (by linarith) hve
      linarith [hv.1]
    · rw [hvt] at hve
      have := hSinj ⟨le_rfl, htS.le⟩ ⟨by linarith, by linarith⟩ hve
      linarith
  have hlate : ∀ y ∈ Ioc 0 x1, G (w + (-σ) * y) ∈ A2 := by
    refine (hside (-σ) (by rw [abs_neg, hσa])).resolve_left (fun h1 => ?_)
    refine not_both_sides (η := e.η) (G := G) (p := u) (q := u + δ) (e := u) (w := w) (x := x1)
      hηc hGc hinj1 (by linarith) (Or.inl rfl) hx10 (hGw.trans hηut.symm) ?_ ?_
    · intro a ha b hb h
      have hab : |a - b| < 2 * Real.pi := by
        rw [abs_lt]
        constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
      exact cis_inj_near (hGcis _ _ h) hab
    · intro θ hθ
      rcases lt_trichotomy θ w with h | h | h
      · have hy : w - θ ∈ Ioc 0 x1 := ⟨by linarith, by linarith [hθ.1]⟩
        rcases hσ with hs | hs
        · have := h1 _ hy
          rwa [hs, show w + (-1) * (w - θ) = θ by ring] at this
        · have := hearly _ hy
          rwa [hs, show w + (-1) * (w - θ) = θ by ring] at this
      · rw [h, hGw, ← hηut]
        exact ⟨u, ⟨le_rfl, by linarith⟩, rfl⟩
      · have hy : θ - w ∈ Ioc 0 x1 := ⟨by linarith, by linarith [hθ.2]⟩
        rcases hσ with hs | hs
        · have := hearly _ hy
          rwa [hs, show w + 1 * (θ - w) = θ by ring] at this
        · have := h1 _ hy
          rwa [hs, show w + -(-1) * (θ - w) = θ by ring] at this
  -- the retained point
  set y0 : ℂ := cis (w - σ * x1) with hy0d
  set p : ℂ := G (w - σ * x1) with hpd
  have hx1m : x1 ∈ Ioc 0 x1 := ⟨hx10, le_rfl⟩
  have hpA : p ∈ A2 := by
    have := hlate x1 hx1m
    rwa [show w + (-σ) * x1 = w - σ * x1 by ring] at this
  have hpt : p ≠ e.η t := by
    have habs : |-(σ * x1)| = x1 := by rw [abs_neg, abs_mul, hσa, one_mul, abs_of_pos hx10]
    have h := hGne (-(σ * x1)) (fun h => by rw [h, abs_zero] at habs; linarith)
      (by rw [habs]; linarith [Real.pi_pos])
    rwa [← sub_eq_add_neg, hGw] at h
  obtain ⟨v0, hv0, hv0e⟩ := hpA
  have hv0t : v0 < t := by
    refine hv0.2.lt_of_ne (fun h => hpt ?_)
    rw [← hv0e, h]
  have hv0δ : t - δ1 < v0 := by linarith [hv0.1]
  have hpS : pt p ∈ closure (e.domain S) := by
    have hy0c : y0 ∈ closure (r.dom d) := (hnear x1 ⟨hx10, hx1ε⟩).1
    have hstepd := ((hg S).2.2.2 t htS.le).2.2.2 d (by rw [hdr]; linarith)
    have htd : t + (d : ℝ) = S := by rw [hdr]; ring
    have hdomD : r.dom d ⊆ D := by
      have h := hstepd.1.2.2.2.2.2
      change radialDomain r.W d ⊆ D
      rw [h]
      exact (connectedComponentIn_subset _ _).trans diff_subset
    have htipS := atTip_of_generated hg S
    have hmaps : MapsTo (fun y => e.inv t (pt y)) (r.dom d) (e.domain S) := by
      intro y hy
      obtain ⟨z, hz, hzy⟩ := hstepd.1.2.2.1.surjOn hy
      have h1 := hstepd.2.2 z (subset_closure hz)
      rw [htd] at h1
      have h2 : e.inv S (pt z) = e.inv t (pt y) := by
        rw [h1]
        exact congrArg (fun q => e.inv t (pt q)) hzy
      have h3 : e.inv S (pt z) ∈ unboundedComp (e.trace S) :=
        htipS.1.1.1.2.2.1.mapsTo (mem_image_of_mem pt hz)
      rw [h2] at h3
      exact h3
    have hptc : Continuous pt := OnePoint.continuous_coe
    have hclD : closure (ball (0 : ℂ) 1) = closedBall 0 1 := closure_ball _ one_ne_zero
    have hfcl : MapsTo pt (closedBall (0 : ℂ) 1) (closure disc) := by
      intro z hz
      rw [← hclD] at hz
      exact image_closure_subset_closure_image hptc (mem_image_of_mem pt hz)
    have hy0b : y0 ∈ closedBall (0 : ℂ) 1 := sphere_subset_closedBall (hcis _)
    have hcw : ContinuousWithinAt (fun y => e.inv t (pt y)) (r.dom d) y0 := by
      have h1 : ContinuousOn (fun y => e.inv t (pt y)) (closedBall (0 : ℂ) 1) :=
        htip.1.1.2.comp hptc.continuousOn hfcl
      exact (h1 y0 hy0b).mono (hdomD.trans ball_subset_closedBall)
    have h := hcw.mem_closure hy0c hmaps
    have h2 : e.inv t (pt y0) = pt p := (hG _ (hcis _)).1
    rwa [h2] at h
  -- the early parameter `a` and the compact set
  have hηu0 : e.η u ≠ 0 := fun h => h0C (h ▸ mem_image_of_mem e.η ⟨le_rfl, hut.le⟩)
  have hpu : p ≠ e.η u := hηut ▸ hpt
  set r0 : ℝ := min (dist p (e.η u)) ‖e.η u‖ / 2 with hr0d
  have hr0 : 0 < r0 := by
    have : 0 < min (dist p (e.η u)) ‖e.η u‖ :=
      lt_min (dist_pos.2 hpu) (norm_pos_iff.2 hηu0)
    linarith
  have hr0p : 2 * r0 ≤ dist p (e.η u) := by
    linarith [min_le_left (dist p (e.η u)) ‖e.η u‖]
  have hr00 : 2 * r0 ≤ ‖e.η u‖ := by
    linarith [min_le_right (dist p (e.η u)) ‖e.η u‖]
  obtain ⟨a, hca, hau, haB⟩ : ∃ a, c < a ∧ a < u ∧ ∀ y ∈ Icc a u, dist (e.η y) (e.η u) < r0 := by
    obtain ⟨τ, hτ, hτb⟩ := Metric.continuousAt_iff.1 (hηc.continuousAt (x := u)) r0 hr0
    have h0 : 0 < min τ (u - c) := lt_min hτ (by linarith)
    have h1 := min_le_left τ (u - c)
    have h2 := min_le_right τ (u - c)
    refine ⟨u - min τ (u - c) / 2, by linarith, by linarith, fun y hy => hτb ?_⟩
    rw [Real.dist_eq, abs_sub_lt_iff]
    constructor <;> linarith [hy.1, hy.2]
  set dd : ℝ := (t - δ1 + v0) / 2 with hddd
  set b : ℝ := (v0 + t) / 2 with hbd
  have hdda : t - δ1 < dd := by linarith
  have hddv : dd < v0 := by linarith
  have hvb : v0 < b := by linarith
  have hbt : b < t := by linarith
  have hudd : u < dd := by linarith
  set K : Set ℂ := e.η '' Icc a dd ∪ e.η '' Icc b S with hKd
  have hKc : IsCompact K := (isCompact_Icc.image hηc).union (isCompact_Icc.image hηc)
  have hpK : p ∉ K := by
    have key : ∀ y, y ∈ Icc a dd ∨ y ∈ Icc b S → e.η y ≠ e.η v0 := by
      intro y hy h
      have hcy : c ≤ y := by
        rcases hy with h' | h'
        · linarith [h'.1]
        · linarith [h'.1]
      rcases lt_trichotomy y t with hyt | hyt | hyt
      · have := hinjc ⟨hcy, hyt⟩ ⟨by linarith, hv0t⟩ h
        rcases hy with h' | h'
        · linarith [h'.2]
        · linarith [h'.1]
      · rw [hyt, hv0e] at h
        exact hpt h.symm
      · have hyS : y ≤ S := by
          rcases hy with h' | h'
          · linarith [h'.2]
          · exact h'.2
        exact hno v0 ⟨hv0δ, hv0t.le⟩ y ⟨hyt, hyS⟩ h
    rw [← hv0e]
    rintro (⟨y, hy, h⟩ | ⟨y, hy, h⟩)
    · exact key y (Or.inl hy) h
    · exact key y (Or.inr hy) h
  obtain ⟨ρ, hρ0, hρr, hρK⟩ : ∃ ρ > 0, ρ ≤ r0 ∧ ball p ρ ⊆ Kᶜ := by
    obtain ⟨ρ, hρ, h⟩ := Metric.isOpen_iff.1 hKc.isClosed.isOpen_compl p hpK
    exact ⟨min ρ r0, lt_min hρ hr0, min_le_right _ _,
      (ball_subset_ball (min_le_left _ _)).trans h⟩
  have hpC : p ∈ C := (hG _ (hcis _)).2
  obtain ⟨q1, hq1b, hq1⟩ : ∃ q1 ∈ ball p ρ, pt q1 ∈ e.domain S := by
    obtain ⟨_, ⟨q, hq, rfl⟩, h⟩ := mem_closure_iff.1 hpS (pt '' ball p ρ)
      (OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball)
      (mem_image_of_mem pt (mem_ball_self hρ0))
    exact ⟨q, hq, h⟩
  obtain ⟨q2, hq2b, hq2⟩ : ∃ q2 ∈ ball p ρ, q2 ∈ jordanIn C := by
    have h1 : p ∈ closure (jordanIn C) := by
      have := (JordanSides hC).2.2.2.2.2.2.2.1
      exact frontier_subset_closure (this.symm ▸ hpC)
    obtain ⟨q, hq, h⟩ := Metric.mem_closure_iff.1 h1 ρ hρ0
    exact ⟨q, by rwa [mem_ball, dist_comm], hq⟩
  have hKt : K ⊆ e.trace S := by
    rintro _ (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
    · exact mem_insert_of_mem _ (mem_image_of_mem e.η (show y ≤ S by linarith [hy.2]))
    · exact mem_insert_of_mem _ (mem_image_of_mem e.η hy.2)
  have hq2u : pt q2 ∈ unboundedComp K := by
    have hptc : Continuous pt := OnePoint.continuous_coe
    have h1 : pt q1 ∈ unboundedComp K :=
      connectedComponentIn_mono _ (compl_subset_compl.2 (image_mono hKt)) hq1
    have h2 : IsPreconnected (pt '' ball p ρ) :=
      (convex_ball p ρ).isPreconnected.image _ hptc.continuousOn
    have h3 : pt '' ball p ρ ⊆ (pt '' K)ᶜ := by
      rintro _ ⟨z, hz, rfl⟩ ⟨z', hz', h⟩
      exact hρK hz (OnePoint.coe_injective h ▸ hz')
    have h4 := h2.subset_connectedComponentIn (mem_image_of_mem pt hq1b) h3
      (mem_image_of_mem pt hq2b)
    unfold unboundedComp at h1 ⊢
    rwa [connectedComponentIn_eq h1]
  -- Janiszewski
  set B : Set ℂ := e.η '' Icc a u with hBd
  have hBK : B ⊆ K := by
    rintro _ ⟨y, hy, rfl⟩
    exact Or.inl (mem_image_of_mem e.η ⟨hy.1, by linarith [hy.2]⟩)
  have hBr : B ⊆ closedBall (e.η u) r0 := by
    rintro _ ⟨y, hy, rfl⟩
    exact mem_closedBall.2 (haB y hy).le
  have h0r : (0 : ℂ) ∉ closedBall (e.η u) r0 := by
    rw [mem_closedBall, dist_zero_left, not_le]; linarith
  have hjan : q2 ∈ connectedComponentIn (C ∪ B)ᶜ 0 := by
    refine QuantumZipper.CA.Topo.janiszewski (isCompact_Icc.image hηc)
      (isCompact_Icc.image hηc) ?_ ?_ ?_ ?_ ?_
    · refine Set.Subsingleton.isPreconnected (subsingleton_of_forall_eq (e.η u) ?_)
      rintro _ ⟨⟨v, hv, rfl⟩, ⟨y, hy, h⟩⟩
      rcases hy.2.lt_or_eq with hyu | hyu
      · rcases hv.2.lt_or_eq with hvt | hvt
        · have := hinjc ⟨by linarith [hy.1], by linarith⟩ ⟨by linarith [hv.1], hvt⟩ h
          linarith [hv.1]
        · rw [hvt, ← hηut] at h
          have := hinjc ⟨by linarith [hy.1], by linarith⟩ ⟨hcu.le, hut⟩ h
          linarith
      · rw [← h, hyu]
    · rintro (h | h)
      · exact h0C h
      · exact h0r (hBr h)
    · rintro (h | h)
      · exact ((compl_eq_jordanIn_union_jordanOut C).symm ▸ Or.inl hq2 : q2 ∈ Cᶜ) h
      · exact hρK hq2b (hBK h)
    · exact (isPreconnected_jordanIn hC).subset_connectedComponentIn h0in
        (fun z hz => (compl_eq_jordanIn_union_jordanOut C).symm ▸ Or.inl hz) hq2
    · refine (isPreconnected_compl_closedBall (e.η u) hr0.le).subset_connectedComponentIn h0r
        (compl_subset_compl.2 hBr) ?_
      rw [mem_compl_iff, mem_closedBall, not_le]
      have h1 := dist_triangle p q2 (e.η u)
      have h2 : dist p q2 < ρ := by rw [dist_comm]; exact mem_ball.1 hq2b
      linarith
  have h0K : pt 0 ∈ unboundedComp K := by
    set D0 : Set ℂ := connectedComponentIn (C ∪ B)ᶜ 0 with hD0
    have h0D : (0 : ℂ) ∈ D0 :=
      mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨q2, hjan⟩)
    have hD0c : IsPreconnected D0 := isPreconnected_connectedComponentIn
    have hD0s : D0 ⊆ (C ∪ B)ᶜ := connectedComponentIn_subset _ _
    have hD0in : D0 ⊆ jordanIn C := by
      intro z hz
      have h1 : D0 ⊆ connectedComponentIn Cᶜ 0 := hD0c.subset_connectedComponentIn h0D
        (hD0s.trans (compl_subset_compl.2 subset_union_left))
      refine ⟨fun h => hD0s hz (Or.inl h), ?_⟩
      rw [← connectedComponentIn_eq (h1 hz)]
      exact h0in.2
    have hD0K : D0 ⊆ Kᶜ := by
      intro z hz hzK
      have hfut : ∀ y, t ≤ y → e.η y = z → False := by
        intro y hy h
        exact IGBlueprint.Lib.N28_1NextExterior.future_avoids_old_inside hg hy hC hdom
          (h ▸ hD0in hz)
      have hAB : ∀ y, a ≤ y → y ≤ t → e.η y = z → False := by
        intro y hy1 hy2 h
        rcases le_total y u with h' | h'
        · exact hD0s hz (Or.inr ⟨y, ⟨hy1, h'⟩, h⟩)
        · exact hD0s hz (Or.inl ⟨y, ⟨h', hy2⟩, h⟩)
      rcases hzK with ⟨y, hy, h⟩ | ⟨y, hy, h⟩
      · exact hAB y hy.1 (by linarith [hy.2]) h
      · rcases le_total y t with h' | h'
        · exact hAB y (by linarith [hy.1]) h' h
        · exact hfut y h' h
    have hptc : Continuous pt := OnePoint.continuous_coe
    have h2 : IsPreconnected (pt '' D0) := hD0c.image _ hptc.continuousOn
    have h3 : pt '' D0 ⊆ (pt '' K)ᶜ := by
      rintro _ ⟨z, hz, rfl⟩ ⟨z', hz', h⟩
      exact hD0K hz (OnePoint.coe_injective h ▸ hz')
    have h4 := h2.subset_connectedComponentIn (mem_image_of_mem pt hjan) h3
      (mem_image_of_mem pt h0D)
    unfold unboundedComp at hq2u ⊢
    rwa [connectedComponentIn_eq hq2u]
  have hKcon : IsConnected K := by
    refine IsConnected.union ⟨e.η u, mem_image_of_mem e.η ⟨hau.le, hudd.le⟩, ?_⟩
      ((isConnected_Icc (by linarith)).image _ hηc.continuousOn)
      ((isConnected_Icc (by linarith)).image _ hηc.continuousOn)
    exact hηut ▸ mem_image_of_mem e.η ⟨hbt.le, htS.le⟩
  obtain ⟨O, l, hKO, hOc, hOcpt, hlz, hover⟩ := log_window hKc hKcon h0K
  refine ⟨a, b, dd, S, O, l, ⟨hca, hau⟩, hudd, hddv.trans hvb, hbt, hTS, hSinj, ?_,
    hOc, hOcpt, hlz, hover, ?_⟩
  · rintro y hy ⟨v, hv, h⟩
    have hvt : v ≠ t := by
      intro hvt
      rw [hvt] at h
      have := hSinj ⟨le_rfl, htS.le⟩ ⟨hy.1.le, hy.2⟩ h
      linarith [hy.1]
    have hvu : v ≠ u := by
      intro hvu
      rw [hvu, hηut] at h
      have := hSinj ⟨le_rfl, htS.le⟩ ⟨hy.1.le, hy.2⟩ h
      linarith [hy.1]
    refine ⟨v, ⟨hv.1.lt_of_ne hvu.symm, lt_of_not_ge fun hge => ?_⟩, h⟩
    exact hno v ⟨by linarith, hv.2⟩ y hy h.symm
  · rintro y (hy | hy)
    · exact hKO (Or.inl (mem_image_of_mem e.η hy))
    · exact hKO (Or.inr (mem_image_of_mem e.η hy))

end IGBlueprint.Lib.N28_2
