import IGBlueprint.Lib.PrintedR6Clock
import InteractingSLE.Spec.Supplement.S9BTransfer

/-!
# Two lines from the real axis: a line that stays on one side does not cross

A frame which straightens one line turns it into the real axis near the meeting point. In a chart
in which that line is a proper curve, the two half discs off the axis go to the two sides of the
curve. So a second line whose image stays in one closed side does not switch sides.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.PrintedR6

open IGBlueprint InteractingSLE InteractingSLE.Supp9B
open IGBlueprint.Lib.N5_2 (Regular)

/-- Near a point of a line, in a frame which straightens it, the line is the real axis. -/
theorem arc_box {γ : ℝ≥0 → ℂ} (hγ : IsProperCurve γ) (h0 : (γ 0).im = 0)
    (h : ℂ → ℂ) (F : ℂ ≃ₜ ℂ) (η : ℝ≥0 → ℂ) {t p : ℝ≥0} (hpt : p < t)
    {O : Set ℂ} (hO : IsOpen O) (hOt : η t ∈ O) (hhc : ContinuousOn h O) (hhi : InjOn h O)
    {W : Set ℝ≥0} (hW : W ∈ 𝓝 t) (hηc : ContinuousOn η W) (hηi : InjOn η W)
    (heq : ∀ᶠ u in 𝓝 t, h (η u) = γ (u - p)) (him : ∀ᶠ u in 𝓝 t, (F (η u)).im = 0)
    (hz : F (η t) = 0) :
    ∃ ε > (0 : ℝ), ∀ w : ℂ, ‖F w‖ < ε → w ∈ O ∧ (h w ∈ seedRayClosure γ ↔ (F w).im = 0) := by
  have hS : ∀ᶠ u in 𝓝 t, u ∈ W ∧ h (η u) = γ (u - p) ∧ (F (η u)).im = 0 ∧ η u ∈ O := by
    have h1 : ∀ᶠ u in 𝓝 t, η u ∈ O := (hηc.continuousAt hW).preimage_mem_nhds (hO.mem_nhds hOt)
    filter_upwards [hW, heq, him, h1] with u a b c d using ⟨a, b, c, d⟩
  have hS' : ∀ᶠ x : ℝ in 𝓝 (t : ℝ), x.toNNReal ∈ W ∧ h (η x.toNNReal) = γ (x.toNNReal - p) ∧
      (F (η x.toNNReal)).im = 0 ∧ η x.toNNReal ∈ O := by
    have hc : Tendsto Real.toNNReal (𝓝 (t : ℝ)) (𝓝 t) := by
      have := continuous_real_toNNReal.tendsto (t : ℝ)
      rwa [Real.toNNReal_coe] at this
    exact hc.eventually hS
  obtain ⟨δ₀, hδ₀, hδ₀S⟩ := nhds_basis_closedBall.mem_iff.1 hS'
  have hpt' : (p : ℝ) < t := hpt
  set δ : ℝ := min δ₀ (((t : ℝ) - p) / 2) with hδdef
  have hδ : 0 < δ := lt_min hδ₀ (by linarith)
  have hδp : δ < (t : ℝ) - p := (min_le_right _ _).trans_lt (by linarith)
  have hJ : ∀ x ∈ Icc ((t : ℝ) - δ) (t + δ), x.toNNReal ∈ W ∧
      h (η x.toNNReal) = γ (x.toNNReal - p) ∧ (F (η x.toNNReal)).im = 0 ∧ η x.toNNReal ∈ O := by
    intro x hx
    refine hδ₀S ?_
    rw [Real.closedBall_eq_Icc]
    have : δ ≤ δ₀ := min_le_left _ _
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hx0 : ∀ x ∈ Icc ((t : ℝ) - δ) (t + δ), (0 : ℝ) ≤ x := fun x hx => by
    have : (0 : ℝ) ≤ p := p.2
    linarith [hx.1]
  set g : ℝ → ℝ := fun x => (F (η x.toNNReal)).re with hg
  have hgc : ContinuousOn g (Icc ((t : ℝ) - δ) (t + δ)) := by
    refine Complex.continuous_re.comp_continuousOn (F.continuous.comp_continuousOn ?_)
    exact hηc.comp continuous_real_toNNReal.continuousOn fun x hx => (hJ x hx).1
  have hgi : InjOn g (Icc ((t : ℝ) - δ) (t + δ)) := by
    intro x hx y hy hxy
    have h1 : F (η x.toNNReal) = F (η y.toNNReal) :=
      Complex.ext hxy (by rw [(hJ x hx).2.2.1, (hJ y hy).2.2.1])
    have h2 := hηi (hJ x hx).1 (hJ y hy).1 (F.injective h1)
    have h3 := congrArg NNReal.toReal h2
    rwa [Real.coe_toNNReal _ (hx0 x hx), Real.coe_toNNReal _ (hx0 y hy)] at h3
  have hgt : g t = 0 := by simp [hg, hz]
  have hab : (t : ℝ) - δ ≤ t + δ := by linarith
  have hl : (t : ℝ) - δ ∈ Icc ((t : ℝ) - δ) (t + δ) := ⟨le_rfl, hab⟩
  have hr : (t : ℝ) + δ ∈ Icc ((t : ℝ) - δ) (t + δ) := ⟨hab, le_rfl⟩
  have hm : (t : ℝ) ∈ Icc ((t : ℝ) - δ) (t + δ) := ⟨by linarith, by linarith⟩
  have hcover : ∃ ε₁ > (0 : ℝ), ∀ y, |y| < ε₁ → ∃ x ∈ Icc ((t : ℝ) - δ) (t + δ), g x = y := by
    rcases hgc.strictMonoOn_of_injOn_Icc' hab hgi with hmono | hanti
    · have h1 : g (t - δ) < 0 := hgt ▸ hmono hl hm (by linarith)
      have h2 : 0 < g (t + δ) := hgt ▸ hmono hm hr (by linarith)
      refine ⟨min (-g (t - δ)) (g (t + δ)), lt_min (by linarith) h2, fun y hy => ?_⟩
      have hy' := abs_lt.1 hy
      have a1 := min_le_left (-g (t - δ)) (g (t + δ))
      have a2 := min_le_right (-g (t - δ)) (g (t + δ))
      exact intermediate_value_Icc hab hgc ⟨by linarith [hy'.1], by linarith [hy'.2]⟩
    · have h1 : 0 < g (t - δ) := hgt ▸ hanti hl hm (by linarith)
      have h2 : g (t + δ) < 0 := hgt ▸ hanti hm hr (by linarith)
      refine ⟨min (g (t - δ)) (-g (t + δ)), lt_min h1 (by linarith), fun y hy => ?_⟩
      have hy' := abs_lt.1 hy
      have a1 := min_le_left (g (t - δ)) (-g (t + δ))
      have a2 := min_le_right (g (t - δ)) (-g (t + δ))
      exact intermediate_value_Icc' hab hgc ⟨by linarith [hy'.1], by linarith [hy'.2]⟩
  obtain ⟨ε₁, hε₁, hcov⟩ := hcover
  set ray : Set ℂ := {z | z.re = (γ 0).re ∧ z.im ≤ (γ 0).im} with hray
  set far : Set ℝ≥0 := {v | δ ≤ |(v : ℝ) - ((t : ℝ) - p)|} with hfar
  set R : Set ℂ := γ '' far ∪ ray with hR
  have hRc : IsClosed R := by
    refine (isClosed_image hγ ?_).union ?_
    · exact isClosed_le continuous_const (NNReal.continuous_coe.sub continuous_const).abs
    · exact (isClosed_eq continuous_re continuous_const).inter
        (isClosed_le continuous_im continuous_const)
  have hsub : ((t - p : ℝ≥0) : ℝ) = (t : ℝ) - p := NNReal.coe_sub hpt.le
  have hzR : h (η t) ∉ R := by
    have h1 : h (η t) = γ (t - p) := by
      have := (hJ t hm).2.1
      rwa [Real.toNNReal_coe] at this
    rw [h1]
    rintro (⟨v, hv, hvt⟩ | ⟨hre, hi⟩)
    · have h2 := hγ.2.1 hvt
      have h3 : δ ≤ |(v : ℝ) - ((t : ℝ) - p)| := hv
      rw [h2, hsub, sub_self, abs_zero] at h3
      linarith
    · rw [h0] at hi
      have h2 : γ (t - p) = γ 0 :=
        Complex.ext hre (by rw [h0]; exact le_antisymm hi (hγ.2.2.1 _))
      have h3 := congrArg NNReal.toReal (hγ.2.1 h2)
      rw [hsub, NNReal.coe_zero] at h3
      linarith
  have hopen : IsOpen (F '' (O ∩ h ⁻¹' Rᶜ)) :=
    F.isOpenMap _ (hhc.isOpen_inter_preimage hO hRc.isOpen_compl)
  have h0mem : (0 : ℂ) ∈ F '' (O ∩ h ⁻¹' Rᶜ) := ⟨η t, ⟨hOt, hzR⟩, hz⟩
  obtain ⟨ε₂, hε₂, hball⟩ := Metric.isOpen_iff.1 hopen 0 h0mem
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun w hw => ?_⟩
  have hwball : F w ∈ ball (0 : ℂ) ε₂ := by
    rw [mem_ball_zero_iff]; exact hw.trans_le (min_le_right _ _)
  obtain ⟨w', hw', hFw⟩ := hball hwball
  obtain rfl : w' = w := F.injective hFw
  refine ⟨hw'.1, fun hK => ?_, fun hreal => ?_⟩
  · have hR' : h w' ∉ R := hw'.2
    rcases hK with ⟨v, hv⟩ | hv
    swap
    · exact absurd (Or.inr hv) hR'
    have hvn : |(v : ℝ) - ((t : ℝ) - p)| < δ := by
      by_contra hcon
      exact hR' (Or.inl ⟨v, not_lt.1 hcon, hv⟩)
    have hvn' := abs_lt.1 hvn
    have hx : (v : ℝ) + p ∈ Icc ((t : ℝ) - δ) (t + δ) :=
      ⟨by linarith [hvn'.1], by linarith [hvn'.2]⟩
    have h1 : ((v : ℝ) + p).toNNReal = v + p := by
      rw [← NNReal.coe_add, Real.toNNReal_coe]
    have h2 := (hJ _ hx).2
    rw [h1, add_tsub_cancel_right] at h2
    have h3 : w' = η (v + p) := hhi hw'.1 h2.2.2 (by rw [h2.1, hv])
    rw [h3]; exact h2.2.1
  · have hre : |(F w').re| < ε₁ :=
      (abs_re_le_norm _).trans_lt (hw.trans_le (min_le_left _ _))
    obtain ⟨x, hx, hxg⟩ := hcov _ hre
    have h1 : F (η x.toNNReal) = F w' :=
      Complex.ext hxg (by rw [(hJ x hx).2.2.1, hreal])
    rw [← F.injective h1, (hJ x hx).2.1]
    exact Or.inl (mem_range_self _)

/-- The two half discs off the straightened line go to the two sides of the curve. -/
theorem sides_sign {γ : ℝ≥0 → ℂ} (hγ : IsProperCurve γ) (h0 : (γ 0).im = 0)
    (h : ℂ → ℂ) (F : ℂ ≃ₜ ℂ) {z : ℂ} (hz : F z = 0) {ε : ℝ} (hε : 0 < ε)
    (hc : ∀ w, ‖F w‖ < ε → ContinuousAt h w)
    (hK : ∀ w, ‖F w‖ < ε → (h w ∈ seedRayClosure γ ↔ (F w).im = 0))
    (hopen : 𝓝 (h z) ≤ map h (𝓝 z)) :
    ∃ sg : ℝ, sg ≠ 0 ∧ ∀ᶠ w in 𝓝 z, (h w ∈ closedLeftSide γ → 0 ≤ sg * (F w).im) ∧
      (h w ∈ closedRightSide γ → sg * (F w).im ≤ 0) := by
  have hdisj := disjoint_leftSide_rightSide hγ h0
  set U : ℝ → Set ℂ := fun s => F.symm '' (ball (0 : ℂ) ε ∩ {w | 0 < s * w.im}) with hU
  have hmemU : ∀ s w, w ∈ U s ↔ ‖F w‖ < ε ∧ 0 < s * (F w).im := by
    intro s w
    constructor
    · rintro ⟨v, ⟨hv1, hv2⟩, rfl⟩
      rw [F.apply_symm_apply]
      exact ⟨mem_ball_zero_iff.1 hv1, hv2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨F w, ⟨mem_ball_zero_iff.2 h1, h2⟩, F.symm_apply_apply w⟩
  have hside : ∀ s : ℝ, s ≠ 0 → h '' U s ⊆ leftSide γ ∨ h '' U s ⊆ rightSide γ := by
    intro s hs
    have hpre : IsPreconnected (U s) := by
      refine IsPreconnected.image ?_ _ F.symm.continuous.continuousOn
      refine ((convex_ball _ _).inter ?_).isPreconnected
      exact convex_halfSpace_gt (s • imLm).isLinear 0
    have himg : IsPreconnected (h '' U s) :=
      hpre.image _ fun w hw => (hc w ((hmemU s w).1 hw).1).continuousWithinAt
    have hsub : h '' U s ⊆ (seedRayClosure γ)ᶜ := by
      rintro _ ⟨w, hw, rfl⟩ hcon
      obtain ⟨h1, h2⟩ := (hmemU s w).1 hw
      rw [(hK w h1).1 hcon, mul_zero] at h2
      exact lt_irrefl _ h2
    by_cases hmeet : (h '' U s ∩ leftSide γ).Nonempty
    · left
      obtain ⟨x, hx, hxl⟩ := hmeet
      have h1 := himg.subset_connectedComponentIn hx hsub
      rwa [← connectedComponentIn_eq (show x ∈ connectedComponentIn (seedRayClosure γ)ᶜ
        (γ 0 - 1 - I) from hxl)] at h1
    · right
      intro x hx
      have h1 : x ∈ leftSide γ ∪ rightSide γ := compl_seedRayClosure_eq hγ h0 ▸ hsub hx
      exact h1.resolve_left fun h2 => hmeet ⟨x, hx, h2⟩
  have hFz : ‖F z‖ < ε := by rw [hz, norm_zero]; exact hε
  have hzK : h z ∈ seedRayClosure γ := (hK z hFz).2 (by rw [hz, zero_im])
  have himage : h '' (F.symm '' ball (0 : ℂ) ε) ∈ 𝓝 (h z) := by
    refine hopen (mem_map.2 (mem_of_superset ?_ (subset_preimage_image _ _)))
    have h1 : F ⁻¹' ball (0 : ℂ) ε ∈ 𝓝 z :=
      F.continuous.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (by rwa [mem_ball_zero_iff]))
    exact mem_of_superset h1 fun w hw => ⟨F w, hw, F.symm_apply_apply w⟩
  have hhit : ∀ S : Set ℂ, h z ∈ closure S → Disjoint S (seedRayClosure γ) →
      ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ (h '' U s ∩ S).Nonempty := by
    intro S hS hSK
    obtain ⟨x, hx, hxS⟩ := mem_closure_iff_nhds.1 hS _ himage
    obtain ⟨w, ⟨v, hv, rfl⟩, rfl⟩ := hx
    set w := F.symm v
    have hFw : ‖F w‖ < ε := by
      rw [F.apply_symm_apply]; exact mem_ball_zero_iff.1 hv
    have hne : (F w).im ≠ 0 := fun hcon =>
      Set.disjoint_left.1 hSK hxS ((hK w hFw).2 hcon)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨-1, Or.inr rfl, _, ⟨w, (hmemU _ _).2 ⟨hFw, by linarith⟩, rfl⟩, hxS⟩
    · exact ⟨1, Or.inl rfl, _, ⟨w, (hmemU _ _).2 ⟨hFw, by linarith⟩, rfl⟩, hxS⟩
  have hLK : Disjoint (leftSide γ) (seedRayClosure γ) :=
    Set.disjoint_left.2 fun x hx => connectedComponentIn_subset _ _ hx
  have hRK : Disjoint (rightSide γ) (seedRayClosure γ) :=
    Set.disjoint_left.2 fun x hx => connectedComponentIn_subset _ _ hx
  obtain ⟨sL, hsL, xL, hxL, hxL'⟩ := hhit _ (seedRayClosure_subset_closure_leftSide hγ h0 hzK) hLK
  obtain ⟨sR, hsR, xR, hxR, hxR'⟩ := hhit _ (seedRayClosure_subset_closure_rightSide hγ h0 hzK) hRK
  have hne0 : ∀ s : ℝ, (s = 1 ∨ s = -1) → s ≠ 0 := by
    rintro s (rfl | rfl) <;> norm_num
  have hLin : h '' U sL ⊆ leftSide γ := (hside sL (hne0 _ hsL)).resolve_right fun hcon =>
    Set.disjoint_left.1 hdisj hxL' (hcon hxL)
  have hRin : h '' U sR ⊆ rightSide γ := (hside sR (hne0 _ hsR)).resolve_left fun hcon =>
    Set.disjoint_left.1 hdisj (hcon hxR) hxR'
  have hsne : sL ≠ sR := by
    intro hcon
    rw [hcon] at hLin
    exact Set.disjoint_left.1 hdisj (hLin hxR) hxR'
  have hsR' : sR = -sL := by
    rcases hsL with rfl | rfl <;> rcases hsR with rfl | rfl <;> first | (exact absurd rfl hsne) | norm_num
  refine ⟨sL, hne0 _ hsL, ?_⟩
  have h1 : F ⁻¹' ball (0 : ℂ) ε ∈ 𝓝 z :=
    F.continuous.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (by rwa [mem_ball_zero_iff]))
  filter_upwards [h1] with w hw
  have hFw : ‖F w‖ < ε := mem_ball_zero_iff.1 hw
  constructor
  · intro hcl
    by_contra hcon
    have h2 : w ∈ U sR := (hmemU _ _).2 ⟨hFw, by rw [hsR', neg_mul]; linarith [not_le.1 hcon]⟩
    have h3 : h w ∈ rightSide γ := hRin ⟨w, h2, rfl⟩
    rw [closedLeftSide_eq] at hcl
    rcases hcl with hcl | hcl
    · exact Set.disjoint_left.1 hdisj hcl h3
    · exact Set.disjoint_left.1 hRK h3 hcl
  · intro hcl
    by_contra hcon
    have h2 : w ∈ U sL := (hmemU _ _).2 ⟨hFw, not_le.1 hcon⟩
    have h3 : h w ∈ leftSide γ := hLin ⟨w, h2, rfl⟩
    rcases hcl with hcl | hcl
    · exact Set.disjoint_left.1 hdisj h3 hcl
    · exact Set.disjoint_left.1 hLK h3 hcl

/-- A passage which stays on one side of the straightened line does not switch. -/
theorem not_switched_of_sign (f : Flattening) (e : Side) (b : Passage) {r₀ sg : ℝ} (hsg : sg ≠ 0)
    (h : ∀ᶠ r in 𝓝 r₀, 0 ≤ sg * (f.F (b.pos r)).im) : ¬ f.switched e b r₀ := by
  rintro ⟨h1, h2⟩
  obtain ⟨r, hr, hr'⟩ := (h1.and_eventually (h.filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨q, hq, hq'⟩ := (h2.and_eventually (h.filter_mono nhdsWithin_le_nhds)).exists
  have hes : e.sign * e.sign = 1 := by cases e <;> norm_num [Side.sign]
  have heo : e.opp.sign = -e.sign := by cases e <;> norm_num [Side.sign, Side.opp]
  unfold Flattening.height at hr hq
  rw [heo, neg_neg] at hq
  have h3 : sg * sg * (e.sign * e.sign) * ((f.F (b.pos r)).im * (f.F (b.pos q)).im) < 0 := by
    have : (f.F (b.pos r)).im * (f.F (b.pos q)).im < 0 := by
      have h4 : 0 < (-e.sign * (f.F (b.pos r)).im) * (e.sign * (f.F (b.pos q)).im) :=
        mul_pos hr hq
      have h5 : (-e.sign * (f.F (b.pos r)).im) * (e.sign * (f.F (b.pos q)).im)
          = -((e.sign * e.sign) * ((f.F (b.pos r)).im * (f.F (b.pos q)).im)) := by ring
      rw [h5, hes, one_mul] at h4
      linarith
    rw [hes, mul_one]
    exact mul_neg_of_pos_of_neg (mul_self_pos.2 hsg) this
  have h6 := mul_nonneg hr' hq'
  rw [hes, mul_one] at h3
  nlinarith

/-- Passage times near the time of a flow time before the lifetime come from nearby flow times. -/
theorem Clocked.eventually_flow {a : Passage} {η : ℝ≥0 → ℂ} {ζ : ℝ≥0∞} (C : Clocked a η ζ)
    (hi : InjOn η {t : ℝ≥0 | (t : ℝ≥0∞) ≤ ζ}) {b : ℝ≥0} (hb : (b : ℝ≥0∞) < ζ) (hb0 : 0 < b)
    {P : ℝ≥0 → Prop} (h : ∀ᶠ u in 𝓝 b, P u) : ∀ᶠ r in 𝓝 (C.σ b), ∃ u, C.σ u = r ∧ P u := by
  have hfib : ∀ u, C.σ u = C.σ b → u = b := by
    intro u hu
    have h1 : η (clip ζ u) = η b := by
      rw [← C.pos, hu, C.pos, clip_of_le hb.le]
    have h2 : clip ζ u = b := hi (clip_le_life _ _) hb.le h1
    have h3 := coe_clip ζ u
    rw [h2] at h3
    rcases min_choice ζ (u : ℝ≥0∞) with hm | hm
    · rw [hm] at h3; exact absurd h3 hb.ne
    · rw [hm] at h3; exact (ENNReal.coe_inj.1 h3).symm
  obtain ⟨u₁, u₂, ⟨h1, h2⟩, hsub⟩ := (mem_nhds_iff_exists_Ioo_subset' ⟨0, hb0⟩
    (exists_gt b)).1 h
  obtain ⟨v₁, hv₁, hv₁b⟩ := exists_between h1
  obtain ⟨v₂, hv₂b, hv₂⟩ := exists_between h2
  have hl : C.σ v₁ < C.σ b := lt_of_le_of_ne (C.mono hv₁b.le) fun hc => hv₁b.ne (hfib _ hc)
  have hr : C.σ b < C.σ v₂ := lt_of_le_of_ne (C.mono hv₂b.le) fun hc => hv₂b.ne' (hfib _ hc.symm)
  filter_upwards [Ioo_mem_nhds hl hr] with r hr'
  obtain ⟨u, hu, hur⟩ := intermediate_value_Ioo (hv₁b.trans hv₂b).le C.cont.continuousOn hr'
  exact ⟨u, hur, hsub ⟨hv₁.trans hu.1, hu.2.trans hv₂⟩⟩

/-- A second line whose chart image stays in one closed side of the first does not cross it. -/
theorem not_crossesAt_of_side {A B : Passage} {η₁ η₂ : ℝ≥0 → ℂ} {ζ₁ ζ₂ : ℝ≥0∞}
    (C₁ : Clocked A η₁ ζ₁) (C₂ : Clocked B η₂ ζ₂) (hr₁ : Regular η₁ ζ₁)
    (hi₁ : InjOn η₁ {t : ℝ≥0 | (t : ℝ≥0∞) ≤ ζ₁}) (hi₂ : InjOn η₂ {t : ℝ≥0 | (t : ℝ≥0∞) ≤ ζ₂})
    {a b : ℝ≥0} {γ : ℝ≥0 → ℂ} (hγ : IsProperCurve γ) (h0 : (γ 0).im = 0) (h : ℂ → ℂ)
    {O : Set ℂ} (hO : IsOpen O) (hmem : η₁ a ∈ O) (hhc : ContinuousOn h O) (hhi : InjOn h O)
    (hopen : 𝓝 (h (η₁ a)) ≤ map h (𝓝 (η₁ a)))
    {p : ℝ≥0} (hpa : p < a) (heq : ∀ᶠ u in 𝓝 a, h (η₁ u) = γ (u - p))
    (hside : (∀ᶠ u in 𝓝 b, h (η₂ u) ∈ closedLeftSide γ) ∨
      (∀ᶠ u in 𝓝 b, h (η₂ u) ∈ closedRightSide γ))
    (e : Side) : ¬ A.crossesAt B (C₁.σ a) (C₂.σ b) e := by
  rintro ⟨⟨hA, hB, hpos⟩, f, ⟨-, hf0, N, hN, -, hfim⟩, hsw⟩
  have ha : (a : ℝ≥0∞) < ζ₁ := (C₁.of_localArc hA).2 a rfl
  have hb : (b : ℝ≥0∞) < ζ₂ := (C₂.of_localArc hB).2 b rfl
  have hb0 : 0 < b := by
    refine pos_iff_ne_zero.2 fun hc => ?_
    have h1 := (C₂.of_localArc hB).1.1
    rw [hc, C₂.zero] at h1
    exact lt_irrefl _ h1
  have hAa : A.pos (C₁.σ a) = η₁ a := by rw [C₁.pos, clip_of_le ha.le]
  have hBb : B.pos (C₂.σ b) = η₂ b := by rw [C₂.pos, clip_of_le hb.le]
  have hW : {u : ℝ≥0 | (u : ℝ≥0∞) < ζ₁} ∈ 𝓝 a :=
    (isOpen_lt ENNReal.continuous_coe continuous_const).mem_nhds ha
  have him : ∀ᶠ u in 𝓝 a, (f.F (η₁ u)).im = 0 := by
    filter_upwards [C₁.cont.continuousAt.preimage_mem_nhds hN, hW] with u hu huζ
    have := hfim _ hu
    rwa [C₁.pos, clip_of_le (le_of_lt huζ)] at this
  rw [hAa] at hf0
  obtain ⟨ε, hε, hbox⟩ := arc_box hγ h0 h f.F η₁ hpa hO hmem hhc hhi hW
    (hr₁.1.mono fun u hu => le_of_lt (show (u : ℝ≥0∞) < ζ₁ from hu))
    (hi₁.mono fun u hu => le_of_lt (show (u : ℝ≥0∞) < ζ₁ from hu)) heq him hf0
  obtain ⟨sg, hsg, hsign⟩ := sides_sign hγ h0 h f.F hf0 hε
    (fun w hw => hhc.continuousAt (hO.mem_nhds (hbox w hw).1)) (fun w hw => (hbox w hw).2) hopen
  have hz : η₂ b = η₁ a := by rw [← hBb, ← hpos, hAa]
  have hη₂ : ContinuousAt η₂ b → Tendsto η₂ (𝓝 b) (𝓝 (η₁ a)) := fun hc => hz ▸ hc
  have hW₂ : {u : ℝ≥0 | (u : ℝ≥0∞) < ζ₂} ∈ 𝓝 b :=
    (isOpen_lt ENNReal.continuous_coe continuous_const).mem_nhds hb
  have hBc : ContinuousAt η₂ b := by
    have h1 : ∀ᶠ u in 𝓝 b, B.pos (C₂.σ u) = η₂ u := by
      filter_upwards [hW₂] with u hu
      rw [C₂.pos, clip_of_le (le_of_lt hu)]
    exact ((C₂.continuousAt_pos (C₂.of_localArc hB).1).comp
      (C₂.cont.continuousAt (x := b))).congr h1
  rcases hside with hside | hside
  · have h1 : ∀ᶠ u in 𝓝 b, B.pos (C₂.σ u) = η₂ u ∧ 0 ≤ sg * (f.F (η₂ u)).im := by
      filter_upwards [hW₂, hside, (hη₂ hBc).eventually hsign] with u hu h2 h3
      exact ⟨by rw [C₂.pos, clip_of_le (le_of_lt hu)], h3.1 h2⟩
    refine not_switched_of_sign f e B hsg ?_ hsw
    filter_upwards [C₂.eventually_flow hi₂ hb hb0 h1] with r ⟨u, hu, h2, h3⟩
    rw [← hu, h2]; exact h3
  · have h1 : ∀ᶠ u in 𝓝 b, B.pos (C₂.σ u) = η₂ u ∧ 0 ≤ -sg * (f.F (η₂ u)).im := by
      filter_upwards [hW₂, hside, (hη₂ hBc).eventually hsign] with u hu h2 h3
      exact ⟨by rw [C₂.pos, clip_of_le (le_of_lt hu)], by linarith [h3.2 h2]⟩
    refine not_switched_of_sign f e B (neg_ne_zero.2 hsg) ?_ hsw
    filter_upwards [C₂.eventually_flow hi₂ hb hb0 h1] with r ⟨u, hu, h2, h3⟩
    rw [← hu, h2]; exact h3

/-- Two lines ordered in a chart do not cross at a point of the chart, in either order. -/
theorem no_cross_of_lines {R L : Passage} {ηR ηL : ℝ≥0 → ℂ} {ζR ζL : ℝ≥0∞}
    (CR : Clocked R ηR ζR) (CL : Clocked L ηL ζL) (hrR : Regular ηR ζR) (hrL : Regular ηL ζL)
    (hiR : InjOn ηR {t : ℝ≥0 | (t : ℝ≥0∞) ≤ ζR}) (hiL : InjOn ηL {t : ℝ≥0 | (t : ℝ≥0∞) ≤ ζL})
    {a b : ℝ≥0} (h : ℂ → ℂ) {O : Set ℂ} (hO : IsOpen O) (hhc : ContinuousOn h O)
    (hhi : InjOn h O) (hmem : ηR a ∈ O) (hmeet : ηL b = ηR a)
    (hopen : 𝓝 (h (ηR a)) ≤ map h (𝓝 (ηR a)))
    {γR γL : ℝ≥0 → ℂ} (hγR : IsProperCurve γR) (hγL : IsProperCurve γL) (h0R : (γR 0).im = 0)
    (h0L : (γL 0).im = 0) (hseed : (γL 0).re ≤ (γR 0).re) (hord : range γL ⊆ closedLeftSide γR)
    {p q : ℝ≥0} (hpa : p < a) (hqb : q < b) (heqR : ∀ᶠ u in 𝓝 a, h (ηR u) = γR (u - p))
    (heqL : ∀ᶠ u in 𝓝 b, h (ηL u) = γL (u - q)) :
    (∀ e, ¬ R.crossesAt L (CR.σ a) (CL.σ b) e) ∧ (∀ e, ¬ L.crossesAt R (CL.σ b) (CR.σ a) e) := by
  refine ⟨fun e => ?_, fun e => ?_⟩
  · refine not_crossesAt_of_side CR CL hrR hiR hiL hγR h0R h hO hmem hhc hhi hopen hpa heqR
      (Or.inl ?_) e
    filter_upwards [heqL] with u hu
    rw [hu]; exact hord (mem_range_self _)
  · refine not_crossesAt_of_side CL CR hrL hiL hiR hγL h0L h hO (hmeet ▸ hmem) hhc hhi
      (hmeet ▸ hopen) hqb heqL (Or.inr ?_) e
    filter_upwards [heqR] with u hu
    rw [hu]
    exact range_subset_closedRightSide hγR hγL h0R h0L hseed hord (mem_range_self _)

end IGBlueprint.Lib.PrintedR6
