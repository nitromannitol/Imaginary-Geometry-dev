import IGBlueprint.Lib.KoebeReciprocal
import IGBlueprint.Lib.N8_2Jordan
import IGBlueprint.Lib.N28_1_NextExterior
import IGBlueprint.Lib.SphereTopology
import QuantumZipper.Proofs.Complex.BasicsUnivalent

/-! Node 28.2, access: the exterior chart of a Jordan loop is
injective on the closed disk and maps the circle onto the inverted
loop. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex Function
open LQGMetric.JordanMap InteractingSLE.WangWu

namespace IGBlueprint.Lib.N28_2
open IGBlueprint IGBlueprint.Lib.N74_1Ray IGBlueprint.Lib.SphereTopology

/-- The inverse of a univalent function on the unit disk is holomorphic. -/
theorem differentiableOn_invFunOn_ball {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball 0 1))
    (hi : InjOn g (ball 0 1)) :
    DifferentiableOn ℂ (invFunOn g (ball 0 1)) (g '' ball 0 1) := by
  rintro w ⟨z0, hz0, rfl⟩
  have han : AnalyticAt ℂ g z0 := hg.analyticAt (isOpen_ball.mem_nhds hz0)
  have hs : HasStrictDerivAt g (deriv g z0) z0 := han.hasStrictDerivAt
  have hne : deriv g z0 ≠ 0 := QuantumZipper.CA.deriv_ne_zero_of_injOn isOpen_ball hg hi hz0
  set loc := hs.localInverse g (deriv g z0) z0 hne with hloc
  have h1 : ∀ᶠ y in 𝓝 (g z0), g (loc y) = y :=
    (hs.hasStrictFDerivAt_equiv hne).eventually_right_inverse
  have h2 : Tendsto loc (𝓝 (g z0)) (𝓝 z0) :=
    (hs.hasStrictFDerivAt_equiv hne).localInverse_tendsto
  have h3 : invFunOn g (ball 0 1) =ᶠ[𝓝 (g z0)] loc := by
    filter_upwards [h1, h2.eventually (isOpen_ball.mem_nhds hz0)] with y hy hm
    have hex : ∃ a ∈ ball (0 : ℂ) 1, g a = y := ⟨_, hm, hy⟩
    exact hi (invFunOn_mem hex) hm ((invFunOn_eq hex).trans hy.symm)
  exact ((hs.to_localInverse hne).hasDerivAt.differentiableAt.congr_of_eventuallyEq
    h3).differentiableWithinAt

/-- Two univalent maps of the disk onto the same domain fixing zero differ
by a rotation. -/
theorem eq_rotation_of_same_image {g p : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball 0 1))
    (hp : DifferentiableOn ℂ p (ball 0 1)) (hgi : InjOn g (ball 0 1))
    (hpi : InjOn p (ball 0 1)) (hg0 : g 0 = 0) (hp0 : p 0 = 0)
    (him : g '' ball 0 1 = p '' ball 0 1) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ z ∈ ball (0 : ℂ) 1, g z = p (c * z) := by
  have h00 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  set h : ℂ → ℂ := invFunOn p (ball 0 1) ∘ g with hh
  set k : ℂ → ℂ := invFunOn g (ball 0 1) ∘ p with hk
  have hex1 : ∀ z ∈ ball (0 : ℂ) 1, ∃ a ∈ ball (0 : ℂ) 1, p a = g z := by
    intro z hz
    have : g z ∈ p '' ball 0 1 := him ▸ mem_image_of_mem g hz
    exact this
  have hex2 : ∀ z ∈ ball (0 : ℂ) 1, ∃ a ∈ ball (0 : ℂ) 1, g a = p z := by
    intro z hz
    have : p z ∈ g '' ball 0 1 := him.symm ▸ mem_image_of_mem p hz
    exact this
  have hmap : MapsTo h (ball 0 1) (ball 0 1) := fun z hz => invFunOn_mem (hex1 z hz)
  have hkmap : MapsTo k (ball 0 1) (ball 0 1) := fun z hz => invFunOn_mem (hex2 z hz)
  have hph : ∀ z ∈ ball (0 : ℂ) 1, p (h z) = g z := fun z hz => invFunOn_eq (hex1 z hz)
  have hgk : ∀ z ∈ ball (0 : ℂ) 1, g (k z) = p z := fun z hz => invFunOn_eq (hex2 z hz)
  have hhd : DifferentiableOn ℂ h (ball 0 1) :=
    (differentiableOn_invFunOn_ball hp hpi).comp hg
      (fun z hz => him ▸ mem_image_of_mem g hz)
  have hkd : DifferentiableOn ℂ k (ball 0 1) :=
    (differentiableOn_invFunOn_ball hg hgi).comp hp
      (fun z hz => him.symm ▸ mem_image_of_mem p hz)
  have hh0 : h 0 = 0 := by
    apply hpi (hmap h00) h00
    rw [hph 0 h00, hg0, hp0]
  have hk0 : k 0 = 0 := by
    apply hgi (hkmap h00) h00
    rw [hgk 0 h00, hg0, hp0]
  have hkh : ∀ z ∈ ball (0 : ℂ) 1, k (h z) = z := by
    intro z hz
    apply hgi (hkmap (hmap hz)) hz
    rw [hgk _ (hmap hz), hph z hz]
  have hle : ∀ z ∈ ball (0 : ℂ) 1, ‖h z‖ ≤ ‖z‖ := fun z hz =>
    Complex.norm_le_norm_of_mapsTo_ball hhd
      (hmap.mono_right ball_subset_closedBall) hh0 (by simpa using hz)
  have hge : ∀ z ∈ ball (0 : ℂ) 1, ‖z‖ ≤ ‖h z‖ := by
    intro z hz
    have := Complex.norm_le_norm_of_mapsTo_ball hkd
      (hkmap.mono_right ball_subset_closedBall) hk0 (z := h z) (by simpa using hmap hz)
    rwa [hkh z hz] at this
  have heq : ∀ z ∈ ball (0 : ℂ) 1, ‖h z‖ = ‖z‖ := fun z hz =>
    le_antisymm (hle z hz) (hge z hz)
  set z1 : ℂ := 1 / 2 with hz1
  have hz1m : z1 ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, hz1]; norm_num
  have hz10 : z1 ≠ 0 := by rw [hz1]; norm_num
  have hslope : ‖dslope h 0 z1‖ = 1 / 1 := by
    rw [dslope_of_ne _ hz10, slope_def_field, hh0, sub_zero, sub_zero, norm_div,
      heq z1 hz1m, div_self (norm_ne_zero_iff.2 hz10), div_one]
  have hEq := Complex.affine_of_mapsTo_ball_of_norm_dslope_eq_div
    (f := h) (c := 0) (R₁ := 1) (R₂ := 1) hhd
    (hh0.symm ▸ hmap.mono_right ball_subset_closedBall) hz1m hslope
  refine ⟨dslope h 0 z1, by simpa using hslope, fun z hz => ?_⟩
  have := hEq hz
  simp only [hh0, sub_zero, zero_add, smul_eq_mul] at this
  rw [← hph z hz, this, mul_comm]

/-- The exterior chart of a Jordan loop around zero, read in the
inverted coordinate, is injective on the closed disk and maps the circle
onto the inverted loop. -/
theorem jordan_recip {C K : Set ℂ} (hC : IsJordanCurve C) (h0C : (0 : ℂ) ∉ C)
    (h0 : (0 : ℂ) ∈ jordanIn C) (hK : (0 : ℂ) ∈ K) {s : ℝ} {f : SphereMap}
    (hf : reciprocalDisk K s f) (hU : unboundedComp K = unboundedComp C) :
    ContinuousOn (recip f) (closedBall 0 1) ∧ InjOn (recip f) (closedBall 0 1) ∧
      recip f '' sphere 0 1 = Inv.inv '' C ∧
      ∀ z ∈ closedBall (0 : ℂ) 1, f (pt z) ≠ pt 0 ∧ value (invert (f (pt z))) = recip f z := by
  have hclD : closure (ball (0 : ℂ) 1) = closedBall 0 1 := closure_ball _ one_ne_zero
  have hptc : Continuous pt := OnePoint.continuous_coe
  have hfcl : ∀ z ∈ closedBall (0 : ℂ) 1, pt z ∈ closure disc := by
    intro z hz
    rw [← hclD] at hz
    exact image_closure_subset_closure_image hptc (mem_image_of_mem pt hz)
  have hfc : ContinuousOn f (closure disc) := hf.1.2
  have hmaps : MapsTo f disc (unboundedComp K) := hf.1.1.2.2.1.mapsTo
  have hJin : IsOpen (pt '' jordanIn C) :=
    OnePoint.isOpenEmbedding_coe.isOpenMap _ (isOpen_jordanIn hC)
  have hdisj : Disjoint (unboundedComp C) (pt '' jordanIn C) :=
    (N28_1NextExterior.exterior_avoids_inside_closure hC).mono_right
      (image_mono subset_closure)
  have hne0 : ∀ z ∈ closedBall (0 : ℂ) 1, f (pt z) ≠ pt 0 := by
    intro z hz he
    have h1 : f (pt z) ∈ closure (unboundedComp K) :=
      ((hfc (pt z) (hfcl z hz)).mono subset_closure).mem_closure (hfcl z hz) hmaps
    rw [hU, he] at h1
    have h2 := hdisj.closure_left hJin
    exact Set.disjoint_left.1 h2 h1 (mem_image_of_mem pt h0)
  have hval : ∀ z : ℂ, value (invert (f (pt z))) = recip f z := fun z => rfl
  have hcont : ContinuousOn (recip f) (closedBall 0 1) := by
    intro z hz
    have h1 : ContinuousWithinAt (fun w => invert (f (pt w))) (closedBall 0 1) z :=
      continuous_invert.continuousAt.comp_continuousWithinAt
        ((hfc (pt z) (hfcl z hz)).comp hptc.continuousWithinAt
          (fun w hw => hfcl w hw))
    have h2 : invert (f (pt z)) ≠ pole := by
      intro he
      apply hne0 z hz
      have := congrArg invert he
      rwa [invert_invert, invert_pole] at this
    have h3 : ContinuousAt value (invert (f (pt z))) := by
      rcases OnePoint.ne_infty_iff_exists.1 h2 with ⟨y, hy⟩
      rw [← hy]
      exact OnePoint.continuousAt_coe.2 continuousAt_id
    have h4 : ContinuousWithinAt (fun w => value (invert (f (pt w)))) (closedBall 0 1) z :=
      h3.comp_continuousWithinAt
        (f := fun w => invert (f (pt w))) h1
    exact h4
  have hg := differentiableOn_recip hf hK
  have hgi := injOn_recip hf hK
  have hg0 := recip_zero hf
  change DifferentiableOn ℂ (recip f) (ball 0 1) at hg
  change InjOn (recip f) (ball 0 1) at hgi
  set V : Set ℂ := recip f '' ball 0 1 with hV
  have hfr_mem : ∀ z : ℂ, z ∈ V ↔ z = 0 ∨ pt z⁻¹ ∈ unboundedComp C := by
    intro z
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hm : f (pt y) ∈ unboundedComp C := hU ▸ hmaps (mem_image_of_mem pt hy)
      rcases eq_or_ne (f (pt y)) pole with h1 | h1
      · left
        rw [← hval, h1, invert_pole]; rfl
      · right
        obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 h1
        have hw0 : w ≠ 0 := by
          rintro rfl
          exact hne0 y (ball_subset_closedBall hy) hw.symm
        have : recip f y = w⁻¹ := by
          rw [← hval, ← hw]
          change value (invert (pt w)) = w⁻¹
          rw [invert_pt_of_ne hw0]; rfl
        rw [this, inv_inv]
        exact (show pt w = f (pt y) from hw) ▸ hm
    · rintro (rfl | hz)
      · exact ⟨0, mem_ball_self one_pos, hg0⟩
      · rw [← hU] at hz
        obtain ⟨x, ⟨y, hy, rfl⟩, hx⟩ := hf.1.1.2.2.1.surjOn hz
        refine ⟨y, hy, ?_⟩
        rw [← hval, hx]
        rcases eq_or_ne z 0 with rfl | hz0
        · rw [inv_zero, invert_pt_zero]; rfl
        · rw [invert_pt_of_ne (inv_ne_zero hz0), inv_inv]; rfl
  have hV0 : (0 : ℂ) ∈ V := (hfr_mem 0).2 (Or.inl rfl)
  have hVo : IsOpen V := by
    have han : AnalyticOnNhd ℂ (recip f) (ball 0 1) := hg.analyticOnNhd isOpen_ball
    rcases han.is_constant_or_isOpen (convex_ball (0 : ℂ) 1).isPreconnected with ⟨w, hw⟩ | ho
    · have h1 : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff]; norm_num
      have h2 := hgi h1 (mem_ball_self one_pos) ((hw _ h1).trans (hw 0 (mem_ball_self one_pos)).symm)
      norm_num at h2
    · exact ho _ Subset.rfl isOpen_ball
  have hVc : IsPreconnected V :=
    (convex_ball (0 : ℂ) 1).isPreconnected.image _ (hcont.mono ball_subset_closedBall)
  have hCcpt : IsCompact C := isCompact_of_isJordanCurve' hC
  have hVb : Bornology.IsBounded V := by
    obtain ⟨r, hr, hrs⟩ := Metric.isOpen_iff.1 (isOpen_jordanIn hC) 0 h0
    refine (isBounded_closedBall (x := (0 : ℂ)) (r := r⁻¹)).subset (fun z hz => ?_)
    rw [mem_closedBall_zero_iff]
    rcases (hfr_mem z).1 hz with rfl | hz
    · rw [norm_zero]; positivity
    by_contra hc
    rw [not_le] at hc
    have hzpos : 0 < ‖z‖ := (inv_pos.2 hr).trans hc
    have h1 : z⁻¹ ∈ ball (0 : ℂ) r := by
      rw [mem_ball_zero_iff, norm_inv]
      exact (inv_lt_comm₀ hr hzpos).1 hc
    exact Set.disjoint_left.1 hdisj hz (mem_image_of_mem pt (hrs h1))
  have hCne : ∀ c ∈ C, c ≠ 0 := fun c hc h => h0C (h ▸ hc)
  set J : Set ℂ := Inv.inv '' C with hJ
  have hJj : IsJordanCurve J := by
    obtain ⟨γ, hγc, hγi, hγ⟩ := hC
    have hne : ∀ t ∈ sphere (0 : ℂ) 1, γ t ≠ 0 := fun t ht =>
      hCne _ (hγ ▸ mem_image_of_mem γ ht)
    refine ⟨fun t => (γ t)⁻¹, hγc.inv₀ hne,
      fun a ha b hb hab => hγi ha hb (inv_injective hab), ?_⟩
    rw [hJ, ← hγ, image_image]
  have hunb_fr : ∀ c ∈ C, pt c ∈ closure (unboundedComp C) := by
    intro c hc
    have h1 : c ∈ closure (jordanOut C) := by
      have := (JordanSides hC).2.2.2.2.2.2.2.2
      exact frontier_subset_closure (this.symm ▸ hc)
    have h2 : pt '' jordanOut C ⊆ unboundedComp C := by
      rintro _ ⟨w, hw, rfl⟩
      exact IGBlueprint.Lib.N30_1RayLoops.pt_mem_unboundedComp_of_jordanOut hC hw
    exact closure_mono h2 (image_closure_subset_closure_image hptc
      (mem_image_of_mem pt h1))
  have hfr : frontier V = J := by
    rw [hVo.frontier_eq]
    apply Subset.antisymm
    · rintro z ⟨hzc, hzV⟩
      have hz0 : z ≠ 0 := fun h => hzV (h ▸ hV0)
      refine ⟨z⁻¹, ?_, inv_inv z⟩
      by_contra hzC
      have hzz : z⁻¹ ≠ 0 := inv_ne_zero hz0
      have hnu : pt z⁻¹ ∉ unboundedComp C := fun h => hzV ((hfr_mem z).2 (Or.inr h))
      have hcomp : z⁻¹ ∈ Cᶜ := hzC
      have hzin : z⁻¹ ∈ jordanIn C := by
        rcases (compl_eq_jordanIn_union_jordanOut C) ▸ hcomp with h | h
        · exact h
        · exact absurd (IGBlueprint.Lib.N30_1RayLoops.pt_mem_unboundedComp_of_jordanOut hC h) hnu
      have hev : ∀ᶠ y in 𝓝 z, y⁻¹ ∈ jordanIn C :=
        (continuousAt_inv₀ hz0).eventually ((isOpen_jordanIn hC).mem_nhds hzin)
      obtain ⟨y, hyV, hy, hy0⟩ := (mem_closure_iff_frequently.1 hzc
        |>.and_eventually (hev.and (eventually_ne_nhds hz0))).exists
      rcases (hfr_mem y).1 hyV with h | h
      · exact hy0 h
      · exact Set.disjoint_left.1 hdisj h (mem_image_of_mem pt hy)
    · rintro _ ⟨c, hc, rfl⟩
      have hc0 := hCne c hc
      refine ⟨?_, fun h => ?_⟩
      · rw [mem_closure_iff_frequently]
        have h1 : ∃ᶠ w in 𝓝 c, pt w ∈ unboundedComp C := by
          have h2 := hunb_fr c hc
          rw [mem_closure_iff_frequently] at h2
          have h3 : 𝓝 (pt c) = map pt (𝓝 c) :=
            (OnePoint.isOpenEmbedding_coe.map_nhds_eq c).symm
          rw [h3, frequently_map] at h2
          exact h2
        have h4 : Tendsto (fun w : ℂ => w⁻¹) (𝓝 c) (𝓝 c⁻¹) := (continuousAt_inv₀ hc0)
        refine h4.frequently (h1.mono (fun w hw => ?_))
        exact (hfr_mem w⁻¹).2 (Or.inr ((inv_inv w).symm ▸ hw))
      · rcases (hfr_mem _).1 h with h | h
        · exact inv_ne_zero hc0 h
        · rw [inv_inv] at h
          have h1 : pt c ∈ pt '' C := mem_image_of_mem pt hc
          exact connectedComponentIn_subset (pt '' C)ᶜ pole h h1
  obtain ⟨φ, hφc, hφi, hφd, hφ0, -, hφim, hφs⟩ :=
    N8_2Jordan.exists_normalized_jordan hVo hVc hV0 hVb (hfr.symm ▸ hJj)
  obtain ⟨c, hc, heq⟩ := eq_rotation_of_same_image hg hφd hgi
    (hφi.mono ball_subset_closedBall) hg0 hφ0 (hV.symm.trans hφim.symm)
  have hrot : MapsTo (fun z : ℂ => c * z) (closedBall 0 1) (closedBall 0 1) := by
    intro z hz
    rw [mem_closedBall_zero_iff] at hz ⊢
    rwa [norm_mul, hc, one_mul]
  have heqcl : EqOn (recip f) (fun z => φ (c * z)) (closedBall 0 1) := by
    refine EqOn.of_subset_closure (s := ball 0 1) heq hcont ?_ ball_subset_closedBall hclD.ge
    exact hφc.comp (continuous_const.mul continuous_id).continuousOn hrot
  have hc0 : c ≠ 0 := by
    rintro rfl; rw [norm_zero] at hc; exact zero_ne_one hc
  refine ⟨hcont, ?_, ?_, fun z hz => ⟨hne0 z hz, hval z⟩⟩
  · intro a ha b hb hab
    rw [heqcl ha, heqcl hb] at hab
    exact mul_left_cancel₀ hc0 (hφi (hrot ha) (hrot hb) hab)
  · have hs : (fun z : ℂ => c * z) '' sphere 0 1 = sphere 0 1 := by
      apply Subset.antisymm
      · rintro _ ⟨z, hz, rfl⟩
        rw [mem_sphere_zero_iff_norm] at hz ⊢
        rw [norm_mul, hc, one_mul, hz]
      · intro z hz
        refine ⟨c⁻¹ * z, ?_, mul_inv_cancel_left₀ hc0 z⟩
        rw [mem_sphere_zero_iff_norm] at hz ⊢
        rw [norm_mul, norm_inv, hc, hz, inv_one, one_mul]
    rw [(heqcl.mono sphere_subset_closedBall).image_eq]
    change (φ ∘ fun z => c * z) '' sphere 0 1 = J
    rw [image_comp, hs, hφs, hfr]

end IGBlueprint.Lib.N28_2
