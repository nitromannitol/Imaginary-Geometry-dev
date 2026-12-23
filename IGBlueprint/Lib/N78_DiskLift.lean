import IGBlueprint.Lib.N78_MemberCut

/-! The logarithm `diskLift` of the disk coordinate exists for every marked annular cut: the
disk coordinate is holomorphic on the strip, it does not vanish because `0` lies on the stub,
and it tends to `1` at the outer edge at height `0`. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Function

namespace IGBlueprint.Lib.N78_Member
open IGBlueprint IGBlueprint.Lib

variable (I : AnnularCut)

lemma openStrip_eq : I.openStrip = Complex.re ⁻¹' Ioo 0 I.modulus := rfl

lemma isOpen_openStrip : IsOpen I.openStrip := isOpen_Ioo.preimage Complex.continuous_re

lemma convex_openStrip : Convex ℝ I.openStrip :=
  (convex_Ioo 0 I.modulus).linear_preimage Complex.reLm

lemma exp_sub_mem_ring {w : ℂ} (hw : w ∈ I.openStrip) :
    Complex.exp (w - (I.modulus : ℂ)) ∈ AnnularCut.ring I.modulus := by
  show Real.exp (-I.modulus) < ‖_‖ ∧ ‖_‖ < 1
  rw [Complex.norm_exp, Complex.sub_re, Complex.ofReal_re]
  constructor
  · rw [Real.exp_lt_exp]
    linarith [hw.1]
  · rw [← Real.exp_zero, Real.exp_lt_exp]
    linarith [hw.2]

lemma pole_notMem_region (h : I.marked) : pole ∉ I.outer.region := by
  intro hp
  have h1 : pole ∈ I.outer.paths.1.trace := ⟨1, right_mem_Icc.2 zero_le_one, h.1.1⟩
  exact connectedComponentIn_subset _ _ hp (Or.inl h1)

lemma zero_mem_fill (h : I.marked) : pt 0 ∈ I.fill := by
  obtain ⟨e, he, hs⟩ := h.2.2.2.2.2.2.2.1
  have h0 : pt 0 ∈ I.stub.trace := by
    obtain ⟨f, h1, h2⟩ := N23_1.prefix_trace_raw he I.time
    rw [hs, h1, N4_7Dim.trace_ofRaw, h2]
    exact mem_image_of_mem _ (mem_insert _ _)
  intro h1
  exact connectedComponentIn_subset _ _ h1 h0

lemma value_pt_eq {x : Sph} (hx : x ≠ pole) : pt (value x) = x := by
  cases x using OnePoint.rec with
  | infty => exact (hx rfl).elim
  | coe w => rfl

/-- The disk coordinate of a marked cut is holomorphic on the strip and has no zero there. -/
lemma diskLog_diff (h : I.marked) :
    DifferentiableOn ℂ I.diskLog I.openStrip ∧ ∀ w ∈ I.openStrip, I.diskLog w ≠ 0 := by
  have hg := h.1
  have hfill := h.2.1
  have hmap := h.2.2.2.2.1
  obtain ⟨-, -, h0, hext, -⟩ := hg
  have hp := pole_notMem_region I h
  set c := I.outer.diskChart with hc
  set F := localCoord c with hF
  have hcb : BijOn c disc I.outer.region := hext.1.2.2.1
  have hcp : ∀ z ∈ ball (0:ℂ) 1, c (pt z) ≠ pole := fun z hz e =>
    hp (e ▸ hcb.mapsTo (mem_image_of_mem _ hz))
  have hFd : DifferentiableOn ℂ F (ball 0 1) := fun z hz =>
    (hext.1.2.2.2.2 z (mem_image_of_mem _ hz) (hcp z hz)).differentiableWithinAt
  have hFpt : ∀ z ∈ ball (0:ℂ) 1, pt (F z) = c (pt z) := fun z hz => value_pt_eq (hcp z hz)
  have hFi : InjOn F (ball 0 1) := fun a ha b hb e => by
    have h1 : c (pt a) = c (pt b) := by rw [← hFpt a ha, ← hFpt b hb, e]
    exact OnePoint.coe_injective (hcb.injOn (mem_image_of_mem _ ha) (mem_image_of_mem _ hb) h1)
  have hinv := inv_diff isOpen_ball (convex_ball (0:ℂ) 1).isPreconnected
    (nontrivial_of_open isOpen_ball ⟨0, mem_ball_self one_pos⟩) hFd hFi
  -- the point of the region
  have hR : ∀ w ∈ I.openStrip, I.logPoint w ∈ I.region := fun w hw =>
    hmap.1.2.2.1.mapsTo (mem_image_of_mem _ (exp_sub_mem_ring I hw))
  have hRp : ∀ w ∈ I.openStrip, I.logPoint w ≠ pole := fun w hw e =>
    hp (e ▸ (hR w hw).1)
  have hpre : ∀ w ∈ I.openStrip, ∃ z ∈ ball (0:ℂ) 1, c (pt z) = I.logPoint w ∧
      F z = value (I.logPoint w) := fun w hw => by
    obtain ⟨x, ⟨z, hz, rfl⟩, e⟩ := hcb.surjOn (hR w hw).1
    exact ⟨z, hz, e, congrArg value e⟩
  have hlog : ∀ w ∈ I.openStrip, I.diskLog w ∈ ball (0:ℂ) 1 ∧
      c (pt (I.diskLog w)) = I.logPoint w ∧
      I.diskLog w = invFunOn F (ball 0 1) (value (I.logPoint w)) := by
    intro w hw
    obtain ⟨z, hz, e1, e2⟩ := hpre w hw
    have h1 : ∃ x, x ∈ disc ∧ c x = pt (value (I.logPoint w)) :=
      ⟨pt z, mem_image_of_mem _ hz, by rw [value_pt_eq (hRp w hw), e1]⟩
    have h2 := Classical.epsilon_spec h1
    obtain ⟨u, hu, e3⟩ := h2.1
    have h4 : I.diskLog w = u := by
      show value (InverseOn c disc (pt (value (I.logPoint w)))) = u
      unfold InverseOn
      rw [← e3]
      rfl
    have h5 : c (pt u) = I.logPoint w := by
      rw [e3]
      exact h2.2.trans (value_pt_eq (hRp w hw))
    rw [h4]
    refine ⟨hu, h5, ?_⟩
    have h6 : F u = value (I.logPoint w) := congrArg value h5
    rw [← h6, hFi.leftInvOn_invFunOn hu]
  constructor
  · intro w hw
    have h1 : DifferentiableAt ℂ (fun w => value (I.logPoint w)) w := by
      have h2 : DifferentiableAt ℂ (localCoord I.map) (Complex.exp (w - (I.modulus : ℂ))) :=
        hmap.1.2.2.2.2 _ (mem_image_of_mem _ (exp_sub_mem_ring I hw)) (hRp w hw)
      exact h2.comp w ((differentiableAt_id.sub_const _).cexp)
    have h3 : DifferentiableAt ℂ (invFunOn F (ball 0 1)) (value (I.logPoint w)) := by
      obtain ⟨z, hz, -, e2⟩ := hpre w hw
      rw [← e2]
      exact hinv.2.differentiableAt (hinv.1.mem_nhds (mem_image_of_mem _ hz))
    refine ((h3.comp w h1).congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [(isOpen_openStrip I).mem_nhds hw] with v hv
    exact (hlog v hv).2.2
  · intro w hw e
    have h1 := (hlog w hw).2.1
    rw [e, h0] at h1
    refine (hR w hw).2 (h1 ▸ zero_mem_fill I h)

/-- A continuous `φ` with `exp φ = 1` is constant on a preconnected open set. -/
lemma const_of_exp_eq_one {V : Set ℂ} (hV : IsOpen V) (hVc : IsPreconnected V) {φ : ℂ → ℂ}
    (hc : ContinuousOn φ V) (h1 : ∀ z ∈ V, Complex.exp (φ z) = 1) {x y : ℂ} (hx : x ∈ V)
    (hy : y ∈ V) : φ x = φ y := by
  have : PreconnectedSpace V := isPreconnected_iff_preconnectedSpace.1 hVc
  have hl : IsLocallyConstant (V.restrict φ) := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun a => ?_
    have h2 : ∀ᶠ b in 𝓝 a, ‖V.restrict φ b - V.restrict φ a‖ < 1 := by
      have h3 := (continuousOn_iff_continuous_restrict.1 hc).tendsto a
      exact (Metric.tendsto_nhds.1 h3 1 one_pos).mono fun b hb => by rwa [← dist_eq_norm]
    refine h2.mono fun b hb => ?_
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1
      (show Complex.exp (φ b - φ a) = 1 by rw [Complex.exp_sub, h1 _ b.2, h1 _ a.2, div_one])
    have h4 : n = 0 := by
      have h5 : ‖(n:ℂ) * (2 * (Real.pi:ℂ) * Complex.I)‖ < 1 := by rwa [← hn]
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_intCast,
        Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_ofNat] at h5
      have h6 : |(n:ℝ)| < 1 := by
        nlinarith [abs_nonneg (n:ℝ), Real.pi_gt_three]
      exact Int.abs_lt_one_iff.1 (by exact_mod_cast h6)
    rw [h4, Int.cast_zero, zero_mul, sub_eq_zero] at hn
    exact hn
  exact hl.apply_eq_of_preconnectedSpace ⟨x, hx⟩ ⟨y, hy⟩

/-- A holomorphic function without zeros on a convex open set has a holomorphic logarithm. -/
lemma exists_holo_log {U : Set ℂ} (hU : IsOpen U) (hUc : Convex ℝ U) (hUn : U.Nonempty)
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g U) (hn : ∀ z ∈ U, g z ≠ 0) :
    ∃ L : ℂ → ℂ, DifferentiableOn ℂ L U ∧ ∀ z ∈ U, Complex.exp (L z) = g z := by
  have : ContractibleSpace U := hUc.contractibleSpace hUn
  have : LocallyPathConnectedSpace U := hU.locallyPathConnectedSpace
  obtain ⟨a0, ha0⟩ := hUn
  let F : C(U, {z : ℂ // z ≠ 0}) := ⟨fun t => ⟨g t, hn t t.2⟩,
    (continuousOn_iff_continuous_restrict.1 hg.continuousOn).subtype_mk _⟩
  have h₀ : (⟨Complex.exp (Complex.log (g a0)), Complex.exp_ne_zero _⟩ : {z : ℂ // z ≠ 0})
      = F ⟨a0, ha0⟩ := Subtype.ext (Complex.exp_log (hn a0 ha0))
  obtain ⟨G, ⟨-, hG⟩, -⟩ := Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts F
    ⟨a0, ha0⟩ (Complex.log (g a0)) h₀
  classical
  set L : ℂ → ℂ := fun z => if hz : z ∈ U then G ⟨z, hz⟩ else 0 with hL
  have hLe : ∀ z ∈ U, Complex.exp (L z) = g z := fun z hz => by
    have h1 := congrArg Subtype.val (congrFun hG ⟨z, hz⟩)
    change Complex.exp (G ⟨z, hz⟩) = g z at h1
    simpa only [hL, dif_pos hz] using h1
  have hLc : ContinuousOn L U := by
    rw [continuousOn_iff_continuous_restrict]
    change Continuous fun z : U => L z
    have : (fun z : U => L z) = G := by
      funext z
      simp only [hL, dif_pos z.2, Subtype.coe_eta]
    rw [this]
    exact G.continuous
  refine ⟨L, fun w hw => ?_, hLe⟩
  have hLw : ContinuousAt L w := hLc.continuousAt (hU.mem_nhds hw)
  have hgw : DifferentiableAt ℂ g w := hg.differentiableAt (hU.mem_nhds hw)
  have h1 : DifferentiableAt ℂ (fun z => L w + Complex.log (g z / g w)) w := by
    refine (DifferentiableAt.clog (hgw.div_const _) ?_).const_add _
    rw [div_self (hn w hw)]
    exact Complex.one_mem_slitPlane
  refine (h1.congr_of_eventuallyEq ?_).differentiableWithinAt
  have h2 : ∀ᶠ z in 𝓝 w, ‖L z - L w‖ < 1 :=
    (Metric.tendsto_nhds.1 hLw 1 one_pos).mono fun z hz => by rwa [← dist_eq_norm]
  filter_upwards [h2, hU.mem_nhds hw] with z hz hzU
  have h3 := abs_lt.1 ((Complex.abs_im_le_norm (L z - L w)).trans_lt hz)
  have h4 : Complex.log (Complex.exp (L z - L w)) = L z - L w :=
    Complex.log_exp (by linarith [h3.1, Real.pi_gt_three]) (by linarith [h3.2, Real.pi_gt_three])
  rw [Complex.exp_sub, hLe z hzU, hLe w hw] at h4
  rw [h4]; ring

lemma nonempty_openStrip (h : I.marked) : I.openStrip.Nonempty := by
  have hm : 0 < I.modulus := h.2.2.2.1
  refine ⟨((I.modulus/2 : ℝ) : ℂ), ?_⟩
  show (((I.modulus/2 : ℝ) : ℂ)).re ∈ Ioo 0 I.modulus
  rw [Complex.ofReal_re]
  exact ⟨by linarith, by linarith⟩

/-- There is a logarithm of the disk coordinate which is `0` at the outer edge at height `0`. -/
theorem exists_diskLift (h : I.marked) : ∃ ζ : ℂ → ℂ, DifferentiableOn ℂ ζ I.openStrip ∧
    (∀ w ∈ I.openStrip, Complex.exp (ζ w) = I.diskLog w) ∧
    Tendsto ζ (𝓝[I.openStrip] (I.modulus : ℂ)) (𝓝 0) := by
  obtain ⟨hd, hn⟩ := diskLog_diff I h
  obtain ⟨L, hLd, hLe⟩ := exists_holo_log (isOpen_openStrip I) (convex_openStrip I)
    (nonempty_openStrip I h) hd hn
  have h1 : Tendsto I.diskLog (𝓝[I.openStrip] (I.modulus : ℂ)) (𝓝 1) := h.2.2.2.2.2.2.2.2.1
  have h2 : ∀ᶠ w in 𝓝[I.openStrip] (I.modulus : ℂ), I.diskLog w ∈ Complex.slitPlane :=
    h1 (Complex.isOpen_slitPlane.mem_nhds Complex.one_mem_slitPlane)
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.1 h2
  set V := ball (I.modulus : ℂ) δ ∩ I.openStrip with hV
  have hVo : IsOpen V := isOpen_ball.inter (isOpen_openStrip I)
  have hVc : IsPreconnected V :=
    ((convex_ball _ _).inter (convex_openStrip I)).isPreconnected
  have hVn : V.Nonempty := by
    have hm : 0 < I.modulus := h.2.2.2.1
    set t := min (δ/2) (I.modulus/2) with ht
    have ht0 : 0 < t := lt_min (by linarith) (by linarith)
    have htδ : t < δ := (min_le_left _ _).trans_lt (by linarith)
    have htm : t < I.modulus := (min_le_right _ _).trans_lt (by linarith)
    refine ⟨((I.modulus - t : ℝ) : ℂ), ?_, ?_⟩
    · rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real,
        sub_sub_cancel_left, norm_neg, Real.norm_of_nonneg ht0.le]
      exact htδ
    · show (((I.modulus - t : ℝ) : ℂ)).re ∈ Ioo 0 I.modulus
      rw [Complex.ofReal_re]
      exact ⟨by linarith, by linarith⟩
  obtain ⟨v, hv⟩ := hVn
  set φ := fun w => L w - Complex.log (I.diskLog w) with hφ
  have hφc : ContinuousOn φ V := by
    refine (hLd.continuousOn.mono inter_subset_right).sub ?_
    refine ContinuousOn.clog (hd.continuousOn.mono inter_subset_right) fun w hw => hsub hw
  have hφ1 : ∀ w ∈ V, Complex.exp (φ w) = 1 := fun w hw => by
    rw [hφ]
    simp only
    rw [Complex.exp_sub, hLe w hw.2, Complex.exp_log (hn w hw.2), div_self (hn w hw.2)]
  set k := φ v with hk
  have hek : Complex.exp k = 1 := hφ1 v hv
  refine ⟨fun w => L w - k, hLd.sub_const _, fun w hw => ?_, ?_⟩
  · rw [Complex.exp_sub, hek, div_one, hLe w hw]
  · have h3 : Tendsto (fun w => Complex.log (I.diskLog w)) (𝓝[I.openStrip] (I.modulus : ℂ))
        (𝓝 0) := by
      have h4 := h1.clog Complex.one_mem_slitPlane
      rwa [Complex.log_one] at h4
    refine h3.congr' ?_
    have h5 : V ∈ 𝓝[I.openStrip] (I.modulus : ℂ) :=
      inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hδ)) self_mem_nhdsWithin
    filter_upwards [h5] with w hw
    have h6 := const_of_exp_eq_one hVo hVc hφc hφ1 hw hv
    rw [← hk] at h6
    rw [← h6, hφ]
    ring

theorem diskLift_spec (h : I.marked) : DifferentiableOn ℂ I.diskLift I.openStrip ∧
    (∀ w ∈ I.openStrip, Complex.exp (I.diskLift w) = I.diskLog w) ∧
    Tendsto I.diskLift (𝓝[I.openStrip] (I.modulus : ℂ)) (𝓝 0) :=
  Classical.epsilon_spec (p := fun ζ : ℂ → ℂ => DifferentiableOn ℂ ζ I.openStrip ∧
    (∀ w ∈ I.openStrip, Complex.exp (ζ w) = I.diskLog w) ∧
    Tendsto ζ (𝓝[I.openStrip] (I.modulus : ℂ)) (𝓝 0)) (exists_diskLift I h)

end IGBlueprint.Lib.N78_Member
