import IGBlueprint.S81EndsData
import IGBlueprint.Lib.KoebeAreaBound
import IGBlueprint.Lib.KoebeReciprocal
import IGBlueprint.Lib.Koebe
import IGBlueprint.Lib.N27_1PrefixState

/-! The proof of `Asym`. -/

set_option autoImplicit false
noncomputable section

section Piece
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Piece
open IGBlueprint Metric Real

lemma ring_isOpen (s : ℝ) : IsOpen (AnnularCut.ring s) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

lemma subring_preconnected {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsPreconnected {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b} := by
  have h : {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b} =
      Complex.exp '' (Complex.re ⁻¹' Ioo (Real.log a) (Real.log b)) := by
    ext z; constructor
    · rintro ⟨h1, h2⟩
      have hz : z ≠ 0 := norm_pos_iff.1 (ha.trans h1)
      refine ⟨Complex.log z, ?_, Complex.exp_log hz⟩
      rw [mem_preimage, Complex.log_re]
      exact ⟨Real.log_lt_log ha h1, Real.log_lt_log (ha.trans h1) h2⟩
    · rintro ⟨w, ⟨h1, h2⟩, rfl⟩
      rw [mem_ofPred_eq, Complex.norm_exp]
      exact ⟨(Real.log_lt_iff_lt_exp ha).1 h1, (Real.lt_log_iff_exp_lt hb).1 h2⟩
  rw [h]
  exact ((convex_Ioo _ _).linear_preimage Complex.reLm).isPreconnected.image _
    Complex.continuous_exp.continuousOn

lemma ring_preconnected (s : ℝ) : IsPreconnected (AnnularCut.ring s) :=
  subring_preconnected (Real.exp_pos _) one_pos

lemma sphere_subset_ring {s r : ℝ} (h1 : Real.exp (-s) < r) (h2 : r < 1) :
    sphere (0:ℂ) r ⊆ AnnularCut.ring s := fun z hz => by
  rw [mem_sphere_zero_iff_norm] at hz
  exact ⟨hz.symm ▸ h1, hz.symm ▸ h2⟩

/-- Inverse of an injective holomorphic function on a connected open set. -/
lemma inv_holo {U : Set ℂ} {f : ℂ → ℂ} (hU : IsOpen U) (hUc : IsPreconnected U)
    (hf : DifferentiableOn ℂ f U) (hi : InjOn f U) :
    (∀ O ⊆ U, IsOpen O → IsOpen (f '' O)) ∧ ContinuousOn (Function.invFunOn f U) (f '' U) ∧
      DifferentiableOn ℂ (Function.invFunOn f U) (f '' U) := by
  have hop : ∀ O ⊆ U, IsOpen O → IsOpen (f '' O) := by
    rcases (hf.analyticOnNhd hU).is_constant_or_isOpen hUc with ⟨c, hc⟩ | h
    · intro O hO hOo
      rcases O.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
      · simp
      · exfalso
        have hsing : O = {x} := Subset.antisymm
          (fun y hy => hi (hO hy) (hO hx) (by rw [hc y (hO hy), hc x (hO hx)]))
          (singleton_subset_iff.2 hx)
        exact not_isOpen_singleton x (hsing ▸ hOo)
    · exact h
  have hfU : IsOpen (f '' U) := hop U Subset.rfl hU
  have hm : MapsTo (Function.invFunOn f U) (f '' U) U := fun w hw => Function.invFunOn_mem hw
  have hr : ∀ w ∈ f '' U, f (Function.invFunOn f U w) = w := fun w hw => Function.invFunOn_eq hw
  have hc : ∀ w ∈ f '' U, ContinuousAt (Function.invFunOn f U) w := by
    intro w hw S hS
    obtain ⟨o, hos, ho, hwo⟩ := _root_.mem_nhds_iff.1 hS
    have h1 : IsOpen (f '' (o ∩ U)) := hop _ inter_subset_right (ho.inter hU)
    have h2 : w ∈ f '' (o ∩ U) := ⟨_, ⟨hwo, hm hw⟩, hr w hw⟩
    rw [mem_map]
    refine mem_of_superset (h1.mem_nhds h2) ?_
    rintro y ⟨x, hx, rfl⟩
    rw [mem_preimage, hi.leftInvOn_invFunOn hx.2]
    exact hos hx.1
  refine ⟨hop, fun w hw => (hc w hw).continuousWithinAt, fun w hw => ?_⟩
  have h1 : HasDerivAt f (deriv f (Function.invFunOn f U w)) (Function.invFunOn f U w) :=
    (hf.differentiableAt (hU.mem_nhds (hm hw))).hasDerivAt
  have h2 := HasDerivAt.of_local_left_inverse (hc w hw) h1
    (QuantumZipper.CA.deriv_ne_zero_of_injOn hU hf hi (hm hw))
    (by filter_upwards [hfU.mem_nhds hw] with y hy using hr y hy)
  exact h2.differentiableAt.differentiableWithinAt

/-! ### Circle integrals of logarithmic derivatives -/

/-- A logarithm of `1 - u` along a circle. -/
lemma integral_log_one_sub {r : ℝ} (hr : 0 ≤ r) {u u' v : ℂ → ℂ}
    (hu : ∀ z ∈ sphere (0:ℂ) r, HasDerivAt u (u' z) z) (hs : ∀ z ∈ sphere (0:ℂ) r, ‖u z‖ < 1)
    (hv : ∀ z ∈ sphere (0:ℂ) r, v z = -u' z / (1 - u z)) :
    (∮ z in C(0, r), v z) = 0 := by
  refine circleIntegral.integral_eq_zero_of_hasDerivWithinAt (f := fun z => Complex.log (1 - u z))
    hr fun z hz => ?_
  have hsl : 1 - u z ∈ Complex.slitPlane := by
    rw [sub_eq_add_neg]
    exact Complex.mem_slitPlane_of_norm_lt_one (by rw [norm_neg]; exact hs z hz)
  rw [hv z hz]
  exact (((hu z hz).const_sub 1).clog hsl).hasDerivWithinAt

section Winding

variable {h : ℂ → ℂ} {O : Set ℂ} {r : ℝ}

lemma circleIntegrable_logd (hO : IsOpen O) (hh : DifferentiableOn ℂ h O) (hr : 0 ≤ r)
    (hs : sphere (0:ℂ) r ⊆ O) {q : ℂ} (hq : ∀ z ∈ sphere (0:ℂ) r, h z ≠ q) :
    CircleIntegrable (fun z => deriv h z / (h z - q)) 0 r :=
  ContinuousOn.circleIntegrable hr <|
    (((hh.deriv hO).continuousOn.mono hs)).div
      ((hh.continuousOn.mono hs).sub continuousOn_const) fun z hz => sub_ne_zero.2 (hq z hz)

/-- No winding around a point outside a disc which contains the curve. -/
lemma wind_zero (hO : IsOpen O) (hh : DifferentiableOn ℂ h O) (hr : 0 ≤ r)
    (hs : sphere (0:ℂ) r ⊆ O) {q c : ℂ} (hq : ∀ z ∈ sphere (0:ℂ) r, ‖h z - c‖ < ‖q - c‖) :
    (∮ z in C(0, r), deriv h z / (h z - q)) = 0 := by
  have hqc : ∀ z ∈ sphere (0:ℂ) r, q - c ≠ 0 := fun z hz =>
    norm_pos_iff.1 (lt_of_le_of_lt (norm_nonneg _) (hq z hz))
  refine integral_log_one_sub hr (u := fun z => (h z - c) / (q - c))
    (u' := fun z => deriv h z / (q - c)) (fun z hz => ?_) (fun z hz => ?_) (fun z hz => ?_)
  · exact ((hh.differentiableAt (hO.mem_nhds (hs hz))).hasDerivAt.sub_const c).div_const _
  · rw [norm_div, div_lt_one (norm_pos_iff.2 (hqc z hz))]; exact hq z hz
  · have h1 := hqc z hz
    have h2 : h z - q ≠ 0 := by
      intro h0
      have := hq z hz
      rw [sub_eq_zero.1 h0] at this
      exact lt_irrefl _ this
    have h3 : 1 - (h z - c) / (q - c) = -(h z - q) / (q - c) := by
      field_simp; ring
    rw [h3]; field_simp

/-- The winding number is the same around two points which are close compared with the curve. -/
lemma wind_eq (hO : IsOpen O) (hh : DifferentiableOn ℂ h O) (hr : 0 ≤ r)
    (hs : sphere (0:ℂ) r ⊆ O) {q q₀ : ℂ} (hq : ∀ z ∈ sphere (0:ℂ) r, ‖q - q₀‖ < ‖h z - q₀‖) :
    (∮ z in C(0, r), deriv h z / (h z - q)) = ∮ z in C(0, r), deriv h z / (h z - q₀) := by
  have h0 : ∀ z ∈ sphere (0:ℂ) r, h z - q₀ ≠ 0 := fun z hz =>
    norm_pos_iff.1 (lt_of_le_of_lt (norm_nonneg _) (hq z hz))
  have h1 : ∀ z ∈ sphere (0:ℂ) r, h z - q ≠ 0 := by
    intro z hz h2
    have := hq z hz
    rw [sub_eq_zero.1 h2] at this
    exact lt_irrefl _ this
  rw [← sub_eq_zero, ← circleIntegral.integral_sub
    (circleIntegrable_logd hO hh hr hs fun z hz => sub_ne_zero.1 (h1 z hz))
    (circleIntegrable_logd hO hh hr hs fun z hz => sub_ne_zero.1 (h0 z hz))]
  refine integral_log_one_sub hr (u := fun z => (q - q₀) / (h z - q₀))
    (u' := fun z => -((q - q₀) * deriv h z) / (h z - q₀) ^ 2)
    (fun z hz => ?_) (fun z hz => ?_) (fun z hz => ?_)
  · have hd := (hh.differentiableAt (hO.mem_nhds (hs hz))).hasDerivAt.sub_const q₀
    refine ((hasDerivAt_const z (q - q₀)).div hd (h0 z hz)).congr_deriv ?_
    ring
  · rw [norm_div, div_lt_one (norm_pos_iff.2 (h0 z hz))]; exact hq z hz
  · have a := h0 z hz
    have b := h1 z hz
    have c : 1 - (q - q₀) / (h z - q₀) = (h z - q) / (h z - q₀) := by
      field_simp; ring
    rw [c]; field_simp; ring

lemma wind_preconnected (hO : IsOpen O) (hh : DifferentiableOn ℂ h O) (hr : 0 ≤ r)
    (hs : sphere (0:ℂ) r ⊆ O) {S : Set ℂ} (hS : IsPreconnected S)
    (hd : ∀ q ∈ S, ∀ z ∈ sphere (0:ℂ) r, h z ≠ q) {a b : ℂ} (ha : a ∈ S) (hb : b ∈ S) :
    (∮ z in C(0, r), deriv h z / (h z - a)) = ∮ z in C(0, r), deriv h z / (h z - b) := by
  have : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.1 hS
  have hl : IsLocallyConstant fun q : S => ∮ z in C(0, r), deriv h z / (h z - (q:ℂ)) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro q₀
    have hcl : IsClosed (h '' sphere (0:ℂ) r) :=
      ((isCompact_sphere _ _).image_of_continuousOn (hh.continuousOn.mono hs)).isClosed
    have hq₀ : (q₀:ℂ) ∈ (h '' sphere (0:ℂ) r)ᶜ := by
      rintro ⟨z, hz, he⟩; exact hd _ q₀.2 z hz he
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hcl.isOpen_compl _ hq₀
    have : ∀ᶠ q : S in 𝓝 q₀, (q:ℂ) ∈ ball (q₀:ℂ) δ :=
      continuous_subtype_val.continuousAt.preimage_mem_nhds (ball_mem_nhds _ hδ)
    filter_upwards [this] with q hq
    refine wind_eq hO hh hr hs fun z hz => ?_
    rw [mem_ball, dist_eq_norm] at hq
    refine hq.trans_le (not_lt.1 fun hlt => ?_)
    exact hball (mem_ball.2 (by rwa [dist_eq_norm])) (mem_image_of_mem h hz)
  exact hl.apply_eq_of_preconnectedSpace ⟨a, ha⟩ ⟨b, hb⟩

end Winding

/-- Cauchy's theorem on the annulus. -/
lemma integral_ring_indep {s r₁ r₂ : ℝ} {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (AnnularCut.ring s))
    (h1 : Real.exp (-s) < r₁) (h12 : r₁ ≤ r₂) (h2 : r₂ < 1) :
    (∮ z in C(0, r₂), f z) = ∮ z in C(0, r₁), f z := by
  have hsub : closedBall (0:ℂ) r₂ \ ball 0 r₁ ⊆ AnnularCut.ring s := fun z hz => by
    have a := mem_closedBall_zero_iff.1 hz.1
    have b : r₁ ≤ ‖z‖ := not_lt.1 fun h => hz.2 (mem_ball_zero_iff.2 h)
    exact ⟨h1.trans_le b, a.trans_lt h2⟩
  refine Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable
    ((Real.exp_pos _).trans h1) h12 countable_empty (hf.continuousOn.mono hsub) fun z hz => ?_
  exact hf.differentiableAt ((ring_isOpen s).mem_nhds
    (hsub ⟨ball_subset_closedBall hz.1.1, fun h => hz.1.2 (ball_subset_closedBall h)⟩))

/-- Between two circles an injective map takes the value `F z₀` exactly once. -/
lemma wind_jump {s r₁ r₂ : ℝ} {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (AnnularCut.ring s))
    (hi : InjOn F (AnnularCut.ring s)) {z₀ : ℂ} (h1 : Real.exp (-s) < r₁) (hz1 : r₁ < ‖z₀‖)
    (hz2 : ‖z₀‖ < r₂) (h2 : r₂ < 1) :
    (∮ z in C(0, r₂), deriv F z / (F z - F z₀)) - (∮ z in C(0, r₁), deriv F z / (F z - F z₀))
      = 2 * π * Complex.I := by
  have hz0 : z₀ ∈ AnnularCut.ring s := ⟨h1.trans hz1, hz2.trans h2⟩
  set G := dslope F z₀ with hG
  have hGd : DifferentiableOn ℂ G (AnnularCut.ring s) :=
    (Complex.differentiableOn_dslope ((ring_isOpen s).mem_nhds hz0)).2 hF
  have hG0 : ∀ z ∈ AnnularCut.ring s, G z ≠ 0 := by
    intro z hz
    rcases eq_or_ne z z₀ with rfl | hne
    · rw [hG, dslope_same]
      exact QuantumZipper.CA.deriv_ne_zero_of_injOn (ring_isOpen s) hF hi hz
    · rw [hG, dslope_of_ne _ hne, slope_def_field]
      exact div_ne_zero (sub_ne_zero.2 fun h => hne (hi hz hz0 h)) (sub_ne_zero.2 hne)
  have hfac : ∀ z, F z - F z₀ = (z - z₀) * G z := fun z => by
    have := sub_smul_dslope F z₀ z
    rw [smul_eq_mul, ← hG] at this
    exact this.symm
  have hLd : DifferentiableOn ℂ (fun z => deriv G z / G z) (AnnularCut.ring s) :=
    (hGd.deriv (ring_isOpen s)).div hGd hG0
  have hsplit : ∀ r, Real.exp (-s) < r → r < 1 → r ≠ ‖z₀‖ →
      (∮ z in C(0, r), deriv F z / (F z - F z₀)) =
        (∮ z in C(0, r), (z - z₀)⁻¹) + ∮ z in C(0, r), deriv G z / G z := by
    intro r a b hne
    have hr : 0 ≤ r := ((Real.exp_pos _).trans a).le
    have hsr := sphere_subset_ring (s := s) a b
    have hz : ∀ z ∈ sphere (0:ℂ) r, z - z₀ ≠ 0 := fun z hz h => by
      rw [sub_eq_zero] at h
      rw [mem_sphere_zero_iff_norm, h] at hz
      exact hne hz.symm
    rw [← circleIntegral.integral_add
      (ContinuousOn.circleIntegrable hr
        (show ContinuousOn (fun z : ℂ => (z - z₀)⁻¹) (sphere 0 r) from
          (continuousOn_id.sub continuousOn_const).inv₀ hz))
      (ContinuousOn.circleIntegrable hr (hLd.continuousOn.mono hsr))]
    refine circleIntegral.integral_congr hr fun z hzs => ?_
    have hzr := hsr hzs
    have hGz := hG0 z hzr
    have hd : HasDerivAt F (1 * G z + (z - z₀) * deriv G z) z := by
      have hg := (hGd.differentiableAt ((ring_isOpen s).mem_nhds hzr)).hasDerivAt
      have := (((hasDerivAt_id z).sub_const z₀).mul hg).add_const (F z₀)
      refine this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
      have := hfac y
      simp only [Pi.mul_apply, id_eq]
      linear_combination this
    have hzz := hz z hzs
    try dsimp only
    rw [hd.deriv, hfac z]
    field_simp
  have hr1 : r₁ < 1 := hz1.trans (hz2.trans h2)
  have hr2 : Real.exp (-s) < r₂ := h1.trans (hz1.trans hz2)
  rw [hsplit r₂ hr2 h2 hz2.ne', hsplit r₁ h1 hr1 hz1.ne,
    integral_ring_indep hLd h1 (hz1.trans hz2).le h2,
    circleIntegral.integral_sub_inv_of_mem_ball (mem_ball_zero_iff.2 hz2)]
  have h0 : (∮ z in C(0, r₁), (z - z₀)⁻¹) = 0 := by
    have hr : 0 ≤ r₁ := ((Real.exp_pos _).trans h1).le
    have hz : ∀ z ∈ closedBall (0:ℂ) r₁, z - z₀ ≠ 0 := fun z hz h => by
      rw [sub_eq_zero] at h
      rw [mem_closedBall_zero_iff, h] at hz
      exact absurd hz (not_le.2 hz1)
    refine Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hr countable_empty
      ((continuousOn_id.sub continuousOn_const).inv₀ hz) fun z hzb => ?_
    exact (differentiableAt_id.sub_const z₀).inv (hz z (ball_subset_closedBall hzb.1))
  rw [h0]; ring

/-- A nonvanishing function of the disc composed with a map into the disc does not wind. -/
lemma wind_comp {s r : ℝ} {M β : ℂ → ℂ} (hM : DifferentiableOn ℂ M (ball 0 1))
    (hM0 : ∀ z ∈ ball (0:ℂ) 1, M z ≠ 0) (hβ : DifferentiableOn ℂ β (AnnularCut.ring s))
    (hm : MapsTo β (AnnularCut.ring s) (ball 0 1)) (h1 : Real.exp (-s) < r) (h2 : r < 1) :
    (∮ z in C(0, r), deriv (M ∘ β) z / (M ∘ β) z) = 0 := by
  have hr : 0 ≤ r := ((Real.exp_pos _).trans h1).le
  obtain ⟨L, hL⟩ := ((hM.deriv isOpen_ball).div hM hM0).isExactOn_ball
  refine circleIntegral.integral_eq_zero_of_hasDerivWithinAt (f := L ∘ β) hr fun z hz => ?_
  have hz' := sphere_subset_ring h1 h2 hz
  have hb := (hβ.differentiableAt ((ring_isOpen s).mem_nhds hz')).hasDerivAt
  have hMd := (hM.differentiableAt (isOpen_ball.mem_nhds (hm hz'))).hasDerivAt
  refine (((hL _ (hm hz')).comp z hb).congr_deriv ?_).hasDerivWithinAt
  rw [(hMd.comp z hb).deriv]
  simp only [Pi.div_apply, Function.comp_apply]
  ring

/-- The radial derivative of the circle average of `log ‖G‖`. -/
lemma hasDerivAt_logavg {s r : ℝ} {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G (AnnularCut.ring s))
    (h0 : ∀ z ∈ AnnularCut.ring s, G z ≠ 0) (h1 : Real.exp (-s) < r) (h2 : r < 1) :
    HasDerivAt (fun ρ => ∫ θ in (0:ℝ)..2*π, Real.log ‖G (circleMap 0 ρ θ)‖)
      ((∮ z in C(0, r), deriv G z / G z) / (Complex.I * r)).re r := by
  have hr : 0 < r := (Real.exp_pos _).trans h1
  obtain ⟨a, ha1, ha⟩ := exists_between h1
  obtain ⟨b, hb, hb1⟩ := exists_between h2
  set L : ℂ → ℂ := fun z => deriv G z / G z with hL
  have hLc : ContinuousOn L (AnnularCut.ring s) :=
    ((hG.deriv (ring_isOpen s)).div hG h0).continuousOn
  have hmem : ∀ ρ ∈ Icc a b, ∀ θ, circleMap (0:ℂ) ρ θ ∈ AnnularCut.ring s := by
    intro ρ hρ θ
    have hρ0 : 0 ≤ ρ := ((Real.exp_pos _).trans ha1).le.trans hρ.1
    have : ‖circleMap (0:ℂ) ρ θ‖ = ρ := by rw [norm_circleMap_zero, abs_of_nonneg hρ0]
    exact ⟨this.symm ▸ ha1.trans_le hρ.1, this.symm ▸ hρ.2.trans_lt hb1⟩
  have hK : IsCompact ((fun p : ℝ × ℝ => circleMap (0:ℂ) p.1 p.2) '' (Icc a b ×ˢ Icc 0 (2*π))) := by
    refine (isCompact_Icc.prod isCompact_Icc).image ?_
    unfold circleMap; fun_prop
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hLc.mono (by
    rintro _ ⟨p, hp, rfl⟩; exact hmem _ hp.1 _))
  have hcont : ∀ ρ ∈ Icc a b, ∀ H : ℂ → ℂ, ContinuousOn H (AnnularCut.ring s) →
      Continuous fun θ => H (circleMap 0 ρ θ) := fun ρ hρ H hH =>
    hH.comp_continuous (continuous_circleMap _ _) (hmem ρ hρ)
  have hrI : r ∈ Icc a b := ⟨ha.le, hb.le⟩
  have hlogc : ∀ ρ ∈ Icc a b, Continuous fun θ => Real.log ‖G (circleMap 0 ρ θ)‖ := fun ρ hρ =>
    ((hcont ρ hρ G hG.continuousOn).norm).log fun θ => norm_ne_zero_iff.2 (h0 _ (hmem ρ hρ θ))
  have hmain := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ)
    (μ := volume) (a := (0:ℝ)) (b := 2*π) (s := Ioo a b) (x₀ := r) (bound := fun _ => C)
    (F := fun ρ θ => Real.log ‖G (circleMap 0 ρ θ)‖)
    (F' := fun ρ θ => (L (circleMap 0 ρ θ) * Complex.exp (θ * Complex.I)).re)
    (Ioo_mem_nhds ha hb)
    (by filter_upwards [Ioo_mem_nhds ha hb] with ρ hρ
        exact (hlogc ρ (Ioo_subset_Icc_self hρ)).aestronglyMeasurable)
    ((hlogc r hrI).intervalIntegrable _ _)
    (Complex.continuous_re.comp ((hcont r hrI L hLc).mul (by fun_prop))).aestronglyMeasurable
    (Filter.Eventually.of_forall fun θ hθ ρ hρ => by
      rw [uIoc_of_le (by positivity)] at hθ
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hC _ ⟨(ρ, θ), ⟨Ioo_subset_Icc_self hρ, Ioc_subset_Icc_self hθ⟩, rfl⟩)
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun θ _ ρ hρ => by
      have hz := hmem ρ (Ioo_subset_Icc_self hρ) θ
      have hc : HasDerivAt (fun x : ℝ => circleMap (0:ℂ) x θ) (Complex.exp (θ * Complex.I)) ρ := by
        have := ((hasDerivAt_id (ρ:ℂ)).mul_const (Complex.exp (θ * Complex.I))).comp_ofReal
        simpa [circleMap] using this
      have hg := ((hG.differentiableAt ((ring_isOpen s).mem_nhds hz)).hasDerivAt).comp_of_eq ρ hc rfl
      have hg0 := h0 _ hz
      have hq := hg.div_const (G (circleMap 0 ρ θ))
      have hlog := hq.clog_real (by
        simp only [Function.comp_apply, div_self hg0]; exact Complex.one_mem_slitPlane)
      have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt ρ hlog
      have hval : (deriv G (circleMap 0 ρ θ) * Complex.exp (θ * Complex.I) / G (circleMap 0 ρ θ)) /
          (G (circleMap 0 ρ θ) / G (circleMap 0 ρ θ)) =
          L (circleMap 0 ρ θ) * Complex.exp (θ * Complex.I) := by
        rw [div_self hg0, div_one, hL]; ring
      simp only [Function.comp_apply] at hre
      rw [hval] at hre
      refine (hre.add_const (Real.log ‖G (circleMap 0 ρ θ)‖)).congr_of_eventuallyEq ?_
      have hne : ∀ᶠ x in 𝓝 ρ, G (circleMap 0 x θ) ≠ 0 :=
        hg.continuousAt.eventually_ne hg0
      filter_upwards [hne] with x hx
      simp only [Function.comp_apply, Complex.reCLM_apply, Complex.log_re, norm_div]
      rw [Real.log_div (norm_ne_zero_iff.2 hx) (norm_ne_zero_iff.2 hg0)]
      ring)
  refine hmain.2.congr_deriv ?_
  have hint : IntervalIntegrable (fun θ => L (circleMap 0 r θ) * Complex.exp (θ * Complex.I))
      volume 0 (2*π) := ((hcont r hrI L hLc).mul (by fun_prop)).intervalIntegrable _ _
  have hre := Complex.reCLM.intervalIntegral_comp_comm hint
  simp only [Complex.reCLM_apply] at hre
  rw [hre]
  congr 1
  rw [eq_div_iff (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.2 hr.ne')),
    circleIntegral, ← intervalIntegral.integral_mul_const]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  simp only [deriv_circleMap, smul_eq_mul, hL]
  simp only [circleMap, zero_add]
  ring

/-! ### Length and area -/

lemma sq_integral_le {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ} (hab : a < b) :
    (∫ x in a..b, f x) ^ 2 ≤ (b - a) * ∫ x in a..b, f x ^ 2 := by
  set I := ∫ x in a..b, f x with hI
  set m := I / (b - a) with hm
  have h0 : 0 ≤ ∫ x in a..b, (f x - m) ^ 2 :=
    intervalIntegral.integral_nonneg hab.le fun x _ => sq_nonneg _
  have e : (∫ x in a..b, (f x - m) ^ 2) = (∫ x in a..b, f x ^ 2) - 2 * m * I + (b - a) * m ^ 2 := by
    have : ∀ x, (f x - m) ^ 2 = f x ^ 2 - 2 * m * f x + m ^ 2 := fun x => by ring
    simp_rw [this]
    rw [intervalIntegral.integral_add, intervalIntegral.integral_sub,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
    · exact (hf.pow 2).intervalIntegrable _ _
    · exact (continuous_const.mul hf).intervalIntegrable _ _
    · exact ((hf.pow 2).sub (continuous_const.mul hf)).intervalIntegrable _ _
    · exact intervalIntegrable_const
  have hba : 0 < b - a := sub_pos.2 hab
  have hI' : I = m * (b - a) := by rw [hm]; field_simp
  have : 0 ≤ (b - a) * ∫ x in a..b, (f x - m) ^ 2 := mul_nonneg hba.le h0
  rw [e, hI'] at this
  rw [hI']
  nlinarith [this]

lemma length_area {s : ℝ} (hs : 0 < s) {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h (AnnularCut.ring s))
    (hi : InjOn h (AnnularCut.ring s)) (hm : MapsTo h (AnnularCut.ring s) (ball 0 1)) {d : ℝ}
    (hd : 0 ≤ d) (hL : ∀ r, Real.exp (-s) < r → r < 1 →
      d ≤ 2 * ∫ θ in -π..π, r * ‖deriv h (circleMap 0 r θ)‖) :
    d ^ 2 * s ≤ 8 * π ^ 2 := by
  have hdc : ContinuousOn (deriv h) (AnnularCut.ring s) :=
    (hh.deriv (ring_isOpen s)).continuousOn
  have hmem : ∀ r, Real.exp (-s) < r → r < 1 → ∀ θ, circleMap (0:ℂ) r θ ∈ AnnularCut.ring s := by
    intro r h1 h2 θ
    exact sphere_subset_ring h1 h2
      (circleMap_mem_sphere _ ((Real.exp_pos _).trans h1).le θ)
  have key : ∀ a b, Real.exp (-s) < a → a ≤ b → b < 1 → d ^ 2 * Real.log (b / a) ≤ 8 * π ^ 2 := by
    intro a b ha hab hb
    have ha0 : 0 < a := (Real.exp_pos _).trans ha
    have hb0 : 0 < b := ha0.trans_le hab
    set g : ℝ × ℝ → ℝ := fun p => p.1 * ‖deriv h (circleMap 0 p.1 p.2)‖ ^ 2 with hg
    have hgc : ContinuousOn g (Icc a b ×ˢ Icc (-π) π) := by
      refine continuousOn_fst.mul ((ContinuousOn.comp hdc ?_ ?_).norm.pow 2)
      · unfold circleMap; fun_prop
      · exact fun p hp => hmem _ (ha.trans_le hp.1.1) (hp.1.2.trans_lt hb) _
    have hg0 : ∀ p ∈ Icc a b ×ˢ Icc (-π) π, 0 ≤ g p := fun p hp =>
      mul_nonneg (ha0.le.trans hp.1.1) (sq_nonneg _)
    -- the area bound
    have harea : (∫ p in Icc a b ×ˢ Icc (-π) π, g p) ≤ π := by
      have hint : IntegrableOn g (Icc a b ×ˢ Icc (-π) π) :=
        hgc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
      have hmeas : MeasurableSet (Icc a b ×ˢ Icc (-π) π) := measurableSet_Icc.prod measurableSet_Icc
      have hae : (Icc a b ×ˢ Icc (-π) π : Set (ℝ×ℝ)) =ᵐ[volume] (Icc a b ×ˢ Ioo (-π) π : Set (ℝ×ℝ)) := by
        rw [Measure.volume_eq_prod]
        exact Measure.set_prod_ae_eq Filter.EventuallyEq.rfl Ioo_ae_eq_Icc.symm
      have hl : ENNReal.ofReal (∫ p in Icc a b ×ˢ Icc (-π) π, g p)
          ≤ volume (h '' AnnularCut.ring s) := by
        rw [ofReal_integral_eq_lintegral_ofReal hint
          ((ae_restrict_iff' hmeas).2 (Filter.Eventually.of_forall hg0)),
          setLIntegral_congr hae]
        set G : ℂ → ENNReal := (AnnularCut.ring s).indicator
          fun z => ENNReal.ofReal (‖deriv h z‖ ^ 2) with hG
        have harea : (∫⁻ z, G z) = volume (h '' AnnularCut.ring s) := by
          have hD : ∀ z ∈ AnnularCut.ring s, HasFDerivWithinAt h
              ((ContinuousLinearMap.toSpanSingleton ℂ (deriv h z)).restrictScalars ℝ)
              (AnnularCut.ring s) z := fun z hz =>
            (((hh.differentiableAt ((ring_isOpen s).mem_nhds hz)).hasDerivAt.hasFDerivAt
              ).restrictScalars ℝ).hasFDerivWithinAt
          have := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
            (ring_isOpen s).measurableSet hD hi (fun _ => (1:ENNReal))
          rw [setLIntegral_one] at this
          rw [this, hG, lintegral_indicator (ring_isOpen s).measurableSet]
          refine setLIntegral_congr_fun (ring_isOpen s).measurableSet fun z _ => ?_
          have hdet : (((ContinuousLinearMap.toSpanSingleton ℂ (deriv h z)).restrictScalars ℝ :
              ℂ →L[ℝ] ℂ)).det = ‖deriv h z‖ ^ 2 := by
            have e : ((((ContinuousLinearMap.toSpanSingleton ℂ (deriv h z)).restrictScalars ℝ :
                ℂ →L[ℝ] ℂ)) : ℂ →ₗ[ℝ] ℂ) =
                (LinearMap.toSpanSingleton ℂ ℂ (deriv h z)).restrictScalars ℝ := rfl
            rw [ContinuousLinearMap.det, e, LinearMap.det_restrictScalars,
              Algebra.norm_complex_apply, Complex.normSq_eq_norm_sq]
            congr 2
            rw [LinearMap.det_ring, LinearMap.toSpanSingleton_apply, one_smul]
          simp only [mul_one, hdet]
          rw [abs_of_nonneg]
          positivity
        rw [← harea, ← Complex.lintegral_comp_polarCoord_symm G]
        have hsub : Icc a b ×ˢ Ioo (-π) π ⊆ polarCoord.target := fun p hp =>
          ⟨ha0.trans_le hp.1.1, hp.2⟩
        refine le_trans (le_of_eq ?_) (lintegral_mono_set hsub)
        refine setLIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Ioo) fun p hp => ?_
        have hp0 : 0 ≤ p.1 := ha0.le.trans hp.1.1
        have e : Complex.polarCoord.symm p = circleMap 0 p.1 p.2 := by
          rw [Complex.polarCoord_symm_apply, circleMap, zero_add, Complex.exp_mul_I]
          push_cast; ring
        have hin : circleMap (0:ℂ) p.1 p.2 ∈ AnnularCut.ring s :=
          hmem _ (ha.trans_le hp.1.1) (hp.1.2.trans_lt hb) _
        simp only [e, hG, indicator_of_mem hin, smul_eq_mul, hg]
        rw [ENNReal.ofReal_mul hp0]
      have hv : volume (h '' AnnularCut.ring s) ≤ ENNReal.ofReal π := by
        refine (measure_mono hm.image_subset).trans_eq ?_
        rw [Complex.volume_ball, ENNReal.ofReal_one, one_pow, one_mul]
        exact ENNReal.coe_nnreal_eq _ ▸ by simp
      exact (ENNReal.ofReal_le_ofReal_iff pi_pos.le).1 (hl.trans hv)
    have hint2 : IntegrableOn g (Icc a b ×ˢ Icc (-π) π) (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      exact hgc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    rw [Measure.volume_eq_prod, setIntegral_prod g hint2] at harea
    -- the length bound on each circle
    set A : ℝ → ℝ := fun r => ∫ θ in Icc (-π) π, g (r, θ) with hA
    have hrow : ∀ r ∈ Icc a b, d ^ 2 * r⁻¹ ≤ 8 * π * A r := by
      intro r hr
      have h1 : Real.exp (-s) < r := ha.trans_le hr.1
      have h2 : r < 1 := hr.2.trans_lt hb
      have hr0 : 0 < r := (Real.exp_pos _).trans h1
      have hcn : Continuous fun θ => ‖deriv h (circleMap 0 r θ)‖ :=
        (hdc.comp_continuous (continuous_circleMap _ _) (hmem r h1 h2)).norm
      have hA' : A r = r * ∫ θ in -π..π, ‖deriv h (circleMap 0 r θ)‖ ^ 2 := by
        rw [hA]; dsimp only
        rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith [pi_pos]),
          ← intervalIntegral.integral_const_mul]
      have hlen := hL r h1 h2
      rw [intervalIntegral.integral_const_mul] at hlen
      have hcs := sq_integral_le hcn (show -π < π by linarith [pi_pos])
      set J := ∫ θ in -π..π, ‖deriv h (circleMap 0 r θ)‖
      set K := ∫ θ in -π..π, ‖deriv h (circleMap 0 r θ)‖ ^ 2
      have h4 : d ^ 2 ≤ (2 * (r * J)) ^ 2 := pow_le_pow_left₀ hd hlen 2
      have h5 : d ^ 2 ≤ 8 * π * r ^ 2 * K := by
        have : J ^ 2 ≤ 2 * π * K := by
          have e : π - -π = 2 * π := by ring
          rwa [e] at hcs
        nlinarith [sq_nonneg r]
      rw [← div_eq_mul_inv, div_le_iff₀ hr0, hA']
      nlinarith
    have hAi : IntegrableOn A (Icc a b) := by
      have := hgc.integrableOn_compact (μ := volume.prod volume) (isCompact_Icc.prod isCompact_Icc)
      rw [IntegrableOn, ← Measure.prod_restrict] at this
      exact this.integral_prod_left
    have hinv : IntegrableOn (fun r : ℝ => d ^ 2 * r⁻¹) (Icc a b) :=
      (continuousOn_const.mul (continuousOn_inv₀.mono fun x hx =>
        (ha0.trans_le hx.1).ne')).integrableOn_compact isCompact_Icc
    have hmono := setIntegral_mono_on hinv (hAi.const_mul (8*π)) measurableSet_Icc hrow
    rw [integral_const_mul, integral_const_mul] at hmono
    have hlog : (∫ r in Icc a b, r⁻¹) = Real.log (b / a) := by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
        integral_inv_of_pos ha0 hb0]
    rw [hlog] at hmono
    refine hmono.trans ?_
    have := mul_le_mul_of_nonneg_left harea (show 0 ≤ 8*π by positivity)
    nlinarith [this]
  -- let the radii go to the two edges
  have he : Real.exp (-s) < 1 := by rw [Real.exp_lt_one_iff]; linarith
  by_contra hcon
  rw [not_le] at hcon
  have hd2 : 0 < d ^ 2 := by
    refine lt_of_le_of_ne (sq_nonneg _) fun h0 => ?_
    rw [← h0, zero_mul] at hcon
    linarith [sq_nonneg π]
  set L := 8 * π ^ 2 / d ^ 2 with hLd
  have hLs : L < s := by rw [hLd, div_lt_iff₀ hd2]; linarith
  have hL0 : 0 ≤ L := by positivity
  set e := (s - L) / 3 with hedef
  have he0 : 0 < e := by rw [hedef]; linarith
  have h1 : Real.exp (-s) < Real.exp (-s + e) := Real.exp_lt_exp.2 (by linarith)
  have h2 : Real.exp (-e) < 1 := by rw [Real.exp_lt_one_iff]; linarith
  have h12 : Real.exp (-s + e) ≤ Real.exp (-e) := Real.exp_le_exp.2 (by rw [hedef]; linarith)
  have := key _ _ h1 h12 h2
  rw [← Real.exp_sub, Real.log_exp] at this
  have hLt : L < -e - (-s + e) := by rw [hedef]; linarith
  have : d ^ 2 * L < 8 * π ^ 2 := lt_of_lt_of_le (mul_lt_mul_of_pos_left hLt hd2) this
  rw [hLd, mul_div_cancel₀ _ hd2.ne'] at this
  exact lt_irrefl _ this

end IGBlueprint.Piece

namespace IGBlueprint.Piece
open IGBlueprint Metric Real

lemma abs_log_le_two_mul {m x : ℝ} (hm : |m - 1| ≤ x) (hx : x ≤ 1/2) : |Real.log m| ≤ 2 * x := by
  obtain ⟨h1, h2⟩ := abs_le.1 hm
  have hm0 : 0 < m := by linarith
  have a := Real.log_le_sub_one_of_pos hm0
  have b := Real.one_sub_inv_le_log_of_pos hm0
  have c : -(2 * x) ≤ 1 - m⁻¹ := by
    have e : 1 - m⁻¹ = (m - 1) / m := by field_simp
    have hx0 : 0 ≤ x := (abs_nonneg _).trans hm
    rw [e, le_div_iff₀ hm0]
    nlinarith
  rw [abs_le]
  exact ⟨c.trans b, a.trans (by linarith)⟩

lemma abs_integral_sub_le {q : ℝ → ℝ} (hq : Continuous q) {c e : ℝ}
    (h : ∀ θ, |q θ - c| ≤ e) : |(∫ θ in (0:ℝ)..2*π, q θ) - 2 * π * c| ≤ 2 * π * e := by
  have h1 : (∫ θ in (0:ℝ)..2*π, q θ) - 2 * π * c = ∫ θ in (0:ℝ)..2*π, (q θ - c) := by
    rw [intervalIntegral.integral_sub (hq.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  rw [h1, ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := e) fun θ _ => ?_).trans_eq ?_
  · rw [Real.norm_eq_abs]; exact h θ
  · rw [sub_zero, abs_of_pos (by positivity), mul_comm]

/-- A set whose complement component at infinity is given by an exterior chart of capacity `eᵗ`
and which lies in the disc of radius `δ` has `eᵗ ≤ δ`. -/
lemma capacity_le {T : Set ℂ} {t δ : ℝ} {f : SphereMap} (hf : reciprocalDisk T t f)
    (hT : (0:ℂ) ∈ T) (hδ : 0 < δ) (h : ∀ y ∈ T, ‖y‖ ≤ δ) : Real.exp t ≤ δ := by
  set ψ := Lib.N74_1Ray.recip f with hψ
  have hψd : DifferentiableOn ℂ ψ (ball 0 1) := Lib.N74_1Ray.differentiableOn_recip hf hT
  have hψi : InjOn ψ (ball 0 1) := Lib.N74_1Ray.injOn_recip hf hT
  have hψ0 : ψ 0 = 0 := Lib.N74_1Ray.recip_zero hf
  have h0m : (0:ℂ) ∈ ball (0:ℂ) 1 := mem_ball_self one_pos
  obtain ⟨hop, -, hχd⟩ := inv_holo isOpen_ball (convex_ball _ _).isPreconnected hψd hψi
  set χ := Function.invFunOn ψ (ball 0 1) with hχ
  have hsub : ball (0:ℂ) δ⁻¹ ⊆ ψ '' ball 0 1 := by
    intro w hw
    rcases eq_or_ne w 0 with rfl | hw0
    · exact ⟨0, h0m, hψ0⟩
    have hy : δ < ‖w⁻¹‖ := by
      rw [norm_inv, lt_inv_comm₀ hδ (norm_pos_iff.2 hw0)]
      exact mem_ball_zero_iff.1 hw
    have hu : pt w⁻¹ ∈ unboundedComp T := by
      set S : Set Sph := (fun u : ℝ => pt ((u:ℂ) * w⁻¹)) '' Ici 1 with hS
      have hSp : IsPreconnected S :=
        isPreconnected_Ici.image _ (OnePoint.continuous_coe.comp
          (Complex.continuous_ofReal.mul continuous_const)).continuousOn
      have hcl : pole ∈ closure S := by
        have h1 : Tendsto (fun u : ℝ => (u:ℂ) * w⁻¹) atTop (cocompact ℂ) := by
          rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
          have h2 : Tendsto (fun u : ℝ => u * ‖w⁻¹‖) atTop atTop :=
            tendsto_id.atTop_mul_const (lt_trans hδ hy)
          refine h2.congr' ?_
          filter_upwards [eventually_ge_atTop (0:ℝ)] with u hu
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hu]
        have h3 : Tendsto (fun u : ℝ => pt ((u:ℂ) * w⁻¹)) atTop (𝓝 pole) := by
          have := (OnePoint.tendsto_coe_infty (X := ℂ)).comp
            (show Tendsto (fun u : ℝ => (u:ℂ) * w⁻¹) atTop (coclosedCompact ℂ) by
              rwa [coclosedCompact_eq_cocompact])
          exact this
        exact mem_closure_of_tendsto h3 (by
          filter_upwards [eventually_ge_atTop (1:ℝ)] with u hu using ⟨u, hu, rfl⟩)
      have hP : IsPreconnected (insert pole S) :=
        hSp.subset_closure (subset_insert _ _) (insert_subset hcl subset_closure)
      have hsubc : insert pole S ⊆ (pt '' T)ᶜ := by
        refine insert_subset ?_ ?_
        · rintro ⟨y, -, hy'⟩; exact OnePoint.coe_ne_infty y hy'
        · rintro _ ⟨u, hu, rfl⟩ ⟨y, hyT, he⟩
          have he' : y = (u:ℂ) * w⁻¹ := OnePoint.coe_injective he
          have h1 := h y hyT
          rw [he', norm_mul, Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans hu)] at h1
          have : ‖w⁻¹‖ ≤ u * ‖w⁻¹‖ := le_mul_of_one_le_left (norm_nonneg _) hu
          linarith
      refine hP.subset_connectedComponentIn (mem_insert _ _) hsubc (mem_insert_of_mem _ ?_)
      exact ⟨1, mem_Ici.2 le_rfl, by simp⟩
    obtain ⟨x, ⟨ξ, hξ, rfl⟩, hx⟩ := hf.1.1.2.2.1.surjOn hu
    refine ⟨ξ, hξ, ?_⟩
    rw [hψ, Lib.N74_1Ray.recip_apply, hx]
    show (w⁻¹)⁻¹ = w
    rw [inv_inv]
  have hχm : MapsTo χ (ball 0 δ⁻¹) (ball 0 1) := fun w hw => Function.invFunOn_mem (hsub hw)
  have hχr : ∀ w ∈ ball (0:ℂ) δ⁻¹, ψ (χ w) = w := fun w hw => Function.invFunOn_eq (hsub hw)
  have hχ0 : χ 0 = 0 := by
    conv_lhs => rw [← hψ0]
    exact hψi.leftInvOn_invFunOn h0m
  have h0d : (0:ℂ) ∈ ball (0:ℂ) δ⁻¹ := mem_ball_self (inv_pos.2 hδ)
  have hder : deriv χ 0 = (Real.exp t : ℂ) := by
    have h1 : HasDerivAt χ (deriv χ 0) 0 :=
      ((hχd.mono hsub).differentiableAt (isOpen_ball.mem_nhds h0d)).hasDerivAt
    have h2 : HasDerivAt ψ (deriv ψ 0) (χ 0) := by
      rw [hχ0]; exact (hψd.differentiableAt (ball_mem_nhds _ one_pos)).hasDerivAt
    have h3 := h2.comp 0 h1
    have h4 : HasDerivAt (ψ ∘ χ) 1 0 := (hasDerivAt_id 0).congr_of_eventuallyEq (by
      filter_upwards [isOpen_ball.mem_nhds h0d] with y hy using hχr y hy)
    have h5 := h3.unique h4
    have h6 : deriv ψ 0 = (Real.exp (-t) : ℂ) := hf.2.2
    rw [h6] at h5
    rw [eq_inv_of_mul_eq_one_right h5, ← Complex.ofReal_inv, ← Real.exp_neg, neg_neg]
  have := Complex.norm_deriv_le_div_of_mapsTo_ball (f := χ) (c := 0) (R₁ := δ⁻¹) (R₂ := 1)
    (hχd.mono hsub) (fun w hw => by rw [hχ0]; exact ball_subset_closedBall (hχm hw)) (inv_pos.2 hδ)
  rw [hder, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, one_div, inv_inv] at this
  exact this

theorem main_est {φ : ℂ → ℂ} {V : Set ℂ} (hφ : DifferentiableOn ℂ φ (ball 0 1))
    (hb : BijOn φ (ball 0 1) V) (h0 : φ 0 = 0) :
    ∃ c s₀ : ℝ, 0 < c ∧ ∀ (s t : ℝ) (T K : Set ℂ) (f : SphereMap) (F : ℂ → ℂ), s₀ ≤ s → 0 < s →
      reciprocalDisk T t f → (0:ℂ) ∈ T → IsPreconnected T →
      (∀ z, pt z ∉ unboundedComp T ↔ z ∈ K) → K ⊆ V → IsCompact K →
      DifferentiableOn ℂ F (AnnularCut.ring s) → BijOn F (AnnularCut.ring s) (V \ K) →
      Tendsto (fun x : ℝ => ‖Function.invFunOn φ (ball 0 1) (F x)‖) (𝓝[<] 1) (𝓝 1) →
      |s + t - Real.log ‖deriv φ 0‖| ≤ c * Real.exp t := by
  have h0m : (0:ℂ) ∈ ball (0:ℂ) 1 := mem_ball_self one_pos
  obtain ⟨hop, hgc, hgd⟩ := inv_holo isOpen_ball (convex_ball _ _).isPreconnected hφ hb.injOn
  rw [hb.image_eq] at hgc hgd
  set g := Function.invFunOn φ (ball 0 1) with hg
  have hVo : IsOpen V := hb.image_eq ▸ hop _ Subset.rfl isOpen_ball
  have hgm : MapsTo g V (ball 0 1) := by
    rw [← hb.image_eq]; exact fun w hw => Function.invFunOn_mem hw
  have hgr : ∀ y ∈ V, φ (g y) = y := by
    rw [← hb.image_eq]; exact fun w hw => Function.invFunOn_eq hw
  have hgl : ∀ a ∈ ball (0:ℂ) 1, g (φ a) = a := fun a ha => hb.injOn.leftInvOn_invFunOn ha
  have hgi : InjOn g V := fun a ha b hb' h => by rw [← hgr a ha, ← hgr b hb', h]
  have h0V : (0:ℂ) ∈ V := h0 ▸ hb.mapsTo h0m
  have hg0 : g 0 = 0 := by
    conv_lhs => rw [← h0]
    exact hgl 0 h0m
  have hR : deriv φ 0 ≠ 0 := QuantumZipper.CA.deriv_ne_zero_of_injOn isOpen_ball hφ hb.injOn h0m
  have hg' : deriv g 0 = (deriv φ 0)⁻¹ := by
    have h1 : HasDerivAt g (deriv g 0) 0 := (hgd.differentiableAt (hVo.mem_nhds h0V)).hasDerivAt
    have h2 : HasDerivAt φ (deriv φ 0) (g 0) := by
      rw [hg0]; exact (hφ.differentiableAt (ball_mem_nhds _ one_pos)).hasDerivAt
    have h3 := h2.comp 0 h1
    have h4 : HasDerivAt (φ ∘ g) 1 0 := (hasDerivAt_id 0).congr_of_eventuallyEq (by
      filter_upwards [hVo.mem_nhds h0V] with y hy using hgr y hy)
    exact eq_inv_of_mul_eq_one_right (h3.unique h4)
  set k := dslope g 0 with hk
  have hkd : DifferentiableOn ℂ k V := (Complex.differentiableOn_dslope (hVo.mem_nhds h0V)).2 hgd
  have hk0 : ∀ y ∈ V, k y ≠ 0 := by
    intro y hy
    rcases eq_or_ne y 0 with rfl | hne
    · rw [hk, dslope_same, hg']; exact inv_ne_zero hR
    · rw [hk, dslope_of_ne _ hne, slope_def_field, hg0, sub_zero, sub_zero]
      exact div_ne_zero (fun h => hne (hgi hy h0V (h.trans hg0.symm))) hne
  have hgk : ∀ y, g y = y * k y := fun y => by
    have := sub_smul_dslope g 0 y
    rw [hg0, sub_zero, sub_zero, smul_eq_mul, ← hk] at this
    exact this.symm
  obtain ⟨C₁, r₁, hC₁, hr₁, hlk⟩ : ∃ C₁ r₁ : ℝ, 0 ≤ C₁ ∧ 0 < r₁ ∧ ∀ y : ℂ, ‖y‖ < r₁ →
      |Real.log ‖k y‖ + Real.log ‖deriv φ 0‖| ≤ C₁ * ‖y‖ := by
    have hd : DifferentiableAt ℝ (fun y => Real.log ‖k y‖) 0 :=
      (((hkd.differentiableAt (hVo.mem_nhds h0V)).restrictScalars ℝ).norm ℝ (hk0 0 h0V)).log
        (norm_ne_zero_iff.2 (hk0 0 h0V))
    obtain ⟨C, hC, h⟩ := hd.hasFDerivAt.isBigO_sub.exists_pos
    rw [Asymptotics.IsBigOWith, Metric.eventually_nhds_iff] at h
    obtain ⟨r, hr, h⟩ := h
    refine ⟨C, r, hC.le, hr, fun y hy => ?_⟩
    have := h (show dist y 0 < r by rwa [dist_zero_right])
    have e : Real.log ‖k 0‖ = -Real.log ‖deriv φ 0‖ := by
      rw [hk, dslope_same, hg', norm_inv, Real.log_inv]
    rwa [e, sub_neg_eq_add, sub_zero, Real.norm_eq_abs] at this
  obtain ⟨ρ₀, hρ₀, hρ⟩ : ∃ ρ₀ > 0, ball (0:ℂ) ρ₀ ⊆ φ '' ball 0 (1/2) := by
    have ho := hop (ball 0 (1/2)) (ball_subset_ball (by norm_num)) isOpen_ball
    exact Metric.isOpen_iff.1 ho 0 ⟨0, mem_ball_self (by norm_num), h0⟩
  set δ := min (r₁/8) (ρ₀/32) with hδ
  have hδ0 : 0 < δ := lt_min (by linarith) (by linarith)
  obtain ⟨d, hd, hd1, hcont⟩ : ∃ d > 0, d ≤ 1 ∧ ∀ w : ℂ, ‖w‖ < d → ‖φ w‖ ≤ δ := by
    have := (hφ.differentiableAt (ball_mem_nhds _ one_pos)).continuousAt
    rw [Metric.continuousAt_iff] at this
    obtain ⟨d, hd, h⟩ := this δ hδ0
    refine ⟨min d 1, lt_min hd one_pos, min_le_right _ _, fun w hw => ?_⟩
    have := h (show dist w 0 < d by rw [dist_zero_right]; exact hw.trans_le (min_le_left _ _))
    rw [h0, dist_zero_right] at this
    exact this.le
  refine ⟨4 * C₁ + 10/ρ₀ + 1, 8 * π^2 / d^2 + 1, by positivity, ?_⟩
  intro s t T K f F hs hs0 hf h0T hTc hK hKV hKc hFd hFb hlim
  set A := AnnularCut.ring s with hA
  have hAo : IsOpen A := ring_isOpen s
  have he : Real.exp (-s) < 1 := by rw [Real.exp_lt_one_iff]; linarith
  have hTK : T ⊆ K := fun z hz =>
    (hK z).1 fun h => connectedComponentIn_subset _ _ h (mem_image_of_mem pt hz)
  have h0K : (0:ℂ) ∈ K := hTK h0T
  have hTV : T ⊆ V := hTK.trans hKV
  have hFm : MapsTo F A (V \ K) := hFb.mapsTo
  have hF0 : ∀ z ∈ A, F z ≠ 0 := fun z hz h => (hFm hz).2 (h ▸ h0K)
  obtain ⟨ρ₁, hρ₁h, hρ₁1, hρ₁⟩ : ∃ ρ₁ : ℝ, 1/2 ≤ ρ₁ ∧ ρ₁ < 1 ∧ ∀ y ∈ K, ‖g y‖ < ρ₁ := by
    obtain ⟨y0, hy0, hmax⟩ := hKc.exists_isMaxOn ⟨0, h0K⟩ (hgc.mono hKV).norm
    have h1 : ‖g y0‖ < 1 := mem_ball_zero_iff.1 (hgm (hKV hy0))
    have h2 : max ‖g y0‖ (1/2) < 1 := max_lt h1 (by norm_num)
    refine ⟨(max ‖g y0‖ (1/2) + 1)/2, ?_, by linarith, fun y hy => ?_⟩
    · linarith [le_max_right ‖g y0‖ (1/2)]
    · have : ‖g y‖ ≤ ‖g y0‖ := hmax hy
      linarith [le_max_left ‖g y0‖ (1/2)]
  obtain ⟨-, hFic, -⟩ := inv_holo hAo (ring_preconnected s) hFd hFb.injOn
  rw [hFb.image_eq] at hFic
  have hprop : ∀ Y : Set ℂ, IsCompact Y → Y ⊆ V \ K → ∃ a b : ℝ, Real.exp (-s) < a ∧ b < 1 ∧
      ∀ z ∈ A, F z ∈ Y → a ≤ ‖z‖ ∧ ‖z‖ ≤ b := by
    intro Y hY hYs
    have hZ : IsCompact (Function.invFunOn F A '' Y) := hY.image_of_continuousOn (hFic.mono hYs)
    have hZA : Function.invFunOn F A '' Y ⊆ A := by
      rintro _ ⟨y, hy, rfl⟩
      exact Function.invFunOn_mem (show y ∈ F '' A by rw [hFb.image_eq]; exact hYs hy)
    have hmem : ∀ z ∈ A, F z ∈ Y → z ∈ Function.invFunOn F A '' Y := fun z hz h =>
      ⟨F z, h, hFb.injOn.leftInvOn_invFunOn hz⟩
    rcases (Function.invFunOn F A '' Y).eq_empty_or_nonempty with h | hne
    · refine ⟨(Real.exp (-s) + 1)/2, 0, by linarith, one_pos, fun z hz hy => ?_⟩
      have := hmem z hz hy
      rw [h] at this
      exact this.elim
    · obtain ⟨z1, hz1, hmin⟩ := hZ.exists_isMinOn hne continuous_norm.continuousOn
      obtain ⟨z2, hz2, hmax⟩ := hZ.exists_isMaxOn hne continuous_norm.continuousOn
      exact ⟨‖z1‖, ‖z2‖, (hZA hz1).1, (hZA hz2).2, fun z hz h =>
        ⟨hmin (hmem z hz h), hmax (hmem z hz h)⟩⟩
  have hφc : ∀ σ : ℝ, σ < 1 → ∀ S ⊆ closedBall (0:ℂ) σ, IsCompact S → IsCompact (φ '' S) :=
    fun σ hσ S hS hSc => hSc.image_of_continuousOn
      (hφ.continuousOn.mono (hS.trans (closedBall_subset_ball hσ)))
  have hlevel : ∀ σ : ℝ, ρ₁ ≤ σ → σ < 1 → φ '' sphere (0:ℂ) σ ⊆ V \ K := by
    rintro σ hσ hσ1 _ ⟨w, hw, rfl⟩
    have hw' : ‖w‖ = σ := mem_sphere_zero_iff_norm.1 hw
    have hwb : w ∈ ball (0:ℂ) 1 := mem_ball_zero_iff.2 (hw'.symm ▸ hσ1)
    refine ⟨hb.mapsTo hwb, fun hK' => ?_⟩
    have := hρ₁ _ hK'
    rw [hgl w hwb, hw'] at this
    linarith
  have hgFc : ContinuousOn (fun w => ‖g (F w)‖) A :=
    (hgc.comp hFd.continuousOn fun w hw => (hFm hw).1).norm
  have hne_level : ∀ σ : ℝ, ∀ w ∈ A, ‖g (F w)‖ = σ → F w ∈ φ '' sphere (0:ℂ) σ := fun σ w hw h =>
    ⟨g (F w), mem_sphere_zero_iff_norm.2 h, hgr _ (hFm hw).1⟩
  have hout : ∀ ρ < 1, ∃ b < 1, ∀ z ∈ A, b < ‖z‖ → ρ < ‖g (F z)‖ := by
    intro ρ hρ'
    set σ := max ρ ρ₁ with hσ
    have hσ1 : σ < 1 := max_lt hρ' hρ₁1
    have hσρ : ρ₁ ≤ σ := le_max_right _ _
    obtain ⟨a, b, ha, hb1, h⟩ := hprop _ (hφc σ hσ1 _ sphere_subset_closedBall (isCompact_sphere _ _))
      (hlevel σ hσρ hσ1)
    set b' := max b ((Real.exp (-s) + 1)/2) with hb'
    have hb'1 : b' < 1 := max_lt hb1 (by linarith)
    have hb'0 : Real.exp (-s) < b' := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    refine ⟨b', hb'1, fun z hz hzb => ?_⟩
    set W := {w : ℂ | b' < ‖w‖ ∧ ‖w‖ < 1} with hW
    have hWp : IsPreconnected W := subring_preconnected ((Real.exp_pos _).trans hb'0) one_pos
    have hWA : W ⊆ A := fun w hw => ⟨hb'0.trans hw.1, hw.2⟩
    have hne : ∀ w ∈ W, ‖g (F w)‖ ≠ σ := by
      intro w hw h'
      have := (h w (hWA hw) (hne_level σ w (hWA hw) h')).2
      exact absurd this (not_le.2 (lt_of_le_of_lt (le_max_left _ _) hw.1))
    obtain ⟨w0, hw0, hw0σ⟩ : ∃ w ∈ W, σ < ‖g (F w)‖ := by
      have h1 : ∀ᶠ x : ℝ in 𝓝[<] 1, σ < ‖g (F x)‖ := hlim.eventually_const_lt hσ1
      have h2 : ∀ᶠ x : ℝ in 𝓝[<] 1, x ∈ Ioo b' 1 := Ioo_mem_nhdsLT hb'1
      obtain ⟨x, hx1, hx2⟩ := (h1.and h2).exists
      have : ‖(x:ℂ)‖ = x := by
        rw [Complex.norm_real, Real.norm_of_nonneg (((Real.exp_pos _).trans hb'0).trans hx2.1).le]
      exact ⟨x, ⟨by rw [this]; exact hx2.1, by rw [this]; exact hx2.2⟩, hx1⟩
    refine lt_of_le_of_lt (le_max_left ρ ρ₁) (lt_of_not_ge fun hle => ?_)
    obtain ⟨w, hw, h'⟩ := hWp.intermediate_value (show z ∈ W from ⟨hzb, hz.2⟩) hw0
      (hgFc.mono hWA) ⟨hle, hw0σ.le⟩
    exact hne w hw h'
  set σ₀ := (ρ₁ + 1)/2 with hσ₀
  have hσ₀1 : σ₀ < 1 := by rw [hσ₀]; linarith
  have hσ₀ρ : ρ₁ < σ₀ := by rw [hσ₀]; linarith
  have hin : ∀ ε > 0, ∃ a, Real.exp (-s) < a ∧ a < 1 ∧ ∀ z ∈ A, ‖z‖ < a →
      F z ∈ thickening ε K := by
    intro ε hε
    set Y := φ '' closedBall (0:ℂ) σ₀ \ thickening ε K with hY
    have hYc : IsCompact Y :=
      (hφc σ₀ hσ₀1 _ Subset.rfl (isCompact_closedBall _ _)).diff isOpen_thickening
    have hYs : Y ⊆ V \ K := by
      rintro _ ⟨⟨w, hw, rfl⟩, hy⟩
      exact ⟨hb.mapsTo (closedBall_subset_ball hσ₀1 hw),
        fun h => hy (self_subset_thickening hε K h)⟩
    obtain ⟨a1, b1, ha1, hb1, h1⟩ := hprop Y hYc hYs
    obtain ⟨a2, b2, ha2, hb2, h2⟩ := hprop _
      (hφc σ₀ hσ₀1 _ sphere_subset_closedBall (isCompact_sphere _ _)) (hlevel σ₀ hσ₀ρ.le hσ₀1)
    set a := min (min a1 a2) ((Real.exp (-s) + 1)/2) with ha
    have ha0 : Real.exp (-s) < a := lt_min (lt_min ha1 ha2) (by linarith)
    have ha1' : a < 1 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    refine ⟨a, ha0, ha1', fun z hz hza => ?_⟩
    set W := {w : ℂ | Real.exp (-s) < ‖w‖ ∧ ‖w‖ < a} with hW
    have hWp : IsPreconnected W := subring_preconnected (Real.exp_pos _) ((Real.exp_pos _).trans ha0)
    have hWA : W ⊆ A := fun w hw => ⟨hw.1, hw.2.trans ha1'⟩
    have hne : ∀ w ∈ W, ‖g (F w)‖ ≠ σ₀ := by
      intro w hw h'
      have := (h2 w (hWA hw) (hne_level σ₀ w (hWA hw) h')).1
      exact absurd this (not_le.2 (hw.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))))
    obtain ⟨w0, hw0, hw0σ⟩ : ∃ w ∈ W, ‖g (F w)‖ < σ₀ := by
      obtain ⟨b0, hb0, hb0'⟩ := hout σ₀ hσ₀1
      set C := {w : ℂ | a ≤ ‖w‖ ∧ ‖w‖ ≤ max b0 a} with hC
      have hCA : C ⊆ A := fun w hw =>
        ⟨ha0.trans_le hw.1, hw.2.trans_lt (max_lt hb0 ha1')⟩
      have hCc : IsCompact C := by
        refine (isCompact_closedBall (0:ℂ) (max b0 a)).of_isClosed_subset
          ((isClosed_le continuous_const continuous_norm).inter
            (isClosed_le continuous_norm continuous_const)) fun w hw => ?_
        exact mem_closedBall_zero_iff.2 hw.2
      have hFC : IsCompact (F '' C) := hCc.image_of_continuousOn (hFd.continuousOn.mono hCA)
      have hKne : (frontier K).Nonempty := by
        refine nonempty_frontier_iff.2 ⟨⟨0, h0K⟩, fun h => ?_⟩
        exact (noncompact_univ ℂ) (h ▸ hKc)
      obtain ⟨k1, hk1⟩ := hKne
      have hk1K : k1 ∈ K := hKc.isClosed.frontier_subset hk1
      set N := (V ∩ g ⁻¹' ball 0 σ₀) \ F '' C with hN
      have hNo : IsOpen N :=
        (hgc.isOpen_inter_preimage hVo isOpen_ball).sdiff hFC.isClosed
      have hk1N : k1 ∈ N := by
        refine ⟨⟨hKV hk1K, mem_ball_zero_iff.2 ((hρ₁ _ hk1K).trans hσ₀ρ)⟩, ?_⟩
        rintro ⟨w, hw, h'⟩
        exact (hFm (hCA hw)).2 (h' ▸ hk1K)
      have hk1c : k1 ∈ closure Kᶜ := by
        rw [frontier_eq_closure_inter_closure] at hk1
        exact hk1.2
      obtain ⟨y, hyN, hyK⟩ := mem_closure_iff.1 hk1c N hNo hk1N
      obtain ⟨w, hwA, rfl⟩ := hFb.surjOn (show y ∈ V \ K from ⟨hyN.1.1, hyK⟩)
      have hσw : ‖g (F w)‖ < σ₀ := mem_ball_zero_iff.1 hyN.1.2
      refine ⟨w, ⟨hwA.1, ?_⟩, hσw⟩
      by_contra hcon
      rw [not_lt] at hcon
      rcases le_or_gt ‖w‖ (max b0 a) with h' | h'
      · exact hyN.2 ⟨w, ⟨hcon, h'⟩, rfl⟩
      · exact lt_asymm hσw (hb0' w hwA (lt_of_le_of_lt (le_max_left _ _) h'))
    have hlt : ‖g (F z)‖ < σ₀ := by
      refine lt_of_not_ge fun hle => ?_
      obtain ⟨w, hw, h'⟩ := hWp.intermediate_value hw0 (show z ∈ W from ⟨hz.1, hza⟩)
        (hgFc.mono hWA) ⟨hw0σ.le, hle⟩
      exact hne w hw h'
    by_contra hcon
    have hFY : F z ∈ Y :=
      ⟨⟨g (F z), mem_closedBall_zero_iff.2 hlt.le, hgr _ (hFm hz).1⟩, hcon⟩
    exact absurd (h1 z hz hFY).1 (not_le.2 (hza.trans_le ((min_le_left _ _).trans (min_le_left _ _))))
  -- the exterior chart
  set ψ := Lib.N74_1Ray.recip f with hψ
  have hψd : DifferentiableOn ℂ ψ (ball 0 1) := Lib.N74_1Ray.differentiableOn_recip hf h0T
  have hψi : InjOn ψ (ball 0 1) := Lib.N74_1Ray.injOn_recip hf h0T
  have hψ0 : ψ 0 = 0 := Lib.N74_1Ray.recip_zero hf
  obtain ⟨-, -, hχd⟩ := inv_holo isOpen_ball (convex_ball _ _).isPreconnected hψd hψi
  set χ := Function.invFunOn ψ (ball 0 1) with hχ
  have hχf : ∀ y ∉ K, y⁻¹ ∈ ψ '' ball 0 1 ∧ χ y⁻¹ ∈ ball (0:ℂ) 1 ∧ χ y⁻¹ ≠ 0 ∧
      ψ (χ y⁻¹) = y⁻¹ ∧ f (pt (χ y⁻¹)) = pt y := by
    intro y hy
    have hu : pt y ∈ unboundedComp T := by
      by_contra h
      exact hy ((hK y).1 h)
    obtain ⟨x, ⟨ξ, hξ, rfl⟩, hx⟩ := hf.1.1.2.2.1.surjOn hu
    have hψξ : ψ ξ = y⁻¹ := by
      rw [hψ, Lib.N74_1Ray.recip_apply, hx]
      rfl
    have hχξ : χ y⁻¹ = ξ := by rw [← hψξ]; exact hψi.leftInvOn_invFunOn hξ
    have hy0 : y ≠ 0 := fun h => hy (h ▸ h0K)
    have hξ0 : ξ ≠ 0 := by
      intro h
      rw [h, hψ0] at hψξ
      exact inv_ne_zero hy0 hψξ.symm
    rw [hχξ]
    exact ⟨⟨ξ, hξ, hψξ⟩, hξ, hξ0, hψξ, hx⟩
  obtain ⟨hext1, hext2⟩ := Lib.KoebeAreaBound.exterior_estimates hf h0T
  have hKsub : ∀ y ∈ K, ‖y‖ ≤ 4 * Real.exp t := fun y hy => hext1 y ((hK y).2 hy)
  set M : ℂ → ℂ := fun ξ => (Real.exp t : ℂ) * dslope ψ 0 ξ with hM
  have hMd : DifferentiableOn ℂ M (ball 0 1) :=
    ((Complex.differentiableOn_dslope (ball_mem_nhds _ one_pos)).2 hψd).const_mul _
  have hψk : ∀ ξ, ψ ξ = ξ * dslope ψ 0 ξ := fun ξ => by
    have := sub_smul_dslope ψ 0 ξ
    rw [hψ0, sub_zero, sub_zero, smul_eq_mul] at this
    exact this.symm
  have hM0 : ∀ ξ ∈ ball (0:ℂ) 1, M ξ ≠ 0 := by
    intro ξ hξ
    refine mul_ne_zero (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne') ?_
    rcases eq_or_ne ξ 0 with rfl | hne
    · have : deriv ψ 0 = (Real.exp (-t) : ℂ) := hf.2.2
      rw [dslope_same, this]
      exact Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'
    · intro h
      have h1 := hψk ξ
      rw [h, mul_zero, ← hψ0] at h1
      exact hne (hψi hξ (mem_ball_self one_pos) h1)
  set β : ℂ → ℂ := fun z => χ (F z)⁻¹ with hβ
  have hβm : MapsTo β A (ball 0 1) := fun z hz => (hχf _ (hFm hz).2).2.1
  have hβd : DifferentiableOn ℂ β A :=
    hχd.comp (hFd.inv hF0) fun z hz => (hχf _ (hFm hz).2).1
  have hMβ : ∀ z ∈ A, M (β z) * F z * β z = (Real.exp t : ℂ) := by
    intro z hz
    have h1 : ψ (β z) = (F z)⁻¹ := (hχf _ (hFm hz).2).2.2.2.1
    rw [hψk] at h1
    have h2 : β z * dslope ψ 0 (β z) * F z = 1 := by rw [h1, inv_mul_cancel₀ (hF0 z hz)]
    calc M (β z) * F z * β z = (Real.exp t : ℂ) * (β z * dslope ψ 0 (β z) * F z) := by
          simp only [hM]; ring
      _ = _ := by rw [h2, mul_one]
  -- the winding number of `F` around zero is one
  have hwind : ∀ r, Real.exp (-s) < r → r < 1 →
      (∮ z in C(0, r), deriv F z / F z) = 2 * π * Complex.I := by
    set z₀ : ℂ := (((Real.exp (-s) + 1)/2 : ℝ) : ℂ) with hz₀
    have hnz₀ : ‖z₀‖ = (Real.exp (-s) + 1)/2 := by
      rw [hz₀, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hz₀A : z₀ ∈ A := ⟨by rw [hnz₀]; linarith, by rw [hnz₀]; linarith⟩
    set p := F z₀ with hp
    have hpVK : p ∈ V \ K := hFm hz₀A
    set ξp := β z₀ with hξp
    have hξp1 : ξp ∈ ball (0:ℂ) 1 := hβm hz₀A
    have hξp0 : ξp ≠ 0 := (hχf p hpVK.2).2.2.1
    have hfp : f (pt ξp) = pt p := (hχf p hpVK.2).2.2.2.2
    obtain ⟨B, hB0, hB⟩ : ∃ B : ℝ, 0 ≤ B ∧ ∀ y ∈ K, ‖y‖ ≤ B :=
      ⟨4 * Real.exp t, by positivity, hKsub⟩
    have hξpn : 0 < ‖ξp‖ := norm_pos_iff.2 hξp0
    set u0 := min 1 (Real.exp t / (‖ξp‖ * (B + 2 + 5 * Real.exp t))) with hu0
    have hu00 : 0 < u0 := lt_min one_pos (by positivity)
    have hu01 : u0 ≤ 1 := min_le_left _ _
    set γ : ℝ → ℂ := fun u => (ψ ((u:ℂ) * ξp))⁻¹ with hγ
    have hsmall : ∀ u ∈ Icc u0 1, (u:ℂ) * ξp ∈ ball (0:ℂ) 1 ∧ (u:ℂ) * ξp ≠ 0 := by
      intro u hu
      have hu' : 0 < u := hu00.trans_le hu.1
      refine ⟨?_, mul_ne_zero (Complex.ofReal_ne_zero.2 hu'.ne') hξp0⟩
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hu'.le]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hu.2) (mem_ball_zero_iff.1 hξp1)
    have hψne : ∀ ξ ∈ ball (0:ℂ) 1, ξ ≠ 0 → ψ ξ ≠ 0 := fun ξ hξ h h' =>
      h (hψi hξ (mem_ball_self one_pos) (h'.trans hψ0.symm))
    have hγK : ∀ u ∈ Icc u0 1, γ u ∉ K := by
      intro u hu h
      obtain ⟨h1, h2⟩ := hsmall u hu
      have hmem := Lib.N74_1Ray.mem_of_mem_D hf (z := (u:ℂ) * ξp) h1
      have hne : f (pt ((u:ℂ) * ξp)) ≠ pole := fun hc => by
        have := hf.1.1.2.2.1.injOn (mem_image_of_mem pt h1)
          (mem_image_of_mem pt (mem_ball_self one_pos)) (hc.trans hf.2.1.symm)
        exact h2 (OnePoint.coe_injective this)
      have he : f (pt ((u:ℂ) * ξp)) = pt (γ u) := by
        have : γ u = value (f (pt ((u:ℂ) * ξp))) := by
          simp only [hγ, hψ, Lib.N74_1Ray.recip_apply, inv_inv]
        rw [this, Lib.N17_2Chart.pt_value hne]
      rw [he] at hmem
      exact (hK _).2 h hmem
    have hγc : ContinuousOn γ (Icc u0 1) :=
      (hψd.continuousOn.comp (Complex.continuous_ofReal.mul continuous_const).continuousOn
        fun u hu => (hsmall u hu).1).inv₀ fun u hu => hψne _ (hsmall u hu).1 (hsmall u hu).2
    set Γ := γ '' Icc u0 1 with hΓ
    have hΓc : IsCompact Γ := isCompact_Icc.image_of_continuousOn hγc
    have hΓp : IsPreconnected Γ := isPreconnected_Icc.image _ hγc
    have hpΓ : p ∈ Γ := by
      refine ⟨1, ⟨hu01, le_rfl⟩, ?_⟩
      simp only [hγ, Complex.ofReal_one, one_mul, hψ, Lib.N74_1Ray.recip_apply, hfp, inv_inv]
      rfl
    have hqΓ : γ u0 ∈ Γ := ⟨u0, ⟨le_rfl, hu01⟩, rfl⟩
    have hq : B + 1 < ‖γ u0‖ := by
      obtain ⟨h1, h2⟩ := hsmall u0 ⟨le_rfl, hu01⟩
      have h3 := hext2 _ (subset_closure h1) h2
      have h4 : value (f (pt ((u0:ℂ) * ξp))) = γ u0 := by
        simp only [hγ, hψ, Lib.N74_1Ray.recip_apply, inv_inv]
      rw [h4] at h3
      have h5 : ‖(Real.exp t : ℂ) / ((u0:ℂ) * ξp)‖ = Real.exp t / (u0 * ‖ξp‖) := by
        rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg hu00.le]
      have h6 := norm_sub_norm_le ((Real.exp t : ℂ) / ((u0:ℂ) * ξp)) (γ u0)
      rw [h5, norm_sub_rev] at h6
      have h7 : B + 2 + 5 * Real.exp t ≤ Real.exp t / (u0 * ‖ξp‖) := by
        have h8 : u0 * (‖ξp‖ * (B + 2 + 5 * Real.exp t)) ≤ Real.exp t :=
          (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
        rw [le_div_iff₀ (mul_pos hu00 hξpn)]
        linarith
      linarith
    obtain ⟨ε, hε, hεΓ⟩ := hKc.exists_thickening_subset_open hΓc.isClosed.isOpen_compl
      (fun y hy h => by
        obtain ⟨u, hu, rfl⟩ := h
        exact hγK u hu hy)
    set ε1 := min ε 1 with hε1
    obtain ⟨a, ha0, ha1, hain⟩ := hin ε1 (lt_min hε one_pos)
    obtain ⟨r1, hr1a, hr1b⟩ := exists_between (lt_min ha0 hz₀A.1)
    have hr11 : r1 < 1 := hr1b.trans_le ((min_le_left _ _).trans ha1.le)
    have hr1s := sphere_subset_ring (s := s) hr1a hr11
    have hnear : ∀ z ∈ sphere (0:ℂ) r1, F z ∈ thickening ε1 K := fun z hz =>
      hain z (hr1s hz) (by
        rw [mem_sphere_zero_iff_norm.1 hz]; exact hr1b.trans_le (min_le_left _ _))
    have hr10 : 0 ≤ r1 := ((Real.exp_pos _).trans hr1a).le
    have h1 : (∮ z in C(0, r1), deriv F z / (F z - p)) = 0 := by
      rw [wind_preconnected hAo hFd hr10 hr1s hΓp (fun q hq z hz h => by
        exact (hεΓ (thickening_mono (min_le_left _ _) _ (hnear z hz))) (h ▸ hq)) hpΓ hqΓ]
      refine wind_zero hAo hFd hr10 hr1s (c := 0) fun z hz => ?_
      obtain ⟨y, hy, hdy⟩ := mem_thickening_iff.1 (hnear z hz)
      rw [dist_eq_norm] at hdy
      have := norm_le_norm_add_norm_sub' (F z) y
      have := hB y hy
      have : ε1 ≤ 1 := min_le_right _ _
      rw [sub_zero, sub_zero]
      linarith
    -- the outer circle
    have hgp1 : ‖g p‖ < 1 := mem_ball_zero_iff.1 (hgm hpVK.1)
    set Γ2 := (fun u : ℝ => φ ((u:ℂ) * g p)) '' Icc 0 1 with hΓ2
    have hsm2 : ∀ u ∈ Icc (0:ℝ) 1, ‖(u:ℂ) * g p‖ ≤ ‖g p‖ := by
      intro u hu
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hu.1]
      exact mul_le_of_le_one_left (norm_nonneg _) hu.2
    have hsm3 : ∀ u ∈ Icc (0:ℝ) 1, (u:ℂ) * g p ∈ ball (0:ℂ) 1 := fun u hu =>
      mem_ball_zero_iff.2 ((hsm2 u hu).trans_lt hgp1)
    have hΓ2p : IsPreconnected Γ2 := isPreconnected_Icc.image _
      (hφ.continuousOn.comp (Complex.continuous_ofReal.mul continuous_const).continuousOn hsm3)
    have h0Γ2 : (0:ℂ) ∈ Γ2 := ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [h0]⟩
    have hpΓ2 : p ∈ Γ2 := ⟨1, ⟨zero_le_one, le_rfl⟩, by simp [hgr p hpVK.1]⟩
    obtain ⟨b, hb1, hbout⟩ := hout ‖g p‖ hgp1
    obtain ⟨r2, hr2a, hr2b⟩ := exists_between (max_lt hb1 hz₀A.2)
    have hr2e : Real.exp (-s) < r2 := hz₀A.1.trans (lt_of_le_of_lt (le_max_right _ _) hr2a)
    have hr2s := sphere_subset_ring (s := s) hr2e hr2b
    have hr20 : 0 ≤ r2 := ((Real.exp_pos _).trans hr2e).le
    have h2 : (∮ z in C(0, r2), deriv F z / (F z - p)) =
        ∮ z in C(0, r2), deriv F z / (F z - 0) := by
      refine wind_preconnected hAo hFd hr20 hr2s hΓ2p (fun q hq z hz h => ?_) hpΓ2 h0Γ2
      obtain ⟨u, hu, rfl⟩ := hq
      have h3 := hbout z (hr2s hz) (by
        rw [mem_sphere_zero_iff_norm.1 hz]; exact lt_of_le_of_lt (le_max_left _ _) hr2a)
      rw [h, hgl _ (hsm3 u hu)] at h3
      exact absurd (hsm2 u hu) (not_le.2 h3)
    have h3 := wind_jump hFd hFb.injOn (z₀ := z₀) hr1a (hr1b.trans_le (min_le_right _ _))
      (lt_of_le_of_lt (le_max_right _ _) hr2a) hr2b
    rw [← hp, h1, sub_zero, h2] at h3
    simp only [sub_zero] at h3
    intro r hr hr1
    have hLd : DifferentiableOn ℂ (fun z => deriv F z / F z) A := (hFd.deriv hAo).div hFd hF0
    rcases le_total r r2 with h | h
    · rw [← h3, integral_ring_indep hLd hr h hr2b]
    · rw [← h3, integral_ring_indep hLd hr2e h hr1]
  -- the image of `F` in the disc
  set h := fun z => g (F z) with hh
  have hhd : DifferentiableOn ℂ h A := hgd.comp hFd fun z hz => (hFm hz).1
  have hhi : InjOn h A := fun a ha b hb' e => hFb.injOn ha hb' (hgi (hFm ha).1 (hFm hb').1 e)
  have hhm : MapsTo h A (ball 0 1) := fun z hz => hgm (hFm hz).1
  have hh0 : ∀ z ∈ A, h z ≠ 0 := fun z hz e =>
    hF0 z hz (hgi (hFm hz).1 h0V (e.trans hg0.symm))
  have hkF : DifferentiableOn ℂ (fun z => k (F z)) A := hkd.comp hFd fun z hz => (hFm hz).1
  have hkF0 : ∀ z ∈ A, k (F z) ≠ 0 := fun z hz => hk0 _ (hFm hz).1
  have hkφd : DifferentiableOn ℂ (k ∘ φ) (ball 0 1) := hkd.comp hφ hb.mapsTo
  have hwk : ∀ r, Real.exp (-s) < r → r < 1 →
      (∮ z in C(0, r), deriv (fun z => k (F z)) z / k (F z)) = 0 := by
    intro r hr hr1
    have h1 := wind_comp (s := s) (M := k ∘ φ) (β := h) hkφd (fun w hw => hk0 _ (hb.mapsTo hw))
      hhd hhm hr hr1
    refine Eq.trans ?_ h1
    refine circleIntegral.integral_congr ((Real.exp_pos _).trans hr).le fun z hz => ?_
    have hzA := sphere_subset_ring hr hr1 hz
    have e : ((k ∘ φ) ∘ h) =ᶠ[𝓝 z] fun z => k (F z) := by
      filter_upwards [hAo.mem_nhds hzA] with w hw
      simp only [Function.comp_apply, hh, hgr _ (hFm hw).1]
    try dsimp only
    rw [e.deriv_eq, e.eq_of_nhds]
  have hwh : ∀ r, Real.exp (-s) < r → r < 1 →
      (∮ z in C(0, r), deriv h z / (h z - 0)) = 2 * π * Complex.I := by
    intro r hr hr1
    have hr0 : 0 ≤ r := ((Real.exp_pos _).trans hr).le
    have hrs := sphere_subset_ring (s := s) hr hr1
    have i1 : CircleIntegrable (fun z => deriv F z / F z) 0 r :=
      ContinuousOn.circleIntegrable hr0 (((hFd.deriv hAo).div hFd hF0).continuousOn.mono hrs)
    have i2 : CircleIntegrable (fun z => deriv (fun z => k (F z)) z / k (F z)) 0 r :=
      ContinuousOn.circleIntegrable hr0 (((hkF.deriv hAo).div hkF hkF0).continuousOn.mono hrs)
    have e : (∮ z in C(0, r), deriv h z / (h z - 0)) =
        ∮ z in C(0, r), (deriv F z / F z + deriv (fun z => k (F z)) z / k (F z)) := by
      refine circleIntegral.integral_congr hr0 fun z hz => ?_
      have hzA := hrs hz
      have d1 := (hFd.differentiableAt (hAo.mem_nhds hzA)).hasDerivAt
      have d2 := (hkF.differentiableAt (hAo.mem_nhds hzA)).hasDerivAt
      have e : h =ᶠ[𝓝 z] fun w => F w * k (F w) := Filter.Eventually.of_forall fun w => hgk (F w)
      have d3 : deriv h z = deriv F z * k (F z) + F z * deriv (fun z => k (F z)) z := by
        rw [e.deriv_eq]; exact (d1.mul d2).deriv
      have a := hF0 z hzA
      have b := hkF0 z hzA
      have c : h z = F z * k (F z) := hgk (F z)
      try dsimp only
      rw [sub_zero, d3, c]
      field_simp
    rw [e, circleIntegral.integral_add i1 i2, hwind r hr hr1, hwk r hr hr1, add_zero]
  -- length and area
  have hhT : IsPreconnected (g '' T) := hTc.image _ (hgc.mono hTV)
  have h0T' : (0:ℂ) ∈ g '' T := ⟨0, h0T, hg0⟩
  have hsm : ∀ p ∈ g '' T, ‖p‖^2 * s ≤ 8 * π^2 := by
    intro p hp
    refine length_area hs0 hhd hhi hhm (norm_nonneg p) fun r hr hr1 => ?_
    have hr0 : 0 ≤ r := ((Real.exp_pos _).trans hr).le
    have hrs := sphere_subset_ring (s := s) hr hr1
    have hd0 : ∀ q ∈ g '' T, ∀ z ∈ sphere (0:ℂ) r, h z ≠ q := by
      rintro _ ⟨y, hy, rfl⟩ z hz e
      have := hgi (hFm (hrs hz)).1 (hTV hy) e
      exact (hFm (hrs hz)).2 (this ▸ hTK hy)
    have hwp : (∮ z in C(0, r), deriv h z / (h z - p)) = 2 * π * Complex.I := by
      rw [wind_preconnected hAo hhd hr0 hrs hhT hd0 hp h0T', hwh r hr hr1]
    have hne : (2 * π * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
    set w0 := h (circleMap 0 r (-π)) with hw0
    set L := ∫ θ in -π..π, r * ‖deriv h (circleMap 0 r θ)‖ with hL
    have hmem : ∀ θ, circleMap (0:ℂ) r θ ∈ A := fun θ => hrs (circleMap_mem_sphere _ hr0 θ)
    have hdc : Continuous fun θ => deriv h (circleMap 0 r θ) :=
      (hhd.deriv hAo).continuousOn.comp_continuous (continuous_circleMap _ _) hmem
    have hcurve : ∀ z ∈ sphere (0:ℂ) r, ‖h z - w0‖ ≤ L := by
      intro z hz
      have hz' : circleMap 0 r z.arg = z := by
        rw [circleMap, zero_add, ← mem_sphere_zero_iff_norm.1 hz]
        exact Complex.norm_mul_exp_arg_mul_I z
      have hθ1 : -π ≤ z.arg := (Complex.neg_pi_lt_arg z).le
      have hθ2 : z.arg ≤ π := Complex.arg_le_pi z
      have hint : Continuous fun θ => deriv h (circleMap 0 r θ) * (circleMap 0 r θ * Complex.I) :=
        hdc.mul ((continuous_circleMap _ _).mul continuous_const)
      have hftc : (∫ θ in -π..z.arg, deriv h (circleMap 0 r θ) * (circleMap 0 r θ * Complex.I))
          = h z - w0 := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun θ => h (circleMap 0 r θ))
          (fun θ _ => ?_) (hint.intervalIntegrable _ _)]
        · simp only [hz', hw0]
        · exact ((hhd.differentiableAt (hAo.mem_nhds (hmem θ))).hasDerivAt).comp θ
            (hasDerivAt_circleMap 0 r θ)
      have hn : ∀ θ, ‖deriv h (circleMap 0 r θ) * (circleMap 0 r θ * Complex.I)‖
          = r * ‖deriv h (circleMap 0 r θ)‖ := fun θ => by
        rw [norm_mul, norm_mul, norm_circleMap_zero, Complex.norm_I, mul_one, abs_of_nonneg hr0,
          mul_comm]
      rw [← hftc]
      refine (intervalIntegral.norm_integral_le_integral_norm hθ1).trans ?_
      simp only [hn]
      refine intervalIntegral.integral_mono_interval le_rfl hθ1 hθ2
        (Filter.Eventually.of_forall fun θ => mul_nonneg hr0 (norm_nonneg _))
        ((continuous_const.mul hdc.norm).intervalIntegrable _ _)
    have hin' : ∀ q : ℂ, (∮ z in C(0, r), deriv h z / (h z - q)) = 2 * π * Complex.I →
        ‖q - w0‖ ≤ L := by
      intro q hq
      by_contra hc
      rw [not_le] at hc
      rw [wind_zero hAo hhd hr0 hrs (c := w0) fun z hz => (hcurve z hz).trans_lt hc] at hq
      exact hne hq.symm
    have a := hin' p hwp
    have b := hin' 0 (hwh r hr hr1)
    rw [zero_sub, norm_neg] at b
    have := norm_le_norm_add_norm_sub' p w0
    linarith
  -- the cut is small
  have het : Real.exp t ≤ δ := by
    refine capacity_le hf h0T hδ0 fun y hy => ?_
    have h1 := hsm _ (mem_image_of_mem g hy)
    have h2 : 8 * π^2 < d^2 * s := by
      have h3 : 8 * π^2 / d^2 < s := by linarith
      rw [div_lt_iff₀ (by positivity)] at h3
      linarith
    have h4 : ‖g y‖ < d := by
      refine lt_of_pow_lt_pow_left₀ 2 hd.le (lt_of_mul_lt_mul_right (h1.trans_lt h2) hs0.le)
    have h5 := hcont _ h4
    rwa [hgr _ (hTV hy)] at h5
  have het0 := Real.exp_pos t
  have heρ : Real.exp t ≤ ρ₀/32 := het.trans (min_le_right _ _)
  have her : Real.exp t ≤ r₁/8 := het.trans (min_le_left _ _)
  -- the circle average
  have hMF : DifferentiableOn ℂ (M ∘ β) A := hMd.comp hβd hβm
  have hMF0 : ∀ z ∈ A, (M ∘ β) z ≠ 0 := fun z hz => hM0 _ (hβm hz)
  set I : (ℂ → ℂ) → ℝ → ℝ := fun G r => ∫ θ in (0:ℝ)..2*π, Real.log ‖G (circleMap 0 r θ)‖ with hI
  set Av : ℝ → ℝ := fun r => 2 * π * Real.log r - I F r - I (M ∘ β) r - I (fun z => k (F z)) r
    with hAv
  have hAvd : ∀ r ∈ Ioo (Real.exp (-s)) 1, HasDerivAt Av 0 r := by
    intro r hr
    have hr0 : 0 < r := (Real.exp_pos _).trans hr.1
    have d0 := (Real.hasDerivAt_log hr0.ne').const_mul (2*π)
    have d1 := hasDerivAt_logavg hFd hF0 hr.1 hr.2
    have d2 := hasDerivAt_logavg hMF hMF0 hr.1 hr.2
    have d3 := hasDerivAt_logavg hkF hkF0 hr.1 hr.2
    rw [hwind r hr.1 hr.2] at d1
    rw [wind_comp hMd hM0 hβd hβm hr.1 hr.2, zero_div, Complex.zero_re] at d2
    rw [hwk r hr.1 hr.2, zero_div, Complex.zero_re] at d3
    refine (((d0.sub d1).sub d2).sub d3).congr_deriv ?_
    have : (2 * π * Complex.I / (Complex.I * r)).re = 2 * π * r⁻¹ := by
      have : (2 * π * Complex.I / (Complex.I * r)) = ((2 * π * r⁻¹ : ℝ) : ℂ) := by
        have : (r:ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr0.ne'
        push_cast
        field_simp
      rw [this, Complex.ofReal_re]
    rw [this]; ring
  have hconst : ∀ r r' : ℝ, r ∈ Ioo (Real.exp (-s)) 1 → r' ∈ Ioo (Real.exp (-s)) 1 →
      Av r = Av r' := fun r r' hr hr' =>
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun x hx => (hAvd x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => (hAvd x hx).deriv) hr hr'
  -- the average as one integral
  set Q : ℂ → ℝ := fun z => Real.log ‖z‖ - Real.log ‖F z‖ - Real.log ‖(M ∘ β) z‖ -
    Real.log ‖k (F z)‖ with hQ
  have hAvQ : ∀ r ∈ Ioo (Real.exp (-s)) 1,
      Av r = (∫ θ in (0:ℝ)..2*π, Q (circleMap 0 r θ)) ∧
        Continuous fun θ => Q (circleMap 0 r θ) := by
    intro r hr
    have hr0 : 0 < r := (Real.exp_pos _).trans hr.1
    have hmem : ∀ θ, circleMap (0:ℂ) r θ ∈ A := fun θ =>
      sphere_subset_ring hr.1 hr.2 (circleMap_mem_sphere _ hr0.le θ)
    have hc : ∀ G : ℂ → ℂ, DifferentiableOn ℂ G A → (∀ z ∈ A, G z ≠ 0) →
        Continuous fun θ => Real.log ‖G (circleMap 0 r θ)‖ := fun G hG hG0 =>
      ((hG.continuousOn.comp_continuous (continuous_circleMap _ _) hmem).norm).log fun θ =>
        norm_ne_zero_iff.2 (hG0 _ (hmem θ))
    have c1 := hc F hFd hF0
    have c2 := hc _ hMF hMF0
    have c3 := hc _ hkF hkF0
    have hn : ∀ θ, ‖circleMap (0:ℂ) r θ‖ = r := fun θ => by
      rw [norm_circleMap_zero, abs_of_nonneg hr0.le]
    refine ⟨?_, by simp only [hQ, hn]; exact ((continuous_const.sub c1).sub c2).sub c3⟩
    simp only [hQ, hn, hAv, hI]
    rw [intervalIntegral.integral_sub, intervalIntegral.integral_sub,
      intervalIntegral.integral_sub, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    · exact intervalIntegrable_const
    · exact c1.intervalIntegrable _ _
    · exact (continuous_const.sub c1).intervalIntegrable _ _
    · exact c2.intervalIntegrable _ _
    · exact ((continuous_const.sub c1).sub c2).intervalIntegrable _ _
    · exact c3.intervalIntegrable _ _
  set Δ := Real.log ‖deriv φ 0‖ - s - t with hΔ
  have hMlog : ∀ z ∈ A, Real.log ‖(M ∘ β) z‖ = t - Real.log ‖F z‖ - Real.log ‖β z‖ := by
    intro z hz
    have h1 := congrArg (fun w : ℂ => Real.log ‖w‖) (hMβ z hz)
    have hβ0 : β z ≠ 0 := (hχf _ (hFm hz).2).2.2.1
    have a : ‖M (β z)‖ ≠ 0 := norm_ne_zero_iff.2 (hM0 _ (hβm hz))
    have b : ‖F z‖ ≠ 0 := norm_ne_zero_iff.2 (hF0 z hz)
    have c : ‖β z‖ ≠ 0 := norm_ne_zero_iff.2 hβ0
    try dsimp only at h1
    rw [norm_mul, norm_mul, Real.log_mul (mul_ne_zero a b) c, Real.log_mul a b,
      Complex.norm_real, Real.norm_of_nonneg het0.le, Real.log_exp] at h1
    simp only [Function.comp_apply]
    linarith
  have main : ∀ η > 0, |Δ| ≤ 2 * η + (4 * C₁ + 10/ρ₀) * Real.exp t := by
    intro η hη
    -- the inner circle
    have hβin : ∃ ε > 0, ∀ y ∈ thickening ε K, y ∉ K → Real.exp (-(η/4)) < ‖χ y⁻¹‖ := by
      set ρ := Real.exp (-(η/4)) with hρdef
      have hρ1 : ρ < 1 := by rw [hρdef, Real.exp_lt_one_iff]; linarith
      set E : Set Sph := f '' (pt '' closedBall (0:ℂ) ρ) with hE
      have hsubD : pt '' closedBall (0:ℂ) ρ ⊆ disc := image_mono (closedBall_subset_ball hρ1)
      have hEc : IsCompact E :=
        ((isCompact_closedBall _ _).image OnePoint.continuous_coe).image_of_continuousOn
          (hf.1.1.2.2.2.1.mono hsubD)
      have hEcl : IsClosed (pt ⁻¹' E) := hEc.isClosed.preimage OnePoint.continuous_coe
      obtain ⟨ε, hε, hεs⟩ := hKc.exists_thickening_subset_open hEcl.isOpen_compl (fun y hy h => by
        obtain ⟨x, ⟨ξ, hξ, rfl⟩, hx⟩ := h
        have h1 := Lib.N74_1Ray.mem_of_mem_D hf (z := ξ) (closedBall_subset_ball hρ1 hξ)
        rw [hx] at h1
        exact (hK y).2 hy h1)
      refine ⟨ε, hε, fun y hy hyK => lt_of_not_ge fun hle => hεs hy ?_⟩
      exact ⟨pt (χ y⁻¹), ⟨_, mem_closedBall_zero_iff.2 hle, rfl⟩, (hχf y hyK).2.2.2.2⟩
    obtain ⟨ε2, hε2, hβ2⟩ := hβin
    set ε := min (min ε2 (η / (2 * (C₁ + 1)))) (r₁/4) with hε
    have hε0 : 0 < ε := lt_min (lt_min hε2 (by positivity)) (by linarith)
    obtain ⟨a, ha0, ha1, hain⟩ := hin ε hε0
    obtain ⟨ri, hria, hrib⟩ := exists_between
      (lt_min ha0 (Real.exp_lt_exp.2 (show -s < -s + η/4 by linarith)))
    have hri : ri ∈ Ioo (Real.exp (-s)) 1 := ⟨hria, hrib.trans_le ((min_le_left _ _).trans ha1.le)⟩
    have hQi : ∀ θ, |Q (circleMap 0 ri θ) - Δ| ≤ η + 4 * C₁ * Real.exp t := by
      intro θ
      have hri0 : 0 < ri := (Real.exp_pos _).trans hri.1
      set z := circleMap (0:ℂ) ri θ with hz
      have hzn : ‖z‖ = ri := by rw [hz, norm_circleMap_zero, abs_of_nonneg hri0.le]
      have hzA : z ∈ A := ⟨hzn.symm ▸ hri.1, hzn.symm ▸ hri.2⟩
      have hth := hain z hzA (hzn.symm ▸ hrib.trans_le (min_le_left _ _))
      have hβz := hβ2 _ (thickening_mono ((min_le_left _ _).trans (min_le_left _ _)) _ hth)
        (hFm hzA).2
      have hFz : ‖F z‖ ≤ 4 * Real.exp t + ε := by
        obtain ⟨y, hy, hdy⟩ := mem_thickening_iff.1 hth
        rw [dist_eq_norm] at hdy
        have := norm_le_norm_add_norm_sub' (F z) y
        have := hKsub y hy
        linarith
      have hFr : ‖F z‖ < r₁ := by
        have : ε ≤ r₁/4 := min_le_right _ _
        linarith
      have h1 := hlk _ hFr
      have h2 : C₁ * ‖F z‖ ≤ 4 * C₁ * Real.exp t + η/2 := by
        have h3 : C₁ * ε ≤ η/2 := by
          have h4 : ε ≤ η / (2 * (C₁ + 1)) := (min_le_left _ _).trans (min_le_right _ _)
          rw [le_div_iff₀ (by positivity)] at h4
          nlinarith
        have := mul_le_mul_of_nonneg_left hFz hC₁
        nlinarith
      have h5 : |Real.log ri + s| ≤ η/4 := by
        have a1 := Real.log_lt_log (Real.exp_pos _) hri.1
        have a2 := Real.log_lt_log hri0 (hrib.trans_le (min_le_right _ _))
        rw [Real.log_exp] at a1 a2
        rw [abs_le]; constructor <;> linarith
      have h6 : |Real.log ‖β z‖| ≤ η/4 := by
        have a1 := Real.log_lt_log (Real.exp_pos _) hβz
        rw [Real.log_exp] at a1
        have a2 : Real.log ‖β z‖ ≤ 0 :=
          Real.log_nonpos (norm_nonneg _) (mem_ball_zero_iff.1 (hβm hzA)).le
        have a3 : -(η/4) < Real.log ‖β z‖ := a1
        rw [abs_le]; constructor <;> linarith
      have e : Q z - Δ = (Real.log ri + s) + Real.log ‖β z‖ -
          (Real.log ‖k (F z)‖ + Real.log ‖deriv φ 0‖) := by
        simp only [hQ, hΔ, hMlog z hzA, hzn]; ring
      rw [e]
      refine (abs_sub _ _).trans ?_
      have := abs_add_le (Real.log ri + s) (Real.log ‖β z‖)
      linarith
    -- the outer circle
    set σ := max (1/2) (Real.exp (-(η/2))) with hσ
    have hσ1 : σ < 1 := max_lt (by norm_num) (by rw [Real.exp_lt_one_iff]; linarith)
    obtain ⟨b, hb1, hbout⟩ := hout σ hσ1
    obtain ⟨ro, hroa, hrob⟩ := exists_between (max_lt (max_lt hb1
      (show Real.exp (-(η/2)) < 1 by rw [Real.exp_lt_one_iff]; linarith)) he)
    have hro : ro ∈ Ioo (Real.exp (-s)) 1 := ⟨lt_of_le_of_lt (le_max_right _ _) hroa, hrob⟩
    have hQo : ∀ θ, |Q (circleMap 0 ro θ) - 0| ≤ η + 10/ρ₀ * Real.exp t := by
      intro θ
      have hro0 : 0 < ro := (Real.exp_pos _).trans hro.1
      set z := circleMap (0:ℂ) ro θ with hz
      have hzn : ‖z‖ = ro := by rw [hz, norm_circleMap_zero, abs_of_nonneg hro0.le]
      have hzA : z ∈ A := ⟨hzn.symm ▸ hro.1, hzn.symm ▸ hro.2⟩
      have hσz := hbout z hzA (hzn.symm ▸
        lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hroa)
      have hFρ : ρ₀ ≤ ‖F z‖ := by
        by_contra hc
        rw [not_le] at hc
        obtain ⟨w, hw, hwe⟩ := hρ (mem_ball_zero_iff.2 hc)
        have hw' : w ∈ ball (0:ℂ) 1 := ball_subset_ball (by norm_num) hw
        rw [← hwe, hgl w hw'] at hσz
        have := mem_ball_zero_iff.1 hw
        linarith [le_max_left (1/2) (Real.exp (-(η/2)))]
      have hg1 : ‖g (F z)‖ < 1 := mem_ball_zero_iff.1 (hhm hzA)
      have h5 : |Real.log ro| ≤ η/2 := by
        have a1 : Real.exp (-(η/2)) < ro :=
          lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hroa
        have a2 := Real.log_lt_log (Real.exp_pos _) a1
        rw [Real.log_exp] at a2
        have a3 := Real.log_nonpos hro0.le hro.2.le
        rw [abs_le]; constructor <;> linarith
      have h6 : |Real.log ‖g (F z)‖| ≤ η/2 := by
        have a1 : Real.exp (-(η/2)) < ‖g (F z)‖ := lt_of_le_of_lt (le_max_right _ _) hσz
        have a2 := Real.log_lt_log (Real.exp_pos _) a1
        rw [Real.log_exp] at a2
        have a3 := Real.log_nonpos (norm_nonneg _) hg1.le
        rw [abs_le]; constructor <;> linarith
      have h7 : |Real.log ‖(M ∘ β) z‖| ≤ 10/ρ₀ * Real.exp t := by
        set ξ := β z with hξ
        have hξ0 : ξ ≠ 0 := (hχf _ (hFm hzA).2).2.2.1
        have hFz0 := hF0 z hzA
        have hfξ : f (pt ξ) = pt (F z) := (hχf _ (hFm hzA).2).2.2.2.2
        have h8 := hext2 ξ (subset_closure (hβm hzA)) hξ0
        rw [hfξ] at h8
        change ‖F z - (Real.exp t : ℂ) / ξ‖ ≤ 5 * Real.exp t at h8
        have h9 : M ξ - 1 = ((Real.exp t : ℂ) / ξ - F z) / F z := by
          have := hMβ z hzA
          rw [← hξ] at this
          field_simp
          linear_combination this
        have h10 : ‖M ξ - 1‖ ≤ 5 * Real.exp t / ρ₀ := by
          rw [h9, norm_div, norm_sub_rev]
          exact div_le_div₀ (by positivity) h8 hρ₀ hFρ
        have h11 : 5 * Real.exp t / ρ₀ ≤ 1/2 := by
          rw [div_le_iff₀ hρ₀]; linarith
        have h12 := abs_log_le_two_mul ((abs_norm_sub_norm_le (M ξ) 1).trans_eq' (by
          rw [norm_one]) |>.trans h10) h11
        refine h12.trans_eq ?_
        ring
      have e : Q z = Real.log ro - Real.log ‖g (F z)‖ - Real.log ‖(M ∘ β) z‖ := by
        have : Real.log ‖g (F z)‖ = Real.log ‖F z‖ + Real.log ‖k (F z)‖ := by
          rw [hgk, norm_mul, Real.log_mul (norm_ne_zero_iff.2 (hF0 z hzA))
            (norm_ne_zero_iff.2 (hkF0 z hzA))]
        simp only [hQ, this, hzn]; ring
      rw [sub_zero, e]
      refine (abs_sub _ _).trans ?_
      have := abs_sub (Real.log ro) (Real.log ‖g (F z)‖)
      linarith
    obtain ⟨ei, ci⟩ := hAvQ ri hri
    obtain ⟨eo, co⟩ := hAvQ ro hro
    have a := abs_integral_sub_le ci hQi
    have b' := abs_integral_sub_le co hQo
    rw [← ei, hconst ri ro hri hro] at a
    rw [← eo, mul_zero, sub_zero] at b'
    have h2 : 2 * π * |Δ| ≤ 2 * π * (2 * η + (4 * C₁ + 10/ρ₀) * Real.exp t) := by
      have h3 : |2 * π * Δ| = 2 * π * |Δ| := by
        rw [abs_mul, abs_of_pos (show (0:ℝ) < 2*π by positivity)]
      have h4 := abs_sub_le (2 * π * Δ) (Av ro) 0
      rw [sub_zero, sub_zero, abs_sub_comm, h3] at h4
      refine h4.trans ((add_le_add a b').trans_eq ?_)
      ring
    exact le_of_mul_le_mul_left h2 (by positivity)
  have hfin : |Δ| ≤ (4 * C₁ + 10/ρ₀) * Real.exp t := by
    refine le_of_forall_pos_le_add fun η hη => ?_
    have := main (η/2) (by linarith)
    linarith
  have e : s + t - Real.log ‖deriv φ 0‖ = -Δ := by rw [hΔ]; ring
  rw [e, abs_neg]
  refine hfin.trans (mul_le_mul_of_nonneg_right (by linarith) het0.le)

/-- What the chart of a good observation gives in the plane. -/
lemma disk_data {M : OuterObservation} (hM : M.good) :
    DifferentiableOn ℂ (localCoord M.diskChart) (ball 0 1) ∧
    BijOn (localCoord M.diskChart) (ball 0 1) (pt ⁻¹' M.region) ∧
    localCoord M.diskChart 0 = 0 ∧
    (∀ z ∈ ball (0 : ℂ) 1, pt (localCoord M.diskChart z) = M.diskChart (pt z)) ∧
    BijOn M.diskChart disc M.region ∧ pole ∉ M.region := by
  obtain ⟨h1, -, h00, hext, -⟩ := hM
  obtain ⟨⟨-, -, hbij, -, hdiff⟩, -⟩ := hext
  set f := M.diskChart with hf
  set φ := localCoord f with hφdef
  set V : Set ℂ := pt ⁻¹' M.region with hVdef
  have hpr : pole ∉ M.region := fun h => connectedComponentIn_subset _ _ h
    (Or.inl (by rw [← h1]; exact ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩))
  have hfin : ∀ z ∈ ball (0 : ℂ) 1, f (pt z) ∈ M.region ∧ pt (φ z) = f (pt z) := by
    intro z hz
    have h2 : f (pt z) ∈ M.region := hbij.mapsTo ⟨z, hz, rfl⟩
    exact ⟨h2, Lib.N17_2Chart.pt_value fun e => hpr (e ▸ h2)⟩
  have hφ : DifferentiableOn ℂ φ (ball 0 1) := fun z hz =>
    (hdiff z ⟨z, hz, rfl⟩ fun e => hpr (e ▸ (hfin z hz).1)).differentiableWithinAt
  have hb : BijOn φ (ball 0 1) V := by
    refine ⟨fun z hz => ?_, fun z hz z' hz' e => ?_, fun w hw => ?_⟩
    · change pt (φ z) ∈ M.region
      rw [(hfin z hz).2]; exact (hfin z hz).1
    · have h2 : f (pt z) = f (pt z') := by rw [← (hfin z hz).2, ← (hfin z' hz').2, e]
      exact OnePoint.coe_injective (hbij.injOn ⟨z, hz, rfl⟩ ⟨z', hz', rfl⟩ h2)
    · obtain ⟨p, ⟨z, hz, rfl⟩, hp⟩ := hbij.surjOn (show pt w ∈ M.region from hw)
      refine ⟨z, hz, ?_⟩
      change value (f (pt z)) = w
      rw [hp]
      rfl
  have h0 : φ 0 = 0 := by
    show value (f (pt 0)) = 0
    rw [h00]
    rfl
  exact ⟨hφ, hb, h0, fun z hz => (hfin z hz).2, hbij, hpr⟩

end IGBlueprint.Piece

namespace IGBlueprint.Piece
open IGBlueprint

/-- G1 of 80.1. Capacity time against annular modulus. -/
def Asym (M : OuterObservation) : Prop :=
  ∃ c s₀ : ℝ, 0 < c ∧ ∀ I : AnnularCut, I.marked → I.outer = M → s₀ ≤ I.modulus →
    |I.modulus+I.time-Real.log I.radius| ≤ c*Real.exp I.time

theorem asym_of_good {M : OuterObservation} (hM : M.good) : Asym M := by
  obtain ⟨hφ, hb, h0, hpφ, hbij, hpr⟩ := disk_data hM
  obtain ⟨c, s₀, hc, h⟩ := main_est hφ hb h0
  refine ⟨c, s₀, hc, fun I hI hout hs => ?_⟩
  subst hout
  obtain ⟨-, hsub, hcpt, hs0, hmap, -, -, ⟨e, heg, hstub, -⟩, hfit⟩ := hI
  set T := e.trace I.time with hT
  have htr : I.stub.trace = pt '' T := by
    rw [hstub]; exact Lib.N27_1.PrefixState.trace_prefixTo heg I.time
  have hfill : I.fill = (unboundedComp T)ᶜ := by
    unfold AnnularCut.fill unboundedComp
    rw [htr]
  set K : Set ℂ := pt ⁻¹' I.fill with hKdef
  have hK : ∀ z, pt z ∉ unboundedComp T ↔ z ∈ K := fun z => by
    rw [hKdef, hfill]; rfl
  have hf : reciprocalDisk T I.time (e.inv I.time) :=
    (Lib.N74_1Ray.atTip_of_generated heg I.time).1
  have h0T : (0:ℂ) ∈ T := Lib.N74_1Ray.zero_mem_trace e I.time
  have hTc : IsPreconnected T := by
    have hgeo := heg I.time
    have h1 : IsPreconnected (e.η '' Iic I.time) := isPreconnected_Iic.image _ hgeo.2.2.1
    refine h1.subset_closure (subset_insert _ _) (insert_subset ?_ subset_closure)
    exact mem_closure_of_tendsto hgeo.1 (by
      filter_upwards [eventually_le_atBot I.time] with u hu using mem_image_of_mem _ hu)
  have hKV : K ⊆ pt ⁻¹' I.outer.region := preimage_mono hsub
  have hpole : pole ∉ I.fill := by
    rw [hfill]
    refine not_not.2 (mem_connectedComponentIn ?_)
    rintro ⟨y, -, hy⟩
    exact OnePoint.coe_ne_infty y hy
  have hKim : pt '' K = I.fill := by
    refine image_preimage_eq_of_subset fun y hy => ?_
    induction y using OnePoint.rec with
    | infty => exact absurd hy hpole
    | coe z => exact ⟨z, rfl⟩
  have hKc : IsCompact K :=
    OnePoint.isOpenEmbedding_coe.isEmbedding.isCompact_iff.2 (by
      change IsCompact (pt '' K)
      rw [hKim]; exact hcpt)
  set F := localCoord I.map with hF
  obtain ⟨⟨-, -, hmb, -, hmd⟩, -⟩ := hmap
  have hpreg : pole ∉ I.region := fun h => hpr h.1
  have hFpt : ∀ z ∈ AnnularCut.ring I.modulus, I.map (pt z) ∈ I.region ∧
      pt (F z) = I.map (pt z) := by
    intro z hz
    have h1 : I.map (pt z) ∈ I.region := hmb.mapsTo (mem_image_of_mem pt hz)
    exact ⟨h1, Lib.N17_2Chart.pt_value fun he => hpreg (he ▸ h1)⟩
  have hFd : DifferentiableOn ℂ F (AnnularCut.ring I.modulus) := fun z hz =>
    (hmd z (mem_image_of_mem pt hz) fun he => hpreg (he ▸ (hFpt z hz).1)).differentiableWithinAt
  have hFb : BijOn F (AnnularCut.ring I.modulus) (pt ⁻¹' I.outer.region \ K) := by
    refine ⟨fun z hz => ?_, fun z hz z' hz' he => ?_, fun w hw => ?_⟩
    · change pt (F z) ∈ I.region
      rw [(hFpt z hz).2]; exact (hFpt z hz).1
    · have h2 : I.map (pt z) = I.map (pt z') := by rw [← (hFpt z hz).2, ← (hFpt z' hz').2, he]
      exact OnePoint.coe_injective
        (hmb.injOn (mem_image_of_mem pt hz) (mem_image_of_mem pt hz') h2)
    · obtain ⟨p, ⟨z, hz, rfl⟩, hp⟩ := hmb.surjOn (show pt w ∈ I.region from hw)
      refine ⟨z, hz, ?_⟩
      change value (I.map (pt z)) = w
      rw [hp]
      rfl
  have hlim : Tendsto (fun x : ℝ => ‖Function.invFunOn (localCoord I.outer.diskChart) (Metric.ball 0 1)
      (F x)‖) (𝓝[<] 1) (𝓝 1) := by
    have he : Real.exp (-I.modulus) < 1 := by rw [Real.exp_lt_one_iff]; linarith
    have hx : ∀ᶠ x : ℝ in 𝓝[<] 1, x ∈ Ioo (Real.exp (-I.modulus)) 1 := Ioo_mem_nhdsLT he
    have h1 : Tendsto (fun x : ℝ => (I.modulus:ℂ) + Real.log x) (𝓝[<] 1)
        (𝓝[I.openStrip] (I.modulus:ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h2 : Tendsto (fun x : ℝ => Real.log x) (𝓝[<] 1) (𝓝 0) := by
          have := (Real.continuousAt_log one_ne_zero).tendsto.mono_left
            (nhdsWithin_le_nhds (s := Iio (1:ℝ)))
          rwa [Real.log_one] at this
        have := (Complex.continuous_ofReal.tendsto _).comp h2
        simpa using (tendsto_const_nhds (x := (I.modulus:ℂ))).add this
      · filter_upwards [hx] with x hx
        have hx0 : 0 < x := (Real.exp_pos _).trans hx.1
        have a1 := Real.log_lt_log (Real.exp_pos _) hx.1
        rw [Real.log_exp] at a1
        have a2 := Real.log_neg hx0 hx.2
        show ((I.modulus:ℂ) + Real.log x).re ∈ Ioo 0 I.modulus
        rw [Complex.add_re, Complex.ofReal_re, Complex.ofReal_re]
        constructor <;> linarith
    have h3 := (hfit.1.comp h1).norm
    rw [norm_one] at h3
    refine h3.congr' ?_
    filter_upwards [hx] with x hx
    have hx0 : 0 < x := (Real.exp_pos _).trans hx.1
    have hxr : (x:ℂ) ∈ AnnularCut.ring I.modulus := by
      have : ‖(x:ℂ)‖ = x := by rw [Complex.norm_real, Real.norm_of_nonneg hx0.le]
      exact ⟨this.symm ▸ hx.1, this.symm ▸ hx.2⟩
    have hlp : I.logPoint ((I.modulus:ℂ) + Real.log x) = I.map (pt (x:ℂ)) := by
      unfold AnnularCut.logPoint
      rw [add_sub_cancel_left, ← Complex.ofReal_exp, Real.exp_log hx0]
    set y := F x with hy
    have hyV : y ∈ pt ⁻¹' I.outer.region := (hFb.mapsTo hxr).1
    have hdl : I.diskLog ((I.modulus:ℂ) + Real.log x) =
        Function.invFunOn (localCoord I.outer.diskChart) (Metric.ball 0 1) y := by
      set a := Function.invFunOn (localCoord I.outer.diskChart) (Metric.ball 0 1) y with ha
      have ham : a ∈ Metric.ball (0:ℂ) 1 := Function.invFunOn_mem (hb.surjOn hyV)
      have hae : localCoord I.outer.diskChart a = y := Function.invFunOn_eq (hb.surjOn hyV)
      have hinv : InverseOn I.outer.diskChart disc (pt y) = pt a := by
        have hex : pt a ∈ disc ∧ I.outer.diskChart (pt a) = pt y :=
          ⟨mem_image_of_mem pt ham, by rw [← hpφ a ham, hae]⟩
        have hsp := Classical.epsilon_spec
          (p := fun x => x ∈ disc ∧ I.outer.diskChart x = pt y) ⟨_, hex⟩
        exact hbij.injOn hsp.1 hex.1 (hsp.2.trans hex.2.symm)
      unfold AnnularCut.diskLog
      rw [hlp]
      change value (InverseOn I.outer.diskChart disc (pt y)) = a
      rw [hinv]
      rfl
    simp only [Function.comp_apply, hdl]
  exact h I.modulus I.time T K (e.inv I.time) F hs hs0 hf h0T hTc hK hKV hKc hFd hFb hlim

end IGBlueprint.Piece
end Piece

#print axioms IGBlueprint.Piece.asym_of_good
