import IGBlueprint.S81EndsData
import IGBlueprint.Lib.KoebeAreaBound
import IGBlueprint.Lib.KoebeReciprocal
import IGBlueprint.Lib.Koebe
import IGBlueprint.Lib.N27_1PrefixState

/-! Taken over from the other group (`80.1/Asym80, first part.lean`, commit 2e96c945), texts and names unchanged; `wind_eq` is private, since `N81_2FinWnd` has another one. -/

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
private lemma wind_eq (hO : IsOpen O) (hh : DifferentiableOn ℂ h O) (hr : 0 ≤ r)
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
end Piece
