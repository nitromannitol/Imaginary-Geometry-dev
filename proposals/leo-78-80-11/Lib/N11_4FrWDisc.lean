import IGBlueprint.Lib.N11_4CupDisc
import IGBlueprint.Rectangles
import IGBlueprint.Lib.CurveRepMeasurable

/-!
# Node 11.4: a chart of a part of the half plane, read in the unit disc

`psi d Φ z1` is the chart `d.f ∘ Φ`, with the Moebius coordinate `mob I` in the target and `Ez z1` in the source.
`lift_trail` draws a path of the target in the disc, `trail_modulus` is the uniform modulus of the chart along it.
`calc_low`, `calc_up`, `calc_angle`: what the modulus says about real points.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex OnePoint
open scoped Real ComplexConjugate

namespace IGBlueprint.Lib.N11_4FrW

open IGBlueprint.Lib.N11_4
open QuantumZipper (H)

theorem I_im_pos : 0 < (Complex.I).im := by simp

theorem dsc_cont : ContinuousOn (mob I) (closure half) := by
  intro p hp
  have h : Tendsto (fun q => 9 / (1:ℝ) ^ 2 * sdist q p) (𝓝[closure half] p) (𝓝 0) := by
    have h1 : Continuous fun q : Sph => 9 / (1:ℝ) ^ 2 * sdist q p :=
      continuous_const.mul (IGBlueprint.Lib.CurveRepMeasurable.continuous_sdist.comp (Continuous.prodMk_left p))
    have h2 := (h1.tendsto p).mono_left (nhdsWithin_le_nhds (s := closure half))
    rwa [show sdist p p = 0 from CurveBorel.sdist_self p, mul_zero] at h2
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun q => norm_nonneg _) ?_ h)
  filter_upwards [self_mem_nhdsWithin] with q hq
  exact mob_mod Complex.norm_I one_pos (by simp) hq hp

theorem dsc_inj : InjOn (mob I) (closure half) := fun p hp q hq e => by
  rw [← Ez_mob I_im_pos hp, ← Ez_mob I_im_pos hq, e]

theorem dsc_lt {p : Sph} (hp : p ∈ half) : ‖mob I p‖ < 1 := by
  refine lt_of_le_of_ne (mob_norm_le I_im_pos (subset_closure hp)) fun h => ?_
  obtain ⟨z, hz, rfl⟩ := hp
  have hz' : 0 < z.im := hz
  rw [mob_pt] at h
  have h4 := sub_conj_ne I_im_pos hz'.le
  rw [norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.2 h4)] at h
  have h5 := congrArg (fun x : ℝ => x ^ 2) h
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.conj_re, Complex.conj_im, Complex.I_re, Complex.I_im] at h5
  nlinarith

/-- The chart `d.f ∘ Φ` in the two disc coordinates. -/
def psi (d : ChordData) (Φ : SphereMap) (z1 w : ℂ) : ℂ := mob I (d.f (Φ (Ez z1 w)))

theorem half_ball {z1 : ℂ} (hz1 : 0 < z1.im) : Ez z1 '' ball 0 1 = half := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨w, hw, rfl⟩
    rw [mem_ball_zero_iff] at hw
    have h1 : w ≠ 1 := by
      rintro rfl
      rw [norm_one] at hw
      exact lt_irrefl _ hw
    rw [Ez_of_ne h1]
    exact mem_half.2 (cayley_im_pos hz1 hw)
  · rintro _ ⟨z, hz, rfl⟩
    have hz0 : 0 < z.im := hz
    have hzc : pt z ∈ closure half := mem_closure_pt.2 hz0.le
    refine ⟨mob z1 (pt z), ?_, Ez_mob hz1 hzc⟩
    rw [mem_ball_zero_iff]
    refine lt_of_le_of_ne (mob_norm_le hz1 hzc) fun h => ?_
    rw [mob_pt] at h
    have h4 := sub_conj_ne hz1 hz0.le
    rw [norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.2 h4)] at h
    have h5 := congrArg (fun x : ℝ => x ^ 2) h
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.conj_re, Complex.conj_im] at h5
    have h6 : 0 < z.im * z1.im := mul_pos hz0 hz1
    nlinarith

section Psi

variable {d : ChordData} {Φ : SphereMap} {z1 : ℂ} {g : ℂ → ℂ}

theorem f_closure (hd : d.good) {p : Sph} (hp : p ∈ closure half) : d.f p ∈ closure half := by
  have h1 : closure half ⊆ closure half ∩ d.f ⁻¹' closure half :=
    closure_minimal (fun q hq => ⟨subset_closure hq, subset_closure (hd.2.2 (mem_image_of_mem _ hq))⟩)
      (hd.2.1.2.preimage_isClosed_of_isClosed isClosed_closure isClosed_closure)
  exact (h1 hp).2

theorem psi_cont (hd : d.good) (hz1 : 0 < z1.im) (hc : ContinuousOn Φ (closure half))
    (hm : MapsTo Φ (closure half) (closure half)) : ContinuousOn (psi d Φ z1) (closedBall 0 1) := by
  refine dsc_cont.comp (hd.2.1.2.comp (hc.comp (Ez_cont hz1).continuousOn fun w hw => ?_) fun w hw => ?_)
    fun w hw => ?_
  · exact Ez_mem hz1.le (mem_closedBall_zero_iff.1 hw)
  · exact hm (Ez_mem hz1.le (mem_closedBall_zero_iff.1 hw))
  · exact f_closure hd (hm (Ez_mem hz1.le (mem_closedBall_zero_iff.1 hw)))

theorem psi_image (hz1 : 0 < z1.im) :
    psi d Φ z1 '' ball 0 1 = mob I '' (d.f '' (Φ '' half)) := by
  rw [← half_ball hz1, image_image, image_image, image_image]
  rfl

theorem psi_maps (hd : d.good) (hz1 : 0 < z1.im) (hu : MapsTo Φ half half) :
    MapsTo (psi d Φ z1) (ball 0 1) (ball 0 1) := fun w hw =>
  mem_ball_zero_iff.2 (dsc_lt (hd.2.2 (mem_image_of_mem _ (hu (half_ball hz1 ▸ mem_image_of_mem _ hw)))))

theorem psi_inj (hd : d.good) (hz1 : 0 < z1.im) (hu : MapsTo Φ half half) (hi : InjOn Φ half) :
    InjOn (psi d Φ z1) (ball 0 1) := by
  intro x hx y hy e
  have hx' : Ez z1 x ∈ half := half_ball hz1 ▸ mem_image_of_mem _ hx
  have hy' : Ez z1 y ∈ half := half_ball hz1 ▸ mem_image_of_mem _ hy
  have e1 := dsc_inj (f_closure hd (subset_closure (hu hx'))) (f_closure hd (subset_closure (hu hy'))) e
  have e2 := hi hx' hy' (hd.2.1.1.2.2.1.injOn (hu hx') (hu hy') e1)
  rw [← mob_Ez hz1 x, ← mob_Ez hz1 y, e2]

theorem psi_diff (hd : d.good) (hz1 : 0 < z1.im) (hv : ∀ z ∈ H, Φ (pt z) = pt (g z))
    (hg : DifferentiableOn ℂ g H) (hgH : MapsTo g H H) :
    DifferentiableOn ℂ (psi d Φ z1) (ball 0 1) := by
  have hHo : IsOpen H := QuantumZipper.isOpen_H
  have hm1 : ∀ w ∈ ball (0:ℂ) 1, w ≠ 1 := by
    rintro w hw rfl
    rw [mem_ball_zero_iff, norm_one] at hw
    exact lt_irrefl _ hw
  set m : ℂ → ℂ := fun w => (z1 - w * conj z1) / (1 - w) with hm
  have hmH : MapsTo m (ball 0 1) H := fun w hw => cayley_im_pos hz1 (mem_ball_zero_iff.1 hw)
  have hmd : DifferentiableOn ℂ m (ball 0 1) := by
    refine DifferentiableOn.div (by fun_prop) (by fun_prop) fun w hw => ?_
    exact sub_ne_zero.2 (Ne.symm (hm1 w hw))
  have hfm : ∀ z ∈ H, d.f (pt z) ∈ half := fun z hz => hd.2.2 (mem_image_of_mem _ ⟨z, hz, rfl⟩)
  have hloc : ∀ z ∈ H, d.f (pt z) = pt (localCoord d.f z) ∧ 0 < (localCoord d.f z).im := by
    intro z hz
    obtain ⟨w, hw, e⟩ := hfm z hz
    have e1 : localCoord d.f z = w := by
      show value (d.f (pt z)) = w
      rw [← e]
      rfl
    exact ⟨by rw [e1, e], by rw [e1]; exact hw⟩
  have hfd : DifferentiableOn ℂ (localCoord d.f) H := fun z hz =>
    (hd.2.1.1.2.2.2.2 z ⟨z, hz, rfl⟩ (by rw [(hloc z hz).1]; exact OnePoint.coe_ne_infty _)).differentiableWithinAt
  have hcay : DifferentiableOn ℂ (fun z : ℂ => (z - I) / (z - conj I)) H := by
    refine DifferentiableOn.div (by fun_prop) (by fun_prop) fun w hw => ?_
    exact sub_conj_ne I_im_pos (le_of_lt hw)
  have hall := hcay.comp (hfd.comp (hg.comp hmd hmH) fun w hw => hgH (hmH hw))
    fun w hw => (hloc _ (hgH (hmH hw))).2
  refine hall.congr fun w hw => ?_
  show mob I (d.f (Φ (Ez z1 w))) = _
  rw [Ez_of_ne (hm1 w hw), hv _ (hmH hw), (hloc _ (hgH (hmH hw))).1, mob_pt]
  rfl

end Psi

/-! ### The trail in the disc -/

/-- A path of the image which ends at two points with one preimage each is drawn in the disc. -/
theorem lift_trail {ψ : ℂ → ℂ} (hd : DifferentiableOn ℂ ψ (ball 0 1)) (hc : ContinuousOn ψ (closedBall 0 1))
    (hi : InjOn ψ (ball 0 1)) {lam : ℝ → ℂ} (hl : ContinuousOn lam (Icc 0 1))
    (hin : ∀ u ∈ Ioo (0:ℝ) 1, lam u ∈ ψ '' ball 0 1) {x0 x1 : ℂ} (hx0 : ‖x0‖ ≤ 1) (hx1 : ‖x1‖ ≤ 1)
    (h0 : ψ x0 = lam 0) (h1 : ψ x1 = lam 1) (u0 : ∀ y ∈ closedBall (0:ℂ) 1, ψ y = lam 0 → y = x0)
    (u1 : ∀ y ∈ closedBall (0:ℂ) 1, ψ y = lam 1 → y = x1) :
    ∃ κ : ℝ → ℂ, ContinuousOn κ (Icc 0 1) ∧ (∀ u ∈ Icc (0:ℝ) 1, κ u ∈ closedBall (0:ℂ) 1 ∧ ψ (κ u) = lam u) ∧
      κ 0 = x0 ∧ κ 1 = x1 ∧ ∀ u ∈ Ioo (0:ℝ) 1, κ u ∈ ball (0:ℂ) 1 := by
  have hbd : ∀ y ∈ closedBall (0:ℂ) 1, ψ y ∈ ψ '' ball 0 1 → y ∈ ball (0:ℂ) 1 := by
    intro y hy h
    rw [mem_ball_zero_iff]
    exact lt_of_le_of_ne (mem_closedBall_zero_iff.1 hy) fun k => disc_boundary hd hc hi k h
  have hex : ∀ u ∈ Icc (0:ℝ) 1, ∃ y ∈ closedBall (0:ℂ) 1, ψ y = lam u := by
    intro u hu
    rcases hu.1.lt_or_eq with h3 | h3
    · rcases hu.2.lt_or_eq with h4 | h4
      · obtain ⟨y, hy, e⟩ := hin u ⟨h3, h4⟩
        exact ⟨y, ball_subset_closedBall hy, e⟩
      · exact ⟨x1, mem_closedBall_zero_iff.2 hx1, by rw [h4, h1]⟩
    · exact ⟨x0, mem_closedBall_zero_iff.2 hx0, by rw [← h3, h0]⟩
  have huniq : ∀ u ∈ Icc (0:ℝ) 1, ∀ y ∈ closedBall (0:ℂ) 1, ψ y = lam u →
      ∀ y' ∈ closedBall (0:ℂ) 1, ψ y' = lam u → y = y' := by
    intro u hu y hy e y' hy' e'
    rcases hu.1.lt_or_eq with h3 | h3
    · rcases hu.2.lt_or_eq with h4 | h4
      · have h5 := hin u ⟨h3, h4⟩
        exact hi (hbd y hy (e ▸ h5)) (hbd y' hy' (e' ▸ h5)) (e.trans e'.symm)
      · rw [u1 y hy (by rw [e, h4]), u1 y' hy' (by rw [e', h4])]
    · rw [u0 y hy (by rw [e, ← h3]), u0 y' hy' (by rw [e', ← h3])]
  choose! κ hκm hκe using hex
  have z0 := left_mem_Icc.2 (zero_le_one (α := ℝ))
  have z1 := right_mem_Icc.2 (zero_le_one (α := ℝ))
  refine ⟨κ, fun u hu => ?_, fun u hu => ⟨hκm u hu, hκe u hu⟩, u0 _ (hκm 0 z0) (hκe 0 z0),
    u1 _ (hκm 1 z1) (hκe 1 z1), fun u hu => ?_⟩
  · refine (isCompact_closedBall (0:ℂ) 1).tendsto_nhds_of_unique_mapClusterPt ?_ fun y hy hcl => ?_
    · filter_upwards [self_mem_nhdsWithin] with v hv
      exact hκm v hv
    obtain ⟨U, hU, hUy⟩ := mapClusterPt_iff_ultrafilter.1 hcl
    have hmemU : ∀ᶠ v in (U : Filter ℝ), v ∈ Icc (0:ℝ) 1 := hU self_mem_nhdsWithin
    have h3 : Tendsto (ψ ∘ κ) U (𝓝 (ψ y)) := by
      refine (hc y hy).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hUy, ?_⟩)
      filter_upwards [hmemU] with v hv
      exact hκm v hv
    have h4 : Tendsto (ψ ∘ κ) U (𝓝 (lam u)) := by
      refine ((hl u hu).tendsto.mono_left hU).congr' ?_
      filter_upwards [hmemU] with v hv
      exact (hκe v hv).symm
    exact huniq u hu y hy (tendsto_nhds_unique h3 h4) _ (hκm u hu) (hκe u hu)
  · have hu' := Ioo_subset_Icc_self hu
    exact hbd _ (hκm u hu') (by rw [hκe u hu']; exact hin u hu)

/-- **The modulus along a trail**, up to its ends. -/
theorem trail_modulus {c₀ ℓ ε' ε : ℝ} (hℓ : 0 < ℓ) (hε : 0 < ε) (hℓε : ℓ ≤ ε') (hε' : 2 * ε' ≤ ε)
    (hε1 : ε' ≤ 1 / 2) (hℓc : ℓ < c₀ / 2) (hε'c : ε' < c₀ / 2) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ψ : ℂ → ℂ, DifferentiableOn ℂ ψ (ball 0 1) →
      ContinuousOn ψ (closedBall 0 1) → InjOn ψ (ball 0 1) → MapsTo ψ (ball 0 1) (ball 0 1) →
      ball (ψ 0) c₀ ⊆ ψ '' ball 0 1 →
      ∀ lam κ : ℝ → ℂ, ContinuousOn lam (Icc 0 1) → ContinuousOn κ (Icc 0 1) →
        (∀ u ∈ Icc (0:ℝ) 1, κ u ∈ closedBall (0:ℂ) 1 ∧ ψ (κ u) = lam u) →
        (∀ u ∈ Ioo (0:ℝ) 1, κ u ∈ ball (0:ℂ) 1) →
        (∃ u ∈ Ioo (0:ℝ) 1, lam u = ψ 0) → (∀ u ∈ Ioo (0:ℝ) 1, Joined (ψ '' ball 0 1) (lam u) ℓ ε') →
        ∀ u ∈ Icc (0:ℝ) 1, ∀ y ∈ closedBall (0:ℂ) 1, ‖κ u - y‖ < δ → ‖lam u - ψ y‖ ≤ ε := by
  obtain ⟨δ, hδ, H⟩ := disc_modulus hℓ hε hℓε hε' hε1 hℓc hε'c
  refine ⟨δ, hδ, fun ψ hd hc hi hm hb lam κ hl hκ hκe hκb ⟨u0, hu0, e0⟩ hJ => ?_⟩
  have hin : ∀ u ∈ Ioo (0:ℝ) 1, lam u ∈ ψ '' ball 0 1 := fun u hu =>
    ⟨κ u, hκb u hu, (hκe u (Ioo_subset_Icc_self hu)).2⟩
  have hMi : ∀ u ∈ Ioo (0:ℝ) 1, ∀ y ∈ ball (0:ℂ) 1, ‖κ u - y‖ < δ → ‖lam u - ψ y‖ ≤ ε := by
    intro u hu y hy h3
    rw [← (hκe u (Ioo_subset_Icc_self hu)).2]
    have hsub : uIcc u u0 ⊆ Ioo (0:ℝ) 1 := ordConnected_Ioo.uIcc_subset hu hu0
    refine H ψ hd hc hi hm hb (κ u) (hκb u hu) y hy ⟨lam '' uIcc u u0,
      isPreconnected_uIcc.image _ (hl.mono (hsub.trans Ioo_subset_Icc_self)), ?_, ?_, ?_, ?_⟩ h3
    · rintro _ ⟨v, hv, rfl⟩
      exact hin v (hsub hv)
    · rw [(hκe u (Ioo_subset_Icc_self hu)).2]
      exact ⟨u, left_mem_uIcc, rfl⟩
    · exact ⟨u0, right_mem_uIcc, e0⟩
    · rintro _ ⟨v, hv, rfl⟩
      exact hJ v (hsub hv)
  intro u hu y hy h3
  set un : ℕ → ℝ := fun n => u + (1/2 - u) / (n + 2) with hun
  set yn : ℕ → ℂ := fun n => ((1 - 1 / (n + 2) : ℝ):ℂ) * y with hyn
  have h0 : Tendsto (fun n : ℕ => 1 / ((n:ℝ) + 2)) atTop (𝓝 0) := by
    refine tendsto_const_nhds.div_atTop ?_
    exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hq : ∀ n : ℕ, 0 < 1 / ((n:ℝ) + 2) ∧ 1 / ((n:ℝ) + 2) ≤ 1 / 2 := fun n => by
    refine ⟨by positivity, one_div_le_one_div_of_le two_pos ?_⟩
    have : (0:ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hunm : ∀ n, un n ∈ Ioo (0:ℝ) 1 := by
    intro n
    have e : un n = u * (1 - 1 / ((n:ℝ) + 2)) + 1 / 2 * (1 / ((n:ℝ) + 2)) := by
      simp only [hun]
      ring
    obtain ⟨hq0, hq1⟩ := hq n
    have h4 : 0 ≤ u * (1 - 1 / ((n:ℝ) + 2)) := mul_nonneg hu.1 (by linarith)
    have h5 : u * (1 - 1 / ((n:ℝ) + 2)) ≤ 1 * (1 - 1 / ((n:ℝ) + 2)) :=
      mul_le_mul_of_nonneg_right hu.2 (by linarith)
    rw [e]
    constructor <;> linarith
  have hynm : ∀ n, yn n ∈ ball (0:ℂ) 1 := by
    intro n
    obtain ⟨hq0, hq1⟩ := hq n
    rw [mem_ball_zero_iff]
    simp only [hyn]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    refine lt_of_le_of_lt (mul_le_of_le_one_right (by linarith)
      (mem_closedBall_zero_iff.1 hy)) (by linarith)
  have hunt : Tendsto un atTop (𝓝 u) := by
    have h4 := (h0.const_mul (1/2 - u)).const_add u
    rw [mul_zero, add_zero] at h4
    refine h4.congr fun n => ?_
    simp only [hun]
    ring
  have hynt : Tendsto yn atTop (𝓝 y) := by
    have h4 := ((h0.const_sub 1).ofReal).mul_const y
    rw [sub_zero, Complex.ofReal_one, one_mul] at h4
    exact h4
  have hut : Tendsto un atTop (𝓝[Icc 0 1] u) :=
    tendsto_nhdsWithin_iff.2 ⟨hunt, Eventually.of_forall fun n => Ioo_subset_Icc_self (hunm n)⟩
  have hκt : Tendsto (fun n => κ (un n)) atTop (𝓝 (κ u)) := (hκ u hu).tendsto.comp hut
  have hψt : Tendsto (fun n => ψ (yn n)) atTop (𝓝 (ψ y)) :=
    (hc y hy).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨hynt, Eventually.of_forall fun n => ball_subset_closedBall (hynm n)⟩)
  refine le_of_tendsto (((hl u hu).tendsto.comp hut).sub hψt).norm ?_
  filter_upwards [(hκt.sub hynt).norm.eventually_lt_const h3] with n hn
  exact hMi _ (hunm n) _ (hynm n) hn

/-! ### Real points -/

section Calc

variable {z1 : ℂ}

theorem sub_conj_norm (hz1 : 0 < z1.im) : ‖z1 - conj z1‖ = 2 * z1.im := by
  rw [Complex.sub_conj, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (by linarith)]

theorem mob_zero : mob z1 (pt 0) = z1 / conj z1 := by
  rw [mob_pt, zero_sub, zero_sub, neg_div_neg_eq]

theorem calc_angle (hz1 : 0 < z1.im) {δ : ℝ} (h3 : δ ≤ ‖mob z1 (pt 0) - 1‖) : δ * ‖z1‖ ≤ 2 * z1.im := by
  have hz10 : z1 ≠ 0 := fun h => by
    rw [h, Complex.zero_im] at hz1
    exact lt_irrefl _ hz1
  have hb0 : 0 < ‖z1‖ := norm_pos_iff.2 hz10
  have hz1c : conj z1 ≠ 0 := by simpa using hz10
  have e : mob z1 (pt 0) - 1 = (z1 - conj z1) / conj z1 := by
    rw [mob_zero]
    field_simp
  rwa [e, norm_div, sub_conj_norm hz1, Complex.norm_conj, le_div_iff₀ hb0] at h3

theorem calc_low (hz1 : 0 < z1.im) {δ : ℝ} {v : ℂ} (hv : v.im = 0)
    (h3 : δ ≤ ‖mob z1 (pt 0) - mob z1 (pt v)‖) : δ * ‖z1‖ / 4 ≤ ‖v‖ := by
  have hz10 : z1 ≠ 0 := fun h => by
    rw [h, Complex.zero_im] at hz1
    exact lt_irrefl _ hz1
  have hb0 : 0 < ‖z1‖ := norm_pos_iff.2 hz10
  have hz1c : conj z1 ≠ 0 := by simpa using hz10
  have hD := sub_conj_ne hz1 hv.ge
  have e : mob z1 (pt 0) - mob z1 (pt v) = v * (z1 - conj z1) / ((v - conj z1) * conj z1) := by
    rw [mob_zero, mob_pt, div_sub_div _ _ hz1c hD, mul_comm (conj z1) (v - conj z1)]
    congr 1
    ring
  have h4 : z1.im ≤ ‖v - conj z1‖ := by
    have := (le_abs_self _).trans (Complex.abs_im_le_norm (v - conj z1))
    rwa [Complex.sub_im, Complex.conj_im, hv, zero_sub, neg_neg] at this
  have hDn : 0 < ‖v - conj z1‖ := norm_pos_iff.2 hD
  rw [e, norm_div, norm_mul, norm_mul, sub_conj_norm hz1, Complex.norm_conj,
    le_div_iff₀ (mul_pos hDn hb0)] at h3
  have h5 : ‖v‖ * (2 * z1.im) ≤ ‖v‖ * (2 * ‖v - conj z1‖) :=
    mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
  have h6 : δ * ‖z1‖ * ‖v - conj z1‖ ≤ 2 * ‖v‖ * ‖v - conj z1‖ := by
    linear_combination h3 + h5
  have h7 := le_of_mul_le_mul_right h6 hDn
  have := norm_nonneg v
  linarith

theorem calc_up (hz1 : 0 < z1.im) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) {v : ℂ} (hv : v.im = 0)
    (h3 : δ ≤ ‖1 - mob z1 (pt v)‖) : ‖v‖ ≤ 3 * ‖z1‖ / δ := by
  have hD := sub_conj_ne hz1 hv.ge
  have e : 1 - mob z1 (pt v) = (z1 - conj z1) / (v - conj z1) := by
    rw [mob_pt]
    field_simp
    ring
  have hDn : 0 < ‖v - conj z1‖ := norm_pos_iff.2 hD
  rw [e, norm_div, sub_conj_norm hz1, le_div_iff₀ hDn] at h3
  have h4 : z1.im ≤ ‖z1‖ := (le_abs_self _).trans (Complex.abs_im_le_norm z1)
  have h5 : ‖v - conj z1‖ ≤ 2 * ‖z1‖ / δ := by
    rw [le_div_iff₀ hδ]
    linear_combination h3 + 2 * h4
  have h6 := norm_sub_norm_le v (conj z1)
  rw [Complex.norm_conj] at h6
  have h7 : ‖z1‖ ≤ ‖z1‖ / δ := le_div_self (norm_nonneg _) hδ hδ1
  have e2 : 3 * ‖z1‖ / δ = 2 * ‖z1‖ / δ + ‖z1‖ / δ := by ring
  rw [e2]
  linarith

end Calc

end IGBlueprint.Lib.N11_4FrW
