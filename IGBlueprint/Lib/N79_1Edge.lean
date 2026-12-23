import IGBlueprint.Lib.N4_1BVGeneral
import IGBlueprint.Lib.HarmBoundary
import IGBlueprint.Lib.N27_4LandingAngle
import IGBlueprint.Lib.N6_4Sup
import IGBlueprint.Lib.N79_1Nest

/-! # A field read through a chart of a half disc, next to a field of the half plane
For node 79.1. A field of a window `U` is read through a conformal map `f` of a half disc into `U`
which leaves every compact subset of `U` at the diameter. On a smaller half disc its law is
equivalent to the law of a half plane field, when the difference of the two means is harmonic,
bounded and tends to `0` at all but finitely many points of the diameter.

The second part reads lines of that half plane in the coordinate `-iζ`: the arcs of the image of a
simple curve are the images of its arcs, and a curve which stays in a half disc until it leaves it
has its trace in the closed disc. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Metric Filter Topology Complex InnerProductSpace

namespace IGBlueprint.Lib.N79_1Edge

open QuantumZipper (H)
open IGBlueprint.Lib.N4_1
open IGBlueprint.Lib.N25_2 (equivalent_trans equivalent_symm)

/-- The upper half disc of radius `ρ` about the real point `x`. -/
def halfBall (x ρ : ℝ) : Window :=
  ⟨ball (x : ℂ) ρ ∩ H, isOpen_ball.inter QuantumZipper.isOpen_H⟩

theorem convex_halfBall (x ρ : ℝ) : Convex ℝ (points (halfBall x ρ)) :=
  (convex_ball _ _).inter (convex_halfSpace_im_gt 0)

theorem nonempty_halfBall (x : ℝ) {ρ : ℝ} (hρ : 0 < ρ) : (points (halfBall x ρ)).Nonempty := by
  refine ⟨(x : ℂ) + (ρ / 2 : ℝ) * I, ?_, ?_⟩
  · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Complex.norm_I,
      mul_one, Real.norm_of_nonneg (by linarith)]
    linarith
  · show 0 < ((x : ℂ) + (ρ / 2 : ℝ) * I).im
    simp [hρ]

theorem region_halfBall (x : ℝ) {ρ : ℝ} (hρ : 0 < ρ) : IsRegion (points (halfBall x ρ)) :=
  ⟨(halfBall x ρ).isOpen, nonempty_halfBall x hρ, (convex_halfBall x ρ).isPreconnected⟩

theorem mem_closure_halfBall {x ρ t : ℝ} (ht : |t - x| < ρ) :
    (t : ℂ) ∈ closure (points (halfBall x ρ)) := by
  have hρ : 0 < ρ := (abs_nonneg _).trans_lt ht
  refine Metric.mem_closure_iff.2 fun e he => ?_
  set s := min (e / 2) ((ρ - |t - x|) / 2) with hs
  have hs0 : 0 < s := lt_min (by linarith) (by linarith)
  have hd : dist ((t : ℂ) + (s : ℂ) * I) (t : ℂ) = s := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Complex.norm_I,
      mul_one, Real.norm_of_nonneg hs0.le]
  refine ⟨(t : ℂ) + (s : ℂ) * I, ⟨?_, ?_⟩, ?_⟩
  · have htx : dist (t : ℂ) (x : ℂ) = |t - x| := by
      rw [dist_eq_norm, ← ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rw [mem_ball]
    have h1 := dist_triangle ((t : ℂ) + (s : ℂ) * I) (t : ℂ) (x : ℂ)
    have h2 : s ≤ (ρ - |t - x|) / 2 := min_le_right _ _
    linarith
  · show 0 < ((t : ℂ) + (s : ℂ) * I).im
    simpa using hs0
  · rw [dist_comm, hd]
    exact (min_le_left _ _).trans_lt (by linarith)

theorem contacts_halfBall {x ρ t : ℝ} (ht : (t : ℂ) ∈ closure (points (halfBall x ρ))) :
    |t - x| ≤ ρ := by
  have h1 : closure (points (halfBall x ρ)) ⊆ closedBall (x : ℂ) ρ :=
    (closure_mono inter_subset_left).trans closure_ball_subset_closedBall
  have h2 := h1 ht
  rwa [mem_closedBall, dist_eq_norm, ← ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h2

/-- A conformal map of a half disc has a continuous argument of its derivative. -/
theorem exists_lift_halfBall {x ρ : ℝ} (hρ : 0 < ρ) {f : ℂ → ℂ}
    (hd : DifferentiableOn ℂ f (points (halfBall x ρ))) (hi : InjOn f (points (halfBall x ρ))) :
    ∃ ℓ, Lift (points (halfBall x ρ)) f ℓ := by
  have hne : ∀ z ∈ points (halfBall x ρ), deriv f z ≠ 0 := fun z hz =>
    QuantumZipper.CA.deriv_ne_zero_of_injOn (halfBall x ρ).isOpen hd hi hz
  obtain ⟨c, hc⟩ := nonempty_halfBall x hρ
  have harg : ArgOf (arg (deriv f c)) (deriv f c) := by
    refine ⟨hne c hc, ?_⟩
    rw [show cis (arg (deriv f c)) = Complex.exp (arg (deriv f c) * I) from rfl,
      Complex.norm_mul_exp_arg_mul_I]
  obtain ⟨ℓ, h1, h2, -⟩ := IGBlueprint.N27_4LandingAngle.exists_lift
    ((convex_halfBall x ρ).starConvex hc) hc (hd.deriv (halfBall x ρ).isOpen).continuousOn hne harg
  exact ⟨ℓ, h1, h2⟩

/-- **The comparison at a flat boundary.** -/
theorem equivalent_halfBall {x ρ ε σ : ℝ} (hε : 0 < ε) (hερ : ε < ρ) {U : Window}
    {m M a : ℂ → ℝ} {f : ℂ → ℂ} {F : Set ℝ} (hF : F.Finite)
    (hU : Greenian U) (hm : Harmonic (points U) m)
    (hfd : DifferentiableOn ℂ f (points (halfBall x ρ))) (hfi : InjOn f (points (halfBall x ρ)))
    (hfU : MapsTo f (points (halfBall x ρ)) (points U))
    (ha : HarmonicOnNhd a (points (halfBall x ρ))) (hM : HarmonicOnNhd M H)
    (hfar : ∀ t : ℝ, |t - x| < ρ → ∀ K ⊆ points U, IsCompact K →
      ∀ᶠ z in 𝓝[H] (t : ℂ), f z ∉ K)
    (hbd : ∃ B, ∀ z ∈ points (halfBall x ρ), |m (f z) - σ * a z - M z| ≤ B)
    (hlim : ∀ t : ℝ, |t - x| < ρ → t ∉ F →
      Tendsto (fun z => m (f z) - σ * a z - M z) (𝓝[H] (t : ℂ)) (𝓝 0)) :
    Equivalent ((gffLaw U m).map (coordField (halfBall x ε) f a σ))
      ((gffLaw hWin M).map (restrictField (halfBall x ε))) := by
  have hρ : 0 < ρ := hε.trans hερ
  set O := halfBall x ρ with hO
  set Ob := halfBall x ε with hOb
  have hOH : points O ⊆ H := inter_subset_right
  have hObO : points Ob ⊆ points O := inter_subset_inter_left _ (ball_subset_ball hερ.le)
  have hclO : closure (points Ob) ∩ H ⊆ points O := fun z hz => by
    have h1 : closure (points Ob) ⊆ closedBall (x : ℂ) ε :=
      (closure_mono inter_subset_left).trans closure_ball_subset_closedBall
    exact ⟨closedBall_subset_ball hερ (h1 hz.1), hz.2⟩
  have hObc : IsCompact (closure (points Ob)) :=
    (isBounded_ball.subset inter_subset_left).isCompact_closure
  have hne : (points Ob).Nonempty := nonempty_halfBall x hε
  have hsub : ∀ t : ℝ, |t - x| ≤ ε → ∀ z ∈ ball (t : ℂ) (ρ - ε) ∩ H, z ∈ points O := by
    intro t ht z hz
    refine ⟨?_, hz.2⟩
    have htx : dist (t : ℂ) (x : ℂ) = |t - x| := by
      rw [dist_eq_norm, ← ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have h1 := dist_triangle z (t : ℂ) (x : ℂ)
    have h2 : dist z (t : ℂ) < ρ - ε := hz.1
    rw [mem_ball]; linarith
  have hcon : ∀ t : ℝ, (t : ℂ) ∈ closure (points Ob) → ∃ r : ℝ, 0 < r ∧
      ball (t : ℂ) r ∩ H ⊆ points O := fun t ht =>
    ⟨ρ - ε, by linarith, hsub t (contacts_halfBall ht)⟩
  have hnear : ∀ t : ℝ, (t : ℂ) ∈ closure (points Ob) → ∀ s ∈ Ioo (t - (ρ - ε)) (t + (ρ - ε)),
      |s - x| < ρ := by
    intro t ht s hs
    have h1 := abs_le.1 (contacts_halfBall ht)
    rw [abs_lt]; constructor <;> linarith [hs.1, hs.2, h1.1, h1.2]
  -- the corridor which gives the boundary vanishing
  obtain ⟨ℓ, hℓ⟩ := exists_lift_halfBall hρ hfd hfi
  let C : Corridor := ⟨O, Ob, x, x + ε / 2, f, ℓ⟩
  have hint : ∀ t : ℝ, |t - x| < ε → t ∈ interior C.contacts := fun t ht => by
    refine mem_interior_iff_mem_nhds.2 ?_
    filter_upwards [(isOpen_lt (continuous_abs.comp (continuous_id.sub continuous_const))
      continuous_const).mem_nhds ht] with u hu using mem_closure_halfBall hu
  have hfit : C.fits U := by
    refine ⟨hU, region_halfBall x hρ, hOH, region_halfBall x hε, hObc, hclO, hObO, ?_,
      hint x (by simpa using hε), hint (x + ε / 2) ?_, hfd, hfi, hfU, hℓ, fun t ht =>
      ⟨ρ - ε, by linarith, hsub t (contacts_halfBall ht), fun s hs K hK hKc =>
        hfar s (hnear t ht s hs) K hK hKc⟩⟩
    · show x ≠ x + ε / 2; intro h; linarith
    · rw [add_sub_cancel_left, abs_of_pos (by linarith)]; linarith
  have hBV : BV U (imgWin O f hfd hfi) f Ob :=
    IGBlueprint.Lib.N4_1BVGeneral.corridor_BV C U hfit hfd hfi
  have hac : ContinuousOn a (points O) := fun z hz =>
    (ha z hz).1.continuousAt.continuousWithinAt
  have h1 := equivalent_pull (σ := σ) hU.2 hm.continuousOn hOH hObO hObc hclO hne hcon hfd hfi
    hfU (fun z hz => (hℓ.2 z hz).1) hac hBV
  -- the mean shift
  have hMc : ContinuousOn M H := fun z hz => (hM z hz).1.continuousAt.continuousWithinAt
  have hs₁ : ContinuousOn (fun z => m (f z) - σ * a z) (points O) :=
    (hm.continuousOn.comp hfd.continuousOn hfU).sub (continuousOn_const.mul hac)
  have hdiff : HarmonicOnNhd (fun z => m (f z) - σ * a z - M z) (points O) := by
    intro z hz
    have h2 := harmonicAt_comp (hm (f z) (hfU hz)) (hfd.analyticAt (O.isOpen.mem_nhds hz))
    have h3 := (ha z hz).const_smul (c := σ)
    exact (h2.sub h3).sub (hM z (hOH hz))
  have hzero : ∀ t ∈ Ioo (x - ρ) (x + ρ),
      Tendsto (fun z => m (f z) - σ * a z - M z) (𝓝[H] (t : ℂ)) (𝓝 0) := by
    refine IGBlueprint.Lib.HarmRemovable.tendsto_zero_of_finite hF hdiff ?_ fun s hs hsF =>
      hlim s (abs_lt.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩) hsF
    intro t _ ht
    have htx : |t - x| < ρ := abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
    obtain ⟨B, hB⟩ := hbd
    refine ⟨ρ - |t - x|, by linarith, B, fun z hz => hB z ⟨?_, hz.2⟩⟩
    have he : dist (t : ℂ) (x : ℂ) = |t - x| := by
      rw [dist_eq_norm, ← ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have h2 := dist_triangle z (t : ℂ) (x : ℂ)
    have h3 : dist z (t : ℂ) < ρ - |t - x| := hz.1
    rw [mem_ball]; linarith
  have hloc : ∀ t : ℝ, (t : ℂ) ∈ closure (points Ob) → ∃ r : ℝ, 0 < r ∧
      ball (t : ℂ) r ∩ H ⊆ points O ∧ ∀ s ∈ Ioo (t - r) (t + r),
        Tendsto (fun z => (m (f z) - σ * a z) - M z) (𝓝[H] (s : ℂ)) (𝓝 0) := by
    intro t ht
    refine ⟨ρ - ε, by linarith, hsub t (contacts_halfBall ht), fun s hs => hzero s ?_⟩
    have h := abs_lt.1 (hnear t ht s hs)
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have h2 := equivalent_ref_shift hOH hObO hObc hclO (hne.mono hObO) (hs₁.mono hObO)
    (hMc.mono (hObO.trans hOH)) hdiff hloc
  have h3 := equivalent_restrict_half (hMc.locallyIntegrableOn hWin.isOpen.measurableSet)
    hOH hObO hObc hclO hne hcon
  exact equivalent_trans h1 (equivalent_trans h2 (equivalent_symm h3))

/-! ### Curves read in the coordinate `-iζ` -/

open IGBlueprint.Lib.N79_1Nest

/-- The rotation `ζ ↦ -iζ` of the sphere. -/
def rot : Sph → Sph := OnePoint.map fun z => -Complex.I * z

private def rotHom : Sph ≃ₜ Sph := (Homeomorph.mulLeft₀ (-Complex.I) (by simp)).onePointCongr

theorem continuous_rot : Continuous rot := rotHom.continuous

theorem injective_rot : Function.Injective rot := rotHom.injective

theorem rot_pt (z : ℂ) : rot (pt z) = pt (-Complex.I * z) := rfl

theorem map_eq_rot {C : Curve} (h : ∀ t ∈ unitInterval, C.run t ≠ OnePoint.infty) :
    C.map (fun x => pt (-Complex.I * value x)) = C.map rot := by
  unfold Curve.map Curve.ofFun
  congr 2
  funext p
  refine propext (forall_congr' fun u => ?_)
  have h1 : pt (-Complex.I * value (C.run u)) = rot (C.run u) := by
    obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 (h u u.2)
    rw [← hz]
    rfl
  simp only [Function.comp_apply, h1]

theorem exists_rot_clock {C : Curve} (hC : C.Simple) :
    ∃ φ : unitInterval → unitInterval, StrictMono φ ∧ Function.Surjective φ ∧ φ 0 = 0 ∧ φ 1 = 1 ∧
      ∀ u : unitInterval, (C.map rot).run (φ u) = rot (C.run u) := by
  obtain ⟨φ, hm, -, hs, h0, h1, hr, -⟩ := IGBlueprint.Lib.N6_4.exists_map_clock (c := C) (F := rot)
    isCompact_univ (subset_univ _) continuous_rot.continuousOn injective_rot.injOn
    (IGBlueprint.Lib.N6_4.not_subsingleton_of_simple hC)
  exact ⟨φ, hm, hs, h0, h1, hr⟩

theorem rot_simple {C : Curve} (hC : C.Simple) : (C.map rot).Simple := by
  obtain ⟨φ, -, hs, -, -, hr⟩ := exists_rot_clock hC
  intro x hx y hy hxy
  obtain ⟨u, hu⟩ := hs ⟨x, hx⟩
  obtain ⟨v, hv⟩ := hs ⟨y, hy⟩
  have hux : ((φ u : unitInterval) : ℝ) = x := congrArg Subtype.val hu
  have hvy : ((φ v : unitInterval) : ℝ) = y := congrArg Subtype.val hv
  rw [← hux, ← hvy, hr, hr] at hxy
  have huv : u = v := Subtype.ext (hC u.2 v.2 (injective_rot hxy))
  rw [← hux, ← hvy, huv]

theorem rot_image {C : Curve} {φ : unitInterval → unitInterval} (hm : StrictMono φ)
    (hs : Function.Surjective φ)
    (hr : ∀ u : unitInterval, (C.map rot).run (φ u) = rot (C.run u)) (a b : unitInterval) :
    (C.map rot).run '' Icc (φ a : ℝ) (φ b) = rot '' (C.run '' Icc (a : ℝ) b) := by
  apply Subset.antisymm
  · rintro _ ⟨t, ht, rfl⟩
    have htI : t ∈ unitInterval := ⟨(φ a).2.1.trans ht.1, ht.2.trans (φ b).2.2⟩
    obtain ⟨u, hu⟩ := hs ⟨t, htI⟩
    have hut : ((φ u : unitInterval) : ℝ) = t := congrArg Subtype.val hu
    have h1 : a ≤ u := hm.le_iff_le.1 (show φ a ≤ φ u by rw [hu]; exact ht.1)
    have h2 : u ≤ b := hm.le_iff_le.1 (show φ u ≤ φ b by rw [hu]; exact ht.2)
    exact ⟨C.run u, ⟨u, ⟨h1, h2⟩, rfl⟩, by rw [← hut, hr]⟩
  · rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    have htI : t ∈ unitInterval := ⟨a.2.1.trans ht.1, ht.2.trans b.2.2⟩
    exact ⟨φ ⟨t, htI⟩, ⟨hm.monotone (show a ≤ ⟨t, htI⟩ from ht.1),
      hm.monotone (show (⟨t, htI⟩ : unitInterval) ≤ b from ht.2)⟩, hr ⟨t, htI⟩⟩

theorem noBranch_rot {C D : Curve} (hC : C.Simple) (hD : D.Simple) (h : NoBranch C D) :
    NoBranch (C.map rot) (D.map rot) := by
  obtain ⟨φ, hm, hs, -, h1, hr⟩ := exists_rot_clock hC
  obtain ⟨ψ, hm', hs', -, h1', hr'⟩ := exists_rot_clock hD
  intro p0 p q0 q hp0 hpp hp1 hq0 hqq hq1 himg hst
  obtain ⟨a0, ha0⟩ := hs ⟨p0, hp0, (hpp.trans hp1).le⟩
  obtain ⟨a, ha⟩ := hs ⟨p, hp0.trans hpp.le, hp1.le⟩
  obtain ⟨b0, hb0⟩ := hs' ⟨q0, hq0, (hqq.trans hq1).le⟩
  obtain ⟨b, hb⟩ := hs' ⟨q, hq0.trans hqq.le, hq1.le⟩
  have e0 : ((φ a0 : unitInterval) : ℝ) = p0 := congrArg Subtype.val ha0
  have e : ((φ a : unitInterval) : ℝ) = p := congrArg Subtype.val ha
  have f0 : ((ψ b0 : unitInterval) : ℝ) = q0 := congrArg Subtype.val hb0
  have f : ((ψ b : unitInterval) : ℝ) = q := congrArg Subtype.val hb
  have haa : a0 < a := hm.lt_iff_lt.1 (show ((φ a0 : unitInterval) : ℝ) < φ a by rw [e0, e]; exact hpp)
  have hbb : b0 < b := hm'.lt_iff_lt.1 (show ((ψ b0 : unitInterval) : ℝ) < ψ b by rw [f0, f]; exact hqq)
  have ha1 : a < 1 := hm.lt_iff_lt.1 (show φ a < φ 1 by
    rw [h1]; show ((φ a : unitInterval) : ℝ) < 1; rw [e]; exact hp1)
  have hb1 : b < 1 := hm'.lt_iff_lt.1 (show ψ b < ψ 1 by
    rw [h1']; show ((ψ b : unitInterval) : ℝ) < 1; rw [f]; exact hq1)
  rw [← e0, ← e, ← f0, ← f, rot_image hm hs hr, rot_image hm' hs' hr'] at himg
  rw [← e0, ← f0, hr, hr'] at hst
  obtain ⟨u, hu, v, hv, huv⟩ := h a0 a b0 b a0.2.1 haa ha1 b0.2.1 hbb hb1
    (injective_rot.image_injective himg) (injective_rot hst)
  have huI : u ∈ unitInterval := ⟨a.2.1.trans hu.1.le, hu.2⟩
  have hvI : v ∈ unitInterval := ⟨b.2.1.trans hv.1.le, hv.2⟩
  refine ⟨φ ⟨u, huI⟩, ⟨?_, (φ _).2.2⟩, ψ ⟨v, hvI⟩, ⟨?_, (ψ _).2.2⟩, ?_⟩
  · rw [← e]; exact hm (show a < ⟨u, huI⟩ from hu.1)
  · rw [← f]; exact hm' (show b < ⟨v, hvI⟩ from hv.1)
  · rw [← e, ← f, rot_image hm hs hr, rot_image hm' hs' hr']
    exact congrArg (rot '' ·) huv

/-- Two curves which begin together still do so after the rotation. -/
theorem begin_rot {C D : Curve} (hC : C.Simple) (hD : D.Simple)
    (h : ∃ u ∈ Ioc (0 : ℝ) 1, ∃ v ∈ Ioc (0 : ℝ) 1, C.run '' Icc 0 u = D.run '' Icc 0 v) :
    ∃ u ∈ Ioc (0 : ℝ) 1, ∃ v ∈ Ioc (0 : ℝ) 1,
      (C.map rot).run '' Icc 0 u = (D.map rot).run '' Icc 0 v := by
  obtain ⟨φ, hm, hs, h0, -, hr⟩ := exists_rot_clock hC
  obtain ⟨ψ, hm', hs', h0', -, hr'⟩ := exists_rot_clock hD
  obtain ⟨u, hu, v, hv, huv⟩ := h
  have huI : u ∈ unitInterval := ⟨hu.1.le, hu.2⟩
  have hvI : v ∈ unitInterval := ⟨hv.1.le, hv.2⟩
  refine ⟨φ ⟨u, huI⟩, ⟨?_, (φ _).2.2⟩, ψ ⟨v, hvI⟩, ⟨?_, (ψ _).2.2⟩, ?_⟩
  · have h1 : φ 0 < φ ⟨u, huI⟩ := hm (show (0 : unitInterval) < ⟨u, huI⟩ from hu.1)
    rw [h0] at h1
    exact h1
  · have h1 : ψ 0 < ψ ⟨v, hvI⟩ := hm' (show (0 : unitInterval) < ⟨v, hvI⟩ from hv.1)
    rw [h0'] at h1
    exact h1
  · have e1 := rot_image hm hs hr 0 ⟨u, huI⟩
    have e2 := rot_image hm' hs' hr' 0 ⟨v, hvI⟩
    rw [h0] at e1
    rw [h0'] at e2
    change (C.map rot).run '' Icc 0 (φ ⟨u, huI⟩ : ℝ) = rot '' (C.run '' Icc 0 u) at e1
    change (D.map rot).run '' Icc 0 (ψ ⟨v, hvI⟩ : ℝ) = rot '' (D.run '' Icc 0 v) at e2
    rw [e1, e2, huv]

theorem rot_start {C : Curve} (hC : C.Simple) : (C.map rot).run 0 = rot (C.run 0) := by
  obtain ⟨φ, -, -, h0, -, hr⟩ := exists_rot_clock hC
  have h := hr 0
  rw [h0] at h
  exact h

/-- Simple curves in sets which meet in at most one point do not branch. -/
theorem noBranch_of_subsingleton {C D : Curve} {K L : Set Sph} (hC : C.Simple)
    (hK : ∀ t ∈ unitInterval, C.run t ∈ K) (hL : ∀ t ∈ unitInterval, D.run t ∈ L)
    (h : (K ∩ L).Subsingleton) : NoBranch C D := by
  intro p0 p q0 q hp0 hpp hp1 hq0 hqq hq1 himg _
  have hI : ∀ r ∈ Icc p0 p, r ∈ unitInterval := fun r hr => ⟨hp0.trans hr.1, hr.2.trans hp1.le⟩
  have hmem : ∀ r ∈ Icc p0 p, C.run r ∈ K ∩ L := fun r hr => by
    refine ⟨hK r (hI r hr), ?_⟩
    have h1 : C.run r ∈ D.run '' Icc q0 q := himg ▸ mem_image_of_mem C.run hr
    obtain ⟨s, hs, he⟩ := h1
    rw [← he]
    exact hL s ⟨hq0.trans hs.1, hs.2.trans hq1.le⟩
  have h0 : p0 ∈ Icc p0 p := ⟨le_rfl, hpp.le⟩
  have h1 : p ∈ Icc p0 p := ⟨hpp.le, le_rfl⟩
  exact absurd (hC (hI p0 h0) (hI p h1) (h (hmem p0 h0) (hmem p h1))) hpp.ne

/-! ### A curve stopped at its first exit from a half disc -/

/-- The half disc with its diameter, as in the lines from the left edge. -/
def halfD (c ε : ℝ) : Set Sph := pt '' {ζ : ℂ | 0 ≤ ζ.im ∧ ‖ζ + c‖ < ε}

/-- A curve stopped at its first exit stays in the closed disc. -/
theorem through_mem {C : Curve} {c ε x : ℝ} (hx : |x + c| < ε)
    (h0 : (C.through (halfD c ε)ᶜ).run 0 = pt (x : ℂ)) :
    ∀ t ∈ unitInterval, (C.through (halfD c ε)ᶜ).run t ∈ pt '' closedBall (-(c : ℂ)) ε := by
  set S : Set Sph := (halfD c ε)ᶜ with hS
  set K : Set Sph := pt '' closedBall (-(c : ℂ)) ε with hK
  have hKc : IsClosed K :=
    ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed
  set T := C.firstTime S with hT
  have hTI : T ∈ unitInterval :=
    ⟨le_csInf ⟨1, mem_insert _ _⟩ (by rintro y (rfl | hy); exacts [zero_le_one, hy.1.1]),
      csInf_le ⟨0, by rintro y (rfl | hy); exacts [zero_le_one, hy.1.1]⟩ (mem_insert _ _)⟩
  have hrun : ∀ s ∈ unitInterval, (C.through S).run s = C.run (T * s) := fun s hs =>
    IGBlueprint.Lib.N1_1.part_run C hTI hs
  have hlt : ∀ t, 0 ≤ t → t < T → C.run t ∈ K := by
    intro t ht htT
    have htI : t ∈ unitInterval := ⟨ht, htT.le.trans hTI.2⟩
    have hn : C.run t ∉ S := fun hm => by
      have h1 : C.firstTime S ≤ t := by
        refine csInf_le ⟨0, ?_⟩ (mem_insert_of_mem _ ⟨htI, hm⟩)
        rintro y (rfl | hy)
        exacts [zero_le_one, hy.1.1]
      exact not_lt_of_ge h1 htT
    obtain ⟨z, hz, he⟩ := not_not.1 hn
    refine ⟨z, ?_, he⟩
    rw [mem_closedBall, dist_eq_norm, sub_neg_eq_add]
    exact hz.2.le
  have h00 : C.run 0 ∈ K := by
    have h1 : C.run 0 = pt (x : ℂ) := by
      have h2 := hrun 0 ⟨le_rfl, zero_le_one⟩
      rw [mul_zero] at h2
      rw [← h2]
      exact h0
    refine ⟨x, ?_, h1.symm⟩
    rw [mem_closedBall, dist_eq_norm, sub_neg_eq_add, ← ofReal_add, Complex.norm_real,
      Real.norm_eq_abs]
    exact hx.le
  have hle : ∀ t, 0 ≤ t → t ≤ T → C.run t ∈ K := by
    intro t ht htT
    rcases htT.lt_or_eq with h | h
    · exact hlt t ht h
    rcases hTI.1.lt_or_eq with hpos | hzero
    · have hcl : t ∈ closure (Ico 0 T) := by
        rw [closure_Ico hpos.ne, h]
        exact ⟨hTI.1, le_rfl⟩
      have hsub : Ico 0 T ⊆ unitInterval := fun s hs => ⟨hs.1, hs.2.le.trans hTI.2⟩
      have htI : t ∈ unitInterval := ⟨ht, h ▸ hTI.2⟩
      have hc : ContinuousWithinAt C.run (Ico 0 T) t :=
        ((IGBlueprint.Lib.N1_2.continuousOn_run C) t htI).mono hsub
      exact hKc.closure_subset_iff.2 (image_subset_iff.2 fun s hs => hlt s hs.1 hs.2)
        (hc.mem_closure_image hcl)
    · rw [h, ← hzero]
      exact h00
  intro s hs
  rw [hrun s hs]
  exact hle _ (mul_nonneg hTI.1 hs.1) (mul_le_of_le_one_right hTI.1 hs.2)

theorem ne_infty_of_mem {c ε : ℝ} {x : Sph} (h : x ∈ pt '' closedBall (-(c : ℂ)) ε) :
    x ≠ OnePoint.infty := by
  obtain ⟨z, -, rfl⟩ := h
  exact OnePoint.coe_ne_infty z

/-- Closed discs on the axis which are not closer than the sum of the radii meet in at most one point. -/
theorem subsingleton_discs {c ε c' ε' : ℝ} (h : ε + ε' ≤ |c - c'|) :
    (pt '' closedBall (-(c : ℂ)) ε ∩ pt '' closedBall (-(c' : ℂ)) ε').Subsingleton := by
  have key : ∀ z : ℂ, pt z ∈ pt '' closedBall (-(c : ℂ)) ε ∩ pt '' closedBall (-(c' : ℂ)) ε' →
      |z.re + c| = ε ∧ |z.re + c'| = ε' ∧ z.im = 0 ∧
        (z.re + c) - (z.re + c') = c - c' := by
    intro z hz
    have inj : Function.Injective pt := OnePoint.coe_injective
    have h1 : ‖z + c‖ ≤ ε := by
      have := (inj.mem_set_image).1 hz.1
      rwa [mem_closedBall, dist_eq_norm, sub_neg_eq_add] at this
    have h2 : ‖z + c'‖ ≤ ε' := by
      have := (inj.mem_set_image).1 hz.2
      rwa [mem_closedBall, dist_eq_norm, sub_neg_eq_add] at this
    have r1 : |z.re + c| ≤ ‖z + c‖ := by simpa using Complex.abs_re_le_norm (z + c)
    have r2 : |z.re + c'| ≤ ‖z + c'‖ := by simpa using Complex.abs_re_le_norm (z + c')
    have h3 : |c - c'| ≤ |z.re + c| + |z.re + c'| := by
      rw [show c - c' = (z.re + c) - (z.re + c') by ring]
      exact abs_sub _ _
    have e1 : |z.re + c| = ε := le_antisymm (r1.trans h1) (by linarith [r2.trans h2])
    have e2 : |z.re + c'| = ε' := le_antisymm (r2.trans h2) (by linarith [r1.trans h1])
    refine ⟨e1, e2, ?_, by ring⟩
    have hn : ‖z + c‖ = |z.re + c| := le_antisymm (by rw [e1]; exact h1) r1
    have hsq := congrArg (· ^ 2) hn
    simp only [sq_abs, Complex.sq_norm, Complex.normSq_apply, add_re, ofReal_re, add_im,
      ofReal_im, add_zero] at hsq
    exact mul_self_eq_zero.1 (by nlinarith)
  rintro x hx y hy
  obtain ⟨z, -, rfl⟩ := hx.1
  obtain ⟨w, -, rfl⟩ := hy.1
  obtain ⟨a1, a2, a3, -⟩ := key z hx
  obtain ⟨b1, b2, b3, -⟩ := key w hy
  have hre : z.re = w.re := by
    have hε : 0 ≤ ε := a1 ▸ abs_nonneg _
    have hε' : 0 ≤ ε' := a2 ▸ abs_nonneg _
    have hsum : |c - c'| = ε + ε' := by
      refine le_antisymm ?_ h
      rw [show c - c' = (z.re + c) - (z.re + c') by ring, ← a1, ← a2]
      exact abs_sub _ _
    have u1 := abs_le.1 a1.le
    have u2 := abs_le.1 a2.le
    have v1 := abs_le.1 b1.le
    have v2 := abs_le.1 b2.le
    rcases le_total c' c with hc | hc
    · rw [abs_of_nonneg (by linarith)] at hsum
      linarith [u1.2, u2.1, v1.2, v2.1]
    · rw [abs_of_nonpos (by linarith)] at hsum
      linarith [u1.1, u2.2, v1.1, v2.2]
  exact congrArg pt (Complex.ext hre (a3.trans b3.symm))

end IGBlueprint.Lib.N79_1Edge
