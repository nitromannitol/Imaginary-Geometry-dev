import IGBlueprint.Lib.N4_1BVGeneral
import IGBlueprint.Lib.HarmBoundary
import IGBlueprint.Lib.N27_4LandingAngle

/-! # A field read through a chart of a half disc, next to a field of the half plane
For node 79.1. A field of a window `U` is read through a conformal map `f` of a half disc into `U`
which leaves every compact subset of `U` at the diameter. On a smaller half disc its law is
equivalent to the law of a half plane field, when the difference of the two means is harmonic,
bounded and tends to `0` at all but finitely many points of the diameter. -/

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

end IGBlueprint.Lib.N79_1Edge
