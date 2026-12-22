import InteractingSLE.Foundations.Complex.Kernel
import IGBlueprint.Lib.N27_1FinArg
import IGBlueprint.Lib.N5_3LiftBase

/-!
# Node 27.1, piece Q5: lifts on the logarithm of a simply connected neighbourhood of zero

For `U` open, simply connected, `0 ∈ U`, the set `{u | exp u ∈ U}` is a retract of a half-plane (or the
plane): `exists_retract`. So a continuous nonvanishing function of a pair of its points has a continuous
argument with a prescribed value at one pair: `exists_pair_lift`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N27_1Q5

open IGBlueprint IGBlueprint.Lib

/-- The logarithm of a region. -/
def logSet (U : Set ℂ) : Set ℂ := {u | Complex.exp u ∈ U}

theorem isOpen_logSet {U : Set ℂ} (hU : IsOpen U) : IsOpen (logSet U) :=
  hU.preimage Complex.continuous_exp

/-- An injective holomorphic map which fixes zero is `z exp (k z)`. -/
theorem exists_factor {U : Set ℂ} (hU : IsOpen U) (hUs : IsSimplyConnected U) (h0 : (0 : ℂ) ∈ U)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) (hi : InjOn f U) (hf0 : f 0 = 0) :
    ∃ k : ℂ → ℂ, DifferentiableOn ℂ k U ∧ ∀ z ∈ U, z * Complex.exp (k z) = f z := by
  have hd : DifferentiableOn ℂ (dslope f 0) U :=
    (Complex.differentiableOn_dslope (hU.mem_nhds h0)).2 hf
  have hn : ∀ z ∈ U, dslope f 0 z ≠ 0 := by
    intro z hz
    by_cases h : z = 0
    · subst h; rw [dslope_same]
      exact QuantumZipper.CA.Koebe.deriv_ne_zero_of_injOn hU hf hi h0
    · rw [dslope_of_ne _ h, slope_def_field, hf0, sub_zero, sub_zero]
      refine div_ne_zero (fun h1 => h (hi hz h0 (h1.trans hf0.symm))) h
  obtain ⟨k, hk, he⟩ := InteractingSLE.exists_differentiableOn_exp_eq_of_isSimplyConnected hU hUs hd hn
  refine ⟨k, hk, fun z hz => ?_⟩
  rw [he z hz]
  have := sub_smul_dslope f 0 z
  rwa [hf0, sub_zero, sub_zero, smul_eq_mul] at this

/-- **The logarithm of a simply connected neighbourhood of zero is a retract of a convex set.** -/
theorem exists_retract {U : Set ℂ} (hU : IsOpen U) (hUs : IsSimplyConnected U) (h0 : (0 : ℂ) ∈ U) :
    ∃ (L : Set ℂ) (χ κ : ℂ → ℂ), Convex ℝ L ∧ ContinuousOn χ L ∧ MapsTo χ L (logSet U) ∧
      ContinuousOn κ (logSet U) ∧ MapsTo κ (logSet U) L ∧ ∀ u ∈ logSet U, χ (κ u) = u := by
  by_cases hne : U = univ
  · subst hne
    exact ⟨univ, id, id, convex_univ, continuousOn_id, fun _ _ => mem_univ _, continuousOn_id,
      fun _ _ => mem_univ _, fun _ _ => rfl⟩
  obtain ⟨f, ⟨⟨hfd, hfb⟩, hf0, -⟩, ⟨hFd, -⟩, -, -⟩ :=
    InteractingSLE.exists_isConformalBijection_ball_and_inv hU hUs.isPathConnected.isConnected hUs hne h0
  obtain ⟨k, hk, he⟩ := exists_factor hU hUs h0 hfd hfb.injOn hf0
  set F := Function.invFunOn f U with hF
  have hFU : ∀ z ∈ ball (0 : ℂ) 1, F z ∈ U ∧ f (F z) = z := fun z hz => by
    obtain ⟨a, ha, haz⟩ := hfb.surjOn hz
    exact Function.invFunOn_pos ⟨a, ha, haz⟩
  have hFf : ∀ z ∈ U, F (f z) = z := fun z hz =>
    hfb.injOn (hFU _ (hfb.mapsTo hz)).1 hz (hFU _ (hfb.mapsTo hz)).2
  have hL : ∀ ζ : ℂ, ζ.re < 0 → Complex.exp ζ ∈ ball (0 : ℂ) 1 := fun ζ hζ => by
    rw [mem_ball_zero_iff, Complex.norm_exp]; exact Real.exp_lt_one_iff.2 hζ
  have hκ : ∀ u ∈ logSet U, Complex.exp (u + k (Complex.exp u)) = f (Complex.exp u) := fun u hu => by
    rw [Complex.exp_add, he _ hu]
  refine ⟨{ζ | ζ.re < 0}, fun ζ => ζ - k (F (Complex.exp ζ)), fun u => u + k (Complex.exp u),
    convex_halfSpace_re_lt 0, ?_, ?_, ?_, ?_, ?_⟩
  · refine continuousOn_id.sub (hk.continuousOn.comp (hFd.continuousOn.comp
      Complex.continuous_exp.continuousOn fun ζ hζ => hL ζ hζ) fun ζ hζ => (hFU _ (hL ζ hζ)).1)
  · intro ζ hζ
    obtain ⟨h1, h2⟩ := hFU _ (hL ζ hζ)
    show Complex.exp (ζ - k (F (Complex.exp ζ))) ∈ U
    have h3 := he _ h1
    rw [h2] at h3
    have h4 : Complex.exp (ζ - k (F (Complex.exp ζ))) = F (Complex.exp ζ) := by
      rw [Complex.exp_sub, div_eq_iff (Complex.exp_ne_zero _), h3]
    rw [h4]; exact h1
  · exact continuousOn_id.add (hk.continuousOn.comp Complex.continuous_exp.continuousOn fun u hu => hu)
  · intro u hu
    have h1 := hfb.mapsTo hu
    rw [← hκ u hu, mem_ball_zero_iff, Complex.norm_exp] at h1
    exact Real.exp_lt_one_iff.1 h1
  · intro u hu
    show u + k (Complex.exp u) - k (F (Complex.exp (u + k (Complex.exp u)))) = u
    rw [hκ u hu, hFf _ hu]; ring

theorem preconnected_logSet {U : Set ℂ} (hU : IsOpen U) (hUs : IsSimplyConnected U) (h0 : (0 : ℂ) ∈ U) :
    IsPreconnected (logSet U) := by
  obtain ⟨L, χ, κ, hL, hχ, hχm, -, hκm, hr⟩ := exists_retract hU hUs h0
  have h : χ '' L = logSet U :=
    hχm.image_subset.antisymm fun u hu => ⟨κ u, hκm hu, hr u hu⟩
  rw [← h]; exact hL.isPreconnected.image _ hχ

/-- **Arguments of functions of two points of the logarithm of `U`.** -/
theorem exists_pair_lift {U : Set ℂ} (hU : IsOpen U) (hUs : IsSimplyConnected U) (h0 : (0 : ℂ) ∈ U)
    {D : ℂ × ℂ → ℂ} (hD : ContinuousOn D (logSet U ×ˢ logSet U))
    (hn : ∀ p ∈ logSet U ×ˢ logSet U, D p ≠ 0) {u₀ : ℂ} (hu₀ : u₀ ∈ logSet U) {a₀ : ℝ}
    (ha₀ : ArgOf a₀ (D (u₀, u₀))) :
    ∃ B : ℂ × ℂ → ℝ, ContinuousOn B (logSet U ×ˢ logSet U) ∧ B (u₀, u₀) = a₀ ∧
      ∀ p ∈ logSet U ×ˢ logSet U, ArgOf (B p) (D p) := by
  obtain ⟨L, χ, κ, hL, hχ, hχm, hκ, hκm, hr⟩ := exists_retract hU hUs h0
  have h1 : ContinuousOn (fun p : ℂ × ℂ => (χ p.1, χ p.2)) (L ×ˢ L) :=
    (hχ.comp continuousOn_fst fun p hp => hp.1).prodMk (hχ.comp continuousOn_snd fun p hp => hp.2)
  have h2 : ContinuousOn (fun p : ℂ × ℂ => (κ p.1, κ p.2)) (logSet U ×ˢ logSet U) :=
    (hκ.comp continuousOn_fst fun p hp => hp.1).prodMk (hκ.comp continuousOn_snd fun p hp => hp.2)
  have hm : MapsTo (fun p : ℂ × ℂ => (χ p.1, χ p.2)) (L ×ˢ L) (logSet U ×ˢ logSet U) :=
    fun p hp => ⟨hχm hp.1, hχm hp.2⟩
  obtain ⟨b, hb, hb0, hba⟩ := N5_3LiftBase.exists_arg_lift_convex (hL.prod hL) (hD.comp h1 hm)
    (fun p hp => hn _ (hm hp)) (z₀ := (κ u₀, κ u₀)) ⟨hκm hu₀, hκm hu₀⟩ (a₀ := a₀)
    (by simp only [Function.comp_apply, hr u₀ hu₀]; exact ha₀)
  refine ⟨fun p => b (κ p.1, κ p.2), hb.comp h2 fun p hp => ⟨hκm hp.1, hκm hp.2⟩, hb0, fun p hp => ?_⟩
  have h3 := hba (κ p.1, κ p.2) ⟨hκm hp.1, hκm hp.2⟩
  simp only [Function.comp_apply, hr _ hp.1, hr _ hp.2] at h3
  exact h3

end IGBlueprint.Lib.N27_1Q5
