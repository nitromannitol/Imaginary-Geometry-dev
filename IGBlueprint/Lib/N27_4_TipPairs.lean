import IGBlueprint.Lib.N27_4LandingAngle
import IGBlueprint.Lib.N4_2Reflect
import IGBlueprint.Lib.N6_4FieldMob

/-!
# Node 27.4: the argument of the divided difference of a chart with real tips

A conformal map `f` of the half plane, injective and continuous on a set `K` between the open half plane
and its closure, has a symmetric continuous argument of its divided difference on the pairs of `K`. On
the diagonal over the open half plane it is the given argument of the derivative.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

/-- The pairs of points of `K` that are distinct or lie in the open half plane. -/
theorem continuousOn_dd_tips {K : Set ℂ} {f : ℂ → ℂ} (hc : ContinuousOn f K)
    (hd : DifferentiableOn ℂ f H) :
    ContinuousOn (fun p : ℂ × ℂ => N4_2.dd f p.1 p.2)
      {p | p.1 ∈ K ∧ p.2 ∈ K ∧ (p.1 = p.2 → p.1 ∈ H)} := by
  have ho : IsOpen H := QuantumZipper.isOpen_H
  intro p hp
  by_cases he : p.1 = p.2
  · have h1 : p.1 ∈ H := hp.2.2 he
    have h2 : p.2 ∈ H := by rw [← he]; exact h1
    exact ((N4_2.continuousOn_dd ho hd).continuousAt
      ((ho.prod ho).mem_nhds (mk_mem_prod h1 h2))).continuousWithinAt
  · have c1 : ContinuousOn (fun z : ℂ × ℂ => f z.1)
        {p : ℂ × ℂ | p.1 ∈ K ∧ p.2 ∈ K ∧ (p.1 = p.2 → p.1 ∈ H)} :=
      hc.comp continuousOn_fst fun q hq => hq.1
    have c2 : ContinuousOn (fun z : ℂ × ℂ => f z.2)
        {p : ℂ × ℂ | p.1 ∈ K ∧ p.2 ∈ K ∧ (p.1 = p.2 → p.1 ∈ H)} :=
      hc.comp continuousOn_snd fun q hq => hq.2.1
    have cc := ((c1 p hp).sub (c2 p hp)).div
      (continuousWithinAt_fst.sub continuousWithinAt_snd) (sub_ne_zero.mpr he)
    refine cc.congr_of_eventuallyEq_of_mem ?_ hp
    filter_upwards [mem_nhdsWithin_of_mem_nhds
      ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds he)] with z hz
    exact if_neg hz

theorem dd_comm (f : ℂ → ℂ) (z w : ℂ) : N4_2.dd f z w = N4_2.dd f w z := by
  by_cases h : z = w
  · rw [h]
  · rw [N27_4LandingAngle.dd_of_ne' h, N27_4LandingAngle.dd_of_ne (Ne.symm h)]

theorem starConvex_tips {K : Set ℂ} (hH : H ⊆ K) (hK : K ⊆ closure H) :
    StarConvex ℝ (Complex.I, Complex.I) {p : ℂ × ℂ | p.1 ∈ K ∧ p.2 ∈ K ∧ (p.1 = p.2 → p.1 ∈ H)} := by
  have ho : IsOpen H := QuantumZipper.isOpen_H
  have hv : Convex ℝ H := convex_halfSpace_im_gt 0
  have hI : Complex.I ∈ interior H := by
    rw [ho.interior_eq]
    show 0 < Complex.I.im
    simp
  have key : ∀ z ∈ closure H, ∀ s t : ℝ, 0 < s → 0 ≤ t → s + t = 1 → s • Complex.I + t • z ∈ H :=
    fun z hz s t hs ht hst => interior_subset (hv.combo_interior_closure_mem_interior hI hz hs ht hst)
  rintro ⟨z, w⟩ hp s t hs ht hst
  rcases hs.eq_or_lt with h0 | h0
  · have ht1 : t = 1 := by linarith
    rw [← h0, ht1, zero_smul, one_smul, zero_add]
    exact hp
  · have h1 := key z (hK hp.1) s t h0 ht hst
    have h2 := key w (hK hp.2.1) s t h0 ht hst
    exact ⟨hH h1, hH h2, fun _ => h1⟩

theorem tip_pairs {K : Set ℂ} {f : ℂ → ℂ} {α : ℂ → ℝ}
    (hH : H ⊆ K) (hK : K ⊆ closure H) (hc : ContinuousOn f K)
    (hi : InjOn f K) (hd : DifferentiableOn ℂ f H) (ha : Lift H f α) :
    ∃ L : ℂ → ℂ → ℝ, PairLift K f L ∧
      (∀ z ∈ H, L z z = α z) ∧
      ContinuousOn (Function.uncurry L) {p | p.1 ∈ K ∧ p.2 ∈ K ∧ (p.1 = p.2 → p.1 ∈ H)} ∧
      ∀ z ∈ H, ∀ w ∈ H, ArgOf (L z w) (N4_2.dd f z w) := by
  have hv : Convex ℝ H := convex_halfSpace_im_gt 0
  have hI : Complex.I ∈ H := by
    show 0 < Complex.I.im
    simp
  let T : Set (ℂ × ℂ) := {p | p.1 ∈ K ∧ p.2 ∈ K ∧ (p.1 = p.2 → p.1 ∈ H)}
  have hstar : StarConvex ℝ (Complex.I, Complex.I) T := starConvex_tips hH hK
  have hIT : (Complex.I, Complex.I) ∈ T := ⟨hH hI, hH hI, fun _ => hI⟩
  have hq : ContinuousOn (fun p : ℂ × ℂ => N4_2.dd f p.1 p.2) T := continuousOn_dd_tips hc hd
  have hn : ∀ p ∈ T, N4_2.dd f p.1 p.2 ≠ 0 := by
    rintro ⟨z, w⟩ hp
    by_cases he : z = w
    · subst he
      change N4_2.dd f z z ≠ 0
      rw [N27_4LandingAngle.dd_self]
      exact (ha.2 z (hp.2.2 rfl)).1
    · change N4_2.dd f z w ≠ 0
      rw [N27_4LandingAngle.dd_of_ne he]
      exact div_ne_zero (sub_ne_zero.2 fun h => he (hi hp.1 hp.2.1 h)) (sub_ne_zero.2 he)
  obtain ⟨ℓ, h1, h2, h3⟩ := N27_4LandingAngle.exists_lift hstar hIT hq hn (θ := α Complex.I) (by
    change ArgOf (α Complex.I) (N4_2.dd f Complex.I Complex.I)
    rw [N27_4LandingAngle.dd_self]
    exact ha.2 _ hI)
  have hdiag : EqOn (fun z : ℂ => ℓ (z, z)) α H := by
    refine N5_3LiftBase.arg_lifts_eqOn hv.isPreconnected (f := deriv f) (a := fun z : ℂ => ℓ (z, z)) ?_
      ha.1 (fun z hz => ?_) ha.2 hI h3
    · exact h1.comp (continuousOn_id.prodMk continuousOn_id) fun z hz => ⟨hH hz, hH hz, fun _ => hz⟩
    · have h := h2 (z, z) ⟨hH hz, hH hz, fun _ => hz⟩
      change ArgOf (ℓ (z, z)) (N4_2.dd f z z) at h
      rw [N27_4LandingAngle.dd_self] at h
      exact h
  have hsw : ∀ p ∈ T, p.swap ∈ T := fun p hp => ⟨hp.2.1, hp.1, fun h => by
    have h' : p.2 = p.1 := h
    show p.2 ∈ H
    rw [h']
    exact hp.2.2 h'.symm⟩
  have hsymm : EqOn ℓ (fun p => ℓ p.swap) T := by
    refine N5_3LiftBase.arg_lifts_eqOn (hstar.isPathConnected hIT).isConnected.isPreconnected
      (f := fun p : ℂ × ℂ => N4_2.dd f p.1 p.2) (b := fun p => ℓ p.swap) h1
      (h1.comp continuous_swap.continuousOn hsw) h2 (fun p hp => ?_) hIT rfl
    have h := h2 p.swap (hsw p hp)
    change ArgOf (ℓ p.swap) (N4_2.dd f p.2 p.1) at h
    rw [dd_comm] at h
    exact h
  refine ⟨fun z w => ℓ (z, w), ⟨?_, fun z hz w hw hne => ⟨?_, ?_⟩⟩, hdiag, h1,
    fun z hz w hw => h2 (z, w) ⟨hH hz, hH hw, fun _ => hz⟩⟩
  · exact h1.mono fun p hp => ⟨hp.1, hp.2.1, fun h => absurd h hp.2.2⟩
  · have h := h2 (z, w) ⟨hz, hw, fun h => absurd h hne⟩
    change ArgOf (ℓ (z, w)) (N4_2.dd f z w) at h
    rw [N27_4LandingAngle.dd_of_ne' hne] at h
    exact h
  · exact hsymm (show (z, w) ∈ T from ⟨hz, hw, fun h => absurd h hne⟩)

end IGBlueprint.Lib.N27_4
