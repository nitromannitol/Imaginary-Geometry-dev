import IGBlueprint.Windows
import IGBlueprint.Lib.N46_1BareSlit
import InteractingSLE.Spec.Supplement.R6RefPhase
import QuantumZipper.Proofs.Complex.BasicsUnivalent

/-!
# Transport of a boundary line, the launch (79.1)

The reflected chart of the edge is the embedding of a valid launch of `n4_1`, in every nest which is small enough. The
other launch of the comparison has the identity as embedding.
-/

namespace IGBlueprint.Lib.N79_1EdgeLaunch

open Complex Set Metric Filter Topology
open QuantumZipper (H Hbar)
open QuantumZipper.CA (schwarzReflect)
open InteractingSLE.R16
open IGBlueprint
open scoped Real

/-- A conformal chart of a disc at `0` which keeps the real line and the upper half. -/
structure RealChart (G : ℂ → ℂ) (r : ℝ) : Prop where
  pos : 0 < r
  diff : DifferentiableOn ℂ G (ball 0 r)
  inj : InjOn G (ball 0 r)
  zero : G 0 = 0
  up : ∀ z ∈ ball (0 : ℂ) r, 0 < z.im → 0 < (G z).im
  real : ∀ x : ℝ, |x| < r → (G x).im = 0
  deriv_pos : ∀ x : ℝ, |x| < r → (deriv G x).im = 0 ∧ 0 < (deriv G x).re

theorem ofReal_mem {x r : ℝ} (h : |x| < r) : (x : ℂ) ∈ ball (0 : ℂ) r := by
  rwa [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]

/-- The chart of a conformal boundary map at `x`, translated to `0`. -/
theorem realChart_of {φ : ℂ → ℂ} {x r : ℝ} (hr : 0 < r) (h : IsRealBoundaryConformal φ x r) :
    RealChart (fun z => schwarzReflect φ (z + x) - schwarzReflect φ x) r := by
  set F := schwarzReflect φ with hF
  have hm : ∀ z ∈ ball (0 : ℂ) r, z + (x : ℂ) ∈ ball (x : ℂ) r := by
    intro z hz
    rw [mem_ball, dist_eq_norm, add_sub_cancel_right]
    rwa [mem_ball, dist_zero_right] at hz
  have hx : (x : ℂ) ∈ ball (x : ℂ) r := mem_ball_self hr
  have hFd : DifferentiableOn ℂ F (ball (x : ℂ) r) := h.differentiableOn_schwarzReflect
  have hFx : (F x).im = 0 := (h.im_schwarzReflect hx).2.1 (by simp)
  have hreal : ∀ t : ℝ, |t| < r → ((t : ℂ) + x) = ((t + x : ℝ) : ℂ) := fun t _ => by push_cast; ring
  refine ⟨hr, ?_, ?_, by simp, ?_, ?_, ?_⟩
  · exact (hFd.comp (differentiable_id.add_const _).differentiableOn hm).sub_const _
  · intro a ha b hb hab
    have h1 := h.injOn_schwarzReflect (hm a ha) (hm b hb) (sub_left_injective hab)
    exact add_right_cancel h1
  · intro z hz hzi
    have h1 := (h.im_schwarzReflect (hm z hz)).1 (by simpa using hzi)
    rw [sub_im, hFx, sub_zero]
    exact h1
  · intro t ht
    have h1 := (h.im_schwarzReflect (hm _ (ofReal_mem ht))).2.1 (by simp)
    rw [sub_im, hFx, sub_zero]
    exact h1
  · intro t ht
    have h1 : deriv (fun z => F (z + x) - F x) t = deriv F ((t + x : ℝ) : ℂ) := by
      rw [deriv_sub_const, deriv_comp_add_const, hreal t ht]
    rw [h1]
    have h2 := hm _ (ofReal_mem ht)
    rw [hreal t ht] at h2
    exact h.deriv_schwarzReflect_pos h2

/-- The argument of the derivative, chosen to vanish on the real segment. -/
theorem exists_arg {G : ℂ → ℂ} {r : ℝ} (h : RealChart G r) :
    ∃ a : ℂ → ℝ, Lift (ball 0 r) G a ∧ ∀ x : ℝ, |x| < r → a x = 0 := by
  have h0 : ∀ z ∈ ball (0 : ℂ) r, deriv G z ≠ 0 := fun z hz =>
    QuantumZipper.CA.deriv_ne_zero_of_injOn isOpen_ball h.diff h.inj hz
  obtain ⟨a, ha, ha0⟩ := IGBlueprint.Lib.N46_1.exists_arg_lift isOpen_ball (convex_ball _ _) h.diff h0
    (mem_ball_self h.pos)
  refine ⟨a, ha, fun x hx => ?_⟩
  have harg : ∀ t : ℝ, |t| < r → Real.sin (a t) = 0 ∧ 0 < Real.cos (a t) := by
    intro t ht
    obtain ⟨hne, he⟩ := ha.2 _ (ofReal_mem ht)
    obtain ⟨d1, d2⟩ := h.deriv_pos t ht
    have hn : 0 < ‖deriv G (t : ℂ)‖ := norm_pos_iff.2 hne
    have hre := congrArg Complex.re he
    have him := congrArg Complex.im he
    simp only [cis, mul_re, mul_im, ofReal_re, ofReal_im, zero_mul, sub_zero, add_zero,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, mul_comm Complex.I] at hre him
    rw [d1] at him
    refine ⟨(mul_eq_zero.1 him.symm).resolve_left hn.ne', ?_⟩
    rw [hre] at d2
    exact pos_of_mul_pos_right d2 hn.le
  have h00 : a 0 = 0 := by
    have e : (0 : ℂ) = ((0 : ℝ) : ℂ) := by simp
    have d := h.deriv_pos 0 (by simpa using h.pos)
    rw [ha0, Complex.arg_eq_zero_iff, e]
    exact ⟨d.2.le, d.1⟩
  -- the values on the segment stay between `-π/2` and `π/2`
  have hc : ContinuousOn (fun t : ℝ => a t) (Ioo (-r) r) :=
    ha.1.comp Complex.continuous_ofReal.continuousOn fun t ht => ofReal_mem (abs_lt.2 ht)
  have hxI : x ∈ Ioo (-r) r := abs_lt.1 hx
  have h0I : (0 : ℝ) ∈ Ioo (-r) r := ⟨neg_lt_zero.2 h.pos, h.pos⟩
  have himg := (isPreconnected_Ioo.image _ hc).ordConnected.uIcc_subset (mem_image_of_mem _ h0I)
    (mem_image_of_mem _ hxI)
  simp only [ofReal_zero, h00] at himg
  have hsmall : |a x| < π/2 := by
    by_contra hcon
    push Not at hcon
    have hpi := Real.pi_pos
    have : ∃ v ∈ uIcc (0 : ℝ) (a x), v = π/2 ∨ v = -(π/2) := by
      rcases le_total 0 (a x) with hs | hs
      · rw [abs_of_nonneg hs] at hcon
        exact ⟨π/2, by rw [uIcc_of_le hs]; exact ⟨by linarith, hcon⟩, Or.inl rfl⟩
      · rw [abs_of_nonpos hs] at hcon
        exact ⟨-(π/2), by rw [uIcc_of_ge hs]; exact ⟨by linarith, by linarith⟩, Or.inr rfl⟩
    obtain ⟨v, hv, hv2⟩ := this
    obtain ⟨t, ht, rfl⟩ := himg hv
    have hcos := (harg t (abs_lt.2 ht)).2
    rcases hv2 with e | e <;> change a (t : ℂ) = _ at e <;> rw [e] at hcos <;> simp at hcos
  have hs := (harg x hx).1
  have h1 := abs_lt.1 hsmall
  have hpi := Real.pi_pos
  exact (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [h1.1]) (by linarith [h1.2])).1 hs

/-- **The launch of a chart.** In a nest whose outer cap lies in a smaller disc the chart embeds a valid launch. -/
theorem launch_valid {G : ℂ → ℂ} {r r' : ℝ} (h : RealChart G r) (hr' : r' < r) {a : ℂ → ℝ}
    (ha : Lift (ball 0 r) G a) {N : Nest} (hN : N.valid) (hsub : points N.outer.inside ⊆ ball 0 r')
    {w : Word} (hw : w.ready) : (⟨w, atInfinity G, a⟩ : Launch).valid N := by
  have hC := hN.2.2.1
  have hcomp := hC.2.2.2.2.2.1
  have hfr := hC.2.2.2.2.2.2.1
  have hUH : onSphere N.outer.inside ⊆ half := by
    obtain ⟨z, -, e⟩ := hcomp
    intro p hp
    rw [e] at hp
    exact (connectedComponentIn_subset _ _ hp).1
  set K : Set ℂ := closedBall 0 r' with hK
  have hKr : K ⊆ ball 0 r := closedBall_subset_ball hr'
  have hptK : IsClosed (pt '' K) := by
    have : IsCompact (pt '' K) := (isCompact_closedBall (0 : ℂ) r').image OnePoint.continuous_coe
    exact this.isClosed
  have hcl : closure (onSphere N.outer.inside) ⊆ pt '' K :=
    closure_minimal (image_mono (hsub.trans ball_subset_closedBall)) hptK
  have hflat : ∀ x ∈ N.outer.flat, |x| < r := by
    intro x hx
    have h1 : realPt x ∈ closure (onSphere N.outer.inside) := by
      have h2 : realPt x ∈ frontier (onSphere N.outer.inside) := by
        rw [hfr]
        exact Or.inr (mem_image_of_mem _ hx)
      exact frontier_subset_closure h2
    obtain ⟨z, hz, e⟩ := hcl h1
    have e' : z = (x : ℂ) := OnePoint.coe_injective e
    have h3 := hKr hz
    rwa [e', mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs] at h3
  have happ : ∀ z : ℂ, atInfinity G (pt z) = pt (G z) := fun z => rfl
  have hcont : ContinuousOn (atInfinity G) (pt '' K) := by
    have h1 : ContinuousOn (fun z => atInfinity G (pt z)) K := by
      refine (OnePoint.continuous_coe.comp_continuousOn (h.diff.continuousOn.mono hKr)).congr fun z _ => ?_
      rfl
    rintro p ⟨z, hz, rfl⟩
    have h2 := (OnePoint.isOpenEmbedding_coe (X := ℂ)).isInducing
    have h3 : ContinuousWithinAt (atInfinity G) (pt '' K) (pt z) := by
      rw [ContinuousWithinAt, show 𝓝[pt '' K] (pt z) = Filter.map pt (𝓝[K] z) from
        ((OnePoint.isOpenEmbedding_coe (X := ℂ)).isEmbedding.map_nhdsWithin_eq K z).symm, tendsto_map'_iff]
      exact h1 z hz
    exact h3
  have hinj : InjOn (atInfinity G) (pt '' K) := by
    rintro _ ⟨z, hz, rfl⟩ _ ⟨z', hz', rfl⟩ e
    rw [happ, happ] at e
    rw [h.inj (hKr hz) (hKr hz') (OnePoint.coe_injective e)]
  have hUr : points N.outer.inside ⊆ ball 0 r := (hsub.trans ball_subset_closedBall).trans hKr
  have hreal : ∀ x ∈ N.outer.flat, atInfinity G (realPt x) = realPt (G x).re := by
    intro x hx
    show pt (G x) = pt (((G x).re : ℝ) : ℂ)
    congr 1
    exact Complex.ext (by simp) (by simp [h.real x (hflat x hx)])
  refine ⟨hw, ?_, hcont.mono hcl, hinj.mono hcl, ?_, ?_, h.diff.mono hUr,
    ⟨ha.1.mono hUr, fun z hz => ha.2 z (hUr hz)⟩, ?_, hreal⟩
  · show atInfinity G (pt 0) = pt 0
    rw [happ, h.zero]
  · rintro _ ⟨z, hz, rfl⟩
    have h1 : pt z ∈ half := hUH (mem_image_of_mem _ hz)
    have h2 : 0 < z.im := by
      obtain ⟨u, hu, e⟩ := h1
      rwa [OnePoint.coe_injective e] at hu
    exact mem_image_of_mem pt (h.up z (hUr hz) h2)
  · rintro ⟨p, hp, e⟩
    obtain ⟨z, -, rfl⟩ := hcl hp
    exact OnePoint.coe_ne_infty _ e
  · show StrictMonoOn (fun x : ℝ => (G x).re) (Icc N.outer.l N.outer.r)
    have hd : ∀ x : ℝ, |x| < r → HasDerivAt (fun t : ℝ => (G t).re) (deriv G x).re x := by
      intro x hx
      have h1 := (h.diff.differentiableAt (isOpen_ball.mem_nhds (ofReal_mem hx))).hasDerivAt
      exact h1.real_of_complex
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) ?_ ?_
    · exact fun x hx => (hd x (hflat x hx)).continuousAt.continuousWithinAt
    · intro x hx
      have h1 := hflat x (interior_subset hx)
      rw [(hd x h1).deriv]
      exact (h.deriv_pos x h1).2

end IGBlueprint.Lib.N79_1EdgeLaunch

#print axioms IGBlueprint.Lib.N79_1EdgeLaunch.realChart_of
#print axioms IGBlueprint.Lib.N79_1EdgeLaunch.exists_arg
#print axioms IGBlueprint.Lib.N79_1EdgeLaunch.launch_valid
