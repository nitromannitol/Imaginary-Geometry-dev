import IGBlueprint.Lib.N78_MhdSlf
import IGBlueprint.Lib.N79_1RulFst

/-!
# Node 78.1: the held value is harmonic off the held path

`held_harmonic_of`: the words of `held_harmonic`, from the uniqueness of the held value for the same data. In the strip the held value is locally a
constant or the formula of one record (`local_form`), which is harmonic (`form_harm`); the map `E I` of the strip is locally conformal.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N78_Mua

open IGBlueprint IGBlueprint.Lib.N78_Mhd
open IGBlueprint.E3 (HeldPath HeldCross heldValue inRegion heldDomain)
open IGBlueprint.Lib.N79_1PosSta (E)

variable {p : PairParameters} {I : AnnularCut} {A : Curve} {second : Bool}

/-- In the open strip off the held line the held value is harmonic. -/
theorem read_harm (hU : ValueUnique p I A second) (hI : I.marked) (hA : HeldPath I A second) {w₀ : ℂ} (h0 : w₀ ∈ I.openStrip)
    (hoff : I.logPoint w₀ ∉ inRegion I A) : InnerProductSpace.HarmonicAt (fun w => heldValue p I A second (E I w)) w₀ := by
  obtain ⟨r, hr, h1⟩ := off_near hI hA ⟨h0.1.le, h0.2.le⟩ hoff
  have hN : I.openStrip ∩ ball w₀ r ∈ 𝓝 w₀ := ((strip_open' I).inter isOpen_ball).mem_nhds ⟨h0, mem_ball_self hr⟩
  rcases local_form hU hI hA ((strip_conv I).inter (convex_ball w₀ r)).isPreconnected inter_subset_left h1 with h2 | h2
  · refine (InnerProductSpace.harmonicAt_congr_nhds (Filter.eventually_of_mem hN fun w hw => ?_)).1 (InnerProductSpace.harmonicAt_const none')
    exact (h2 w hw).symm
  · obtain ⟨D, v, c, τ, hR, n, h3⟩ := h2
    have hd : AnalyticAt ℂ (deck n) w₀ := by unfold deck; fun_prop
    have h4 := N4_1.harmonicAt_comp (form_harm hI hR _ (h3 w₀ ⟨h0, mem_ball_self hr⟩).1) hd
    exact (InnerProductSpace.harmonicAt_congr_nhds (Filter.eventually_of_mem hN fun w hw => ((h3 w hw).2).symm)).1 h4

/-- The held value is harmonic in the region off the held line. -/
theorem held_harm (hU : ValueUnique p I A second) (hI : I.marked) (hA : HeldPath I A second) :
    Harmonic (pt ⁻¹' (I.region \ inRegion I A)) (heldValue p I A second) := by
  obtain ⟨m1, m2, m3⟩ := N79_1PosSta.map_facts hI
  intro x hx
  have h1 : x ∈ E I '' I.openStrip := by rw [m3]; exact hx.1
  obtain ⟨w, hw, rfl⟩ := h1
  have h2 : I.logPoint w = pt (E I w) := ((I.logPoint_read hI).1 w hw).symm
  have hc := read_harm (p := p) hU hI hA hw (by rw [h2]; exact hx.2)
  have hinj : InjOn (E I) (I.openStrip ∩ ball w 1) := by
    intro a ha b hb hab
    obtain ⟨j, hj⟩ := m2 a ha.1 b hb.1 hab
    have h3 : ‖b - a‖ < 2 := by
      have a1 := mem_ball.1 ha.2; have a2 := mem_ball.1 hb.2
      rw [← dist_eq_norm]
      have := dist_triangle_right b a w
      linarith
    have h4 : ‖b - a‖ = |(j : ℝ)| * (2 * π) := by
      rw [hj, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
    have h5 : j = 0 := by
      by_contra hne
      have h6 : (1 : ℝ) ≤ |(j : ℝ)| := by exact_mod_cast Int.one_le_abs hne
      have := Real.pi_gt_three
      rw [h4] at h3; nlinarith
    rw [hj, h5]; simp
  have hO : IsOpen (I.openStrip ∩ ball w 1) := (strip_open' I).inter isOpen_ball
  obtain ⟨o1, o2⟩ := N79_1Cut.isOpen_image_and_inverse hO (m1.mono inter_subset_left) hinj
  have hwN : w ∈ I.openStrip ∩ ball w 1 := ⟨hw, mem_ball_self one_pos⟩
  have hxN : E I '' (I.openStrip ∩ ball w 1) ∈ 𝓝 (E I w) := o1.mem_nhds (mem_image_of_mem _ hwN)
  have k2 : Function.invFunOn (E I) (I.openStrip ∩ ball w 1) (E I w) = w := hinj.leftInvOn_invFunOn hwN
  have k3 := N4_1.harmonicAt_comp (f := Function.invFunOn (E I) (I.openStrip ∩ ball w 1)) (z := E I w) (by rw [k2]; exact hc)
    (o2.analyticAt hxN)
  refine (InnerProductSpace.harmonicAt_congr_nhds (Filter.eventually_of_mem hxN fun x hx => ?_)).1 k3
  show heldValue p I A second (E I (Function.invFunOn (E I) (I.openStrip ∩ ball w 1) x)) = _
  rw [Function.invFunOn_eq hx]

/-- The strip crossing of a full path lies on it. -/
theorem region_sub (hI : I.marked) (hA : HeldPath I A second) {j : Bool} {F : Curve} (h : logCrossing I j F A) :
    inRegion I A ⊆ F.trace := by
  obtain ⟨B, o⟩ := hA
  obtain ⟨-, -, ⟨y, P⟩, -⟩ := exists_seat hI o
  obtain ⟨-, -, -, hm, hext, -⟩ := hI
  have hc : ContinuousOn ((I.logPoint ∘ value) ∘ A.run) (Icc 0 1) := by
    refine (GrownStub.logPoint_cont I hm hext).comp ?_ P.re
    exact GrownStub.continuousOn_value.comp (N17_2Window.continuous_run A).continuousOn fun t ht h => P.pole (h ▸ ⟨t, ht, rfl⟩)
  have e : inRegion I A = (A.map (I.logPoint ∘ value)).trace := by
    have := N5_2.trace_ofFun hc
    show (fun s => I.logPoint (value s)) '' (A.run '' _) = (Curve.ofFun _).trace
    rw [this, image_comp]; rfl
  rw [e, h.1]
  exact N79_1Rul.part_sub F (N15_3G1Cut.firstTime_mem F _) (N15_3G1Cut.firstTime_mem F _)

/-- **`held_harmonic`, from the uniqueness of the held value for the same data.** -/
theorem held_harmonic_of (hI : I.marked) (j : Bool) (F : Curve) (hU : ValueUnique p I A (!j)) (hA : HeldCross I j F A) (o : OuterObservation) :
    Harmonic (heldDomain (o, I, F)) (heldValue p I A (!j)) :=
  (held_harm hU hI hA.1).mono fun _ hx => ⟨hx.1, fun h => hx.2 (region_sub hI hA.1 hA.2 h)⟩

end IGBlueprint.Lib.N78_Mua
