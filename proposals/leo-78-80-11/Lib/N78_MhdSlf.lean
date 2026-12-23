import IGBlueprint.Lib.N78_MhdOff
import IGBlueprint.Lib.N81_2FinGmkA
import IGBlueprint.Lib.N81_2FinGmkC

/-!
# Node 78.1: `held_off_self`, the assembly

`near_bound`: the held value read in the strip is bounded near each point of the closed strip off the held line and off the inner edge.
`held_cont`: it is continuous in the region off the held line. `held_off_self_of`: the exact words, from `heldValue_unique`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N78_Mhd

open IGBlueprint
open IGBlueprint.E3 (HeldPath HeldValueAt heldValue inRegion)
open IGBlueprint.Lib.N79_1PosSta (E)

variable {p : PairParameters} {I : AnnularCut} {A B : Curve} {second : Bool} {D : Chamber}

theorem closed_region (hI : I.marked) (hA : HeldPath I A second) : IsClosed (inRegion I A) := by
  obtain ⟨B, o⟩ := hA
  obtain ⟨-, -, ⟨y, P⟩, -⟩ := exists_seat hI o
  obtain ⟨-, -, -, hm, hext, -⟩ := hI
  have h1 : inRegion I A = (fun t => I.logPoint (value (A.run t))) '' Icc 0 1 := by
    show _ '' (A.run '' _) = _
    rw [image_image]
  rw [h1]
  refine (isCompact_Icc.image_of_continuousOn ((GrownStub.logPoint_cont I hm hext).comp ?_ P.re)).isClosed
  exact GrownStub.continuousOn_value.comp (N17_2Window.continuous_run A).continuousOn fun t ht h => P.pole (h ▸ ⟨t, ht, rfl⟩)

theorem strip_conv (I : AnnularCut) : Convex ℝ I.openStrip := (convex_Ioo 0 I.modulus).linear_preimage Complex.reLm

/-- Near a point of the closed strip off the held line the strip is off the held line. -/
theorem off_near (hI : I.marked) (hA : HeldPath I A second) {w₀ : ℂ} (h0 : w₀.re ∈ Icc 0 I.modulus) (hoff : I.logPoint w₀ ∉ inRegion I A) :
    ∃ r > 0, ∀ w ∈ I.openStrip ∩ ball w₀ r, I.logPoint w ∉ inRegion I A := by
  have hc := GrownStub.logPoint_cont I hI.2.2.2.1 hI.2.2.2.2.1
  have h1 : ∀ᶠ w in 𝓝[{w : ℂ | w.re ∈ Icc 0 I.modulus}] w₀, I.logPoint w ∈ (inRegion I A)ᶜ :=
    (hc w₀ h0).eventually ((closed_region hI hA).isOpen_compl.mem_nhds hoff)
  obtain ⟨r, hr, h2⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_nhdsWithin_iff.1 h1)
  exact ⟨r, hr, fun w hw => h2 w hw.2 ⟨hw.1.1.le, hw.1.2.le⟩⟩

/-- In the open strip off the held line the held value is continuous. -/
theorem read_cont (hU : ValueUnique) (hp : p.good) (hI : I.marked) (hA : HeldPath I A second) {w₀ : ℂ} (h0 : w₀ ∈ I.openStrip)
    (hoff : I.logPoint w₀ ∉ inRegion I A) : ContinuousAt (fun w => heldValue p I A second (E I w)) w₀ := by
  obtain ⟨r, hr, h1⟩ := off_near hI hA ⟨h0.1.le, h0.2.le⟩ hoff
  have hNo : IsOpen (I.openStrip ∩ ball w₀ r) := (strip_open' I).inter isOpen_ball
  have hN : I.openStrip ∩ ball w₀ r ∈ 𝓝 w₀ := hNo.mem_nhds ⟨h0, mem_ball_self hr⟩
  rcases local_form (second := second) hU hp hI hA ((strip_conv I).inter (convex_ball w₀ r)).isPreconnected inter_subset_left h1 with h2 | h2
  · exact continuousAt_const.congr (Filter.eventually_of_mem hN fun w hw => (h2 w hw).symm)
  · obtain ⟨D, hD, v, τ, hτ, n, h3⟩ := h2
    have hdc : Continuous (deck n) := by unfold deck; fun_prop
    have h4 : ContinuousOn (fun w => form p I second D v τ (deck n w)) (I.openStrip ∩ ball w₀ r) :=
      (form_cont hI hD v hτ).comp hdc.continuousOn fun w hw => (h3 w hw).1
    exact (h4.continuousAt hN).congr (Filter.eventually_of_mem hN fun w hw => ((h3 w hw).2).symm)

/-- **The held value is bounded near each point of the closed strip** off the held line and off the inner edge. -/
theorem near_bound (hU : ValueUnique) (hp : p.good) (hI : I.marked) (hA : HeldPath I A second) {w₀ : ℂ} (h0 : 0 < w₀.re)
    (h0' : w₀.re ≤ I.modulus) (hoff : I.logPoint w₀ ∉ inRegion I A) :
    ∃ r > 0, ∃ C, ∀ w ∈ I.openStrip ∩ ball w₀ r, |heldValue p I A second (E I w)| ≤ C := by
  rcases h0'.lt_or_eq with h0' | h0'
  · have h1 : ∀ᶠ w in 𝓝 w₀, |heldValue p I A second (E I w)| < |heldValue p I A second (E I w₀)| + 1 :=
      ((read_cont hU hp hI hA ⟨h0, h0'⟩ hoff).abs).tendsto.eventually_lt_const (by linarith)
    obtain ⟨r, hr, h2⟩ := Metric.eventually_nhds_iff_ball.1 h1
    exact ⟨r, hr, _, fun w hw => (h2 w hw.2).le⟩
  obtain ⟨r, hr, h1⟩ := off_near hI hA ⟨h0.le, h0'.le⟩ hoff
  have hm : 0 < I.modulus := hI.2.2.2.1
  set y : ℝ := w₀.im with hy
  have hw₀ : w₀ = (I.modulus : ℂ) + y * Complex.I := by rw [← h0']; exact (Complex.re_add_im w₀).symm
  rcases local_form (second := second) hU hp hI hA ((strip_conv I).inter (convex_ball w₀ r)).isPreconnected inter_subset_left h1 with h2 | h2
  · exact ⟨r, hr, |none'|, fun w hw => by rw [h2 w hw]⟩
  obtain ⟨D, hD, v, τ, hτ, n, h3⟩ := h2
  set s : ℝ := min (r / 8) (I.modulus / 8) with hs
  have hs0 : 0 < s := lt_min (by positivity) (by positivity)
  have s1 : s ≤ r / 8 := min_le_left _ _
  have s2 : s ≤ I.modulus / 8 := min_le_right _ _
  have hin : ∀ z ∈ halfDisk 4, pt (rim I s (y + fullTurn * n) z) ∈ D.U := fun z hz => by
    rw [← deck_rim]
    refine (h3 _ ⟨rim_strip hs0 (by linarith) y hz, ?_⟩).1
    rw [hw₀, mem_ball, dist_eq_norm, show rim I s y z - ((I.modulus : ℂ) + y * Complex.I) = Complex.I * s * z by simp [rim], norm_mul, norm_mul,
      Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hs0.le]
    have := mem_ball_zero_iff.1 hz.2
    have := norm_nonneg z
    nlinarith
  obtain ⟨r', hr', C, hC⟩ := form_edge (p := p) hI hD v hτ hs0 hin
  refine ⟨min r r', lt_min hr hr', C, fun w hw => ?_⟩
  rw [(h3 w ⟨hw.1, ball_subset_ball (min_le_left _ _) hw.2⟩).2]
  refine hC _ ⟨deck_strip n hw.1, ?_⟩
  have h4 := ball_subset_ball (min_le_right r r') hw.2
  rw [mem_ball, dist_eq_norm] at h4 ⊢
  have e : deck n w - ((I.modulus : ℂ) + (y + fullTurn * n : ℝ) * Complex.I) = w - w₀ := by
    rw [hw₀]; simp only [deck]; push_cast; ring
  rwa [e]

/-- The held value in the region off the held line is continuous. -/
theorem held_cont (hU : ValueUnique) (hp : p.good) (hI : I.marked) (hA : HeldPath I A second) :
    ContinuousOn (heldValue p I A second) (pt ⁻¹' (I.region \ inRegion I A)) := by
  obtain ⟨m1, m2, m3⟩ := N79_1PosSta.map_facts hI
  intro x hx
  have h1 : x ∈ E I '' I.openStrip := by rw [m3]; exact hx.1
  obtain ⟨w, hw, rfl⟩ := h1
  have h2 : I.logPoint w = pt (E I w) := ((I.logPoint_read hI).1 w hw).symm
  have hc := read_cont (p := p) hU hp hI hA hw (by rw [h2]; exact hx.2)
  -- a small ball on which the map is injective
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
  have k1 : ContinuousAt (Function.invFunOn (E I) (I.openStrip ∩ ball w 1)) (E I w) := o2.continuousOn.continuousAt hxN
  have k2 : Function.invFunOn (E I) (I.openStrip ∩ ball w 1) (E I w) = w := hinj.leftInvOn_invFunOn hwN
  have k3 := ContinuousAt.comp (f := Function.invFunOn (E I) (I.openStrip ∩ ball w 1)) (x := E I w) (by rw [k2]; exact hc) k1
  refine (k3.congr (Filter.eventually_of_mem hxN fun x hx => ?_)).continuousWithinAt
  show heldValue p I A second (E I (Function.invFunOn (E I) (I.openStrip ∩ ball w 1) x)) = _
  rw [Function.invFunOn_eq hx]

/-- Outside the region no chamber gives a value. -/
theorem held_out (hI : I.marked) {x : ℂ} (hx : pt x ∉ I.region) : heldValue p I A second x = none' := by
  refine held_none ?_
  rintro ⟨y, D, hD, v, hv, τ, hτ, ζ, hζ, w, e1, e2, -⟩
  have h1 : pt w ∈ D.U := by
    rw [e1]; exact (N79_1Rul.chart_strip hD.2.1).1.1.1.2.2.1.mapsTo ⟨ζ, hζ, rfl⟩
  have h2 := mem_image_of_mem (E I) (disk_strip hD h1)
  rw [(N79_1PosSta.map_facts hI).2.2] at h2
  have h3 : E I w = x := e2
  rw [h3] at h2; exact hx h2

/-- **The held value is bounded near a point off the held line and off the filled stub.** -/
theorem held_bound (hU : ValueUnique) (hp : p.good) (hI : I.marked) (hA : HeldPath I A second) {x : ℂ} (h1 : pt x ∉ inRegion I A)
    (h2 : pt x ∉ I.fill) : ∃ C, ∀ᶠ z in 𝓝 x, |heldValue p I A second z| ≤ C := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  have hc := GrownStub.logPoint_cont I hm hI.2.2.2.2.1
  set S : Set ℂ := {w | w.re ∈ Icc 0 I.modulus} with hS
  set K : Set ℂ := {w | w.re ∈ Icc 0 I.modulus ∧ w.im ∈ Icc 0 fullTurn} with hK
  have hKc : IsCompact K := by
    have e : K = Icc 0 I.modulus ×ℂ Icc 0 fullTurn := rfl
    rw [e]; exact isCompact_Icc.reProdIm isCompact_Icc
  have hKS : K ⊆ S := fun w hw => hw.1
  have main : ∃ C, ∀ᶠ z in 𝓝 x, ∀ w ∈ K, w ∈ I.openStrip → E I w = z → |heldValue p I A second z| ≤ C := by
    refine hKc.induction_on (p := fun T => ∃ C, ∀ᶠ z in 𝓝 x, ∀ w ∈ T, w ∈ I.openStrip → E I w = z → |heldValue p I A second z| ≤ C)
      ⟨0, .of_forall fun z w hw => absurd hw (notMem_empty w)⟩ ?_ ?_ ?_
    · rintro s t hst ⟨C, hC⟩
      exact ⟨C, hC.mono fun z hz w hw => hz w (hst hw)⟩
    · rintro s t ⟨C, hC⟩ ⟨C', hC'⟩
      refine ⟨max C C', (hC.and hC').mono fun z hz w hw h3 h4 => ?_⟩
      rcases hw with hw | hw
      · exact (hz.1 w hw h3 h4).trans (le_max_left _ _)
      · exact (hz.2 w hw h3 h4).trans (le_max_right _ _)
    · intro w₀ hw₀
      by_cases hx : I.logPoint w₀ = pt x
      · have h3 : w₀.re ≠ 0 := fun h => by
          have h4 := (QGrown.strip_facts I hI).edge w₀ h
          rw [hx] at h4
          exact h2 fun h5 => connectedComponentIn_subset _ _ h5 h4
        obtain ⟨r, hr, C, hC⟩ := near_bound (p := p) hU hp hI hA (lt_of_le_of_ne hw₀.1.1 (Ne.symm h3)) hw₀.1.2 (by rw [hx]; exact h1)
        exact ⟨ball w₀ r, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hr), C, .of_forall fun z w hw h5 h6 => by
          rw [← h6]; exact hC w ⟨h5, hw⟩⟩
      · obtain ⟨U, V, hU', hV, m1, m2, hd⟩ := t2_separation hx
        have h3 : ∀ᶠ w in 𝓝[K] w₀, I.logPoint w ∈ U := ((hc w₀ hw₀.1).mono hKS).eventually (hU'.mem_nhds m1)
        refine ⟨{w | I.logPoint w ∈ U}, h3, 0, ?_⟩
        filter_upwards [(OnePoint.continuous_coe.tendsto x).eventually (hV.mem_nhds m2)] with z hz w hw h5 h6
        have h7 : I.logPoint w = pt (E I w) := ((I.logPoint_read hI).1 w h5).symm
        exact absurd hz (Set.disjoint_left.1 hd (by rw [← h6]; show pt (E I w) ∈ U; rw [← h7]; exact hw))
  obtain ⟨C, hC⟩ := main
  refine ⟨max C |none'|, hC.mono fun z hz => ?_⟩
  by_cases hr : pt z ∈ I.region
  · have h3 : z ∈ E I '' I.openStrip := by rw [(N79_1PosSta.map_facts hI).2.2]; exact hr
    obtain ⟨w, hw, hwz⟩ := h3
    have hT := turn_pos
    have b1 : deck (-⌊w.im / fullTurn⌋) w ∈ I.openStrip := deck_strip _ hw
    have b2 : (deck (-⌊w.im / fullTurn⌋) w).im = w.im - fullTurn * ⌊w.im / fullTurn⌋ := by simp [deck]; ring
    have b3 := Int.floor_le (w.im / fullTurn)
    have b4 := (Int.lt_floor_add_one (w.im / fullTurn)).le
    rw [le_div_iff₀ hT] at b3
    rw [div_le_iff₀ hT] at b4
    refine (hz _ ⟨⟨b1.1.le, b1.2.le⟩, ?_, ?_⟩ b1 ?_).trans (le_max_left _ _)
    · rw [b2]; linarith
    · rw [b2]; linarith
    · rw [← hwz]; exact congrArg value (I.logPoint_deck _ w)
  · rw [held_out hI hr]; exact le_max_right _ _

/-- **`held_off_self` in its exact words, from `heldValue_unique`.** -/
theorem held_off_self_of (hU : ValueUnique) (p : PairParameters) (hp : p.good) (I : AnnularCut) (hI : I.marked) (A : Curve) (second : Bool)
    (hA : HeldPath I A second) : ∀ x : ℂ, pt x ∉ inRegion I A → pt x ∉ I.fill →
      IntegrableAtFilter (heldValue p I A second) (𝓝 x) := by
  intro x h1 h2
  obtain ⟨C, hC⟩ := held_bound (p := p) hU hp hI hA h1 h2
  have h3 : ∀ᶠ z in 𝓝 x, pt z ∈ (inRegion I A)ᶜ :=
    (OnePoint.continuous_coe.tendsto x).eventually ((closed_region hI hA).isOpen_compl.mem_nhds h1)
  obtain ⟨r, hr, h4⟩ := Metric.eventually_nhds_iff_ball.1 (hC.and h3)
  refine ⟨ball x r, ball_mem_nhds _ hr, ?_⟩
  set R : Set ℂ := pt ⁻¹' (I.region \ inRegion I A) with hR
  have hRo : IsOpen R := by
    have e : R = (E I '' I.openStrip) ∩ pt ⁻¹' (inRegion I A)ᶜ := by rw [(N79_1PosSta.map_facts hI).2.2]; rfl
    rw [e]
    exact (N79_1PosSta.cover hI).isOpen_image.inter ((closed_region hI hA).isOpen_compl.preimage OnePoint.continuous_coe)
  have hmeas : AEStronglyMeasurable (heldValue p I A second) (volume.restrict (ball x r)) := by
    have e : ball x r = (ball x r ∩ R) ∪ (ball x r \ R) := (inter_union_sdiff _ _).symm
    rw [e, aestronglyMeasurable_union_iff]
    constructor
    · exact ((held_cont hU hp hI hA).mono inter_subset_right).aestronglyMeasurable (isOpen_ball.inter hRo).measurableSet
    · refine (aestronglyMeasurable_const (b := none')).congr ?_
      filter_upwards [ae_restrict_mem (isOpen_ball.measurableSet.diff hRo.measurableSet)] with z hz
      exact (held_out hI fun h => hz.2 ⟨h, (h4 z hz.1).2⟩).symm
  have : IsFiniteMeasure (volume.restrict (ball x r)) := isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  exact Integrable.of_bound hmeas C
    ((ae_restrict_mem isOpen_ball.measurableSet).mono fun z hz => (h4 z hz).1)

end IGBlueprint.Lib.N78_Mhd
