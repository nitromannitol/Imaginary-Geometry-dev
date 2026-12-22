import IGBlueprint.Lib.N7_3
import IGBlueprint.Lib.N7_2Pocket
import IGBlueprint.Lib.N9_2
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N10_1Tail
import IGBlueprint.Lib.N9_3_PassBound
import IGBlueprint.Lib.N9_3_ClosedBank

set_option autoImplicit false

/-! 9.3/47. The first radius estimate. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N9_3
open IGBlueprint IGBlueprint.Lib InteractingSLE LQGMetric Complex
open IGBlueprint.Lib.N7_3Geometry IGBlueprint.Lib.N7_3Base IGBlueprint.Lib.N7_2Algebra

theorem FirstRadius {k : ℝ} (hk : ordinary k) {n : ℕ} {B C a : ℝ}
    (hC : 0 < C) (ha : 0 < a)
    (hstrip : ∀ (w : Word) (s : Side), w.ready →
    (∀ t, 0 ≤ t → avoid k ≤ w.cum s t) →
    (∀ t, 0 ≤ t → w.cum s.opp t ≤ B) →
    ∀ (f : SphereMap) (U : Region), Extended f half U → U ⊆ half →
    ∀ (x : ℂ) (v r : ℝ), 0 < v → v < r/4 → pt x ∉ U →
    Disjoint (pt '' Metric.ball x r) (f '' closure s.opp.physicalRay) →
    (chordal k w).real {c | ((c.map f).finiteTrace ∩ Metric.ball x v).Nonempty} ≤ C * (v/r)^a)
    {q : ℝ} (hq : q ∈ Ioo (0:ℝ) (1/4)) {s : Side} {x : ℝ} (hx : x ∈ s.opp.ray) {u : Wall}
    (hu : u.valid) (hb : u.bounded n B)
    {f : SphereMap} {U : Region}
    (hf : StripChart f U (pt 0) pole) (hU : U ⊆ half) (hs : bank f s = s.physicalRay) :
    let P := (passWord k s u).field k
    P {h | (( (upPass k s u h).arc.map f).finiteTrace ∩ Metric.ball (x:ℂ) (q*|x|)).Nonempty} ≤
      ENNReal.ofReal (((n:ℝ)+1) * C * q^a) := by
  intro P
  have h73 := N7_3.n7_3_strict k s u hk hu
  dsimp only at h73
  obtain ⟨_, hP, _, hfresh, _, _⟩ := h73
  haveI : IsProbabilityMeasure P := hP
  have hxs : s.sign * x < 0 := by
    have h : 0 < s.opp.sign * x := hx
    rw [Side.opp_sign, neg_mul] at h
    linarith
  have hx0 : x ≠ 0 := by rintro rfl; simp at hxs
  have hr : 0 < |x| := abs_pos.2 hx0
  have hxU : pt (x:ℂ) ∉ U := by
    intro h
    have h1 := N6_6.mem_of_pt_mem_half (hU h)
    simp [QuantumZipper.H] at h1
  have hdisj : Disjoint (pt '' Metric.ball (x:ℂ) |x|) (f '' closure s.physicalRay) := by
    rw [Set.disjoint_left]
    rintro _ ⟨w, hw, rfl⟩ hcl
    rw [Metric.mem_ball, Complex.dist_eq] at hw
    have h1 := ClosedBank hf s hcl
    rw [hs] at h1
    rcases h1 with ⟨y, hy, hyw⟩ | h1 | h1
    · have e : (y:ℂ) = w := OnePoint.coe_injective hyw
      rw [← e, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hw
      have hy' : 0 < s.sign * y := hy
      have : |x| ≤ |y - x| := by
        cases s
        · simp only [Side.sign] at hxs hy'
          have h1 : 0 < x := by linarith
          have h2 : y < 0 := by linarith
          rw [abs_of_pos h1, abs_of_neg (by linarith : y - x < 0)]
          linarith
        · simp only [Side.sign] at hxs hy'
          have h1 : x < 0 := by linarith
          have h2 : 0 < y := by linarith
          rw [abs_of_neg h1, abs_of_pos (by linarith : 0 < y - x)]
          linarith
      linarith
    · have e : w = 0 := OnePoint.coe_injective h1
      rw [e, zero_sub, norm_neg, Complex.norm_real, Real.norm_eq_abs] at hw
      exact lt_irrefl _ hw
    · exact OnePoint.coe_ne_infty w (mem_singleton_iff.1 h1)
  have hv : 0 < q * |x| := mul_pos hq.1 hr
  have hvr : q * |x| < |x| / 4 := by
    have := mul_lt_mul_of_pos_right hq.2 hr
    linarith
  have h := PassBound (P := P) (X := Unit) hk s (prior := fun _ => ()) (F := upPass k s u)
    (fun _ => rfl) (fun _ => rfl) (Eventually.of_forall fun _ => hu) hfresh
    (n := n) (B := B) (C := C) (a := a) (Eventually.of_forall fun _ => hb) hC ha hstrip
    (v := q * |x|) (r := |x|) (x := (x:ℂ)) hv hvr (D := univ) MeasurableSet.univ
    (f := fun _ => f) measurable_const
    (Eventually.of_forall fun _ _ => ⟨U, hf.1.1, hU, hxU, hdisj⟩)
  rw [mul_div_cancel_right₀ q hr.ne'] at h
  simpa only [mem_univ, true_and] using h

end IGBlueprint.Lib.N9_3
