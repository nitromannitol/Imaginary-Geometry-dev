import IGBlueprint.Lib.N79_1FedWgtLnd
import IGBlueprint.Lib.N79_1FedRepHia

/-!
# `follows_edge` of node 79.1: the data at a contact, from the arc before it

`turn_side`: at a contact above the driver the path has turned to `(π,2π)`, below it to `(-π,0)`. `WeightHold`: the statement of `WeightStep` at a contact
such that the path has its absolute heights shortly before it. `weightHold_of`: it follows from `TailStep`.
One of the two bounds is the sign of the number of turns of the height around the annulus, the other one is `landRule`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1FedWgt

open IGBlueprint IGBlueprint.QLines IGBlueprint.Lib.N79_1Fed
open IGBlueprint.Lib.N79_1PosSta (jumps edgeSteps_spec height_const)
open IGBlueprint.Lib.N79_1RulCal (Hold)
open IGBlueprint.Lib.N79_1RulOrd (Graph full)

/-- **The side of the start fixes the direction of the half turn.** -/
theorem turn_side (p : PairParameters) {M d y : ℝ} {A : Curve} (g : Graph M A ((d : ℂ) * Complex.I)) {a t : ℝ} (ha : 0 < a) (hat : a < t)
    (h0 : N79_1Cross.ext A t = (y : ℂ) * Complex.I) (hpos : ∀ r ∈ Ico a t, 0 < (N79_1Cross.ext A r).re) (hdy : y ≠ d) :
    (y < d ∧ ∀ r ∈ Ico a t, (halfPass A).arg r t ∈ Ioo (-π) 0) ∨ (d < y ∧ ∀ r ∈ Ico a t, (halfPass A).arg r t ∈ Ioo π (2 * π)) := by
  have ht : 0 < t := ha.trans hat
  have hL := N29_1.logSecants_spec g.proper
  set f := N79_1Cross.ext A with hf
  have hf0 : f 0 = (d : ℂ) * Complex.I := g.ext_zero
  have h0r : (f t).re = 0 := by rw [h0]; simp
  have hc : Continuous f := g.proper.cont
  have hne : ∀ v ∈ Ico 0 t, f v - f t ≠ 0 := fun v hv e => hv.2.ne (g.proper.inj (sub_eq_zero.1 e))
  have hpi := Real.pi_pos
  have hft : fullTurn = 2 * π := rfl
  have hb : |logSecants univ f 0 t| ≤ π / 2 := N79_1RulCal.start_arg (p := p) (s := false) g ht
  have hb' := abs_le.1 hb
  have him : (f 0 - f t).im = d - y := by rw [hf0, h0]; simp
  have hre0 : (f 0 - f t).re = 0 := by rw [hf0, h0]; simp
  have h00 : (0:ℝ) ∈ Ico 0 t := ⟨le_rfl, ht⟩
  -- the lift by the principal argument
  have hre : ∀ v ∈ Ico 0 t, 0 ≤ (f v - f t).re := fun v hv => by rw [Complex.sub_re, h0r, sub_zero]; exact g.re_nonneg hv.1
  have hsl : ∀ v ∈ Ico 0 t, f v - f t ∈ Complex.slitPlane := fun v hv => by
    rw [Complex.mem_slitPlane_iff]
    by_contra hn
    push Not at hn
    exact hne v hv (Complex.ext (le_antisymm hn.1 (hre v hv)) hn.2)
  have hc1 : ContinuousOn (fun v => logSecants univ f v t) (Ico 0 t) :=
    hL.1.1.comp (f := fun v : ℝ => (v, t)) (by fun_prop) fun v hv => ⟨trivial, trivial, hv.2⟩
  have hc2 : ContinuousOn (fun v => (f v - f t).arg + π) (Ico 0 t) := fun v hv =>
    (((Complex.continuousAt_arg (hsl v hv)).comp (f := fun v => f v - f t) (by fun_prop)).add_const π).continuousWithinAt
  obtain ⟨k, hk⟩ := N29_13Fin.lift_const (B := fun v => f t - f v) isPreconnected_Ico ⟨0, h00⟩ hc1 hc2
    (fun v hv => hL.1.2 (v, t) ⟨trivial, trivial, hv.2⟩) fun v hv => by
      have h1 := N27_1Fin.argOf_arg (hne v hv)
      have h2 : ArgOf π (-1) := by
        have := N27_1Fin.argOf_arg (w := (-1:ℂ)) (by norm_num)
        rwa [Complex.arg_neg_one] at this
      have h3 := N27_2.arg_mul h1 h2
      rwa [mul_neg_one, neg_sub] at h3
  have h1 := hk 0 h00
  rw [hft] at h1
  rcases lt_or_gt_of_ne hdy with h | h
  · have hA : (f 0 - f t).arg = π / 2 := Complex.arg_eq_pi_div_two_iff.2 ⟨hre0, by rw [him]; linarith⟩
    refine .inl ⟨h, ?_⟩
    rcases end_turn p g ha hat h0r hpos with h2 | h2
    · exact h2
    · exfalso
      rw [hA] at h1
      have k1 : (k:ℝ) < 0 := by nlinarith [hb'.2]
      have k1' : k ≤ -1 := by have : k < 0 := by exact_mod_cast k1
                              omega
      have k2 : (k:ℝ) ≤ -1 := by exact_mod_cast k1'
      have h3 := (h2 a ⟨le_rfl, hat⟩).1
      have h4 : (halfPass A).arg a t = logSecants univ f a t + π / 2 := rfl
      have h5 := (abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (show 0 < (f a - f t).re by rw [Complex.sub_re, h0r, sub_zero]; exact hpos a ⟨le_rfl, hat⟩)))).2
      rw [h4, hk a ⟨ha.le, hat⟩, hft] at h3
      nlinarith
  · have hA : (f 0 - f t).arg = -(π / 2) := Complex.arg_eq_neg_pi_div_two_iff.2 ⟨hre0, by rw [him]; linarith⟩
    refine .inr ⟨h, ?_⟩
    rcases end_turn p g ha hat h0r hpos with h2 | h2
    · exfalso
      rw [hA] at h1
      have k1 : (-1:ℝ) < k := by nlinarith [hb'.1]
      have k1' : 0 ≤ k := by have : -1 < k := by exact_mod_cast k1
                             omega
      have k2 : (0:ℝ) ≤ k := by exact_mod_cast k1'
      have h3 := (h2 a ⟨le_rfl, hat⟩).2
      have h4 : (halfPass A).arg a t = logSecants univ f a t + π / 2 := rfl
      have h5 := (abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (show 0 < (f a - f t).re by rw [Complex.sub_re, h0r, sub_zero]; exact hpos a ⟨le_rfl, hat⟩)))).1
      rw [h4, hk a ⟨ha.le, hat⟩, hft] at h3
      nlinarith
    · exact h2

/-- **Below the driver** the data are above `-λ`. -/
theorem low_side {p : PairParameters} (hp : p.good) (I : AnnularCut) {y : ℝ} (h : y < I.driver) : -lam p.q < I.leftHeight p y + π * chi p.q / 2 := by
  have hl : 0 < lam p.q := div_pos Real.pi_pos (Real.sqrt_pos.2 hp.1.1)
  have hr : 0 < p.r := hp.2.1.trans hp.2.2
  have hn : ⌊(y - I.driver) / fullTurn⌋ ≤ -1 := by
    have h1 : ⌊(y - I.driver) / fullTurn⌋ < 0 := Int.floor_lt.2 (by
      push_cast; exact div_neg_of_neg_of_pos (by linarith) (by unfold fullTurn; positivity))
    omega
  have hn' : ((⌊(y - I.driver) / fullTurn⌋ : ℤ) : ℝ) ≤ -1 := by exact_mod_cast hn
  unfold AnnularCut.leftHeight
  simp only []
  split_ifs <;> nlinarith

/-- **Above the driver** the data are below `λ`. -/
theorem high_side {p : PairParameters} (hp : p.good) (I : AnnularCut) {y : ℝ} (h : I.driver < y) : I.leftHeight p y + π * chi p.q / 2 < lam p.q := by
  have hl : 0 < lam p.q := div_pos Real.pi_pos (Real.sqrt_pos.2 hp.1.1)
  have hr : 0 < p.r := hp.2.1.trans hp.2.2
  have hn : 0 ≤ ⌊(y - I.driver) / fullTurn⌋ := Int.floor_nonneg.2 (div_nonneg (by linarith) (by unfold fullTurn; positivity))
  have hn' : (0:ℝ) ≤ ((⌊(y - I.driver) / fullTurn⌋ : ℤ) : ℝ) := by exact_mod_cast hn
  unfold AnnularCut.leftHeight
  simp only []
  split_ifs <;> nlinarith

/-- **The data at a contact**, when the path has its absolute heights before it. -/
def WeightHold : Prop := InRefs fun p I x h A => ∀ c ε : ℚ, 0 < ε → 2 * (ε : ℝ) < min π I.modulus → (ε : ℝ) < mid I x →
  ∀ a t : ℝ, 0 < a → a < t → t < 1 → A.run t ∈ I.base → (∀ u ∈ Ico a t, A.run u ∈ I.strip) → (∀ u ∈ Icc a t, A.run u ∈ N79_1Fed.disc c ε) →
    (∀ u ∈ Ico a t, Hold p I false A h u 0) → hgtA A t ∉ jumps I → |I.leftHeight p (hgtA A t) + π * chi p.q / 2| < lam p.q

/-- The half-plane fields with the rule at all landings of rays from rational points. -/
def landSet (p : PairParameters) (I : AnnularCut) (c ε : ℚ) : Set HField :=
  {G | ∀ z ∈ H, ratPoint z → LandAt p.q (I.edgeSteps p c ε) z G}

theorem ae_landSet (p : PairParameters) (I : AnnularCut) (c ε : ℚ) (hp : p.good) : ∀ᵐ G ∂(I.edgeSteps p c ε).law, G ∈ landSet p I c ε := by
  have h1 : ∀ᵐ G ∂(I.edgeSteps p c ε).law, ∀ z ∈ {z : ℂ | ratPoint z}, z ∈ H → LandAt p.q (I.edgeSteps p c ε) z G := by
    refine (ae_ball_iff countable_rat).2 fun z _ => ?_
    by_cases hz : z ∈ H
    · filter_upwards [landRule hp.1 (edgeSteps_spec p I c ε).1 hz] with G hG _ using hG
    · exact Eventually.of_forall fun _ h => absurd h hz
  exact h1.mono fun G g z hz hr => g z hr hz

/-- **`WeightHold` from `TailStep`.** -/
theorem weightHold_of (hT : TailStep) : WeightHold := by
  intro p I hp hI hs ht x hx L hL
  filter_upwards [hT landSet (fun p I c ε hp _ => ae_landSet p I c ε hp) p I hp hI hs ht x hx L hL] with y hy A hA h hh
  intro c ε e0 e1 e2 a t ha hat ht1 hb hin hdisc hold hj
  obtain ⟨G, hG, -, z, hz, hzr, u, hu, hal⟩ := hy A hA h hh c ε e0 e1 e2 a t ha hat ht1 hb hin hdisc hold
  have g := line_graph hx.1 hA
  have ht0 : 0 < t := ha.trans hat
  have hu0 : 0 < u := ha.trans_le hu.1
  have hε : (0:ℝ) < ε := by exact_mod_cast e0
  have hIcc : ∀ {r : ℝ}, 0 ≤ r → r ≤ t → r ∈ Icc (0:ℝ) 1 := fun h1 h2 => ⟨h1, h2.trans ht1.le⟩
  have hev : ∀ {r : ℝ}, r ∈ Icc (0:ℝ) 1 → N79_1Cross.ext A r = value (A.run r) := fun h1 => Graph.ext_mid h1
  have hre : (N79_1Cross.ext A t).re = 0 := by
    obtain ⟨w, h1, h2⟩ := hb
    rw [hev (hIcc ht0.le le_rfl), ← h2]; exact h1
  have hval : N79_1Cross.ext A t = (hgtA A t : ℂ) * Complex.I := by
    refine Complex.ext (by rw [hre]; simp) ?_
    rw [hev (hIcc ht0.le le_rfl)]; simp [hgtA]
  have hpos : ∀ r ∈ Ico u t, 0 < (N79_1Cross.ext A r).re := fun r hr => by
    obtain ⟨w, h1, h2⟩ := hin r ⟨hu.1.trans hr.1, hr.2⟩
    rw [hev (hIcc (hu0.le.trans hr.1) hr.2.le), ← h2]; exact (show w.re ∈ Ioo 0 I.modulus from h1).1
  have hL := N29_1.logSecants_spec g.proper
  have hlift : liftedSecants (Icc u t) (halfPass A).pos (halfPass A).arg := by
    refine ⟨(hL.1.1.mono fun q hq => ⟨trivial, trivial, hq.2.2⟩).add_const _, fun q hq => ?_⟩
    have h1 := hL.1.2 q ⟨trivial, trivial, hq.2.2⟩
    have h2 : ArgOf (π / 2) Complex.I := by
      have := N27_1Fin.argOf_arg Complex.I_ne_zero
      rwa [Complex.arg_I] at this
    have h3 := N27_2.arg_mul h1 h2
    have e : (N79_1Cross.ext A q.2 - N79_1Cross.ext A q.1) * Complex.I = (halfPass A).pos q.2 - (halfPass A).pos q.1 := by
      show _ = Complex.I * N79_1Cross.ext A q.2 - Complex.I * N79_1Cross.ext A q.1; ring
    rw [e] at h3; exact h3
  have hx0 : (halfPass A).pos t = ((-hgtA A t : ℝ) : ℂ) := by
    show Complex.I * N79_1Cross.ext A t = _
    rw [hval]; push_cast; linear_combination (hgtA A t : ℂ) * Complex.I_mul_I
  have hnear : |hgtA A t - c| < ε := by
    obtain ⟨w, h1, h2⟩ := hdisc t ⟨hat.le, le_rfl⟩
    have h3 : w = (hgtA A t : ℂ) * Complex.I := by rw [← hval, hev (hIcc ht0.le le_rfl), ← h2]; rfl
    rw [mem_ball_iff_norm, h3, ← sub_mul, norm_mul, Complex.norm_I, mul_one] at h1
    have h4 : (hgtA A t : ℂ) - ((c : ℝ) : ℂ) = ((hgtA A t - c : ℝ) : ℂ) := by push_cast; rfl
    rw [h4, Complex.norm_real] at h1; exact h1
  have hn := abs_lt.1 hnear
  have hdata : ∀ᶠ y in 𝓝 (-hgtA A t), y ∉ (I.edgeSteps p c ε).changes →
      (I.edgeSteps p c ε).value y = I.leftHeight p (hgtA A t) + π * chi p.q / 2 := by
    have h1 : ∀ᶠ y in 𝓝 (-hgtA A t), I.leftHeight p (-y) = I.leftHeight p (hgtA A t) :=
      (continuous_neg.tendsto' (-hgtA A t) (hgtA A t) (neg_neg _)).eventually (height_const p I hj)
    filter_upwards [h1, Ioo_mem_nhds (show -(c + 2 * ε : ℝ) < -hgtA A t by linarith) (show -hgtA A t < -(c - 2 * ε : ℝ) by linarith)] with y h2 h3 h4
    rw [(edgeSteps_spec p I c ε).2 y h4, min_eq_right (by linarith [h3.1]), max_eq_right (by linarith [h3.2]), h2]
  obtain ⟨r1, r2⟩ := hG z hz hzr (halfPass A) u t (-hgtA A t) (I.leftHeight p (hgtA A t) + π * chi p.q / 2) hu.2
    (fun _ _ => trivial) ((continuous_const.mul g.proper.cont).continuousOn) hx0 hlift rfl hal hdata
  have hd : hgtA A t ≠ I.driver := fun e => hj ⟨0, .inl (by rw [e]; simp)⟩
  rw [abs_lt]
  rcases turn_side p g hu0 hu.2 hval hpos hd with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨low_side hp I h1, r1 h2⟩
  · exact ⟨r2 h2, high_side hp I h1⟩

end IGBlueprint.Lib.N79_1FedWgt
