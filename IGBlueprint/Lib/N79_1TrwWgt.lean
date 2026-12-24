import IGBlueprint.Lib.N79_1TrwTai
import IGBlueprint.Lib.N79_1FedWgtHld

/-!
# Second line of node 79.1: `WeightAt`

`low_sideS`, `high_sideS`: below the force the data plus `p.d` are above `-λ`, above the force they are below `λ`. `weightAt_of : TailTrue → WeightAt true`: the other bound is
`landRule` for the steps `stp p I c ε`. The proof is the one of `N79_1FedWgt.weightHold_of`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Trw

open IGBlueprint IGBlueprint.QLines IGBlueprint.Lib.N79_1Fed IGBlueprint.Lib.N79_1FedSnd IGBlueprint.Lib.N79_1FedWgt
open IGBlueprint.Lib.N79_1PosSta (jumps edgeSteps_spec height_const)
open IGBlueprint.Lib.N79_1RulCal (Hold)
open IGBlueprint.Lib.N79_1RulOrd (Graph full)
open IGBlueprint.Lib.N79_1FedSnf (stp stp_valid stp_value)

theorem lam_pos {p : PairParameters} (hp : p.good) : 0 < lam p.q := div_pos Real.pi_pos (Real.sqrt_pos.2 hp.1.1)

/-- **Below the force** the data plus `p.d` are above `-λ`. -/
theorem low_sideS {p : PairParameters} (hp : p.good) {I : AnnularCut} (hs : I.separated) {y : ℝ} (h : y < I.force) :
    -lam p.q < I.leftHeight p y + π * chi p.q / 2 + p.d := by
  have hl := lam_pos hp
  have h1 := hp.2.1
  have h2 := hp.2.2
  have hft : (0:ℝ) < fullTurn := Real.two_pi_pos
  have hs' : I.force - I.driver ∈ Ioo 0 fullTurn := hs
  have hn : ⌊(y - I.driver) / fullTurn⌋ ≤ 0 := by
    have h1 : ⌊(y - I.driver) / fullTurn⌋ < 1 := Int.floor_lt.2 (by
      push_cast; rw [div_lt_one hft]; linarith [hs'.2])
    omega
  unfold AnnularCut.leftHeight
  simp only []
  rcases hn.eq_or_lt with h0 | h0
  · rw [h0]; simp only [Int.cast_zero, zero_mul, mul_zero, sub_zero]
    rw [ite_eq_left h]; linarith
  · have hn' : ((⌊(y - I.driver) / fullTurn⌋ : ℤ) : ℝ) ≤ -1 := by exact_mod_cast (by omega : ⌊(y - I.driver) / fullTurn⌋ ≤ -1)
    split_ifs <;> nlinarith

/-- **Above the force** the data plus `p.d` are below `λ`. -/
theorem high_sideS {p : PairParameters} (hp : p.good) {I : AnnularCut} (hs : I.separated) {y : ℝ} (h : I.force < y) :
    I.leftHeight p y + π * chi p.q / 2 + p.d < lam p.q := by
  have hl := lam_pos hp
  have h1 := hp.2.1
  have h2 := hp.2.2
  have hft : (0:ℝ) < fullTurn := Real.two_pi_pos
  have hs' : I.force - I.driver ∈ Ioo 0 fullTurn := hs
  have hn : 0 ≤ ⌊(y - I.driver) / fullTurn⌋ := Int.floor_nonneg.2 (div_nonneg (by linarith [hs'.1]) hft.le)
  unfold AnnularCut.leftHeight
  simp only []
  rcases hn.eq_or_lt with h0 | h0
  · rw [← h0]; simp only [Int.cast_zero, zero_mul, mul_zero, sub_zero]
    rw [ite_eq_right (not_lt.2 h.le)]; linarith
  · have hn' : (1:ℝ) ≤ ((⌊(y - I.driver) / fullTurn⌋ : ℤ) : ℝ) := by exact_mod_cast h0
    split_ifs <;> nlinarith

/-- The half-plane fields with the rule at all landings of rays from rational points. -/
def landSetS (p : PairParameters) (I : AnnularCut) (c ε : ℚ) : Set HField :=
  {G | ∀ z ∈ H, ratPoint z → LandAt p.q (stp p I c ε) z G}

theorem ae_landSetS (p : PairParameters) (I : AnnularCut) (c ε : ℚ) (hp : p.good) : ∀ᵐ G ∂(stp p I c ε).law, G ∈ landSetS p I c ε := by
  have h1 : ∀ᵐ G ∂(stp p I c ε).law, ∀ z ∈ {z : ℂ | ratPoint z}, z ∈ H → LandAt p.q (stp p I c ε) z G := by
    refine (ae_ball_iff countable_rat).2 fun z _ => ?_
    by_cases hz : z ∈ H
    · filter_upwards [landRule hp.1 (stp_valid p I c ε) hz] with G hG _ using hG
    · exact Eventually.of_forall fun _ h => absurd h hz
  exact h1.mono fun G g z hz hr => g z hr hz

/-- **`WeightAt true`** from the end of the ray before the contact. -/
theorem weightAt_of (hT : TailTrue) : WeightAt true := by
  intro p I hp hI hs ht x hx L hL
  filter_upwards [hT landSetS (fun p I c ε hp _ => ae_landSetS p I c ε hp) p I hp hI hs ht x hx L hL] with y hy A hA h hh
  intro c ε e0 e1 e2 a t ha hat ht1 hb hin hdisc hold hj
  obtain ⟨G, hG, -, z, hz, hzr, u, hu, hal⟩ := hy A hA h hh c ε e0 e1 e2 a t ha hat ht1 hb hin hdisc hold
  have g := line_graphS hx.1 hA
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
  have hdata : ∀ᶠ y in 𝓝 (-hgtA A t), y ∉ (stp p I c ε).changes →
      (stp p I c ε).value y = I.leftHeight p (hgtA A t) + π * chi p.q / 2 + p.d := by
    have h1 : ∀ᶠ y in 𝓝 (-hgtA A t), I.leftHeight p (-y) = I.leftHeight p (hgtA A t) :=
      (continuous_neg.tendsto' (-hgtA A t) (hgtA A t) (neg_neg _)).eventually (height_const p I hj)
    filter_upwards [h1, Ioo_mem_nhds (show -(c + 2 * ε : ℝ) < -hgtA A t by linarith) (show -hgtA A t < -(c - 2 * ε : ℝ) by linarith)] with y h2 h3 h4
    rw [stp_value p I c ε h4, min_eq_right (by linarith [h3.1]), max_eq_right (by linarith [h3.2]), h2]
  obtain ⟨r1, r2⟩ := hG z hz hzr (halfPass A) u t (-hgtA A t) (I.leftHeight p (hgtA A t) + π * chi p.q / 2 + p.d) hu.2
    (fun _ _ => trivial) ((continuous_const.mul g.proper.cont).continuousOn) hx0 hlift rfl hal hdata
  have hd : hgtA A t ≠ I.force := fun e => hj ⟨0, .inr (by rw [e]; simp)⟩
  unfold Between
  rw [angle_true hp, abs_lt]
  rcases turn_side p g hu0 hu.2 hval hpos hd with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨low_sideS hp hs h1, r1 h2⟩
  · exact ⟨r2 h2, high_sideS hp hs h1⟩

end IGBlueprint.Lib.N79_1Trw
