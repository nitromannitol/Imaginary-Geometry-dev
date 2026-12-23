import IGBlueprint.Lib.N79_1TrwTai
import IGBlueprint.Lib.N79_1FedRepHia
import IGBlueprint.Lib.N79_1FedFilHit
import IGBlueprint.Lib.N79_1FedRchFin

/-!
# Second line of node 79.1: `HitAt`

`hitAt_of : TailTrue → CornerStep → HitAt true`: the proof of `N79_1Fed.hitStep_of` for the steps `stp p I c ε`. A line of these steps of the angle 0 is the line of the edge of
the angle `pathAngle p true`, for the field without the constant `p.d`. `cornerStep`: `N79_1Fed.CornerStep` is proved.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Trw

open IGBlueprint IGBlueprint.QLines IGBlueprint.AnnularCut IGBlueprint.Lib.N79_1Fed IGBlueprint.Lib.N79_1FedSnd
open IGBlueprint.Lib.N79_1PosSta (jumps edgeSteps_spec height_const)
open IGBlueprint.Lib.N79_1RulCal (Hold)
open IGBlueprint.Lib.N79_1RulOrd (Graph full)
open IGBlueprint.Lib.N79_1Edge (rot rot_pt continuous_rot map_eq_rot)
open IGBlueprint.Lib.N79_1FedSnf (stp stp_valid stp_value stp_word OkS rd0 rdS rdS_reads versionS_spec shift_neg meas_shift line_shift)

theorem cornerStep : CornerStep :=
  N79_1FedMrg.cornerStep_of' (N79_1FedMrg.reachStep'_of N79_1FedFil.fieldStep N79_1FedRch.cornStep)

/-- The two functions of the edge line of the second line give the line of the half-plane field. -/
def LineReadS (p : PairParameters) (I : AnnularCut) (c ε y : ℚ) (G : HField) : Prop :=
  Classical.epsilon (I.EdgeVersion p true c ε y) (shift (restrictField (halfDisc c ε) G) (-p.d)) =
      ((stp p I c ε).line p.q (-(y : ℝ)) 0 G).through (pt '' {ζ : ℂ | 0 ≤ ζ.im ∧ ‖ζ + c‖ < ε})ᶜ ∧
    rdS p I c ε y (restrictField (halfDisc c ε) G) =
      ((stp p I c ε).line p.q (-(y : ℝ)) 0 G).through (pt '' {ζ : ℂ | 0 ≤ ζ.im ∧ ‖ζ + c‖ < ε})ᶜ

/-- The good half-plane fields. -/
def goodSetS (p : PairParameters) (I : AnnularCut) (c ε : ℚ) : Set HField :=
  {G | (∀ z ∈ H, ratPoint z → CornerAt p.q (stp p I c ε) z G) ∧
    ∀ y : ℚ, OkS p I (ε + 1) c ε y → LineReadS p I c ε y G}

theorem ae_goodSetS (hC : CornerStep) (p : PairParameters) (I : AnnularCut) (c ε : ℚ) (hp : p.good) :
    ∀ᵐ G ∂(stp p I c ε).law, G ∈ goodSetS p I c ε := by
  have hv := (edgeSteps_spec p I c ε).1
  have h1 : ∀ᵐ G ∂(stp p I c ε).law, ∀ z ∈ {z : ℂ | ratPoint z}, z ∈ H → CornerAt p.q (stp p I c ε) z G := by
    refine (ae_ball_iff countable_rat).2 fun z _ => ?_
    by_cases hz : z ∈ H
    · filter_upwards [hC p.q hp.1 _ (stp_valid p I c ε) z hz] with G hG _ using hG
    · exact Eventually.of_forall fun _ h => absurd h hz
  have h2 : ∀ᵐ G ∂(stp p I c ε).law, ∀ y : ℚ, OkS p I (ε + 1) c ε y → LineReadS p I c ε y G := by
    refine ae_all_iff.2 fun y => ?_
    by_cases hy : OkS p I (ε + 1) c ε y
    · have e1 := (versionS_spec hp hy).2
      have e : (I.edgeSteps p c ε).law = (stp p I c ε).law.map (fun g => shift g (-p.d)) := by
        unfold stp
        rw [← N63_3Fin.law_shift hv, Measure.map_map (meas_shift _) (meas_shift _)]
        refine (Measure.map_id.symm.trans ?_)
        congr 1
        funext g; exact (shift_neg g p.d).symm
      rw [e] at e1
      filter_upwards [ae_of_ae_map (meas_shift _).aemeasurable e1, (rdS_reads hp hy).2] with G g1 g2 _
      refine ⟨?_, g2⟩
      rw [N29_12Fin.restrict_shift (N79_1Clo.halfDisc_le c ε)] at g1
      rw [g1, ← line_shift hv p.q (-(y : ℝ)) (angle_true hp).symm]
      have : shift (shift G (-p.d)) p.d = G := by have := shift_neg G (-p.d); rwa [neg_neg] at this
      rw [this]; rfl
    · exact Eventually.of_forall fun _ a => absurd a hy
  filter_upwards [h1, h2] with G g1 g2 using ⟨fun z hz hr => g1 z hr hz, g2⟩

/-- The edge line of a field in the half disc, from the line of the half-plane field. -/
theorem edgeLine_ofS {p : PairParameters} {I : AnnularCut} {c ε y : ℚ} {G : HField} {h : Fld I.window} (hr : LineReadS p I c ε y G)
    (he : restrictField (halfDisc c ε) G = shift (I.edgeField p h c ε) p.d) :
    I.edgeLine p true c ε y h = (((stp p I c ε).line p.q (-(y : ℝ)) 0 G).through (pt '' {ζ : ℂ | 0 ≤ ζ.im ∧ ‖ζ + c‖ < ε})ᶜ).map rot := by
  obtain ⟨h1, h2⟩ := hr
  unfold rdS at h2
  rw [he, shift_neg] at h1 h2
  rw [← h1]
  by_cases hin : (Classical.epsilon (I.EdgeVersion p true c ε y) (I.edgeField p h c ε)).trace ⊆ pt '' closedBall (-((c : ℝ) : ℂ)) ε
  · exact map_eq_rot fun t ht => N79_1Edge.ne_infty_of_mem (hin ⟨t, ht, rfl⟩)
  · have h3 : Classical.epsilon (I.EdgeVersion p true c ε y) (I.edgeField p h c ε) = Curve.const (pt 0) := by
      rw [h1, ← h2]; unfold rd0; rw [ite_eq_right hin]
    refine map_eq_rot fun t ht => ?_
    have h4 : (Classical.epsilon (I.EdgeVersion p true c ε y) (I.edgeField p h c ε)).run t = pt 0 := by
      have h5 : (Curve.const (pt 0)).run t ∈ (Curve.const (pt 0)).trace := ⟨t, ht, rfl⟩
      rw [DefectA06.trace_const] at h5; rw [h3]; exact h5
    exact fun e => OnePoint.coe_ne_infty _ (h4.symm.trans e)

/-- **`HitAt true`** from the end of the ray before the contact and the corner at the landing point. -/
theorem hitAt_of (hT : TailTrue) (hC : CornerStep) : HitAt true := by
  intro p I hp hI hs ht x hx L hL
  filter_upwards [hT goodSetS (fun p I c ε hp _ => ae_goodSetS hC p I c ε hp) p I hp hI hs ht x hx L hL] with y hy A hA h hh
  intro c ε e0 e1 e2 a t ha hat ht1 hb hin hdisc hold hj hw
  obtain ⟨G, ⟨hG, hGl⟩, he, z, hz, hzr, u, hu, hal⟩ := hy A hA h hh c ε e0 e1 e2 a t ha hat ht1 hb hin hdisc hold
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
  have hturn := end_turn p g hu0 hu.2 hre hpos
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
  -- the landing point is in the half disc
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
  unfold Between at hw
  rw [angle_true hp] at hw
  have hρ : 0 < ε - |hgtA A t - c| := by linarith
  obtain ⟨y', a', b', h1, h2, h3, h4, h5, h6⟩ := hG z hz hzr (halfPass A) u t (-hgtA A t) (I.leftHeight p (hgtA A t) + π * chi p.q / 2 + p.d) c ε hu.2
    (fun _ _ => trivial) ((continuous_const.mul g.proper.cont).continuousOn) hx0 hlift rfl hal hturn hdata hw
    (by rw [show -hgtA A t + c = -(hgtA A t - c) by ring, abs_neg]; exact hnear) _ hρ
  have hy' : (((-y' : ℚ) : ℚ) : ℝ) = -(y' : ℝ) := by push_cast; rfl
  have hyc : |(((-y' : ℚ) : ℚ) : ℝ) - c| < ε := by
    rw [hy']
    have h7 := abs_add_le (hgtA A t - c) (-((y' : ℝ) - -hgtA A t))
    rw [abs_neg, show hgtA A t - c + -((y' : ℝ) - -hgtA A t) = -(y' : ℝ) - c by ring] at h7
    linarith
  have hready : ((stp p I c ε).word p.q (-(((-y' : ℚ) : ℚ) : ℝ)) 0).ready := by rw [hy', neg_neg]; exact h2
  refine ⟨-y', a', b', ⟨e0, e1, e2, hyc, stp_word (I := I) hp c ε _ ▸ hready⟩, hu.1.trans_lt h3, h4, h5, ?_⟩
  have h8 := edgeLine_ofS (hGl (-y') ⟨e0, e1, by linarith, hyc, hready⟩) he
  rw [h8, hy', neg_neg]
  have h9 := N60_1Fin.subarc_map h6 (f := rot) continuous_rot.continuousOn
  have hcont : ContinuousOn (fun s : ℝ => pt ((halfPass A).pos (a' + (b' - a') * s))) unitInterval :=
    (OnePoint.continuous_coe.comp (continuous_const.mul (g.proper.cont.comp (by fun_prop)))).continuousOn
  rw [N5_2.map_ofFun hcont continuous_rot] at h9
  have h10 : Curve.ofFun (rot ∘ fun s : ℝ => pt ((halfPass A).pos (a' + (b' - a') * s))) = A.part a' b' := by
    refine N6_3.ofFun_congr fun s hs => ?_
    have h11 : a' + (b' - a') * s ∈ Icc a' b' := ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
    show rot (pt (Complex.I * N79_1Cross.ext A (a' + (b' - a') * s))) = A.run _
    rw [rot_pt, ← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
    exact g.pt_ext (hIcc ((hu0.trans h3).le.trans h11.1) (h11.2.trans h5.le))
  rw [h10] at h9
  exact h9

end IGBlueprint.Lib.N79_1Trw
