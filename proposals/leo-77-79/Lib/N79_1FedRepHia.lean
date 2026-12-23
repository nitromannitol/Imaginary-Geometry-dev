import IGBlueprint.Lib.N79_1FedRepHit
import IGBlueprint.Lib.N79_1FedRdr

/-!
# `follows_edge` of node 79.1: `HitStep` from its parts

`hitStep_of : TailStep → CornerStep → HitStep`. The set of half-plane fields given to `TailStep` is the one where the statement of `CornerStep` holds for all
rational inner points and the functions of the edge lines read the lines of the field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Fed

open IGBlueprint IGBlueprint.QLines IGBlueprint.AnnularCut
open IGBlueprint.Lib.N79_1PosSta (jumps edgeSteps_spec height_const)
open IGBlueprint.Lib.N79_1RulCal (Hold)
open IGBlueprint.Lib.N79_1RulOrd (Graph full)
open IGBlueprint.Lib.N79_1Edge (rot rot_pt continuous_rot map_eq_rot)

/-- What `CornerStep` says about one field and one inner point. -/
def CornerAt (k : ℝ) (b : Steps) (z : ℂ) (G : HField) : Prop :=
  ∀ (v : Passage) (u t x₀ w c ε : ℝ), u < t → Icc u t ⊆ v.I → ContinuousOn v.pos (Icc u t) → v.pos t = x₀ → liftedSecants (Icc u t) v.pos v.arg →
    v.offset = 0 → Along k b G z v u t →
    ((∀ r ∈ Ico u t, v.arg r t ∈ Ioo (-π) 0) ∨ ∀ r ∈ Ico u t, v.arg r t ∈ Ioo π (2 * π)) →
    (∀ᶠ y in 𝓝 x₀, y ∉ b.changes → b.value y = w) → |w| < lam k → |x₀ + c| < ε → ∀ ρ : ℝ, 0 < ρ →
      ∃ (y : ℚ) (a' b' : ℝ), |(y : ℝ) - x₀| < ρ ∧ (b.word k y 0).ready ∧ u < a' ∧ a' < b' ∧ b' < t ∧
        (Curve.ofFun fun s => pt (v.pos (a' + (b' - a') * s))).subarc ((b.line k y 0 G).through (pt '' {ζ : ℂ | 0 ≤ ζ.im ∧ ‖ζ + c‖ < ε})ᶜ)

/-- The two functions of the edge line from the height `y` give the line of the half-plane field. -/
def LineRead (p : PairParameters) (I : AnnularCut) (c ε y : ℚ) (G : HField) : Prop :=
  Classical.epsilon (I.EdgeVersion p false c ε y) (restrictField (halfDisc c ε) G) =
      ((I.edgeSteps p c ε).line p.q (-(y : ℝ)) 0 G).through (pt '' {ζ : ℂ | 0 ≤ ζ.im ∧ ‖ζ + c‖ < ε})ᶜ ∧
    rdr p I c ε y (restrictField (halfDisc c ε) G) =
      ((I.edgeSteps p c ε).line p.q (-(y : ℝ)) 0 G).through (pt '' {ζ : ℂ | 0 ≤ ζ.im ∧ ‖ζ + c‖ < ε})ᶜ

/-- The good half-plane fields. -/
def goodSet (p : PairParameters) (I : AnnularCut) (c ε : ℚ) : Set HField :=
  {G | (∀ z ∈ H, ratPoint z → CornerAt p.q (I.edgeSteps p c ε) z G) ∧
    ∀ y : ℚ, OkT p I (ε + 1) c ε y → LineRead p I c ε y G}

theorem countable_rat : {z : ℂ | ratPoint z}.Countable := by
  refine (countable_range fun q : ℚ × ℚ => (q.1 : ℂ) + (q.2 : ℂ) * Complex.I).mono fun z hz => ?_
  obtain ⟨a, b, h⟩ := hz
  exact ⟨(a, b), h.symm⟩

theorem ae_goodSet (hC : CornerStep) (p : PairParameters) (I : AnnularCut) (c ε : ℚ) (hp : p.good) :
    ∀ᵐ G ∂(I.edgeSteps p c ε).law, G ∈ goodSet p I c ε := by
  have h1 : ∀ᵐ G ∂(I.edgeSteps p c ε).law, ∀ z ∈ {z : ℂ | ratPoint z}, z ∈ H → CornerAt p.q (I.edgeSteps p c ε) z G := by
    refine (ae_ball_iff countable_rat).2 fun z _ => ?_
    by_cases hz : z ∈ H
    · filter_upwards [hC p.q hp.1 _ (edgeSteps_spec p I c ε).1 z hz] with G hG _ using hG
    · exact Eventually.of_forall fun _ h => absurd h hz
  have e0 : pathAngle p false = 0 := rfl
  have h2 : ∀ᵐ G ∂(I.edgeSteps p c ε).law, ∀ y : ℚ, OkT p I (ε + 1) c ε y → LineRead p I c ε y G := by
    refine ae_all_iff.2 fun y => ?_
    by_cases hy : OkT p I (ε + 1) c ε y
    · have e1 := (version_spec hp hy).2
      have e2 := (rdr_reads hp hy).2
      filter_upwards [e1, e2] with G g1 g2 _
      rw [e0] at g1
      exact ⟨g1, g2⟩
    · exact Eventually.of_forall fun _ a => absurd a hy
  filter_upwards [h1, h2] with G g1 g2 using ⟨fun z hz hr => g1 z hr hz, g2⟩

/-- The edge line of a field in the half disc, from the line of the half-plane field. -/
theorem edgeLine_of {p : PairParameters} {I : AnnularCut} {c ε y : ℚ} {G : HField} {h : Fld I.window} (hr : LineRead p I c ε y G)
    (he : restrictField (halfDisc c ε) G = I.edgeField p h c ε) :
    I.edgeLine p false c ε y h = (((I.edgeSteps p c ε).line p.q (-(y : ℝ)) 0 G).through (pt '' {ζ : ℂ | 0 ≤ ζ.im ∧ ‖ζ + c‖ < ε})ᶜ).map rot := by
  obtain ⟨h1, h2⟩ := hr
  rw [he] at h1 h2
  rw [← h1]
  by_cases hin : (Classical.epsilon (I.EdgeVersion p false c ε y) (I.edgeField p h c ε)).trace ⊆ pt '' closedBall (-((c : ℝ) : ℂ)) ε
  · exact map_eq_rot fun t ht => N79_1Edge.ne_infty_of_mem (hin ⟨t, ht, rfl⟩)
  · have h3 : Classical.epsilon (I.EdgeVersion p false c ε y) (I.edgeField p h c ε) = Curve.const (pt 0) := by
      rw [h1, ← h2]; unfold rdr; rw [ite_eq_right hin]
    refine map_eq_rot fun t ht => ?_
    have h4 : (Classical.epsilon (I.EdgeVersion p false c ε y) (I.edgeField p h c ε)).run t = pt 0 := by
      have h5 : (Curve.const (pt 0)).run t ∈ (Curve.const (pt 0)).trace := ⟨t, ht, rfl⟩
      rw [DefectA06.trace_const] at h5; rw [h3]; exact h5
    exact fun e => OnePoint.coe_ne_infty _ (h4.symm.trans e)

/-- **`HitStep` from its parts.** -/
theorem hitStep_of (hT : TailStep) (hC : CornerStep) : HitStep := by
  intro p I hp hI hs ht x hx L hL
  filter_upwards [hT goodSet (fun p I c ε hp _ => ae_goodSet hC p I c ε hp) p I hp hI hs ht x hx L hL] with y hy A hA h hh
  intro c ε e0 e1 e2 a t ha hat ht1 hb hin hdisc hold hj hw
  obtain ⟨G, ⟨hG, hGl⟩, he, z, hz, hzr, u, hu, hal⟩ := hy A hA h hh c ε e0 e1 e2 a t ha hat ht1 hb hin hdisc hold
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
  have hdata : ∀ᶠ y in 𝓝 (-hgtA A t), y ∉ (I.edgeSteps p c ε).changes →
      (I.edgeSteps p c ε).value y = I.leftHeight p (hgtA A t) + π * chi p.q / 2 := by
    have h1 : ∀ᶠ y in 𝓝 (-hgtA A t), I.leftHeight p (-y) = I.leftHeight p (hgtA A t) :=
      (continuous_neg.tendsto' (-hgtA A t) (hgtA A t) (neg_neg _)).eventually (height_const p I hj)
    filter_upwards [h1, Ioo_mem_nhds (show -(c + 2 * ε : ℝ) < -hgtA A t by linarith) (show -hgtA A t < -(c - 2 * ε : ℝ) by linarith)] with y h2 h3 h4
    rw [(edgeSteps_spec p I c ε).2 y h4, min_eq_right (by linarith [h3.1]), max_eq_right (by linarith [h3.2]), h2]
  have hρ : 0 < ε - |hgtA A t - c| := by linarith
  obtain ⟨y', a', b', h1, h2, h3, h4, h5, h6⟩ := hG z hz hzr (halfPass A) u t (-hgtA A t) (I.leftHeight p (hgtA A t) + π * chi p.q / 2) c ε hu.2
    (fun _ _ => trivial) ((continuous_const.mul g.proper.cont).continuousOn) hx0 hlift rfl hal hturn hdata hw
    (by rw [show -hgtA A t + c = -(hgtA A t - c) by ring, abs_neg]; exact hnear) _ hρ
  have hy' : (((-y' : ℚ) : ℚ) : ℝ) = -(y' : ℝ) := by push_cast; rfl
  have hyc : |(((-y' : ℚ) : ℚ) : ℝ) - c| < ε := by
    rw [hy']
    have h7 := abs_add_le (hgtA A t - c) (-((y' : ℝ) - -hgtA A t))
    rw [abs_neg, show hgtA A t - c + -((y' : ℝ) - -hgtA A t) = -(y' : ℝ) - c by ring] at h7
    linarith
  have hready : ((I.edgeSteps p c ε).word p.q (-(((-y' : ℚ) : ℚ) : ℝ)) 0).ready := by rw [hy', neg_neg]; exact h2
  refine ⟨-y', a', b', ⟨e0, e1, e2, hyc, hready⟩, hu.1.trans_lt h3, h4, h5, ?_⟩
  have h8 := edgeLine_of (hGl (-y') ⟨e0, e1, by linarith, hyc, hready⟩) he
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

end IGBlueprint.Lib.N79_1Fed
