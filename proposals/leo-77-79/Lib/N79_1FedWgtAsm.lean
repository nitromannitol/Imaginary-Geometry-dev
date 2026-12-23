import IGBlueprint.Lib.N79_1FedWgtHld
import IGBlueprint.Lib.N79_1FedMis
import IGBlueprint.Lib.N79_1FedRepJoi
import IGBlueprint.Lib.N79_1FedStyEnd
import IGBlueprint.Lib.N79_1CloChg

/-!
# `follows_edge` of node 79.1: `RepeatStep` without the exact `WeightStep`, and `WeightStep` from `RepeatStep`

`repeat_of_hold`: `RepeatStep` from `TurnStep`, `WeightHold`, `HitStep`, `StayInStep`, `StayRepeatStep`. At the first bad contact the absolute heights of the
path are known before the contact, so that `WeightHold` is enough. `weightStep_of_repeat`: a contact lies in a small half disc in which a line starts, so
the data there are between the critical heights.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1FedWgt

open IGBlueprint IGBlueprint.QLines IGBlueprint.Lib.N79_1Fed
open IGBlueprint.Lib.N79_1PosSta (jumps edgeSteps_spec height_const)
open IGBlueprint.Lib.N79_1RulCal (Hold exists_runs)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

variable {p : PairParameters} {I : AnnularCut} {x r t : ℝ} {R : Radial} {A : Curve} {h : Fld I.window}

/-- **`JoinStep` at a first bad contact**, as `N79_1Fed.join_first`, with the data at a contact taken from the arc before it. -/
theorem join_first_hold (hI : I.marked) (hA : RefLine I x R A) (ht : t ∈ Ioo (0:ℝ) 1) (hb : A.run t ∈ I.base) (hr : 0 < r) (hrm : r ≤ mid I x)
    (h0 : ∀ t' ∈ Ico (0:ℝ) t, A.run t' ∈ I.base → EdgeAt p I h A t' (mid I x))
    (k1 : ∀ t ∈ Ioo (0:ℝ) 1, (∀ t' ∈ Ico (0:ℝ) t, A.run t' ∈ I.base → EdgeAt p I h A t' (mid I x)) →
      ∀ u ∈ Ioo (0:ℝ) t, A.run u ∈ I.strip → Hold p I false A h u 0)
    (k2 : (∀ t ∈ Ioo (0:ℝ) 1, A.run t ∈ I.base → hgtA A t ∉ jumps I) ∧ ∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 → ∃ s ∈ Ioo u v, A.run s ∈ I.strip)
    (k4 : ∀ c ε : ℚ, 0 < ε → 2 * (ε : ℝ) < min π I.modulus → (ε : ℝ) < mid I x →
      ∀ a t : ℝ, 0 < a → a < t → t < 1 → A.run t ∈ I.base → (∀ u ∈ Ico a t, A.run u ∈ I.strip) → (∀ u ∈ Icc a t, A.run u ∈ N79_1Fed.disc c ε) →
      (∀ u ∈ Ico a t, Hold p I false A h u 0) → hgtA A t ∉ jumps I →
      ∃ (y : ℚ) (a' b' : ℝ), OkT p I (mid I x) c ε y ∧ a < a' ∧ a' < b' ∧ b' < t ∧ (A.part a' b').subarc (I.edgeLine p false c ε y h)) :
    ∃ (c ε y : ℚ) (a b : ℝ), OkT p I r c ε y ∧ 0 < a ∧ a < b ∧ b < t ∧ (∀ u ∈ Icc a t, A.run u ∈ N79_1Fed.disc c ε) ∧
      (A.part a b).subarc (I.edgeLine p false c ε y h) := by
  have hc := N17_2Window.continuous_run A
  obtain ⟨c, ε, e1, e2, e3, e4⟩ := exists_disc hI hb hr
  obtain ⟨d, hd, hball⟩ := Metric.isOpen_iff.1 ((isOpen_disc c ε).preimage hc) t e4
  obtain ⟨a, ha, has⟩ := k2.2 (max 0 (t - d)) t (le_max_left _ _) (max_lt ht.1 (by linarith)) ht.2.le
  have ha0 : 0 < a := (le_max_left _ _).trans_lt ha.1
  have had : t - d < a := (le_max_right _ _).trans_lt ha.1
  have hin : ∀ u ∈ Icc a t, A.run u ∈ N79_1Fed.disc c ε := fun u hu => hball (by
    rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hu.1, hu.2])
  -- the first contact after `a`
  set S : Set ℝ := Icc a t ∩ A.run ⁻¹' (I.strip)ᶜ with hS
  have hSc : IsClosed S := isClosed_Icc.inter ((isOpen_strip I).isClosed_compl.preimage hc)
  have hSn : S.Nonempty := ⟨t, ⟨ha.2.le, le_rfl⟩, fun h' => strip_base h' hb⟩
  have hSb : BddBelow S := ⟨a, fun u hu => hu.1.1⟩
  have h1 := hSc.csInf_mem hSn hSb
  set t₁ := sInf S with ht₁
  have hat : a < t₁ := lt_of_le_of_ne h1.1.1 fun e => h1.2 (show A.run t₁ ∈ I.strip by rw [← e]; exact has)
  have h11 : t₁ < 1 := h1.1.2.trans_lt ht.2
  have hstrip : ∀ u ∈ Ico a t₁, A.run u ∈ I.strip := fun u hu => by
    by_contra hn
    exact absurd (csInf_le hSb (show u ∈ S from ⟨⟨hu.1, hu.2.le.trans h1.1.2⟩, hn⟩)) (not_le.2 hu.2)
  have hbase : A.run t₁ ∈ I.base := (line_mem hA ⟨(ha0.trans hat).le, h11.le⟩).resolve_left h1.2
  have h1I : t₁ ∈ Ioo (0:ℝ) 1 := ⟨ha0.trans hat, h11⟩
  have hj := k2.1 t₁ h1I hbase
  obtain ⟨y, a', b', b1, b2, b3, b4, b5⟩ := k4 c ε e1 e2 (e3.trans_le hrm) a t₁ ha0 hat h11 hbase hstrip
    (fun u hu => hin u ⟨hu.1, hu.2.trans h1.1.2⟩)
    (fun u hu => k1 t ht h0 u ⟨ha0.trans_le hu.1, hu.2.trans_le h1.1.2⟩ (hstrip u hu)) hj
  exact ⟨c, ε, y, a', b', ⟨b1.pos, b1.small, e3, b1.near, b1.ready⟩, ha0.trans b2, b3, b4.trans_le h1.1.2,
    fun u hu => hin u ⟨b2.le.trans hu.1, hu.2⟩, b5⟩

/-- **`RepeatStep` from the finer parts**, as `N79_1Fed.repeat_of`, without the exact text of `WeightStep`. -/
theorem repeat_of_hold (hT : TurnStep) (hW : WeightHold) (hH : HitStep) (h1 : StayInStep) (h3 : StayRepeatStep) : RepeatStep := by
  intro p I hp hI hs ht x hx L hL r hr
  have hmid : 0 < mid I x := by unfold mid; linarith [hx.1, hx.2]
  set r₀ := min r (mid I x) with hr₀
  have hr0 : 0 < r₀ := lt_min hr hmid
  have hrm : r₀ ≤ mid I x := min_le_right _ _
  filter_upwards [zeroStep p I hp hI hs ht x hx L hL r₀ hr0, freshStep p I hp hI hs ht x hx L hL r₀ hr0, hT p I hp hI hs ht x hx L hL,
    N79_1FedMis.missStep p I hp hI hs ht x hx L hL, hW p I hp hI hs ht x hx L hL, hH p I hp hI hs ht x hx L hL, h1 p I hp hI hs ht x hx L hL,
    stayFreshStep p I hp hI hs ht x hx L hL, h3 p I hp hI hs ht x hx L hL] with y z0 z1 k1 k2 k3 k4 m1 m2 m3 A hA h hh
  suffices key : ∀ t ∈ Ico (0:ℝ) 1, A.run t ∈ I.base → EdgeAt p I h A t r₀ from
    fun t htt hb _ => (key t htt hb).mono (min_le_left _ _)
  have hstay : ∀ c ε y : ℚ, OkT p I (mid I x) c ε y → ∀ a t : ℝ, 0 < a → a < t → t < 1 → A.run t ∈ N79_1Fed.disc c ε →
      (A.part a t).subarc (I.edgeLine p false c ε y h) → ∃ b, t < b ∧ b < 1 ∧ (A.part a b).subarc (I.edgeLine p false c ε y h) := by
    intro c ε y hO a u ha hau hu hd hsub
    rcases line_mem hA ⟨(ha.trans hau).le, hu.le⟩ with h9 | h9
    · exact m1 A hA h hh c ε y hO a u ha hau hu h9 hd hsub
    · by_cases hf : Fresh A u
      · exact m2 A hA h hh c ε y hO a u ha hau hu ⟨h9, hf⟩ hd hsub
      · exact m3 A hA h hh c ε y hO a u ha hau hu ⟨h9, hf⟩ hd hsub
  -- the first bad contact
  by_contra hcon
  push Not at hcon
  set B : Set ℝ := {t | t ∈ Ico (0:ℝ) 1 ∧ A.run t ∈ I.base ∧ ¬ EdgeAt p I h A t r₀} with hB
  have hBn : B.Nonempty := by obtain ⟨t, a1, a2, a3⟩ := hcon; exact ⟨t, a1, a2, a3⟩
  have hBb : BddBelow B := ⟨0, fun t ht => ht.1.1⟩
  set T := sInf B with hTd
  have hT0 : 0 ≤ T := le_csInf hBn fun t ht => ht.1.1
  have hT1 : T < 1 := by obtain ⟨t, ht⟩ := hBn; exact (csInf_le hBb ht).trans_lt ht.1.2
  have hbefore : ∀ t ∈ Ico (0:ℝ) T, A.run t ∈ I.base → EdgeAt p I h A t r₀ := fun t ht hb => by
    by_contra hn
    exact absurd (csInf_le hBb (show t ∈ B from ⟨⟨ht.1, ht.2.trans hT1⟩, hb, hn⟩)) (not_le.2 ht.2)
  have hclose : ∀ d > T, ∃ t ∈ B, t < d := fun d hd => exists_lt_of_csInf_lt hBn hd
  have hTb : A.run T ∈ I.base := by
    refine (line_mem hA ⟨hT0, hT1.le⟩).resolve_left fun hst => ?_
    obtain ⟨d, hd, hball⟩ := Metric.isOpen_iff.1 ((isOpen_strip I).preimage (N17_2Window.continuous_run A)) T hst
    obtain ⟨t, htB, htd⟩ := hclose (T + d) (by linarith)
    refine strip_base (hball ?_) htB.2.1
    have := csInf_le hBb htB
    rw [mem_ball, Real.dist_eq, abs_of_nonneg (by linarith)]; linarith
  by_cases hTE : EdgeAt p I h A T r₀
  · rcases hT0.eq_or_lt with e | hTp
    · obtain ⟨d, hd, hfr⟩ := fresh_start hA
      obtain ⟨t, htB, htd⟩ := hclose d (by rw [← e]; exact hd)
      have htp : 0 < t := lt_of_le_of_ne htB.1.1 fun e' => htB.2.2 (by rw [← e', e]; exact hTE)
      exact htB.2.2 (z1 A hA h hh t htB.1 htB.2.1 ⟨htp, hfr t ⟨htp, htd⟩ htB.1.2⟩)
    · obtain ⟨b, hb, hE⟩ := hTE.after hTp
      obtain ⟨t, htB, htd⟩ := hclose b hb
      have hTt : T < t := lt_of_le_of_ne (csInf_le hBb htB) fun e => htB.2.2 (e ▸ hTE)
      exact htB.2.2 (hE t ⟨hTt, htd⟩)
  · have hTp : 0 < T := lt_of_le_of_ne hT0 fun e => hTE (z0 A hA h hh T ⟨hT0, hT1⟩ hTb e.symm)
    have hTI : T ∈ Ioo (0:ℝ) 1 := ⟨hTp, hT1⟩
    exact hTE (edge_of_join hTI hrm (join_first_hold hI hA hTI hTb hr0 hrm (fun t ht hb => (hbefore t ht hb).mono hrm)
      (k1 A hA h hh) (k2 A hA h hh) fun c ε q1 q2 q3 a t q4 q5 q6 q7 q8 q9 q10 q11 =>
        k4 A hA h hh c ε q1 q2 q3 a t q4 q5 q6 q7 q8 q9 q10 q11 (k3 A hA h hh c ε q1 q2 q3 a t q4 q5 q6 q7 q8 q9 q10 q11)) hstay)

/-- **A line starts only where the data are between the critical heights.** -/
theorem data_of_ready (hp : p.good) {c ε y s : ℝ} {d : ℝ} (hd : ∀ z, |z - s| < d → I.leftHeight p z = I.leftHeight p s)
    (hε : 0 < ε) (h1 : |y - c| < ε) (h2 : |s - c| < ε) (h3 : 2 * ε < d) (hW : ((I.edgeSteps p c ε).word p.q (-y) 0).ready) :
    |I.leftHeight p s + π * chi p.q / 2| < lam p.q := by
  obtain ⟨hv, hval⟩ := edgeSteps_spec p I c ε
  have hy := abs_lt.1 h1
  have hs' := abs_lt.1 h2
  have hN : ∀ᶠ z in 𝓝 (-y), z ∉ (I.edgeSteps p c ε).changes → (I.edgeSteps p c ε).value z = I.leftHeight p s + π * chi p.q / 2 := by
    have hys : |y - s| < d := by rw [abs_lt]; constructor <;> linarith
    have h5 := abs_lt.1 hys
    filter_upwards [Ioo_mem_nhds (show -(c + 2 * ε) < -y by linarith) (show -y < -(c - 2 * ε) by linarith),
      Ioo_mem_nhds (show -(s + d) < -y by linarith) (show -y < -(s - d) by linarith)] with z g1 g2 g3
    rw [hval z g3, min_eq_right (by linarith [g1.1]), max_eq_right (by linarith [g1.2]),
      hd (-z) (by rw [abs_lt]; constructor <;> linarith [g2.1, g2.2])]
  have eL : N5_2Fin.limL (I.edgeSteps p c ε).value (-y) = I.leftHeight p s + π * chi p.q / 2 := by
    obtain ⟨z, ⟨g1, g2⟩, g3⟩ := ((N5_2Fin.eventually_limL hv (-y)).and (hN.filter_mono nhdsWithin_le_nhds)).exists
    rw [← g2, g3 g1]
  have eR : N5_2Fin.limR (I.edgeSteps p c ε).value (-y) = I.leftHeight p s + π * chi p.q / 2 := by
    obtain ⟨z, ⟨g1, g2⟩, g3⟩ := ((N5_2Fin.eventually_limR hv (-y)).and (hN.filter_mono nhdsWithin_le_nhds)).exists
    rw [← g2, g3 g1]
  have h6 := (N79_1Clo.ready_iff_lims hp.1.1 hv (-y) 0).1 hW
  rw [eL, eR, zero_mul, add_zero] at h6
  exact abs_lt.2 ⟨h6.2, h6.1⟩

/-- **`WeightStep` from `RepeatStep`.** -/
theorem weightStep_of_repeat (hR : RepeatStep) : WeightStep := by
  intro p I hp hI hs ht x hx L hL
  have hmid : 0 < mid I x := by unfold mid; linarith [hx.1, hx.2]
  have hrad : ∀ n : ℕ, 0 < min (1 / ((n:ℝ) + 1)) (mid I x) := fun n => lt_min (by positivity) hmid
  filter_upwards [ae_all_iff.2 fun n : ℕ => hR p I hp hI hs ht x hx L hL _ (hrad n), ae_all_iff.2 fun n : ℕ => freshStep p I hp hI hs ht x hx L hL _ (hrad n),
    edged_all hp hI hs ht hx hL] with z k1 k2 k3 A hA h hh t htt hb hj
  obtain ⟨d, hd, hball⟩ := Metric.eventually_nhds_iff.1 (height_const p I hj)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hd)
  have hE : EdgeAt p I h A t (min (1 / ((n:ℝ) + 1)) (mid I x)) := by
    by_cases hf : Fresh A t
    · exact k2 n A hA h hh t ⟨htt.1.le, htt.2⟩ hb ⟨htt.1, hf⟩
    · exact k1 n A hA h hh t ⟨htt.1.le, htt.2⟩ hb ⟨htt.1, hf⟩
  obtain ⟨c, ε, y, a, b, e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := hE
  have hε : (0:ℝ) < ε := by exact_mod_cast e1
  have hεd : 2 * (ε : ℝ) < d := by linarith [e3.trans_le (min_le_left _ _)]
  rcases e5 with ⟨h0, -⟩ | ⟨ha, hat, y, rfl⟩
  · exact absurd h0 htt.1.ne'
  have hE := k3 h hh c ε y e1 e2 (e3.trans_le (min_le_right _ _)) e4 (.inr ⟨y, rfl⟩) e6
  obtain ⟨g, Y, κ, -, -, R⟩ := exists_runs hA.1 ha.le (hat.trans e7) e8 hE e9
  have htI : t ∈ Ico a b := ⟨hat.le, e7⟩
  have h1 := R.pos t htI
  have h2 := (R.near t htI).2
  have h3 : N79_1Cross.ext A t = value (A.run t) := by
    unfold N79_1Cross.ext; rw [ite_eq_right (not_lt.2 htt.1.le), ite_eq_left htt.2.le]
  -- the contact lies in the half disc
  have hre : (value (A.run t)).re = 0 := by obtain ⟨w, w1, w2⟩ := hb; rw [← w2]; exact w1
  have hnear : |hgtA A t - c| < ε := by
    refine lt_of_le_of_lt ?_ h2
    have e : value (Y.path.run (κ t)) + ((-(y : ℝ) : ℝ) : ℂ) = Complex.I * value (A.run t) := by
      rw [← h3, h1, ← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
    rw [e]
    have e' : (Complex.I * value (A.run t) + ((c : ℝ) : ℂ)).re = -(hgtA A t - c) := by
      unfold hgtA
      rw [Complex.add_re, Complex.I_mul_re, Complex.ofReal_re]; ring
    have := Complex.abs_re_le_norm (Complex.I * value (A.run t) + ((c : ℝ) : ℂ))
    rwa [e', abs_neg] at this
  exact data_of_ready hp (fun z hz => hball (by rw [Real.dist_eq]; exact hz)) hε e4 hnear hεd (by unfold AnnularCut.pathAngle at e6; exact e6)

/-- **`RepeatStep` from the open parts of the other workers.** `TurnStep` and `StayInStep` both come from `DiskFollowStep`. -/
theorem repeat_of_open (h1 : DiskFollowStep) (h2 : TailStep) (h3 : CornerStep) (h4 : StayRepeatStep) : RepeatStep :=
  repeat_of_hold (turnStep_of h1 transportStep) (weightHold_of h2) (hitStep_of h2 h3) (stayInStep_of_disk h1) h4

/-- **`WeightStep` from the open parts of the other workers.** -/
theorem weightStep_of (h1 : DiskFollowStep) (h2 : TailStep) (h3 : CornerStep) (h4 : StayRepeatStep) : WeightStep :=
  weightStep_of_repeat (repeat_of_open h1 h2 h3 h4)

end IGBlueprint.Lib.N79_1FedWgt
