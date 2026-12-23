import IGBlueprint.Lib.N79_1FedSrpAsm
import IGBlueprint.Lib.N79_1FedLast

/-!
# `follows_edge` of node 79.1 from the parts of the stay at a repeated contact

`follows_edge_of_four : DiskFollowStep → TurnAfter → RawSide → TurnSide → PathSide → follows_edge`, word by word.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Fed

open IGBlueprint IGBlueprint.QLines
open IGBlueprint.Lib.N79_1FedWgt (WeightHold)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

variable {p : PairParameters} {I : AnnularCut} {x r t : ℝ} {A : Curve} {h : Fld I.window}

/-- **From the join to the edge clause**, as `edge_of_join`, with the stay only up to the time `t`. -/
theorem edge_of_join_le (ht : t ∈ Ioo (0:ℝ) 1) (hrm : r ≤ mid I x)
    (k0 : ∃ (c ε y : ℚ) (a b : ℝ), OkT p I r c ε y ∧ 0 < a ∧ a < b ∧ b < t ∧ (∀ u ∈ Icc a t, A.run u ∈ disc c ε) ∧
      (A.part a b).subarc (I.edgeLine p false c ε y h))
    (k : ∀ c ε y : ℚ, OkT p I (mid I x) c ε y → ∀ a u : ℝ, 0 < a → a < u → u < 1 → u ≤ t → A.run u ∈ disc c ε →
      (A.part a u).subarc (I.edgeLine p false c ε y h) → ∃ b, u < b ∧ b < 1 ∧ (A.part a b).subarc (I.edgeLine p false c ε y h)) :
    EdgeAt p I h A t r := by
  obtain ⟨c, ε, y', a, b, hO, ha, hab, hbt, hin, hsub⟩ := k0
  have hO' : OkT p I (mid I x) c ε y' := ⟨hO.pos, hO.small, hO.lt.trans_le hrm, hO.near, hO.ready⟩
  have h1 : (A.part a t).subarc (I.edgeLine p false c ε y' h) := go_through hab hbt.le hsub fun u h4 h5 h6 => by
    obtain ⟨b', m1, -, m2⟩ := k c ε y' hO' a u ha h4 (h5.trans ht.2) h5.le (hin u ⟨h4.le, h5.le⟩) h6
    exact ⟨b', m1, m2⟩
  obtain ⟨b', m1, m2, m3⟩ := k c ε y' hO' a t ha (hab.trans hbt) ht.2 le_rfl (hin t ⟨(hab.trans hbt).le, le_rfl⟩) h1
  exact ⟨c, ε, y', a, b', hO.pos, hO.small, hO.lt, hO.near, .inr ⟨ha, hab.trans hbt, y', rfl⟩,
    by unfold AnnularCut.pathAngle; exact hO.ready, m1, m2, m3⟩

/-- **`RepeatStep` from the finer parts**, as `N79_1FedWgt.repeat_of_hold`, with the stay at a repeated contact only where all contacts before are good. -/
theorem repeat_of_stayHold (hT : TurnStep) (hW : WeightHold) (hH : HitStep) (h1 : StayInStep) (h3 : StayRepeatHold) : RepeatStep := by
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
  have hstay : ∀ c ε y : ℚ, OkT p I (mid I x) c ε y → ∀ a t : ℝ, 0 < a → a < t → t < 1 → t ≤ T → A.run t ∈ N79_1Fed.disc c ε →
      (A.part a t).subarc (I.edgeLine p false c ε y h) → ∃ b, t < b ∧ b < 1 ∧ (A.part a b).subarc (I.edgeLine p false c ε y h) := by
    intro c ε y hO a u ha hau hu huT hd hsub
    rcases line_mem hA ⟨(ha.trans hau).le, hu.le⟩ with h9 | h9
    · exact m1 A hA h hh c ε y hO a u ha hau hu h9 hd hsub
    · by_cases hf : Fresh A u
      · exact m2 A hA h hh c ε y hO a u ha hau hu ⟨h9, hf⟩ hd hsub
      · exact m3 A hA h hh c ε y hO a u ha hau hu h9 hf (fun t' ht' hb' => (hbefore t' ⟨ht'.1, ht'.2.trans_le huT⟩ hb').mono hrm) hd hsub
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
    exact hTE (edge_of_join_le hTI hrm (N79_1FedWgt.join_first_hold hI hA hTI hTb hr0 hrm (fun t ht hb => (hbefore t ht hb).mono hrm)
      (k1 A hA h hh) (k2 A hA h hh) fun c ε q1 q2 q3 a t q4 q5 q6 q7 q8 q9 q10 q11 =>
        k4 A hA h hh c ε q1 q2 q3 a t q4 q5 q6 q7 q8 q9 q10 q11 (k3 A hA h hh c ε q1 q2 q3 a t q4 q5 q6 q7 q8 q9 q10 q11)) hstay)

/-- **`RepeatStep`** from the followed line in a disk and the stay at a repeated contact before which all contacts are good. -/
theorem repeatStep_of_stay (h1 : DiskFollowStep) (h4 : StayRepeatHold) : RepeatStep :=
  repeat_of_stayHold (turnStep_of h1 transportStep) (N79_1FedWgt.weightHold_of (tailStep_of h1))
    (N79_1FedFil.hitStep_of_pock h1 N79_1FedRch.pockStep) (stayInStep_of_disk h1) h4

/-- **`follows_edge`, word by word**, from the followed line in a disk and the four parts. -/
theorem follows_edge_of_four (h0 : DiskFollowStep) (h1 : TurnAfter) (h2 : RawSide) (h3 : TurnSide) (h4 : PathSide) :
    type_of% @QLines.follows_edge :=
  follows_edge_of (repeatStep_of_stay h0 (stayHold_of h1 h2 h3 h4))

end IGBlueprint.Lib.N79_1Fed
