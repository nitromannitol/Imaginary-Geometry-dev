import IGBlueprint.Lib.N79_1FedSndPts
import IGBlueprint.Lib.N79_1FedWgtAsm

/-!
# Node 79.1: `FollowsEdgeAt s` from its parts

`followsEdgeAt_of`: the argument of the first bad contact (`N79_1Fed.repeat_of_stayHold`) for either line. `HitAt` gives a line of the edge which the path joins before the contact,
the three `Stay…` parts keep the path on it up to the contact and a bit longer.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1FedSnd

open IGBlueprint IGBlueprint.QLines
open IGBlueprint.Lib.N79_1Fed (Fresh hgtA isOpen_strip isOpen_disc strip_base exists_disc go_through)
open IGBlueprint.Lib.N79_1PosSta (jumps)
open IGBlueprint.Lib.N79_1RulCal (Hold)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

variable {s : Bool} {p : PairParameters} {I : AnnularCut} {x r r' t : ℝ} {R : Radial} {A : Curve} {h : Fld I.window}

theorem line_mem (hA : RefLineAt I x R s A) (ht : t ∈ Icc (0:ℝ) 1) : A.run t ∈ I.strip ∨ A.run t ∈ I.base := hA.2.2.2.1 ⟨t, ht, rfl⟩

theorem line_pt (hA : RefLineAt I x R s A) (ht : t ∈ Icc (0:ℝ) 1) : A.run t = pt (value (A.run t)) := by
  rcases line_mem hA ht with ⟨w, -, e⟩ | ⟨w, -, e⟩ <;> rw [← e] <;> rfl

theorem EdgeAtS.mono (h1 : EdgeAtS s p I h A t r) (hr : r ≤ r') : EdgeAtS s p I h A t r' := by
  obtain ⟨c, ε, y, a, b, a1, a2, a3, a4⟩ := h1
  exact ⟨c, ε, y, a, b, a1, a2, a3.trans_le hr, a4⟩

/-- At the contacts shortly after an edge clause the clause holds too. -/
theorem EdgeAtS.after (h1 : EdgeAtS s p I h A t r) (ht : 0 < t) : ∃ b, t < b ∧ ∀ u ∈ Ioo t b, EdgeAtS s p I h A u r := by
  obtain ⟨c, ε, y, a, b, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := h1
  rcases a5 with ⟨h, -⟩ | ⟨h, h', hy⟩
  · exact absurd h ht.ne'
  · exact ⟨b, a7, fun u hu => ⟨c, ε, y, a, b, a1, a2, a3, a4, .inr ⟨h, h'.trans hu.1, hy⟩, a6, hu.2, a8, a9⟩⟩

/-- Shortly after the start all contacts are fresh. -/
theorem fresh_start (hA : RefLineAt I x R s A) : ∃ d > 0, ∀ u ∈ Ioo (0:ℝ) d, u < 1 → Fresh A u := by
  have hc := N17_2Window.continuous_run A
  have h0 := line_pt hA (t := 0) ⟨le_rfl, zero_le_one⟩
  have ho : IsOpen (pt '' ball (value (A.run 0)) 1) := OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball
  have h00 : A.run 0 ∈ pt '' ball (value (A.run 0)) (1:ℝ) := ⟨value (A.run 0), mem_ball_self one_pos, h0.symm⟩
  obtain ⟨d, hd, hball⟩ := Metric.isOpen_iff.1 (ho.preimage hc) 0 h00
  have hnear : ∀ u, 0 ≤ u → u < d → ‖value (A.run u) - value (A.run 0)‖ < 1 := fun u h1 h2 => by
    obtain ⟨w, hw, e⟩ : A.run u ∈ pt '' ball (value (A.run 0)) 1 := hball (show u ∈ ball (0:ℝ) d by rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg h1]; exact h2)
    rw [show value (A.run u) = w by rw [← e]; rfl]
    exact mem_ball_iff_norm.1 hw
  refine ⟨d, hd, fun u hu hu1 t' ht' k e => ?_⟩
  have hI : t' ∈ Icc (0:ℝ) 1 := ⟨ht'.1, (ht'.2.trans hu1).le⟩
  have e1 : value (A.run t') = value (A.run u) + (k * (2 * π) : ℝ) * Complex.I := by rw [e]; rfl
  have h1 := hnear t' ht'.1 (ht'.2.trans hu.2)
  have h2 := hnear u hu.1.le hu.2
  have h3 : ‖((k * (2 * π) : ℝ) : ℂ) * Complex.I‖ < 2 := by
    have e2 : ((k * (2 * π) : ℝ) : ℂ) * Complex.I = (value (A.run t') - value (A.run 0)) - (value (A.run u) - value (A.run 0)) := by rw [e1]; ring
    rw [e2]; exact (norm_sub_le _ _).trans_lt (by linarith)
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos Real.two_pi_pos] at h3
  have hk : k = 0 := by
    by_contra hne
    have h5 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hne
    nlinarith [Real.pi_gt_three]
  rw [hk] at e1
  have e3 : A.run t' = A.run u := by rw [line_pt hA hI, e1, line_pt hA ⟨hu.1.le, hu1.le⟩]; simp
  exact absurd (hA.1 hI ⟨hu.1.le, hu1.le⟩ e3) ht'.2.ne

/-- **`JoinStep` at a first bad contact**, as `N79_1Fed.join_first`, with the data at a contact taken from the arc before it. -/
theorem join_first_hold (hI : I.marked) (hA : RefLineAt I x R s A) (ht : t ∈ Ioo (0:ℝ) 1) (hb : A.run t ∈ I.base) (hr : 0 < r) (hrm : r ≤ mid I x)
    (h0 : ∀ t' ∈ Ico (0:ℝ) t, A.run t' ∈ I.base → EdgeAtS s p I h A t' (mid I x))
    (k1 : ∀ t ∈ Ioo (0:ℝ) 1, (∀ t' ∈ Ico (0:ℝ) t, A.run t' ∈ I.base → EdgeAtS s p I h A t' (mid I x)) →
      ∀ u ∈ Ioo (0:ℝ) t, A.run u ∈ I.strip → Hold p I s A h u 0)
    (k2 : (∀ t ∈ Ioo (0:ℝ) 1, A.run t ∈ I.base → hgtA A t ∉ jumps I) ∧ ∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 → ∃ s ∈ Ioo u v, A.run s ∈ I.strip)
    (k4 : ∀ c ε : ℚ, 0 < ε → 2 * (ε : ℝ) < min π I.modulus → (ε : ℝ) < mid I x →
      ∀ a t : ℝ, 0 < a → a < t → t < 1 → A.run t ∈ I.base → (∀ u ∈ Ico a t, A.run u ∈ I.strip) → (∀ u ∈ Icc a t, A.run u ∈ N79_1Fed.disc c ε) →
      (∀ u ∈ Ico a t, Hold p I s A h u 0) → hgtA A t ∉ jumps I →
      ∃ (y : ℚ) (a' b' : ℝ), OkAt s p I (mid I x) c ε y ∧ a < a' ∧ a' < b' ∧ b' < t ∧ (A.part a' b').subarc (I.edgeLine p s c ε y h)) :
    ∃ (c ε y : ℚ) (a b : ℝ), OkAt s p I r c ε y ∧ 0 < a ∧ a < b ∧ b < t ∧ (∀ u ∈ Icc a t, A.run u ∈ N79_1Fed.disc c ε) ∧
      (A.part a b).subarc (I.edgeLine p s c ε y h) := by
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

/-- **From the join to the edge clause**, as `edge_of_join`, with the stay only up to the time `t`. -/
theorem edge_of_join_le (ht : t ∈ Ioo (0:ℝ) 1) (hrm : r ≤ mid I x)
    (k0 : ∃ (c ε y : ℚ) (a b : ℝ), OkAt s p I r c ε y ∧ 0 < a ∧ a < b ∧ b < t ∧ (∀ u ∈ Icc a t, A.run u ∈ N79_1Fed.disc c ε) ∧
      (A.part a b).subarc (I.edgeLine p s c ε y h))
    (k : ∀ c ε y : ℚ, OkAt s p I (mid I x) c ε y → ∀ a u : ℝ, 0 < a → a < u → u < 1 → u ≤ t → A.run u ∈ N79_1Fed.disc c ε →
      (A.part a u).subarc (I.edgeLine p s c ε y h) → ∃ b, u < b ∧ b < 1 ∧ (A.part a b).subarc (I.edgeLine p s c ε y h)) :
    EdgeAtS s p I h A t r := by
  obtain ⟨c, ε, y', a, b, hO, ha, hab, hbt, hin, hsub⟩ := k0
  have hO' : OkAt s p I (mid I x) c ε y' := ⟨hO.pos, hO.small, hO.lt.trans_le hrm, hO.near, hO.ready⟩
  have h1 : (A.part a t).subarc (I.edgeLine p s c ε y' h) := go_through hab hbt.le hsub fun u h4 h5 h6 => by
    obtain ⟨b', m1, -, m2⟩ := k c ε y' hO' a u ha h4 (h5.trans ht.2) h5.le (hin u ⟨h4.le, h5.le⟩) h6
    exact ⟨b', m1, m2⟩
  obtain ⟨b', m1, m2, m3⟩ := k c ε y' hO' a t ha (hab.trans hbt) ht.2 le_rfl (hin t ⟨(hab.trans hbt).le, le_rfl⟩) h1
  exact ⟨c, ε, y', a, b', hO.pos, hO.small, hO.lt, hO.near, .inr ⟨ha, hab.trans hbt, y', rfl⟩,
    hO.ready, m1, m2, m3⟩

/-- **The edge clause with small half discs at all contacts**, from the parts. -/
theorem edge_smallS (h0 : ZeroAt s) (h1 : FreshAt s) (hT : TurnAt s) (hM : MissAt s) (hW : WeightAt s) (hH : HitAt s) (g1 : StayInAt s) (g2 : StayFreshAt s)
    (g3 : StayRepeatAt s) (r : ℝ) (hr : 0 < r) : InRefsAt s fun p I _ h A => ∀ t ∈ Ico (0:ℝ) 1, A.run t ∈ I.base → EdgeAtS s p I h A t r := by
  intro p I hp hI hs ht x hx L hL
  have hmid : 0 < mid I x := by unfold mid; linarith [hx.1, hx.2]
  set r₀ := min r (mid I x) with hr₀
  have hr0 : 0 < r₀ := lt_min hr hmid
  have hrm : r₀ ≤ mid I x := min_le_right _ _
  filter_upwards [h0 r₀ hr0 p I hp hI hs ht x hx L hL, h1 r₀ hr0 p I hp hI hs ht x hx L hL, hT p I hp hI hs ht x hx L hL,
    hM p I hp hI hs ht x hx L hL, hW p I hp hI hs ht x hx L hL, hH p I hp hI hs ht x hx L hL, g1 p I hp hI hs ht x hx L hL,
    g2 p I hp hI hs ht x hx L hL, g3 p I hp hI hs ht x hx L hL] with y z0 z1 k1 k2 k3 k4 m1 m2 m3 A hA h hh
  suffices key : ∀ t ∈ Ico (0:ℝ) 1, A.run t ∈ I.base → EdgeAtS s p I h A t r₀ from
    fun t htt hb => (key t htt hb).mono (min_le_left _ _)
  -- the first bad contact
  by_contra hcon
  push Not at hcon
  set B : Set ℝ := {t | t ∈ Ico (0:ℝ) 1 ∧ A.run t ∈ I.base ∧ ¬ EdgeAtS s p I h A t r₀} with hB
  have hBn : B.Nonempty := by obtain ⟨t, a1, a2, a3⟩ := hcon; exact ⟨t, a1, a2, a3⟩
  have hBb : BddBelow B := ⟨0, fun t ht => ht.1.1⟩
  set T := sInf B with hTd
  have hT0 : 0 ≤ T := le_csInf hBn fun t ht => ht.1.1
  have hT1 : T < 1 := by obtain ⟨t, ht⟩ := hBn; exact (csInf_le hBb ht).trans_lt ht.1.2
  have hbefore : ∀ t ∈ Ico (0:ℝ) T, A.run t ∈ I.base → EdgeAtS s p I h A t r₀ := fun t ht hb => by
    by_contra hn
    exact absurd (csInf_le hBb (show t ∈ B from ⟨⟨ht.1, ht.2.trans hT1⟩, hb, hn⟩)) (not_le.2 ht.2)
  have hstay : ∀ c ε y : ℚ, OkAt s p I (mid I x) c ε y → ∀ a t : ℝ, 0 < a → a < t → t < 1 → t ≤ T → A.run t ∈ N79_1Fed.disc c ε →
      (A.part a t).subarc (I.edgeLine p s c ε y h) → ∃ b, t < b ∧ b < 1 ∧ (A.part a b).subarc (I.edgeLine p s c ε y h) := by
    intro c ε y hO a u ha hau hu huT hd hsub
    rcases line_mem hA ⟨(ha.trans hau).le, hu.le⟩ with h9 | h9
    · exact m1 A hA h hh c ε y hO a u ha hau hu h9 hd hsub
    · by_cases hf : Fresh A u
      · exact m2 A hA h hh c ε y hO a u ha hau hu ⟨h9, hf⟩ hd hsub
      · exact m3 A hA h hh c ε y hO a u ha hau hu ⟨h9, hf, fun t' ht' hb' => (hbefore t' ⟨ht'.1, ht'.2.trans_le huT⟩ hb').mono hrm⟩ hd hsub
  have hclose : ∀ d > T, ∃ t ∈ B, t < d := fun d hd => exists_lt_of_csInf_lt hBn hd
  have hTb : A.run T ∈ I.base := by
    refine (line_mem hA ⟨hT0, hT1.le⟩).resolve_left fun hst => ?_
    obtain ⟨d, hd, hball⟩ := Metric.isOpen_iff.1 ((isOpen_strip I).preimage (N17_2Window.continuous_run A)) T hst
    obtain ⟨t, htB, htd⟩ := hclose (T + d) (by linarith)
    refine strip_base (hball ?_) htB.2.1
    have := csInf_le hBb htB
    rw [mem_ball, Real.dist_eq, abs_of_nonneg (by linarith)]; linarith
  by_cases hTE : EdgeAtS s p I h A T r₀
  · rcases hT0.eq_or_lt with e | hTp
    · obtain ⟨d, hd, hfr⟩ := fresh_start hA
      obtain ⟨t, htB, htd⟩ := hclose d (by rw [← e]; exact hd)
      have htp : 0 < t := lt_of_le_of_ne htB.1.1 fun e' => htB.2.2 (by rw [← e', e]; exact hTE)
      exact htB.2.2 (z1 A hA h hh t ⟨htp, htB.1.2⟩ htB.2.1 (hfr t ⟨htp, htd⟩ htB.1.2))
    · obtain ⟨b, hb, hE⟩ := hTE.after hTp
      obtain ⟨t, htB, htd⟩ := hclose b hb
      have hTt : T < t := lt_of_le_of_ne (csInf_le hBb htB) fun e => htB.2.2 (e ▸ hTE)
      exact htB.2.2 (hE t ⟨hTt, htd⟩)
  · have hTp : 0 < T := lt_of_le_of_ne hT0 fun e => hTE (by rw [← e] at hTb ⊢; exact z0 A hA h hh hTb)
    have hTI : T ∈ Ioo (0:ℝ) 1 := ⟨hTp, hT1⟩
    exact hTE (edge_of_join_le hTI hrm (join_first_hold hI hA hTI hTb hr0 hrm (fun t ht hb => (hbefore t ht hb).mono hrm)
      (k1 A hA h hh) (k2 A hA h hh) fun c ε q1 q2 q3 a t q4 q5 q6 q7 q8 q9 q10 q11 =>
        k4 A hA h hh c ε q1 q2 q3 a t q4 q5 q6 q7 q8 q9 q10 q11 (k3 A hA h hh c ε q1 q2 q3 a t q4 q5 q6 q7 q8 q9 q10 q11)) hstay)

/-- **`FollowsEdgeAt s`** from the nine parts. -/
theorem followsEdgeAt_of (h0 : ZeroAt s) (h1 : FreshAt s) (hT : TurnAt s) (hM : MissAt s) (hW : WeightAt s) (hH : HitAt s) (g1 : StayInAt s)
    (g2 : StayFreshAt s) (g3 : StayRepeatAt s) : FollowsEdgeAt s := by
  intro p I hp hI hs ht x hx L hL
  filter_upwards [edge_smallS h0 h1 hT hM hW hH g1 g2 g3 1 one_pos p I hp hI hs ht x hx L hL] with y hy A hA h hh t htt hb
  obtain ⟨c, ε, y', a, b, a1, a2, -, a4⟩ := hy A hA h hh t htt hb
  exact ⟨c, ε, y', a, b, a1, a2, a4⟩

end IGBlueprint.Lib.N79_1FedSnd
