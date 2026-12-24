import IGBlueprint.Lib.N79_1FedRepPrt
import IGBlueprint.Lib.N79_1FedRepAsm

/-!
# `follows_edge` of node 79.1: `RepeatStep` and `JoinStep` from the finer parts

`join_first`: `JoinStep` at a contact such that the edge clause holds at all earlier contacts. `repeat_all`: there is no first contact at which the
edge clause fails, so `RepeatStep`. `joinStep_of`: the exact text of `JoinStep`, which follows from `RepeatStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Fed

open IGBlueprint IGBlueprint.QLines
open IGBlueprint.Lib.N79_1PosSta (jumps)
open IGBlueprint.Lib.N79_1RulCal (Hold)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

variable {p : PairParameters} {I : AnnularCut} {x r r' t : ℝ} {R : Radial} {A : Curve} {h : Fld I.window}

theorem isOpen_strip (I : AnnularCut) : IsOpen I.strip :=
  OnePoint.isOpenEmbedding_coe.isOpenMap _ (isOpen_Ioo.preimage Complex.continuous_re)

theorem strip_base {z : Sph} (h1 : z ∈ I.strip) (h2 : z ∈ I.base) : False := by
  obtain ⟨w, hw, rfl⟩ := h1
  obtain ⟨w', hw', e⟩ := h2
  rw [OnePoint.coe_injective e] at hw'
  exact (show w.re ∈ Ioo 0 I.modulus from hw).1.ne' hw'

theorem line_mem (hA : RefLine I x R A) (ht : t ∈ Icc (0:ℝ) 1) : A.run t ∈ I.strip ∨ A.run t ∈ I.base := hA.2.2.2.1 ⟨t, ht, rfl⟩

theorem line_pt (hA : RefLine I x R A) (ht : t ∈ Icc (0:ℝ) 1) : A.run t = pt (value (A.run t)) := by
  rcases line_mem hA ht with ⟨w, -, e⟩ | ⟨w, -, e⟩ <;> rw [← e] <;> rfl

/-- A point of the edge lies in a half disc as small as one likes, with rational data. -/
theorem exists_disc (hI : I.marked) {z : Sph} (hz : z ∈ I.base) (hr : 0 < r) :
    ∃ c ε : ℚ, 0 < ε ∧ 2 * (ε : ℝ) < min π I.modulus ∧ (ε : ℝ) < r ∧ z ∈ disc c ε := by
  obtain ⟨w, hw, rfl⟩ := hz
  have hm : 0 < min (min π I.modulus / 2) r := lt_min (half_pos (lt_min Real.pi_pos hI.2.2.2.1)) hr
  obtain ⟨ε, e1, e2⟩ := exists_rat_btwn hm
  obtain ⟨c, c1, c2⟩ := exists_rat_btwn (show w.im - ε < w.im by linarith)
  refine ⟨c, ε, by exact_mod_cast e1, by linarith [e2.trans_le (min_le_left _ _)], e2.trans_le (min_le_right _ _), w, ?_, rfl⟩
  have e : w - (c : ℝ) * Complex.I = ((w.im - c : ℝ) : ℂ) * Complex.I :=
    Complex.ext (by simpa using hw) (by simp)
  rw [mem_ball_iff_norm, e, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  linarith

theorem EdgeAt.mono (h1 : EdgeAt p I h A t r) (hr : r ≤ r') : EdgeAt p I h A t r' := by
  obtain ⟨c, ε, y, a, b, a1, a2, a3, a4⟩ := h1
  exact ⟨c, ε, y, a, b, a1, a2, a3.trans_le hr, a4⟩

/-- At the contacts shortly after an edge clause the clause holds too. -/
theorem EdgeAt.after (h1 : EdgeAt p I h A t r) (ht : 0 < t) : ∃ b, t < b ∧ ∀ u ∈ Ioo t b, EdgeAt p I h A u r := by
  obtain ⟨c, ε, y, a, b, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := h1
  rcases a5 with ⟨h, -⟩ | ⟨h, h', hy⟩
  · exact absurd h ht.ne'
  · exact ⟨b, a7, fun u hu => ⟨c, ε, y, a, b, a1, a2, a3, a4, .inr ⟨h, h'.trans hu.1, hy⟩, a6, hu.2, a8, a9⟩⟩

/-- **`JoinStep` at a first bad contact.** -/
theorem join_first (hI : I.marked) (hA : RefLine I x R A) (ht : t ∈ Ioo (0:ℝ) 1) (hb : A.run t ∈ I.base) (hr : 0 < r) (hrm : r ≤ mid I x)
    (h0 : ∀ t' ∈ Ico (0:ℝ) t, A.run t' ∈ I.base → EdgeAt p I h A t' (mid I x))
    (k1 : ∀ t ∈ Ioo (0:ℝ) 1, (∀ t' ∈ Ico (0:ℝ) t, A.run t' ∈ I.base → EdgeAt p I h A t' (mid I x)) →
      ∀ u ∈ Ioo (0:ℝ) t, A.run u ∈ I.strip → Hold p I false A h u 0)
    (k2 : (∀ t ∈ Ioo (0:ℝ) 1, A.run t ∈ I.base → hgtA A t ∉ jumps I) ∧ ∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 → ∃ s ∈ Ioo u v, A.run s ∈ I.strip)
    (k3 : ∀ t ∈ Ioo (0:ℝ) 1, A.run t ∈ I.base → hgtA A t ∉ jumps I → |I.leftHeight p (hgtA A t) + π * chi p.q / 2| < lam p.q)
    (k4 : ∀ c ε : ℚ, 0 < ε → 2 * (ε : ℝ) < min π I.modulus → (ε : ℝ) < mid I x →
      ∀ a t : ℝ, 0 < a → a < t → t < 1 → A.run t ∈ I.base → (∀ u ∈ Ico a t, A.run u ∈ I.strip) → (∀ u ∈ Icc a t, A.run u ∈ disc c ε) →
      (∀ u ∈ Ico a t, Hold p I false A h u 0) → hgtA A t ∉ jumps I → |I.leftHeight p (hgtA A t) + π * chi p.q / 2| < lam p.q →
      ∃ (y : ℚ) (a' b' : ℝ), OkT p I (mid I x) c ε y ∧ a < a' ∧ a' < b' ∧ b' < t ∧ (A.part a' b').subarc (I.edgeLine p false c ε y h)) :
    ∃ (c ε y : ℚ) (a b : ℝ), OkT p I r c ε y ∧ 0 < a ∧ a < b ∧ b < t ∧ (∀ u ∈ Icc a t, A.run u ∈ disc c ε) ∧
      (A.part a b).subarc (I.edgeLine p false c ε y h) := by
  have hc := N17_2Window.continuous_run A
  obtain ⟨c, ε, e1, e2, e3, e4⟩ := exists_disc hI hb hr
  obtain ⟨d, hd, hball⟩ := Metric.isOpen_iff.1 ((isOpen_disc c ε).preimage hc) t e4
  obtain ⟨a, ha, has⟩ := k2.2 (max 0 (t - d)) t (le_max_left _ _) (max_lt ht.1 (by linarith)) ht.2.le
  have ha0 : 0 < a := (le_max_left _ _).trans_lt ha.1
  have had : t - d < a := (le_max_right _ _).trans_lt ha.1
  have hin : ∀ u ∈ Icc a t, A.run u ∈ disc c ε := fun u hu => hball (by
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
    (fun u hu => k1 t ht h0 u ⟨ha0.trans_le hu.1, hu.2.trans_le h1.1.2⟩ (hstrip u hu)) hj (k3 t₁ h1I hbase hj)
  exact ⟨c, ε, y, a', b', ⟨b1.pos, b1.small, e3, b1.near, b1.ready⟩, ha0.trans b2, b3, b4.trans_le h1.1.2,
    fun u hu => hin u ⟨b2.le.trans hu.1, hu.2⟩, b5⟩

/-- **From the join to the edge clause.** -/
theorem edge_of_join (ht : t ∈ Ioo (0:ℝ) 1) (hrm : r ≤ mid I x)
    (k0 : ∃ (c ε y : ℚ) (a b : ℝ), OkT p I r c ε y ∧ 0 < a ∧ a < b ∧ b < t ∧ (∀ u ∈ Icc a t, A.run u ∈ disc c ε) ∧
      (A.part a b).subarc (I.edgeLine p false c ε y h))
    (k : ∀ c ε y : ℚ, OkT p I (mid I x) c ε y → ∀ a t : ℝ, 0 < a → a < t → t < 1 → A.run t ∈ disc c ε →
      (A.part a t).subarc (I.edgeLine p false c ε y h) → ∃ b, t < b ∧ b < 1 ∧ (A.part a b).subarc (I.edgeLine p false c ε y h)) :
    EdgeAt p I h A t r := by
  obtain ⟨c, ε, y', a, b, hO, ha, hab, hbt, hin, hsub⟩ := k0
  have hO' : OkT p I (mid I x) c ε y' := ⟨hO.pos, hO.small, hO.lt.trans_le hrm, hO.near, hO.ready⟩
  have h1 : (A.part a t).subarc (I.edgeLine p false c ε y' h) := go_through hab hbt.le hsub fun u h4 h5 h6 => by
    obtain ⟨b', m1, -, m2⟩ := k c ε y' hO' a u ha h4 (h5.trans ht.2) (hin u ⟨h4.le, h5.le⟩) h6
    exact ⟨b', m1, m2⟩
  obtain ⟨b', m1, m2, m3⟩ := k c ε y' hO' a t ha (hab.trans hbt) ht.2 (hin t ⟨(hab.trans hbt).le, le_rfl⟩) h1
  exact ⟨c, ε, y', a, b', hO.pos, hO.small, hO.lt, hO.near, .inr ⟨ha, hab.trans hbt, y', rfl⟩,
    by unfold AnnularCut.pathAngle; exact hO.ready, m1, m2, m3⟩

/-- Shortly after the start all contacts are fresh. -/
theorem fresh_start (hA : RefLine I x R A) : ∃ d > 0, ∀ u ∈ Ioo (0:ℝ) d, u < 1 → Fresh A u := by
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

/-- **`RepeatStep` from the finer parts.** -/
theorem repeat_of (hZ : ZeroStep) (hF : FreshStep) (hT : TurnStep) (hM : MissStep) (hW : WeightStep) (hH : HitStep)
    (h1 : StayInStep) (h2 : StayFreshStep) (h3 : StayRepeatStep) : RepeatStep := by
  intro p I hp hI hs ht x hx L hL r hr
  have hmid : 0 < mid I x := by unfold mid; linarith [hx.1, hx.2]
  set r₀ := min r (mid I x) with hr₀
  have hr0 : 0 < r₀ := lt_min hr hmid
  have hrm : r₀ ≤ mid I x := min_le_right _ _
  filter_upwards [hZ p I hp hI hs ht x hx L hL r₀ hr0, hF p I hp hI hs ht x hx L hL r₀ hr0, hT p I hp hI hs ht x hx L hL,
    hM p I hp hI hs ht x hx L hL, hW p I hp hI hs ht x hx L hL, hH p I hp hI hs ht x hx L hL, h1 p I hp hI hs ht x hx L hL,
    h2 p I hp hI hs ht x hx L hL, h3 p I hp hI hs ht x hx L hL] with y z0 z1 k1 k2 k3 k4 m1 m2 m3 A hA h hh
  suffices key : ∀ t ∈ Ico (0:ℝ) 1, A.run t ∈ I.base → EdgeAt p I h A t r₀ from
    fun t htt hb _ => (key t htt hb).mono (min_le_left _ _)
  have hstay : ∀ c ε y : ℚ, OkT p I (mid I x) c ε y → ∀ a t : ℝ, 0 < a → a < t → t < 1 → A.run t ∈ disc c ε →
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
    exact hTE (edge_of_join hTI hrm (join_first hI hA hTI hTb hr0 hrm (fun t ht hb => (hbefore t ht hb).mono hrm)
      (k1 A hA h hh) (k2 A hA h hh) (k3 A hA h hh) (k4 A hA h hh)) hstay)

end IGBlueprint.Lib.N79_1Fed
