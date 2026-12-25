import IGBlueprint.Lib.N57_1FinSpl
import IGBlueprint.Lib.N14_1FinTrcTrfRst
import MoT.S05M2
import MoT.Anc11Def

/-!
# 15.A42, part D: the stub of the chord, its contacts with the left ray, and what is measurable of them

`k` is the stub. `Con k y`: the point `-y` is on it. `lo k t`, `hi k t`: the contacts next to `-t` on both sides. `base k t`: a point of the
half-plane above `-t`, in a half-disk which `k` does not meet. `off r k`: the half-disk of radius `r` without `k`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.S15A4

open MoT.Anc MoT.S05M2

/-! ## The stub -/

theorem ball_small {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) {p : Sph} (hp : p ∈ sBall (pt 0) r) : p ∈ pt '' Metric.closedBall (0 : ℂ) (3 * r / 5) := by
  have hp' : sdist (pt 0) p < r := hp
  induction p using OnePoint.rec with
  | infty =>
    exfalso
    have e : sdist (pt 0) (OnePoint.infty : Sph) = 2 * Real.arcsin (1 / Real.sqrt (1 + ‖(0 : ℂ)‖ ^ 2)) := rfl
    rw [e] at hp'
    simp at hp'
    linarith [Real.pi_gt_three]
  | coe z =>
    refine ⟨z, mem_closedBall_zero_iff.2 ?_, rfl⟩
    rw [show ((z : ℂ) : Sph) = pt z from rfl, N15_1.sdist_zero_pt] at hp'
    set n := ‖z‖
    have hn : 0 ≤ n := norm_nonneg z
    have hq : 0 < Real.sqrt (1 + n ^ 2) := Real.sqrt_pos.2 (by positivity)
    have hsq : Real.sqrt (1 + n ^ 2) ^ 2 = 1 + n ^ 2 := Real.sq_sqrt (by positivity)
    have h1 : n / Real.sqrt (1 + n ^ 2) ≤ 1 := by
      rw [div_le_one hq]; exact Real.le_sqrt_of_sq_le (by linarith)
    have h2 : n / Real.sqrt (1 + n ^ 2) < r / 2 := by
      have h3 := Real.sin_arcsin (by linarith [div_nonneg hn hq.le] : -1 ≤ n / Real.sqrt (1 + n ^ 2)) h1
      have h4 := Real.sin_le (Real.arcsin_nonneg.2 (div_nonneg hn hq.le))
      linarith
    rw [div_lt_iff₀ hq] at h2
    have h5 : n ^ 2 < (r / 2) ^ 2 * (1 + n ^ 2) := by
      calc n ^ 2 < (r / 2 * Real.sqrt (1 + n ^ 2)) ^ 2 := pow_lt_pow_left₀ h2 hn two_ne_zero
        _ = _ := by rw [mul_pow, hsq]
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    nlinarith [sq_nonneg n, mul_nonneg (sq_nonneg n) (by nlinarith : (0 : ℝ) ≤ 1 - r ^ 2)]

/-- The stub is an initial part of the chord, inside a smaller disk. -/
theorem stub_spec {c : Curve} (h0 : c.start = pt 0) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) :
    ∃ T ∈ Icc (0 : ℝ) 1, (c.stub r).trace = c.run '' Icc 0 T ∧ ∀ u ∈ Icc 0 T, c.run u ∈ pt '' Metric.closedBall (0 : ℂ) (3 * r / 5) := by
  have hZ : IsClosed (sBall c.start r)ᶜ := by rw [h0]; exact (N57_1Fin.isOpen_sBall r).isClosed_compl
  obtain ⟨T, hT, h1, -, h2, -⟩ := N14_1FinTrc.through_seg c hZ
  have hc := N17_2Window.continuous_run c
  have hK : IsClosed (pt '' Metric.closedBall (0 : ℂ) (3 * r / 5)) :=
    ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed
  refine ⟨T, hT, ?_, fun u hu => ?_⟩
  · show (c.through _).trace = _
    rw [h2, N11_3Fin.seg_trace hc.continuousOn ⟨le_rfl, zero_le_one⟩ hT, uIcc_of_le hT.1]
  have h3 : ∀ v ∈ Ico 0 T, c.run v ∈ pt '' Metric.closedBall (0 : ℂ) (3 * r / 5) := fun v hv => by
    refine ball_small hr hr' ?_
    have := h1 v ⟨hv.1, hv.2.le.trans hT.2⟩ hv.2
    rwa [mem_compl_iff, not_not, h0] at this
  rcases hT.1.eq_or_lt with h | h
  · obtain rfl : u = 0 := le_antisymm (h ▸ hu.2) hu.1
    exact ⟨0, Metric.mem_closedBall_self (by positivity), h0.symm⟩
  · have h4 : c.run '' closure (Ico 0 T) ⊆ pt '' Metric.closedBall (0 : ℂ) (3 * r / 5) :=
      (image_closure_subset_closure_image hc).trans (hK.closure_subset_iff.2 (image_subset_iff.2 h3))
    rw [closure_Ico h.ne] at h4
    exact h4 (mem_image_of_mem _ hu)

/-! ## Contacts -/

/-- The point `-y` is on `k`. -/
def Con (k : Curve) (y : ℝ) : Prop := realPt (-y) ∈ k.trace

theorem isClosed_trace (k : Curve) : IsClosed k.trace := (isCompact_Icc.image (N17_2Window.continuous_run k)).isClosed

theorem cont_real : Continuous realPt := OnePoint.continuous_coe.comp Complex.continuous_ofReal

theorem isClosed_con (k : Curve) : IsClosed {y | Con k y} := (isClosed_trace k).preimage (cont_real.comp continuous_neg)

theorem meas_con (a b : ℝ) : MeasurableSet {k : Curve | ∃ y ∈ Icc a b, Con k y} := by
  convert N15_5.measurableSet_hits_Icc (-b) (-a) using 1
  ext k
  constructor
  · rintro ⟨y, hy, h⟩; exact ⟨-y, ⟨neg_le_neg hy.2, neg_le_neg hy.1⟩, h⟩
  · rintro ⟨x, hx, h⟩; exact ⟨-x, ⟨le_neg.2 hx.2, neg_le.2 hx.1⟩, by show realPt (- -x) ∈ _; rw [neg_neg]; exact h⟩

/-- The last contact before `t`, the first one after `t` (up to distance `1`). -/
def lo (k : Curve) (t : ℝ) : ℝ := sSup {y | y ∈ Icc 0 t ∧ Con k y}
def hi (k : Curve) (t : ℝ) : ℝ := sInf {y | y ∈ Icc t 1 ∧ Con k y}

/-- The point `-t` is in a gap between two contacts. -/
def IsGap (k : Curve) (t : ℝ) : Prop := ¬ Con k t ∧ ∃ y ∈ Icc t 1, Con k y

theorem lo_spec {k : Curve} {t : ℝ} (h0 : Con k 0) (ht : 0 ≤ t) :
    (lo k t ∈ Icc 0 t ∧ Con k (lo k t)) ∧ ∀ y ∈ Icc 0 t, Con k y → y ≤ lo k t := by
  have hb : BddAbove {y | y ∈ Icc 0 t ∧ Con k y} := ⟨t, fun y hy => hy.1.2⟩
  exact ⟨(isClosed_Icc.inter (isClosed_con k)).csSup_mem ⟨0, ⟨le_rfl, ht⟩, h0⟩ hb, fun y hy hc => le_csSup hb ⟨hy, hc⟩⟩

theorem hi_spec {k : Curve} {t : ℝ} (h : ∃ y ∈ Icc t 1, Con k y) :
    (hi k t ∈ Icc t 1 ∧ Con k (hi k t)) ∧ ∀ y ∈ Icc t 1, Con k y → hi k t ≤ y := by
  have hb : BddBelow {y | y ∈ Icc t 1 ∧ Con k y} := ⟨t, fun y hy => hy.1.1⟩
  exact ⟨(isClosed_Icc.inter (isClosed_con k)).csInf_mem (let ⟨y, h1, h2⟩ := h; ⟨y, h1, h2⟩) hb, fun y hy hc => csInf_le hb ⟨hy, hc⟩⟩

theorem meas_lo (t : ℝ) : Measurable fun k => lo k t := by
  refine measurable_of_Ici fun s => ?_
  by_cases hs : s ≤ 0
  · convert MeasurableSet.univ
    refine eq_univ_of_forall fun k => hs.trans (Real.sSup_nonneg fun y hy => hy.1.1)
  · convert meas_con s t using 1
    ext k
    constructor
    · intro h
      have h1 : s ≤ lo k t := h
      have hne : {y | y ∈ Icc 0 t ∧ Con k y}.Nonempty := by
        by_contra hc
        rw [lo, not_nonempty_iff_eq_empty.1 hc, Real.sSup_empty] at h1
        exact hs h1
      have h2 := (isClosed_Icc.inter (isClosed_con k)).csSup_mem hne ⟨t, fun y hy => hy.1.2⟩
      exact ⟨lo k t, ⟨h1, h2.1.2⟩, h2.2⟩
    · rintro ⟨y, hy, h⟩
      exact hy.1.trans (le_csSup (⟨t, fun y hy => hy.1.2⟩ : BddAbove {y | y ∈ Icc 0 t ∧ Con k y}) ⟨⟨(not_le.1 hs).le.trans hy.1, hy.2⟩, h⟩)

theorem meas_hi (t : ℝ) : Measurable fun k => hi k t := by
  refine measurable_of_Iic fun s => ?_
  have e : (fun k => hi k t) ⁻¹' Iic s = {k | ∃ y ∈ Icc t (min s 1), Con k y} ∪ ({k | ∃ y ∈ Icc t 1, Con k y}ᶜ ∩ {_k | 0 ≤ s}) := by
    ext k
    by_cases h : ∃ y ∈ Icc t 1, Con k y
    · constructor
      · intro h1
        obtain ⟨⟨h2, h3⟩, -⟩ := hi_spec h
        exact Or.inl ⟨hi k t, ⟨h2.1, le_min h1 h2.2⟩, h3⟩
      · rintro (⟨y, hy, h1⟩ | ⟨h1, -⟩)
        · exact ((hi_spec h).2 y ⟨hy.1, hy.2.trans (min_le_right _ _)⟩ h1).trans (hy.2.trans (min_le_left _ _))
        · exact absurd h h1
    · have h1 : hi k t = 0 := by
        rw [hi, show {y | y ∈ Icc t 1 ∧ Con k y} = ∅ from eq_empty_of_forall_notMem fun y hy => h ⟨y, hy⟩, Real.sInf_empty]
      constructor
      · exact fun h2 => Or.inr ⟨h, by rw [← h1]; exact h2⟩
      · rintro (⟨y, hy, h2⟩ | ⟨-, h2⟩)
        · exact absurd ⟨y, ⟨hy.1, hy.2.trans (min_le_right _ _)⟩, h2⟩ h
        · show hi k t ≤ s
          rw [h1]; exact h2
  rw [e]
  exact (meas_con _ _).union ((meas_con _ _).compl.inter (MeasurableSet.const _))

theorem meas_gap (t : ℝ) : MeasurableSet {k | IsGap k t} := by
  have e : {k | IsGap k t} = {k | ∃ y ∈ Icc t t, Con k y}ᶜ ∩ {k | ∃ y ∈ Icc t 1, Con k y} := by
    ext k; simp [IsGap]
  rw [e]
  exact (meas_con _ _).compl.inter (meas_con _ _)

/-! ## The first index -/

/-- The first index with a property, `0` if there is none. -/
theorem meas_first {Ω : Type*} [MeasurableSpace Ω] {p : Ω → ℕ → Prop} (hp : ∀ n, MeasurableSet {ω | p ω n}) :
    Measurable fun ω => sInf {n | p ω n} := by
  have h1 : ∀ ω, ∃ n, p ω n ∨ ∀ m, ¬ p ω m := fun ω => by
    by_cases h : ∃ n, p ω n
    · exact h.imp fun _ => Or.inl
    · exact ⟨0, Or.inr fun m hm => h ⟨m, hm⟩⟩
  have h2 : Measurable fun ω => Nat.find (h1 ω) := measurable_find h1 fun n => by
    have e : {ω | p ω n ∨ ∀ m, ¬ p ω m} = {ω | p ω n} ∪ ⋂ m, {ω | p ω m}ᶜ := by ext ω; simp
    rw [e]; exact (hp n).union (MeasurableSet.iInter fun m => (hp m).compl)
  convert h2 using 2 with ω
  by_cases h : ∃ n, p ω n
  · rw [Nat.sInf_def (s := {n | p ω n}) h]
    refine le_antisymm (Nat.find_min' h ?_) (Nat.find_min' _ (Or.inl (Nat.find_spec h)))
    exact (Nat.find_spec (h1 ω)).resolve_right fun h3 => h.elim h3
  · rw [show {n | p ω n} = ∅ from eq_empty_of_forall_notMem fun n hn => h ⟨n, hn⟩, Nat.sInf_empty]
    exact ((Nat.find_eq_zero _).2 (Or.inr fun m hm => h ⟨m, hm⟩)).symm

theorem first_spec {p : ℕ → Prop} (h : ∃ n, p n) : p (sInf {n | p n}) := Nat.sInf_mem h

/-! ## A point above `-t`, and the open set -/

/-- The disk around `-t` of radius `1/(j+1)` does not meet `k`. -/
def Free (k : Curve) (t : ℝ) (j : ℕ) : Prop := Disjoint k.trace (pt '' Metric.closedBall (-(t : ℂ)) (1 / ((j : ℝ) + 1)))

def rad (k : Curve) (t : ℝ) : ℝ := 1 / ((sInf {j | Free k t j} : ℕ) + 1 : ℝ)
def base (k : Curve) (t : ℝ) : ℂ := -(t : ℂ) + (rad k t : ℂ) * Complex.I

theorem rad_pos (k : Curve) (t : ℝ) : 0 < rad k t := by unfold rad; positivity

theorem rad_spec {k : Curve} {t : ℝ} (h : ¬ Con k t) : Disjoint k.trace (pt '' Metric.closedBall (-(t : ℂ)) (rad k t)) := by
  refine first_spec (p := Free k t) ?_
  have h1 : pt ⁻¹' (k.trace)ᶜ ∈ 𝓝 (-(t : ℂ)) := by
    refine ((isClosed_trace k).isOpen_compl.preimage OnePoint.continuous_coe).mem_nhds ?_
    show ¬ pt (-(t : ℂ)) ∈ k.trace
    rwa [show pt (-(t : ℂ)) = realPt (-t) by simp [realPt]]
  obtain ⟨ε, hε, h2⟩ := Metric.nhds_basis_closedBall.mem_iff.1 h1
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
  refine ⟨j, disjoint_left.2 ?_⟩
  rintro _ hz ⟨w, hw, rfl⟩
  exact h2 (Metric.closedBall_subset_closedBall hj.le hw) hz

theorem meas_base (t : ℝ) : Measurable fun k => base k t := by
  have h1 : Measurable fun k => sInf {j | Free k t j} := meas_first fun j =>
    N19_1Rep.meas_miss ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed
  have h2 : Measurable fun k => rad k t :=
    measurable_const.div (((measurable_from_top (f := fun n : ℕ => (n : ℝ))).comp h1).add_const _)
  exact measurable_const.add ((Complex.measurable_ofReal.comp h2).mul_const _)

/-- The half-disk without `k`. -/
def off (r : ℝ) (k : Curve) : Window := win (points (ballWin hWin r) \ k.finiteTrace)

theorem points_ballWin (r : ℝ) : points (ballWin hWin r) = Metric.ball 0 r ∩ H :=
  (Metric.isOpen_ball.inter hWin.isOpen).interior_eq

theorem points_off (r : ℝ) (k : Curve) : points (off r k) = points (ballWin hWin r) \ k.finiteTrace :=
  ((ballWin hWin r).isOpen.sdiff ((isClosed_trace k).preimage OnePoint.continuous_coe)).interior_eq

theorem meas_off (r : ℝ) : Measurable (off r) := by
  refine measurable_window_iff.2 fun q s _ => ?_
  have e : {k | Metric.closedBall (rpt q) (s : ℝ) ⊆ points (off r k)} =
      {_k : Curve | Metric.closedBall (rpt q) (s : ℝ) ⊆ points (ballWin hWin r)} ∩
        {k | Disjoint k.trace (pt '' Metric.closedBall (rpt q) (s : ℝ))} := by
    ext k
    show Metric.closedBall (rpt q) (s : ℝ) ⊆ points (off r k) ↔ Metric.closedBall (rpt q) (s : ℝ) ⊆ points (ballWin hWin r) ∧
      Disjoint k.trace (pt '' Metric.closedBall (rpt q) (s : ℝ))
    rw [points_off, subset_sdiff]
    refine and_congr_right fun _ => ⟨fun h => disjoint_left.2 ?_, fun h => disjoint_left.2 fun z hz hk => ?_⟩
    · rintro _ hz ⟨w, hw, rfl⟩; exact disjoint_left.1 h hw hz
    · exact disjoint_left.1 h hk ⟨z, hz, rfl⟩
  rw [e]
  exact (MeasurableSet.const _).inter (N19_1Rep.meas_miss ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed)

end MoT.S15A4
