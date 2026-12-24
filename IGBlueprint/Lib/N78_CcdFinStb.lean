import IGBlueprint.Lib.N78_CcdFinRd
import IGBlueprint.Lib.N79_1FedBevCrv

/-!
# `CutCoding` of node 78.1: `stubMark` is a projection of a Borel set

The two clocks of `stubMark` are coded by continuous functions on `[0,1]` (`stb_iff`), and the clauses on the codes are an event (`stb_meas`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open IGBlueprint.Lib.N79_1FedBev (all_pos all_le run_meas)

namespace IGBlueprint.Lib.N78_CcdFin

attribute [-instance] IGBlueprint.curveTopology
attribute [local instance] Piece.GACross.sph_borel IGBlueprint.Lib.CurveBorel.sphMetric IGBlueprint.Lib.CurveBorel.sph_secondCountable

/-- Clocks on `[0,1]`. -/
abbrev Clk := C(unitInterval, ℝ)

scoped instance : MeasurableSpace Clk := borel Clk
scoped instance : BorelSpace Clk := ⟨rfl⟩

/-- The point at the fraction `u` of the segment from `a` to `b`. -/
def af (a b : ℝ) (u : unitInterval) : ℝ := a + u * (b - a)

theorem af_mem {a b : ℝ} (hab : a ≤ b) (u : unitInterval) : af a b u ∈ Icc a b := by
  have h1 := u.2.1; have h2 := u.2.2
  unfold af; constructor <;> nlinarith

theorem af_mono {a b : ℝ} (hab : a ≤ b) : Monotone (af a b) := fun u v huv => by
  have : (u : ℝ) ≤ v := huv
  unfold af; nlinarith

theorem af_inv {a b : ℝ} (hab : a < b) {y : ℝ} (hy : y ∈ Icc a b) : af a b (projIcc 0 1 zero_le_one ((y - a) / (b - a))) = y := by
  have h : 0 < b - a := sub_pos.2 hab
  have h1 : (y - a) / (b - a) ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (by linarith [hy.1]) h.le, (div_le_one h).2 (by linarith [hy.2])⟩
  rw [projIcc_of_mem _ h1]
  show a + (y - a) / (b - a) * (b - a) = y
  rw [div_mul_cancel₀ _ h.ne']; ring

/-- The clauses on one clock along the base of the strip from `a` to `b`. -/
def Rds (L : Lgp) (S : Curve) (a b : ℝ) (n : Clk) : Prop :=
  (∀ u, max (-n u) (n u - 1) ≤ 0) ∧ ∀ u, dist (L (0, af a b u)) (S.run (n u)) ≤ 0

theorem rds_iff {L : Lgp} {S : Curve} {a b : ℝ} {n : Clk} : Rds L S a b n ↔ ∀ u, n u ∈ Icc (0 : ℝ) 1 ∧ L (0, af a b u) = S.run (n u) := by
  unfold Rds
  simp only [max_le_iff, dist_le_zero, mem_Icc]
  exact ⟨fun h u => ⟨⟨by linarith [(h.1 u).1], by linarith [(h.1 u).2]⟩, h.2 u⟩,
    fun h => ⟨fun u => ⟨by linarith [(h u).1.1], by linarith [(h u).1.2]⟩, fun u => (h u).2⟩⟩

/-- The clauses of `stubMark` on two coded clocks. -/
def Stb (I : AnnularCut) (L : Lgp) (n n' : Clk) : Prop :=
  ((∀ p : {p : unitInterval × unitInterval // p.1 ≤ p.2}, n p.1.2 - n p.1.1 ≤ 0) ∧ n 0 = 1 ∧ Rds L I.stub I.driver I.force n) ∧
  ((∀ p : {p : unitInterval × unitInterval // p.1 ≤ p.2}, n' p.1.1 - n' p.1.2 ≤ 0) ∧ n' 1 = 1 ∧ Rds L I.stub I.force (I.driver + fullTurn) n') ∧
  (n 1 ≠ n' 0 ∨ (n 1 = 0 ∧ n' 0 = 0))

theorem rd_base {I : AnnularCut} {L : Lgp} (h : Rd I L) (y : ℝ) : L (0, y) = I.logPoint (y * Complex.I) := by
  rw [h]; congr 1; simp [zz]

theorem clk_ex {a b : ℝ} (hab : a < b) {m : ℝ → ℝ} (hm : ContinuousOn m (Icc a b)) : ∃ n : Clk, ∀ u, n u = m (af a b u) :=
  ⟨⟨fun u => m (af a b u), hm.comp_continuous (by unfold af; fun_prop) fun u => af_mem hab.le u⟩, fun _ => rfl⟩

/-- The clock on the segment. -/
def bk (a b : ℝ) (n : Clk) (y : ℝ) : ℝ := n (projIcc 0 1 zero_le_one ((y - a) / (b - a)))

theorem bk_cont (a b : ℝ) (n : Clk) : Continuous (bk a b n) := by
  have : Continuous (projIcc (0 : ℝ) 1 zero_le_one) := continuous_projIcc
  unfold bk; fun_prop

theorem af_zero (a b : ℝ) : af a b 0 = a := by simp [af]
theorem af_one (a b : ℝ) : af a b 1 = b := by simp [af]

theorem bk_left {a b : ℝ} (n : Clk) : bk a b n a = n 0 := by
  unfold bk; rw [sub_self, zero_div]; congr 1; exact projIcc_left _

theorem bk_right {a b : ℝ} (hab : a < b) (n : Clk) : bk a b n b = n 1 := by
  unfold bk; rw [div_self (sub_pos.2 hab).ne']; congr 1; exact projIcc_right _

theorem pr_mono {a b : ℝ} (hab : a < b) {y y' : ℝ} (h : y ≤ y') : projIcc (0 : ℝ) 1 zero_le_one ((y - a) / (b - a)) ≤ projIcc (0 : ℝ) 1 zero_le_one ((y' - a) / (b - a)) :=
  monotone_projIcc _ (div_le_div_of_nonneg_right (by linarith) (sub_pos.2 hab).le)

theorem stb_iff {I : AnnularCut} (hs : I.separated) {L : Lgp} (h : Rd I L) : I.stubMark ↔ ∃ z : Clk × Clk, Stb I L z.1 z.2 := by
  have h1 : I.driver < I.force := sub_pos.1 hs.1
  have h2 : I.force < I.driver + fullTurn := by linarith [hs.2]
  constructor
  · rintro ⟨m, m', ⟨a1, a2, a3, a4⟩, ⟨b1, b2, b3, b4⟩, c⟩
    obtain ⟨n, hn⟩ := clk_ex h1 a1
    obtain ⟨n', hn'⟩ := clk_ex h2 b1
    refine ⟨(n, n'), ⟨fun p => ?_, ?_, rds_iff.2 fun u => ?_⟩, ⟨fun p => ?_, ?_, rds_iff.2 fun u => ?_⟩, ?_⟩
    · show n _ - n _ ≤ 0
      rw [hn, hn, sub_nonpos]; exact a2 (af_mem h1.le _) (af_mem h1.le _) (af_mono h1.le p.2)
    · show n 0 = 1
      rw [hn, af_zero, a3]
    · obtain ⟨c1, c2⟩ := a4 _ (af_mem h1.le u)
      show n u ∈ _ ∧ _ = I.stub.run (n u)
      rw [hn, rd_base h]; exact ⟨c1, c2⟩
    · show n' _ - n' _ ≤ 0
      rw [hn', hn', sub_nonpos]; exact b2 (af_mem h2.le _) (af_mem h2.le _) (af_mono h2.le p.2)
    · show n' 1 = 1
      rw [hn', af_one, b3]
    · obtain ⟨c1, c2⟩ := b4 _ (af_mem h2.le u)
      show n' u ∈ _ ∧ _ = I.stub.run (n' u)
      rw [hn', rd_base h]; exact ⟨c1, c2⟩
    · show n 1 ≠ n' 0 ∨ (n 1 = 0 ∧ n' 0 = 0)
      rw [hn, hn', af_one, af_zero]; exact c
  · rintro ⟨⟨n, n'⟩, ⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩, c⟩
    have a4 := rds_iff.1 a3
    have b4 := rds_iff.1 b3
    refine ⟨bk I.driver I.force n, bk I.force (I.driver + fullTurn) n', ⟨(bk_cont _ _ _).continuousOn, fun y _ y' _ hy => ?_, by rw [bk_left]; exact a2, fun y hy => ?_⟩,
      ⟨(bk_cont _ _ _).continuousOn, fun y _ y' _ hy => ?_, by rw [bk_right h2]; exact b2, fun y hy => ?_⟩, by rw [bk_right h1, bk_left]; exact c⟩
    · exact sub_nonpos.1 (a1 ⟨(_, _), pr_mono h1 hy⟩)
    · refine ⟨(a4 _).1, ?_⟩
      have := (a4 (projIcc 0 1 zero_le_one ((y - I.driver) / (I.force - I.driver)))).2
      rwa [af_inv h1 hy, rd_base h] at this
    · exact sub_nonpos.1 (b1 ⟨(_, _), pr_mono h2 hy⟩)
    · refine ⟨(b4 _).1, ?_⟩
      have := (b4 (projIcc 0 1 zero_le_one ((y - I.force) / (I.driver + fullTurn - I.force)))).2
      rwa [af_inv h2 hy, rd_base h] at this

variable {Ω : Type} [MeasurableSpace Ω]

theorem clk_ev {n : Ω → Clk} (hn : Measurable n) (u : unitInterval) : Measurable fun ω => n ω u :=
  (ContinuousEvalConst.continuous_eval_const u).measurable.comp hn

theorem lgp_ev {L : Ω → Lgp} (hL : Measurable L) {p : Ω → unitInterval × ℝ} (hp : Measurable p) : Measurable fun ω => L ω (p ω) := by
  have := lgp_std
  have : CompleteSpace Sph := complete_of_compact
  have h : Measurable fun z : Lgp × (unitInterval × ℝ) => z.1 z.2 := continuous_eval.measurable
  exact h.comp (hL.prodMk hp)

theorem rds_meas {L : Ω → Lgp} (hL : Measurable L) {S : Ω → Curve} (hS : Measurable S) {a b : Ω → ℝ} (ha : Measurable a) (hb : Measurable b)
    {n : Ω → Clk} (hn : Measurable n) : MeasurableSet {ω | Rds (L ω) (S ω) (a ω) (b ω) (n ω)} := by
  have e := clk_ev hn
  refine (all_le (fun ω => by fun_prop) fun u => (e u).neg.max ((e u).sub_const 1)).inter (all_le (fun ω => ?_) fun u => ?_)
  · have h1 : Continuous (af (a ω) (b ω)) := by unfold af; fun_prop
    have h2 := N17_2Window.continuous_run (S ω)
    exact ((L ω).continuous.comp (continuous_const.prodMk h1)).dist (h2.comp (n ω).continuous)
  · refine Measurable.dist (lgp_ev hL (measurable_const.prodMk ?_)) (run_meas hS (e u))
    exact ha.add ((hb.sub ha).const_mul _)

theorem stb_meas {I : Ω → AnnularCut} (hI : Measurable I) {L : Ω → Lgp} (hL : Measurable L) {n n' : Ω → Clk} (hn : Measurable n) (hn' : Measurable n') :
    MeasurableSet {ω | Stb (I ω) (L ω) (n ω) (n' ω)} := by
  have hd := Piece.measurable_driver.comp hI
  have hf := Piece.measurable_force.comp hI
  have hS := Piece.measurable_gc.comp hI
  have e := clk_ev hn
  have e' := clk_ev hn'
  have h1 : MeasurableSet {ω | ∀ p : {p : unitInterval × unitInterval // p.1 ≤ p.2}, n ω p.1.2 - n ω p.1.1 ≤ 0} :=
    all_le (fun ω => by fun_prop) fun p => (e _).sub (e _)
  have h2 : MeasurableSet {ω | ∀ p : {p : unitInterval × unitInterval // p.1 ≤ p.2}, n' ω p.1.1 - n' ω p.1.2 ≤ 0} :=
    all_le (fun ω => by fun_prop) fun p => (e' _).sub (e' _)
  have h3 : MeasurableSet {ω | n ω 0 = 1} := measurableSet_eq_fun (e 0) measurable_const
  have h4 : MeasurableSet {ω | n' ω 1 = 1} := measurableSet_eq_fun (e' 1) measurable_const
  have h5 : MeasurableSet {ω | n ω 1 ≠ n' ω 0} := (measurableSet_eq_fun (e 1) (e' 0)).compl
  have h6 : MeasurableSet {ω | n ω 1 = 0 ∧ n' ω 0 = 0} := (measurableSet_eq_fun (e 1) measurable_const).inter (measurableSet_eq_fun (e' 0) measurable_const)
  exact (h1.inter (h3.inter (rds_meas hL hS hd hf hn))).inter ((h2.inter (h4.inter (rds_meas hL hS hf (hd.add_const _) hn'))).inter (h5.union h6))

end IGBlueprint.Lib.N78_CcdFin
