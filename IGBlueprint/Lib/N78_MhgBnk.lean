import IGBlueprint.Lib.N78_CcdFinCrs
import IGBlueprint.Lib.N11_4ShgBor
import IGBlueprint.Lib.N79_1RulMat

/-!
# Node 78.1, the graph of the flow law: the two banks, on codes

`Bas`: `u`, `v` are the two nearest base points of the held line (`bas_iff`). `bk`: the two banks read from the cut, the line and `u`, `v`
(`pieces_eq`). Both are measurable (`bas_meas`, `bk_meas`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open IGBlueprint.Lib.N79_1FedBev (all_pos all_le run_meas)
open IGBlueprint.Lib.N78_CcdFin

namespace IGBlueprint.Lib.N78_Mhg

attribute [-instance] IGBlueprint.curveTopology
attribute [local instance] Piece.GACross.sph_borel IGBlueprint.Lib.CurveBorel.sphMetric IGBlueprint.Lib.CurveBorel.sph_secondCountable

variable {Ω : Type} [MeasurableSpace Ω]

/-- Multiplication by `i` on the sphere. -/
abbrev tI : Sph → Sph := atInfinity fun z => z * Complex.I

/-- The two banks, with the base points `u` (right) and `v` (left). -/
def bk (s : Bool) (I : AnnularCut) (A : Curve) (u v : ℝ) : Curve × Curve :=
  if s then
    (((linePiece I.force I.driver).map tI).join A, ((linePiece I.force (I.driver + fullTurn)).map tI).join (AnnularCut.liftShift A 1))
  else
    (((linePiece I.driver u).map tI).join ((AnnularCut.liftShift A (-1)).between (pt (u * Complex.I)) (AnnularCut.liftShift A (-1)).finish),
      ((linePiece I.driver v).map tI).join (A.between (pt (v * Complex.I)) A.finish))

theorem pieces_eq (s : Bool) (I : AnnularCut) (A : Curve) : I.pieces A s = bk s I A (I.nearestBase A .right) (I.nearestBase A .left) := rfl

theorem pieces_true (I : AnnularCut) (A : Curve) (u v : ℝ) : I.pieces A true = bk true I A u v := rfl

theorem cat_meas {x y : Ω → ℝ} (hx : Measurable x) (hy : Measurable y) {B : Ω → Curve} (hB : Measurable B) :
    Measurable fun ω => ((linePiece (x ω) (y ω)).map tI).join (B ω) := by
  have h1 : Measurable fun ω => (linePiece (x ω) (y ω)).map tI :=
    (N61_1.measurable_cmap N79_1Rul.cont_timesI).comp (IGBlueprint.Lib.N11_4Shg.meas_line.comp (hx.prodMk hy))
  exact CurveMeas.measurable_join.comp (h1.prodMk hB)

theorem ipt_meas {x : Ω → ℝ} (hx : Measurable x) : Measurable fun ω => pt ((x ω : ℂ) * Complex.I) :=
  Piece.GACross.continuous_pt.measurable.comp ((Complex.measurable_ofReal.comp hx).mul_const _)

theorem bk_meas (s : Bool) {I : Ω → AnnularCut} (hI : Measurable I) {A : Ω → Curve} (hA : Measurable A) {u v : Ω → ℝ} (hu : Measurable u) (hv : Measurable v) :
    Measurable fun ω => bk s (I ω) (A ω) (u ω) (v ω) := by
  have hd := Piece.measurable_driver.comp hI
  have hf := Piece.measurable_force.comp hI
  have hsh : ∀ j : ℤ, Measurable fun ω => AnnularCut.liftShift (A ω) j := fun j => (N61_1.measurable_cmap (N79_1Rul.cont_deck j)).comp hA
  have hfin : ∀ {B : Ω → Curve}, Measurable B → Measurable fun ω => (B ω).finish := fun h => run_meas h measurable_const
  cases s
  · exact (cat_meas hd hu (bt_meas (hsh _) (ipt_meas hu) (hfin (hsh _)))).prodMk (cat_meas hd hv (bt_meas hA (ipt_meas hv) (hfin hA)))
  · exact (cat_meas hf hd hA).prodMk (cat_meas hf (hd.add_const _) (hsh 1))

/-! ### The nearest base points -/

/-- `u` is the largest height in `[a, b]` of the path `g` on the vertical axis. -/
def Top (g : unitInterval → ℂ) (a b u : ℝ) : Prop :=
  (¬ ∀ t, 0 < dist (g t) ((u : ℂ) * Complex.I)) ∧ a ≤ u ∧ u ≤ b ∧
    ∀ z : Ioi (0 : ℝ) × unitInterval, 0 < dist (g z.2) (((u + z.1 : ℝ) : ℂ) * Complex.I) + max (u + z.1 - b) 0

/-- `v` is the smallest height in `[a, b]`. -/
def Bot (g : unitInterval → ℂ) (a b v : ℝ) : Prop :=
  (¬ ∀ t, 0 < dist (g t) ((v : ℂ) * Complex.I)) ∧ a ≤ v ∧ v ≤ b ∧
    ∀ z : Ioi (0 : ℝ) × unitInterval, 0 < dist (g z.2) (((v - z.1 : ℝ) : ℂ) * Complex.I) + max (a - (v - z.1)) 0

theorem hit_iff {g : unitInterval → ℂ} {u : ℝ} : (¬ ∀ t, 0 < dist (g t) ((u : ℂ) * Complex.I)) ↔ ∃ t, g t = (u : ℂ) * Complex.I := by
  simp only [dist_pos, not_forall, not_not, ne_eq]

theorem top_iff {g : unitInterval → ℂ} {a b u : ℝ} : Top g a b u ↔ IsGreatest {y ∈ Icc a b | ∃ t, g t = (y : ℂ) * Complex.I} u := by
  unfold Top
  rw [hit_iff]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨⟨⟨h2, h3⟩, h1⟩, ?_⟩
    rintro y ⟨⟨-, hy⟩, t, ht⟩
    by_contra hn
    have h5 := h4 (⟨y - u, sub_pos.2 (not_le.1 hn)⟩, t)
    simp only [add_sub_cancel, ht, dist_self, zero_add, max_eq_right (sub_nonpos.2 hy), lt_irrefl] at h5
  · rintro ⟨⟨⟨h2, h3⟩, h1⟩, h4⟩
    refine ⟨h1, h2, h3, fun z => ?_⟩
    by_contra hn
    have hz : (0 : ℝ) < z.1 := z.1.2
    have h5 := dist_nonneg (x := g z.2) (y := ((u + z.1 : ℝ) : ℂ) * Complex.I)
    have h6 := le_max_right (u + z.1 - b) 0
    have h7 := le_max_left (u + z.1 - b) 0
    have h8 : g z.2 = ((u + z.1 : ℝ) : ℂ) * Complex.I := dist_eq_zero.1 (by linarith)
    have := h4 ⟨⟨by linarith, by linarith⟩, z.2, h8⟩
    linarith

theorem bot_iff {g : unitInterval → ℂ} {a b v : ℝ} : Bot g a b v ↔ IsLeast {y ∈ Icc a b | ∃ t, g t = (y : ℂ) * Complex.I} v := by
  unfold Bot
  rw [hit_iff]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨⟨⟨h2, h3⟩, h1⟩, ?_⟩
    rintro y ⟨⟨hy, -⟩, t, ht⟩
    by_contra hn
    have h5 := h4 (⟨v - y, sub_pos.2 (not_le.1 hn)⟩, t)
    simp only [sub_sub_cancel, ht, dist_self, zero_add, max_eq_right (sub_nonpos.2 hy), lt_irrefl] at h5
  · rintro ⟨⟨⟨h2, h3⟩, h1⟩, h4⟩
    refine ⟨h1, h2, h3, fun z => ?_⟩
    by_contra hn
    have hz : (0 : ℝ) < z.1 := z.1.2
    have h5 := dist_nonneg (x := g z.2) (y := ((v - z.1 : ℝ) : ℂ) * Complex.I)
    have h6 := le_max_right (a - (v - z.1)) 0
    have h7 := le_max_left (a - (v - z.1)) 0
    have h8 : g z.2 = ((v - z.1 : ℝ) : ℂ) * Complex.I := dist_eq_zero.1 (by linarith)
    have := h4 ⟨⟨by linarith, by linarith⟩, z.2, h8⟩
    linarith

theorem hits_compact {g : unitInterval → ℂ} (hg : Continuous g) (a b : ℝ) : IsCompact {y ∈ Icc a b | ∃ t, g t = (y : ℂ) * Complex.I} := by
  have h1 : IsClosed (range g) := (isCompact_range hg).isClosed
  exact isCompact_Icc.inter_right (h1.preimage (show Continuous fun y : ℝ => (y : ℂ) * Complex.I by fun_prop))

/-- `u`, `v` are the nearest base points. -/
def Bas (I : AnnularCut) (β : Pth) (u v : ℝ) : Prop :=
  Top (fun t => deck (-1) (β t)) (I.force - fullTurn) I.driver u ∧ Bot β I.driver I.force v

theorem shift_mem {A : Curve} {β : Pth} (h : Lk β A) (j : ℤ) (z : ℂ) : pt z ∈ (AnnularCut.liftShift A j).trace ↔ ∃ t, deck j (β t) = z := by
  rw [N79_1Rul.shift_trace, trace_lk h]
  constructor
  · rintro ⟨_, ⟨t, rfl⟩, e⟩
    exact ⟨t, OnePoint.coe_injective e⟩
  · rintro ⟨t, rfl⟩
    exact ⟨_, ⟨t, rfl⟩, rfl⟩

theorem trace_mem {A : Curve} {β : Pth} (h : Lk β A) (z : ℂ) : pt z ∈ A.trace ↔ ∃ t, β t = z := by
  rw [trace_lk h]
  exact ⟨fun ⟨t, e⟩ => ⟨t, OnePoint.coe_injective e⟩, fun ⟨t, e⟩ => ⟨t, congrArg pt e⟩⟩

theorem bas_iff {I : AnnularCut} (hI : I.force - I.driver ∈ Icc 0 fullTurn) {A : Curve} {β : Pth} (h : Lk β A) (hs : A.start = I.start true) {u v : ℝ} :
    Bas I β u v ↔ u = I.nearestBase A .right ∧ v = I.nearestBase A .left := by
  have h0 : β 0 = (I.force : ℂ) * Complex.I := by
    have h1 := (h 0).trans hs
    exact OnePoint.coe_injective h1
  have e1 : I.nearestBase A .right = sSup {y ∈ Icc (I.force - fullTurn) I.driver | ∃ t, deck (-1) (β t) = (y : ℂ) * Complex.I} := by
    unfold AnnularCut.nearestBase; simp only [shift_mem h, ite_true]
  have e2 : I.nearestBase A .left = sInf {y ∈ Icc I.driver I.force | ∃ t, β t = (y : ℂ) * Complex.I} := by
    unfold AnnularCut.nearestBase; simp only [trace_mem h, reduceCtorEq, ite_false]
  have k1 := (hits_compact ((deck_cont (-1)).comp β.continuous) (I.force - fullTurn) I.driver).isGreatest_sSup
    ⟨I.force - fullTurn, ⟨le_rfl, by linarith [hI.2]⟩, 0, by simp only [Function.comp, h0, deck]; push_cast; ring⟩
  have k2 := (hits_compact β.continuous I.driver I.force).isLeast_sInf ⟨I.force, ⟨by linarith [hI.1], le_rfl⟩, 0, h0⟩
  unfold Bas
  rw [top_iff, bot_iff, e1, e2]
  exact and_congr ⟨fun h => h.unique k1, fun h => h ▸ k1⟩ ⟨fun h => h.unique k2, fun h => h ▸ k2⟩

theorem top_meas {g : Ω → unitInterval → ℂ} (hc : ∀ ω, Continuous (g ω)) (hg : ∀ t, Measurable fun ω => g ω t) {a b u : Ω → ℝ} (ha : Measurable a)
    (hb : Measurable b) (hu : Measurable u) : MeasurableSet {ω | Top (g ω) (a ω) (b ω) (u ω)} := by
  have s1 : SigmaCompactSpace (Ioi (0 : ℝ)) := sigma_open isOpen_Ioi
  have h1 : MeasurableSet {ω | ∀ t, 0 < dist (g ω t) ((u ω : ℂ) * Complex.I)} :=
    all_pos (fun ω => by have := hc ω; fun_prop) fun t => (hg t).dist ((Complex.measurable_ofReal.comp hu).mul_const _)
  have h2 : MeasurableSet {ω | ∀ z : Ioi (0 : ℝ) × unitInterval, 0 < dist (g ω z.2) (((u ω + z.1 : ℝ) : ℂ) * Complex.I) + max (u ω + z.1 - b ω) 0} :=
    all_pos (fun ω => by have := hc ω; fun_prop) fun z => ((hg _).dist ((Complex.measurable_ofReal.comp (hu.add_const _)).mul_const _)).add
      (((hu.add_const _).sub hb).max measurable_const)
  exact h1.compl.inter ((measurableSet_le ha hu).inter ((measurableSet_le hu hb).inter h2))

theorem bot_meas {g : Ω → unitInterval → ℂ} (hc : ∀ ω, Continuous (g ω)) (hg : ∀ t, Measurable fun ω => g ω t) {a b u : Ω → ℝ} (ha : Measurable a)
    (hb : Measurable b) (hu : Measurable u) : MeasurableSet {ω | Bot (g ω) (a ω) (b ω) (u ω)} := by
  have s1 : SigmaCompactSpace (Ioi (0 : ℝ)) := sigma_open isOpen_Ioi
  have h1 : MeasurableSet {ω | ∀ t, 0 < dist (g ω t) ((u ω : ℂ) * Complex.I)} :=
    all_pos (fun ω => by have := hc ω; fun_prop) fun t => (hg t).dist ((Complex.measurable_ofReal.comp hu).mul_const _)
  have h2 : MeasurableSet {ω | ∀ z : Ioi (0 : ℝ) × unitInterval, 0 < dist (g ω z.2) (((u ω - z.1 : ℝ) : ℂ) * Complex.I) + max (a ω - (u ω - z.1)) 0} :=
    all_pos (fun ω => by have := hc ω; fun_prop) fun z => ((hg _).dist ((Complex.measurable_ofReal.comp (hu.sub_const _)).mul_const _)).add
      ((ha.sub (hu.sub_const _)).max measurable_const)
  exact h1.compl.inter ((measurableSet_le ha hu).inter ((measurableSet_le hu hb).inter h2))

theorem bas_meas {I : Ω → AnnularCut} (hI : Measurable I) {β : Ω → Pth} (hβ : Measurable β) {u v : Ω → ℝ} (hu : Measurable u) (hv : Measurable v) :
    MeasurableSet {ω | Bas (I ω) (β ω) (u ω) (v ω)} := by
  have hd := Piece.measurable_driver.comp hI
  have hf := Piece.measurable_force.comp hI
  exact (top_meas (g := fun ω t => deck (-1) (β ω t)) (fun ω => (deck_cont _).comp (β ω).continuous)
    (fun t => (deck_cont _).measurable.comp (ev_meas hβ t)) (hf.sub_const _) hd hu).inter
    (bot_meas (g := fun ω t => β ω t) (fun ω => (β ω).continuous) (fun t => ev_meas hβ t) hd hf hv)

end IGBlueprint.Lib.N78_Mhg
