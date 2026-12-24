import IGBlueprint.Lib.N78_MhgBnk
import IGBlueprint.Lib.N78_MhgTrm
import IGBlueprint.Lib.N78_MhgEvt
import IGBlueprint.Lib.N78_MhgGeo
import IGBlueprint.Lib.N78_MhdDef
import IGBlueprint.Lib.N8_1FinSb

/-!
# Node 78.1, the graph of the flow law: the codes

`Bc`: the held line, the disk angle, the base points. `Lc`: the last chamber with its word. `Kc`: one complete chamber with its field; the first bit says
whether the index is used. `Geo`, `Lws`: what the codes have to satisfy. `geoB_iff`: `Geo` read on codes.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open IGBlueprint.Lib.N79_1FedBev (all_pos)
open IGBlueprint.Lib.N78_CcdFin (Lin Fam sd sigma_open Pth Lk ln ln_lin ln_fam above_eq below_eq lk_meas ev_meas lk_ex)
open IGBlueprint.E3 (HeldPath)
open IGBlueprint.Lib.N77_3Fin (HP Maps ext ext_cont ext_eq)

namespace IGBlueprint.Lib.N78_Mhg

attribute [-instance] IGBlueprint.curveTopology instEDistOnePoint instWeakPseudoEMetricSpaceOnePoint instWeakEMetricSpaceOnePoint
attribute [local instance] Piece.GACross.sph_borel IGBlueprint.Lib.CurveBorel.sphMetric IGBlueprint.Lib.CurveBorel.sph_secondCountable

abbrev Bc := (Pth × Edg) × (ℝ × ℝ)
abbrev Lc := (Maps × (Side → ℝ)) × (Word × (ℕ → ℝ))
abbrev Kc := (Bool × Maps) × ((Side → ℝ) × Cde)

theorem exists_uni : ∃ U : Cde × Curve → HField, Measurable U ∧
    ∀ (ν : Measure Curve) [IsFiniteMeasure ν] (g : Curve → HField), AEMeasurable g ν → ∃ c, ∀ᵐ x ∂ν, U (c, x) = g x := by
  have i1 : StandardBorelSpace Curve := N56_3Fin.borel_curve
  have i2 : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  exact exists_universal Curve HField

/-- The universal function for the fields. -/
def uni : Cde × Curve → HField := exists_uni.choose

theorem uni_meas : Measurable uni := exists_uni.choose_spec.1

/-- The dense points. -/
def qd (i : ℕ) : ℂ := TopologicalSpace.denseSeq ℂ i

/-- The geometric clauses. -/
structure Geo (p : PairParameters) (s : Bool) (I : AnnularCut) (A : Curve) (b : Bc) (l : Lc) (k : ℕ → Kc) : Prop where
  lk : Lk b.1.1 A
  rdg : Rdg I b.1.2
  bas : s = false → Bas I b.1.1 b.2.1 b.2.2
  act : ∀ n, (k n).1.1 = true → Cht I A s (k n).1.2 ∧ (k n).1.2 o1 ∉ I.oneEdge
  last : Cht I A s l.1.1 ∧ l.1.1 o1 ∈ I.oneEdge
  fre : Fre l.1.1
  sep : ∀ n m, n ≠ m → (k n).1.1 = true → (k m).1.1 = true → ¬ InH (k m).1.2 ((k n).1.2 oi)
  cov : ∀ i, pt (qd i) ∈ I.strip \ ((I.pieces A s).1.trace ∪ (I.pieces A s).2.trace) →
    InH l.1.1 (pt (qd i)) ∨ (∃ n, (k n).1.1 = true ∧ InH (k n).1.2 (pt (qd i))) ∨ Esc I A s (qd i)
  pts : ∀ n, (k n).1.1 = true → Pts I A s ((k n).1.2 o0) (ext (k n).1.2) (k n).2.1
  ptl : Pts I A s (l.1.1 o0) (ext l.1.1) l.1.2
  trm : Trc p s I b.1.2 l.2.2 l.1.1 (wd p s I (l.1.1 o0) l.1.2) l.2.1

/-- The piece in a used chamber with its field, a constant at the other indices. -/
def Xf (k : Kc) (B : Curve) : Curve × HField :=
  if k.1.1 = true then (B.between (k.1.2 o0) (k.1.2 o1), uni (k.2.2, B)) else (Curve.const pole, uni (fun _ _ => 0, Curve.const pole))

/-- The clauses about the law. -/
structure Lws (p : PairParameters) (s : Bool) (I : AnnularCut) (A : Curve) (ν : Measure Curve) (l : Lc) (k : ℕ → Kc) : Prop where
  flw : ∀ n, (k n).1.1 = true → Flw p.q ν (ext (k n).1.2) (wd p s I ((k n).1.2 o0) (k n).2.1) fun B => uni ((k n).2.2, B)
  ind : iIndepFun (fun n B => Xf (k n) B) ν
  rst : Rst p.q I.modulus ν l.1.1 l.2.1
  bef : ∀ n m, n ≠ m → (k n).1.1 = true → (k m).1.1 = true → ∀ᵐ B ∂ν, (ch (k n).1.2).prior (ch (k m).1.2) B ∨ (ch (k m).1.2).prior (ch (k n).1.2) B
  ord : ∀ᵐ B ∂ν, I.ordered (if s then (A, B) else (B, A))

/-! ### The gap on codes -/

/-- The lower and the upper line of the gap. -/
def g1 (s : Bool) (β : Pth) : ℝ → ℂ := ln β (if s then 0 else -1)
def g2 (s : Bool) (β : Pth) : ℝ → ℂ := ln β (if s then 1 else 0)

theorem pos_ln {I : AnnularCut} {A : Curve} {β : Pth} (h : Lk β A) (j : ℤ) : ((I.extendedLine A).translate j).pos = ln β j := h.pos_eq I.modulus j

theorem pos_ln0 {I : AnnularCut} {A : Curve} {β : Pth} (h : Lk β A) : (I.extendedLine A).pos = ln β 0 := by
  rw [← pos_ln (I := I) h 0]
  funext t
  show _ = deck 0 _
  simp [deck]

theorem gap_code {I : AnnularCut} {A : Curve} {β : Pth} (h : Lk β A) (s : Bool) : I.gap A s = sd 1 (g1 s β) ∩ sd (-1) (g2 s β) := by
  cases s
  · show ((I.extendedLine A).translate (-1)).above ∩ (I.extendedLine A).below = _
    rw [above_eq, below_eq, pos_ln h, pos_ln0 h]; rfl
  · show (I.extendedLine A).above ∩ ((I.extendedLine A).translate 1).below = _
    rw [above_eq, below_eq, pos_ln h, pos_ln0 h]; rfl

theorem pieces_code {I : AnnularCut} {A : Curve} {β : Pth} {s : Bool} {u v : ℝ} (hI : I.marked) (h : Lk β A) (o : HeldPath I A s)
    (hb : s = false → Bas I β u v) : I.pieces A s = bk s I A u v := by
  cases s
  · obtain ⟨A', o⟩ := o
    obtain ⟨e1, e2⟩ := (bas_iff hI.2.2.2.2.2.2.1 h ((o.1 true).2.1)).1 (hb rfl)
    rw [pieces_eq, ← e1, ← e2]
  · rfl

/-- The base point of a side. -/
def nb (u v : ℝ) : Side → ℝ
  | .left => v
  | .right => u

/-- `Pts` on codes. -/
def Ptc (s : Bool) (I : AnnularCut) (u v : ℝ) (f : Maps) (y : Side → ℝ) : Prop :=
  s = false → f o0 = I.start false → ∀ σ, ext f (realPt (y σ)) = pt ((nb u v σ : ℂ) * Complex.I)

theorem ptc_iff {I : AnnularCut} {A : Curve} {β : Pth} {s : Bool} {u v : ℝ} (hI : I.marked) (h : Lk β A) (o : HeldPath I A s)
    (hb : s = false → Bas I β u v) (f : Maps) (y : Side → ℝ) : Pts I A s (f o0) (ext f) y ↔ Ptc s I u v f y := by
  refine forall_congr' fun hs => ?_
  subst hs
  obtain ⟨A', o⟩ := o
  obtain ⟨e1, e2⟩ := (bas_iff hI.2.2.2.2.2.2.1 h ((o.1 true).2.1)).1 (hb rfl)
  refine imp_congr_right fun _ => forall_congr' fun σ => ?_
  cases σ
  · rw [show nb u v .left = I.nearestBase A .left from e2]
  · rw [show nb u v .right = I.nearestBase A .right from e1]

/-- The condition on one dense point, with a path code. -/
def Cvb (s : Bool) (I : AnnularCut) (X Y : Curve) (β : Pth) (f : Maps) (k : ℕ → Kc) (z : ℂ) (γ : Pth) : Prop :=
  (¬ 0 < gp I.modulus X Y (pt z) ∨ InH f (pt z) ∨ ∃ n, (k n).1.1 = true ∧ InH (k n).1.2 (pt z)) ∨
    (γ 0 = z ∧ ¬ (γ 1 ∈ sd 1 (g1 s β) ∧ γ 1 ∈ sd (-1) (g2 s β)) ∧ ∀ t, 0 < gp I.modulus X Y (pt (γ t)))

/-- `Geo` on codes, without the clauses which are not Borel. -/
def GeoB (p : PairParameters) (s : Bool) (I : AnnularCut) (A : Curve) (b : Bc) (l : Lc) (k : ℕ → Kc) : Prop :=
  let m := I.modulus
  let X := (bk s I A b.2.1 b.2.2).1
  let Y := (bk s I A b.2.1 b.2.2).2
  let β := b.1.1
  Lk β A ∧ (s = false → Bas I β b.2.1 b.2.2) ∧ (∀ n, (k n).1.1 = true → Chb m X Y (g1 s β) (g2 s β) (k n).1.2 ∧
      ¬ ((k n).1.2 o1 ≠ pole ∧ (value ((k n).1.2 o1)).re = m)) ∧
    (Chb m X Y (g1 s β) (g2 s β) l.1.1 ∧ (l.1.1 o1 ≠ pole ∧ (value (l.1.1 o1)).re = m)) ∧ Fre l.1.1 ∧
    (∀ n m, n ≠ m → (k n).1.1 = true → (k m).1.1 = true → ¬ InH (k m).1.2 ((k n).1.2 oi)) ∧
    (∀ n, (k n).1.1 = true → Ptc s I b.2.1 b.2.2 (k n).1.2 (k n).2.1) ∧ Ptc s I b.2.1 b.2.2 l.1.1 l.1.2 ∧
    Trc p s I b.1.2 l.2.2 l.1.1 (wd p s I (l.1.1 o0) l.1.2) l.2.1

def CovB (s : Bool) (I : AnnularCut) (A : Curve) (b : Bc) (l : Lc) (k : ℕ → Kc) : Prop :=
  ∀ i, ∃ γ, Cvb s I (bk s I A b.2.1 b.2.2).1 (bk s I A b.2.1 b.2.2).2 b.1.1 l.1.1 k (qd i) γ

theorem cv_logic {ι : Type} [Nonempty ι] {P Q R T : Prop} {T' : ι → Prop} (h : T ↔ ∃ γ, T' γ) : (∃ γ, (¬ P ∨ Q ∨ R) ∨ T' γ) ↔ (P → Q ∨ R ∨ T) := by
  rw [exists_or, ← h, exists_const]
  tauto

theorem geoB_iff {p : PairParameters} {s : Bool} {I : AnnularCut} {A : Curve} (hI : I.marked) (o : HeldPath I A s) {b : Bc} {l : Lc} {k : ℕ → Kc} :
    Geo p s I A b l k ↔ Rdg I b.1.2 ∧ GeoB p s I A b l k ∧ CovB s I A b l k := by
  have main : Lk b.1.1 A → (s = false → Bas I b.1.1 b.2.1 b.2.2) → (∀ f, Cht I A s f ↔ Chb I.modulus (bk s I A b.2.1 b.2.2).1 (bk s I A b.2.1 b.2.2).2
      (g1 s b.1.1) (g2 s b.1.1) f) ∧ (∀ i, (∃ γ, Cvb s I (bk s I A b.2.1 b.2.2).1 (bk s I A b.2.1 b.2.2).2 b.1.1 l.1.1 k (qd i) γ) ↔
        (pt (qd i) ∈ I.strip \ ((I.pieces A s).1.trace ∪ (I.pieces A s).2.trace) →
          InH l.1.1 (pt (qd i)) ∨ (∃ n, (k n).1.1 = true ∧ InH (k n).1.2 (pt (qd i))) ∨ Esc I A s (qd i))) := by
    intro h hb
    have hp := pieces_code hI h o hb
    have hg := gap_code (I := I) h s
    refine ⟨fun f => chb_iff (s := s) hp (ln_lin _ _) (ln_lin _ _) hg f, fun i => ?_⟩
    rw [hp]
    have e1 : ∀ x, 0 < gp I.modulus (bk s I A b.2.1 b.2.2).1 (bk s I A b.2.1 b.2.2).2 x ↔
      x ∈ I.strip \ ((bk s I A b.2.1 b.2.2).1.trace ∪ (bk s I A b.2.1 b.2.2).2.trace) := fun x => gp_pos
    have e2 : Esc I A s (qd i) ↔ ∃ γ : Pth, γ 0 = qd i ∧ ¬ (γ 1 ∈ sd 1 (g1 s b.1.1) ∧ γ 1 ∈ sd (-1) (g2 s b.1.1)) ∧
        ∀ t, 0 < gp I.modulus (bk s I A b.2.1 b.2.2).1 (bk s I A b.2.1 b.2.2).2 (pt (γ t)) := by
      unfold Esc
      rw [hp, hg]
      simp only [e1]; exact Iff.rfl
    have e3 := cv_logic (P := 0 < gp I.modulus (bk s I A b.2.1 b.2.2).1 (bk s I A b.2.1 b.2.2).2 (pt (qd i))) (Q := InH l.1.1 (pt (qd i)))
      (R := ∃ n, (k n).1.1 = true ∧ InH (k n).1.2 (pt (qd i))) e2
    rw [← e1 (pt (qd i))]
    exact e3
  constructor
  · intro h
    obtain ⟨m1, m2⟩ := main h.lk h.bas
    refine ⟨h.rdg, ⟨h.lk, h.bas, fun n hn => ?_, ?_, h.fre, h.sep, fun n hn => (ptc_iff hI h.lk o h.bas _ _).1 (h.pts n hn), (ptc_iff hI h.lk o h.bas _ _).1 h.ptl, h.trm⟩,
      fun i => (m2 i).2 (h.cov i)⟩
    · obtain ⟨h1, h2⟩ := h.act n hn
      exact ⟨(m1 _).1 h1, fun h' => h2 (edge_mem.2 h')⟩
    · exact ⟨(m1 _).1 h.last.1, edge_mem.1 h.last.2⟩
  · rintro ⟨h1, ⟨h2, h3, h4, h5, h6, h7, h8, h9, h10⟩, h11⟩
    obtain ⟨m1, m2⟩ := main h2 h3
    exact ⟨h2, h1, h3, fun n hn => ⟨(m1 _).2 (h4 n hn).1, fun h => (h4 n hn).2 (edge_mem.1 h)⟩, ⟨(m1 _).2 h5.1, edge_mem.2 h5.2⟩, h6, h7,
      fun i => (m2 i).1 (h11 i), fun n hn => (ptc_iff hI h2 o h3 _ _).2 (h8 n hn), (ptc_iff hI h2 o h3 _ _).2 h9, h10⟩

end IGBlueprint.Lib.N78_Mhg
