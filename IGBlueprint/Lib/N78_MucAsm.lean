import IGBlueprint.Lib.N78_MucTxt
import IGBlueprint.Lib.N78_MucHld
import IGBlueprint.Lib.N78_MhgAna
import IGBlueprint.Lib.N78_CcdFinCrs
import IGBlueprint.Lib.N78_MhdLoc

/-!
# Node 78.1: `held_aemeasurable` and `pair_aemeasurable` from the parts

A function with an analytic graph is measurable for every finite measure (`Ana.graph`); the good data are cut down to a Borel set of full measure.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Classical
open IGBlueprint.Lib.N77_1Fin (Ana)
open scoped IGBlueprint.Lib.N78_CcdFin
open IGBlueprint.Lib.N78_CcdFin (Pth Lk Rd Ze Lgp lgp_std read_ana marked_ana lk_ex lk_meas br br_eq br_meas sp fr fr_zero rd_ex ze_ex rd_base ft_meas
  bt_meas front_meas lgp_ev)

namespace IGBlueprint.Lib.N78_Muc

open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.E3

attribute [-instance] IGBlueprint.curveTopology instEDistOnePoint instWeakPseudoEMetricSpaceOnePoint instWeakEMetricSpaceOnePoint
attribute [local instance] Piece.GACross.sph_borel IGBlueprint.Lib.CurveBorel.sphMetric IGBlueprint.Lib.CurveBorel.sph_secondCountable

theorem Ana.or {X : Type} [MeasurableSpace X] {P Q : X → Prop} (h : Ana P) (h' : Ana Q) : Ana fun x => P x ∨ Q x := by
  refine (Ana.exc (P := fun n x => if n = 0 then P x else Q x) fun n => ?_).congr fun x => ?_
  · by_cases hn : n = 0
    · simpa only [hn, ite_true] using h
    · simpa only [hn, ite_false] using h'
  · constructor
    · rintro ⟨n, hn⟩
      by_cases h0 : n = 0
      · exact Or.inl (by simpa [h0] using hn)
      · exact Or.inr (by simpa [h0] using hn)
    · rintro (hx | hx)
      · exact ⟨0, by simpa using hx⟩
      · exact ⟨1, by simpa using hx⟩

/-- The held value of the first path has an analytic graph: no pockets there. -/
theorem value_ana_first {p : PairParameters} (hC : ChamberAna p) : Ana fun z : ((AnnularCut × Curve) × ℂ) × ℝ =>
    z.1.1.1.marked ∧ HeldPath z.1.1.1 z.1.1.2 true ∧ HeldValueAt p z.1.1.1 z.1.1.2 true z.1.2 z.2 := by
  refine (hC true).congr fun z => ?_
  rw [valueAt_iff]
  simp

/-- The held value has an analytic graph. -/
theorem value_ana {p : PairParameters} (hC : ChamberAna p) (hP : PocketAna p) (second : Bool) : Ana fun z : ((AnnularCut × Curve) × ℂ) × ℝ =>
    z.1.1.1.marked ∧ HeldPath z.1.1.1 z.1.1.2 second ∧ HeldValueAt p z.1.1.1 z.1.1.2 second z.1.2 z.2 := by
  cases second
  · refine (Ana.or (hC false) hP).congr fun z => ?_
    rw [valueAt_iff]
    constructor
    · rintro (⟨a, b, c⟩ | ⟨a, b, c⟩)
      · exact ⟨a, b, Or.inl c⟩
      · exact ⟨a, b, Or.inr ⟨rfl, c⟩⟩
    · rintro ⟨a, b, c | ⟨-, c⟩⟩
      · exact Or.inl ⟨a, b, c⟩
      · exact Or.inr ⟨a, b, c⟩
  · exact value_ana_first hC

/-! ### `logCrossing` on codes -/

theorem marked_an : Ana fun I : AnnularCut => I.marked := marked_ana IGBlueprint.Piece.rayAnalytic

/-- A held path is finite and stays in the closed strip. -/
theorem held_arm {I : AnnularCut} (hI : I.marked) {A : Curve} {second : Bool} (h : HeldPath I A second) :
    A.Simple ∧ pole ∉ A.trace ∧ ∀ t ∈ Icc (0 : ℝ) 1, (value (A.run t)).re ∈ Icc 0 I.modulus := by
  obtain ⟨B, o⟩ := h
  obtain ⟨-, -, ⟨y, P⟩, -⟩ := N78_Mhd.exists_seat hI o
  exact ⟨P.simple, P.pole, P.re⟩

/-- `logCrossing` on the codes of the path and of the log map. -/
def Lgc (I : AnnularCut) (j : Bool) (F A : Curve) (L : Lgp) (β : Pth) : Prop :=
  Lk β A ∧ Curve.ofRaw (br L I.modulus β) = F.part (F.firstTime {sp I L j}) (F.firstTime {q | fr I q = 0}) ∧ A.start = I.start j

theorem lgc_iff {I : AnnularCut} (hI : I.marked) {j second : Bool} {F A : Curve} (hA : HeldPath I A second) :
    logCrossing I j F A ↔ ∃ L β, Rd I L ∧ Lgc I j F A L β := by
  obtain ⟨h1, h2, h3⟩ := held_arm hI hA
  have hsp : ∀ {L}, Rd I L → (if j then I.logPoint (I.force * Complex.I) else I.stub.finish) = sp I L j := by
    intro L hL; cases j
    · rfl
    · exact (rd_base hL I.force).symm
  have hrg : ∀ {β : Pth}, Lk β A → ∀ t, max (-(β t).re) ((β t).re - I.modulus) ≤ 0 := fun {β} hβ t => by
    have e : value (A.run t) = β t := hβ.val t.2
    have h4 := h3 t t.2
    rw [e] at h4
    exact max_le (by linarith [h4.1]) (by linarith [h4.2])
  unfold logCrossing Lgc
  constructor
  · rintro ⟨a, b⟩
    obtain ⟨L, hL⟩ := rd_ex hI
    obtain ⟨β, hβ⟩ := lk_ex h1 h2
    refine ⟨L, β, hL, hβ, ?_, b⟩
    rw [← br_eq hI.2.2.2.1 hL hβ (hrg hβ), fr_zero hI.1, ← hsp hL]; exact a
  · rintro ⟨L, β, hL, hβ, a, b⟩
    refine ⟨?_, b⟩
    rw [← br_eq hI.2.2.2.1 hL hβ (hrg hβ), fr_zero hI.1, ← hsp hL] at a; exact a

theorem lgc_meas {Ω : Type} [MeasurableSpace Ω] (j : Bool) {I : Ω → AnnularCut} (hI : Measurable I) {F A : Ω → Curve} (hF : Measurable F) (hA : Measurable A)
    {L : Ω → Lgp} (hL : Measurable L) {β : Ω → Pth} (hβ : Measurable β) : Measurable fun ω => Lgc (I ω) j (F ω) (A ω) (L ω) (β ω) := by
  have hm := Piece.measurable_gs.comp hI
  have h0 : Measurable fun ω => sp (I ω) (L ω) j := by
    cases j
    · exact N79_1FedBev.run_meas (Piece.measurable_gc.comp hI) measurable_const
    · exact lgp_ev hL (measurable_const.prodMk (Piece.measurable_force.comp hI))
  have hst : Measurable fun ω => (I ω).start j := by
    cases j
    · exact N78_Mhg.ipt_meas (Piece.measurable_driver.comp hI)
    · exact N78_Mhg.ipt_meas (Piece.measurable_force.comp hI)
  have h1 : Measurable fun ω => (F ω).part ((F ω).firstTime {sp (I ω) (L ω) j}) ((F ω).firstTime {q | fr (I ω) q = 0}) :=
    CurveMeas.measurable_part.comp (hF.prodMk ((ft_meas hF h0).prodMk (front_meas hI hF)))
  exact measurableSet_setOfPred.1 ((lk_meas hβ hA).inter ((measurableSet_eq_fun (br_meas hL hm hβ) h1).inter
    (measurableSet_eq_fun (N79_1FedBev.run_meas hA measurable_const) hst)))

/-- The crossings of a given full path form a projection of a Borel set. -/
theorem cross_ana (j : Bool) : Ana fun z : (AnnularCut × Curve) × Curve => z.1.1.marked ∧ HeldCross z.1.1 j z.1.2 z.2 := by
  have i1 : StandardBorelSpace Curve := N56_3Fin.borel_curve
  have i2 := lgp_std
  have i4 : CompleteSpace Sph := complete_of_compact
  have i6 : StandardBorelSpace Pth := inferInstance
  have h1 : Ana fun w : ((AnnularCut × Curve) × Curve) × (Lgp × IGBlueprint.Piece.PhiC × Pth) =>
      (w.1.1.1.marked ∧ Rd w.1.1.1 w.2.1 ∧ Ze w.1.1.1 w.2.2.1) ∧ (0 < w.1.1.1.modulus ∧ HeldPath w.1.1.1 w.1.2 (!j)) ∧
        Lgc w.1.1.1 j w.1.1.2 w.1.2 w.2.1 w.2.2.2 := by
    refine ((read_ana marked_an).comp (f := fun w : ((AnnularCut × Curve) × Curve) × (Lgp × IGBlueprint.Piece.PhiC × Pth) => (w.1.1.1, w.2.1, w.2.2.1))
      (by fun_prop)).and (((N78_Mhg.held_ana (!j)).comp (f := fun w : ((AnnularCut × Curve) × Curve) × (Lgp × IGBlueprint.Piece.PhiC × Pth) => (w.1.1.1, w.1.2))
      (by fun_prop)).and (.of_meas ?_))
    exact lgc_meas j (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  refine h1.ex.congr fun z => ?_
  constructor
  · rintro ⟨⟨L, ζ, β⟩, ⟨a, b, -⟩, ⟨-, c⟩, d⟩
    exact ⟨a, c, (lgc_iff a c).2 ⟨L, β, b, d⟩⟩
  · rintro ⟨a, c, d⟩
    obtain ⟨L, β, b, d⟩ := (lgc_iff a c).1 d
    obtain ⟨ζ, hz⟩ := ze_ex a
    exact ⟨(L, ζ, β), ⟨a, b, hz⟩, ⟨a.2.2.2.1, c⟩, d⟩

/-! ### Functions with an analytic graph on the good data -/

/-- A property which holds almost surely holds on a Borel set of full measure. -/
theorem good_set {X : Type} [MeasurableSpace X] {M : Measure X} {P : X → Prop} (h : ∀ᵐ x ∂M, P x) :
    ∃ G : Set X, MeasurableSet G ∧ (∀ᵐ x ∂M, x ∈ G) ∧ ∀ x ∈ G, P x := by
  refine ⟨(toMeasurable M {x | ¬ P x})ᶜ, (measurableSet_toMeasurable _ _).compl, ?_, fun x hx => ?_⟩
  · rw [ae_iff]
    simp only [mem_compl_iff, not_not]
    exact (measure_toMeasurable _).trans (ae_iff.1 h)
  · by_contra h1
    exact hx (subset_toMeasurable _ _ h1)

/-- **A function whose graph over the good data is analytic, and which is one constant where the graph is empty, is measurable up to a null set.** -/
theorem graph_ae {X : Type} [MeasurableSpace X] [StandardBorelSpace X] (M : Measure X) [SFinite M] {P : X → Prop} (h : ∀ᵐ x ∂M, P x)
    {R : (X × ℂ) × ℝ → Prop} (hR : Ana R) {T : X × ℂ → ℝ} {c : ℝ} (h1 : ∀ x u y, P x → R ((x, u), y) → T (x, u) = y)
    (h2 : ∀ x u, P x → (¬ ∃ y, R ((x, u), y)) → T (x, u) = c) : AEMeasurable T (M.prod volume) := by
  obtain ⟨G, hG, hG1, hG2⟩ := good_set h
  have hae : ∀ᵐ w ∂(M.prod (volume : Measure ℂ)), w.1 ∈ G := Measure.quasiMeasurePreserving_fst.ae hG1
  have h3 : AEMeasurable (fun w : X × ℂ => if w.1 ∈ G then T w else c) (M.prod (volume : Measure ℂ)).toFinite := by
    refine Ana.graph (R := fun z : (X × ℂ) × ℝ => z.1.1 ∈ G ∧ R z) ((Ana.of_meas (measurableSet_setOfPred.1 (measurable_fst.fst hG))).and hR) (z₀ := c)
      ?_ ?_ _
    · rintro ⟨x, u⟩ y ⟨a, b⟩
      rw [ite_eq_left a]; exact h1 x u y (hG2 x a) b
    · rintro ⟨x, u⟩ hn
      by_cases a : x ∈ G
      · rw [ite_eq_left a]
        exact h2 x u (hG2 x a) fun ⟨y, hy⟩ => hn ⟨y, a, hy⟩
      · exact ite_eq_right a
  refine (h3.mono_ac (absolutelyContinuous_toFinite _)).congr ?_
  filter_upwards [hae] with w hw
  exact ite_eq_left hw

end IGBlueprint.Lib.N78_Muc

namespace IGBlueprint.E3

open IGBlueprint.Lib.N78_Muc

attribute [-instance] IGBlueprint.curveTopology instEDistOnePoint instWeakPseudoEMetricSpaceOnePoint instWeakEMetricSpaceOnePoint
attribute [local instance] IGBlueprint.Piece.GACross.sph_borel IGBlueprint.Lib.CurveBorel.sphMetric IGBlueprint.Lib.CurveBorel.sph_secondCountable

/-- **`held_aemeasurable` with the two uniquenesses among the good data**: of the crossing and of the value. -/
theorem held_aemeasurable_of {p : PairParameters} (hC : ChamberAna p) (hP : PocketAna p) (j : Bool) (M : Measure Held) [SFinite M]
    (h : ∀ᵐ z ∂M, z.2.1.marked ∧ HeldCross z.2.1 j z.2.2 (heldCross z.2.1 j z.2.2) ∧
      (∀ A, HeldCross z.2.1 j z.2.2 A → A = heldCross z.2.1 j z.2.2) ∧ OneValue p z.2.1 (heldCross z.2.1 j z.2.2) (!j)) :
    AEMeasurable (fun w : Held × ℂ => heldValue p w.1.2.1 (heldCross w.1.2.1 j w.1.2.2) (!j) w.2) (M.prod volume) := by
  have i1 : StandardBorelSpace Curve := Lib.N56_3Fin.borel_curve
  have i5 : StandardBorelSpace Held := inferInstanceAs (StandardBorelSpace (OuterObservation × AnnularCut × Curve))
  refine graph_ae M h (c := nov) (R := fun z : (Held × ℂ) × ℝ => ∃ A, (z.1.1.2.1.marked ∧ HeldCross z.1.1.2.1 j z.1.1.2.2 A) ∧
    (z.1.1.2.1.marked ∧ HeldPath z.1.1.2.1 A (!j) ∧ HeldValueAt p z.1.1.2.1 A (!j) z.1.2 z.2)) ?_ ?_ ?_
  · exact Ana.ex (P := fun w : ((Held × ℂ) × ℝ) × Curve => (w.1.1.1.2.1.marked ∧ HeldCross w.1.1.1.2.1 j w.1.1.1.2.2 w.2) ∧
      (w.1.1.1.2.1.marked ∧ HeldPath w.1.1.1.2.1 w.2 (!j) ∧ HeldValueAt p w.1.1.1.2.1 w.2 (!j) w.1.1.2 w.1.2))
      (((cross_ana j).comp (f := fun w : ((Held × ℂ) × ℝ) × Curve => ((w.1.1.1.2.1, w.1.1.1.2.2), w.2)) (by fun_prop)).and
        ((value_ana hC hP (!j)).comp (f := fun w : ((Held × ℂ) × ℝ) × Curve => (((w.1.1.1.2.1, w.2), w.1.1.2), w.1.2)) (by fun_prop)))
  · rintro z u y ⟨a, b, c, g⟩ ⟨A, ⟨-, d⟩, -, e, f⟩
    obtain rfl := c A d
    exact held_eq g f
  · rintro z u ⟨a, b, -⟩ hn
    exact held_none fun ⟨y, hy⟩ => hn ⟨y, _, ⟨a, b⟩, a, b.1, hy⟩

/-- **`pair_aemeasurable` from the parts.** Only the first path is held here, so pockets do not enter. -/
theorem pair_aemeasurable_of {p : PairParameters} (hU : ∀ I : AnnularCut, I.marked → ∀ A : Curve, HeldPath I A true → OneValue p I A true)
    (hC : ChamberAna p) (hD : CorrAna p)
    (M : Measure (AnnularCut × DirectedPair)) [SFinite M]
    (h : ∀ᵐ w ∂M, w.1.marked ∧ w.1.ordered w.2 ∧ pole ∉ w.2.1.trace ∧ pole ∉ w.2.2.trace) :
    AEMeasurable (fun w : (AnnularCut × DirectedPair) × ℂ => pairValue p w.1.1 false w.1.2 w.2) (M.prod volume) := by
  have i1 : StandardBorelSpace Curve := Lib.N56_3Fin.borel_curve
  have i5 : StandardBorelSpace (AnnularCut × DirectedPair) := inferInstanceAs (StandardBorelSpace (AnnularCut × Curve × Curve))
  refine AEMeasurable.add (f := fun w : (AnnularCut × DirectedPair) × ℂ => heldValue p w.1.1 w.1.2.1 true w.2)
    (g := fun w => cellCorr p w.1.1 w.1.2.1 true w.1.2.2 w.2) ?_ ?_
  · refine graph_ae M h (c := nov) ((value_ana_first hC).comp
      (f := fun z : ((AnnularCut × DirectedPair) × ℂ) × ℝ => (((z.1.1.1, z.1.1.2.1), z.1.2), z.2)) (by fun_prop)) ?_ ?_
    · rintro z u y ⟨a, b, -⟩ ⟨-, e, f⟩
      exact held_eq (hU _ a _ e) f
    · rintro z u ⟨a, b, -⟩ hn
      exact held_none fun ⟨y, hy⟩ => hn ⟨y, a, ⟨_, b⟩, hy⟩
  · refine graph_ae M h (c := 0) hD ?_ ?_
    · rintro z u y - ⟨-, -, e⟩
      exact e
    · rintro z u a hn
      refine dite_eq_right fun h3 => hn ⟨cellCorr p z.1 z.2.1 true z.2.2 u, a, h3, rfl⟩

end IGBlueprint.E3
