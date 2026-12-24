import IGBlueprint.Lib.N78_MydSem
import IGBlueprint.Lib.N78_MxaBar

/-!
# Node 78.1: `BareMeas` is a theorem

`noBank_meas`: no segment of the bank is a Borel condition on the curve. `nb_meas`: the clauses of `Nb` are Borel, since the words and curves which have a
run are a Borel set (`N78_Kme.exists_reader`). `bad_ana`: the pairs of a marked cut with a chamber without a run are a projection of a Borel set.
**`bareMeas`**: on the successes of the sample the event of the two facts is measurable up to a null set.
-/

set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Classical

namespace IGBlueprint.Lib.N78_Myd

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib IGBlueprint.Lib.N78_Mhd IGBlueprint.Lib.N78_Mhg IGBlueprint.Lib.N78_Mug
open IGBlueprint.Lib.N77_1Fin (Ana)
open IGBlueprint.Lib.N77_3Fin (HP Maps ext)
open scoped IGBlueprint.Lib.N78_CcdFin
open IGBlueprint.Lib.N78_CcdFin (Pth lk_meas bt_meas)
open IGBlueprint.Lib.N78_Muc (Ox ww ox_meas ww_meas)

attribute [-instance] IGBlueprint.curveTopology instEDistOnePoint instWeakPseudoEMetricSpaceOnePoint instWeakEMetricSpaceOnePoint
attribute [local instance] Piece.GACross.sph_borel IGBlueprint.Lib.CurveBorel.sphMetric IGBlueprint.Lib.CurveBorel.sph_secondCountable

/-! ### No segment of the bank -/

/-- Rational heights are enough. -/
theorem noBank_iff {A : Curve} : N78_Mue.NoBank A ↔ ∀ q r : ℚ, q < r → ∃ y : ℚ, (q < y ∧ y < r) ∧ pt (((y : ℝ) : ℂ) * Complex.I) ∉ A.trace := by
  have hc := N78_Mue.bank_closed A 0
  have e : {y : ℝ | pt (deck 0 ((y : ℂ) * Complex.I)) ∈ A.trace} = {y : ℝ | pt ((y : ℂ) * Complex.I) ∈ A.trace} := by
    ext y; simp [deck]
  rw [e] at hc
  constructor
  · intro h q r hqr
    obtain ⟨y, hy, hn⟩ := h q r (by exact_mod_cast hqr)
    obtain ⟨t, ht⟩ := (Rat.denseRange_cast (𝕜 := ℝ)).exists_mem_open (isOpen_Ioo.inter hc.isOpen_compl) ⟨y, hy, hn⟩
    exact ⟨t, ⟨by exact_mod_cast ht.1.1, by exact_mod_cast ht.1.2⟩, ht.2⟩
  · intro h y₁ y₂ hy
    obtain ⟨q, q1, q2⟩ := exists_rat_btwn hy
    obtain ⟨r, r1, r2⟩ := exists_rat_btwn q2
    obtain ⟨t, ⟨t1, t2⟩, hn⟩ := h q r (by exact_mod_cast r1)
    exact ⟨t, ⟨q1.trans (by exact_mod_cast t1), lt_trans (by exact_mod_cast t2) r2⟩, hn⟩

theorem noBank_meas {Ω : Type} [MeasurableSpace Ω] {A : Ω → Curve} (hA : Measurable A) : Measurable fun ω => N78_Mue.NoBank (A ω) := by
  have h : Measurable fun ω => ∀ q r : ℚ, q < r → ∃ y : ℚ, (q < y ∧ y < r) ∧ pt (((y : ℝ) : ℂ) * Complex.I) ∉ (A ω).trace :=
    .forall fun q => .forall fun r => .imp measurable_const (.exists fun y => measurable_const.and
      (measurableSet_setOfPred.1 (in_meas hA measurable_const)).not)
  exact (funext fun ω => propext noBank_iff : (fun ω => N78_Mue.NoBank (A ω)) = _) ▸ h

/-! ### The clauses on codes -/

theorem nb_meas {G : Set (Word × Curve)} (hG : MeasurableSet G) (p : PairParameters) (s : Bool) {Ω : Type} [MeasurableSpace Ω] {I : Ω → AnnularCut} (hI : Measurable I)
    {A B : Ω → Curve} (hA : Measurable A) (hB : Measurable B) {c : Ω → Nc} (hc : Measurable c) : Measurable fun ω => Nb G p s (I ω) (A ω) (B ω) (c ω) := by
  have P {S : Set Ω} (h : MeasurableSet S) : Measurable fun ω => ω ∈ S := measurableSet_setOfPred.1 h
  have hm : Measurable fun ω => (I ω).modulus := Piece.measurable_gs.comp hI
  have hb : Measurable fun ω => (c ω).1.1.1 := hc.fst.fst.fst
  have hf : Measurable fun ω => (c ω).1.1.2.1 := hc.fst.fst.snd.fst
  have hy : Measurable fun ω => (c ω).1.1.2.2 := hc.fst.fst.snd.snd
  have hv : Measurable fun ω => (c ω).1.2.1 := hc.fst.snd.fst
  have hxs : Measurable fun ω => (c ω).1.2.2 := hc.fst.snd.snd
  have hh : Measurable fun ω => (c ω).2.1 := hc.snd.fst
  have hd : Measurable fun ω => (c ω).2.2 := hc.snd.snd
  have a1 := P (lk_meas hb.fst.fst hA)
  have a2 := P (bas_meas hI hb.fst.fst hb.snd.fst hb.snd.snd)
  have a3 := P (chb_m hI hA hb s hf)
  have a4 := P (fre_meas hf)
  have a5 := ptc_meas s hI hb.snd.fst hb.snd.snd hf hy
  have a6 := P (ox_meas hm hf)
  have a7 := P (trc_meas p s hI hb.fst.snd hxs hf (wd_meas p s hI (at_m hf o0) hy) hv)
  have a8 := P (tight_meas hv)
  have a9 := mid_meas hm hf hh
  have b1 := P (sub_meas hd)
  have hpc : Measurable fun ω => pcb (I ω).modulus (c ω).1.1.2.1 (B ω) :=
    Measurable.ite (edge_meas hm (at_m hf o1)) (past_meas hB (at_m hf o0)) (bt_meas hB (at_m hf o0) (at_m hf o1))
  have b2 := P (measurableSet_eq_fun (post_meas hf hd) hpc)
  have b3 := etr_meas hf hB
  have b4 := (P (((ww_meas p s hI hf hy hv).prodMk hd) hG)).not
  exact (a1.and (.imp measurable_const a2)).and ((a3.and (a4.and a5)).and ((a6.imp ((a7.and a8).and a9)).and ((b1.and b2).and (b3.and b4))))

theorem nc_std : StandardBorelSpace Nc := by
  have i1 : StandardBorelSpace Curve := N56_3Fin.borel_curve
  have i4 : CompleteSpace Sph := complete_of_compact
  have i5 : StandardBorelSpace Maps := inferInstance
  have i6 : StandardBorelSpace Pth := inferInstance
  have j1 : StandardBorelSpace Edg := edg_std
  have j2 := N78_Muc.side_std
  have j8 : StandardBorelSpace Bc := inferInstance
  have j9 : StandardBorelSpace (Word × (ℕ → ℝ)) := inferInstance
  exact inferInstance

/-- The cut, the held path, the moving path. -/
abbrev Tr := (AnnularCut × Curve) × Curve

/-- **The marked cuts and ordered pairs with a chamber without a run are a projection of a Borel set.** -/
theorem bad_ana (p : PairParameters) (s : Bool) : Ana fun z : Tr =>
    (z.1.1.marked ∧ z.1.1.ordered (if s then (z.1.2, z.2) else (z.2, z.1.2))) ∧ Bad p s z.1.1 z.1.2 z.2 := by
  obtain ⟨G, -, hG, -, hrun, -⟩ := N78_Kme.exists_reader
  have i := nc_std
  have hI : Measurable fun w : Tr × Nc => w.1.1.1 := measurable_fst.fst.fst
  have hA : Measurable fun w : Tr × Nc => w.1.1.2 := measurable_fst.fst.snd
  have hB : Measurable fun w : Tr × Nc => w.1.2 := measurable_fst.snd
  have hc : Measurable fun w : Tr × Nc => w.2 := measurable_snd
  have h1 := (rdg_ana N78_Muc.marked_an).comp (f := fun w : Tr × Nc => (w.1.1.1, w.2.1.1.1.1.2)) (hI.prodMk hc.fst.fst.fst.fst.snd)
  have h2 := (ord_ana s).comp (f := fun w : Tr × Nc => w.1) measurable_fst
  have h3 := Ana.of_meas (nb_meas hG p s hI hA hB hc)
  refine ((h1.and h2).and h3).ex.congr fun z => ?_
  constructor
  · rintro ⟨c, ⟨⟨a, b⟩, -, d⟩, e⟩
    exact ⟨⟨a, d⟩, (noRun_iff hrun a d).2 ⟨c, b, e⟩⟩
  · rintro ⟨⟨a, d⟩, h⟩
    obtain ⟨c, b, e⟩ := (noRun_iff hrun a d).1 h
    exact ⟨c, ⟨⟨a, b⟩, a.2.2.2.1, d⟩, e⟩

/-- `Runs` is the absence of a chamber without a run. -/
theorem runs_iff (p : PairParameters) (I : AnnularCut) (j : Bool) (A B : Curve) : N78_Mue.Runs p I (pairAt j A B) j ↔ ¬ Bad p (!j) I A B := by
  have e1 : pr (pairAt j A B) j = A := by cases j <;> rfl
  have e2 : pr (pairAt j A B) (!j) = B := by cases j <;> rfl
  unfold N78_Mue.Runs Bad
  rw [e1, e2]
  push Not
  rfl

/-- **`N78_Mxa.BareMeas`.** -/
theorem bareMeas : N78_Mxa.BareMeas := by
  intro p P hp hP u hu δ hm ht J hJ e S D hae j
  have := cut_standard
  have : StandardBorelSpace Curve := N56_3Fin.borel_curve
  set μ' := S.μ.restrict (won hae) with hμ'
  set c : S.Ω → Tr := fun ω => (((shown hae j ω).1.1, (shown hae j ω).1.2.2), (shown hae j ω).2) with hcd
  have hs := shown_meas hae j
  have hc : Measurable c := (hs.fst.fst.prodMk hs.fst.snd.snd).prodMk hs.snd
  have hn := ((bad_ana p (!j)).null (μ'.map c)).preimage (Measure.QuasiMeasurePreserving.mk hc Measure.AbsolutelyContinuous.rfl)
  have hb : NullMeasurableSet {ω | N78_Mue.NoBank (shown hae j ω).2} μ' := (measurableSet_setOfPred.2 (noBank_meas hs.snd)).nullMeasurableSet
  refine (hb.diff hn).congr ?_
  have hgood : ∀ᵐ ω ∂μ', (c ω).1.1.marked ∧ (c ω).1.1.ordered (if (!j) then ((c ω).1.2, (c ω).2) else ((c ω).2, (c ω).1.2)) := by
    rw [hμ', ae_restrict_iff' (won_meas hae)]
    filter_upwards [hae.ae_eq_mk] with ω h1 h2
    have h3 : (S.trial δ u D ω).test = true := by rw [h1]; exact h2
    have h4 : (S.trial δ u D ω).data.ordered (S.trial δ u D ω).crossing := trial_ordered h3
    have hI : (S.trial δ u D ω).data.marked := (trial_facts h3 false).1
    rw [h1] at hI
    have h4' : (hae.mk _ ω).data.ordered (hae.mk _ ω).crossing := h1 ▸ h4
    refine ⟨hI, ?_⟩
    cases j <;> exact h4'
  filter_upwards [hgood] with ω hω
  refine propext ?_
  show (N78_Mue.NoBank (shown hae j ω).2 ∧ ¬ (_ ∧ Bad p (!j) (c ω).1.1 (c ω).1.2 (c ω).2)) ↔ N78_Mxa.QBare p j (shown hae j ω).1 (shown hae j ω).2
  unfold N78_Mxa.QBare
  rw [runs_iff]
  exact and_congr_right fun _ => not_congr ⟨fun h => h.2, fun h => ⟨hω, h⟩⟩

end IGBlueprint.Lib.N78_Myd
