import IGBlueprint.Lib.N50_2FinTmc
import IGBlueprint.Lib.CurveRepMeasurable
import IGBlueprint.Lib.N4_5I

/-!
# Node 50.2, `MeasStep`: the banks are a Borel function of the path

`rel_analytic`: the relation `RelB` is analytic. `exists_banks`: there is one Borel function of the path whose value is each pair of simple curves which
has the relation to the path and the right ends.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory TopologicalSpace
open scoped Real Classical

namespace IGBlueprint.Lib.N50_2Fin

open IGBlueprint IGBlueprint.Lib

attribute [-instance] IGBlueprint.curveTopology
attribute [local instance] CurveBorel.sph_secondCountable

local notation "I" => unitInterval

theorem open_O1 : IsOpen {p : Wrb × Sph | p.2 ∈ Ot (range p.1.1)} :=
  open_Ot (K := fun w : Wrb => range w.1) (fun w => (isCompact_range w.1.continuous).isClosed) fun _ hL => (open_disj hL).preimage continuous_fst

theorem open_O2 : IsOpen {p : Wrb × Sph | p.2 ∈ Ot (rgs p.1.2)} := by
  have := finite_side
  refine open_Ot (K := fun w : Wrb => rgs w.2) (fun w => rgs_closed w.2) fun L hL => ?_
  have e : {w : Wrb | Disjoint (rgs w.2) L} = ⋂ s : Side, {w : Wrb | Disjoint (range (w.2 s)) L} := by
    ext w; simp only [mem_iInter, mem_ofPred_eq, rgs, disjoint_iUnion_left]
  rw [e]
  exact isOpen_iInter_of_finite fun s => (open_disj hL).preimage (f := fun w : Wrb => w.2 s) ((continuous_apply s).comp continuous_snd)

theorem cPt (s : Side) (t : I) : Continuous fun w : Wrb => w.2 s t := (cont_P s).comp (continuous_id.prodMk continuous_const)

theorem meas_out (s : Side) : MeasurableSet {w : Wrb | ∀ t, w.2 s t ∉ Ot (range w.1)} :=
  meas_not (open_ex (S := {p : Wrb × I | p.1.2 s p.2 ∈ Ot (range p.1.1)}) (open_O1.preimage (continuous_fst.prodMk (cont_P s)))).measurableSet
    fun w => by push Not; rfl

theorem meas_inn : MeasurableSet {w : Wrb | ∀ t, w.1 t ∉ Ot (rgs w.2)} :=
  meas_not (open_ex (S := {p : Wrb × I | p.1.1 p.2 ∈ Ot (rgs p.1.2)}) (open_O2.preimage (continuous_fst.prodMk cont_x))).measurableSet
    fun w => by push Not; rfl

theorem meas_adh (s : Side) (t : I) : MeasurableSet {w : Wrb | w.2 s t ∈ closure (Ot (range w.1))} := by
  have e : {w : Wrb | w.2 s t ∈ closure (Ot (range w.1))} =
      ⋂ B ∈ countableBasis Sph, {w : Wrb | w.2 s t ∈ B}ᶜ ∪ {w : Wrb | ∃ c, (w, c) ∈ {p : Wrb × Sph | p.2 ∈ Ot (range p.1.1)} ∩ {p | p.2 ∈ B}} := by
    ext w
    simp only [mem_iInter, mem_ofPred_eq, (isBasis_countableBasis Sph).mem_closure_iff]
    refine forall₂_congr fun B hB => ?_
    constructor
    · intro h
      by_cases hw : w.2 s t ∈ B
      · obtain ⟨c, h1, h2⟩ := h hw; exact Or.inr ⟨c, h2, h1⟩
      · exact Or.inl hw
    · rintro (h | ⟨c, h1, h2⟩) hw
      · exact absurd hw h
      · exact ⟨c, h2, h1⟩
  rw [e]
  refine MeasurableSet.biInter (countable_countableBasis Sph) fun B hB => ?_
  have hBo := (isBasis_countableBasis Sph).isOpen hB
  exact (hBo.preimage (cPt s t)).measurableSet.compl.union (open_ex (open_O1.inter (hBo.preimage continuous_snd))).measurableSet

variable {T : Type} [TopologicalSpace T] [PolishSpace T] [MeasurableSpace T] [BorelSpace T] {φ : T → Wrb}

theorem pol_prod (T Y : Type) [TopologicalSpace T] [PolishSpace T] [TopologicalSpace Y] [PolishSpace Y] : PolishSpace (T × Y) := inferInstance

/-- One disk among countably many conditions. -/
theorem ana_ex (hφ : Measurable φ) {A : Set Wrb} (hA : MeasurableSet A) {B : Set Edg} (hB : MeasurableSet B) :
    AnalyticSet {t | φ t ∈ A ∨ ∃ e, OkE (φ t).1 (φ t).2 e ∧ e ∈ B} := by
  have hpol : PolishSpace (T × Edg) := pol_prod T Edg
  have hψ : Measurable fun q : T × Edg => (φ q.1, q.2) := (hφ.comp measurable_fst).prodMk measurable_snd
  have h := N29_12Fin.analytic_proj (((hφ.comp measurable_fst) hA).union ((hψ meas_Ok).inter (measurable_snd hB)) :
    MeasurableSet {q : T × Edg | φ q.1 ∈ A ∨ (OkE (φ q.1).1 (φ q.1).2 q.2 ∧ q.2 ∈ B)}).analyticSet
  convert h using 1
  ext t
  constructor
  · rintro (h | ⟨e, h1, h2⟩)
    · exact ⟨Classical.choice inferInstance, Or.inl h⟩
    · exact ⟨e, Or.inr ⟨h1, h2⟩⟩
  · rintro ⟨e, h | h⟩
    · exact Or.inl h
    · exact Or.inr ⟨e, h⟩

/-- **The relation is analytic.** -/
theorem rel_analytic (hφ : Measurable φ) : AnalyticSet {t | RelB (φ t).1 (φ t).2} := by
  have h1 : AnalyticSet {t | (∀ s, φ t ∈ {w : Wrb | ∀ t, w.2 s t ∉ Ot (range w.1)}) ∧ φ t ∈ {w : Wrb | ∀ t, w.1 t ∉ Ot (rgs w.2)} ∧
      ∀ s n, φ t ∈ {w : Wrb | w.2 s (denseSeq I n) ∈ closure (Ot (range w.1))}} := by
    refine MeasurableSet.analyticSet ?_
    have a1 := MeasurableSet.iInter fun s => hφ (meas_out s)
    have a2 := MeasurableSet.iInter fun s => MeasurableSet.iInter fun n => hφ (meas_adh s (denseSeq I n))
    convert a1.inter ((hφ meas_inn).inter a2) using 1
    ext t; simp only [mem_inter_iff, mem_iInter, mem_preimage, mem_ofPred_eq]
  have h2 : ∀ (s : Side) (n : ℕ), AnalyticSet {t | φ t ∈ {w : Wrb | ∃ t, w.2 s (denseSeq I n) = w.2 s.opp t} ∨
      ∃ e, OkE (φ t).1 (φ t).2 e ∧ e ∈ {e : Edg | (e.2.2 s).1 < denseSeq I n} ∩ {e | denseSeq I n < (e.2.2 s).2}} := fun s n => by
    refine ana_ex hφ (closed_ex (S := {p : Wrb × I | p.1.2 s (denseSeq I n) = p.1.2 s.opp p.2})
      (isClosed_eq ((cPt s _).comp continuous_fst) (cont_P s.opp))).measurableSet ?_
    exact ((isOpen_lt (by fun_prop) continuous_const).inter (isOpen_lt continuous_const (by fun_prop))).measurableSet
  have h3 : ∀ n : ℕ, AnalyticSet {t | φ t ∈ {w : Wrb | (∃ s t, w.2 s t = denseSeq Sph n) ∨ denseSeq Sph n ∈ Ot (range w.1)} ∨
      ∃ e, OkE (φ t).1 (φ t).2 e ∧ e ∈ {e : Edg | ∃ y : Khf, y.1 ∈ half ∧ cvD (e.1 y) = denseSeq Sph n}} := fun n => by
    refine ana_ex hφ ?_ ?_
    · have a1 := MeasurableSet.iUnion fun s => (closed_ex (S := {p : Wrb × I | p.1.2 s p.2 = denseSeq Sph n})
        (isClosed_eq (cont_P s) continuous_const)).measurableSet
      have a2 := (open_O1.preimage (f := fun w : Wrb => (w, denseSeq Sph n)) (continuous_id.prodMk continuous_const)).measurableSet
      convert a1.union a2 using 1
      ext w; simp only [mem_union, mem_iUnion, mem_ofPred_eq, mem_preimage]
    · have a := meas_co (C := {p : C(Khf, ℂ) × Khf | cvD (p.1 p.2) = denseSeq Sph n}) (O := {p | p.2.1 ∈ half})
        (isClosed_eq cont_G continuous_const) (open_halfK.preimage continuous_snd)
      convert measurable_fst a using 1
      ext e; exact exists_congr fun y => and_comm
  have key := N29_12Fin.analytic_inter h1 (N29_12Fin.analytic_inter (AnalyticSet.iInter fun s => AnalyticSet.iInter (h2 s)) (AnalyticSet.iInter h3))
  convert key using 1
  ext t
  simp only [mem_inter_iff, mem_iInter, mem_ofPred_eq]
  constructor
  · intro h
    refine ⟨⟨h.out, h.inn, h.adh⟩, fun s n => (h.edge s n).imp id fun ⟨e, a, b, c⟩ => ⟨e, a, b, c⟩, fun n => ?_⟩
    rcases h.fill n with a | a | a
    exacts [Or.inl (Or.inl a), Or.inl (Or.inr a), Or.inr a]
  · rintro ⟨⟨a1, a2, a3⟩, a4, a5⟩
    refine ⟨a1, a2, a3, fun s n => (a4 s n).imp id fun ⟨e, a, b, c⟩ => ⟨e, a, b, c⟩, fun n => ?_⟩
    rcases a5 n with (a | a) | a
    exacts [Or.inl a, Or.inr (Or.inl a), Or.inr (Or.inr a)]

/-! ### The function -/

instance pol_B : PolishSpace BankPair := inferInstanceAs (PolishSpace (Side → Curve))
instance bor_B : BorelSpace BankPair := inferInstanceAs (BorelSpace (Side → Curve))

/-- The pair in the clocks of constant speed. -/
def repW (q : RawCurve × BankPair) : Wrb := (q.1, fun s => (q.2 s).rep)

theorem meas_repW : Measurable repW :=
  measurable_fst.prodMk (Measurable.of_eval fun s => CurveRepMeasurable.measurable_rep.comp ((measurable_pi_apply s).comp measurable_snd))

/-- The path and a pair of simple curves with the relation and the right ends. -/
def Pairs (x : RawCurve) (Z : BankPair) : Prop :=
  RelB x (fun s => (Z s).rep) ∧ ∀ s, (Z s).Simple ∧ (Z s).start = x 1 ∧ (Z s).finish = x 0

theorem trace_rep (c : Curve) : c.trace = range c.rep := by
  ext w; constructor
  · rintro ⟨t, ht, rfl⟩; exact ⟨⟨t, ht⟩, (N17_2Chart.run_coe c ⟨t, ht⟩).symm⟩
  · rintro ⟨t, rfl⟩; exact ⟨t, t.2, N17_2Chart.run_coe c t⟩

theorem Pairs.uniq {x : RawCurve} {Z Z' : BankPair} (h : Pairs x Z) (h' : Pairs x Z') : Z = Z' := by
  funext s
  refine N9_4Fin.simple_eq (h.2 s).1 (h'.2 s).1 ?_ ((h.2 s).2.1.trans (h'.2 s).2.1.symm) ((h.2 s).2.2.trans (h'.2 s).2.2.symm)
  rw [trace_rep, trace_rep]; exact h.1.range_eq h'.1 s

/-- **The banks are a Borel function of the path.** -/
theorem exists_banks : ∃ Φ : RawCurve → BankPair, Measurable Φ ∧ ∀ x Z, Pairs x Z → Φ x = Z := by
  have hR : AnalyticSet {q : RawCurve × BankPair | Pairs q.1 q.2} := by
    refine N29_12Fin.analytic_inter (rel_analytic (φ := repW) meas_repW) (MeasurableSet.analyticSet ?_)
    have e : ∀ (s : Side) (u v : I), MeasurableSet {q : RawCurve × BankPair | (q.2 s).rep u = q.1 v} := fun s u v =>
      (((isClosed_eq (cPt s u) (cont_x.comp (g := fun p : Wrb × I => p.1.1 p.2) (f := fun w : Wrb => (w, v)) (by fun_prop))).measurableSet).preimage meas_repW :)
    have h := MeasurableSet.iInter fun s : Side => (N4_5I.measurableSet_simple.preimage (f := fun q : RawCurve × BankPair => q.2 s)
      ((measurable_pi_apply s).comp measurable_snd)).inter ((e s 0 1).inter (e s 1 0))
    refine (congrArg MeasurableSet (Set.ext fun q => ?_)).mpr h
    simp only [mem_iInter, mem_inter_iff, mem_ofPred_eq, mem_preimage]
    refine forall_congr' fun s => and_congr_right fun _ => ?_
    have h0 : (q.2 s).start = (q.2 s).rep 0 := N17_2Chart.run_coe _ (0 : I)
    have h1 : (q.2 s).finish = (q.2 s).rep 1 := N17_2Chart.run_coe _ (1 : I)
    rw [h0, h1]
  obtain ⟨Φ, h1, h2⟩ := N29_16Fin.exists_borel_of_unique hR (N29_12Fin.analytic_proj hR) (fun x hx => hx) fun x _ y y' h h' => h.uniq h'
  exact ⟨Φ, h1, fun x Z h => (h2 x ⟨Z, h⟩).uniq h⟩

end IGBlueprint.Lib.N50_2Fin
