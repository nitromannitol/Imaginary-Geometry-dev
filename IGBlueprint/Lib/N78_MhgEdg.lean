import IGBlueprint.Lib.N78_CcdFinRd
import IGBlueprint.Lib.N79_1RulLevTrn
import IGBlueprint.Lib.N79_1PosTubEdg
import IGBlueprint.Lib.N7_3FinLists

/-!
# Node 78.1, the graph of the flow law: the outer edge on codes

`Rdg I E`: the continuous function `E` is the disk angle of the outer edge; this relation is a projection of a Borel set (`rdg_ana`). With `E` the
outer datum `rightHeight` and its changes are measurable (`rh_eq`, `ok_iff`, `rh_meas`, `ok_meas`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open IGBlueprint.Lib.N77_1Fin (Ana)
open IGBlueprint.Lib.N78_CcdFin
open IGBlueprint.Piece (PhiC Near)

namespace IGBlueprint.Lib.N78_Mhg

variable {Ω : Type} [MeasurableSpace Ω]

/-- Codes of the disk angle. -/
abbrev Edg := C(ℝ, ℝ)

scoped instance : MeasurableSpace Edg := borel Edg
scoped instance : BorelSpace Edg := ⟨rfl⟩

theorem edg_std : StandardBorelSpace Edg := inferInstance

def Rdg (I : AnnularCut) (E : Edg) : Prop := ∀ y, E y = I.edgeAngle y

theorem rdg_ex {I : AnnularCut} (hI : I.marked) : ∃ E, Rdg I E := ⟨⟨I.edgeAngle, I.edgeAngle_continuous hI⟩, fun _ => rfl⟩

theorem edg_ev {E : Ω → Edg} (hE : Measurable E) {y : Ω → ℝ} (hy : Measurable y) : Measurable fun ω => E ω (y ω) := by
  have h : Measurable fun z : Edg × ℝ => z.1 z.2 := (ContinuousEval.continuous_eval : Continuous fun z : Edg × ℝ => z.1 z.2).measurable
  exact h.comp (hE.prodMk hy)

theorem rdg_ana (hM : Ana fun I : AnnularCut => I.marked) : Ana fun z : AnnularCut × Edg => z.1.marked ∧ Rdg z.1 z.2 := by
  have i1 := lgp_std
  have h1 : Ana fun w : (AnnularCut × Edg) × (Lgp × PhiC) => (w.1.1.marked ∧ Rd w.1.1 w.2.1 ∧ Ze w.1.1 w.2.2) ∧
      ∀ q : ℚ, ∃ c : ℂ, Near w.1.1.modulus w.2.2 ((w.1.1.modulus : ℂ) + ((q : ℝ) : ℂ) * Complex.I) c ∧ w.1.2 (q : ℝ) = c.im := by
    refine ((read_ana hM).comp (f := fun w : (AnnularCut × Edg) × (Lgp × PhiC) => (w.1.1, w.2.1, w.2.2)) (by fun_prop)).and (Ana.forall fun q => ?_)
    refine Ana.ex (P := fun w : ((AnnularCut × Edg) × (Lgp × PhiC)) × ℂ =>
      Near w.1.1.1.modulus w.1.2.2 ((w.1.1.1.modulus : ℂ) + ((q : ℝ) : ℂ) * Complex.I) w.2 ∧ w.1.1.2 (q : ℝ) = w.2.im) (.of_meas ?_)
    have hm : Measurable fun w : ((AnnularCut × Edg) × (Lgp × PhiC)) × ℂ => w.1.1.1.modulus := Piece.measurable_gs.comp (by fun_prop)
    have a1 := Piece.measurableSet_Near hm (Φ := fun w : ((AnnularCut × Edg) × (Lgp × PhiC)) × ℂ => w.1.2.2) (by fun_prop)
      ((Complex.measurable_ofReal.comp hm).add_const (((q : ℝ) : ℂ) * Complex.I)) (g := fun w => w.2) measurable_snd
    have a2 : MeasurableSet {w : ((AnnularCut × Edg) × (Lgp × PhiC)) × ℂ | w.1.1.2 (q : ℝ) = w.2.im} :=
      measurableSet_eq_fun (edg_ev (E := fun w : ((AnnularCut × Edg) × (Lgp × PhiC)) × ℂ => w.1.1.2) (by fun_prop) measurable_const)
        (Complex.measurable_im.comp measurable_snd)
    exact measurableSet_setOfPred.1 (a1.inter a2)
  refine h1.ex.congr fun z => ?_
  constructor
  · rintro ⟨⟨L, ζ⟩, ⟨h, -, hz⟩, h2⟩
    refine ⟨h, fun y => ?_⟩
    have h3 : z.2 ∘ ((↑) : ℚ → ℝ) = z.1.edgeAngle ∘ (↑) := funext fun q =>
      (edge_iff h hz q fun a => z.2 (q : ℝ) = a).2 (h2 q)
    exact congrFun (Rat.denseRange_cast.equalizer z.2.continuous (z.1.edgeAngle_continuous h) h3) y
  · rintro ⟨h, hE⟩
    obtain ⟨L, hL⟩ := rd_ex h
    obtain ⟨ζ, hz⟩ := ze_ex h
    exact ⟨(L, ζ), ⟨h, hL, hz⟩, fun q => (edge_iff h hz q fun a => z.2 (q : ℝ) = a).1 (hE q)⟩

/-! ### The outer datum -/

/-- The height in one turn. -/
def md (t : ℝ) : ℝ := t - fullTurn * (⌊t / fullTurn⌋ : ℤ)

theorem turn_pos : (0 : ℝ) < fullTurn := by unfold fullTurn; positivity

theorem md_mem (t : ℝ) : md t ∈ Ico 0 fullTurn := by
  have h1 := (le_div_iff₀ turn_pos).1 (Int.floor_le (t / fullTurn))
  have h2 := (div_lt_iff₀ turn_pos).1 (Int.lt_floor_add_one (t / fullTurn))
  unfold md; constructor <;> linarith

/-- `rightHeight` on codes. -/
def rh (p : PairParameters) (I : AnnularCut) (E : Edg) (t : ℝ) : ℝ :=
  (if md t ∈ Ioo 0 fullTurn then (I.outer.jumps.map fun m => if m.1 ≤ E (md t) then m.2 else 0).sum else 0) - (⌊t / fullTurn⌋ : ℤ) * p.r

theorem rh_eq (p : PairParameters) {I : AnnularCut} {E : Edg} (h : Rdg I E) (t : ℝ) : rh p I E t = I.rightHeight p t := by
  unfold rh; rw [h]; rfl

/-- The height is not one of the changes of the outer datum. -/
def Ok (I : AnnularCut) (E : Edg) (t : ℝ) : Prop :=
  md t ≠ 0 ∧ (I.outer.jumps.map fun m => if E (md t) = m.1 then (1 : ℝ) else 0).sum = 0

theorem sum_zero (l : Marks) (P : ℝ × ℝ → Prop) [DecidablePred P] : (l.map fun m => if P m then (1 : ℝ) else 0).sum = 0 ↔ ∀ m ∈ l, ¬ P m := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h1 : 0 ≤ (l.map fun m => if P m then (1 : ℝ) else 0).sum := List.sum_nonneg fun x hx => by
      obtain ⟨m, -, rfl⟩ := List.mem_map.1 hx
      split_ifs <;> norm_num
    rw [List.map_cons, List.sum_cons, List.forall_mem_cons, ← ih]
    split_ifs with h
    · exact ⟨fun h' => by linarith, fun h' => absurd h h'.1⟩
    · simp [h]

theorem ok_iff {I : AnnularCut} (hI : I.marked) {E : Edg} (h : Rdg I E) (t : ℝ) : Ok I E t ↔ md t ∉ I.rightBank.changes := by
  unfold Ok
  rw [sum_zero]
  have hj := hI.1.2.2.2.2.2.2.2.2.2.2.2.2
  have hm := md_mem t
  have h0 := N79_1Pos.edge_zero hI
  have h2 : I.edgeAngle fullTurn = fullTurn := by
    have := N79_1Pos.edge_turn hI 0
    rwa [zero_add, h0, zero_add] at this
  have key : ∀ m ∈ I.outer.jumps, (E (md t) = m.1 ↔ md t = Classical.epsilon fun y : ℝ => y ∈ Ico 0 fullTurn ∧ I.edgeAngle y = m.1) := by
    intro m hm'
    have h3 := hj m hm'
    obtain ⟨y, hy, hy'⟩ := intermediate_value_Icc turn_pos.le (I.edgeAngle_continuous hI).continuousOn (show m.1 ∈ Icc (I.edgeAngle 0) (I.edgeAngle fullTurn) by
      rw [h0, h2]; exact ⟨h3.1, h3.2.le⟩)
    have hy2 : y ≠ fullTurn := fun e => by rw [e, h2] at hy'; exact h3.2.ne hy'.symm
    obtain ⟨-, h5⟩ := Classical.epsilon_spec (p := fun y : ℝ => y ∈ Ico 0 fullTurn ∧ I.edgeAngle y = m.1) ⟨y, ⟨hy.1, lt_of_le_of_ne hy.2 hy2⟩, hy'⟩
    rw [h]
    exact ⟨fun e => (I.edgeAngle_mono hI).injective (e.trans h5.symm), fun e => by rw [e]; exact h5⟩
  have e : md t ∈ I.rightBank.changes ↔ md t = 0 ∨ ∃ m ∈ I.outer.jumps, E (md t) = m.1 := by
    show md t ∈ insert 0 (Finset.image _ (I.outer.jumps.map Prod.fst).toFinset) ↔ _
    rw [Finset.mem_insert, Finset.mem_image]
    refine or_congr Iff.rfl ⟨?_, ?_⟩
    · rintro ⟨a, ha, e⟩
      obtain ⟨m, hm', rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 ha)
      exact ⟨m, hm', (key m hm').2 e.symm⟩
    · rintro ⟨m, hm', e⟩
      exact ⟨m.1, List.mem_toFinset.2 (List.mem_map.2 ⟨m, hm', rfl⟩), ((key m hm').1 e).symm⟩
  rw [e, not_or]
  simp only [not_exists, not_and, ne_eq]

/-- The changes are isolated. -/
theorem ok_near {I : AnnularCut} {t : ℝ} (h : md t ∉ I.rightBank.changes) : ∀ᶠ x in 𝓝 t, md x ∉ I.rightBank.changes := by
  have hm := md_mem t
  have h0 : md t ≠ 0 := fun e => h (by rw [e]; exact Finset.mem_insert_self _ _)
  have h4 : md t ∈ Ioo 0 fullTurn := ⟨lt_of_le_of_ne hm.1 h0.symm, hm.2⟩
  have h6 : Tendsto (fun x : ℝ => x - fullTurn * (⌊t / fullTurn⌋ : ℤ)) (𝓝 t) (𝓝 (md t)) := (continuous_id.sub continuous_const).tendsto _
  have h7 : ∀ᶠ v in 𝓝 (md t), v ∉ I.rightBank.changes := (I.rightBank.changes.finite_toSet.isClosed.isOpen_compl).mem_nhds h
  filter_upwards [h6.eventually h7, h6.eventually (Ioo_mem_nhds h4.1 h4.2)] with x h8 h9
  have h10 : ⌊x / fullTurn⌋ = ⌊t / fullTurn⌋ := by
    rw [Int.floor_eq_iff, le_div_iff₀ turn_pos, div_lt_iff₀ turn_pos]
    constructor <;> linarith [h9.1, h9.2]
  unfold md; rw [h10]; exact h8

theorem jumps_meas {I : Ω → AnnularCut} (hI : Measurable I) : Measurable fun ω => (I ω).outer.jumps :=
  (Piece.measurable_outer_data.comp (Piece.measurable_outer.comp hI)).snd.snd.fst

theorem fl_meas {t : Ω → ℝ} (ht : Measurable t) : Measurable fun ω => ((⌊t ω / fullTurn⌋ : ℤ) : ℝ) :=
  (measurable_from_top (f := fun n : ℤ => (n : ℝ))).comp (Int.measurable_floor.comp (ht.div_const _))

theorem md_meas {t : Ω → ℝ} (ht : Measurable t) : Measurable fun ω => md (t ω) := ht.sub ((fl_meas ht).const_mul _)

theorem rh_meas (p : PairParameters) {I : Ω → AnnularCut} (hI : Measurable I) {E : Ω → Edg} (hE : Measurable E) {t : Ω → ℝ} (ht : Measurable t) :
    Measurable fun ω => rh p (I ω) (E ω) (t ω) := by
  have h1 := edg_ev hE (md_meas ht)
  refine (Measurable.ite ((md_meas ht) measurableSet_Ioo) ?_ measurable_const).sub ((fl_meas ht).mul_const _)
  exact N7_3Fin.measurable_sum (jumps_meas hI) (f := fun z : Ω × (ℝ × ℝ) => if z.2.1 ≤ E z.1 (md (t z.1)) then z.2.2 else 0)
    (Measurable.ite (measurableSet_le measurable_snd.fst (h1.comp measurable_fst)) measurable_snd.snd measurable_const)

theorem ok_meas {I : Ω → AnnularCut} (hI : Measurable I) {E : Ω → Edg} (hE : Measurable E) {t : Ω → ℝ} (ht : Measurable t) :
    MeasurableSet {ω | Ok (I ω) (E ω) (t ω)} := by
  have h1 := edg_ev hE (md_meas ht)
  have h2 := N7_3Fin.measurable_sum (jumps_meas hI) (f := fun z : Ω × (ℝ × ℝ) => if E z.1 (md (t z.1)) = z.2.1 then (1 : ℝ) else 0)
    (Measurable.ite (measurableSet_eq_fun (h1.comp measurable_fst) measurable_snd.fst) measurable_const measurable_const)
  exact (measurableSet_eq_fun (md_meas ht) measurable_const).compl.inter (measurableSet_eq_fun h2 measurable_const)

end IGBlueprint.Lib.N78_Mhg
