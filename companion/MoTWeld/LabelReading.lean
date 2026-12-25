import MoTWeld.TranslatedLength
import MoT.Anc_4_text3
import MoT.S05M5
import MoT.Sk04Join

/-!
# The labels of the wedge are read off by counting beads

`reads γ W r n` is the label of the entry `n` of the chain `r`, computed from the lengths of the left banks and the order alone. `config` is the
point measure of the labelled centered strip fields, computed in the same way. Both do not see enumeration, labels and dilations of the chain.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Weld.Labelled

open MoT.Anc MoT.S16C3B

/-- The small sizes along which we count. -/
def eps (k : ℕ) : ℝ := ((k : ℝ) + 1)⁻¹

theorem eps_pos (k : ℕ) : 0 < eps k := by unfold eps; positivity

theorem eps_lim : Tendsto eps atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall eps_pos⟩
  exact (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).congr fun n => by simp [eps]

/-- The normalization of the counts. -/
def norm₀ (γ W ε : ℝ) : ℝ :=
  (∫⁻ h, (Gauge.len .left).total γ h ^ (-wedgeDrift γ W / (Gauge.len .left).rate γ) ∂maxZero γ (-wedgeDrift γ W)).toReal *
    ε ^ (-(-wedgeDrift γ W / (Gauge.len .left).rate γ))

/-- The number of the beads before the entry `n` with left length more than `ε`. -/
def count (γ ε : ℝ) (r : RawChain HField) (n : ℕ) : ℝ≥0∞ :=
  ∑' j, if (r j).isSome ∧ lab r j < lab r n ∧ ENNReal.ofReal ε < bankTotal γ (fieldAt r j) .left then 1 else 0

/-- The label. -/
def reads (γ W : ℝ) (r : RawChain HField) (n : ℕ) : ℝ :=
  limsup (fun k => (count γ (eps k) r n).toReal / norm₀ γ W (eps k)) atTop

theorem measurable_lab (n : ℕ) : Measurable fun r : RawChain HField => lab r n := by
  have h : (fun r : RawChain HField => lab r n) = fun r => (r n).elim (0 : ℝ) Prod.fst := by
    funext r; unfold lab; cases r n <;> rfl
  rw [h]
  exact (S04J0.measurable_elim (0 : ℝ) measurable_fst).comp (measurable_pi_apply n)

theorem measurable_fieldAt (n : ℕ) : Measurable fun r : RawChain HField => fieldAt r n := by
  have h : (fun r : RawChain HField => fieldAt r n) = fun r => (r n).elim (0 : HField) Prod.snd := by
    funext r; unfold fieldAt; cases r n <;> rfl
  rw [h]
  exact (S04J0.measurable_elim (0 : HField) measurable_snd).comp (measurable_pi_apply n)

theorem measurableSet_occ (n : ℕ) : MeasurableSet {r : RawChain HField | (r n).isSome} := by
  have h : {r : RawChain HField | (r n).isSome} = (fun r => (r n).elim (0 : ℝ) fun _ => 1) ⁻¹' {1} := by
    ext r; cases h : r n <;> simp [h]
  rw [h]
  exact ((S04J0.measurable_elim (0 : ℝ) measurable_const).comp (measurable_pi_apply n)) (measurableSet_singleton _)

theorem measurable_total {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (n : ℕ) (s : Side) : Measurable fun r : RawChain HField => bankTotal γ (fieldAt r n) s :=
  (Sk04.measurable_total hγ (.len s)).comp (measurable_fieldAt n)

theorem measurable_count {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (ε : ℝ) (n : ℕ) : Measurable fun r => count γ ε r n := by
  refine Measurable.tsum fun j => Measurable.ite ?_ measurable_const measurable_const
  exact (measurableSet_occ j).inter ((measurableSet_lt (measurable_lab j) (measurable_lab n)).inter
    (measurableSet_lt measurable_const (measurable_total hγ j .left)))

theorem measurable_reads {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (W : ℝ) (n : ℕ) : Measurable fun r => reads γ W r n :=
  Measurable.limsup fun k => (measurable_count hγ (eps k) n).ennreal_toReal.div_const _

/-- A count is the number of elements of a set. -/
theorem count_eq (γ ε : ℝ) (r : RawChain HField) (n : ℕ) : (count γ ε r n).toReal =
    ({i | (r i).isSome ∧ lab r i < lab r n ∧ ENNReal.ofReal ε < (Gauge.len .left).total γ (fieldAt r i)}.ncard : ℝ) := by
  set A := {i | (r i).isSome ∧ lab r i < lab r n ∧ ENNReal.ofReal ε < (Gauge.len .left).total γ (fieldAt r i)}
  have h : count γ ε r n = (A.encard : ℝ≥0∞) := by
    rw [← ENNReal.tsum_set_one, tsum_subtype A fun _ => (1 : ℝ≥0∞)]
    refine tsum_congr fun j => ?_
    by_cases hj : j ∈ A
    · rw [indicator_of_mem hj]; exact ite_eq_left hj
    · rw [indicator_of_notMem hj]; exact ite_eq_right hj
  rw [h, Set.ncard]
  cases h : A.encard with
  | top => simp
  | coe k => simp

/-- **Under the law of the labelled wedge the label is read off.** -/
theorem ae_reads {γ W : ℝ} (h : Rng γ W) : ∀ᵐ r ∂thinRaw γ W, ∀ n, (r n).isSome → reads γ W r n = lab r n := by
  filter_upwards [anc_4_text_labels h.1 h.2.1 h.2.2 (.len .left), MoT.GEN.ae_thin h.1 h.2.1 h.2.2] with r h1 h2 n hn
  have h3 := (h1 (lab r n)).tendsto_at (x := lab r n) ⟨(h2.1 n hn).1.le, le_rfl⟩
  refine Tendsto.limsup_eq ((h3.comp eps_lim).congr fun k => ?_)
  rw [count_eq]; rfl

/-! ## The labelled centered fields -/

/-- The factor between the labels of Section 76 and those of `MoT`. -/
def fac (γ W : ℝ) : ℝ := 2 * dr γ W / γ

theorem fac_pos {γ W : ℝ} (h : Rng γ W) : 0 < fac γ W := div_pos (mul_pos two_pos (diskDrift_pos h.1 h.2)) h.1.1

/-- The label and the centered strip field of the entry `n`. -/
def mark (γ W : ℝ) (r : RawChain HField) (n : ℕ) : ℝ × Fld quantumStrip :=
  (fac γ W * reads γ W r n, centerDiskAtMedian γ (st γ (fieldAt r n)))

def config (γ W : ℝ) (r : RawChain HField) : Measure (ℝ × Fld quantumStrip) :=
  Measure.sum fun n => if (r n).isSome then Measure.dirac (mark γ W r n) else 0

theorem measurable_st (γ : ℝ) : Measurable (st γ) := measurable_chg γ conf_exp

theorem measurable_mark {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (W : ℝ) (n : ℕ) : Measurable fun r => mark γ W r n :=
  ((measurable_reads hγ W n).const_mul _).prodMk ((Disk.measurable_center hγ).comp ((measurable_st γ).comp (measurable_fieldAt n)))

theorem config_apply (γ W : ℝ) (r : RawChain HField) {A : Set (ℝ × Fld quantumStrip)} (hA : MeasurableSet A) :
    config γ W r A = ∑' n : {m // (r m).isSome}, A.indicator 1 (mark γ W r n) := by
  unfold config
  rw [Measure.sum_apply _ hA]
  refine Eq.trans ?_ (tsum_subtype {m | (r m).isSome} fun n => A.indicator (1 : ℝ × Fld quantumStrip → ℝ≥0∞) (mark γ W r n)).symm
  refine tsum_congr fun n => ?_
  by_cases h : (r n).isSome
  · rw [ite_eq_left h, indicator_of_mem (show n ∈ {m | (r m).isSome} from h), Measure.dirac_apply' _ hA]
  · rw [ite_eq_right h, indicator_of_notMem (show n ∉ {m | (r m).isSome} from h)]; rfl

theorem measurable_config {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (W : ℝ) : Measurable (config γ W) := by
  refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
  have e : (fun r => config γ W r A) = fun r => ∑' n, if (r n).isSome then A.indicator (1 : ℝ × Fld quantumStrip → ℝ≥0∞) (mark γ W r n) else 0 := by
    funext r
    unfold config
    rw [Measure.sum_apply _ hA]
    refine tsum_congr fun n => ?_
    split_ifs
    · exact Measure.dirac_apply' _ hA
    · rfl
  rw [e]
  exact Measurable.tsum fun n => Measurable.ite (measurableSet_occ n) ((measurable_one.indicator hA).comp (measurable_mark hγ W n)) measurable_const

/-! ## Invariance -/

/-- All beads of the chain are good. -/
def AllGood (γ : ℝ) (r : RawChain HField) : Prop := ∀ m, (r m).isSome → Good γ (fieldAt r m)

section same

variable {γ : ℝ} {r r' : RawChain HField} (G : AllGood γ r) {e : {m // (r m).isSome} ≃ {m // (r' m).isSome}}
  (h1 : ∀ m, ∃ a : ℝ, 0 < a ∧ fieldAt r' (e m) = chg γ hWin (mulChart a) (fieldAt r m))
  (h2 : ∀ m m' : {m // (r m).isSome}, lab r m < lab r m' ↔ lab r' (e m) < lab r' (e m'))
include G h1 h2

theorem count_same (ε : ℝ) (n : {m // (r m).isSome}) : count γ ε r' (e n) = count γ ε r n := by
  have aux : ∀ (u : RawChain HField) (k : ℕ), count γ ε u k =
      ∑' j : {m // (u m).isSome}, if lab u j < lab u k ∧ ENNReal.ofReal ε < bankTotal γ (fieldAt u j) .left then 1 else 0 := fun u k => by
    unfold count
    refine Eq.trans ?_ (tsum_subtype {m | (u m).isSome}
      fun j => if lab u j < lab u k ∧ ENNReal.ofReal ε < bankTotal γ (fieldAt u j) .left then (1 : ℝ≥0∞) else 0).symm
    refine tsum_congr fun j => ?_
    by_cases h : (u j).isSome
    · rw [indicator_of_mem (show j ∈ {m | (u m).isSome} from h)]; simp [h]
    · rw [indicator_of_notMem (show j ∉ {m | (u m).isSome} from h)]; simp [h]
  rw [aux, aux, ← e.tsum_eq]
  refine tsum_congr fun j => ?_
  obtain ⟨a, ha, h3⟩ := h1 j
  rw [h3, total_dil (G j j.2).len ha]
  simp only [h2 j n]

theorem reads_same (W : ℝ) (n : {m // (r m).isSome}) : reads γ W r' (e n) = reads γ W r n := by
  unfold reads
  simp only [count_same G h1 h2]

theorem mark_same (W : ℝ) (n : {m // (r m).isSome}) : mark γ W r' (e n) = mark γ W r n := by
  obtain ⟨a, ha, h3⟩ := h1 n
  unfold mark
  rw [reads_same G h1 h2, h3, center_dil (G n n.2) ha]

theorem config_same' (W : ℝ) : config γ W r' = config γ W r := by
  ext A hA
  rw [config_apply γ W r' hA, config_apply γ W r hA, ← e.tsum_eq]
  exact tsum_congr fun n => by rw [mark_same G h1 h2]

end same

theorem config_same {γ : ℝ} (W : ℝ) {r r' : RawChain HField} (G : AllGood γ r) (h : SameBeads γ r r') : config γ W r' = config γ W r := by
  obtain ⟨e, h1, h2⟩ := h
  exact config_same' G h1 h2 W

end MoT.Weld.Labelled
