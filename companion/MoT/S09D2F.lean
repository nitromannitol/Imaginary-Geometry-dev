import IGBlueprint.Lib.N25_6WindowReadMeas
import IGBlueprint.Lib.N29_7FinSlit
import IGBlueprint.Lib.N73_1FinSym
import IGBlueprint.Lib.N76_1FinRefl
import IGBlueprint.S76WeldingData

/-!
# Pieces 9d2 and 9e, part F: total variation of two readings which agree with high probability

`tv_le`: the laws of `X` and `Y` differ in total variation by at most `P (X ≠ Y)`. `tendsto_tv`: if almost surely `X b = Y b` for all large `b`,
the total variation tends to zero. The readings are finite families of lists of fields. No Gaussian field in it.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open QuantumZipper.TV (tvDist)
open scoped NNReal ENNReal Real Classical

namespace MoT.S09D2

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

theorem tv_le {α : Type} [MeasurableSpace α] {X Y : Ω → α} (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    tvDist (P.map X) (P.map Y) ≤ P {ω | X ω ≠ Y ω} := by
  have key : ∀ {X Y : Ω → α}, AEMeasurable X P → AEMeasurable Y P → ∀ S, MeasurableSet S →
      P.map X S - P.map Y S ≤ P {ω | X ω ≠ Y ω} := by
    intro X Y hX hY S hS
    rw [Measure.map_apply_of_aemeasurable hX hS, Measure.map_apply_of_aemeasurable hY hS, tsub_le_iff_left]
    refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
    by_cases h : X ω = Y ω
    · exact Or.inl (show Y ω ∈ S from h ▸ hω)
    · exact Or.inr h
  refine iSup_le fun S => iSup_le fun hS => sup_le (key hX hY S hS) ?_
  simpa only [ne_comm] using key hY hX S hS

/-- The lists of fields. -/
abbrev Lst (n : ℕ) : Type := Fin n → ℕ → Option HField

/-- An injective Borel code of the lists in a standard Borel space. -/
def code {n : ℕ} (x : Lst n) (i : Fin n) (m : ℕ) : ℝ × HField := ((x i m).elim 0 fun _ => 1, (x i m).elim 0 id)

theorem code_inj {n : ℕ} : Function.Injective (code (n := n)) := by
  intro x y h
  funext i m
  have h1 := congrFun (congrFun h i) m
  unfold code at h1
  rcases hx : x i m with _ | a <;> rcases hy : y i m with _ | b <;> simp_all

theorem measurable_code {n : ℕ} : Measurable (code (n := n)) := by
  have he : ∀ {Z : Type} [MeasurableSpace Z] (c : Z) {f : HField → Z}, Measurable f → Measurable fun o : Option HField => o.elim c f := by
    intro Z _ c f hf B hB
    have h : (fun o : Option HField => o.elim c f) ⁻¹' B = some '' (f ⁻¹' B) ∪ ({none} ∩ {_o | c ∈ B}) := by
      ext o; cases o <;> simp
    rw [h]
    exact (MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨_, hf hB, rfl⟩)).union
      ((MeasurableSpace.measurableSet_generateFrom (Or.inl rfl)).inter (MeasurableSet.const _))
  refine measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun m => ?_
  have hp : Measurable fun x : Lst n => x i m := (measurable_pi_apply m).comp (measurable_pi_apply i)
  exact ((he 0 measurable_const).comp hp).prodMk ((he 0 measurable_id).comp hp)

theorem null_ne {n : ℕ} {X Y : Ω → Lst n} (hX : AEMeasurable X P) (hY : AEMeasurable Y P) : NullMeasurableSet {ω | X ω ≠ Y ω} P := by
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have hm : MeasurableSet {ω | code (hX.mk X ω) = code (hY.mk Y ω)} :=
    measurableSet_eq_fun (measurable_code.comp hX.measurable_mk) (measurable_code.comp hY.measurable_mk)
  refine hm.compl.nullMeasurableSet.congr ?_
  filter_upwards [hX.ae_eq_mk, hY.ae_eq_mk] with ω h1 h2
  refine propext ?_
  show ¬ code (hX.mk X ω) = code (hY.mk Y ω) ↔ X ω ≠ Y ω
  rw [code_inj.eq_iff, ← h1, ← h2]

/-- **Agreement for all large `b`** gives convergence in total variation. -/
theorem tendsto_tv [IsFiniteMeasure P] {n : ℕ} {X Y : ℝ → Ω → Lst n} (hX : ∀ b, AEMeasurable (X b) P) (hY : ∀ b, AEMeasurable (Y b) P)
    (h : ∀ᵐ ω ∂P, ∀ᶠ b in atTop, X b ω = Y b ω) : Tendsto (fun b => tvDist (P.map (X b)) (P.map (Y b))) atTop (𝓝 0) := by
  refine tendsto_of_seq_tendsto fun u hu => ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => zero_le) fun k => tv_le (hX (u k)) (hY (u k))
  have h1 : ∀ k, P {ω | X (u k) ω ≠ Y (u k) ω} = ∫⁻ ω, {ω | X (u k) ω ≠ Y (u k) ω}.indicator 1 ω ∂P := fun k =>
    (lintegral_indicator_one₀ (null_ne (hX _) (hY _))).symm
  simp only [h1]
  rw [show (0 : ℝ≥0∞) = ∫⁻ _, 0 ∂P by simp]
  refine tendsto_lintegral_of_dominated_convergence' (fun _ => 1) (fun k => ?_) (fun k => ae_of_all _ fun ω => ?_) ?_ ?_
  · exact aemeasurable_one.indicator₀ (null_ne (hX _) (hY _))
  · exact indicator_le_self' (fun _ _ => zero_le) ω
  · simp
  · filter_upwards [h] with ω hω
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hu.eventually hω] with k hk
    exact (indicator_of_notMem (show ω ∉ {ω | X (u k) ω ≠ Y (u k) ω} from fun hn => hn hk) _).symm

end MoT.S09D2
