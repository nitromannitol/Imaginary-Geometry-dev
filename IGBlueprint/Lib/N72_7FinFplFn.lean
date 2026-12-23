import IGBlueprint.Lib.N72_7FinFplCmp
import IGBlueprint.Lib.N40_1FinOk

/-!
# Node 72.7, `PairStep` and `LiftStep`: strands end when their word is not ready

`ae_fn`: for each ready word almost every strand is `Fn` (no condition on the readings). `null_fn`: for measurable families the event is null-measurable.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_7Fin.Fpl

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin

variable {k : ℝ} {Ω : Type} [MeasurableSpace Ω] {V : Ω → Word} {X : Ω → Stage}

/-- The time condition of `Fn`. -/
def Tm (v : Word) (a : Stage) : Prop := ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ a.life → ((a.reword v t).ready ↔ (t : ℝ≥0∞) < a.life)

theorem gen_of_ok {v : Word} {a : Stage} (h : N40_1Fin.Ok v a) : a ∈ N4_6Gen.Gen := N4_6Gen.mem_gen_of_regular (regular_of h.reg h.pos)

theorem null_fn [StandardBorelSpace Ω] (P : Measure Ω) [SFinite P] (hV : Measurable V) (hX : Measurable X) :
    NullMeasurableSet {ω | (V ω).ordered ∧ N40_1Fin.Ok (V ω) (X ω) ∧ Fn (V ω) (X ω)} P := by
  have h1 : Measurable (contVer X) := measurable_contVer hX
  have h1f : Measurable fun q : Ω × ℝ≥0 => contVer X q.1 := h1.comp measurable_fst
  have h2 : MeasurableSet {q : Ω × ℝ≥0 | ((contVer X q.1).reword (V q.1) q.2).ready} :=
    measurableSet_ready (measurable_reword h1f (fun q => contVer_cont X q.1) measurable_snd (hV.comp measurable_fst))
  have hc : Measurable fun q : Ω × ℝ≥0 => (q.2 : ℝ≥0∞) := measurable_coe_nnreal_ennreal.comp measurable_snd
  have h3 : NullMeasurableSet {ω | Tm (V ω) (contVer X ω)} P :=
    null_forall P (p := fun ω t => (t : ℝ≥0∞) ≤ (contVer X ω).life → (((contVer X ω).reword (V ω) t).ready ↔ (t : ℝ≥0∞) < (contVer X ω).life))
      ((measurableSet_le hc (meas_life h1f)).imp (h2.iff (measurableSet_lt hc (meas_life h1f))))
  convert (N40_1Fin.nullMeasurableSet_ok P hV hX).inter h3 using 1
  ext ω
  constructor
  · rintro ⟨h4, h5, h6⟩
    refine ⟨⟨h4, h5⟩, ?_⟩
    show Tm (V ω) (contVer X ω)
    rw [show contVer X ω = X ω from ite_eq_left (gen_of_ok h5)]
    exact h6.thr
  · rintro ⟨⟨h4, h5⟩, h6⟩
    have h6 : Tm (V ω) (contVer X ω) := h6
    rw [show contVer X ω = X ω from ite_eq_left (gen_of_ok h5)] at h6
    exact ⟨h4, h5, h5.reg, h5.pos, h6⟩

theorem ae_fn (hk : flowing k) {w : Word} (hw : w.ready) :
    ∀ᵐ y ∂w.field k, w.ordered ∧ N40_1Fin.Ok w (sampleStage (k, w, y)) ∧ Fn w (sampleStage (k, w, y)) := by
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have := N7_1F.isProb_word k w
  have hm : Measurable fun g : HField => sampleStage (k, w, g) := sampler.1.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have hn := null_fn (w.field k) (V := fun _ => w) measurable_const hm
  have hok := N40_1Fin.ae_sample hk hw (N40_1Fin.ae_ok hk hw)
  obtain ⟨e, X, h, ⟨hXm, ⟨F, B, hP, hC, -⟩, hae⟩, hXh, hlaw⟩ := N37_3.coupled_spec hk.1 hw.1
  have hh : AEMeasurable h e.law := hXh.snd
  have hf : e.law.map h = w.field k := by
    rw [← N37_3.coupled_snd hk.1 hw.1, ← hlaw, AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hXh]; rfl
  have h1 : ∀ᵐ ω ∂e.law, sampleStage (k, w, h ω) = X ω := by
    have h2 := sampler.2 k ⟨hk.1, hk.2.le⟩ _ hw
    rw [← hlaw] at h2
    exact ae_of_ae_map hXh h2
  rw [← hf] at hok hn
  have h3 := ae_of_ae_map hh hok
  have h4 : ∀ᵐ ω ∂e.law, h ω ∈ {y | w.ordered ∧ N40_1Fin.Ok w (sampleStage (k, w, y)) ∧ Fn w (sampleStage (k, w, y))} := by
    filter_upwards [h1, h3, hae, hC.1.2.2.2.2] with ω h5 h6 h7 h8
    refine ⟨hw.1, h6, h6.reg, h6.pos, ?_⟩
    rw [h5]
    intro t ht
    refine ⟨fun h9 => lt_of_le_of_ne ht fun h10 => ?_, fun h9 => _root_.IGBlueprint.Lib.N15_1M.ready_reword_of_path h8 h9⟩
    have h11 := thr_of_path h7.1 h8.1 hw h8 (by rw [← h10]; exact ENNReal.coe_lt_top)
    rw [← h10, ENNReal.toNNReal_coe] at h11
    exact h11 h9
  rw [← hf]
  have h5 := Measure.map_apply₀ hh hn.compl
  exact h5.trans h4

end IGBlueprint.Lib.N72_7Fin.Fpl
