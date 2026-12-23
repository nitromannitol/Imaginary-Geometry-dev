import IGBlueprint.Lib.N10_7FinCmp
import IGBlueprint.Lib.N10_7FinUni

/-!
# Node 10.7: the stage launched at a cursor, given the past

`stage_lint`: given the prior observation, the history and the word of the cursor, the stage launched there
has the law of the word.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N10_7Fin

open IGBlueprint
open IGBlueprint.Lib.N7_3Fin
open IGBlueprint.Lib.N8_1Fin (chain_of_fresh)

/-- Integrals against a conditional law, for a measurable integrand. -/
theorem given_int {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y] [Nonempty Y]
    {P : Measure Ω} {F : Ω → X} {G : Ω → Y} {K : X → Measure Y} [IsFiniteMeasure P] (h : Given P F G K)
    {Λ : X × Y → ℝ≥0∞} (hΛ : Measurable Λ) :
    ∫⁻ ω, Λ (F ω, G ω) ∂P = ∫⁻ ω, ∫⁻ y, Λ (F ω, y) ∂K (F ω) ∂P := by
  obtain ⟨L, hL, hKL⟩ := N7_3Fin.exists_kernel_of_given h
  have hKL' := ae_of_ae_map h.1 hKL
  rw [(cl_of_given h hKL').test Λ hΛ]
  exact lintegral_congr_ae (hKL'.mono fun ω hω => by
    show ∫⁻ y, Λ (F ω, y) ∂L (F ω) = ∫⁻ y, Λ (F ω, y) ∂K (F ω)
    rw [hω])

/-- What is known when the piece of a cursor is launched. -/
abbrev Ob (X₀ : Type) := X₀ × (ℕ → Curve × Word × Bool × SphereMap) × Word

/-- The observation at the cursor `m`. -/
def ob {Ω X₀ : Type} (prior : Ω → X₀) (F : Ω → Pass) (m : ℕ) (ω : Ω) : Ob X₀ :=
  (prior ω, (F ω).history m, ((F ω).cursor m).w)

/-- The stage launched at the cursor `m`. -/
def stg (p : Pass) (m : ℕ) : Stage := sampleStage (p.k, (p.cursor m).w, (p.cursor m).h)

theorem pth_eq (p : Pass) (m : ℕ) : pth p m = (stg p m).path := rfl

theorem measurable_sample (k : ℝ) : Measurable fun z : Word × HField => sampleStage (k, z.1, z.2) :=
  N42_1Fin.sampler.1.comp (measurable_const.prodMk (measurable_fst.prodMk measurable_snd))

/-- The sampled stage has the stage law. -/
theorem sample_law {k : ℝ} (hk : ordinary k) {w : Word} (hw : w.ready) :
    (w.field k).map (fun y => sampleStage (k, w, y)) = stageLaw k w := by
  have h1 : (coupled k w).map Prod.fst = stageLaw k w := N15_6.coupled_fst hk.1 hw.1
  have h2 : (coupled k w).map Prod.snd = w.field k := N37_3.coupled_snd hk.1 hw.1
  have hm : Measurable fun y : HField => sampleStage (k, w, y) :=
    (measurable_sample k).comp (measurable_const.prodMk measurable_id)
  rw [← h2, Measure.map_map hm measurable_snd, ← h1]
  exact Measure.map_congr (N42_1Fin.sampler.2 k hk w hw)

variable {Ω X₀ : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace X₀]

section Fresh

variable {k : ℝ} (hk : ordinary k) {P : Measure Ω} [IsProbabilityMeasure P] {s : Side}
    {prior : Ω → X₀} {F : Ω → Pass} (hF : Pass.fresh P k prior F) (hFk : ∀ ω, (F ω).k = k)
    (hFs : ∀ ω, (F ω).side = s)

include hk hF hFk hFs

theorem null_alive (m : ℕ) : NullMeasurableSet {ω | ((F ω).cursor m).done = false} P := by
  have h := (chain_of_fresh hk N42_1Fin.sampler hF hFk hFs (Z := Unit) (e := fun _ => ())
    measurable_const).dm m
  have : {ω | ((F ω).cursor m).done = false} = {ω | ((F ω).cursor m).done = true}ᶜ := by
    ext ω; simp
  rw [this]; exact h.compl

omit [StandardBorelSpace Ω] [IsProbabilityMeasure P] hk hFs in
theorem ae_ob_stg (m : ℕ) :
    AEMeasurable (fun ω => (ob prior F m ω, stg (F ω) m))
      (P.restrict {ω | ((F ω).cursor m).done = false}) := by
  obtain ⟨h1, h2, -⟩ := hF.1 m
  refine h1.prodMk ?_
  have h3 := (measurable_sample k).comp_aemeasurable
    ((measurable_snd.comp measurable_snd).comp_aemeasurable h1 |>.prodMk h2)
  refine h3.congr (Eventually.of_forall fun ω => ?_)
  show sampleStage (k, _, _) = sampleStage ((F ω).k, _, _)
  rw [hFk]; rfl

theorem null_act (m : ℕ) : NullMeasurableSet {ω | Act (F ω) m} P := by
  have h0 := null_alive hk hF hFk hFs m
  have h1 : NullMeasurableSet {ω | ((F ω).cursor m).w.ready}
      (P.restrict {ω | ((F ω).cursor m).done = false}) :=
    ((measurable_snd.comp measurable_snd).comp_aemeasurable
      (hF.1 m).1).nullMeasurableSet_preimage (N42_1Fin.measurableSet_ready measurable_id)
  have h2 := (nullMeasurableSet_restrict h0).1 h1
  rwa [show {ω | ((F ω).cursor m).w.ready} ∩ {ω | ((F ω).cursor m).done = false} =
    {ω | Act (F ω) m} by ext ω; exact and_comm] at h2

omit [StandardBorelSpace Ω] hk hF hFk hFs [IsProbabilityMeasure P] in
theorem act_sub (m : ℕ) : P.restrict {ω | Act (F ω) m} ≤
    P.restrict {ω | ((F ω).cursor m).done = false} :=
  Measure.restrict_mono (fun _ h => h.1) le_rfl

omit [StandardBorelSpace Ω] [IsProbabilityMeasure P] hk hFs in
theorem ae_ob_act (m : ℕ) : AEMeasurable (fun ω => (ob prior F m ω, stg (F ω) m))
    (P.restrict {ω | Act (F ω) m}) :=
  (ae_ob_stg hF hFk m).mono_measure (act_sub m)

/-- **The law of the stage given the past.** -/
theorem stage_lint (m : ℕ) {g : Ob X₀ × Stage → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ ω in {ω | Act (F ω) m}, g (ob prior F m ω, stg (F ω) m) ∂P =
      ∫⁻ ω in {ω | Act (F ω) m}, ∫⁻ a, g (ob prior F m ω, a) ∂stageLaw k ((F ω).cursor m).w ∂P := by
  set D : Set Ω := {ω | ((F ω).cursor m).done = false} with hD
  have hDm := null_alive hk hF hFk hFs m
  have hG := hF.1 m
  have hrd : MeasurableSet {z : Ob X₀ × HField | z.1.2.2.ready} :=
    N42_1Fin.measurableSet_ready (measurable_snd.comp (measurable_snd.comp measurable_fst))
  set g' : Ob X₀ × HField → ℝ≥0∞ := {z | z.1.2.2.ready}.indicator
    fun z => g (z.1, sampleStage (k, z.1.2.2, z.2)) with hg'
  have hgm : Measurable g' := by
    have h1 : Measurable fun z : Ob X₀ × HField => (z.1.2.2, z.2) :=
      (measurable_snd.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd
    exact (hg.comp (measurable_fst.prodMk ((measurable_sample k).comp h1))).indicator hrd
  have hrn : NullMeasurableSet {ω | ((F ω).cursor m).w.ready} (P.restrict D) :=
    ((measurable_snd.comp measurable_snd).comp_aemeasurable
      hG.1).nullMeasurableSet_preimage (N42_1Fin.measurableSet_ready measurable_id)
  have hAD : {ω | Act (F ω) m} = {ω | ((F ω).cursor m).w.ready} ∩ D := by
    ext ω; exact and_comm
  have hres : P.restrict {ω | Act (F ω) m} = (P.restrict D).restrict {ω | ((F ω).cursor m).w.ready} := by
    rw [Measure.restrict_restrict₀ hrn, hAD]
  have : Nonempty HField := ⟨0⟩
  have h1 := given_int hG hgm
  rw [hres, ← lintegral_indicator₀ hrn, ← lintegral_indicator₀ hrn]
  refine Eq.trans (Eq.trans ?_ h1) ?_
  · refine lintegral_congr fun ω => ?_
    by_cases hw : ((F ω).cursor m).w.ready
    · rw [indicator_of_mem (show ω ∈ {ω | ((F ω).cursor m).w.ready} from hw), hg',
        indicator_of_mem (show _ ∈ {z : Ob X₀ × HField | z.1.2.2.ready} from hw)]
      show g (_, sampleStage ((F ω).k, _, _)) = g (_, sampleStage (k, _, _))
      rw [hFk]; rfl
    · rw [indicator_of_notMem (show ω ∉ {ω | ((F ω).cursor m).w.ready} from hw), hg',
        indicator_of_notMem (show _ ∉ {z : Ob X₀ × HField | z.1.2.2.ready} from hw)]
  · refine lintegral_congr fun ω => ?_
    by_cases hw : ((F ω).cursor m).w.ready
    · have hs1 : Measurable fun y : HField => sampleStage (k, ((F ω).cursor m).w, y) :=
        (measurable_sample k).comp (measurable_const.prodMk measurable_id)
      have hs2 : Measurable fun a : Stage => g (ob prior F m ω, a) := hg.comp measurable_prodMk_left
      rw [indicator_of_mem (show ω ∈ {ω | ((F ω).cursor m).w.ready} from hw), ← sample_law hk hw,
        lintegral_map hs2 hs1]
      refine lintegral_congr fun y => ?_
      rw [hg', indicator_of_mem (show _ ∈ {z : Ob X₀ × HField | z.1.2.2.ready} from hw)]
      rfl
    · rw [indicator_of_notMem (show ω ∉ {ω | ((F ω).cursor m).w.ready} from hw)]
      refine (lintegral_congr fun y => ?_).trans lintegral_zero
      rw [hg', indicator_of_notMem (show _ ∉ {z : Ob X₀ × HField | z.1.2.2.ready} from hw)]

/-- The probability of an event of the stage and the past. -/
theorem stage_prob (m : ℕ) {U : Set (Ob X₀ × Stage)} (hU : MeasurableSet U) :
    P {ω | Act (F ω) m ∧ (ob prior F m ω, stg (F ω) m) ∈ U} =
      ∫⁻ ω in {ω | Act (F ω) m}, stageLaw k ((F ω).cursor m).w {a | (ob prior F m ω, a) ∈ U} ∂P := by
  have h1 := stage_lint hk hF hFk hFs m (measurable_one.indicator hU)
  have hnull := (ae_ob_act hF hFk m).nullMeasurableSet_preimage hU
  have hA := null_act hk hF hFk hFs m
  have h2 : ∫⁻ ω in {ω | Act (F ω) m}, U.indicator (1 : Ob X₀ × Stage → ℝ≥0∞) (ob prior F m ω, stg (F ω) m) ∂P =
      (P.restrict {ω | Act (F ω) m}) {ω | (ob prior F m ω, stg (F ω) m) ∈ U} :=
    lintegral_indicator_one₀ hnull
  rw [h2, Measure.restrict_apply₀' hA] at h1
  rw [show {ω | Act (F ω) m ∧ (ob prior F m ω, stg (F ω) m) ∈ U} =
    {ω | (ob prior F m ω, stg (F ω) m) ∈ U} ∩ {ω | Act (F ω) m} by ext ω; exact and_comm, h1]
  refine lintegral_congr fun ω => ?_
  exact lintegral_indicator_one (measurable_prodMk_left hU)

/-- The probability is small when it is small for almost every past. -/
theorem stage_le (m : ℕ) {U : Set (Ob X₀ × Stage)} (hU : MeasurableSet U) {ε : ℝ≥0∞}
    (h : ∀ᵐ ω ∂P, Act (F ω) m → stageLaw k ((F ω).cursor m).w {a | (ob prior F m ω, a) ∈ U} ≤ ε) :
    P {ω | Act (F ω) m ∧ (ob prior F m ω, stg (F ω) m) ∈ U} ≤ ε := by
  rw [stage_prob hk hF hFk hFs m hU]
  calc _ ≤ ∫⁻ _ in {ω | Act (F ω) m}, ε ∂P :=
        lintegral_mono_ae ((ae_restrict_iff'₀ (null_act hk hF hFk hFs m)).2 h)
    _ ≤ ε := by
        rw [lintegral_const, Measure.restrict_apply_univ]
        exact (mul_le_mul_right prob_le_one _).trans (mul_one _).le

end Fresh

end IGBlueprint.Lib.N10_7Fin
