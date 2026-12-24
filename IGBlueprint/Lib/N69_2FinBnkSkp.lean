import IGBlueprint.Lib.N69_2FinBnkMis
import IGBlueprint.Lib.N43_4FinJrt

/-!
# Node 69.2, `BankStep`: the flow stages of a walk miss a given real point

`Skip`: a flow stage does not visit the real point `y` for the first time. `own_skip`: for fixed data without a jump at `y` this holds almost surely at all stages. **`Rdm.skip`**: the same
for random data and a random point which is constant in the fibres.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N69_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N42_1Fin (Path MO Same Skel FibOK inv_all prob_law atStage_succ step_flow ae_path)
open IGBlueprint.Lib.N47_2Fin (side_valid)
open IGBlueprint.Lib.N59_1Fin (ev flow_past)

variable {k : ℝ} {b : Steps} {s : Side} {y : ℝ}

/-- A flow stage from `c` to `c'` does not visit the real point `y` for the first time. -/
def Skip (k : ℝ) (s : Side) (y : ℝ) (c c' : Outward) : Prop :=
  [ev s][c.index]? = some (ev s) → c.state.runs k s.θ → realPt y ∈ c'.state.past.trace → realPt y ∈ c.state.past.trace

/-- The data have no jump at `y`, and the reading there is above `-2`. -/
def Calm (k : ℝ) (s : Side) (b : Steps) (y : ℝ) : Prop :=
  ∃ c : ℝ, (∀ᶠ z in 𝓝[≠] y, b.value z = c) ∧ ∀ σ : Side, 0 < σ.sign * y → -2 < -1 + σ.sign * (c + s.θ * chi k) / lam k

theorem null_skip {Ω : Type} [MeasurableSpace Ω] {Q : Measure Ω} {c c' : Ω → Outward} {Y : Ω → ℝ} (h : MO c Q) (h' : MO c' Q) (hY : AEMeasurable Y Q) :
    NullMeasurableSet {ω | Skip k s (Y ω) (c ω) (c' ω)} Q := by
  have hreal : Measurable realPt := (OnePoint.continuous_coe.comp Complex.continuous_ofReal).measurable
  have m1 : NullMeasurableSet {ω | realPt (Y ω) ∈ (c ω).state.past.trace} Q :=
    ((hreal.comp_aemeasurable hY).prodMk h.past).nullMeasurableSet_preimage N43_4Fin.measurableSet_mem_trace
  have m2 : NullMeasurableSet {ω | realPt (Y ω) ∈ (c' ω).state.past.trace} Q :=
    ((hreal.comp_aemeasurable hY).prodMk h'.past).nullMeasurableSet_preimage N43_4Fin.measurableSet_mem_trace
  have m3 : NullMeasurableSet {ω | [ev s][(c ω).index]? = some (ev s)} Q :=
    h.idx.nullMeasurableSet_preimage (s := {j : ℕ | [ev s][j]? = some (ev s)}) (MeasurableSet.of_discrete)
  have m4 : NullMeasurableSet {ω | (c ω).state.done = false} Q := h.done.nullMeasurableSet_preimage (s := {false}) (measurableSet_singleton _)
  have m5 : NullMeasurableSet {ω | ((c ω).state.turn k s.θ).ready} Q :=
    (N42_1Fin.aem_turn (k := k) h (ev s)).nullMeasurableSet_preimage (N42_1Fin.measurableSet_ready (V := fun w : Word => w) measurable_id)
  have e : {ω | Skip k s (Y ω) (c ω) (c' ω)} = ({ω | [ev s][(c ω).index]? = some (ev s)} ∩ ({ω | (c ω).state.done = false} ∩ {ω | ((c ω).state.turn k s.θ).ready}) ∩
      {ω | realPt (Y ω) ∈ (c' ω).state.past.trace})ᶜ ∪ {ω | realPt (Y ω) ∈ (c ω).state.past.trace} := by
    ext ω
    simp only [mem_ofPred_eq, mem_union, mem_compl_iff, mem_inter_iff]
    unfold Skip
    constructor
    · intro h
      by_cases h1 : realPt (Y ω) ∈ (c ω).state.past.trace
      · exact Or.inr h1
      · exact Or.inl fun h2 => h1 (h h2.1.1 h2.1.2 h2.2)
    · rintro (h | h) h1 h2 h3
      · exact absurd ⟨⟨h1, h2⟩, h3⟩ h
      · exact h
  rw [e]
  exact ((m3.inter (m4.inter m5)).inter m2).compl.union m1

/-- **The flow stages miss a given real point.** -/
theorem own_skip (hk : flowing k) (hb : b.valid) (ha : b.permits k [ev s]) (hy : Calm k s b y) (n : ℕ) :
    ∀ᵐ ω ∂b.law, Skip k s y (Outward.atStage k b [ev s] ω n) (Outward.atStage k b [ev s] ω (n + 1)) := by
  have hpr := prob_law hk hb
  obtain ⟨C, m1, m2, d, Φ, γ, h⟩ := inv_all hk hb (side_valid s) ha n
  obtain ⟨C', m1', m2', d', Φ', γ', h'⟩ := inv_all hk hb (side_valid s) ha (n + 1)
  obtain ⟨c, hc1, hc2⟩ := hy
  refine CondKernelAe.ae_of_ae_ae_condExpKernel (m := observed d) (null_skip h.mo h'.mo aemeasurable_const).compl ?_
  filter_upwards [h.fibers, CondKernelAe.ae_ae_condExpKernel (m := observed d) (ae_path hk hb (side_valid s) ha)] with ω₀ a1 a2
  obtain ⟨-, a3, a4⟩ := a1
  set S := Φ (d ω₀) with hS
  by_cases hd : S.done = false
  swap
  · filter_upwards [a3] with ω e1 _ hr
    exact absurd (e1.done.symm.trans hr.1) hd
  by_cases hr : (S.turn k (ev s)).ready
  swap
  · filter_upwards [a3] with ω e1 _ hr'
    have h1 := hr'.2
    rw [e1.turn (k := k) s.θ] at h1
    exact absurd h1 hr
  filter_upwards [a3, a2, fib_miss hk a4 hd hr hc1 hc2] with ω e1 e2 e3 hi hr' hm
  by_contra hq
  have hok := (e2.launch n (ev s) hi hr').ok
  change N42_1Fin.StrandOK k ((Outward.atStage k b [ev s] ω n).state.turn k s.θ) ((Outward.atStage k b [ev s] ω n).state.strand k s.θ) at hok
  have he : ¬ (Outward.atStage k b [ev s] ω n).ended [ev s] := by
    rintro (h | h)
    · rw [hr'.1] at h; exact Bool.noConfusion h
    · rw [List.getElem?_eq_none h] at hi; exact absurd hi (by simp)
  have hP : (Outward.atStage k b [ev s] ω (n + 1)).state.past = (Outward.atStage k b [ev s] ω n).state.past.join
      (((Outward.atStage k b [ev s] ω n).state.strand k s.θ).path.map (Outward.atStage k b [ev s] ω n).state.chart) := by
    rw [atStage_succ n, step_flow he hi hr']; exact flow_past hok
  have hst : (Outward.atStage k b [ev s] ω n).state.strand k s.θ = S.strand k (ev s) ω := e1.strand (k := k) hr'.1 s.θ
  have hg := (((e2.st n).live hr'.1).1).geo
  change N42_1Fin.Geo (Outward.atStage k b [ev s] ω n).state.chart (Outward.atStage k b [ev s] ω n).state.past at hg
  have hsub := N4_1.trace_path_subset hok.reg.gen
  have hr0 : (realPt 0 : Sph) = pt 0 := by unfold realPt; rw [Complex.ofReal_zero]
  obtain ⟨j1, -, j3⟩ := N7_3Fin.map_facts hsub hg.cont
  rw [hP, N7_3Fin.trace_join (by rw [j1, N4_3Start.path_start hok.reg.gen, hr0, hg.tip]), mem_union, j3] at hm
  obtain ⟨p, hp, he'⟩ := hm.resolve_left hq
  have hq' : realPt y ∉ S.q.trace := fun h => hq (by rw [show (Outward.atStage k b [ev s] ω n).state.past = S.q from e1.q]; exact h)
  refine e3 hq' p (hst ▸ hp) ?_
  rw [← he']
  exact (congrFun e1.f p).symm

variable {X : Type} [MeasurableSpace X] {P : Measure HField} [IsFiniteMeasure P] {old : HField → X} {κ : X → Measure HField}
  {B : HField → Steps} {f : HField → HField} {Y : HField → ℝ}

/-- **The flow stages of random data miss a random point** which is constant in the fibres. -/
theorem Rdm.skip (h : Rdm P k old κ B f) (hk : flowing k) (hG : ∀ᵐ g ∂P, (B g).permits k [ev s]) (hY : AEMeasurable Y P)
    (hc : ∀ᵐ g ∂P, ∀ᵐ g' ∂κ (old g), Y g' = Y g) :
    ∀ᵐ g ∂P, Calm k s (B g) (Y g) → ∀ n, Skip k s (Y g) (Outward.atStage k (B g) [ev s] (f g) n) (Outward.atStage k (B g) [ev s] (f g) (n + 1)) := by
  have key : ∀ n, ∀ᵐ g ∂P, Calm k s (B g) (Y g) → Skip k s (Y g) (Outward.atStage k (B g) [ev s] (f g) n) (Outward.atStage k (B g) [ev s] (f g) (n + 1)) := fun n => by
    refine N36_2Fin.of_cond h.given (null_skip (h.run hk (side_valid s) hG n).1 (h.run hk (side_valid s) hG (n + 1)).1 hY) ?_
    filter_upwards [h.valid, h.same, h.law, hG, hc] with g a1 a2 a3 a4 a5 hcalm
    have h2 := own_skip hk a1 a4 hcalm n
    rw [← a3.2] at h2
    filter_upwards [a2, a5, ae_of_ae_map a3.1 h2] with g' b1 b3 b2
    show Skip k s (Y g') (Outward.atStage k (B g') [ev s] (f g') n) (Outward.atStage k (B g') [ev s] (f g') (n + 1))
    rw [b1, b3]; exact b2
  filter_upwards [ae_all_iff.2 key] with g h1 h2 n using h1 n h2

end IGBlueprint.Lib.N69_2Fin
