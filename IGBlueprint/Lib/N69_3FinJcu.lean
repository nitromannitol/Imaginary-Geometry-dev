import IGBlueprint.Lib.N69_3FinJhl
import IGBlueprint.Lib.N42_1Fin

/-!
# Node 69.3, `JunctStep`: the stages of a run on random data as held stages

`RdmL.cut`: the law of the field at the stage `m`, given its word, its angle and its chart (42.1 for fixed data, mixed over the data).
**`RdmL.held`**: the piece of the program which starts at the stage `m` with the angle `ψ` is a held stage, with probes read from the chart.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N69_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_3Fin (after pre after_valid after_permits)
open IGBlueprint.Lib.N42_1Fin (MO St Yf turnW)

attribute [-instance] curveTopology

/-- The chart of a stage on the closed half-plane. -/
def chf (c : Outward) : SphereMap := fun z => if z ∈ closure half then c.state.chart z else pole

/-- What is read from a stage. -/
def vw (c : Outward) : ℕ × Word × ℝ × SphereMap := (c.index, c.state.w, c.state.last, chf c)

theorem vw_aem {Q : Measure HField} {c : HField → Outward} (h : MO c Q)
    (hc : ∀ᵐ ω ∂Q, ContinuousOn (c ω).state.chart (closure half)) : AEMeasurable (vw ∘ c) Q := by
  have h1 := N42_1Fin.aem_info h hc
  exact h.idx.prodMk (h.w.prodMk (h.last.prodMk ((measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
    (measurable_snd.comp measurable_snd))))).comp_aemeasurable h1)))

theorem null_back {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} {f : Ω → Ω'} (hf : AEMeasurable f μ) {s : Set Ω'}
    (h : NullMeasurableSet s (μ.map f)) : NullMeasurableSet (f ⁻¹' s) μ ∧ (μ.restrict (f ⁻¹' s)).map f = (μ.map f).restrict s := by
  have h1 : NullMeasurableSet (f ⁻¹' s) μ := by
    obtain ⟨t, ht, he⟩ := h
    exact (hf.nullMeasurableSet_preimage ht).congr (show (f ⁻¹' s : Set Ω) =ᵐ[μ] f ⁻¹' t from ae_of_ae_map hf he).symm
  refine ⟨h1, Measure.ext fun S hS => ?_⟩
  rw [Measure.map_apply_of_aemeasurable hf.restrict hS, Measure.restrict_apply hS, Measure.map_apply₀ hf (hS.nullMeasurableSet.inter h), Measure.restrict_apply₀' h1]
  rfl

/-- The law of the field for fixed data. -/
theorem fix_cut {k : ℝ} (hk : flowing k) {b : Steps} (hb : b.valid) {u : BoundaryPlan} (hu : u.valid) (ha : b.permits k u) (m : ℕ) :
    let c := fun ω => Outward.atStage k b u ω m
    NullMeasurableSet {ω | (c ω).state.done = false} b.law ∧
      Given (b.law.restrict {ω | (c ω).state.done = false}) (vw ∘ c) (Yf k c) fun z => z.2.1.field k := by
  intro c
  have := N42_1Fin.prob_law hk hb
  obtain ⟨C, m1, m2, d, Φ, γ, h⟩ := N42_1Fin.inv_all hk hb hu ha m
  have hc : ∀ᵐ ω ∂b.law, ContinuousOn (c ω).state.chart (closure half) := by
    filter_upwards [N42_1Fin.ae_path hk hb hu ha] with ω hω
    exact N42_1Fin.cont_chart hω m
  have hE : NullMeasurableSet {ω | (c ω).state.done = false} b.law := h.mo.done.nullMeasurableSet_preimage (measurableSet_singleton false)
  have h1 := h.given (N42_1Fin.aem_info h.mo hc)
  refine ⟨hE, ?_⟩
  have h2 := given_coarse (φ := fun z : (WordLog × ℕ × ℝ × (Curve × Word × Bool × SphereMap)) × Word × ℝ =>
      ((z.1.2.1, z.2.1, z.2.2, z.1.2.2.2.2.2.2) : ℕ × Word × ℝ × SphereMap)) (by fun_prop) (K' := fun z => z.2.1.field k)
    ((N42_1Fin.measurable_wfield k).comp (measurable_fst.comp measurable_snd)) (fun x => N7_1F.isProb_word k _) h1 fun x => rfl
  refine RMk.given_congr h2 (Eventually.of_forall fun ω => rfl) ?_
  refine (ae_restrict_iff'₀ hE).2 (ae_of_all _ fun ω hω => ?_)
  show _ = shift (N42_1Fin.gfld (c ω)) _
  rw [N42_1Fin.gfld_live hω]

variable {X : Type} [MeasurableSpace X] {P : Measure HField} [IsFiniteMeasure P] {k : ℝ} {old : HField → X} {κ : X → Measure HField}
  {B : HField → Steps} {f : HField → HField} {ℓ : HField → WordLog} {V : BoundaryPlan}

/-- The stage `m` of the run on random data. -/
def stR (k : ℝ) (V : BoundaryPlan) (B : HField → Steps) (ℓ : HField → WordLog) (f : HField → HField) (m : ℕ) (g : HField) : Outward :=
  Outward.atStage k (B g) (after V (ℓ g)) (f g) m

/-- **The law of the field at a stage, for random data.** -/
theorem RdmL.cut (h : RdmL P k old κ B f ℓ) (hk : flowing k) (hv : V.valid) (hG : ∀ᵐ g ∂P, (B g).permits k V) (m : ℕ) :
    NullMeasurableSet {g | (stR k V B ℓ f m g).state.done = false} P ∧ AEMeasurable (vw ∘ stR k V B ℓ f m) P ∧
      Given (P.restrict {g | (stR k V B ℓ f m g).state.done = false}) (vw ∘ stR k V B ℓ f m) (Yf k (stR k V B ℓ f m)) fun z => z.2.1.field k := by
  have hne : Nonempty HField := ⟨0⟩
  have hM := (h.run hk hv hG m).1
  have hE : NullMeasurableSet {g | (stR k V B ℓ f m g).state.done = false} P := hM.done.nullMeasurableSet_preimage (measurableSet_singleton false)
  have hc : ∀ᵐ g ∂P, ContinuousOn (stgL k V (B g) (ℓ g) (f g) m).state.chart (closure half) := by
    filter_upwards [h.path hk hv hG] with g hg
    exact N42_1Fin.cont_chart hg m
  have hF : AEMeasurable (vw ∘ fun g => stgL k V (B g) (ℓ g) (f g) m) P := vw_aem hM hc
  have hF : AEMeasurable (vw ∘ stR k V B ℓ f m) P := hF
  have hY : AEMeasurable (Yf k (stR k V B ℓ f m)) P := by
    have h1 : AEMeasurable (Yf k fun g => stgL k V (B g) (ℓ g) (f g) m) P := N42_1Fin.aem_Yf hM
    exact h1
  refine ⟨hE, hF, ?_⟩
  have key : ∀ᵐ x ∂P, NullMeasurableSet {g | (stR k V B ℓ f m g).state.done = false} (κ (old x)) ∧
      Given ((κ (old x)).restrict {g | (stR k V B ℓ f m g).state.done = false}) (vw ∘ stR k V B ℓ f m) (Yf k (stR k V B ℓ f m)) fun z => z.2.1.field k := by
    filter_upwards [h.valid, h.same, h.law, hG, h.slog] with x a1 a2 a3 a4 a5
    obtain ⟨b1, b2⟩ := fix_cut hk a1 (after_valid hv (ℓ x)) (after_permits a4 (ℓ x)) m
    set c := fun ω => Outward.atStage k (B x) (after V (ℓ x)) ω m
    have e : ∀ᵐ g ∂κ (old x), stR k V B ℓ f m g = c (f g) := by
      filter_upwards [a2, a5] with g c1 c2
      show Outward.atStage k (B g) (after V (ℓ g)) (f g) m = _
      rw [c1, c2]
    have e1 : (f ⁻¹' {ω | (c ω).state.done = false} : Set HField) =ᵐ[κ (old x)] {g | (stR k V B ℓ f m g).state.done = false} := by
      filter_upwards [e] with g hg
      exact propext (by show (c (f g)).state.done = false ↔ (stR k V B ℓ f m g).state.done = false; rw [hg])
    have n1 : NullMeasurableSet (f ⁻¹' {ω | (c ω).state.done = false}) (κ (old x)) :=
      (null_back a3.1 (by rw [a3.2]; exact b1)).1
    refine ⟨n1.congr e1, ?_⟩
    have h1 : ((κ (old x)).restrict (f ⁻¹' {ω | (c ω).state.done = false})).map f = (B x).law.restrict {ω | (c ω).state.done = false} := by
      rw [(null_back a3.1 (by rw [a3.2]; exact b1)).2, a3.2]
    have h2 := given_back a3.1.restrict h1 b2
    rw [Measure.restrict_congr_set e1] at h2
    refine RMk.given_congr h2 ?_ ?_
    · filter_upwards [ae_restrict_of_ae e] with g hg
      show vw (c (f g)) = vw (stR k V B ℓ f m g); rw [hg]
    · filter_upwards [ae_restrict_of_ae e] with g hg
      show shift (N42_1Fin.gfld (c (f g))) ((c (f g)).state.last * chi k) = shift (N42_1Fin.gfld (stR k V B ℓ f m g)) ((stR k V B ℓ f m g).state.last * chi k)
      rw [hg]
  exact given_mixed h.given hF hY hE ((N42_1Fin.measurable_wfield k).comp (measurable_fst.comp measurable_snd)) (fun x => N7_1F.isProb_word k _)
    (key.mono fun _ h => h.1) (key.mono fun _ h => h.2)

/-! ### The held stage of a piece of the program -/

theorem empty_ready : (⟨[], []⟩ : Word).ready := by
  refine N42_1Fin.ready_iff.2 ⟨⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩, fun s => ?_⟩
  have h : (⟨[], []⟩ : Word).cum s 0 = 0 := by
    cases s <;> exact Finset.sum_eq_zero fun i _ => (Fin.elim0 (show Fin 0 from i))
  rw [h]; norm_num

theorem null_inter {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {S E : Set Ω} (hE : NullMeasurableSet E μ) (hS : NullMeasurableSet S (μ.restrict E)) :
    NullMeasurableSet (S ∩ E) μ ∧ (μ.restrict E).restrict S = μ.restrict (S ∩ E) := by
  obtain ⟨t, ht, he⟩ := hS
  have h1 : (S ∩ E : Set Ω) =ᵐ[μ] (t ∩ E : Set Ω) := by
    have h2 := (ae_restrict_iff'₀ hE).1 (show ∀ᵐ x ∂μ.restrict E, (x ∈ S) = (x ∈ t) from he)
    filter_upwards [h2] with x hx
    exact propext ⟨fun h => ⟨(hx h.2) ▸ h.1, h.2⟩, fun h => ⟨(hx h.2) ▸ h.1, h.2⟩⟩
  refine ⟨(ht.nullMeasurableSet.inter hE).congr h1.symm, ?_⟩
  rw [Measure.restrict_congr_set h1, ← Measure.restrict_restrict ht]
  exact Measure.restrict_congr_set he

/-- **A piece of the program as a held stage.** -/
theorem RdmL.held {P₀ : Measure HField} [IsProbabilityMeasure P₀] {E₀ : Set HField} (hE₀ : NullMeasurableSet E₀ P₀)
    (h : RdmL (P₀.restrict E₀) k old κ B f ℓ) (hk : flowing k) (hv : V.valid) (hG : ∀ᵐ g ∂P₀.restrict E₀, (B g).permits k V) (m j : ℕ) (ψ : ℝ)
    {pr : SphereMap → ℕ → ℝ} (hpr : Measurable pr) :
    ∃ A : HField × HField → HeldStage, heldLaw k (P₀.prod ((⟨[], []⟩ : Word).field k)) A ∧ ∀ x, x.1 ∈ E₀ →
      (stR k V B ℓ f m x.1).state.done = false → (stR k V B ℓ f m x.1).index = j → ((stR k V B ℓ f m x.1).state.turn k ψ).ready →
        A x = heldS k ((stR k V B ℓ f m x.1).state.turn k ψ, pr (chf (stR k V B ℓ f m x.1))) (shift (stR k V B ℓ f m x.1).state.h (ψ * chi k)) := by
  have hne : Nonempty HField := ⟨0⟩
  obtain ⟨h1, h2, h3⟩ := h.cut hk hv hG m
  set c := stR k V B ℓ f m
  set D := {g | (c g).state.done = false}
  obtain ⟨n1, e1⟩ := null_inter hE₀ h1
  rw [e1] at h3
  let tr : ℕ × Word × ℝ × SphereMap → Word := fun y => turnW k y.2.1 (ψ - y.2.2.1)
  have htr : Measurable tr := N42_1Fin.measurable_turnW (measurable_fst.comp measurable_snd) k (measurable_const.sub (measurable_fst.comp (measurable_snd.comp measurable_snd)))
  let S : Set (ℕ × Word × ℝ × SphereMap) := {y | y.1 = j ∧ (tr y).ready}
  have hS : MeasurableSet S := (measurable_fst (measurableSet_singleton j)).inter (N42_1Fin.measurableSet_ready htr)
  have h4 := N62_6Fin.QC.given_on h3 hS
  obtain ⟨n2, e2⟩ := null_inter n1 (h3.1.nullMeasurableSet_preimage hS)
  rw [e2] at h4
  set E := (vw ∘ c) ⁻¹' S ∩ (D ∩ E₀)
  have e := h4.1.ae_eq_mk
  let T : (ℕ × Word × ℝ × SphereMap) × HField → HField := fun p => shift p.2 ((ψ - p.1.2.2.1) * chi k)
  have hT : Measurable T := N42_1Fin.measurable_shiftU.comp (measurable_snd.prodMk
    ((measurable_const.sub (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_fst)))).mul_const _))
  have h5 := N14_1.given_dependent_output h4.1.measurable_mk (RMk.given_congr h4 e (ae_eq_refl _)) hT
  have h6 := given_coarse (φ := fun y => (tr y, pr y.2.2.2)) (htr.prodMk (hpr.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))))
    (K' := fun b => b.1.field k) ((N42_1Fin.measurable_wfield k).comp measurable_fst) (fun b => N7_1F.isProb_word k _) h5 fun y =>
      have := N7_1F.isProb_word k y.2.1
      N42_1Fin.map_turn (κ := y.2.1.field k) (Y := id) hk.1 measurable_id Measure.map_id (ψ - y.2.2.1)
  have h7 : Given (P₀.restrict E) (fun g => ((c g).state.turn k ψ, pr (chf (c g)))) (fun g => shift (c g).state.h (ψ * chi k)) fun b => b.1.field k := by
    refine RMk.given_congr h6 ?_ ?_
    · filter_upwards [e] with g hg
      show (tr _, pr _) = _
      rw [← hg]; rfl
    · have hd : ∀ᵐ g ∂P₀.restrict E, g ∈ E := ae_restrict_mem₀ n2
      filter_upwards [e, hd] with g hg hd
      show shift (Yf k c g) ((ψ - (h4.1.mk (vw ∘ c) g).2.2.1) * chi k) = _
      rw [← hg]
      show shift (shift (N42_1Fin.gfld (c g)) ((c g).state.last * chi k)) ((ψ - (c g).state.last) * chi k) = _
      rw [N42_1Fin.gfld_live hd.2.1, N25_2Pin.shift_shift]
      congr 1; ring
  obtain ⟨A, a1, a2⟩ := held_pad hk n2 h7 (ae_of_all _ fun g hg => hg.1.2) empty_ready
  exact ⟨A, a1, fun x b1 b2 b3 b4 => a2 x ⟨⟨b3, b4⟩, b2, b1⟩⟩

end IGBlueprint.Lib.N69_3Fin
