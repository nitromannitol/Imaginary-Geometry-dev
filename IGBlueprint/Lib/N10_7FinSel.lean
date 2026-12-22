import IGBlueprint.Lib.N10_7FinAwl
import IGBlueprint.Lib.N10_7FinInw
import IGBlueprint.Lib.N10_7FinCms

/-!
# Node 10.7: the scale of a piece toward the tested end

`gate_sel`: the first admissible scale of the piece `m` is a Borel function of the past. `joint_restrict`:
joint events on a part of the space. `bad_le`: the bad events of the pieces before the last one are rare.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N10_7Fin

open IGBlueprint
open IGBlueprint.Lib.N9_3Fin (Cht Near' near_iff measurableSet_near)
open IGBlueprint.Lib.N7_3Fin
open IGBlueprint.Lib.N8_1Fin (bk fill_bk measurable_bk bk_congr emb_congr)
open IGBlueprint.Lib.N3_2 (BankDomain BankMap fillChart fill_at fill_cont)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

/-- Joint events on a part of the space. -/
theorem joint_restrict {Ω C : Type} [MeasurableSpace Ω] [MeasurableSpace C] {P : Measure Ω}
    [IsFiniteMeasure P] {θ : Kernel Ω C} [IsMarkovKernel θ] {E : Set Ω} (hE : NullMeasurableSet E P)
    (Q : Set (Ω × C)) : (P ⊗ₘ θ) {z | z.1 ∈ E ∧ z ∈ Q} ≤ (P.restrict E ⊗ₘ θ) Q := by
  obtain ⟨E', hs, hm, he⟩ := hE.exists_measurable_superset_ae_eq
  rw [← Measure.restrict_congr_set he, ← measure_toMeasurable Q]
  set Q' := toMeasurable (P.restrict E' ⊗ₘ θ) Q with hQ'
  have hQm : MeasurableSet Q' := measurableSet_toMeasurable _ _
  refine (measure_mono (t := (Prod.fst ⁻¹' E') ∩ Q') fun z hz => ⟨hs hz.1, subset_toMeasurable _ _ hz.2⟩).trans ?_
  rw [Measure.compProd_apply ((measurable_fst hm).inter hQm), Measure.compProd_apply hQm,
    ← lintegral_indicator hm]
  refine lintegral_mono fun ω => ?_
  by_cases h : ω ∈ E'
  · rw [indicator_of_mem h]
    exact measure_mono fun c hc => hc.2
  · rw [indicator_of_notMem h, show Prod.mk ω ⁻¹' (Prod.fst ⁻¹' E' ∩ Q') = ∅ from
      eq_empty_of_forall_notMem fun c hc => h hc.1, measure_empty]

variable {Ω X₀ Z : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace X₀] [MeasurableSpace Z]
  {k : ℝ} {s : Side} {B : ℝ} {G : Set (List ℝ)} {N₀ : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
  {prior : Ω → X₀} {F : Ω → Pass} {e : X₀ → Z} {φ : Z → BankMap}

/-- The outer chart read at the cursor `m`. -/
def chm (prior : Ω → X₀) (F : Ω → Pass) (e : X₀ → Z) (φ : Z → BankMap) (m : ℕ) (ω : Ω) : SphereMap :=
  fillChart (φ (e (prior ω))) ∘ ((F ω).cursor m).chart

omit [StandardBorelSpace Ω] [IsProbabilityMeasure P] in
/-- **The first admissible scale is a function of the past.** -/
theorem gate_sel (hk : ordinary k) (h : Fam k s B G N₀ P prior F e φ) {R : ℝ} (hR : 0 < R) (r : ℝ) (m : ℕ) :
    ∃ (sel : Ob X₀ → ℕ) (A : Set (Ob X₀)), Measurable sel ∧ MeasurableSet A ∧ ∀ᵐ ω ∂P, Act (F ω) m →
      ((ob prior F m ω ∈ A ↔ ∃ n, Gate s R r (chm prior F e φ m ω) ((F ω).cursor m).w (bs n)) ∧
        (ob prior F m ω ∈ A →
          First s R r (chm prior F e φ m ω) ((F ω).cursor m).w (sel (ob prior F m ω)) ∧
          bsel s R r (chm prior F e φ m ω) ((F ω).cursor m).w = bs (sel (ob prior F m ω)))) := by
  have hrec : Measurable fun z : Ob X₀ => bk (z.2.1 m).2.2.2 :=
    measurable_bk.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
      ((measurable_pi_apply m).comp (measurable_fst.comp measurable_snd)))))
  let Q : ℕ → Ob X₀ → Prop := fun n z => ((∀ p ∈ z.2.2.atSide .left, |p.1| ≤ bs n) ∧
    ∀ p ∈ z.2.2.atSide .right, |p.1| ≤ bs n) ∧
      ¬ Near' (φ (e z.1)) (bk (z.2.1 m).2.2.2) (lowC r) (linePiece 0 (s.sign * (Real.exp 1 * R * bs n)))
  have hQ : ∀ n, MeasurableSet {z | Q n z} := by
    intro n
    have hs : ∀ σ, MeasurableSet {z : Ob X₀ | ∀ p ∈ z.2.2.atSide σ, |p.1| ≤ bs n} := by
      intro σ
      have h1 := measurableSet_forall_mem (measurable_atSide σ) (P := {p | |p.2.1| ≤ bs n})
        (measurableSet_le (measurable_fst.comp measurable_snd).abs measurable_const)
      exact (measurable_snd.comp measurable_snd) h1
    exact ((hs _).inter (hs _)).inter (measurableSet_near (h.hφ.comp (h.he.comp measurable_fst)) hrec
      measurable_const (isCompact_lowC r)).compl
  obtain ⟨sel, hsel, hA, hsp⟩ := exists_sel hQ
  refine ⟨sel, {z | ∃ n, Q n z}, hsel, hA, ?_⟩
  filter_upwards [h.good] with ω ⟨a1, a2, a3, a4, a5⟩ hact
  have c3 := (st_all (by rw [h.hk]; exact hk) a2 a1 m hact.1).1.trav.emb
  have hbk : bk ((ob prior F m ω).2.1 m).2.2.2 = bk ((F ω).cursor m).chart := by
    show bk ((F ω).cursor (min m m)).record.2.2.2 = _
    rw [min_self]
    exact bk_congr fun z hz => ite_eq_left hz
  have hfe : EqOn (fillChart (bk ((F ω).cursor m).chart)) ((F ω).cursor m).chart (closure half) := fill_bk c3.cont
  have hmaps := (emb_congr c3 hfe).maps
  have hfe' : EqOn (chm prior F e φ m ω)
      (fillChart (φ (e (prior ω))) ∘ fillChart (bk ((F ω).cursor m).chart)) (closure half) :=
    fun q hq => by show _ = fillChart _ (fillChart _ q); rw [hfe hq]; rfl
  have h1 : ∀ i, Q i (ob prior F m ω) ↔ Gate s R r (chm prior F e φ m ω) ((F ω).cursor m).w (bs i) := by
    intro i
    show (_ ∧ ¬ Near' _ (bk ((ob prior F m ω).2.1 m).2.2.2) _ _) ↔ _
    rw [hbk]
    exact ((gate_congr hfe' _ _).trans (gate_iff hR (bs_pos i) hmaps)).symm
  refine ⟨exists_congr h1, fun hz => ?_⟩
  obtain ⟨h2, h3⟩ := hsp _ hz
  have hF : First s R r (chm prior F e φ m ω) ((F ω).cursor m).w (sel (ob prior F m ω)) :=
    ⟨(h1 _).1 h2, fun i hi hg => h3 i hi ((h1 i).2 hg)⟩
  refine ⟨hF, ?_⟩
  obtain ⟨h4, h5⟩ := first_find ⟨_, hF.1⟩
  rw [h5, first_unique h4 hF]

end IGBlueprint.Lib.N10_7Fin
