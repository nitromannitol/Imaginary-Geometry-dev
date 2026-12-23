import IGBlueprint.Lib.N47_4FinSel

/-!
# Node 47.4: the limit is local

`Sel.locZ`: on the event that the support of the test lies in the open set of the limit, the limit is known from the remainder.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace IGBlueprint.Lib.N47_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N4_5ZQ (cb exists_cb)

theorem Kn.iInter {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E] {P : Measure Ω} {R : Ω → E} {ι : Type} [Countable ι] {A : ι → Set Ω}
    (h : ∀ n, Known P (observed R) (A n)) : Known P (observed R) (⋂ n, A n) := by
  choose B hB h1 using fun n => known_iff.1 (h n)
  exact known_iff.2 ⟨⋂ n, B n, MeasurableSet.iInter hB, by
    filter_upwards [ae_all_iff.2 h1] with x a
    simp only [mem_iInter, a]⟩

variable {Ω X Y : Type} [mΩ : MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y] [PseudoMetricSpace Y] [BorelSpace Y] {P : Measure Ω}
  {h : Ω → HField} {m : ℂ → ℝ} {A : ℕ → Set Ω} {ρ : ℕ → Ω → X} {O : X → Set ℂ} {N : ℕ → ℕ → Set Ω} {Z : Ω → Y} {OZ : Ω → Set ℂ} {y : X → Y}

/-- The event that the support of the test lies in the open set of the limit. -/
def Sz (OZ : Ω → Set ℂ) (v : HTest) : Set Ω := {ω | tsupport (v : ℂ → ℝ) ⊆ OZ ω}

namespace Sel

variable (S : Sel P h m A ρ O N Z OZ y)
include S

omit [BorelSpace Y] in
/-- The event `f Z < q` is described by the records. -/
theorem lt_iff {f : Y → ℝ} (hf : Continuous f) (q : ℝ) (v : HTest) : ∀ᵐ ω ∂P, ω ∈ Sz OZ v ∩ {ω | f (Z ω) < q} ↔
    ω ∈ ⋃ l : ℕ, ⋂ k : ℕ, ⋃ j : ℕ, (Saf (A j) (ρ j) O v ∩ N k j) ∩ (Saf (A j) (ρ j) O v ∩ ρ j ⁻¹' {x | f (y x) < q - 1 / ((l : ℝ) + 1)}) := by
  filter_upwards [S.inZ, S.late, S.lim] with ω a1 a2 a3
  constructor
  · rintro ⟨h1, h2⟩
    choose s hs using a2
    obtain ⟨h3, h4⟩ := a3 s (Eventually.of_forall hs)
    obtain ⟨l, hl⟩ := exists_nat_one_div_lt (show (0 : ℝ) < q - f (Z ω) from sub_pos.2 h2)
    have h5 : f (Z ω) < q - 1 / ((l : ℝ) + 1) := by
      have : (1 : ℝ) / ((l : ℝ) + 1) < q - f (Z ω) := hl
      linarith
    refine mem_iUnion.2 ⟨l, mem_iInter.2 fun k => ?_⟩
    have h6 := ((hf.tendsto _).comp h3).eventually_lt_const h5
    obtain ⟨n, ⟨h7, h8⟩, h9⟩ := ((h6.and (h4 _ h1 v.hasCompactSupport.isCompact)).and (eventually_ge_atTop k)).exists
    have hS : ω ∈ Saf (A (s n)) (ρ (s n)) O v := ⟨S.sub n _ (hs n), h8⟩
    exact mem_iUnion.2 ⟨s n, ⟨hS, S.mono _ h9 (hs n)⟩, hS, h7⟩
  · intro h1
    obtain ⟨l, h2⟩ := mem_iUnion.1 h1
    choose s hs using fun k => mem_iUnion.1 (mem_iInter.1 h2 k)
    have h3 : ∀ k, ω ∈ N k (s k) := fun k => (hs k).1.2
    obtain ⟨h4, -⟩ := a3 s (Eventually.of_forall h3)
    refine ⟨fun z hz => a1 0 _ (h3 0) ((hs 0).1.1.2 hz), ?_⟩
    have h5 : f (Z ω) ≤ q - 1 / ((l : ℝ) + 1) := le_of_tendsto ((hf.tendsto _).comp h4) (Eventually.of_forall fun k => (hs k).2.2.le)
    have h6 : (0 : ℝ) < 1 / ((l : ℝ) + 1) := by positivity
    show f (Z ω) < q
    linarith

theorem lt_known {f : Y → ℝ} (hf : Continuous f) (q : ℝ) {v : HTest} (hv : OrthonormalTests (one v)) :
    Known P (observed (Rm v m h)) (Sz OZ v ∩ {ω | f (Z ω) < q}) := by
  refine Kn.congr (Kn.iUnion fun l : ℕ => Kn.iInter fun k : ℕ => Kn.iUnion fun j : ℕ => Kn.inter (S.locN k j v hv)
    (S.loc j {x | f (y x) < q - 1 / ((l : ℝ) + 1)} ((hf.measurable.comp S.my) measurableSet_Iio) v hv)) (S.lt_iff hf q v)

/-- **The limit is local.** -/
theorem locZ {C : Set Y} (hC : MeasurableSet C) {v : HTest} (hv : OrthonormalTests (one v)) :
    Known P (observed (Rm v m h)) (Sz OZ v ∩ Z ⁻¹' C) := by
  have hall : Known P (observed (Rm v m h)) (Sz OZ v) :=
    Kn.congr (S.lt_known (f := fun _ => 0) continuous_const 1 hv) (ae_of_all _ fun ω => ⟨fun h => ⟨h, show (0 : ℝ) < 1 from zero_lt_one⟩, fun h => h.1⟩)
  refine MeasurableSet.induction_on_open (C := fun C _ => Known P (observed (Rm v m h)) (Sz OZ v ∩ Z ⁻¹' C)) (fun U hU => ?_) (fun C _ h => ?_)
    (fun f _ _ h => ?_) C hC
  · by_cases hU' : Uᶜ.Nonempty
    · refine Kn.congr (S.lt_known (f := fun y => -Metric.infDist y Uᶜ) (Metric.continuous_infDist_pt _).neg 0 hv) (ae_of_all _ fun ω => and_congr_right fun _ => ?_)
      show Z ω ∈ U ↔ -Metric.infDist (Z ω) Uᶜ < 0
      rw [neg_lt_zero, ← hU.isClosed_compl.notMem_iff_infDist_pos hU', notMem_compl_iff]
    · rw [not_nonempty_iff_eq_empty, compl_empty_iff] at hU'
      rw [hU', preimage_univ, inter_univ]; exact hall
  · refine Kn.congr (Kn.diff hall h) (ae_of_all _ fun ω => ⟨fun a => ⟨a.1, fun b => a.2 b.2⟩, fun a => ⟨a.1, fun b => a.2 ⟨a.1, b⟩⟩⟩)
  · rw [preimage_iUnion, inter_iUnion]
    exact Kn.iUnion h

/-- The choice of a record and an event of the limit. -/
theorem fst_locZ (k n j : ℕ) {C : Set Y} (hC : MeasurableSet C) : Loc P h m (A j) (ρ j) O (Lrg ρ O N k n j ∩ Z ⁻¹' C) := by
  intro v hv
  refine Kn.congr (Kn.inter (S.fst_loc k n j v hv) (S.locZ hC hv)) ?_
  filter_upwards [S.inZ] with ω a
  exact ⟨fun h => ⟨⟨h.1, h.2.1⟩, fun z hz => a k j h.2.1.1 (h.1.2 hz), h.2.2⟩, fun h => ⟨h.1.1, h.1.2, h.2.2⟩⟩

end Sel

end IGBlueprint.Lib.N47_4Fin
