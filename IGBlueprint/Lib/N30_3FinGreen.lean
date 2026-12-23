import IGBlueprint.Lib.N30_3FinPre
import IGBlueprint.Lib.N30_3FinPl
import IGBlueprint.Lib.N25_1FinPos

/-!
# Node 30.3: the Green function outside the observed sets

The seeds of the requests of time zero may be left out of the observed set: `green_hole`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical RealInnerProductSpace

namespace IGBlueprint.Lib.N30_3Fin

open IGBlueprint IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N30_2FinG
  LQGMetric LQGMetric.MarkovHarm LQGMetric.MarkovZB QuantumZipper.K3 LQGMetric.MarkovGerm
  LQGMetric.MarkovAsm LQGMetric.MarkovExt

theorem green_ext {U W : Window} (hW : ZBAdmissible W) (f g : Test U) :
    greenCov (points W) f g = ⟪rv W (extC U f), rv W (extC U g)⟫ := by
  rw [inner_rv_rv hW, coe_extC, coe_extC]; rfl

theorem green_polar {U W W' : Window} (hW : ZBAdmissible W) (hW' : ZBAdmissible W') {F : Set ℂ}
    (hF : F.Finite) (h : points W' = points W \ F) (f g : Test U) :
    greenCov (points W') f g = greenCov (points W) f g := by
  have hle : W' ≤ W := by
    show points W' ⊆ points W
    rw [h]; exact sdiff_subset
  have hrg := N30_3FinPl.point_polar W W' F hF h
  have key : ∀ φ : TestC, rv W' φ = rv W φ := fun φ => by
    rw [← starProjection_rv hle hW φ]
    exact Submodule.starProjection_eq_self_iff.2 (hrg ▸ rv_mem W φ)
  rw [green_ext hW, green_ext hW', key, key]

variable {n m : ℕ} {Ω : Type} [MeasurableSpace Ω] {d : Survey n} {P : Measure Ω}

omit [MeasurableSpace Ω] in
theorem active_or (r : SurveyRun d m Ω) (x : Ω) (i : Fin m) :
    r.active x i ∨ (r.s x i).atCut = .seed := by
  by_cases h : (r.s x i).atCut = .seed
  · exact Or.inr h
  · exact Or.inl h

omit [MeasurableSpace Ω] in
theorem pieces_active {r : SurveyRun d m Ω} {x : Ω} {i : Fin m} (h : r.active x i) :
    r.pieces x i = (r.s x i).seen d.b.U d.z (r.γ x) := ite_eq_left h

omit [MeasurableSpace Ω] in
theorem seen_seed {r : SurveyRun d m Ω} {x : Ω} {i : Fin m} (h : (r.s x i).atCut = .seed) :
    (r.s x i).seen d.b.U d.z (r.γ x) = {d.z (r.s x i).label} := by
  unfold Request.seen; rw [h]; rfl

/-- The seeds of the requests of time zero. -/
def seeds (r : SurveyRun d m Ω) (x : Ω) : Set ℂ :=
  (fun i => d.z (r.s x i).label) '' {i | (r.s x i).atCut = .seed}

omit [MeasurableSpace Ω] in
theorem finite_seeds (r : SurveyRun d m Ω) (x : Ω) : (seeds r x).Finite := (toFinite _).image _

omit [MeasurableSpace Ω] in
theorem seen_union (r : SurveyRun d m Ω) (x : Ω) :
    (⋃ i, (r.s x i).seen d.b.U d.z (r.γ x)) = hole r x ∪ seeds r x := by
  ext w
  constructor
  · intro h
    obtain ⟨i, hi⟩ := mem_iUnion.1 h
    rcases active_or r x i with h1 | h1
    · exact Or.inl (mem_iUnion.2 ⟨i, by rw [pieces_active h1]; exact hi⟩)
    · rw [seen_seed h1] at hi
      exact Or.inr ⟨i, h1, hi.symm⟩
  · rintro (h | ⟨i, h1, rfl⟩)
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h
      unfold SurveyRun.pieces at hi
      split_ifs at hi with h1
      · exact mem_iUnion.2 ⟨i, hi⟩
      · exact absurd hi (notMem_empty _)
    · exact mem_iUnion.2 ⟨i, by rw [seen_seed h1]; rfl⟩

/-- **The Green function outside the observed sets.** -/
theorem green_hole (hG : StageGeo) (r : SurveyRun d m Ω) (hs : d.samples P r.h r.γ)
    (ha : r.geometric P) (hc : r.compact P) (hpos : ∀ᵐ x ∂P, x ∈ r.positive) :
    ∀ᵐ x ∂P, r.complement x ≤ d.b.U ∧ ZBAdmissible (r.complement x) ∧
      ∀ φ ψ : Test d.b.U, greenCov (points d.b.U \ hole r x) φ ψ =
        greenCov (points (r.complement x)) φ ψ := by
  have hR := reg_outside h21 h22 hs.1 hs.2.2.2 (s := r.s) hpos
  filter_upwards [hG P r hs ha hc hpos, hR.adm] with x h1 h2
  obtain ⟨h3, h4, ⟨W, hW, hWa⟩, -⟩ := h1
  refine ⟨outside_le _ _ _ _, h2, fun φ ψ => ?_⟩
  have hcl : IsClosed (hole r x) := isClosed_iUnion_of_finite fun i => by
    by_cases h : r.active x i
    · exact (h3 i h).1.isClosed
    · rw [h4 i h]; exact isClosed_empty
  rw [← hW]
  refine (green_polar hWa h2 (finite_seeds r x) ?_ φ ψ).symm
  show points (Schedule.outside d.b.U d.z (r.γ x) (r.s x)) = _
  rw [points_outside, seen_union, (hcl.union (finite_seeds r x).isClosed).closure_eq, hW,
    sdiff_sdiff]

end IGBlueprint.Lib.N30_3Fin
