import MoTWeld.Defs

/-!
# The labelled beads as a random point measure

The labels of the beads of the cut cone are different, the point measure of the beads is a measurable function of the sequence, and a Poisson
collection which is read through a random element is Poisson under the law of this element.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Weld

open MoT.Anc

/-- Different beads have different labels. -/
theorem label_inj {γ : ℝ} {q : Dec ⊤ 1} {d : CutData} {e : ℕ → ℕ} {τ l : ℕ → ℝ} (S : SeamSample γ q d e τ l) : Function.Injective l := by
  intro n k h
  have h1 : lab d.out (e n) = lab d.out (e k) := by
    have a := (S.order n k).not.1 h.not_lt
    have b := (S.order k n).not.1 h.not_gt
    exact le_antisymm (not_lt.1 b) (not_lt.1 a)
  exact S.enum.injOn (mem_univ _) (mem_univ _)
    (S.geo.labels _ _ (S.enum.mapsTo (mem_univ n)) (S.enum.mapsTo (mem_univ k)) h1)

/-- The point measure is a measurable function of the bead sequence. -/
theorem measurable_points : Measurable points₇₆ := by
  have hf : Measurable fun B : QuantumBead => B.field := by
    have h : Measurable fun B : QuantumBead => (B.strip, B.field, B.bank) := measurable_iff_comap_le.2 le_rfl
    exact h.snd.fst
  refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
  have e : (fun D : BeadSequence => points₇₆ D A) = fun D => ∑' n, A.indicator (1 : ℝ × Fld quantumStrip → ℝ≥0∞) ((D n).1, (D n).2.field) := by
    funext D
    unfold points₇₆
    rw [Measure.sum_apply _ hA]
    exact tsum_congr fun n => Measure.dirac_apply' _ hA
  rw [e]
  refine Measurable.tsum fun n => (measurable_one.indicator hA).comp ?_
  exact ((measurable_pi_apply n).fst).prodMk (hf.comp (measurable_pi_apply n).snd)

/-- A Poisson collection read through a random element is Poisson under the law of this element. -/
theorem isPoisson_map_law {Ω Y S : Type} [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace S] {R : Measure Ω} [IsProbabilityMeasure R]
    {D : Ω → Y} (hD : AEMeasurable D R) {N : Y → Measure S} (hN : Measurable N) {M : Measure S}
    (h : Lev.IsPoisson (fun ω => N (D ω)) M R) : Lev.IsPoisson N M (R.map D) := by
  have hc : ∀ A, MeasurableSet A → Measurable fun y => N y A := fun A hA => (Measure.measurable_coe hA).comp hN
  have hp : IsProbabilityMeasure (R.map D) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hD MeasurableSet.univ, preimage_univ, measure_univ]⟩
  constructor
  · intro A hA hM
    refine ⟨(hc A hA).aemeasurable, ?_⟩
    rw [AEMeasurable.map_map_of_aemeasurable (hc A hA).aemeasurable hD]
    exact (h.law A hA hM).map_eq
  · intro n A hA hM hd
    have m : ∀ i, Measurable fun y => N y (A i) := fun i => hc _ (hA i)
    have a := (iIndepFun_iff_map_fun_eq_pi_map fun i => (m i).comp_aemeasurable hD).1 (h.indep n A hA hM hd)
    refine (iIndepFun_iff_map_fun_eq_pi_map fun i => (m i).aemeasurable).2 ?_
    rw [AEMeasurable.map_map_of_aemeasurable (measurable_pi_iff.2 m).aemeasurable hD]
    refine a.trans ?_
    congr 1
    funext i
    exact (AEMeasurable.map_map_of_aemeasurable (m i).aemeasurable hD).symm

end MoT.Weld
