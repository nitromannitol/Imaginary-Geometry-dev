import MoTWeld.LabelledPoints
import MoT.POIA

/-!
# The thin wedge is a Poisson collection of labelled disks

The definition of the wedge speaks of the numbers of labels which hit a set. `wedgePoisson`: this is a Poisson random measure with intensity Lebesgue
measure times the disk measure.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Weld.WedgePoisson

open MoT.Anc

/-- The labels which hit `A`. -/
def hit (A : Set (ℝ × Fld quantumStrip)) (D : BeadSequence) : Set ℕ := {n | ((D n).1, (D n).2.field) ∈ A}

/-- The point measure counts the hits. -/
theorem points_apply (D : BeadSequence) {A : Set (ℝ × Fld quantumStrip)} (hA : MeasurableSet A) :
    points₇₆ D A = ((hit A D).encard : ℝ≥0∞) := by
  unfold points₇₆
  rw [Measure.sum_apply _ hA, ← ENNReal.tsum_set_one, tsum_subtype (hit A D) fun _ => (1 : ℝ≥0∞)]
  refine (tsum_congr fun n => ?_)
  rw [Measure.dirac_apply' _ hA]
  rfl

/-- The reading of a count in `[0,∞]` as a natural number. -/
def rd (x : ℝ≥0∞) : ℕ := ⌊x.toReal⌋₊

theorem measurable_rd : Measurable rd := Nat.measurable_floor.comp ENNReal.measurable_toReal

theorem rd_natCast (k : ℕ) : rd (k : ℝ≥0∞) = k := by simp [rd]

theorem measurable_cast : Measurable fun k : ℕ => (k : ℝ≥0∞) := Measurable.of_discrete

theorem points_of_finite {D : BeadSequence} {A : Set (ℝ × Fld quantumStrip)} (hA : MeasurableSet A) (h : (hit A D).Finite) :
    points₇₆ D A = ((hit A D).encard.toNat : ℕ) := by
  rw [points_apply D hA, h.encard_eq_coe_toFinset_card]
  simp

theorem finite_of_points {D : BeadSequence} {A : Set (ℝ × Fld quantumStrip)} (hA : MeasurableSet A) {k : ℕ}
    (h : points₇₆ D A = k) : (hit A D).Finite := by
  rw [points_apply D hA] at h
  refine encard_ne_top_iff.1 fun e => ?_
  rw [e] at h
  simp at h

/-- **The wedge is a Poisson collection**: a law of bead sequences is the wedge of weight `W` if and only if the labels are positive and
different and the point measure of the labelled fields is Poisson with intensity Lebesgue measure times the disk measure. -/
theorem wedgePoisson :
    ∀ (γ W : ℝ) (M : Measure BeadSequence), Rng γ W →
    (quantumWedge γ W M ↔ IsProbabilityMeasure M ∧ ∃ N, diskHeightLaw γ W N ∧
      (∀ᵐ D ∂M, Function.Injective (fun n => (D n).1) ∧ ∀ n, 0 < (D n).1) ∧
      Lev.IsPoisson points₇₆ ((volume.restrict (Ioi 0)).prod N) M) := by
  intro γ W M _
  refine and_congr_right fun hp => exists_congr fun N => and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · intro h
    constructor
    · intro A hA hM
      obtain ⟨h1, -, h3⟩ := h 1 (fun _ => A) (fun _ => hA) (fun i k hik => absurd (Subsingleton.elim i k) hik) fun _ => hM.lt_top
      have e : (fun D => points₇₆ D A) =ᵐ[M] fun D => (((hit A D).encard.toNat : ℕ) : ℝ≥0∞) := by
        filter_upwards [h1] with D hD
        exact points_of_finite hA (hD 0)
      obtain ⟨m, l⟩ := h3 0
      refine ⟨(measurable_cast.comp_aemeasurable m).congr e.symm, ?_⟩
      rw [Measure.map_congr e, ← l]
      exact (AEMeasurable.map_map_of_aemeasurable measurable_cast.aemeasurable m).symm
    · intro n A hA hM hd
      obtain ⟨h1, h2, -⟩ := h n A hA (fun i k hik => hd hik) fun i => (hM i).lt_top
      refine (h2.comp (fun _ k => (k : ℝ≥0∞)) fun _ => measurable_cast).congr fun i => ?_
      filter_upwards [h1] with D hD
      exact (points_of_finite (hA i) (hD i)).symm
  · intro h j A hA hd I hI hits C
    have h1 : ∀ᵐ D ∂M, ∀ i, (hits i D).Finite := by
      refine ae_all_iff.2 fun i => ?_
      filter_upwards [POIA.ae_natCast h (hA i) (hI i).ne] with D ⟨k, hk⟩
      exact finite_of_points (hA i) hk
    have e : ∀ i, (fun D => rd (points₇₆ D (A i))) =ᵐ[M] C i := by
      intro i
      filter_upwards [h1] with D hD
      rw [points_of_finite (hA i) (hD i), rd_natCast]
      rfl
    refine ⟨h1, ((h.indep j A hA (fun i => (hI i).ne) fun i k hik => hd hik).comp (fun _ => rd) fun _ => measurable_rd).congr e, fun i => ?_⟩
    have l := h.law (A i) (hA i) (hI i).ne
    refine ⟨(measurable_rd.comp_aemeasurable l.aemeasurable).congr (e i), ?_⟩
    rw [← Measure.map_congr (e i)]
    have a := AEMeasurable.map_map_of_aemeasurable measurable_rd.aemeasurable l.aemeasurable
    rw [l.map_eq, Measure.map_map measurable_rd measurable_cast] at a
    have b : (rd ∘ fun k : ℕ => (k : ℝ≥0∞)) = id := funext rd_natCast
    rw [b, Measure.map_id] at a
    exact a.symm

end MoT.Weld.WedgePoisson
