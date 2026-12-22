import IGBlueprint.Lib.N22_1AbsoluteRead
import IGBlueprint.CompactExits

/-! Node 27.1 (board draft, igc-c2): **RecordStop from a witness read through freezing.**

A stop `σ` has a witness at `t` if some measurable `B` has `σ a ≤ t ↔ a.absolute t ∈ B` for almost
every ray. Unlike `PastStop` and `Galmarino`, nothing is asked of `σ` on frozen rays. The witness
may be any formula in the frozen past, which is what the radial-clock cap stops need.

* `aemeasurable_of_witness`: almost sure continuity (Lib `N20_0.planeCont`) and witnesses at every `t`
  give `AEMeasurable σ`. `{σ ≤ t}` is a.e. equal to the measurable set
  `{a ∈ planeCont | a.absolute t ∈ B}` (Lib `N22_1.measurable_absolute_cont`); the null-measurable
  `measurable_of_Iic` step is the pattern of Lib `N20_1LevelStop`;
* `recordStop_of_witness`, `exitStop_of_witness`. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

namespace RecWitness

/-- A witness for `{σ ≤ t}` in the frozen past at `t`. -/
def Witness (P : Measure PlaneRay) (σ : PlaneRay → ℝ) (t : ℝ) : Prop :=
  ∃ B : Set PlaneRay, MeasurableSet B ∧ ∀ᵐ a ∂P, (σ a ≤ t ↔ a.absolute t ∈ B)

theorem aemeasurable_of_witness {P : Measure PlaneRay} {σ : PlaneRay → ℝ}
    (hc : ∀ᵐ a ∂P, a ∈ N20_0.planeCont) (h : ∀ t, Witness P σ t) : AEMeasurable σ P := by
  have hnull : ∀ t : ℝ, NullMeasurableSet {a | σ a ≤ t} P := by
    intro t
    obtain ⟨B, hB, hiff⟩ := h t
    have hm : Measurable fun x : N20_0.planeCont => x.1.absolute t :=
      N22_1.measurable_absolute_cont measurable_subtype_coe (fun x => x.2) measurable_const
    have hS : MeasurableSet (Subtype.val '' ((fun x : N20_0.planeCont => x.1.absolute t) ⁻¹' B)) :=
      MeasurableSet.subtype_image N20_0.measurableSet_planeCont (hm hB)
    refine ⟨_, hS, (hiff.and hc).mono fun a ha => propext ?_⟩
    show σ a ≤ t ↔ a ∈ Subtype.val '' ((fun x : N20_0.planeCont => x.1.absolute t) ⁻¹' B)
    rw [ha.1]
    constructor
    · intro hb
      exact ⟨⟨a, ha.2⟩, hb, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact hx
  have hmeas := measurable_of_Iic (δ := NullMeasurableSpace PlaneRay P) (f := σ) hnull
  exact (show NullMeasurable σ P from fun E hE => hmeas hE).aemeasurable

theorem recordStop_of_witness {P : Measure PlaneRay} {σ : PlaneRay → ℝ}
    (hc : ∀ᵐ a ∂P, a ∈ N20_0.planeCont) (h : ∀ t, Witness P σ t) :
    RecordStop P PlaneRay.absolute σ := by
  refine ⟨aemeasurable_of_witness hc h, fun t => ?_⟩
  obtain ⟨B, hB, hiff⟩ := h t
  exact ⟨(fun e : PlaneRay => e.absolute t) ⁻¹' B,
    MeasurableSpace.measurableSet_comap.2 ⟨B, hB, rfl⟩, hiff⟩

theorem exitStop_of_witness {U V : Window} {J : Measure (ExitPair U)} {σ : PlaneRay → ℝ}
    (hc : ∀ᵐ a ∂J.map Prod.fst, a ∈ N20_0.planeCont) (h : ∀ t, Witness (J.map Prod.fst) σ t)
    (hle : ∀ᵐ x ∂J, σ x.1 ≤ x.1.exitTime V) : exitStop V J σ :=
  ⟨recordStop_of_witness hc h, hle⟩

end RecWitness

end IGBlueprint.Lib.N27_1
