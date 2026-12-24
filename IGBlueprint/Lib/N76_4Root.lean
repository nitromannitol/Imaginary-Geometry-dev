import IGBlueprint.S76Welding
import IGBlueprint.Lib.N73_1FinSym
import IGBlueprint.Lib.N76_4BridgeLaw
import IGBlueprint.Lib.N76_4Reverse
import IGBlueprint.Lib.N76_4Rigid
import IGBlueprint.Lib.N76_4BridgeMain

/-! Node 76.4 proved from named pieces. `root` has the frozen statement of `n76_4`, with 76.3 as
a hypothesis in its frozen words. `config_measurable`, `bridge_config`, `marks_good` and
`weld_reverses` are proved in `IGBlueprint.Lib.N76_4*`; the statements with `sorry` here are
open; `weld_rigid` is proved in `N76_4Rigid` and
`bridge_exists` in `N76_4BridgeMain`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N76_4

/-- A thin cone law exists (needed to use 76.3 at all). -/
theorem cone_exists (γ W : ℝ) (hγ : γ ∈ Ioo 0 2) (hW : W ∈ Ioo 0 (γ^2/2)) :
    ∃ P0 : Measure (C(ℝ, ℝ) × PlaneField), thinCone γ W P0 := by
  sorry

/-- The bridge of the bead process ending at `(ℓ,ℓ)` exists. -/
theorem bridge_exists (γ W T ℓ : ℝ) (hγ : γ ∈ Ioo 0 2) (hW : W ∈ Ioo 0 (γ^2/2))
    (hT : T ∈ Icc 1 2) (hℓ : ℓ ∈ Icc 1 2)
    (P : Measure BeadSequence) (q : ℝ → ℝ × ℝ → ℝ)
    (hdisk : DiskReadings γ W)
    (hP : quantumWedge γ W P) (hq : hasBeadDensities γ P q) :
    ∃ R, bridgeBeads γ T ℓ P q R :=
  IGBlueprint.Lib.N76_4Poisson.bridge_exists γ W T ℓ (lt_of_lt_of_le one_pos hT.1)
    (lt_of_lt_of_le one_pos hℓ.1) P q hdisk hP hq

/-- The reversed bridge is a bridge. -/
theorem bridge_reverses (γ W T ℓ : ℝ) (hγ : γ ∈ Ioo 0 2) (hW : W ∈ Ioo 0 (γ^2/2))
    (hT : T ∈ Icc 1 2) (hℓ : ℓ ∈ Icc 1 2)
    (P : Measure BeadSequence) (q : ℝ → ℝ × ℝ → ℝ)
    (hdisk : DiskReadings γ W)
    (hP : quantumWedge γ W P) (hq : hasBeadDensities γ P q)
    (R : Measure BeadSequence) (hR : bridgeBeads γ T ℓ P q R) :
    AEMeasurable (revBeads T) R ∧ bridgeBeads γ T ℓ P q (R.map (revBeads T)) := by
  sorry

/-- Length welding of the bridge: two cone charts from 76.3, glued in a bead whose shore
intervals overlap; the seam is removable. -/
theorem weld_exists (h763 : type_of% @IGBlueprint.n76_3)
    (γ W T ℓ : ℝ) (hγ : γ ∈ Ioo 0 2) (hW : W ∈ Ioo 0 (γ^2/2))
    (hT : T ∈ Icc 1 2) (hℓ : ℓ ∈ Icc 1 2)
    (P : Measure BeadSequence) (q : ℝ → ℝ × ℝ → ℝ)
    (hP : quantumWedge γ W P) (hq : hasBeadDensities γ P q)
    (R : Measure BeadSequence) (hR : bridgeBeads γ T ℓ P q R) :
    ∀ᵐ D ∂ R, ∃ A, diagonalWeld γ ℓ D T A ∧ SeamRemovable A.trace := by
  sorry

/-- Uniqueness of the welding when one solution has a removable seam. No probability. -/
theorem weld_rigid (γ ℓ T : ℝ) (D : BeadSequence) (A A' : Curve)
    (hinj : InjOn (fun n => (D n).1) {n | (D n).1 ∈ Ioo 0 T})
    (h : diagonalWeld γ ℓ D T A) (h' : diagonalWeld γ ℓ D T A')
    (hrem : SeamRemovable A.trace) : A = A' :=
  IGBlueprint.Lib.N76_4Rigid.weld_rigid γ ℓ T D A A' hinj h h' hrem

/-- A welding can be chosen as a measurable function of the configuration. -/
theorem weld_select (γ W T ℓ : ℝ) (hγ : γ ∈ Ioo 0 2) (hW : W ∈ Ioo 0 (γ^2/2))
    (hT : T ∈ Icc 1 2) (hℓ : ℓ ∈ Icc 1 2)
    (P : Measure BeadSequence) (q : ℝ → ℝ × ℝ → ℝ)
    (hP : quantumWedge γ W P) (hq : hasBeadDensities γ P q)
    (hex : ∀ R, bridgeBeads γ T ℓ P q R →
      ∀ᵐ D ∂ R, ∃ A, diagonalWeld γ ℓ D T A ∧ SeamRemovable A.trace) :
    ∃ f : Measure (ℝ × Fld quantumStrip) → Curve, Measurable f ∧
      ∀ R, bridgeBeads γ T ℓ P q R →
        ∀ᵐ D ∂ R, diagonalWeld γ ℓ D T (f (bridgeConfiguration T D)) := by
  sorry

attribute [-instance] IGBlueprint.curveTopology in
theorem root (h763 : type_of% @IGBlueprint.n76_3) : type_of% @IGBlueprint.n76_4 := by
  intro γ W T ℓ hγ hW hT hℓ P q hP hq
  obtain ⟨P0, hP0⟩ := cone_exists γ W hγ hW
  have hdisk : DiskReadings γ W := (h763 γ W hγ hW P0 hP0).1
  have hex := fun R hR => weld_exists h763 γ W T ℓ hγ hW hT hℓ P q hP hq R hR
  obtain ⟨f, hf, hweld⟩ := weld_select γ W T ℓ hγ hW hT hℓ P q hP hq hex
  have huniq : ∀ R, bridgeBeads γ T ℓ P q R → ∀ᵐ D ∂ R, ∀ A, diagonalWeld γ ℓ D T A →
      A = f (bridgeConfiguration T D) := by
    intro R hR
    filter_upwards [hex R hR, hweld R hR, hR.2.1] with D h0 hfD hD A hA
    obtain ⟨A0, h0, hrem⟩ := h0
    rw [← weld_rigid γ ℓ T D A0 (f (bridgeConfiguration T D)) hD.2 h0 hfD hrem,
      ← weld_rigid γ ℓ T D A0 A hD.2 h0 hA hrem]
  have hcomp : Measurable fun D : BeadSequence => f (bridgeConfiguration T D) :=
    hf.comp (config_measurable T)
  refine ⟨config_measurable, ?_, ?_⟩
  · intro R hR
    refine ⟨marks_good γ W T ℓ hdisk P q hP R hR, fun A hA => ?_⟩
    have hAf : A =ᵐ[R] fun D => f (bridgeConfiguration T D) := by
      filter_upwards [hA, huniq R hR] with D h1 h2 using h2 _ h1
    exact ⟨hcomp.aemeasurable.congr hAf.symm, (config_measurable T).aemeasurable, f, hf,
      hAf.symm⟩
  · obtain ⟨R, hR⟩ := bridge_exists γ W T ℓ hγ hW hT hℓ P q hdisk hP hq
    refine ⟨R, fun D => f (bridgeConfiguration T D), hR, hcomp.aemeasurable,
      ⟨(config_measurable T).aemeasurable, f, hf, ae_of_all _ fun _ => rfl⟩, hweld R hR, ?_⟩
    obtain ⟨hrm, hR'⟩ := bridge_reverses γ W T ℓ hγ hW hT hℓ P q hdisk hP hq R hR
    have hinv : Measurable invertedReverse :=
      IGBlueprint.Lib.N73_1Fin.continuous_invertedReverse.measurable
    have key : (fun D => invertedReverse (f (bridgeConfiguration T D))) =ᵐ[R]
        fun D => f (bridgeConfiguration T (revBeads T D)) := by
      filter_upwards [ae_of_ae_map hrm (huniq _ hR'), hweld R hR] with D h1 h2
      exact h1 _ (weld_reverses γ ℓ T D _ h2)
    calc (R.map fun D => f (bridgeConfiguration T D)).map invertedReverse
        = R.map fun D => invertedReverse (f (bridgeConfiguration T D)) :=
          AEMeasurable.map_map_of_aemeasurable hinv.aemeasurable hcomp.aemeasurable
      _ = R.map ((fun D => f (bridgeConfiguration T D)) ∘ revBeads T) := Measure.map_congr key
      _ = (R.map (revBeads T)).map (fun D => f (bridgeConfiguration T D)) :=
          (AEMeasurable.map_map_of_aemeasurable hcomp.aemeasurable hrm).symm
      _ = ((R.map (revBeads T)).map (bridgeConfiguration T)).map f :=
          (Measure.map_map hf (config_measurable T)).symm
      _ = (R.map (bridgeConfiguration T)).map f := by
          rw [bridge_config γ T ℓ P q _ R hR' hR]
      _ = R.map fun D => f (bridgeConfiguration T D) := Measure.map_map hf (config_measurable T)

end IGBlueprint.Lib.N76_4
