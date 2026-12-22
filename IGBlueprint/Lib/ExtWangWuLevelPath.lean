import IGBlueprint.Lib.N3_2
import IGBlueprint.Lib.N37_3Opening
import IGBlueprint.Lib.N5_2U
import IGBlueprint.Lib.N6_3Zero

/-! # A two-seed coupling is a path of the adjacent word

`pathOf_two`: an optional hull coupling of the two-seed word `(l; r)` with infinite lifetime and a
transient generating trace gives a `PathOf` the word `Word.adjacent l r`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtWangWuLevel

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N5_2 IGBlueprint.Lib.StageLaw

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The adjacent word with weights above `-2` is legal. -/
theorem legal_adjacent {l r : ℝ} (hl : -2 < l) (hr : -2 < r) : (Word.adjacent l r).legal := by
  refine ⟨N3_2.ordered_adj l r, fun s u hu => ?_⟩
  cases s
  · have e : (Word.adjacent l r).cum .left u = l := by
      show ∑ i : Fin 1, (if |((([(0, l)] : List (ℝ × ℝ))).get i).1| ≤ u then
        ((([(0, l)] : List (ℝ × ℝ))).get i).2 else 0) = l
      rw [Fin.sum_univ_one]
      simp [hu]
    rwa [e]
  · have e : (Word.adjacent l r).cum .right u = r := by
      show ∑ i : Fin 1, (if |((([(0, r)] : List (ℝ × ℝ))).get i).1| ≤ u then
        ((([(0, r)] : List (ℝ × ℝ))).get i).2 else 0) = r
      rw [Fin.sum_univ_one]
      simp [hu]
    rwa [e]

/-- **A transient two-seed coupling is a path of the adjacent word.** -/
theorem pathOf_two {q l r : ℝ} (hq : 0 < q) {F : MeasureTheory.Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {VL VR : Fin 1 → ℝ≥0 → Ω → ℝ} {B : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞} {h : Ω → HField}
    (hC : InteractingSLE.IsOptionalHullCoupling q InteractingSLE.LP.twoSeedXL
      InteractingSLE.LP.twoSeedXR (fun _ => l) (fun _ => r) P F W VL VR B ζ h)
    (hζ : ∀ᵐ ω ∂P, ζ ω = ⊤) {η : Ω → ℝ≥0 → ℂ}
    (hη : ∀ᵐ ω ∂P, InteractingSLE.IsGeneratingTrace (fun t => W t ω) ⊤ (η ω) ∧
      Tendsto (fun t => ‖η ω t‖) atTop atTop) :
    PathOf q (Word.adjacent l r) P h (fun ω => completedTrace (η ω) ⊤) := by
  set w := Word.adjacent l r with hw
  have hord : w.ordered := N3_2.ordered_adj l r
  set d : Ω → Drive := flowDrive W VL VR ζ with hd
  set X : Ω → Stage := fun ω => { toDrive := d ω, η := η ω } with hX
  have eL : VL = (fun (i : Fin 1) t ω => (d ω).left w i t) := by
    funext i t ω
    show VL i t ω = if h : (i : ℕ) < 1 then VL ⟨i, h⟩ t ω else 0
    rw [dite_eq_left i.2]
  have eR : VR = (fun (i : Fin 1) t ω => (d ω).right w i t) := by
    funext i t ω
    show VR i t ω = if h : (i : ℕ) < 1 then VR ⟨i, h⟩ t ω else 0
    rw [dite_eq_left i.2]
  have hC' : InteractingSLE.IsOptionalHullCoupling q w.xL w.xR w.ρL w.ρR P F
      (fun t ω => (d ω).W t) (fun i t ω => (d ω).left w i t) (fun i t ω => (d ω).right w i t)
      B (fun ω => (d ω).life) h := by
    have h0 := hC
    have e1 : (InteractingSLE.LP.twoSeedXL : Fin 1 → ℝ) = (w.xL : Fin 1 → ℝ) :=
      (N6_3.xL_adjacent l r).symm
    have e2 : (InteractingSLE.LP.twoSeedXR : Fin 1 → ℝ) = (w.xR : Fin 1 → ℝ) :=
      (N6_3.xR_adjacent l r).symm
    have e3 : (fun _ : Fin 1 => l) = (w.ρL : Fin 1 → ℝ) := (N6_3.ρL_adjacent l r).symm
    have e4 : (fun _ : Fin 1 => r) = (w.ρR : Fin 1 → ℝ) := (N6_3.ρR_adjacent l r).symm
    rw [eL, eR, e1, e2, e3, e4] at h0
    exact h0
  have hEv : Evolves q w P F d B := ⟨inferInstance, hC'.1⟩
  have hpad : ∀ ω s i, (w.atSide s).length ≤ i → (d ω).V s i = fun _ => 0 := by
    intro ω s i hi
    cases s
    · have hn : ¬ i < 1 := not_lt.2 hi
      funext t
      show (if h : i < 1 then VL ⟨i, h⟩ t ω else 0) = 0
      exact dite_eq_right hn
    · have hn : ¬ i < 1 := not_lt.2 hi
      funext t
      show (if h : i < 1 then VR ⟨i, h⟩ t ω else 0) = 0
      exact dite_eq_right hn
  have hmk : ∀ᵐ ω ∂P, N61_1.mkStage ((d ω).killed w) = X ω := by
    filter_upwards [hC.1.2.2.2.2, hη, hζ] with ω hp hg hz
    have hg' : InteractingSLE.IsGeneratingTrace (d ω).W (d ω).life (η ω) := by
      show InteractingSLE.IsGeneratingTrace (fun t => W t ω) (ζ ω) (η ω)
      rw [hz]; exact hg.1
    have e := ctrace_flow w hg' hp.2.2.2.1 hp.1 hz
    rw [killed_top w (hpad ω) hz] at e ⊢
    show ({ toDrive := d ω, η := ctrace (d ω) } : Stage) = { toDrive := d ω, η := η ω }
    rw [e]
  have hXm : AEMeasurable X P :=
    (N61_1.measurable_mkStage.comp_aemeasurable (N2_1.aemeasurable_killed hq hEv)).congr hmk
  have hS : SignedCoupling q w P F X B h := by
    refine ⟨inferInstance, hC', ?_⟩
    filter_upwards [hη, hζ] with ω hg hz
    show InteractingSLE.IsGeneratingTrace (fun t => W t ω) (ζ ω) (η ω)
    rw [hz]; exact hg.1
  have hfg : ∀ᵐ ω ∂P, (X ω).toDrive.frozen w ∧ (X ω).generated := by
    filter_upwards [hC.1.2.2.2.2, hη, hζ, hmk] with ω hp hg hz hm
    have hlt : ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ ω := fun t => by rw [hz]; exact ENNReal.coe_lt_top
    have huniv : {t : ℝ≥0 | (t : ℝ≥0∞) < ζ ω} = univ := eq_univ_of_forall hlt
    have hWc : Continuous fun t => W t ω := by
      have h1 := hp.2.2.2.1; rw [huniv] at h1; exact continuousOn_univ.1 h1
    have hVLc : ∀ i, Continuous fun t => VL i t ω := fun i => by
      have h1 := hp.2.2.2.2.1 i; rw [huniv] at h1; exact continuousOn_univ.1 h1
    have hVRc : ∀ i, Continuous fun t => VR i t ω := fun i => by
      have h1 := hp.2.2.2.2.2.1 i; rw [huniv] at h1; exact continuousOn_univ.1 h1
    refine ⟨⟨hWc, fun s i => ?_, hpad ω, fun t ht => absurd ht (not_le.2 (hlt t))⟩, ?_⟩
    · by_cases hi : i < 1
      · cases s
        · have e : (d ω).V .left i = fun t => VL ⟨i, hi⟩ t ω := funext fun t => dite_eq_left hi
          show Continuous ((d ω).V .left i)
          rw [e]; exact hVLc _
        · have e : (d ω).V .right i = fun t => VR ⟨i, hi⟩ t ω := funext fun t => dite_eq_left hi
          show Continuous ((d ω).V .right i)
          rw [e]; exact hVRc _
      · have e : (d ω).V s i = fun _ => 0 := hpad ω s i (by cases s <;> exact not_lt.1 hi)
        show Continuous ((d ω).V s i)
        rw [e]; exact continuous_const
    · have hg' : InteractingSLE.IsGeneratingTrace (d ω).W (d ω).life (η ω) := by
        show InteractingSLE.IsGeneratingTrace (fun t => W t ω) (ζ ω) (η ω)
        rw [hz]; exact hg.1
      have hgc := generated_ctrace (a := d ω) hg' hWc hp.1 (fun _ => hg.2)
      rw [← hm, killed_top w (hpad ω) hz]
      exact hgc
  have hlaw := coupledByLaw hq hord F X B h hXm hS hfg
  have hgm : AEMeasurable (fun a : Stage × HField => (a.1.path, a.2))
      (P.map fun ω => (X ω, h ω)) := by
    refine ⟨fun a => (Curve.ofRaw (PathMeasurable.raw a.1), a.2),
      (PathMeasurable.measurable_path'.comp measurable_fst).prodMk measurable_snd, ?_⟩
    have hG : ∀ᵐ a ∂(P.map fun ω => (X ω, h ω)), a ∈ N37_3.Good2 :=
      (ae_map_iff hlaw.1 N37_3.measurableSet_Good2).2
        (hfg.mono fun ω hω => N37_3.good2_of_generated hω.2 (h ω))
    filter_upwards [hG] with a ha
    rw [PathMeasurable.path_eq_raw ha.1]
  have heq : (fun ω => (completedTrace (η ω) ⊤, h ω)) =ᵐ[P]
      (fun a : Stage × HField => (a.1.path, a.2)) ∘ (fun ω => (X ω, h ω)) := by
    filter_upwards [hζ] with ω hz
    exact (congrArg (fun c => (c, h ω)) (path_eq_completedTrace (a := X ω) hz)).symm
  refine ⟨(hgm.comp_aemeasurable hlaw.1).congr heq.symm, ?_⟩
  have e2 := AEMeasurable.map_map_of_aemeasurable hgm hlaw.1
  rw [hlaw.2] at e2
  exact (Measure.map_congr heq).trans e2.symm

end IGBlueprint.Lib.ExtWangWuLevel
