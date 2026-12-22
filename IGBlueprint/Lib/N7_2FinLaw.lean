import IGBlueprint.Lib.N7_2FinPath
import IGBlueprint.Lib.N6_1Law
import IGBlueprint.Lib.N6_3Zip
import IGBlueprint.Lib.N2_3Stage
import IGBlueprint.Lib.N5_2Ready
import IGBlueprint.Lib.StageMarkovW

/-!
# Node 7.2: the law of the state path of a stage law

* `stLaw`: the image of the stage law on the path space of states;
* `stLaw_eq`: it can be computed from any evolution;
* `exists_evo`: a legal word has an evolution for all times with that state law.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open InteractingSLE
open InteractingSLE.Sec2 (IsSLEPathUpTo)
open IGBlueprint.Lib.StageLaw
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N7_2Fin

open IGBlueprint

/-- The state path of a drive, read on `nL` left and `nR` right marks. -/
def stm (nL nR : ℕ) (a : Drive) (t : ℝ≥0) : ℝ × (Fin nL ⊕ Fin nR → ℝ) :=
  (a.W t, Sum.elim (fun i => a.V .left i t) (fun i => a.V .right i t))

theorem continuous_stm {nL nR : ℕ} {a : Drive}
    (h : Continuous a.W ∧ ∀ s i, Continuous (a.V s i)) : Continuous (stm nL nR a) := by
  refine h.1.prodMk (continuous_pi fun i => ?_)
  rcases i with i | i
  · exact h.2 .left i
  · exact h.2 .right i

/-- The state path as an element of the path space. -/
def toPS (nL nR : ℕ) (a : Drive) : PS (Fin nL ⊕ Fin nR) :=
  if h : Continuous a.W ∧ ∀ s i, Continuous (a.V s i) then PS.mk (stm nL nR a) (continuous_stm h)
  else PS.mk (fun _ => 0) continuous_const

theorem toPS_eq {nL nR : ℕ} {a : Drive} (h : Continuous a.W ∧ ∀ s i, Continuous (a.V s i)) :
    (toPS nL nR a).1 = stm nL nR a := by
  unfold toPS; rw [dite_eq_left h]; rfl

theorem measurable_drive : Measurable fun a : Drive => (a.W, a.V, a.life,
    decide (Continuous a.W ∧ ∀ s i, Continuous (a.V s i))) :=
  comap_measurable (m := inferInstance) fun a : Drive => (a.W, a.V, a.life,
    decide (Continuous a.W ∧ ∀ s i, Continuous (a.V s i)))

theorem measurableSet_cont :
    MeasurableSet {a : Drive | Continuous a.W ∧ ∀ s i, Continuous (a.V s i)} := by
  have h := (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_drive)))
    (measurableSet_singleton true)
  convert h using 1
  ext a
  simp

theorem measurable_toPS (nL nR : ℕ) : Measurable (toPS nL nR) := by
  refine measurable_comap_iff.2 (Measurable.of_eval fun t => ?_)
  show Measurable fun a => (toPS nL nR a).1 t
  have e : (fun a => (toPS nL nR a).1 t) = fun a =>
      if Continuous a.W ∧ ∀ s i, Continuous (a.V s i) then stm nL nR a t else 0 := funext fun a => by
    by_cases h : Continuous a.W ∧ ∀ s i, Continuous (a.V s i)
    · rw [toPS_eq h, ite_eq_left h]
    · rw [ite_eq_right h]; unfold toPS; rw [dite_eq_right h]; rfl
  rw [e]
  refine Measurable.ite measurableSet_cont ?_ measurable_const
  have hW : Measurable fun a : Drive => a.W t :=
    (measurable_pi_apply t).comp (measurable_fst.comp measurable_drive)
  have hV : ∀ s i, Measurable fun a : Drive => a.V s i t := fun s i =>
    (measurable_pi_apply t).comp ((measurable_pi_apply i).comp ((measurable_pi_apply s).comp
      (measurable_fst.comp (measurable_snd.comp measurable_drive))))
  refine hW.prodMk (Measurable.of_eval fun i => ?_)
  rcases i with i | i
  · exact hV .left i
  · exact hV .right i

/-- The law of the state path. -/
def stLaw (k : ℝ) (nL nR : ℕ) (w : Word) : Measure (PS (Fin nL ⊕ Fin nR)) :=
  (stageLaw k w).map fun a => toPS nL nR a.toDrive

theorem measurable_toDrive : Measurable Stage.toDrive :=
  measurable_fst.comp (comap_measurable (m := inferInstance) fun a : Stage =>
    (a.toDrive, a.η, decide (Continuous a.η)))

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {F : Filtration ℝ≥0 mΩ}
  {X : Ω → Drive} {B : ℝ≥0 → Ω → ℝ} {k : ℝ} {u : Word}

/-- The stage law of a word from any evolution, with its trace. -/
theorem stageLaw_eq (hk : 0 < k) (hu : u.ordered) (hX : Measurable X) (h : Evolves k u P F X B)
    (hf : ∀ᵐ ω ∂P, (X ω).frozen u) :
    ∃ Y : Ω → Stage, Measurable Y ∧ (∀ ω, (Y ω).toDrive = X ω) ∧ stageLaw k u = P.map Y ∧
      ∀ᵐ ω ∂P, (Y ω).generated := by
  obtain ⟨η, hηm, hηc, hgen⟩ := traceStep hk hu Ω mΩ P F X B hX h hf
  let Y : Ω → Stage := fun ω => { toDrive := X ω, η := η ω }
  have hYm : Measurable Y := by
    refine measurable_of_comap ?_
    simp only [Function.comp_def]
    refine hX.prodMk (hηm.prodMk ?_)
    convert measurable_const (a := true) using 1
    funext ω
    exact decide_eq_true (hηc ω)
  refine ⟨Y, hYm, fun _ => rfl, ?_, hgen⟩
  refine N2_3.isStageLaw_unique hk hu (Classical.epsilon_spec (exists_isStageLaw hk hu)) ?_
  refine ⟨⟨Ω, mΩ, P⟩, Y, ⟨hYm, ⟨F, B, h⟩, ?_⟩, hYm.aemeasurable, rfl⟩
  filter_upwards [hf, hgen] with ω h1 h2 using ⟨h1, h2⟩

theorem stLaw_eq (hk : 0 < k) (hu : u.ordered) (hX : Measurable X) (h : Evolves k u P F X B)
    (hf : ∀ᵐ ω ∂P, (X ω).frozen u) (nL nR : ℕ) :
    stLaw k nL nR u = P.map fun ω => toPS nL nR (X ω) := by
  obtain ⟨Y, hYm, hYX, hl, -⟩ := stageLaw_eq hk hu hX h hf
  rw [stLaw, hl, Measure.map_map (g := fun a : Stage => toPS nL nR a.toDrive)
    ((measurable_toPS nL nR).comp (measurable_toDrive)) hYm]
  congr 1
  funext ω
  simp only [Function.comp, hYX]

section Evo

variable {nL nR : ℕ} {xL ρL : Fin nL → ℝ} {xR ρR : Fin nR → ℝ}
  {W : ℝ≥0 → Ω → ℝ} {VL : Fin nL → ℝ≥0 → Ω → ℝ} {VR : Fin nR → ℝ≥0 → Ω → ℝ}

/-- The state path of an evolution. -/
def Evo.S (E : Evo k xL ρL xR ρR P F W VL VR B) (ω : Ω) : PS (Fin nL ⊕ Fin nR) :=
  ⟨fun t => sta W VL VR t ω, E.sta_cont ω⟩

theorem Evo.measurable_S (E : Evo k xL ρL xR ρR P F W VL VR B) : Measurable E.S :=
  measurable_comap_iff.2 (Measurable.of_eval fun t => (E.sta_meas t).mono (F.le t) le_rfl)

end Evo

/-- **A legal word has an evolution for all times, with the state law of its stage law.** -/
theorem exists_evo (hk : 0 < k) (hu : u.legal) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (F : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ)
      (VL : Fin u.left.length → ℝ≥0 → Ω → ℝ) (VR : Fin u.right.length → ℝ≥0 → Ω → ℝ)
      (B : ℝ≥0 → Ω → ℝ) (E : Evo k u.xL u.ρL u.xR u.ρR P F W VL VR B),
      stLaw k u.left.length u.right.length u = P.map E.S := by
  have huo := hu.1
  obtain ⟨Ω, mΩ, P, hP, 𝓕0, W0, VL0, VR0, B0, ζ0, hE0⟩ :=
    exists_isIntegratedSLEEvolution hk u.xL u.xR u.ρL u.ρR huo
  obtain ⟨𝓖, h𝓖, W, VL, VR, B, ζ, hE, -, -, -, hBc, -, -, -, -, hnull, -⟩ :=
    Sec2.Assembly3.exists_good_modification (N5_2.ready_of_legal hu).2 hE0
  obtain ⟨hEv, hfrz⟩ := evolves_driveOf hk hE
  set X := driveOf u W VL VR ζ with hXdef
  set 𝓗 := usualAugmentation 𝓖 P with h𝓗
  have hXm : Measurable X := measurable_driveOf hE.2.1 hE.2.2.1 hE.2.2.2.1
  obtain ⟨Y, hYm, hYX, hlaw, -⟩ := stageLaw_eq hk huo hXm hEv hfrz
  have hlife : ∀ᵐ ω ∂P, (X ω).life = ⊤ := by
    have h := N6_3.ae_life_legal hk hu
    rw [hlaw] at h
    filter_upwards [ae_of_ae_map hYm.aemeasurable h] with ω hω
    rw [← hYX]; exact hω
  have hgood : ∀ᵐ ω ∂P, IsIntegratedSLEPath k u.xL u.xR u.ρL u.ρR (X ω).W ((X ω).left u)
      ((X ω).right u) (B · ω) (X ω).life ∧ (X ω).life = ⊤ := hEv.2.2.2.2.2.and hlife
  obtain ⟨N, hNsub, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hgood)
  have hG : ∀ ω, ω ∉ N → IsIntegratedSLEPath k u.xL u.xR u.ρL u.ρR (X ω).W ((X ω).left u)
      ((X ω).right u) (B · ω) (X ω).life ∧ (X ω).life = ⊤ := fun ω hω => by
    by_contra hc; exact hω (hNsub hc)
  have hN𝓗 : ∀ t, MeasurableSet[𝓗 t] N := fun t =>
    Ito.measurableSet_usualAugmentation_of_null hNm hN0 t
  have hNae : ∀ᵐ ω ∂P, ω ∉ N := measure_eq_zero_iff_ae_notMem.1 hN0
  have hmod : ∀ (Z : ℝ≥0 → Ω → ℝ) (c : ℝ), AdaptedBefore 𝓗 (Drive.life ∘ X) Z → ∀ t,
      Measurable[𝓗 t] fun ω => if ω ∈ N then c else Z t ω := fun Z c hZ t A hA => by
    have e : (fun ω => if ω ∈ N then c else Z t ω) ⁻¹' A = (N ∩ {_ω | c ∈ A}) ∪
        (Nᶜ ∩ {ω | (t : ℝ≥0∞) < (Drive.life ∘ X) ω ∧ Z t ω ∈ A}) := by
      ext ω
      by_cases hω : ω ∈ N
      · simp [hω]
      · have hl : (Drive.life ∘ X) ω = ⊤ := (hG ω hω).2
        simp only [mem_preimage, hω, ite_false, mem_union, mem_inter_iff, false_and, mem_compl_iff,
          not_false_eq_true, true_and, mem_ofPred_eq, hl, ENNReal.coe_lt_top, false_or]
    rw [e]
    exact ((hN𝓗 t).inter (MeasurableSet.const _)).union ((hN𝓗 t).compl.inter (hZ t A hA))
  have hcont : ∀ ω, Continuous (X ω).W ∧ ∀ s i, Continuous ((X ω).V s i) := fun ω =>
    continuous_driveOf ω
  have hite : ∀ (c : ℝ) (f : Ω → ℝ≥0 → ℝ), (∀ ω, Continuous (f ω)) → ∀ ω,
      Continuous fun t => if ω ∈ N then c else f ω t := fun c f hf ω => by
    by_cases hω : ω ∈ N
    · simp only [hω, ite_true]; exact continuous_const
    · simp only [hω, ite_false]; exact hf ω
  have E : Evo k u.xL u.ρL u.xR u.ρR P 𝓗 (fun t ω => if ω ∈ N then 0 else (X ω).W t)
      (fun i t ω => if ω ∈ N then u.xL i else (X ω).left u i t)
      (fun i t ω => if ω ∈ N then u.xR i else (X ω).right u i t) B := by
    refine ⟨Ito.isRightContinuous_usualAugmentation _ _, hP, hEv.2.1, hBc, hmod _ _ hEv.2.2.1,
      fun i => hmod _ _ (hEv.2.2.2.1 i), fun i => hmod _ _ (hEv.2.2.2.2.1 i),
      hite _ _ fun ω => (hcont ω).1, fun i => hite _ _ fun ω => (hcont ω).2 _ _,
      fun i => hite _ _ fun ω => (hcont ω).2 _ _, fun ω => ?_, fun i ω => ?_, fun i ω => ?_, ?_⟩
    · by_cases hω : ω ∈ N
      · simp [hω]
      · simp only [hω, ite_false]; exact (hG ω hω).1.1
    · by_cases hω : ω ∈ N
      · simp [hω]
      · simp only [hω, ite_false]; exact (hG ω hω).1.2.1 i
    · by_cases hω : ω ∈ N
      · simp [hω]
      · simp only [hω, ite_false]; exact (hG ω hω).1.2.2.1 i
    · filter_upwards [hNae] with ω hω
      simp only [hω, ite_false]
      obtain ⟨h1, h2⟩ := hG ω hω
      rw [h2] at h1
      exact h1.isSLEPathUpTo le_rfl
  refine ⟨Ω, mΩ, P, 𝓗, _, _, _, B, E, ?_⟩
  rw [stLaw_eq hk huo hXm hEv hfrz]
  refine Measure.map_congr ?_
  filter_upwards [hNae] with ω hω
  refine Subtype.ext (funext fun t => ?_)
  rw [toPS_eq (hcont ω)]
  refine Prod.ext ?_ (funext fun i => ?_)
  · simp only [stm, Evo.S, sta, st, hω, ite_false]
  · rcases i with i | i <;> simp only [stm, Evo.S, sta, st, hω, ite_false, Sum.elim_inl, Sum.elim_inr,
      Drive.left, Drive.right]

end IGBlueprint.Lib.N7_2Fin
