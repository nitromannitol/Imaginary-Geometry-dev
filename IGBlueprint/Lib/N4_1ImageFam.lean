import IGBlueprint.Lib.N4_1ImageBpath
import IGBlueprint.Lib.N4_1ImageStop
import IGBlueprint.Lib.N6_1Seed
import InteractingSLE.Spec.Sec7.SideHeightGeom

/-!
# Node 4.1, the law of the image: the family of samples

* `Fam`: the samples of `A` and their images, regular on an event `E` of full measure and trivial
  off it, with all the adapted readings up to the end;
* `exists_fam`: a good evolution with an adapted image family gives such a family, equal to the
  given one on `E`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N4_1Image
open IGBlueprint IGBlueprint.Lib.N4_1 IGBlueprint.Lib.N4_1Parts IGBlueprint.Lib.N6_1
open InteractingSLE InteractingSLE.Sec2 InteractingSLE.MartChar InteractingSLE.MartChar.RealFlow

/-- The trivial sample. -/
structure Triv (a b : Stage) (S : ℝ≥0) (s : ℝ≥0 → ℝ≥0) (f : ℝ≥0 → ℂ → ℂ) : Prop where
  aW : a.W = fun _ => 0
  bW : b.W = fun _ => 0
  S0 : S = 0
  s0 : s = fun _ => 0
  f0 : f = fun _ z => z

/-- **The family of samples**: regular on `E`, trivial off `E`, adapted to `𝓗`. -/
structure Fam (q : ℝ) (N : Nest) (A B : Launch) (l r K : ℝ) {Ω : Type} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) (𝓗 : Filtration ℝ≥0 mΩ) (X Y : Ω → Stage) (σ : Ω → ℝ≥0) (s : Ω → ℝ≥0 → ℝ≥0)
    (f : Ω → ℝ≥0 → ℂ → ℂ) (β : ℝ≥0 → Ω → ℝ) (E : Set Ω) : Prop where
  prob : IsProbabilityMeasure P
  rc : 𝓗.IsRightContinuous
  null : ∀ D, MeasurableSet D → P D = 0 → MeasurableSet[𝓗 0] D
  stop : IsStoppingTime 𝓗 fun ω => (σ ω : WithTop ℝ≥0)
  bm : IsFilteredBrownianReal 𝓗 β P
  bc : ∀ ω, Continuous (β · ω)
  bz : ∀ ω ∉ E, ∀ t, β t ω = 0
  E0 : MeasurableSet[𝓗 0] E
  Ep : P Eᶜ = 0
  smp : ∀ ω ∈ E, Smp q N A B l r K (X ω) (Y ω) (σ ω) (s ω) (f ω) (β · ω)
  pos : ∀ ω ∈ E, 0 < σ ω
  triv : ∀ ω ∉ E, Triv (X ω) (Y ω) (σ ω) (s ω) (f ω)
  mA : ∀ t, Measurable[𝓗 t] fun ω => (X ω).W (min t (σ ω))
  mB : ∀ t, Measurable[𝓗 t] fun ω => (Y ω).W (s ω (min t (σ ω)))
  ms : ∀ t, Measurable[𝓗 t] fun ω => s ω (min t (σ ω))
  mD : ∀ t, Measurable[𝓗 t] fun ω => (deriv (f ω (min t (σ ω))) ((X ω).W (min t (σ ω)))).re
  mH : ∀ t, Measurable[𝓗 t] fun ω =>
    (deriv (deriv (f ω (min t (σ ω)))) ((X ω).W (min t (σ ω)))).re

/-- The empty stage. -/
def stageZ : Stage := ⟨⟨fun _ => 0, fun _ _ _ => 0, 0⟩, fun _ => 0⟩

/-- A defect that vanishes before a positive time vanishes at that time. -/
theorem defect_closed {g : ℝ → ℝ} (hg : Continuous g) {S : ℝ≥0} (hS : 0 < S)
    (h : ∀ u < S, forceDefect (fun t : ℝ≥0 => g t) (fun t : ℝ≥0 => rightImg g 0 t) u = 0) :
    ∀ u ≤ S, forceDefect (fun t : ℝ≥0 => g t) (fun t : ℝ≥0 => rightImg g 0 t) u = 0 := by
  intro u hu
  rcases hu.lt_or_eq with hlt | rfl
  · exact h u hlt
  · exact Assembly.eq_of_eqOn_Iio (g := fun _ => (0 : ℝ)) hS
      (isForcePath_rightImg hg 0).continuous_forceDefect.continuousOn continuousOn_const h

open Classical in
theorem measurable_onE {Ω α : Type} [MeasurableSpace α] {m : MeasurableSpace Ω} {E : Set Ω}
    (hE : MeasurableSet[m] E) {g : Ω → α} (hg : Measurable[m] g) (c : α) :
    Measurable[m] fun ω => if ω ∈ E then g ω else c := Measurable.ite hE hg measurable_const

variable {q : ℝ} {N : Nest} {A B : Launch} {l r K : ℝ}
  {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 mΩ} {X : Ω → Stage}
  {β : ℝ≥0 → Ω → ℝ} {σ : Ω → ℝ≥0} {Y : Ω → Stage} {s : Ω → ℝ≥0 → ℝ≥0} {f : Ω → ℝ≥0 → ℂ → ℂ}

/-- **Almost every sample is regular.** -/
theorem ae_smp (hq : 0 < q) (hN : N.valid) (hA : A.valid N) (hB : B.valid N)
    (hAB : A.matchesOn N q B) (hlr : Outside N l r) (hX : Good q A.word P F X β)
    (hF : ImageFamily N A B l r K P F X σ Y s f) :
    ∀ᵐ ω ∂P, 0 < σ ω ∧ Smp q N A B l r K (X ω) (Y ω) (σ ω) (s ω) (f ω) (β · ω) := by
  have := hX.evol.1
  obtain ⟨T, -, hT0, hTσ⟩ := exists_inner_stop hq hN hA hX hF.at_stop
  filter_upwards [hTσ, hX.reg, hF.chart, hF.image, hX.evol.2.2.2.2.2,
    ae_seedR hq hA.1.1 hX.evol.2, ae_seedL hq hA.1.1 hX.evol.2]
    with ω hT hreg hch him hp hsR hsL
  have hσ : 0 < σ ω := (hT0 ω).trans hT
  have hgc : Continuous (X ω).toDrive.realDriver := hreg.1.1.comp continuous_real_toNNReal
  have hlt : ∀ u < σ ω, (u : ℝ≥0∞) < (X ω).life := fun u hu =>
    lt_of_lt_of_le (by exact_mod_cast hu) hch.life
  have hs0 : 0 < s ω (σ ω) := by
    rw [← hch.zero]
    exact hch.mono (mem_Iic.2 bot_le) (mem_Iic.2 le_rfl) hσ
  obtain ⟨hAl, hAr⟩ := wall_signs hN hA hlr
  obtain ⟨hBl, hBr⟩ := wall_signs hN hB hlr
  exact ⟨hσ,
    { two :=
        { hN := hN
          hA := hA
          hB := hB
          out := hlr
          setup :=
            { chart := hch
              cw := hreg.1.1
              w0 := hp.1
              cW := him.2.1
              W0 := Sec7.SideHeight.w_zero_of_isGeneratingTrace him.2.2.1 (by rw [him.1]; exact_mod_cast hs0)
              Al := hAl
              Ar := hAr
              Bl := hBl
              Br := hBr } }
      hq := hq
      hAB := hAB
      path := hp
      dfR := defect_closed hgc hσ fun u hu =>
        hsR _ hgc (fun t _ => N6_1.realDriver_coe _ t) u (hlt u hu)
      dfL := defect_closed hgc.neg hσ fun u hu =>
        hsL _ hgc (fun t _ => N6_1.realDriver_coe _ t) u (hlt u hu) }⟩

open Classical in
/-- **A good evolution with an adapted image family gives a family of samples.** -/
theorem exists_fam (hq : 0 < q) (hN : N.valid) (hA : A.valid N) (hB : B.valid N)
    (hAB : A.matchesOn N q B) (hlr : Outside N l r) (hX : Good q A.word P F X β)
    (hF : ImageFamily N A B l r K P F X σ Y s f) :
    ∃ (X' Y' : Ω → Stage) (σ' : Ω → ℝ≥0) (s' : Ω → ℝ≥0 → ℝ≥0) (f' : Ω → ℝ≥0 → ℂ → ℂ)
      (β' : ℝ≥0 → Ω → ℝ) (E : Set Ω),
      Fam q N A B l r K P (usualAugmentation F P) X' Y' σ' s' f' β' E ∧
      ∀ ω ∈ E, X' ω = X ω ∧ Y' ω = Y ω ∧ σ' ω = σ ω ∧ s' ω = s ω ∧ f' ω = f ω := by
  have hprob := hX.evol.1
  set 𝓗 := usualAugmentation F P with h𝓗
  have hbm : IsFilteredBrownianReal 𝓗 β P := Ito.isFilteredBrownianReal_usualAugmentation hX.evol.2.1
  have hae : ∀ᵐ ω ∂P, ((X ω).toDrive.frozen A.word ∧ Continuous (β · ω)) ∧ 0 < σ ω ∧
      Smp q N A B l r K (X ω) (Y ω) (σ ω) (s ω) (f ω) (β · ω) := by
    filter_upwards [ae_smp hq hN hA hB hAB hlr hX hF, hX.reg, hbm.1.cont] with ω h1 h2 h3
    exact ⟨⟨h2.1, h3⟩, h1⟩
  obtain ⟨E, hEm, hEp, hEg⟩ : ∃ E : Set Ω, MeasurableSet E ∧ P Eᶜ = 0 ∧
      ∀ ω ∈ E, ((X ω).toDrive.frozen A.word ∧ Continuous (β · ω)) ∧ 0 < σ ω ∧
        Smp q N A B l r K (X ω) (Y ω) (σ ω) (s ω) (f ω) (β · ω) := by
    obtain ⟨M, hM, hMm, hM0⟩ := exists_measurable_superset_of_null (ae_iff.1 hae)
    refine ⟨Mᶜ, hMm.compl, by rwa [compl_compl], fun ω hω => ?_⟩
    by_contra hn; exact hω (hM hn)
  have hnull : ∀ D, MeasurableSet D → P D = 0 → MeasurableSet[𝓗 0] D := fun D h1 h2 =>
    Ito.measurableSet_usualAugmentation_of_null h1 h2 0
  have hE0 : MeasurableSet[𝓗 0] E := by
    have := hnull _ hEm.compl hEp
    simpa using this.compl
  have hEt : ∀ t, MeasurableSet[𝓗 t] E := fun t => 𝓗.mono (zero_le (a := t)) _ hE0
  -- the closed driver of `A`
  have hWcl : ∀ t, Measurable[𝓗 t] (E.indicator fun ω => (X ω).W t) := fun t =>
    N4_1Adapt.measurable_closed (F := 𝓗) (W := fun t ω => (X ω).W t) (ζ := fun ω => (X ω).life)
      (Ito.adaptedBefore_mono (Ito.le_usualAugmentation F P) hX.evol.2.2.1) hE0
      (fun ω hω => (hEg ω hω).1.1.1) (fun ω hω => (hEg ω hω).2.2.path.1)
      (fun ω hω t ht => ((hEg ω hω).1.1.2.2.2 t ht).1) t
  have hσst : IsStoppingTime 𝓗 fun ω => (σ ω : WithTop ℝ≥0) := hF.stop
  have hβ' := Ito.isFilteredBrownianReal_modify hbm hEm hEp fun ω hω => (hEg ω hω).1.2
  rw [h𝓗, Ito.nullAugmented_usualAugmentation, ← h𝓗] at hβ'
  refine ⟨fun ω => if ω ∈ E then X ω else stageZ, fun ω => if ω ∈ E then Y ω else stageZ,
    fun ω => if ω ∈ E then σ ω else 0, fun ω => if ω ∈ E then s ω else fun _ => 0,
    fun ω => if ω ∈ E then f ω else fun _ z => z, fun t ω => if ω ∈ E then β t ω else 0, E,
    { prob := hprob
      rc := Ito.isRightContinuous_usualAugmentation F P
      null := hnull
      stop := ?_
      bm := hβ'.1
      bc := hβ'.2
      bz := fun ω hω t => by simp only [hω, ↓reduceIte]
      E0 := hE0
      Ep := hEp
      smp := fun ω hω => ?_
      pos := fun ω hω => ?_
      triv := fun ω hω => ?_
      mA := fun t => ?_
      mB := fun t => ?_
      ms := fun t => ?_
      mD := fun t => ?_
      mH := fun t => ?_ }, fun ω hω => ?_⟩
  · intro t
    have e : {ω | (((if ω ∈ E then σ ω else 0 : ℝ≥0)) : WithTop ℝ≥0) ≤ t} =
        Eᶜ ∪ (E ∩ {ω | (σ ω : WithTop ℝ≥0) ≤ t}) := by
      ext ω
      by_cases hω : ω ∈ E
      · simp [hω]
      · simp only [hω, ↓reduceIte, mem_ofPred_eq, mem_union, mem_compl_iff, not_false_eq_true,
          true_or, iff_true]
        exact bot_le
    show MeasurableSet[𝓗 t] {ω | (((if ω ∈ E then σ ω else 0 : ℝ≥0)) : WithTop ℝ≥0) ≤ t}
    rw [e]
    exact (hEt t).compl.union ((hEt t).inter (hσst t))
  · simp only [hω, ↓reduceIte]; exact (hEg ω hω).2.2
  · simp only [hω, ↓reduceIte]; exact (hEg ω hω).2.1
  · simp only [hω, ↓reduceIte]
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · have h := Ito.measurable_stopped_of_agree (X := fun t ω => (X ω).W t) hσst hWcl hE0 (0 : ℝ)
      (fun ω hω u _ => indicator_of_mem hω _) (fun ω hω => (hEg ω hω).1.1.1.continuousOn) t
    convert h using 1
    funext ω
    by_cases hω : ω ∈ E <;> simp only [hω, ↓reduceIte] <;> rfl
  · have h := measurable_onE (hEt t) (hF.driver_meas t) (0 : ℝ)
    convert h using 1
    funext ω
    by_cases hω : ω ∈ E <;> simp only [hω, ↓reduceIte] <;> rfl
  · have h := measurable_onE (hEt t) (hF.clock_meas t) (0 : ℝ≥0)
    convert h using 1
    funext ω
    by_cases hω : ω ∈ E <;> simp only [hω, ↓reduceIte]
  · have h := measurable_onE (hEt t) (hF.first_meas t) (1 : ℝ)
    convert h using 1
    funext ω
    by_cases hω : ω ∈ E <;> simp only [hω, ↓reduceIte]
    rw [show (fun z : ℂ => z) = id from rfl, deriv_id, Complex.one_re]
  · have h := measurable_onE (hEt t) (hF.second_meas t) (0 : ℝ)
    convert h using 1
    funext ω
    by_cases hω : ω ∈ E <;> simp only [hω, ↓reduceIte]
    · rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
    · have e : deriv (fun z : ℂ => z) = fun _ => 1 := by
        funext z; exact deriv_id z
      rw [e, deriv_const, Complex.zero_re]
  · simp only [hω, ↓reduceIte, and_self]

end IGBlueprint.Lib.N4_1Image
