import IGBlueprint.Bichords

/-!
# Node 14.4: two ordered paths are a bichord

IG.tex 6947-6952 for `n = 2`. Through the measurable equivalence `Fin 2 → Curve ≃ Curve × Curve`
(`e = MeasurableEquiv.finTwoArrow`), an ordered law of two paths is a bichord law
(`orderedLaw_two_iff`), in charts too (`orderedIn_two_iff`). Erasing one path keeps exactly the
other one (`eraseAt_zero`, `eraseAt_one`), and the resampling law of a path reads only its
neighbour (`resample_zero`, `resample_one`). So the existence and uniqueness of 14.1 give those of
the ordered family of two paths (`two_of`).

* `given_comp_iff`: a conditional law given an injective reading of `F` is one given `F`.
* `given_map_equiv`: conditional laws move along a measurable equivalence of the sample space.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace IGBlueprint.Lib.N14_4

open IGBlueprint

/-! ### Conditional laws -/

section Given

variable {Ω Ω' X X' Y : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace X]
  [MeasurableSpace X'] [MeasurableSpace Y]

/-- A conditional law given an injective reading `g ∘ F` of `F` is one given `F`. -/
theorem given_comp_iff {P : Measure Ω} {F : Ω → X} {G : Ω → Y} {K : X → Measure Y}
    {g : X → X'} {h : X' → X} (hg : Measurable g) (hh : Measurable h) (hhg : ∀ x, h (g x) = x) :
    Given P (g ∘ F) G (K ∘ h) ↔ Given P F G K := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    have hFe : F = h ∘ (g ∘ F) := funext fun ω => (hhg (F ω)).symm
    have hFm : AEMeasurable F P := by rw [hFe]; exact hh.comp_aemeasurable h1
    have hmap : P.map (g ∘ F) = (P.map F).map g :=
      (AEMeasurable.map_map_of_aemeasurable hg.aemeasurable hFm).symm
    refine ⟨hFm, h2, ?_, ?_, fun A B hA hB => ?_⟩
    · have hK : K = (K ∘ h) ∘ g := funext fun x => by simp [hhg]
      rw [hK]
      rw [hmap] at h3
      exact h3.comp_aemeasurable hg.aemeasurable
    · rw [hmap] at h4
      filter_upwards [ae_of_ae_map hg.aemeasurable h4] with x hx
      simpa [hhg] using hx
    · have e1 : {ω | (g ∘ F) ω ∈ h ⁻¹' A ∧ G ω ∈ B} = {ω | F ω ∈ A ∧ G ω ∈ B} := by
        ext ω
        simp [hhg]
      have e2 : (g ∘ F) ⁻¹' (h ⁻¹' A) = F ⁻¹' A := by
        ext ω
        simp [hhg]
      have := h5 (h ⁻¹' A) B (hh hA) hB
      rw [e1, e2] at this
      simpa [hhg] using this
  · rintro ⟨h1, h2, h3, h4, h5⟩
    have hgF : AEMeasurable (g ∘ F) P := hg.comp_aemeasurable h1
    have hmap : (P.map (g ∘ F)).map h = P.map F := by
      rw [AEMeasurable.map_map_of_aemeasurable hh.aemeasurable hgF]
      congr 1
      funext ω
      simp [hhg]
    refine ⟨hgF, h2, ?_, ?_, fun A B hA hB => ?_⟩
    · rw [← hmap] at h3
      exact h3.comp_aemeasurable hh.aemeasurable
    · rw [← hmap] at h4
      exact ae_of_ae_map hh.aemeasurable h4
    · have := h5 (g ⁻¹' A) B (hg hA) hB
      simp only [Function.comp_apply, hhg]
      exact this

/-- Conditional laws move along a measurable equivalence of the sample space. -/
theorem given_map_equiv (e : Ω ≃ᵐ Ω') {P : Measure Ω} {F : Ω' → X} {G : Ω' → Y}
    {K : X → Measure Y} :
    Given (P.map e) F G K ↔ Given P (F ∘ e) (G ∘ e) K := by
  have hm : ∀ _ : AEMeasurable F (P.map e), (P.map e).map F = P.map (F ∘ e) := fun hF =>
    AEMeasurable.map_map_of_aemeasurable hF e.measurable.aemeasurable
  have hset : ∀ (A : Set X) (B : Set Y), (P.map e) {x | F x ∈ A ∧ G x ∈ B} =
      P {ω | (F ∘ e) ω ∈ A ∧ (G ∘ e) ω ∈ B} := fun A B => e.map_apply _
  have hint : ∀ (A : Set X) (B : Set Y), ∫⁻ x in F ⁻¹' A, K (F x) B ∂(P.map e) =
      ∫⁻ ω in (F ∘ e) ⁻¹' A, K ((F ∘ e) ω) B ∂P := fun A B => by
    rw [MeasurableEquiv.restrict_map, lintegral_map_equiv]
    rfl
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨(aemeasurable_map_equiv_iff e).1 h1, (aemeasurable_map_equiv_iff e).1 h2,
      by rwa [← hm h1], by rwa [← hm h1], fun A B hA hB => ?_⟩
    rw [← hset, ← hint]
    exact h5 A B hA hB
  · rintro ⟨h1, h2, h3, h4, h5⟩
    have h1' : AEMeasurable F (P.map e) := (aemeasurable_map_equiv_iff e).2 h1
    refine ⟨h1', (aemeasurable_map_equiv_iff e).2 h2, by rwa [hm h1'], by rwa [hm h1'],
      fun A B hA hB => ?_⟩
    rw [hset, hint]
    exact h5 A B hA hB

end Given

/-! ### Two paths -/

/-- The pair of a two-path family. -/
abbrev e2 : (Fin 2 → Curve) ≃ᵐ Curve × Curve := MeasurableEquiv.finTwoArrow

theorem e2_apply (a : Fin 2 → Curve) : e2 a = (a 0, a 1) := rfl

/-- The family with the erased first path. -/
def g0 (y : Curve) : Fin 2 → Curve := e2.symm (Curve.const (pt 0), y)

/-- The family with the erased last path. -/
def g1 (x : Curve) : Fin 2 → Curve := e2.symm (x, Curve.const (pt 0))

theorem measurable_g0 : Measurable g0 :=
  e2.symm.measurable.comp (measurable_const.prodMk measurable_id)

theorem measurable_g1 : Measurable g1 :=
  e2.symm.measurable.comp (measurable_id.prodMk measurable_const)

theorem g0_one (y : Curve) : g0 y 1 = y := by simp [g0]

theorem g1_zero (x : Curve) : g1 x 0 = x := by simp [g1]

theorem eraseAt_zero : eraseAt (0 : Fin 2) = fun a => g0 (a 1) := by
  funext a i
  fin_cases i <;> simp [eraseAt, g0]

theorem eraseAt_one : eraseAt (1 : Fin 2) = fun a => g1 (a 0) := by
  funext a i
  fin_cases i <;> simp [eraseAt, g1]

/-- The first path is resampled between the left shore and the second path. -/
def K0 (k : ℝ) (w : Word) (y : Curve) : Measure Curve :=
  shoreLaw k w (alongRay .left) y true false

/-- The second path is resampled between the first path and the right shore. -/
def K1 (k : ℝ) (w : Word) (x : Curve) : Measure Curve :=
  shoreLaw k w x (alongRay .right) false true

theorem resample_zero (k : ℝ) (w : Word) : resample k w (0 : Fin 2) = fun a => K0 k w (a 1) := by
  funext a
  rfl

theorem resample_one (k : ℝ) (w : Word) : resample k w (1 : Fin 2) = fun a => K1 k w (a 0) := by
  funext a
  rfl

theorem given_zero_iff (k : ℝ) (w : Word) (ν : Measure (Fin 2 → Curve)) :
    Given ν (eraseAt 0) (fun a => a 0) (resample k w 0) ↔
      Given (ν.map e2) Prod.snd Prod.fst (K0 k w) := by
  rw [given_map_equiv, eraseAt_zero, resample_zero]
  exact given_comp_iff (F := fun a : Fin 2 → Curve => a 1) (K := K0 k w) measurable_g0
    (measurable_pi_apply 1) g0_one

theorem given_one_iff (k : ℝ) (w : Word) (ν : Measure (Fin 2 → Curve)) :
    Given ν (eraseAt 1) (fun a => a 1) (resample k w 1) ↔
      Given (ν.map e2) Prod.fst Prod.snd (K1 k w) := by
  rw [given_map_equiv, eraseAt_one, resample_one]
  exact given_comp_iff (F := fun a : Fin 2 → Curve => a 0) (K := K1 k w) measurable_g1
    (measurable_pi_apply 0) g1_zero

theorem ordered_two_iff (a : Fin 2 → Curve) :
    (∀ i j : Fin 2, i < j → OrderedPair (a i) (a j)) ↔ OrderedPair (a 0) (a 1) := by
  constructor
  · intro h
    exact h 0 1 (by decide)
  · intro h i j hij
    fin_cases i <;> fin_cases j
    · exact absurd hij (by decide)
    · exact h
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)

theorem isProb_iff (ν : Measure (Fin 2 → Curve)) :
    IsProbabilityMeasure ν ↔ IsProbabilityMeasure (ν.map e2) :=
  (Measure.isProbabilityMeasure_map_iff e2.measurable.aemeasurable).symm

theorem ae_e2 (ν : Measure (Fin 2 → Curve)) (p : Curve × Curve → Prop) :
    (∀ᵐ z ∂ν.map e2, p z) ↔ ∀ᵐ a ∂ν, p (e2 a) := by
  rw [ae_iff, ae_iff, e2.map_apply]
  rfl

/-- **An ordered law of two paths is a bichord law.** -/
theorem orderedLaw_two_iff (k : ℝ) (w : Word) (ν : Measure (Fin 2 → Curve)) :
    OrderedLaw k w ν ↔ Bichord k w (ν.map e2) := by
  unfold OrderedLaw Bichord
  rw [isProb_iff, Fin.forall_fin_two, given_zero_iff, given_one_iff,
    ae_e2 ν (fun z => OrderedPair z.1 z.2)]
  have hae : (∀ᵐ a ∂ν, ∀ i j : Fin 2, i < j → OrderedPair (a i) (a j)) ↔
      ∀ᵐ a ∂ν, OrderedPair (e2 a).1 (e2 a).2 := by
    constructor
    · intro h
      filter_upwards [h] with a ha
      exact (ordered_two_iff a).1 ha
    · intro h
      filter_upwards [h] with a ha
      exact (ordered_two_iff a).2 ha
  rw [hae]
  exact Iff.rfl

/-- The chart reading of a family. -/
def mapF (f : SphereMap) (a : Fin 2 → Curve) : Fin 2 → Curve := fun i => (a i).map f

/-- The chart reading of a pair. -/
def mapP (f : SphereMap) (xy : Curve × Curve) : Curve × Curve := (xy.1.map f, xy.2.map f)

theorem mapP_e2 (f : SphereMap) : mapP f ∘ e2 = e2 ∘ mapF f := rfl

theorem hasLawOn_iff (f : SphereMap) (ν μ : Measure (Fin 2 → Curve)) :
    HasLawOn ν (mapF f) μ ↔ HasLawOn (ν.map e2) (mapP f) (μ.map e2) := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨(aemeasurable_map_equiv_iff e2).2 ?_, ?_⟩
    · rw [mapP_e2]
      exact e2.measurable.comp_aemeasurable h1
    · have ha : AEMeasurable (mapP f) (ν.map e2) := by
        refine (aemeasurable_map_equiv_iff e2).2 ?_
        rw [mapP_e2]
        exact e2.measurable.comp_aemeasurable h1
      rw [AEMeasurable.map_map_of_aemeasurable ha e2.measurable.aemeasurable, mapP_e2, ← h2,
        AEMeasurable.map_map_of_aemeasurable e2.measurable.aemeasurable h1]
  · rintro ⟨h1, h2⟩
    have h1' : AEMeasurable (e2 ∘ mapF f) ν := by
      rw [← mapP_e2]
      exact (aemeasurable_map_equiv_iff e2).1 h1
    have hF : AEMeasurable (mapF f) ν := by
      have he : mapF f = e2.symm ∘ (e2 ∘ mapF f) := funext fun a => (e2.symm_apply_apply _).symm
      rw [he]
      exact e2.symm.measurable.comp_aemeasurable h1'
    refine ⟨hF, ?_⟩
    have h3 : (ν.map (mapF f)).map e2 = μ.map e2 := by
      rw [AEMeasurable.map_map_of_aemeasurable e2.measurable.aemeasurable hF, ← mapP_e2, ← h2,
        AEMeasurable.map_map_of_aemeasurable h1 e2.measurable.aemeasurable]
    have h4 := congrArg (fun m : Measure (Curve × Curve) => m.map e2.symm) h3
    simp only [MeasurableEquiv.map_symm_map] at h4
    exact h4

/-- **An ordered law of two paths in a chart is a bichord law in that chart.** -/
theorem orderedIn_two_iff (f : SphereMap) (k : ℝ) (w : Word) (μ : Measure (Fin 2 → Curve)) :
    OrderedIn f k w μ ↔ BichordIn f k w (μ.map e2) := by
  constructor
  · rintro ⟨ν, hν, hl⟩
    exact ⟨ν.map e2, (orderedLaw_two_iff k w ν).1 hν, (hasLawOn_iff f ν μ).1 hl⟩
  · rintro ⟨ν', hν', hl⟩
    refine ⟨ν'.map e2.symm, ?_, ?_⟩
    · rw [orderedLaw_two_iff, MeasurableEquiv.map_map_symm]
      exact hν'
    · refine (hasLawOn_iff f _ μ).2 ?_
      rw [MeasurableEquiv.map_map_symm]
      exact hl

/-- **Node 14.4 for two paths**: existence and uniqueness from those of 14.1. -/
theorem two_of {f : SphereMap} {k : ℝ} {w : Word} (h : ∃! μ, BichordIn f k w μ) :
    ∃! μ : Measure (Fin 2 → Curve), OrderedIn f k w μ := by
  obtain ⟨μ', hμ', huniq⟩ := h
  refine ⟨μ'.map e2.symm, ?_, fun μ hμ => ?_⟩
  · show OrderedIn f k w (μ'.map e2.symm)
    rw [orderedIn_two_iff, MeasurableEquiv.map_map_symm]
    exact hμ'
  · have h1 := huniq _ ((orderedIn_two_iff f k w μ).1 hμ)
    rw [← h1, MeasurableEquiv.map_symm_map]

end IGBlueprint.Lib.N14_4
