import IGBlueprint.Lib.N25_1Positive
import IGBlueprint.Lib.N21_3Stop

/-! 25.3: adding a recorded atom to a conditional expectation. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N25_3

theorem RestoreAtom {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Type} [MeasurableSpace Z] {R : Ω → Z} (hr : AEMeasurable R P)
    {D : Set Z} (hd : MeasurableSet D) {z : Z} (hz : z ∈ D)
    {E : Set Ω} (he : MeasurableSet E) (heq : E = R ⁻¹' D)
    {X X' : Ω → ℂ} (hx : Integrable X P) (hx' : Integrable X' P)
    (hout : ∀ ω ∉ E, X' ω = X ω)
    {c : ℂ} (hin : (∫ ω in E, X' ω ∂P) = ∫ _ in E, c ∂P) :
    let S := fun ω => if ω ∈ E then z else R ω
    condExp (readSigma P S) P X' =ᵐ[P]
      fun ω => if ω ∈ E then c else condExp (readSigma P R) P X ω := by
  intro S
  have hmemE : ∀ ω, ω ∈ E ↔ R ω ∈ D := fun ω => by rw [heq]; rfl
  set g : Z → Z := fun r => if r ∈ D then z else r with hgdef
  have hg : Measurable g := Measurable.ite hd measurable_const measurable_id
  have hSg : S = g ∘ R := by
    funext ω
    simp only [S, g, Function.comp_apply, hmemE ω]
  have hSD : ∀ ω, S ω ∈ D ↔ ω ∈ E := by
    intro ω
    by_cases hω : ω ∈ E
    · simp only [S, if_pos hω]; exact iff_of_true hz hω
    · simp only [S, if_neg hω]; exact (hmemE ω).symm
  have hmR : readSigma P R ≤ mΩ := N30_2ReadIndependence.readSigma_le_ambient R
  have hmS : readSigma P S ≤ mΩ := N30_2ReadIndependence.readSigma_le_ambient S
  have hSR : readSigma P S ≤ readSigma P R := by
    intro s hs
    have hsm : MeasurableSet s := hmS s hs
    obtain ⟨B, ⟨B', hB', rfl⟩, hae⟩ := N21_3.known_of_readSigma P S hs
    refine N25_1.readSigma_of_known R hsm ⟨_, ⟨g ⁻¹' B', hg hB', rfl⟩, ?_⟩
    filter_upwards [hae] with ω hω
    rw [hω, hSg]
    rfl
  have hES : MeasurableSet[readSigma P S] E := by
    refine N25_1.readSigma_of_known S he ⟨_, ⟨D, hd, rfl⟩, Eventually.of_forall fun ω => ?_⟩
    exact (hSD ω).symm
  have hcompl : ∀ V, MeasurableSet[readSigma P R] V → MeasurableSet[readSigma P S] (V \ E) := by
    intro V hV
    obtain ⟨B, ⟨B', hB', rfl⟩, hae⟩ := N21_3.known_of_readSigma P R hV
    refine N25_1.readSigma_of_known S ((hmR V hV).diff he)
      ⟨_, ⟨B' \ D, hB'.diff hd, rfl⟩, ?_⟩
    filter_upwards [hae] with ω hω
    change (ω ∈ V ∧ ω ∉ E) ↔ (S ω ∈ B' ∧ S ω ∉ D)
    rw [hω, hSD ω]
    refine and_congr_left fun hE' => ?_
    simp only [S, if_neg hE', mem_preimage]
  set T : Ω → ℂ := condExp (readSigma P R) P X with hT
  set Y : Ω → ℂ := fun ω => if ω ∈ E then c else T ω with hY
  have hTm : Measurable[readSigma P R] T := stronglyMeasurable_condExp.measurable
  have hYm : Measurable[readSigma P S] Y := by
    intro W hW
    have e : Y ⁻¹' W = (E ∩ {_ω | c ∈ W}) ∪ (T ⁻¹' W \ E) := by
      ext ω
      by_cases hω : ω ∈ E <;> simp [Y, hω]
    rw [e]
    have hc : MeasurableSet[readSigma P S] {_ω : Ω | c ∈ W} := by
      by_cases h : c ∈ W
      · simp only [h, setOf_true]; exact @MeasurableSet.univ Ω (readSigma P S)
      · simp only [h, setOf_false]; exact @MeasurableSet.empty Ω (readSigma P S)
    exact (hES.inter hc).union (hcompl _ (hTm hW))
  have hYi : Integrable Y P :=
    Integrable.piecewise he (integrable_const c).integrableOn integrable_condExp.integrableOn
  refine (ae_eq_condExp_of_forall_setIntegral_eq hmS hx' (fun s _ _ => hYi.integrableOn)
    (fun s hs _ => ?_) hYm.stronglyMeasurable.aestronglyMeasurable).symm
  have hsm : MeasurableSet s := hmS s hs
  rw [← integral_inter_add_sdiff (s := s) he hYi.integrableOn,
    ← integral_inter_add_sdiff (s := s) he hx'.integrableOn]
  congr 1
  · obtain ⟨B, ⟨B', _, rfl⟩, hae⟩ := N21_3.known_of_readSigma P S hs
    have hev : (s ∩ E : Set Ω) =ᵐ[P] (if z ∈ B' then E else ∅ : Set Ω) := by
      filter_upwards [hae] with ω hω
      refine propext ?_
      change (ω ∈ s ∧ ω ∈ E) ↔ ω ∈ (if z ∈ B' then E else ∅ : Set Ω)
      rw [hω]
      by_cases hE' : ω ∈ E
      · have hSz : S ω = z := if_pos hE'
        by_cases hzB : z ∈ B' <;> simp [hzB, hE', hSz]
      · by_cases hzB : z ∈ B' <;> simp [hzB, hE']
    rw [setIntegral_congr_set hev, setIntegral_congr_set hev]
    split_ifs
    · rw [hin]
      exact setIntegral_congr_fun he fun ω hω => if_pos hω
    · simp
  · have hd' : MeasurableSet[readSigma P R] (s \ E) := (hSR s hs).diff (hSR E hES)
    calc (∫ ω in s \ E, Y ω ∂P) = ∫ ω in s \ E, T ω ∂P :=
          setIntegral_congr_fun (hsm.diff he) fun ω hω => if_neg hω.2
      _ = ∫ ω in s \ E, X ω ∂P := setIntegral_condExp hmR hx hd'
      _ = ∫ ω in s \ E, X' ω ∂P :=
          setIntegral_congr_fun (hsm.diff he) fun ω hω => (hout ω hω.2).symm

end IGBlueprint.Lib.N25_3
