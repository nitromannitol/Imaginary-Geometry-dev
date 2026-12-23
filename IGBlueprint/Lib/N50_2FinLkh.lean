import IGBlueprint.Lib.N50_2FinLkg
import IGBlueprint.Lib.N50_2FinSit
import IGBlueprint.Lib.N48_1FinDisk

/-!
# Node 50.2, `KerStep`: the fields of the lenses

`peel`: fields which are, one at a time, independent of all others are independent. `given_restr`: a conditional law on an event read from the condition.
`low_uni`: the field of a lens at the walls of a label depends on its window only.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N50_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N34_5Fin (wls)
open IGBlueprint.Lib.N36_2Fin (flw Fit Two dl swp law_swp measurable_swp)

section Abstract
variable {Ω Y Z R ι : Type} [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace Z] [MeasurableSpace R]

theorem rec_event {μ : Measure Ω} {Q : Ω → R} {f : Ω → Z} (h : Recovers μ Q f) {A : Set Z} (hA : MeasurableSet A) :
    ∃ C : Set R, MeasurableSet C ∧ f ⁻¹' A =ᵐ[μ] Q ⁻¹' C := by
  obtain ⟨-, q, hq, he⟩ := h
  refine ⟨q ⁻¹' A, hq hA, he.mono fun ω h1 => propext ?_⟩
  show f ω ∈ A ↔ q (Q ω) ∈ A
  rw [h1]

/-- **Fields which are, one at a time, independent of the others.** -/
theorem peel {μ : Measure Ω} [IsProbabilityMeasure μ] {J : Measure Y} [IsProbabilityMeasure J] {f : Ω → Z} {X : ι → Ω → Y} {Q : ι → Ω → R}
    (S : Finset ι) (hG : ∀ i ∈ S, Given μ (Q i) (X i) fun _ => J) (hf : ∀ i ∈ S, Recovers μ (Q i) f)
    (hX : ∀ i ∈ S, ∀ j ∈ S, j ≠ i → Recovers μ (Q i) (X j)) {A : Set Z} (hA : MeasurableSet A) {B : ι → Set Y} (hB : ∀ i ∈ S, MeasurableSet (B i)) :
    μ (f ⁻¹' A ∩ ⋂ i ∈ S, X i ⁻¹' B i) = μ (f ⁻¹' A) * ∏ i ∈ S, J (B i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    have hin : ∀ {i}, i ∈ S → i ∈ insert a S := fun hi => Finset.mem_insert_of_mem hi
    have haS := Finset.mem_insert_self a S
    have key : ∀ T : Finset ι, T ⊆ S → ∃ C : Set R, MeasurableSet C ∧ (f ⁻¹' A ∩ ⋂ i ∈ T, X i ⁻¹' B i : Set Ω) =ᵐ[μ] Q a ⁻¹' C := by
      intro T
      induction T using Finset.induction_on with
      | empty =>
        intro _
        obtain ⟨C, hC, h1⟩ := rec_event (hf a haS) hA
        exact ⟨C, hC, by simpa using h1⟩
      | insert b T hb ih' =>
        intro hT
        obtain ⟨C, hC, h1⟩ := ih' fun i hi => hT (Finset.mem_insert_of_mem hi)
        have hbS : b ∈ S := hT (Finset.mem_insert_self b T)
        obtain ⟨C', hC', h2⟩ := rec_event (hX a haS b (hin hbS) fun e => ha (e ▸ hbS)) (hB b (hin hbS))
        refine ⟨C ∩ C', hC.inter hC', ?_⟩
        rw [Finset.set_biInter_insert, inter_left_comm, inter_comm]
        exact h1.inter h2
    obtain ⟨C, hC, h1⟩ := key S Finset.Subset.rfl
    have h2 := (hG a haS).2.2.2.2 C (B a) hC (hB a haS)
    rw [lintegral_const, Measure.restrict_apply_univ] at h2
    have h3 : μ (f ⁻¹' A ∩ ⋂ i ∈ insert a S, X i ⁻¹' B i) = μ {ω | Q a ω ∈ C ∧ X a ω ∈ B a} := by
      rw [Finset.set_biInter_insert, inter_left_comm, inter_comm]
      exact measure_congr (h1.inter (ae_eq_refl _))
    rw [h3, h2, ← measure_congr h1, ih (fun i hi => hG i (hin hi)) (fun i hi => hf i (hin hi)) (fun i hi j hj => hX i (hin hi) j (hin hj))
      (fun i hi => hB i (hin hi)), Finset.prod_insert ha]
    ring

/-- **A conditional law on an event of the condition.** -/
theorem given_restr {P : Measure Ω} {F : Ω → Z} {G : Ω → Y} {κ : Z → Measure Y} (h : Given P F G κ) {D : Set Z} (hD : MeasurableSet D) :
    Given (P.restrict (F ⁻¹' D)) F G κ := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have h0 : (P.restrict (F ⁻¹' D)).map F ≪ P.map F := by
    refine Measure.AbsolutelyContinuous.mk fun s hs h => ?_
    rw [Measure.map_apply_of_aemeasurable h1 hs] at h
    rw [Measure.map_apply_of_aemeasurable h1.restrict hs]
    exact Measure.restrict_le_self.absolutelyContinuous h
  refine ⟨h1.restrict, h2.restrict, h3.mono_ac h0, h0.ae_le h4, fun A B hA hB => ?_⟩
  have hFD : NullMeasurableSet (F ⁻¹' D) P := h1.nullMeasurableSet_preimage hD
  have hFA : NullMeasurableSet (F ⁻¹' A) P := h1.nullMeasurableSet_preimage hA
  have e1 : {ω | F ω ∈ A ∧ G ω ∈ B} ∩ F ⁻¹' D = {ω | F ω ∈ A ∩ D ∧ G ω ∈ B} := by
    ext ω; exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨⟨a, c⟩, b⟩, fun ⟨⟨a, c⟩, b⟩ => ⟨⟨a, b⟩, c⟩⟩
  rw [Measure.restrict_apply₀' hFD, e1, h5 _ B (hA.inter hD) hB, Measure.restrict_restrict₀' hFD]
  rfl

end Abstract

/-- **The field of a lens in the past depends on the window only.** -/
theorem low_uni (I : Inp) {K : ℝ} (hK : narrow K) {z : ℂ} {L R : PlaneField → Ray} (T : Two (dual K) z L R) :
    ∀ᵐ h ∂plaw (sd (dual K)), ∀ l l' : Lens, l.atWalls (dual K) (wls (L h) (R h)) .left → l.scaled →
      l'.atWalls (dual K) (wls (L h) (R h)) .left → l'.scaled → ∀ p ∈ points (l.window z), p ∈ points (l'.window z) →
        l.window z = l'.window z ∧
          l.lowerField (dual K) z (wallSection (dual K) L id h) = l'.lowerField (dual K) z (wallSection (dual K) L id h) := by
  have hk := flw hK.1
  have h2 := N48_1Fin.geoAt_ae I.h344 hk (N48_1Fin.dual_wide hK) T
  rw [← law_swp hk] at h2
  filter_upwards [N48_1Fin.past_ae I.h344 hK (N48_3Fin.fill_dev hK.1 I.h362).cont T, ae_of_ae_map (measurable_swp hk).aemeasurable h2]
    with h P g l l' a1 a2 b1 b2 p hp hp'
  obtain ⟨N, -, -, -, -, H⟩ := P.lens hK
  obtain ⟨f1, e1, -⟩ := H l a1 a2
  obtain ⟨f2, e2, -⟩ := H l' b1 b2
  obtain ⟨A, B, n, nA, nB, -, w2, -⟩ := P.turn.walls
  obtain ⟨c0, -, c2, c3, c4⟩ := N48_1Fin.fit_code g ⟨B, A, _, nB, nA, w2⟩ (P.disks' .right) (u := p) f1 f2
    (by rw [N48_1Fin.window_dl]; exact hp) (by rw [N48_1Fin.window_dl]; exact hp')
  rw [N48_1Fin.window_dl, N48_1Fin.window_dl] at c0
  refine ⟨c0, ?_⟩
  rw [e1, e2]
  refine congrArg _ ?_
  unfold Lens.unsigned Lens.field
  refine N4_6FieldRead.pullAdd_congr_on _ (fun y hy => ?_) fun y hy => ?_
  · show Complex.exp _ = Complex.exp _
    rw [c3 hy]
  · rw [c3 hy, c4 hy]

end IGBlueprint.Lib.N50_2Fin
