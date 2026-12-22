import IGBlueprint.Lib.N30_5FinCtdGlue
import IGBlueprint.Lib.N30_5FinCtdSub
import IGBlueprint.Lib.N30_5FinRan

/-!
# Node 30.5, `ContainedOf`: the support of the conditional laws of the integers

Every charged displacement is free, by the relative integers (`charged_free`). For each finite pattern of labels and
completed requests the charged displacements give interpolations of the complete rays with bounded energy (`charged`,
`bounded_of`), and these are changed near the compact pieces (`finite_of`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N30_5Fin

open IGBlueprint IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N30_5FinMov
  IGBlueprint.Lib.N30_5FinCtd IGBlueprint.Lib.N30_2Rec IGBlueprint.Lib.N30_3FinCo IGBlueprint.Lib.N2_3

variable {n m : ℕ} {Ω : Type} [MeasurableSpace Ω] {d : Survey n} {P P₁ : Measure Ω} {r : SurveyRun d m Ω}

theorem measurableSet_someZ (c : ℤ) : MeasurableSet ({some c} : Set (Option ℤ)) := by
  have h2 : ({some c} : Set (Option ℤ)) = (optCode : _ → Bool × ℤ) ⁻¹' ({true} ×ˢ {c}) := by
    ext o; rcases o with _ | o <;> simp [optCode]
  rw [h2]
  exact measurable_optCode ((measurableSet_singleton _).prod (measurableSet_singleton _))

/-- **Charged displacements are free.** -/
theorem charged_free [NeZero n] (hP₁ : P₁ ≤ P) {K : Reports n → Measure (Charges m)} (hK : Given P₁ r.Z r.J K)
    (hKm : Measurable K) (hR : r.relativeKnown P) :
    ∀ᵐ x ∂P₁, ∀ a, K (r.Z x) {r.J x + a} ≠ 0 → a ∈ r.free x := by
  obtain ⟨-, F, hF, hFe⟩ := hR
  let A : Set (Pat n m × Charges m) := {q | (∀ i, (q.1 i).2 = false → q.2 i = 0) ∧
    (d.b.U = ⊤ → ∀ i, (q.1 i).2 = true → (∀ j < i, (q.1 j).2 = false) → q.2 i = 0)}
  let p : Reports n → Charges m → Prop := fun w y => (patZ m w, y) ∈ A ∧
    ∀ i j, F w i j = none ∨ F w i j = some (y i - y j)
  have hp : ∀ y, MeasurableSet {w | p w y} := fun y => by
    have h1 : MeasurableSet {w : Reports n | (patZ m w, y) ∈ A} :=
      measurable_patZ (MeasurableSet.of_discrete (s := {σ : Pat n m | (σ, y) ∈ A}))
    have h2 : ∀ i j, MeasurableSet {w | F w i j = none ∨ F w i j = some (y i - y j)} := fun i j => by
      have h3 : Measurable fun w => F w i j := (measurable_pi_apply j).comp ((measurable_pi_apply i).comp hF)
      exact (h3 measurableSet_none_opt).union (h3 (measurableSet_someZ _))
    have h3 : {w | p w y} = {w | (patZ m w, y) ∈ A} ∩ ⋂ i, ⋂ j, {w | F w i j = none ∨ F w i j = some (y i - y j)} := by
      ext w; simp [p]
    rw [h3]
    exact h1.inter (MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => h2 i j)
  have hact : ∀ x i, (patZ m (r.Z x) i).2 = true ↔ r.active x i := fun x i => by rw [patZ_eq]; exact decide_eq_true_iff
  have hact' : ∀ x i, (patZ m (r.Z x) i).2 = false ↔ ¬ r.active x i := fun x i => by rw [← hact, Bool.not_eq_true]
  have hJ : ∀ᵐ x ∂P₁, p (r.Z x) (r.J x) := by
    filter_upwards [ae_mono hP₁ hFe] with x hx
    refine ⟨⟨fun i hi => ite_eq_right ((hact' x i).1 hi), fun hU i hi hj => ?_⟩, fun i j => ?_⟩
    · have h1 := (hact x i).1 hi
      show r.J x i = 0
      rw [show r.J x i = _ from ite_eq_left h1, show r.origin x = _ from
        origin_at hU d.z (r.γ x) h1 fun j hj' => not_not.1 ((hact' x j).1 (hj j hj'))]
      exact sub_self _
    · rw [hx]
      by_cases h : r.sameComponent x i j
      · exact Or.inr (ite_eq_left h)
      · exact Or.inl (ite_eq_right h)
  filter_upwards [ae_mass hK hKm hp hJ, hJ, ae_mono hP₁ hFe] with x h1 h2 h3 a ha
  have h4 := h1 _ ha
  refine ⟨fun i hi => ?_, fun i j hij => ?_, fun hU i hi hj => ?_⟩
  · have h5 : r.J x i + a i = 0 := h4.1.1 i ((hact' x i).2 hi)
    have h6 : r.J x i = 0 := h2.1.1 i ((hact' x i).2 hi)
    omega
  · have h5 : F (r.Z x) i j = some (r.J x i - r.J x j) := by rw [h3]; exact ite_eq_left hij
    have h6 := h4.2 i j
    rw [h5] at h6
    rcases h6 with h6 | h6
    · exact absurd h6 (by simp)
    · have h7 := Option.some.inj h6
      rw [Pi.add_apply, Pi.add_apply] at h7
      omega
  · have h5 : r.J x i + a i = 0 := h4.1.2 hU i ((hact x i).2 hi) fun j hj' => (hact' x j).2 (hj j hj')
    have h6 : r.J x i = 0 := h2.1.2 hU i ((hact x i).2 hi) fun j hj' => (hact' x j).2 (hj j hj')
    omega

/-- **`ContainedOf`**: the conditional laws of the integers charge only displacements of finite cost. -/
theorem containedOf (d : Survey n) (m : ℕ) : ContainedOf d m := by
  intro hF Ω _ P r hO ho hR
  have hP : IsProbabilityMeasure P := hO.1.2.2.2.2.1
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · subst h0
    have h1 : P.restrict r.positive = 0 := by
      have h1 : r.positive = ∅ := eq_empty_of_forall_notMem fun x ⟨i, _⟩ => (r.s x i).label.elim0
      rw [h1, Measure.restrict_empty]
    unfold SurveyRun.contained
    simp only [h1]
    exact ⟨fun _ => Measure.dirac 0, ⟨aemeasurable_zero_measure, aemeasurable_zero_measure, by
      rw [Measure.map_zero]; exact aemeasurable_zero_measure, by rw [Measure.map_zero]; exact ae_zero.le trivial,
      fun A B _ _ => by simp⟩, ae_zero.le trivial⟩
  have : NeZero n := ⟨hn.ne'⟩
  set P₁ := P.restrict r.positive with hP₁
  have hle : P₁ ≤ P := Measure.restrict_le_self
  obtain ⟨hZ, -, -, hZJ⟩ := N30_2FinJ.recovers_marks hO.1 hO.2.1
  have hJ : AEMeasurable r.J P := measurable_snd.comp_aemeasurable hZJ.1
  obtain ⟨K, hKm, -, -, hK⟩ := exists_version (N30_4Fin.given_cond (hZ.mono_measure hle) (hJ.mono_measure hle))
  refine ⟨K, hK, ?_⟩
  -- the family of the completed labels, for each pattern
  have h1 : ∀ᵐ x ∂P₁, ∀ τ : Pat n m, ful r x = τ → ∀ a ∈ r.free x, K (r.Z x) {r.J x + a} ≠ 0 → Smp r x →
      ∃ C : ℝ, ∀ j, ∃ g : LQGMetric.MarkovZB.zsSub (d.b.U : Set ℂ), energy (points d.b.U) g.1 ≤ C ∧
        ∀ i, (r.s x i).atCut = .full → ∀ y ∈ r.stages x j i, ∀ᶠ y' in 𝓝 y, g.1 y' = a i := by
    refine ae_all_iff.2 fun τ => ?_
    let S : Finset (Fin n) := Finset.univ.filter fun l => ∃ i, τ i = (l, true)
    have hS : ∀ l, l ∈ S ↔ ∃ i, τ i = (l, true) := fun l => by simp [S]
    rcases Nat.eq_zero_or_pos S.card with h2 | h2
    · refine ae_of_all _ fun x hx a _ _ _ => ⟨0, fun j => ⟨0, ?_, fun i hi => ?_⟩⟩
      · rw [energy_int]
        have : (0 : LQGMetric.MarkovZB.zsSub (d.b.U : Set ℂ)).1 = fun _ => (0 : ℝ) := rfl
        rw [this]; simp
      · have h3 : (r.s x i).label ∈ S := (hS _).2 ⟨i, by rw [← hx]; unfold ful; rw [hi]; simp⟩
        rw [Finset.card_eq_zero.1 h2] at h3
        exact absurd h3 (Finset.notMem_empty _)
    · have : NeZero S.card := ⟨h2.ne'⟩
      let e : Fin S.card → Fin n := S.orderEmbOfFin rfl
      have hτ : ∀ l, ∃ i, τ i = (e l, true) := fun l => (hS _).1 (S.orderEmbOfFin_mem rfl l)
      have hτ' : ∀ i, (τ i).2 = true → ∃ l, e l = (τ i).1 := fun i hi => by
        have h3 : (τ i).1 ∈ S := (hS _).2 ⟨i, Prod.ext rfl hi⟩
        have h4 : (τ i).1 ∈ range (S.orderEmbOfFin rfl) := by rw [Finset.range_orderEmbOfFin]; exact h3
        exact h4
      filter_upwards [charged hF hO.1 ho (S.orderEmbOfFin rfl).injective hle hK hKm (e := e) hτ] with x h3 hx a ha hKa H
      exact bounded_of H hx hτ hτ' ha (h3 hx a hKa)
  filter_upwards [h1, charged_free hle hK hKm hR, ae_mono hle (ae_smp hO), ae_mono hle (ae_esc hO.2.2),
    ae_mono hle (rangeLocal d P r.h r.γ hO.1)] with x h2 h3 H hE hL a ha
  have ha' := h3 a ha.ne'
  obtain ⟨C, hC⟩ := h2 _ rfl a ha' ha.ne' H
  refine ⟨ha', finite_of H ha' (fun i hi L hLU hLc => ?_) hC⟩
  obtain ⟨k, hk⟩ := hL (r.s x i).label (hE.imp id fun h => h i hi) L hLU hLc
  exact ⟨k, by rw [piece_full hi, stage_full hi]; exact hk⟩

end IGBlueprint.Lib.N30_5Fin
