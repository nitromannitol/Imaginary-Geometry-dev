import IGBlueprint.Lib.N63_3FinRun

/-!
# Node 63.3: the comparison of the bank with the completion, abstract form

`f` is the bank with the switch at the time `A`, `g` the completion. `Pl T`: near the time `T` the bank is a plane ray. `Ag t`: at the time `t` the
completion is at a genuine point against the direction of the wall.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N63_3Fin

variable {α : Type} {f g : ℝ → α} {a c R S : ℝ}

/-- An agreement up to `T` is an agreement just before `T`. -/
theorem Agr.inc {T t : ℝ} {φ : ℝ → ℝ} (H : Agr f g a T c t φ) (h : a < T) : Inc f g T t := ⟨a, h, c, φ, H⟩

/-- Before the end of an agreement: agreement on both sides. -/
theorem Agr.both {b d r : ℝ} {φ : ℝ → ℝ} (H : Agr f g a b c d φ) (hr : r ∈ Ioo a b) : Inc f g r (φ r) ∧ Out f g r (φ r) :=
  ⟨⟨a, hr.1, _, φ, H.part le_rfl hr.2.le⟩, ⟨b, hr.2, _, φ, H.part hr.1.le le_rfl⟩⟩

/-- Just before an agreement ends there are times of agreement on both sides, close to any time of the second curve. -/
theorem Inc.near {T t r m : ℝ} (H : Inc f g T t) (hr : r < t) (hm : m < T) :
    ∃ r₀ ∈ Ico r t, ∀ q ∈ Ioo r₀ t, ∃ T' ∈ Ioo m T, Inc f g T' q ∧ Out f g T' q := by
  obtain ⟨T₀, h0, t₀, φ, H⟩ := H
  have h1 : max m T₀ < T := max_lt hm h0
  have h7 := H.hi
  replace H := H.part (le_max_right m T₀) (le_refl T)
  rw [h7] at H
  refine ⟨max r (φ (max m T₀)), ⟨le_max_left _ _, max_lt hr (H.lt h1)⟩, fun q hq => ?_⟩
  obtain ⟨T', h2, h3⟩ := H.onto h1.le (y := q) ⟨(le_max_right _ _).trans hq.1.le, hq.2.le⟩
  have h4 : T' ≠ max m T₀ := fun h => by rw [h] at h3; exact absurd hq.1 (not_lt.2 (h3 ▸ le_max_right r _))
  have h5 : T' ≠ T := fun h => by rw [h, H.hi] at h3; exact hq.2.ne h3.symm
  have h6 := H.both ⟨lt_of_le_of_ne h2.1 (Ne.symm h4), lt_of_le_of_ne h2.2 h5⟩
  rw [h3] at h6
  exact ⟨T', ⟨(le_max_left _ _).trans_lt (lt_of_le_of_ne h2.1 (Ne.symm h4)), lt_of_le_of_ne h2.2 h5⟩, h6⟩

/-- **The comparison.** -/
theorem compare [TopologicalSpace α] [T2Space α] (hf : ContinuousOn f (Icc a R)) (hg : ContinuousOn g (Icc c S)) {T₀ t₀ A : ℝ} {φ₀ : ℝ → ℝ}
    (h0 : a < T₀) (h1 : T₀ ≤ R) (hS : t₀ ≤ S) (hA : T₀ ≤ A) (H₀ : Agr f g a T₀ c t₀ φ₀) {Pl Ag : ℝ → Prop}
    (hpl : ∀ T ∈ Ico T₀ R, T < A → Pl T)
    (h2 : ∀ T ∈ Ico T₀ R, ∀ t ∈ Ico t₀ S, Inc f g T t → Pl T → ¬ Ag t ∧ Out f g T t)
    (h3 : A < R → ∀ t ∈ Ico t₀ S, Inc f g A t → Ag t ∧ Out f g A t)
    (h4 : ∀ T ∈ Ioo A R, ∀ t ∈ Ico t₀ S, Inc f g T t → Ag t → ¬ Pl T → Out f g T t)
    (h5 : ∀ T ∈ Ioo A R, ∀ t ∈ Ico t₀ S, ∀ r ∈ Ico t₀ t, f T = g t → f A = g r → ¬ Pl T → Ag r → Ag t)
    (he1 : ∀ T ∈ Icc T₀ R, f T = g S → T = R) (he2 : ∀ t ∈ Icc t₀ S, g t = f R → t = S) :
    ∃ φ, Agr f g a R c S φ ∧ EqOn φ φ₀ (Icc a T₀) := by
  refine run_all hf hg h0.le h1 hS H₀ (fun T hT t ht φ H hE => ?_) he1 he2
  have haT : a < T := h0.trans_le hT.1
  have hi := H.inc haT
  have hφ : ∀ r ∈ Icc T₀ T, t₀ ≤ φ r := fun r hr => by
    have h6 := H.mono.monotoneOn ⟨h0.le, hT.1⟩ ⟨h0.le.trans hr.1, hr.2⟩ hr.1
    rwa [hE ⟨h0.le, le_rfl⟩, H₀.hi] at h6
  have ht' : t ∈ Ico t₀ S := ⟨by have := hφ T ⟨hT.1, le_rfl⟩; rwa [H.hi] at this, ht⟩
  by_cases hP : Pl T
  · exact (h2 T hT t ht' hi hP).2
  rcases lt_trichotomy T A with h | h | h
  · exact absurd (hpl T hT h) hP
  · subst h; exact (h3 hT.2 t ht' hi).2
  · have hA' : A ∈ Ioo a T := ⟨h0.trans_le hA, h⟩
    have h6 : φ A < t := by
      have := H.mono ⟨hA'.1.le, h.le⟩ ⟨haT.le, le_rfl⟩ h
      rwa [H.hi] at this
    have h7 := (h3 (h.trans hT.2) (φ A) ⟨hφ A ⟨hA, h.le⟩, h6.trans ht⟩ (H.both hA').1).1
    exact h4 T ⟨h, hT.2⟩ t ht' hi (h5 T ⟨h, hT.2⟩ t ht' (φ A) ⟨hφ A ⟨hA, h.le⟩, h6⟩ hi.eq (H.eq A ⟨hA'.1.le, h.le⟩) hP h7) hP

end IGBlueprint.Lib.N63_3Fin
