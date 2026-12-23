import IGBlueprint.Lib.N66_1FinRArm
import IGBlueprint.Lib.N65_4FinISpl

/-!
# Node 66.1, `ReadStep`: clocks at a contact, and countable sets of times

`left_countable`, `right_countable`: the ends of the intervals of a set of real numbers. `trk_glue`: two clocks one after the other. `spot_clock`: near a contact the bank
is a piece of the walk of the local description.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N66_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N64_5Fin (Trk)
open IGBlueprint.Lib.N59_1Fin (Meet Ahead)
open IGBlueprint.Lib.N67_1Fin (Pic)

/-- The right ends of the intervals of `R` are countable. -/
theorem right_countable (R : Set ℝ) : {T | T ∉ interior R ∧ ∃ i < T, Ioo i T ⊆ R}.Countable := by
  have h : {T | T ∉ interior R ∧ ∃ i < T, Ioo i T ⊆ R} ⊆ ⋃ q : ℚ, {T | T ∉ interior R ∧ (q : ℝ) < T ∧ Ioo (q : ℝ) T ⊆ R} := by
    rintro T ⟨h1, i, hi, h2⟩
    obtain ⟨q, h3, h4⟩ := exists_rat_btwn hi
    exact mem_iUnion.2 ⟨q, h1, h4, (Ioo_subset_Ioo h3.le le_rfl).trans h2⟩
  refine (countable_iUnion fun q => Subsingleton.countable fun T hT T' hT' => ?_).mono h
  rcases lt_trichotomy T T' with h1 | h1 | h1
  · exact absurd (interior_maximal hT'.2.2 isOpen_Ioo ⟨hT.2.1, h1⟩) hT.1
  · exact h1
  · exact absurd (interior_maximal hT.2.2 isOpen_Ioo ⟨hT'.2.1, h1⟩) hT'.1

/-- The left ends of the intervals of `R` are countable. -/
theorem left_countable (R : Set ℝ) : {T | T ∉ interior R ∧ ∃ i, T < i ∧ Ioo T i ⊆ R}.Countable := by
  have h : {T | T ∉ interior R ∧ ∃ i, T < i ∧ Ioo T i ⊆ R} ⊆ ⋃ q : ℚ, {T | T ∉ interior R ∧ T < (q : ℝ) ∧ Ioo T (q : ℝ) ⊆ R} := by
    rintro T ⟨h1, i, hi, h2⟩
    obtain ⟨q, h3, h4⟩ := exists_rat_btwn hi
    exact mem_iUnion.2 ⟨q, h1, h3, (Ioo_subset_Ioo le_rfl h4.le).trans h2⟩
  refine (countable_iUnion fun q => Subsingleton.countable fun T hT T' hT' => ?_).mono h
  rcases lt_trichotomy T T' with h1 | h1 | h1
  · exact absurd (interior_maximal hT.2.2 isOpen_Ioo ⟨h1, hT'.2.1⟩) hT'.1
  · exact h1
  · exact absurd (interior_maximal hT'.2.2 isOpen_Ioo ⟨h1, hT.2.1⟩) hT.1

variable {F : SphereMap} {c d : Curve} {x y p q T t : ℝ} {χ₁ χ₂ : ℝ → ℝ}

/-- **Two clocks one after the other.** -/
theorem trk_glue (h₁ : Trk F c x T d p t χ₁) (h₂ : Trk F c T y d t q χ₂) : ∃ χ, Trk F c x y d p q χ ∧ χ T = t := by
  classical
  set χ : ℝ → ℝ := fun r => if r ≤ T then χ₁ r else χ₂ r with hχ
  have e1 : EqOn χ χ₁ (Icc x T) := fun r hr => ite_eq_left hr.2
  have e2 : EqOn χ χ₂ (Icc T y) := fun r hr => by
    rcases hr.1.eq_or_lt with h | h
    · rw [← h]; exact (ite_eq_left le_rfl).trans (h₁.right.trans h₂.left.symm)
    · exact ite_eq_right (not_le.2 h)
  have hu : Icc x y = Icc x T ∪ Icc T y := (Icc_union_Icc_eq_Icc h₁.lt.le h₂.lt.le).symm
  have eT : χ T = t := (e1 ⟨h₁.lt.le, le_rfl⟩).trans h₁.right
  refine ⟨χ, ⟨h₁.lt.trans h₂.lt, h₁.hu, h₂.hv, h₁.hu', h₂.hv', ?_, fun r hr r' hr' h => ?_, (e1 ⟨le_rfl, h₁.lt.le⟩).trans h₁.left, (e2 ⟨h₂.lt.le, le_rfl⟩).trans h₂.right,
    fun r hr => ?_⟩, eT⟩
  · rw [hu]
    exact ContinuousOn.union_of_isClosed (h₁.cont.congr e1) (h₂.cont.congr e2) isClosed_Icc isClosed_Icc
  · rcases le_or_gt r' T with h3 | h3
    · have a1 : r ∈ Icc x T := ⟨hr.1, h.le.trans h3⟩
      have a2 : r' ∈ Icc x T := ⟨hr'.1, h3⟩
      rw [e1 a1, e1 a2]; exact h₁.mono a1 a2 h
    · have a2 : r' ∈ Icc T y := ⟨h3.le, hr'.2⟩
      rcases le_or_gt r T with h4 | h4
      · have a1 : r ∈ Icc x T := ⟨hr.1, h4⟩
        rw [e1 a1, e2 a2]
        refine ((h₁.mono.monotoneOn a1 ⟨h₁.lt.le, le_rfl⟩ h4).trans_eq h₁.right).trans_lt ?_
        rw [← h₂.left]; exact h₂.mono ⟨le_rfl, h₂.lt.le⟩ a2 h3
      · have a1 : r ∈ Icc T y := ⟨h4.le, hr.2⟩
        rw [e2 a1, e2 a2]; exact h₂.mono a1 a2 h
  · rcases le_or_gt r T with h3 | h3
    · rw [e1 ⟨hr.1, h3⟩]; exact h₁.run r ⟨hr.1, h3⟩
    · rw [e2 ⟨h3.le, hr.2⟩]; exact h₂.run r ⟨h3.le, hr.2⟩

variable {u : ℂ} {J A : Curve} {a : ℝ → ℝ → ℝ} {φ : ℝ → ℝ}

/-- **The clock at a contact.** -/
theorem spot_clock (hu : u ∈ H) (B : Bnk u J a) (hφ : Pic (coverOut u) J φ) (hφm : StrictMonoOn φ (Icc 0 1)) (hT : T ∈ Ioo (0 : ℝ) 1) (hA : A.Simple)
    (ht : t ∈ Ioo (0 : ℝ) 1) (hM : Meet (J.map (coverOut u)) A (φ T) t) (hN : Ahead (J.map (coverOut u)) A (φ T) t) :
    ∃ x y p q χ, Trk (coverOut u) J x y A p q χ ∧ T ∈ Ioo x y ∧ χ T = t := by
  have hTI := Ioo_subset_Icc_self hT
  have hsurj : ∀ r ∈ Icc (0 : ℝ) 1, ∃ x ∈ Icc (0 : ℝ) 1, φ x = r := fun r hr =>
    intermediate_value_Icc zero_le_one hφ.cts (by rw [hφ.zero, hφ.one]; exact hr)
  have hφT : φ T ∈ Icc (0 : ℝ) 1 := hφ.mem hTI
  obtain ⟨a₀, ha₀, b₀, hb₀, e₀⟩ := hM
  obtain ⟨p₀, hp₀, q₀, hq₀, e₁⟩ := hN
  obtain ⟨x, hx, rfl⟩ := hsurj a₀ ⟨ha₀.1, ha₀.2.le.trans hφT.2⟩
  obtain ⟨y, hy, rfl⟩ := hsurj p₀ ⟨hφT.1.trans hp₀.1.le, hp₀.2⟩
  have hxT : x < T := (hφm.lt_iff_lt hx hTI).1 ha₀.2
  have hTy : T < y := (hφm.lt_iff_lt hTI hy).1 hp₀.1
  rw [hφ.part x T hx.1 hxT.le hT.2.le] at e₀
  rw [hφ.part T y hT.1.le hTy.le hy.2] at e₁
  obtain ⟨χ₁, h₁⟩ := N65_4Fin.cover_trk hu B.simple (fun r hr => B.ne_zero hr) B.cts hA hx.1 hxT hT.2.le hb₀.1 hb₀.2.le ht.2.le e₀
  obtain ⟨χ₂, h₂⟩ := N65_4Fin.cover_trk hu B.simple (fun r hr => B.ne_zero hr) B.cts hA hT.1.le hTy hy.2 ht.1.le hq₀.1.le hq₀.2 e₁
  obtain ⟨χ, h, e⟩ := trk_glue h₁ h₂
  exact ⟨x, y, _, _, χ, h, ⟨hxT, hTy⟩, e⟩

end IGBlueprint.Lib.N66_1Fin
