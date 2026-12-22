import InteractingSLE.Foundations.Topology.ThetaCurve
import IGBlueprint.Lib.N28_2P5Side

/-!
# Node 28.2, the landing chart: arcs at a corner and the faces of a crosscut

`turn α β ε ε'`: the end of the arc `α` followed by the end of the arc `β`, backwards. `theta_out`: a crosscut `w`
of the outside of the Jordan curve `u ∪ v` splits this outside into a side of `u ∪ w` and a side of `v ∪ w`.
`exists_face`: a connected set off `w` which may touch the inner points of `v` lies in one of the two faces.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology

namespace IGBlueprint.Lib.N28_2P5

open InteractingSLE.WangWu InteractingSLE.Foundations.ThetaCurve
open LQGMetric.JordanMap (IsJordanCurve)

/-- The end of `α`, then the end of `β` backwards. -/
def turn (α β : ℝ → ℂ) (ε ε' r : ℝ) : ℂ := if r ≤ 0 then α (1 + r * ε) else β (1 - r * ε')

section Turn

variable {α β : ℝ → ℂ} {P Q : ℂ} {ε ε' : ℝ}

theorem turn_neg {r : ℝ} (h : r ≤ 0) : turn α β ε ε' r = α (1 + r * ε) := ite_eq_left h

theorem turn_pos {r : ℝ} (h : 0 < r) : turn α β ε ε' r = β (1 - r * ε') := ite_eq_right h.not_ge

variable (hα : IsArcFrom α P Q) (hβ : IsArcFrom β P Q) (hε : ε ∈ Ioo (0 : ℝ) 1) (hε' : ε' ∈ Ioo (0 : ℝ) 1)
include hα hβ hε hε'

omit hβ hε hε' in
theorem turn_zero : turn α β ε ε' 0 = Q := by rw [turn_neg le_rfl]; simpa using hα.2.2.2

omit hα hβ hε in
theorem par_pos {r : ℝ} (h1 : 0 < r) (h2 : r ≤ 1) : 1 - r * ε' ∈ Ico (1 - ε') 1 := by
  have := mul_pos h1 hε'.1
  have := mul_le_mul_of_nonneg_right h2 hε'.1.le
  constructor <;> linarith

omit hα hβ hε' in
theorem par_neg {r : ℝ} (h1 : r ≤ 0) (h2 : -1 ≤ r) : 1 + r * ε ∈ Icc (1 - ε) 1 := by
  have := mul_nonneg_of_nonpos_of_nonpos h1 (neg_nonpos.2 hε.1.le)
  have := mul_le_mul_of_nonneg_right h2 hε.1.le
  constructor <;> linarith

theorem turn_cont : ContinuousOn (turn α β ε ε') (Icc (-1) 1) := by
  have h1 : ContinuousOn (fun r : ℝ => α (1 + r * ε)) (Icc (-1) 0) :=
    hα.1.comp (by fun_prop) fun r hr => by
      have := par_neg hε hr.2 hr.1
      exact ⟨by linarith [this.1, hε.2], this.2⟩
  have h2 : ContinuousOn (fun r : ℝ => β (1 - r * ε')) (Icc 0 1) :=
    hβ.1.comp (by fun_prop) fun r hr => by
      have := mul_nonneg hr.1 hε'.1.le
      have := mul_le_mul_of_nonneg_right hr.2 hε'.1.le
      constructor <;> linarith [hε'.2]
  have e1 : EqOn (turn α β ε ε') (fun r : ℝ => α (1 + r * ε)) (Icc (-1) 0) := fun r hr => turn_neg hr.2
  have e2 : EqOn (turn α β ε ε') (fun r : ℝ => β (1 - r * ε')) (Icc 0 1) := fun r hr => by
    rcases hr.1.eq_or_lt with h | h
    · rw [← h, turn_zero hα]
      simpa using hβ.2.2.2.symm
    · exact turn_pos h
  rw [← Icc_union_Icc_eq_Icc (by norm_num : (-1 : ℝ) ≤ 0) (by norm_num : (0 : ℝ) ≤ 1)]
  exact (h1.congr e1).union_of_isClosed (h2.congr e2) isClosed_Icc isClosed_Icc

omit hα hβ in
theorem turn_mem {r : ℝ} (hr : r ∈ Icc (-1 : ℝ) 1) : turn α β ε ε' r ∈ arc α ∪ arc β := by
  rcases le_or_gt r 0 with h | h
  · rw [turn_neg h]
    have := par_neg hε h hr.1
    exact Or.inl ⟨_, ⟨by linarith [this.1, hε.2], this.2⟩, rfl⟩
  · rw [turn_pos h]
    have := par_pos hε' h hr.2
    exact Or.inr ⟨_, ⟨by linarith [this.1, hε'.2], this.2.le⟩, rfl⟩

variable (hαβ : arc α ∩ arc β ⊆ {P, Q})
include hαβ

omit hε hε' in
/-- Points of the two arcs off the common start are equal only at the common end. -/
theorem arcs_eq {x y : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) (h : α x = β y) : x = 1 ∧ y = 1 := by
  have hx' : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2⟩
  have h1 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h2 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  rcases hαβ ⟨⟨x, hx', rfl⟩, ⟨y, hy, h.symm⟩⟩ with h3 | h3
  · exact absurd (hα.2.1 hx' h1 (h3.trans hα.2.2.1.symm)) hx.1.ne'
  · rw [mem_singleton_iff] at h3
    exact ⟨hα.2.1 hx' h2 (h3.trans hα.2.2.2.symm), hβ.2.1 hy h2 ((h ▸ h3 : β y = Q).trans hβ.2.2.2.symm)⟩

theorem turn_inj : InjOn (turn α β ε ε') (Icc (-1) 1) := by
  have key : ∀ r ∈ Icc (-1 : ℝ) 1, ∀ r' ∈ Icc (-1 : ℝ) 1, r ≤ 0 → 0 < r' →
      turn α β ε ε' r ≠ turn α β ε ε' r' := fun r hr r' hr' h h' he => by
    rw [turn_neg h, turn_pos h'] at he
    have h1 := par_neg hε h hr.1
    have h2 := par_pos hε' h' hr'.2
    exact h2.2.ne (arcs_eq hα hβ hαβ ⟨by linarith [h1.1, hε.2], h1.2⟩ ⟨by linarith [h2.1, hε'.2], h2.2.le⟩ he).2
  intro r hr r' hr' he
  rcases le_or_gt r 0 with h | h <;> rcases le_or_gt r' 0 with h' | h'
  · rw [turn_neg h, turn_neg h'] at he
    have h1 := par_neg hε h hr.1
    have h2 := par_neg hε h' hr'.1
    have h3 := hα.2.1 ⟨by linarith [h1.1, hε.2], h1.2⟩ ⟨by linarith [h2.1, hε.2], h2.2⟩ he
    exact mul_right_cancel₀ hε.1.ne' (by linarith)
  · exact absurd he (key r hr r' hr' h h')
  · exact absurd he.symm (key r' hr' r hr h' h)
  · rw [turn_pos h, turn_pos h'] at he
    have h1 := par_pos hε' h hr.2
    have h2 := par_pos hε' h' hr'.2
    have h3 := hβ.2.1 ⟨by linarith [h1.1, hε'.2], h1.2.le⟩ ⟨by linarith [h2.1, hε'.2], h2.2.le⟩ he
    exact mul_right_cancel₀ hε'.1.ne' (by linarith)

/-- The rest of the curve is closed. -/
theorem turn_rest : IsClosed ((arc α ∪ arc β) \ turn α β ε ε' '' Ioo (-1) 1) := by
  set F := α '' Icc 0 (1 - ε) ∪ β '' Icc 0 (1 - ε') with hF
  have s1 : Icc (0 : ℝ) (1 - ε) ⊆ Icc 0 1 := Icc_subset_Icc_right (by linarith [hε.1])
  have s2 : Icc (0 : ℝ) (1 - ε') ⊆ Icc 0 1 := Icc_subset_Icc_right (by linarith [hε'.1])
  have hFc : IsClosed F := ((isCompact_Icc.image_of_continuousOn (hα.1.mono s1)).union
    (isCompact_Icc.image_of_continuousOn (hβ.1.mono s2))).isClosed
  convert hFc using 1
  have hβα : arc β ∩ arc α ⊆ {P, Q} := by rwa [inter_comm]
  apply Subset.antisymm
  · rintro z ⟨⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩, hz⟩
    · by_cases h : x ≤ 1 - ε
      · exact Or.inl ⟨x, ⟨hx.1, h⟩, rfl⟩
      · refine absurd ⟨(x - 1) / ε, ⟨?_, ?_⟩, ?_⟩ hz
        · rw [lt_div_iff₀ hε.1]; linarith [not_le.1 h]
        · exact (div_nonpos_of_nonpos_of_nonneg (by linarith [hx.2]) hε.1.le).trans_lt one_pos
        · rw [turn_neg (div_nonpos_of_nonpos_of_nonneg (by linarith [hx.2]) hε.1.le), div_mul_cancel₀ _ hε.1.ne']
          congr 1; ring
    · by_cases h : x ≤ 1 - ε'
      · exact Or.inr ⟨x, ⟨hx.1, h⟩, rfl⟩
      · rcases hx.2.eq_or_lt with h1 | h1
        · refine absurd ⟨0, by norm_num, ?_⟩ hz
          rw [turn_zero hα, h1, hβ.2.2.2]
        · have h2 : 0 < (1 - x) / ε' := div_pos (by linarith) hε'.1
          refine absurd ⟨(1 - x) / ε', ⟨by linarith, ?_⟩, ?_⟩ hz
          · rw [div_lt_one hε'.1]; linarith [not_le.1 h]
          · rw [turn_pos h2, div_mul_cancel₀ _ hε'.1.ne']
            congr 1; ring
  · rintro z hz
    have hz1 : z ∈ arc α ∪ arc β := by
      rcases hz with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
      · exact Or.inl ⟨x, s1 hx, rfl⟩
      · exact Or.inr ⟨x, s2 hx, rfl⟩
    refine ⟨hz1, ?_⟩
    rintro ⟨r, hr, he⟩
    rcases le_or_gt r 0 with h | h
    · rw [turn_neg h] at he
      have h1 := par_neg hε h hr.1.le
      have h1' : 1 - ε < 1 + r * ε := by nlinarith [hr.1, hε.1]
      have h2 : 1 + r * ε ∈ Ioc (0 : ℝ) 1 := ⟨by linarith [h1.1, hε.2], h1.2⟩
      rcases hz with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
      · have := hα.2.1 ⟨h2.1.le, h2.2⟩ (s1 hx) he
        linarith [hx.2]
      · have := arcs_eq hα hβ hαβ h2 (s2 hx) he
        linarith [hx.2, hε'.1]
    · rw [turn_pos h] at he
      have h1 := par_pos hε' h hr.2.le
      have h1' : 1 - ε' < 1 - r * ε' := by nlinarith [hr.2, hε'.1]
      have h2 : 1 - r * ε' ∈ Ioc (0 : ℝ) 1 := ⟨by linarith [h1.1, hε'.2], h1.2.le⟩
      rcases hz with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
      · have := arcs_eq hβ hα hβα h2 (s1 hx) he
        linarith [hx.2, hε.1]
      · have := hβ.2.1 ⟨h2.1.le, h2.2⟩ (s2 hx) he
        linarith [hx.2]

end Turn

/-- **The two faces of a crosscut of the outside.** -/
theorem theta_out {u v w : ℝ → ℂ} {P Q : ℂ} (hu : IsArcFrom u P Q) (hv : IsArcFrom v P Q) (hw : IsArcFrom w P Q)
    (huv : arc u ∩ arc v ⊆ {P, Q}) (huw : arc u ∩ arc w ⊆ {P, Q}) (hvw : arc v ∩ arc w ⊆ {P, Q})
    (hout : arcInt w ⊆ jordanOut (arc u ∪ arc v)) :
    ∃ F₁ F₂ : Set ℂ, (F₁ = jordanIn (arc w ∪ arc u) ∨ F₁ = jordanOut (arc w ∪ arc u)) ∧
      (F₂ = jordanIn (arc w ∪ arc v) ∨ F₂ = jordanOut (arc w ∪ arc v)) ∧
      F₁ ⊆ jordanOut (arc u ∪ arc v) ∧ F₂ ⊆ jordanOut (arc u ∪ arc v) ∧
      jordanOut (arc u ∪ arc v) \ arc w ⊆ F₁ ∪ F₂ := by
  have hvu : arc v ∩ arc u ⊆ {P, Q} := by rwa [inter_comm]
  have hwu : arc w ∩ arc u ⊆ {P, Q} := by rwa [inter_comm]
  have hwv : arc w ∩ arc v ⊆ {P, Q} := by rwa [inter_comm]
  have hdisj := disjoint_jordanIn_jordanOut (arc u ∪ arc v)
  -- the general conclusion from a decomposition into three faces
  have key : ∀ F₁ F₂ : Set ℂ, (arc u ∪ arc v ∪ arc w)ᶜ = jordanIn (arc u ∪ arc v) ∪ F₁ ∪ F₂ →
      Disjoint (jordanIn (arc u ∪ arc v)) F₁ → Disjoint (jordanIn (arc u ∪ arc v)) F₂ →
      F₁ ⊆ jordanOut (arc u ∪ arc v) ∧ F₂ ⊆ jordanOut (arc u ∪ arc v) ∧
      jordanOut (arc u ∪ arc v) \ arc w ⊆ F₁ ∪ F₂ := by
    intro F₁ F₂ h1 h2 h3
    have h4 : ∀ z, z ∈ F₁ ∪ F₂ → z ∉ arc u ∪ arc v := fun z hz hz1 => by
      have : z ∈ (arc u ∪ arc v ∪ arc w)ᶜ := by
        rw [h1]
        rcases hz with hz | hz
        · exact Or.inl (Or.inr hz)
        · exact Or.inr hz
      exact this (Or.inl hz1)
    refine ⟨fun z hz => mem_jordanOut_of_not_mem_jordanIn (h4 z (Or.inl hz)) (disjoint_right.1 h2 hz),
      fun z hz => mem_jordanOut_of_not_mem_jordanIn (h4 z (Or.inr hz)) (disjoint_right.1 h3 hz), fun z hz => ?_⟩
    have h5 : z ∈ (arc u ∪ arc v ∪ arc w)ᶜ := by
      rintro (h6 | h6)
      · exact hz.1.1 h6
      · exact hz.2 h6
    rw [h1] at h5
    rcases h5 with (h5 | h5) | h5
    · exact absurd hz.1 (disjoint_left.1 hdisj h5)
    · exact Or.inl h5
    · exact Or.inr h5
  rcases exists_arcInt_subset_jordanIn hu hv hw huv huw hvw with h | h | h
  · obtain ⟨z, hz⟩ := nonempty_arcInt (γ := w)
    exact absurd (hout hz) (disjoint_left.1 hdisj (h hz))
  · obtain ⟨h1, h2, h3, h4, -⟩ := theta_curve hv hw hu hvw hvu hwu h
    refine ⟨jordanIn (arc w ∪ arc u), jordanOut (arc w ∪ arc v), Or.inl rfl, Or.inr rfl, key _ _ ?_ ?_ ?_⟩
    · rw [show arc u ∪ arc v ∪ arc w = arc v ∪ arc w ∪ arc u by ac_rfl, h1, union_comm (arc v) (arc u),
        union_comm (arc v) (arc w)]
      ac_rfl
    · rw [union_comm (arc u)]; exact h4
    · rw [union_comm (arc u), union_comm (arc w)]; exact h2.symm
  · obtain ⟨h1, h2, h3, h4, -⟩ := theta_curve hu hw hv huw huv hwv h
    refine ⟨jordanOut (arc w ∪ arc u), jordanIn (arc w ∪ arc v), Or.inr rfl, Or.inl rfl, key _ _ ?_ ?_ ?_⟩
    · rw [show arc u ∪ arc v ∪ arc w = arc u ∪ arc w ∪ arc v by ac_rfl, h1, union_comm (arc u) (arc w)]
      ac_rfl
    · rw [union_comm (arc w)]; exact h2.symm
    · exact h4

/-- **The face of a path after a crosscut.** The path may touch the inner points of the arc `v`. -/
theorem exists_face {u v w : ℝ → ℂ} {P Q : ℂ} (hu : IsArcFrom u P Q) (hv : IsArcFrom v P Q) (hw : IsArcFrom w P Q)
    (huv : arc u ∩ arc v ⊆ {P, Q}) (huw : arc u ∩ arc w ⊆ {P, Q}) (hvw : arc v ∩ arc w ⊆ {P, Q})
    (hout : arcInt w ⊆ jordanOut (arc u ∪ arc v)) {S : Set ℂ} (hS : IsPreconnected S)
    (hS1 : S ⊆ jordanOut (arc u ∪ arc v) ∪ arcInt v) (hS2 : Disjoint S (arc w)) :
    (∃ E, (E = jordanIn (arc w ∪ arc u) ∨ E = jordanOut (arc w ∪ arc u)) ∧ E ⊆ jordanOut (arc u ∪ arc v) ∧ S ⊆ E) ∨
    ∃ E, (E = jordanIn (arc w ∪ arc v) ∨ E = jordanOut (arc w ∪ arc v)) ∧ E ⊆ jordanOut (arc u ∪ arc v) ∧
      S ⊆ E ∪ arcInt v := by
  obtain ⟨F₁, F₂, h1, h2, h3, h4, h5⟩ := theta_out hu hv hw huv huw hvw hout
  have hwu : arc w ∩ arc u ⊆ {P, Q} := by rwa [inter_comm]
  have hdv : Disjoint (arcInt v) (arc u) := hv.disjoint_arcInt (by rwa [inter_comm])
  by_cases hm : ∃ z ∈ S, z ∈ F₁
  · obtain ⟨z, hz, hz1⟩ := hm
    refine Or.inl ⟨F₁, h1, h3, ?_⟩
    have hSc : S ⊆ (arc w ∪ arc u)ᶜ := by
      rintro y hy (h6 | h6)
      · exact disjoint_left.1 hS2 hy h6
      · rcases hS1 hy with h7 | h7
        · exact h7.1 (Or.inl h6)
        · exact disjoint_left.1 hdv h7 h6
    have h7 := hS.subset_connectedComponentIn hz hSc
    rcases h1 with rfl | rfl
    · rwa [connectedComponentIn_eq_jordanIn (isJordanCurve_arc_union hw hu hwu) hz1] at h7
    · rwa [connectedComponentIn_eq_jordanOut (isJordanCurve_arc_union hw hu hwu) hz1] at h7
  · refine Or.inr ⟨F₂, h2, h4, fun z hz => ?_⟩
    rcases hS1 hz with h6 | h6
    · rcases h5 ⟨h6, disjoint_left.1 hS2 hz⟩ with h7 | h7
      · exact absurd ⟨z, hz, h7⟩ hm
      · exact Or.inl h7
    · exact Or.inr h6

end IGBlueprint.Lib.N28_2P5
