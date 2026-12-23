import IGBlueprint.Lib.N35_1Read
import IGBlueprint.Lib.N35_1Once
import IGBlueprint.Lib.N35_1Merge
import IGBlueprint.Lib.N35_1Joined
import IGBlueprint.Lib.N35_1Circle
import IGBlueprint.Lib.N35_1RotSteps
import IGBlueprint.Lib.N35_1Interpolate
import IGBlueprint.Lib.N35_1Room
import IGBlueprint.Lib.N35_1Marked
import IGBlueprint.Lib.N35_1Local
import IGBlueprint.Lib.N35_1Coupling
import IGBlueprint.S31Samples
import IGBlueprint.S32Walls

/-! Node 35.1: the assembly. The words of the frozen root `n35_1`, with node 34.5 as the only
hypothesis. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N35_1

section
variable {Ω : Type} [MeasurableSpace Ω] {a : ℂ} {R m θ : ℝ}
  {P : Measure Ω} {z w : ℕ → ℂ} {A B : View351 a R Ω}

/-- A visited label escapes, because its branch is in the past and the past is in the disk. -/
theorem escapes351 (h34_5 : type_of% @IGBlueprint.n34_5) (d : Pair351 P m θ z w A B) (C : View351 a R Ω)
    (hC : Law351 P m θ z w C) :
    ∀ᵐ x ∂P, ∀ i t, At351 a R w (C.growth x) i t →
      Outer351 a R (C.sample.additional w x) i := by
  filter_upwards [boundary351 n32_2 n32_3 h34_5 d C hC, growth_regular hC.2.1] with x hb hg i t hi
  obtain ⟨n, hn⟩ := hi.1
  obtain ⟨b, hb1, hbound⟩ := atPoint_bound hg.1 hg.2 n
  set c := max b (1/2) with hc
  have hc0 : 0 < c := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hc1 : c < 1 := max_lt hb1 (by norm_num)
  have hR := d.radius
  refine ⟨R/c - R, sub_pos.2 ((lt_div_iff₀ hc0).2 (by nlinarith)), fun k v hv => ?_⟩
  obtain ⟨hRv, hmem⟩ := hb i t hi v (mem_iUnion.2 ⟨k, hv⟩)
  have hsub : Ray.atPoint dWin 0 (C.growth x) '' Iic t ⊆ closedBall 0 c := by
    rintro _ ⟨s, hs, rfl⟩
    rw [mem_closedBall_zero_iff]
    exact (hbound s (le_trans hs hn)).trans (le_max_left _ _)
  have h1 := closure_minimal hsub isClosed_closedBall hmem
  have hpos : 0 < ‖v-a‖ := lt_of_lt_of_le hR hRv
  rw [mem_closedBall_zero_iff, push351, norm_div, Complex.norm_real,
    Real.norm_of_nonneg hR.le, div_le_iff₀ hpos] at h1
  have h2 : R/c ≤ ‖v-a‖ := (div_le_iff₀ hc0).2 (by linarith)
  linarith

/-- Two labels visited at one time are equal. -/
theorem same_label (d : Pair351 P m θ z w A B) {X : Ray} {i j : ℕ} {t : ℝ}
    (hi : At351 a R w X i t) (hj : At351 a R w X j t) : i = j := by
  have hne : ∀ k, w k - a ≠ 0 := fun k h => by
    have hk : w k ∈ points (ext351 a R) := (d.labels ▸ mem_range_self k :
      w k ∈ dyadicSeeds (ext351 a R)).1
    rw [points_ext351] at hk
    have h0 : R < ‖w k - a‖ := hk
    rw [h, norm_zero] at h0
    exact absurd d.radius (not_lt.2 h0.le)
  have hR : (R : ℂ) ≠ 0 := by exact_mod_cast d.radius.ne'
  have h := hi.2.symm.trans hj.2
  unfold push351 at h
  rw [div_eq_div_iff (hne i) (hne j)] at h
  exact d.distinct (by linear_combination -(mul_left_cancel₀ hR h))

/-- The order of the visits is one function of the extra rays. -/
theorem order351 (h34_5 : type_of% @IGBlueprint.n34_5) (d : Pair351 P m θ z w A B) :
    ∃ F : (ℕ → OpenPath) → ℕ → ℕ → Prop, ∀ C : View351 a R Ω, Law351 P m θ z w C →
      ∀ᵐ x ∂P, Order351 a R w (C.sample.additional w x)
        (F (C.sample.additional w x)) (C.growth x) := by
  obtain ⟨φ, hφ⟩ := read351 n32_2 h34_5 d
  refine ⟨fun Y i j => if i < j then φ Y i j else if j < i then ¬φ Y j i else False,
    fun C hC => ?_⟩
  filter_upwards [hφ C hC, once351 n32_2 h34_5 d C hC, escapes351 h34_5 d C hC] with x hr ho he
  refine ⟨fun i _ => ?_, fun i j _ _ hij => ?_, ho, fun i j t hOi hij hj => ?_⟩
  · simp
  · rcases Nat.lt_or_gt_of_ne hij with h | h
    · simp [h, Nat.lt_asymm h]
    · simp [h, Nat.lt_asymm h]
  have hOj := he j t hj
  have hts : ∀ s, At351 a R w (C.growth x) i s → s ≠ t := fun s hs hst =>
    hij (same_label d (hst ▸ hs) hj)
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · simp only [if_pos h]
    rw [hr i j hij hOi hOj (Or.inr ⟨t, hj⟩)]
    constructor
    · rintro ⟨s, hs, hno⟩
      exact ⟨s, lt_of_not_ge fun hts' => hno t hts' hj, hs⟩
    · rintro ⟨s, hst, hs⟩
      refine ⟨s, hs, fun t' ht' h' => ?_⟩
      rw [ho j t' t h' hj] at ht'
      exact absurd hst (not_lt.2 ht')
  · simp only [if_neg (Nat.lt_asymm h), if_pos h]
    rw [hr j i hij.symm hOj hOi (Or.inl ⟨t, hj⟩)]
    constructor
    · intro hn
      by_contra hc
      refine hn ⟨t, hj, fun s hs hi => ?_⟩
      exact hc ⟨s, lt_of_le_of_ne hs (hts s hi), hi⟩
    · rintro ⟨s, hst, hs⟩ ⟨u, hu, hno⟩
      rw [ho j u t hu hj] at hno
      exact hno s hst.le hs

/-- The two growth rays read the same order from the extra rays. -/
theorem rotations351 (h34_5 : type_of% @IGBlueprint.n34_5) (d : Pair351 P m θ z w A B) :
    ∀ᵐ x ∂P, ∃ lt : ℕ → ℕ → Prop,
      Read351 a R w (A.sample.additional w x) lt (A.growth x) ∧
      Read351 a R w (A.sample.additional w x) lt (B.growth x) :=
  rotations_of_steps d (order351 h34_5 d) (escapes351 h34_5 d) (dense351 n32_2 h34_5 d)

/-- The two fields of a pair agree. -/
theorem diagonal351 (h34_5 : type_of% @IGBlueprint.n34_5) (d : Pair351 P m θ z w A B) :
    A.sample.field =ᵐ[P] B.sample.field := by
  have heights := (n31_3 P (fun _ => m) 2 θ z w A.sample d.l.1).2
    d.labels B.sample d.r.1 d.same
  have eq := interpolate351 d (rotations351 h34_5 d)
  filter_upwards [heights, room351_of_escapes n32_2 h34_5 d (escapes351 h34_5 d A d.l),
    marked351 d eq, joined351 d (merge351 d A d.l), circle351 d] with x hh hrm hm hj hc
  obtain ⟨o,s,hs,ho⟩ := hrm
  exact local351 a R d.radius w d.labels A.sample B.sample x hh hj hc
    ⟨o,s,hs.1,hs.2.1,ho,hm o s hs⟩

end

/-- 35.1 in the words of the root, from 34.5. -/
theorem root_of (h34_5 : type_of% @IGBlueprint.n34_5)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (a : ℂ) (R m θ : ℝ)
    (hr : 0 < R) (z : ℕ → ℂ) (h : Ω → Fld (win {v | R < ‖v-a‖}))
    (γ : Ω → ℕ → Ray) (hd : denseRays P (fun _ => m) 2 θ z h γ) :
    Recovers P (fun x => geometries (win {v | R < ‖v-a‖}) z (γ x)) h :=
  inversion351 hr h γ hd fun _ _ _ _ d => diagonal351 h34_5 d

end IGBlueprint.Lib.N35_1
