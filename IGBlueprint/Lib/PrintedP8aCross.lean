/-
Copyright (c) 2026 InteractingSLE contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import IGBlueprint.Lib.PrintedP8aLine
import InteractingSLE.Frozen.Spec.AgreeAsCurvesAfter

/-!
# Of two lines which do not cross, each misses one side of the other

For two good lines which are ordered, or which merge when they meet, the trace of one misses one of
the two sides of the other.
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology Metric Complex Bornology
open scoped NNReal ENNReal
open QuantumZipper (H)
open InteractingSLE InteractingSLE.Supp9B
open InteractingSLE.WangWu (jordanIn jordanOut)

namespace IGBlueprint.PrintedIV.P8a

/-! ## Sides of a set -/

/-- `L` and `R` are two disjoint open sides of `A`: they cover `H \ A`, and each is adherent to all
of `A ∩ H`. -/
structure Sides (A L R : Set ℂ) : Prop where
  openL : IsOpen L
  openR : IsOpen R
  disj : Disjoint L R
  union : L ∪ R = H \ A
  adhL : A ∩ H ⊆ closure L
  adhR : A ∩ H ⊆ closure R

theorem Sides.symm {A L R : Set ℂ} (h : Sides A L R) : Sides A R L :=
  ⟨h.openR, h.openL, h.disj.symm, (union_comm _ _).trans h.union, h.adhR, h.adhL⟩

/-- `B` misses one of the two sides of `A`. -/
def Misses (A B : Set ℂ) : Prop := ∃ L R, Sides A L R ∧ Disjoint B L

theorem Sides.subset_or_subset {A L R C : Set ℂ} (h : Sides A L R) (hC : IsPreconnected C)
    (hCH : C ⊆ H \ A) : C ⊆ L ∨ C ⊆ R :=
  hC.subset_or_subset h.openL h.openR h.disj (h.union.symm ▸ hCH)

section Line

variable {η : ℝ≥0 → ℂ} {ζ : ℝ≥0∞} {x : ℝ}

theorem GoodLine.continuousAt (hη : GoodLine η ζ x) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < ζ) :
    ContinuousAt η t :=
  hη.cont.continuousAt <| mem_of_superset
    ((isOpen_Iio.preimage ENNReal.continuous_coe).mem_nhds (show (t : ℝ≥0∞) ∈ Iio ζ from ht))
    fun u hs => le_of_lt (show (u : ℝ≥0∞) < ζ from hs)

/-- A line continued along the real line, beyond its end point, to a proper curve. -/
theorem GoodLine.exists_proper (hη : GoodLine η ζ x) :
    ∃ E : ℝ≥0 → ℂ, IsProperCurve E ∧ (∀ s : ℝ≥0, (s : ℝ≥0∞) ≤ ζ → E s = η s) ∧
      (∀ s : ℝ≥0, ¬ (s : ℝ≥0∞) ≤ ζ → ∃ T : ℝ≥0, (T : ℝ≥0∞) = ζ ∧ (E s).im = 0 ∧
        ((E s).re - (η T).re) * (x - (η T).re) < 0) ∧
      ∀ T : ℝ≥0, (T : ℝ≥0∞) = ζ → ∀ y : ℝ, (y - (η T).re) * (x - (η T).re) < 0 →
        (y : ℂ) ∈ range E := by
  by_cases h : ζ = ⊤
  · refine ⟨η, ⟨hη.continuous_top h, fun a b hab => ?_, fun t => hη.im_nonneg (by simp [h]),
      hη.trans h⟩, fun _ _ => rfl, fun s hs => absurd (by simp [h]) hs,
      fun T hT => absurd (hT.trans h) ENNReal.coe_ne_top⟩
    exact hη.inj (by simp [h]) (by simp [h]) hab
  obtain ⟨T, hT⟩ := WithTop.ne_top_iff_exists.1 h
  have hT' : (T : ℝ≥0∞) = ζ := hT
  have hT0 : 0 < T := by have := hη.pos; rw [← hT'] at this; exact_mod_cast this
  set w : ℝ := (η T).re with hw
  have hηT : η T = (w : ℂ) := Complex.ext (by simp [hw]) (by simpa using hη.endReal T hT')
  have hxw : x ≠ w := by
    intro e
    have : η 0 = η T := by rw [hη.zero, hηT, e]
    exact hT0.ne (hη.inj (show ((0 : ℝ≥0) : ℝ≥0∞) ≤ ζ by simp) hT'.le this)
  set σ : ℝ := if x < w then 1 else -1 with hσ
  have hσx : σ * (x - w) < 0 := by
    rcases lt_or_gt_of_ne hxw with h1 | h1
    · rw [hσ, ite_eq_left h1]; linarith
    · rw [hσ, ite_eq_right h1.not_gt]; linarith
  have hσ1 : |σ| = 1 := by rw [hσ]; split <;> simp
  have hσ0 : σ ≠ 0 := fun e => by rw [e, abs_zero] at hσ1; exact zero_ne_one hσ1
  set E : ℝ≥0 → ℂ := fun s => if s ≤ T then η (min s T) else ((w + σ * ((s : ℝ) - T) : ℝ) : ℂ)
    with hE
  have hE1 : ∀ s ≤ T, E s = η s := fun s hs => by simp [hE, hs]
  have hE2 : ∀ s, ¬ s ≤ T → E s = ((w + σ * ((s : ℝ) - T) : ℝ) : ℂ) := fun s hs => ite_eq_right hs
  have hle : ∀ s : ℝ≥0, (s : ℝ≥0∞) ≤ ζ ↔ s ≤ T := fun s => by rw [← hT', ENNReal.coe_le_coe]
  have hcross : ∀ s t : ℝ≥0, s ≤ T → ¬ t ≤ T → E s ≠ E t := by
    intro s t hs ht e
    rw [hE1 s hs, hE2 t ht] at e
    have h0 : (η s).im = 0 := by rw [e]; simp
    have hre : (η s).re = w + σ * ((t : ℝ) - T) := by rw [e]; simp
    have h1 := hη.real_side hT' hs h0
    rw [← hw, hre, add_sub_cancel_left] at h1
    have h2 : (0 : ℝ) < (t : ℝ) - T := sub_pos.2 (by exact_mod_cast not_le.1 ht)
    have h3 := mul_neg_of_neg_of_pos hσx h2
    have e3 : σ * ((t : ℝ) - T) * (x - w) = σ * (x - w) * ((t : ℝ) - T) := by ring
    rw [e3] at h1
    exact absurd h3 (not_lt.2 h1)
  refine ⟨E, ⟨?_, ?_, ?_, ?_⟩, fun s hs => hE1 s ((hle s).1 hs), fun s hs => ?_, fun T₁ hT₁ y hy => ?_⟩
  · refine continuous_if_le continuous_id continuous_const ?_
      (Continuous.continuousOn (by fun_prop)) fun s (hs : s = T) => ?_
    · exact (hη.cont.comp_continuous (continuous_id.min continuous_const)
        fun s => (hle _).2 (min_le_right _ _)).continuousOn
    · subst hs
      simp [hηT]
  · intro s t e
    by_cases hs : s ≤ T <;> by_cases ht : t ≤ T
    · rw [hE1 s hs, hE1 t ht] at e
      exact hη.inj ((hle s).2 hs) ((hle t).2 ht) e
    · exact absurd e (hcross s t hs ht)
    · exact absurd e.symm (hcross t s ht hs)
    · rw [hE2 s hs, hE2 t ht] at e
      have := mul_left_cancel₀ hσ0 (add_left_cancel (Complex.ofReal_injective e))
      exact NNReal.coe_injective (sub_left_injective this)
  · intro s
    by_cases hs : s ≤ T
    · rw [hE1 s hs]; exact hη.im_nonneg ((hle s).2 hs)
    · rw [hE2 s hs]; simp
  · have h1 : Tendsto (fun s : ℝ≥0 => (s : ℝ) + (-(T : ℝ) - |w|)) atTop atTop :=
      tendsto_atTop_add_const_right _ _ (NNReal.tendsto_coe_atTop.2 tendsto_id)
    refine tendsto_atTop_mono' atTop ?_ h1
    filter_upwards [eventually_gt_atTop T] with s hs
    rw [hE2 s (not_le.2 hs), Complex.norm_real, Real.norm_eq_abs]
    have h2 : (0 : ℝ) ≤ (s : ℝ) - T := sub_nonneg.2 (by exact_mod_cast hs.le)
    have h3 := abs_sub_abs_le_abs_add (σ * ((s : ℝ) - T)) w
    rw [abs_mul, hσ1, one_mul, abs_of_nonneg h2, add_comm (σ * _)] at h3
    linarith
  · have hsT : ¬ s ≤ T := fun h => hs ((hle s).2 h)
    refine ⟨T, hT', by rw [hE2 s hsT]; simp, ?_⟩
    rw [hE2 s hsT, ofReal_re, ← hw, add_sub_cancel_left]
    have h2 : (0 : ℝ) < (s : ℝ) - T := sub_pos.2 (by exact_mod_cast not_le.1 hsT)
    have h3 := mul_neg_of_neg_of_pos hσx h2
    have e3 : σ * ((s : ℝ) - T) * (x - w) = σ * (x - w) * ((s : ℝ) - T) := by ring
    rw [e3]
    exact h3
  · obtain rfl : T₁ = T := ENNReal.coe_injective (hT₁.trans hT'.symm)
    rw [← hw] at hy
    have h1 : 0 < σ * (y - w) := by
      have h2 := mul_pos_of_neg_of_neg hσx hy
      have e4 : σ * (x - w) * ((y - w) * (x - w)) = σ * (y - w) * (x - w) ^ 2 := by ring
      rw [e4] at h2
      exact pos_of_mul_pos_left h2 (sq_nonneg _)
    have h3 : ¬ T₁ + Real.toNNReal (σ * (y - w)) ≤ T₁ :=
      not_le.2 (lt_add_of_pos_right _ (Real.toNNReal_pos.2 h1))
    refine ⟨T₁ + Real.toNNReal (σ * (y - w)), ?_⟩
    rw [hE2 _ h3, NNReal.coe_add, Real.coe_toNNReal _ h1.le, add_sub_cancel_left, ← mul_assoc]
    have h4 : σ * σ = 1 := by rw [← abs_mul_abs_self, hσ1, one_mul]
    rw [h4, one_mul, add_sub_cancel]

end Line

/-! ## The two sides of a proper curve -/

theorem ofReal_mem_rightSide {γ : ℝ≥0 → ℂ} (hγ : ∀ t, 0 ≤ (γ t).im) (h0 : (γ 0).im = 0) {x : ℝ}
    (hx : (γ 0).re < x) (hxγ : (x : ℂ) ∉ seedRayClosure γ) : (x : ℂ) ∈ rightSide γ := by
  have hcl : (x : ℂ) ∈ closure (lowerRight (γ 0).re) := by
    have ht : Tendsto (fun s : ℝ => (x : ℂ) - (s : ℂ) * I) (𝓝[>] 0) (𝓝 (x : ℂ)) := by
      have : Continuous (fun s : ℝ => (x : ℂ) - (s : ℂ) * I) := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto ht ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    constructor <;> simp [hx, show (0 : ℝ) < s from hs]
  have hpc : IsPreconnected (insert (x : ℂ) (lowerRight (γ 0).re)) :=
    (convex_lowerRight _).isPreconnected.subset_closure (subset_insert _ _)
      (insert_subset hcl subset_closure)
  exact hpc.subset_connectedComponentIn (mem_insert_of_mem _ (right_ref_mem_lowerRight h0))
    (insert_subset hxγ (lowerRight_subset_compl hγ)) (mem_insert _ _)

theorem isOpen_left {γ : ℝ≥0 → ℂ} (hγ : IsProperCurve γ) : IsOpen (leftSide γ) :=
  (isClosed_seedRayClosure hγ).isOpen_compl.connectedComponentIn

theorem isOpen_right {γ : ℝ≥0 → ℂ} (hγ : IsProperCurve γ) : IsOpen (rightSide γ) :=
  (isClosed_seedRayClosure hγ).isOpen_compl.connectedComponentIn

/-- The sides of the proper continuation of a line are sides of its trace. -/
theorem sides_of_proper {η E : ℝ≥0 → ℂ} {ζ : ℝ≥0∞} {x : ℝ} (hη : GoodLine η ζ x)
    (hE : IsProperCurve E) (hEη : ∀ s : ℝ≥0, (s : ℝ≥0∞) ≤ ζ → E s = η s)
    (hEr : ∀ s : ℝ≥0, ¬ (s : ℝ≥0∞) ≤ ζ → (E s).im = 0) :
    Sides (trace η ζ) (leftSide E ∩ H) (rightSide E ∩ H) := by
  have h0 : (E 0).im = 0 := by rw [hEη 0 (by simp), hη.zero]; simp
  have hsub : trace η ζ ∩ H ⊆ seedRayClosure E := by
    rintro _ ⟨⟨s, hs, rfl⟩, -⟩
    exact Or.inl ⟨s, hEη s hs⟩
  have hmem : ∀ z ∈ H, z ∈ seedRayClosure E ↔ z ∈ trace η ζ := by
    intro z hz
    refine ⟨?_, fun h => hsub ⟨h, hz⟩⟩
    rintro (⟨s, rfl⟩ | ⟨-, him⟩)
    · by_cases hs : (s : ℝ≥0∞) ≤ ζ
      · exact ⟨s, hs, (hEη s hs).symm⟩
      · exact absurd (hEr s hs) (ne_of_gt hz)
    · rw [h0] at him
      exact absurd him (not_le.2 hz)
  refine ⟨(isOpen_left hE).inter isOpen_H, (isOpen_right hE).inter isOpen_H,
    (disjoint_leftSide_rightSide hE h0).mono inter_subset_left inter_subset_left, ?_, ?_, ?_⟩
  · rw [← union_inter_distrib_right, ← compl_seedRayClosure_eq hE h0]
    ext z
    exact ⟨fun h => ⟨h.2, fun hc => h.1 ((hmem z h.2).2 hc)⟩,
      fun h => ⟨fun hc => h.2 ((hmem z h.1).1 hc), h.1⟩⟩
  · intro z hz
    rw [inter_comm]
    exact isOpen_H.inter_closure ⟨hz.2, seedRayClosure_subset_closure_leftSide hE h0 (hsub hz)⟩
  · intro z hz
    rw [inter_comm]
    exact isOpen_H.inter_closure ⟨hz.2, seedRayClosure_subset_closure_rightSide hE h0 (hsub hz)⟩

/-! ## Ordered lines -/

section Ordered

variable {M N : ℝ≥0 → ℂ} {ζM ζN : ℝ≥0∞} {xM xN : ℝ}

/-- Near a time at which the right line touches the left one, it is not in the left side. -/
theorem eventually_notMem_left (hM : GoodLine M ζM xM) (hN : GoodLine N ζN xN) (hx : xM ≤ xN)
    (hord : ∀ a c : ℝ≥0, (a : ℝ≥0∞) < ζN → (c : ℝ≥0∞) < ζM → HasOrderedProperCompletions N a M c)
    {E : ℝ≥0 → ℂ} (hE : IsProperCurve E) (hEM : ∀ s : ℝ≥0, (s : ℝ≥0∞) ≤ ζM → E s = M s)
    {τ t : ℝ≥0} (hτ : (τ : ℝ≥0∞) < ζM) (ht : (t : ℝ≥0∞) < ζN) (he : N t = M τ) :
    ∀ᶠ s in 𝓝 t, N s ∉ leftSide E := by
  obtain ⟨c, hτc, hcζ⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hτ
  obtain ⟨a, hta, haζ⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 ht
  rw [ENNReal.coe_lt_coe] at hτc hta
  obtain ⟨α', β', hα', hβ', hsub⟩ := hord a c haζ hcζ
  have hαP := isProperCurve_of_isProperCompletion hα'
  have hβP := isProperCurve_of_isProperCompletion hβ'
  have hα0 : α' 0 = (xN : ℂ) := (hα'.2.2.2.2 0 zero_le).trans hN.zero
  have hβ0 : β' 0 = (xM : ℂ) := (hβ'.2.2.2.2 0 zero_le).trans hM.zero
  have hE0 : (E 0).im = 0 := by rw [hEM 0 (by simp), hM.zero]; simp
  have hdual : range α' ⊆ closedRightSide β' :=
    range_subset_closedRightSide hαP hβP (by simp [hα0]) (by simp [hβ0])
      (by simpa [hα0, hβ0] using hx) hsub
  have hagree : ∀ s ≤ c, β' s = E s := fun s hs => by
    rw [hβ'.2.2.2.2 s hs, hEM s (le_life hs hcζ.le)]
  have hev := eventually_mem_leftSide_of_eqOn hE hβP hE0 hagree hτc
  rw [hEM τ hτ.le, ← he] at hev
  have h1 : ∀ᶠ s in 𝓝 t, N s ∈ leftSide E → N s ∈ leftSide β' := (hN.continuousAt ht).eventually hev
  filter_upwards [h1, gt_mem_nhds hta] with s hs hsa hsL
  have hL := hs hsL
  have hR : N s ∈ closedRightSide β' := hdual ⟨s, hα'.2.2.2.2 s hsa.le⟩
  rcases hR with hR | hR
  · exact (disjoint_leftSide_rightSide hβP (by simp [hβ0])).notMem_of_mem_left hL hR
  · exact connectedComponentIn_subset _ _ hL hR

/-- **Ordered lines.** The right line misses a side of the left one. -/
theorem misses_of_ordered (hM : GoodLine M ζM xM) (hN : GoodLine N ζN xN) (hx : xM ≤ xN)
    (hord : ∀ a c : ℝ≥0, (a : ℝ≥0∞) < ζN → (c : ℝ≥0∞) < ζM → HasOrderedProperCompletions N a M c)
    (hend : ∀ t s : ℝ≥0, (t : ℝ≥0∞) < ζN → (s : ℝ≥0∞) = ζM → N t = M s → (M s).re < xM) :
    Misses (trace M ζM) (trace N ζN) := by
  obtain ⟨E, hE, hEM, hEr, hEray⟩ := hM.exists_proper
  have hSides := sides_of_proper hM hE hEM fun s hs => (hEr s hs).choose_spec.2.1
  have hE00 : E 0 = (xM : ℂ) := (hEM 0 (by simp)).trans hM.zero
  have hE0 : (E 0).im = 0 := by simp [hE00]
  have hE0r : (E 0).re = xM := by simp [hE00]
  have hN00 : N 0 = (xN : ℂ) := hN.zero
  have h0ζ : ((0 : ℝ≥0) : ℝ≥0∞) < ζN := hN.pos
  set α : Prop := ∃ T : ℝ≥0, (T : ℝ≥0∞) = ζM ∧ xM < (M T).re ∧ (M T).re < xN with hα
  -- the side which `N` avoids
  obtain ⟨V, W, hVW, hV⟩ : ∃ V W : Set ℂ, Sides (trace M ζM) (V ∩ H) (W ∩ H) ∧
      ((¬ α ∧ V = leftSide E ∧ W = rightSide E) ∨ (α ∧ V = rightSide E ∧ W = leftSide E)) := by
    by_cases h : α
    · exact ⟨rightSide E, leftSide E, hSides.symm, Or.inr ⟨h, rfl, rfl⟩⟩
    · exact ⟨leftSide E, rightSide E, hSides, Or.inl ⟨h, rfl, rfl⟩⟩
  have hVo : IsOpen V := by
    rcases hV with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩
    exacts [isOpen_left hE, isOpen_right hE]
  have hWo : IsOpen W := by
    rcases hV with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
    exacts [isOpen_right hE, isOpen_left hE]
  have hVW' : Disjoint V W := by
    rcases hV with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
    exacts [disjoint_leftSide_rightSide hE hE0, (disjoint_leftSide_rightSide hE hE0).symm]
  have hcompl : (seedRayClosure E)ᶜ = V ∪ W := by
    rw [compl_seedRayClosure_eq hE hE0]
    rcases hV with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
    exacts [rfl, union_comm _ _]
  have hVc : V ⊆ (seedRayClosure E)ᶜ := hcompl ▸ subset_union_left
  refine ⟨V ∩ H, W ∩ H, hVW, Set.disjoint_left.2 ?_⟩
  rintro z ⟨s₀, hs₀, rfl⟩ hz
  -- it is enough to consider times before the end of `N`
  obtain ⟨s, hsζ, hsV, hsH⟩ : ∃ s : ℝ≥0, (s : ℝ≥0∞) < ζN ∧ N s ∈ V ∧ N s ∈ H := by
    obtain ⟨a, b, hab, hbζ, -, -, hin⟩ := hN.exists_Ioc hs₀ ((hVo.inter isOpen_H).mem_nhds hz) one_pos
    obtain ⟨u, hau, hub⟩ := exists_between hab
    exact ⟨u, (ENNReal.coe_lt_coe.2 hub).trans_le hbζ, hin u ⟨hau, hub.le⟩⟩
  -- `N` does not start in `V`
  have hN0 : N 0 ∉ V := by
    intro h0V
    have h0c := hVc h0V
    rcases hV with ⟨-, rfl, -⟩ | ⟨⟨T, hT, h1, h2⟩, rfl, -⟩
    · rcases hx.eq_or_lt with e | e
      · exact h0c (Or.inl ⟨0, by rw [hE00, hN00, e]⟩)
      · have := ofReal_mem_rightSide hE.2.2.1 hE0 (hE0r.symm ▸ e) (hN00 ▸ h0c)
        exact (disjoint_leftSide_rightSide hE hE0).notMem_of_mem_left (hN00 ▸ h0V) this
    · -- here the start of `N` lies beyond the end of `M`, on the continuation
      exact h0c (Or.inl (hN00 ▸ hEray T hT xN (by nlinarith)))
  -- the start of `N` is off the trace of `M` when `N` starts beyond the end of `M`
  have hN0A : α → N 0 ∉ trace M ζM := by
    rintro ⟨T, hT, h1, h2⟩ ⟨u, hu, e⟩
    have hu' : u ≤ T := by rw [← hT] at hu; exact_mod_cast hu
    rw [hN00] at e
    have h3 := hM.real_side hT hu' (by simp [e])
    rw [e, ofReal_re] at h3
    nlinarith
  set S : Set ℝ≥0 := {t | (t : ℝ≥0∞) < ζN ∧ N t ∈ V} with hS
  have hsS : s ∈ S := ⟨hsζ, hsV⟩
  have hSne : S.Nonempty := ⟨s, hsS⟩
  set t₁ : ℝ≥0 := sInf S with ht₁
  have hbdd : BddBelow S := OrderBot.bddBelow S
  have ht₁s : t₁ ≤ s := csInf_le hbdd hsS
  have ht₁ζ : (t₁ : ℝ≥0∞) < ζN := (ENNReal.coe_le_coe.2 ht₁s).trans_lt hsζ
  have hcl : t₁ ∈ closure S := csInf_mem_closure hSne hbdd
  have hfreq : ∃ᶠ u in 𝓝 t₁, u ∈ S := mem_closure_iff_frequently.1 hcl
  have hbelow : ∀ u < t₁, N u ∉ V := fun u hu h =>
    absurd (csInf_le hbdd (show u ∈ S from ⟨(ENNReal.coe_lt_coe.2 hu).trans ht₁ζ, h⟩)) (not_le.2 hu)
  have ht₁V : N t₁ ∉ V := by
    intro h
    rcases eq_or_ne t₁ 0 with e | e
    · exact hN0 (e ▸ h)
    have h1 : ∀ᶠ u in 𝓝 t₁, N u ∈ V := (hN.continuousAt ht₁ζ).eventually (hVo.mem_nhds h)
    obtain ⟨a, ha, hsub⟩ := exists_Ioc_subset_of_mem_nhds h1 ⟨0, pos_iff_ne_zero.2 e⟩
    obtain ⟨u, hau, hut⟩ := exists_between ha
    exact hbelow u hut (hsub ⟨hau, hut.le⟩)
  -- where `N t₁` is
  have ht₁E : N t₁ ∈ range E := by
    have h1 : N t₁ ∈ seedRayClosure E := by
      by_contra hc
      have h2 : N t₁ ∈ V ∪ W := hcompl ▸ hc
      have h3 : N t₁ ∈ W := h2.resolve_left ht₁V
      have h4 : ∀ᶠ u in 𝓝 t₁, N u ∈ W := (hN.continuousAt ht₁ζ).eventually (hWo.mem_nhds h3)
      obtain ⟨u, huS, huW⟩ := (hfreq.and_eventually h4).exists
      exact hVW'.notMem_of_mem_left huS.2 huW
    rcases h1 with h1 | ⟨hre, him⟩
    · exact h1
    refine ⟨0, Complex.ext hre.symm ?_⟩
    rw [hE0]
    exact le_antisymm (hN.im_nonneg ht₁ζ.le) (hE0 ▸ him)
  obtain ⟨u, hu⟩ := ht₁E
  by_cases huM : (u : ℝ≥0∞) ≤ ζM
  swap
  · -- `N t₁` is on the continuation of `M`, off the trace of `M`
    obtain ⟨T, hT, huim, huside⟩ := hEr u huM
    set y : ℂ := N t₁ with hy
    have hyim : y.im = 0 := hu ▸ huim
    have hyA : y ∉ trace M ζM := by
      rintro ⟨v, hv, e⟩
      have h1 : E v = E u := by rw [hEM v hv, e, hu]
      exact huM (hE.2.1 h1 ▸ hv)
    have hyM : 0 < |y.re - xM| := by
      refine abs_pos.2 (sub_ne_zero.2 fun e => hyA ?_)
      have : y = (xM : ℂ) := Complex.ext (by simpa using e) (by simpa using hyim)
      exact this ▸ hM.ofReal_mem_trace
    obtain ⟨ρ₀, hρ₀, hball₀⟩ := Metric.isOpen_iff.1 hM.isClosed_trace.isOpen_compl _ hyA
    set ρ : ℝ := min ρ₀ |y.re - xM| with hρdef
    have hρ : 0 < ρ := lt_min hρ₀ hyM
    have hball : ball y ρ ⊆ (trace M ζM)ᶜ := (ball_subset_ball (min_le_left _ _)).trans hball₀
    have hpc : IsPreconnected (ball y ρ ∩ H) :=
      ((convex_ball _ _).inter (convex_halfSpace_im_gt 0)).isPreconnected
    have hsides := hVW.subset_or_subset hpc fun z hz => ⟨hz.2, hball hz.1⟩
    -- the half disc is not in the other side
    have hW' : ¬ ball y ρ ∩ H ⊆ W ∩ H := by
      intro hsub
      have h1 : ∀ᶠ v in 𝓝 t₁, N v ∈ ball y ρ :=
        (hN.continuousAt ht₁ζ).eventually (ball_mem_nhds y hρ)
      have h2 : ∀ᶠ v : ℝ≥0 in 𝓝 t₁, (v : ℝ≥0∞) < ζN :=
        (ENNReal.continuous_coe.tendsto t₁).eventually (gt_mem_nhds ht₁ζ)
      obtain ⟨v, hvS, hvb, -⟩ := (hfreq.and_eventually (h1.and h2)).exists
      obtain ⟨a, b, hab, hbζ, -, -, hin⟩ :=
        hN.exists_Ioc hvS.1.le ((hVo.inter isOpen_ball).mem_nhds ⟨hvS.2, hvb⟩) one_pos
      obtain ⟨w, hw, hwH⟩ := hN.fresh a b hab hbζ
      exact hVW'.notMem_of_mem_left (hin w hw).1 (hsub ⟨(hin w hw).2, hwH.1⟩).1
    have hVsub : ball y ρ ∩ H ⊆ V ∩ H := hsides.resolve_right hW'
    rcases hV with ⟨hnα, hVl, -⟩ | ⟨⟨T', hT', hα1, hα2⟩, hVr, -⟩
    · have ht0 : t₁ ≠ 0 := by
        intro e
        -- `N` cannot start on the continuation of `M` when `α` fails
        have h1 : y = (xN : ℂ) := by rw [hy, e, hN00]
        have h2 : (E u).re = xN := by rw [hu, h1, ofReal_re]
        rw [h2] at huside
        rcases mul_neg_iff.1 huside with ⟨h3, h4⟩ | ⟨h3, h4⟩
        · exact hnα ⟨T, hT, by linarith, by linarith⟩
        · linarith
      have h1 : ∀ᶠ v in 𝓝 t₁, N v ∈ ball y ρ :=
        (hN.continuousAt ht₁ζ).eventually (ball_mem_nhds y hρ)
      obtain ⟨a, ha, hsub⟩ := exists_Ioc_subset_of_mem_nhds h1 ⟨0, pos_iff_ne_zero.2 ht0⟩
      obtain ⟨b, hab, hbt⟩ := exists_between ha
      obtain ⟨w, hw, hwH⟩ := hN.fresh a b hab ((ENNReal.coe_le_coe.2 hbt.le).trans ht₁ζ.le)
      have hwt : w < t₁ := hw.2.trans_lt hbt
      exact hbelow w hwt (hVsub ⟨hsub ⟨hw.1, hwt.le⟩, hwH.1⟩).1
    · obtain rfl : T' = T := ENNReal.coe_injective (hT'.trans hT.symm)
      have hyre : xM < y.re := by
        have h1 : (M T').re - xM > 0 := by linarith
        rw [hu] at huside
        rcases mul_neg_iff.1 huside with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> linarith
      -- the half disc meets the left side
      have hyL : y ∈ closure (leftSide E) :=
        seedRayClosure_subset_closure_leftSide hE hE0 (Or.inl ⟨u, hu⟩)
      obtain ⟨q, hqb, hqL⟩ := mem_closure_iff.1 hyL _ isOpen_ball (mem_ball_self hρ)
      obtain ⟨ε, hε, hqε⟩ := Metric.isOpen_iff.1 (isOpen_ball.inter (isOpen_left hE)) q ⟨hqb, hqL⟩
      obtain ⟨q', hq', hq'0⟩ : ∃ q' ∈ ball q ε, q'.im ≠ 0 := by
        by_cases h : q.im = 0
        · refine ⟨q + ((ε / 2 : ℝ) : ℂ) * I, ?_, ?_⟩
          · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
              Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hε)]
            exact half_lt_self hε
          · rw [add_im, mul_I_im, ofReal_re, h, zero_add]
            exact (half_pos hε).ne'
        · exact ⟨q, mem_ball_self hε, h⟩
      obtain ⟨hq'b, hq'L⟩ := hqε hq'
      have hq'R : q' ∈ rightSide E := by
        rcases lt_or_gt_of_ne hq'0 with h | h
        · refine lowerRight_subset_rightSide hE.2.2.1 hE0 ⟨?_, h⟩
          have h1 : |q'.re - y.re| < y.re - xM := by
            have h2 := (Complex.abs_re_le_norm (q' - y)).trans_lt (by
              rw [← dist_eq_norm]
              exact (mem_ball.1 hq'b).trans_le (min_le_right _ _))
            rwa [sub_re, abs_of_pos (sub_pos.2 hyre)] at h2
          rw [hE0r]
          linarith [(abs_lt.1 h1).1]
        · have h1 := (hVsub ⟨hq'b, h⟩).1
          rwa [hVr] at h1
      exact (disjoint_leftSide_rightSide hE hE0).notMem_of_mem_left hq'L hq'R
  -- `N t₁` is on the trace of `M`
  have htouch : N t₁ = M u := by rw [← hu, hEM u huM]
  rcases hV with ⟨hnα, hVl, -⟩ | ⟨hαt, hVr, hWl⟩
  · rcases huM.lt_or_eq with hlt | heq
    · have h1 := eventually_notMem_left hM hN hx hord hE hEM hlt ht₁ζ htouch
      obtain ⟨v, hvS, hv⟩ := (hfreq.and_eventually h1).exists
      exact hv (hVl ▸ hvS.2)
    -- the two lines touch at the end of `M`
    have hw := hend t₁ u ht₁ζ heq htouch
    set w : ℝ := (M u).re with hwdef
    have hMw : M u = (w : ℂ) := Complex.ext (by simp [hwdef]) (by simpa using hM.endReal u heq)
    have hNw : N t₁ = (w : ℂ) := htouch.trans hMw
    have hzVH : N s ∈ V ∩ H := ⟨hsV, hsH⟩
    set P : Set ℂ := connectedComponentIn (V ∩ H) (N s) with hPdef
    have hVH : IsOpen (V ∩ H) := hVo.inter isOpen_H
    have hPo : IsOpen P := hVH.connectedComponentIn
    have hPsub : P ⊆ V ∩ H := connectedComponentIn_subset _ _
    have hPcl : closure P ⊆ {z : ℂ | 0 ≤ z.im} :=
      closure_minimal (fun z hz => show 0 ≤ z.im from le_of_lt (hPsub hz).2)
        (isClosed_le continuous_const continuous_im)
    have hVpc : IsPreconnected V := by
      rw [hVl]; exact isPreconnected_connectedComponentIn
    -- the component reaches the real line inside the side
    obtain ⟨y0, hy0P, hy0V, hy0H⟩ : ∃ y0 ∈ closure P, y0 ∈ V ∧ y0 ∉ H := by
      by_contra hc
      push Not at hc
      have hcov : V ⊆ P ∪ (closure P)ᶜ := by
        intro q hq
        by_cases hqc : q ∈ closure P
        swap
        · exact Or.inr hqc
        refine Or.inl ?_
        have hqVH : q ∈ V ∩ H := ⟨hq, hc q hqc hq⟩
        obtain ⟨q', hq'1, hq'2⟩ := mem_closure_iff.1 hqc _ hVH.connectedComponentIn
          (mem_connectedComponentIn hqVH)
        have e : connectedComponentIn (V ∩ H) q = P := by
          rw [connectedComponentIn_eq hq'1, hPdef, connectedComponentIn_eq hq'2]
        exact e ▸ mem_connectedComponentIn hqVH
      have hp0 : E 0 - 1 - I ∈ V := by
        rw [hVl]
        refine mem_connectedComponentIn ?_
        exact lowerLeft_subset_compl hE.2.2.1 (left_ref_mem_lowerLeft hE0)
      have hp0P : E 0 - 1 - I ∉ closure P := by
        intro h
        have h1 : 0 ≤ (E 0 - 1 - I).im := hPcl h
        simp [hE0] at h1
        linarith
      rcases hVpc.subset_or_subset hPo isClosed_closure.isOpen_compl
          (disjoint_compl_right.mono_left subset_closure) hcov with h | h
      · exact hp0P (subset_closure (h hp0))
      · exact h hzVH.1 (subset_closure (mem_connectedComponentIn hzVH))
    set y : ℝ := y0.re with hydef
    have hy0 : y0 = (y : ℂ) := by
      refine Complex.ext (by simp [hydef]) ?_
      rw [ofReal_im]
      exact le_antisymm (not_lt.1 hy0H) (hPcl hy0P)
    have hyV : (y : ℂ) ∈ leftSide E := hVl ▸ hy0 ▸ hy0V
    have hyc : (y : ℂ) ∉ seedRayClosure E := connectedComponentIn_subset _ _ hyV
    have hyxM : y < xM := by
      rcases lt_trichotomy y xM with h | h | h
      · exact h
      · exact absurd (Or.inl ⟨0, by rw [hE00, h]⟩) hyc
      · have := ofReal_mem_rightSide hE.2.2.1 hE0 (hE0r.symm ▸ h) hyc
        exact absurd this ((disjoint_leftSide_rightSide hE hE0).notMem_of_mem_left hyV)
    have hwy : w < y := by
      rcases lt_trichotomy w y with h | h | h
      · exact h
      · exact absurd (Or.inl ⟨u, by rw [hEM u huM, hMw, h]⟩) hyc
      · exact absurd (Or.inl (hEray u heq y (by
          rw [← hwdef]; exact mul_neg_of_neg_of_pos (by linarith) (by linarith)))) hyc
    have hsides : ((N t₁).re - y) * (xN - y) < 0 := by
      rw [hNw, ofReal_re]
      exact mul_neg_of_neg_of_pos (by linarith) (by linarith)
    have hnoty : ∀ v ≤ t₁, N v ≠ (y : ℂ) := by
      intro v hv e
      rcases hv.lt_or_eq with h | h
      · exact hbelow v h (e ▸ hy0 ▸ hy0V)
      · rw [h, hNw] at e
        exact hwy.ne (Complex.ofReal_injective e)
    obtain ⟨J, hJ, hJH, hJs, ρ, hρ, hball⟩ :=
      hN.exists_cut ht₁ζ.le (by rw [hNw, ofReal_im]) hsides hnoty
    have hPJ : P ⊆ Jᶜ := by
      intro q hq hqJ
      obtain ⟨v, hv, rfl⟩ := hJs ⟨hqJ, (hPsub hq).2⟩
      rcases hv.2.lt_or_eq with h | h
      · exact hbelow v h (hPsub hq).1
      · have h1 := (hPsub hq).2
        rw [h, hNw] at h1
        have h2 : (0 : ℝ) < (w : ℂ).im := h1
        simp at h2
    have hzD : N s ∈ jordanIn J := by
      rcases Foundations.ThetaCurve.subset_jordanIn_or_subset_jordanOut hJ
        isPreconnected_connectedComponentIn hPJ with h | h
      · exact h (mem_connectedComponentIn hzVH)
      · obtain ⟨q, hqb, hqP⟩ := mem_closure_iff.1 (hy0 ▸ hy0P) _ isOpen_ball (mem_ball_self hρ)
        exact absurd (h hqP) ((WangWu.disjoint_jordanIn_jordanOut J).notMem_of_mem_left
          (hball ⟨hqb, (hPsub hqP).2⟩))
    have ht₁D : N t₁ ∉ jordanIn J := fun h => by
      have h1 := hJH h
      rw [hNw] at h1
      have h2 : (0 : ℝ) < (w : ℂ).im := h1
      simp at h2
    exact hN.notMem_of_cut hJ hJH hJs ht₁D ht₁s hsζ.le hzD
  · obtain ⟨T, hT, hα1, hα2⟩ := hαt
    have hct : ContinuousOn N (Icc 0 t₁) := hN.cont.mono (GoodLine.Icc_subset ht₁ζ.le)
    set C : Set ℝ≥0 := Icc 0 t₁ ∩ N ⁻¹' (trace M ζM) with hC
    have hCc : IsCompact C := isCompact_Icc.of_isClosed_subset
      (hct.preimage_isClosed_of_isClosed isClosed_Icc hM.isClosed_trace) inter_subset_left
    obtain ⟨t₀, ht₀, hmin⟩ := hCc.exists_isLeast
      ⟨t₁, ⟨zero_le, le_rfl⟩, show N t₁ ∈ trace M ζM from htouch ▸ ⟨u, huM, rfl⟩⟩
    have ht₀0 : t₀ ≠ 0 := fun e => hN0A ⟨T, hT, hα1, hα2⟩ (e ▸ ht₀.2)
    have ht₀ζ : (t₀ : ℝ≥0∞) < ζN := (ENNReal.coe_le_coe.2 ht₀.1.2).trans_lt ht₁ζ
    obtain ⟨τ, hτ, e⟩ := ht₀.2
    have hτlt : (τ : ℝ≥0∞) < ζM := by
      refine lt_of_le_of_ne hτ fun h => ?_
      have h1 := hend t₀ τ ht₀ζ h e.symm
      obtain rfl : τ = T := ENNReal.coe_injective (h.trans hT.symm)
      linarith
    have h1 := eventually_notMem_left hM hN hx hord hE hEM hτlt ht₀ζ e.symm
    obtain ⟨a, ha, hsub⟩ := exists_Ioc_subset_of_mem_nhds h1 ⟨0, pos_iff_ne_zero.2 ht₀0⟩
    obtain ⟨b, hab, hbt⟩ := exists_between ha
    obtain ⟨v, hv, hvH⟩ := hN.fresh a b hab ((ENNReal.coe_le_coe.2 hbt.le).trans ht₀ζ.le)
    have hvt : v < t₀ := hv.2.trans_lt hbt
    have hvA : N v ∉ trace M ζM := fun h =>
      absurd (hmin ⟨⟨zero_le, hvt.le.trans ht₀.1.2⟩, h⟩) (not_le.2 hvt)
    have h2 : N v ∈ H \ trace M ζM := ⟨hvH.1, hvA⟩
    rw [← hVW.union] at h2
    rcases h2 with h2 | h2
    · exact hbelow v (hvt.trans_le ht₀.1.2) h2.1
    · exact hsub ⟨hv.1, hvt.le⟩ (hWl ▸ h2.1)

end Ordered

/-! ## Lines which merge when they meet -/

/-- **Merging lines.** One misses a side of the other. -/
theorem misses_of_merge {M N : ℝ≥0 → ℂ} {ζM ζN : ℝ≥0∞} {xM xN : ℝ} (hM : GoodLine M ζM xM)
    (hN : GoodLine N ζN xN)
    (hmerge : ∀ s t : ℝ≥0, (s : ℝ≥0∞) ≤ ζN → (t : ℝ≥0∞) ≤ ζM → N s = M t →
      AgreeAsCurvesAfter N ζN s M ζM t)
    (hend : ∀ t s : ℝ≥0, (t : ℝ≥0∞) < ζN → (s : ℝ≥0∞) = ζM → N t ≠ M s) :
    Misses (trace M ζM) (trace N ζN) := by
  obtain ⟨E, hE, hEM, hEr, -⟩ := hM.exists_proper
  have hSides := sides_of_proper hM hE hEM fun s hs => (hEr s hs).choose_spec.2.1
  set L : Set ℂ := leftSide E ∩ H with hL
  set R : Set ℂ := rightSide E ∩ H with hR
  set A : Set ℂ := trace M ζM with hA
  -- once on `M`, always on `M`
  have hstay : ∀ u s : ℝ≥0, u ≤ s → (s : ℝ≥0∞) ≤ ζN → N u ∈ A → N s ∈ A := by
    intro u s hus hs ⟨t, ht, e⟩
    obtain ⟨a, c, hua, haζ, -, hcζ, hend', f, hf⟩ :=
      hmerge u t (le_life hus hs) ht e.symm
    by_cases hsa : (s : ℝ≥0∞) ≤ a
    · exact ⟨(f ⟨s, hus, hsa⟩).1, (f ⟨s, hus, hsa⟩).2.2.trans hcζ, hf ⟨s, hus, hsa⟩⟩
    rw [not_le] at hsa
    have haN : a < ζN := hsa.trans_le hs
    have hc : c = ζM := hend'.resolve_left haN.ne
    obtain ⟨a', ha'⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_lt hsa)
    have ha : (a' : ℝ≥0∞) = a := ha'
    have hua' : u ≤ a' := by rw [← ha] at hua; exact_mod_cast hua
    set top : {s : ℝ≥0 // u ≤ s ∧ (s : ℝ≥0∞) ≤ a} := ⟨a', hua', ha.le⟩ with htop
    have hv : ((f top).1 : ℝ≥0∞) = c := by
      refine le_antisymm (f top).2.2 (le_of_not_gt fun h => ?_)
      obtain ⟨w, hvw, hwc⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 h
      rw [ENNReal.coe_lt_coe] at hvw
      set w' : {s : ℝ≥0 // t ≤ s ∧ (s : ℝ≥0∞) ≤ c} :=
        ⟨w, (f top).2.1.trans hvw.le, hwc.le⟩ with hw'
      have h1 : f.symm w' ≤ top := by
        exact ENNReal.coe_le_coe.1 ((f.symm w').2.2.trans ha.ge)
      have h3 := f.monotone h1
      rw [f.apply_symm_apply] at h3
      exact absurd (show w ≤ (f top).1 from h3) (not_le.2 hvw)
    exact absurd (hf top).symm (hend a' (f top).1 (ha ▸ haN) (hv.trans hc))
  -- the part of `N` before it meets `M`
  set I0 : Set ℝ≥0 := {s | (s : ℝ≥0∞) ≤ ζN ∧ N s ∉ A} with hI0
  have hI0c : I0.OrdConnected := by
    refine ⟨fun a _ b hb s hs => ⟨le_life hs.2 hb.1, fun h => hb.2 (hstay s b hs.2 hb.1 h)⟩⟩
  set S0 : Set ℂ := N '' I0 with hS0
  have hS0pc : IsPreconnected S0 :=
    hI0c.isPreconnected.image N (hN.cont.mono fun s hs => hs.1)
  set G : Set ℂ → Set ℂ := fun U => {y | ∃ ρ > 0, ball y ρ ∩ H ⊆ U} with hG
  have hGo : ∀ U, IsOpen (G U) := by
    intro U
    refine Metric.isOpen_iff.2 fun y ⟨ρ, hρ, h⟩ => ⟨ρ / 2, half_pos hρ, fun y' hy' => ?_⟩
    refine ⟨ρ / 2, half_pos hρ, fun z hz => h ⟨?_, hz.2⟩⟩
    have h1 := dist_triangle z y' y
    rw [mem_ball] at hy'
    have h2 := mem_ball.1 hz.1
    rw [mem_ball]
    linarith
  have hcov : S0 ⊆ G L ∪ G R := by
    rintro _ ⟨s, hs, rfl⟩
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hM.isClosed_trace.isOpen_compl _ hs.2
    have hpc : IsPreconnected (ball (N s) ρ ∩ H) :=
      ((convex_ball _ _).inter (convex_halfSpace_im_gt 0)).isPreconnected
    rcases hSides.subset_or_subset hpc fun z hz => ⟨hz.2, hball hz.1⟩ with h | h
    · exact Or.inl ⟨ρ, hρ, h⟩
    · exact Or.inr ⟨ρ, hρ, h⟩
  have hdisj : ¬ (S0 ∩ (G L ∩ G R)).Nonempty := by
    rintro ⟨_, ⟨s, hs, rfl⟩, ⟨ρ, hρ, h1⟩, ⟨ρ', hρ', h2⟩⟩
    set r : ℝ := min ρ ρ' with hr
    have hr0 : 0 < r := lt_min hρ hρ'
    set q : ℂ := N s + ((r / 2 : ℝ) : ℂ) * I with hq
    have hqd : dist q (N s) < r := by
      rw [dist_eq_norm, hq, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hr0)]
      exact half_lt_self hr0
    have hqH : q ∈ H := by
      show 0 < q.im
      rw [hq, add_im, mul_I_im, ofReal_re]
      exact add_pos_of_nonneg_of_pos (hN.im_nonneg hs.1) (half_pos hr0)
    exact hSides.disj.notMem_of_mem_left (h1 ⟨hqd.trans_le (min_le_left _ _), hqH⟩)
      (h2 ⟨hqd.trans_le (min_le_right _ _), hqH⟩)
  have key : ∀ U V : Set ℂ, Sides A U V → ¬ (S0 ∩ G U).Nonempty → Misses A (trace N ζN) := by
    refine fun U V h h0 => ⟨U, V, h, Set.disjoint_left.2 ?_⟩
    rintro z ⟨s, hs, rfl⟩ hzU
    have hz : N s ∈ H \ A := h.union ▸ Or.inl hzU
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 h.openL _ hzU
    exact h0 ⟨N s, ⟨s, ⟨hs, hz.2⟩, rfl⟩, ρ, hρ, inter_subset_left.trans hball⟩
  by_cases h : (S0 ∩ G L).Nonempty
  · refine key R L hSides.symm fun h' => hdisj ?_
    exact hS0pc _ _ (hGo L) (hGo R) hcov h h'
  · exact key L R hSides h

end IGBlueprint.PrintedIV.P8a
