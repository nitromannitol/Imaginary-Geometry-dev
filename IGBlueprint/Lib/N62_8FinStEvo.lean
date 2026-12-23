import InteractingSLE.Spec.Sec5.GB7aAbove4
import InteractingSLE.Spec.Supplement.G12RemBridge
import InteractingSLE.Spec.RealContact.OrdLowVisit

/-!
# Node 62.8: real points which a driven path does not visit

For an evolution with force points on both sides, in a stretch `(c, d)` of the positive line on which the weight up to a point
is constant and equal to `q`:
* `evo_miss`: if `q ≥ κ/2 - 2` the path does not visit the stretch;
* `evo_mark`: if `q > -2` and `q > κ/2 - 4` it does not visit the marks of the stretch;
* `evo_low`: if `q ≤ -2` it does not visit the marks of the stretch before the end.
The statements with a left stretch follow by reflection. The first two need a force point at the origin.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Finset
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N62_8Fin

open InteractingSLE InteractingSLE.Supp7.G12

variable {κ : ℝ} {nL nR : ℕ} {xL : Fin nL → ℝ} {xR : Fin nR → ℝ} {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ}
  {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {W B : ℝ≥0 → Ω → ℝ} {VL : Fin nL → ℝ≥0 → Ω → ℝ} {VR : Fin nR → ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞}
  {η : Ω → ℝ≥0 → ℂ} {c d q : ℝ}

/-- The weight up to a point. -/
def upTo {n : ℕ} (x ρ : Fin n → ℝ) (y : ℝ) : ℝ := ∑ i ∈ univ.filter (fun i => x i ≤ y), ρ i

theorem upTo_lt {n : ℕ} {x ρ : Fin n → ℝ} {y : ℝ} (hq : ∀ z ∈ Set.Ioo c d, upTo x ρ z = q) (hy : y ∈ Set.Ioo c d) :
    ∑ i ∈ univ.filter (fun i => x i < y), ρ i = q := by
  classical
  set s : Finset ℝ := insert c ((univ.filter fun i => x i < y).image x) with hs
  have hne : s.Nonempty := insert_nonempty _ _
  have hm : s.max' hne < y := (Finset.max'_lt_iff s hne).2 fun z hz => by
    rcases Finset.mem_insert.1 hz with rfl | hz
    · exact hy.1
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hz
      exact (Finset.mem_filter.1 hi).2
  obtain ⟨z, h1, h2⟩ := exists_between hm
  rw [← hq z ⟨(Finset.le_max' s c (mem_insert_self _ _)).trans_lt h1, h2.trans hy.2⟩]
  refine Finset.sum_congr (Finset.filter_congr fun i _ => ⟨fun h => ?_, fun h => h.trans_lt h2⟩) fun _ _ => rfl
  exact (Finset.le_max' s _ (mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨mem_univ _, h⟩)))).trans h1.le

theorem evo_mark [IsProbabilityMeasure P] (hκ : 0 < κ) (hord : IsOrderedForceWord xL xR)
    (hE : IsIntegratedSLEEvolution κ xL xR ρL ρR P 𝓕 W VL VR B ζ)
    (hη : ∀ᵐ ω ∂P, IsGeneratingTrace (fun t => W t ω) (ζ ω) (η ω)) (h0 : ∃ j, xR j = 0) (hc : 0 < c)
    (hq : ∀ z ∈ Set.Ioo c d, upTo xR ρR z = q) (h1 : -2 < q) (h2 : κ / 2 - 4 < q) :
    ∀ᵐ ω ∂P, ∀ j, xR j ∈ Set.Ioo c d → ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ ζ ω → η ω t ≠ xR j := by
  rw [ae_all_iff]
  intro j
  by_cases hj : xR j ∈ Set.Ioo c d
  · obtain ⟨i, hi⟩ := h0
    have hy := hc.trans hj.1
    filter_upwards [ae_trace_ne_of_rightCovered2 hκ hord hE hη hy
      (by rw [show ∑ i ∈ univ.filter (fun i => xR i ≤ xR j), ρR i = q from hq _ hj]; exact h2)
      ⟨⟨i, by rw [hi]; exact hy⟩, by rw [upTo_lt hq hj]; exact h1⟩] with ω hω _
    exact hω
  · exact Eventually.of_forall fun ω h => absurd h hj

theorem evo_miss [IsProbabilityMeasure P] (hκ : 0 < κ) (hord : IsOrderedForceWord xL xR)
    (hE : IsIntegratedSLEEvolution κ xL xR ρL ρR P 𝓕 W VL VR B ζ)
    (hη : ∀ᵐ ω ∂P, IsGeneratingTrace (fun t => W t ω) (ζ ω) (η ω)) (h0 : ∃ j, xR j = 0) (hc : 0 < c)
    (hq : ∀ z ∈ Set.Ioo c d, upTo xR ρR z = q) (h1 : κ / 2 - 2 ≤ q) :
    ∀ᵐ ω ∂P, ∀ y ∈ Set.Ioo c d, ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ ζ ω → η ω t ≠ y := by
  classical
  have h3 := evo_mark hκ hord hE hη h0 hc hq (by linarith) (by linarith)
  have h4 : ∀ᵐ ω ∂P, ∀ (k : Fin nR) (r : ℚ), (∀ j, xR k < xR j → (r : ℝ) ≤ xR j) → upTo xR ρR (xR k) = q →
      ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ ζ ω → ∀ y ∈ Set.Ioo (xR k) (r : ℝ), η ω t ≠ y := by
    rw [ae_all_iff]; intro k
    rw [ae_all_iff]; intro r
    by_cases hA : ∀ j, xR k < xR j → (r : ℝ) ≤ xR j
    · by_cases hB : upTo xR ρR (xR k) = q
      · filter_upwards [Sec5.GB7aAbove4.gb7aEvol_right_any hκ hord hE hη hA (by
          rw [show ∑ i ∈ univ.filter (fun i => xR i ≤ xR k), ρR i = q from hB]; exact h1)] with ω hω _ _
        exact hω
      · exact Eventually.of_forall fun ω _ h => absurd h hB
    · exact Eventually.of_forall fun ω h => absurd h hA
  filter_upwards [h3, h4] with ω h3 h4 y hy t ht he
  by_cases hm : ∃ j, xR j = y
  · obtain ⟨j, rfl⟩ := hm
    exact h3 j hy t ht he
  · push Not at hm
    obtain ⟨i, hi⟩ := h0
    have hne : (univ.filter fun j => xR j < y).Nonempty :=
      ⟨i, Finset.mem_filter.2 ⟨mem_univ _, by rw [hi]; exact hc.trans hy.1⟩⟩
    obtain ⟨k, hk, hmax⟩ := Finset.exists_max_image _ xR hne
    have hky : xR k < y := (Finset.mem_filter.1 hk).2
    have hsum : upTo xR ρR (xR k) = q := by
      rw [← hq y hy]
      refine Finset.sum_congr (Finset.filter_congr fun j _ => ⟨fun h => h.trans hky.le, fun h => ?_⟩) fun _ _ => rfl
      exact hmax j (Finset.mem_filter.2 ⟨mem_univ _, lt_of_le_of_ne h (hm j)⟩)
    set s : Finset ℝ := insert (y + 1) ((univ.filter fun j => xR k < xR j).image xR) with hs
    have hsne : s.Nonempty := insert_nonempty _ _
    have hym : y < s.min' hsne := (Finset.lt_min'_iff s hsne).2 fun z hz => by
      rcases Finset.mem_insert.1 hz with rfl | hz
      · linarith
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hz
        by_contra hle
        exact absurd (hmax j (Finset.mem_filter.2 ⟨mem_univ _, lt_of_le_of_ne (not_lt.1 hle) (hm j)⟩))
          (not_le.2 (Finset.mem_filter.1 hj).2)
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn hym
    exact h4 k r (fun j hj => hr2.le.trans (Finset.min'_le s _ (mem_insert_of_mem
      (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨mem_univ _, hj⟩))))) hsum t ht y ⟨hky, hr1⟩ he

theorem evo_low (hord : IsOrderedForceWord xL xR)
    (hE : IsIntegratedSLEEvolution κ xL xR ρL ρR P 𝓕 W VL VR B ζ)
    (hη : ∀ᵐ ω ∂P, IsGeneratingTrace (fun t => W t ω) (ζ ω) (η ω)) (hc : 0 < c)
    (hq : ∀ z ∈ Set.Ioo c d, upTo xR ρR z = q) (h1 : q ≤ -2) :
    ∀ᵐ ω ∂P, ∀ j, xR j ∈ Set.Ioo c d → ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ ω → η ω t ≠ xR j := by
  rw [ae_all_iff]
  intro j
  by_cases hj : xR j ∈ Set.Ioo c d
  · filter_upwards [RealContact.OrdLow.ae_trace_ne_of_mark_low hord hE hη (hc.trans hj.1)
      (by rw [show ∑ i ∈ univ.filter (fun i => xR i ≤ xR j), ρR i = q from hq _ hj]; exact h1)] with ω hω _
    exact hω
  · exact Eventually.of_forall fun ω h => absurd h hj

/-! ### The left side -/

/-- The weight up to a point on the left. -/
def upToL {n : ℕ} (x ρ : Fin n → ℝ) (y : ℝ) : ℝ := ∑ i ∈ univ.filter (fun i => -y ≤ x i), ρ i

theorem upTo_neg {n : ℕ} (x ρ : Fin n → ℝ) (y : ℝ) : upTo (-x) ρ y = upToL x ρ y :=
  Finset.sum_congr (Finset.filter_congr fun i _ => by simp only [Pi.neg_apply]; exact neg_le) fun _ _ => rfl

theorem reflect_ne {γ : ℝ≥0 → ℂ} {t : ℝ≥0} {y : ℝ} (h : LP.reflectC (γ t) ≠ ((-y : ℝ) : ℂ)) : γ t ≠ y := fun he => by
  apply h; rw [he]; simp [LP.reflectC]

theorem evo_markL [IsProbabilityMeasure P] (hκ : 0 < κ) (hord : IsOrderedForceWord xL xR)
    (hE : IsIntegratedSLEEvolution κ xL xR ρL ρR P 𝓕 W VL VR B ζ)
    (hη : ∀ᵐ ω ∂P, IsGeneratingTrace (fun t => W t ω) (ζ ω) (η ω)) (h0 : ∃ j, xL j = 0) (hc : 0 < c)
    (hq : ∀ z ∈ Set.Ioo c d, upToL xL ρL z = q) (h1 : -2 < q) (h2 : κ / 2 - 4 < q) :
    ∀ᵐ ω ∂P, ∀ j, -xL j ∈ Set.Ioo c d → ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ ζ ω → η ω t ≠ xL j := by
  have hη' : ∀ᵐ ω ∂P, IsGeneratingTrace (fun t => (-W) t ω) (ζ ω) (fun t => LP.reflectC (η ω t)) := by
    filter_upwards [hη] with ω h using LP.isGeneratingTrace_reflect h
  filter_upwards [evo_mark hκ (isOrderedForceWord_reflect hord) hE.reflect hη' (h0.imp fun j hj => by simp [hj]) hc
    (fun z hz => (upTo_neg _ _ _).trans (hq z hz)) h1 h2] with ω hω j hj t ht
  exact reflect_ne (hω j hj t ht)

theorem evo_missL [IsProbabilityMeasure P] (hκ : 0 < κ) (hord : IsOrderedForceWord xL xR)
    (hE : IsIntegratedSLEEvolution κ xL xR ρL ρR P 𝓕 W VL VR B ζ)
    (hη : ∀ᵐ ω ∂P, IsGeneratingTrace (fun t => W t ω) (ζ ω) (η ω)) (h0 : ∃ j, xL j = 0) (hc : 0 < c)
    (hq : ∀ z ∈ Set.Ioo c d, upToL xL ρL z = q) (h1 : κ / 2 - 2 ≤ q) :
    ∀ᵐ ω ∂P, ∀ y : ℝ, -y ∈ Set.Ioo c d → ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ ζ ω → η ω t ≠ y := by
  have hη' : ∀ᵐ ω ∂P, IsGeneratingTrace (fun t => (-W) t ω) (ζ ω) (fun t => LP.reflectC (η ω t)) := by
    filter_upwards [hη] with ω h using LP.isGeneratingTrace_reflect h
  filter_upwards [evo_miss hκ (isOrderedForceWord_reflect hord) hE.reflect hη' (h0.imp fun j hj => by simp [hj]) hc
    (fun z hz => (upTo_neg _ _ _).trans (hq z hz)) h1] with ω hω y hy t ht
  exact reflect_ne (hω _ hy t ht)

theorem evo_lowL (hord : IsOrderedForceWord xL xR)
    (hE : IsIntegratedSLEEvolution κ xL xR ρL ρR P 𝓕 W VL VR B ζ)
    (hη : ∀ᵐ ω ∂P, IsGeneratingTrace (fun t => W t ω) (ζ ω) (η ω)) (hc : 0 < c)
    (hq : ∀ z ∈ Set.Ioo c d, upToL xL ρL z = q) (h1 : q ≤ -2) :
    ∀ᵐ ω ∂P, ∀ j, -xL j ∈ Set.Ioo c d → ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ ω → η ω t ≠ xL j := by
  have hη' : ∀ᵐ ω ∂P, IsGeneratingTrace (fun t => (-W) t ω) (ζ ω) (fun t => LP.reflectC (η ω t)) := by
    filter_upwards [hη] with ω h using LP.isGeneratingTrace_reflect h
  filter_upwards [evo_low (isOrderedForceWord_reflect hord) hE.reflect hη' hc
    (fun z hz => (upTo_neg _ _ _).trans (hq z hz)) h1] with ω hω j hj t ht
  exact reflect_ne (hω j hj t ht)

end IGBlueprint.Lib.N62_8Fin
