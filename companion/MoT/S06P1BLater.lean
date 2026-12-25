import MoT.S06P1BShift
import MoT.S06P1

/-!
# 6.P1b: what a later stopping time knows of an earlier one (text 09-marks 162 to 163, 251 to 253)

Prefix `S06P1B`. (a) `measurable_stop₂` for `Exploration.shift`. (b) On `x < n` the field in the chart
of `σ` is read at any time `q ∈ [σ, τ]` of the same gap at which the cut has moved by at least `n` (`readBack`); if the gap has ended by `τ`
there is such a `q` in a countable dense set, since the cut runs to `+∞`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S06P1B

open Anc6 Sk06 S06P1 S05M6

variable {γ w : ℝ} {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {𝒢 : Filtration ℝ≥0 mΩ} {D : ℝ≥0 → Ω → ℝ} {S : ℕ → Ω → ℝ≥0} {H : ℝ≥0 → Ω → Fld quantumStrip} {pos : ℝ≥0 → Ω → ℝ}
  {σ τ : Ω → WithTop ℝ≥0}

/-- The displacement between the cuts `s` and `t`, if they are in one gap. -/
def disp (D : ℝ≥0 → Ω → ℝ) (S : ℕ → Ω → ℝ≥0) (pos : ℝ≥0 → Ω → ℝ) (s t : ℝ≥0) (ω : Ω) : Option ℝ :=
  if Together D S ω s t then some (pos t ω - pos s ω) else none

/-- The displacement from `σ` to `τ`. -/
def dispAt (D : ℝ≥0 → Ω → ℝ) (S : ℕ → Ω → ℝ≥0) (pos : ℝ≥0 → Ω → ℝ) (σ τ : Ω → WithTop ℝ≥0) (ω : Ω) : Option ℝ :=
  if σ ω ≤ τ ω ∧ τ ω ≠ ⊤ then disp D S pos (tm σ ω) (tm τ ω) ω else none

theorem measurable_dispAt (E : Exploration γ w P 𝒢 D S H pos) (hσ : IsStoppingTime (plus P 𝒢) σ) (hτ : IsStoppingTime (plus P 𝒢) τ) :
    Measurable[hτ.measurableSpace] (dispAt D S pos σ τ) :=
  measurable_stop₂ hσ hτ (Prog₂.mono (le_plus P 𝒢) E.shift) none

theorem measurableSet_none {α : Type} [MeasurableSpace α] : MeasurableSet ({none} : Set (Option α)) :=
  MeasurableSpace.measurableSet_generateFrom (Or.inl rfl)

theorem measurableSet_some {α : Type} [MeasurableSpace α] {B : Set α} (hB : MeasurableSet B) : MeasurableSet (some '' B) :=
  MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨B, hB, rfl⟩)

theorem measurable_some' {α : Type} [MeasurableSpace α] : Measurable (some : α → Option α) := by
  refine measurable_generateFrom ?_
  rintro _ (rfl | ⟨B, hB, rfl⟩)
  · convert MeasurableSet.empty; ext x; simp
  · rwa [preimage_image_eq _ (Option.some_injective _)]

/-- The event that the gap of `σ` has ended by the time `τ`. -/
def Ended (D : ℝ≥0 → Ω → ℝ) (S : ℕ → Ω → ℝ≥0) (σ τ : Ω → WithTop ℝ≥0) : Set Ω :=
  {ω | ω ∈ Legal D S σ ∧ ∃ s : ℝ≥0, σ ω ≤ s ∧ s ≤ τ ω ∧ D s ω = 0}

omit mΩ in
theorem coe_tm {ω : Ω} (h : σ ω ≠ ⊤) : ((tm σ ω : ℝ≥0) : WithTop ℝ≥0) = σ ω := by
  unfold tm
  cases h' : σ ω with
  | top => exact absurd h' h
  | coe x => rfl

/-- The event is known at `τ`. -/
theorem ended_eq (E : Exploration γ w P 𝒢 D S H pos) (hσ : IsStoppingTime (plus P 𝒢) σ) (hτ : IsStoppingTime (plus P 𝒢) τ) :
    ∃ A : Set Ω, MeasurableSet[hτ.measurableSpace] A ∧ ∀ᵐ ω ∂P, ω ∈ Ended D S σ τ ↔ ω ∈ A := by
  refine ⟨(Legal D S σ ∩ {ω | σ ω ≤ τ ω}) ∩ dispAt D S pos σ τ ⁻¹' {none},
    MeasurableSet.inter (measurableSet_le_time hσ hτ (measurableSet_legal E hσ)) (measurable_dispAt E hσ hτ measurableSet_none), ?_⟩
  filter_upwards [E.nonneg, E.zero, E.exhaust] with ω hn hz hex
  constructor
  · rintro ⟨hL, s, h1, h2, h3⟩
    refine ⟨⟨hL, h1.trans h2⟩, ?_⟩
    show dispAt D S pos σ τ ω = none
    unfold dispAt disp
    split_ifs with h4 h5
    · exfalso
      rw [← coe_tm hL.1, WithTop.coe_le_coe] at h1
      rw [← coe_tm h4.2, WithTop.coe_le_coe] at h2
      exact (h5.2 s (Icc_subset_uIcc ⟨h1, h2⟩)).ne' h3
    · rfl
    · rfl
  · rintro ⟨⟨hL, h1⟩, h2⟩
    replace h1 : σ ω ≤ τ ω := h1
    replace h2 : dispAt D S pos σ τ ω = none := h2
    refine ⟨hL, ?_⟩
    by_cases ht : τ ω = ⊤
    · obtain ⟨j, hj⟩ := hex (tm σ ω)
      exact ⟨S j ω, by rw [← coe_tm hL.1]; exact WithTop.coe_le_coe.2 hj, by rw [ht]; exact le_top, hz j⟩
    · unfold dispAt disp at h2
      rw [ite_eq_left ⟨h1, ht⟩] at h2
      have h3 : ¬ Together D S ω (tm σ ω) (tm τ ω) := fun h => by rw [ite_eq_left h] at h2; exact Option.some_ne_none _ h2
      have h4 : tm σ ω ≤ tm τ ω := by rwa [← WithTop.coe_le_coe, coe_tm hL.1, coe_tm ht]
      have h5 : ∃ r ∈ uIcc (tm σ ω) (tm τ ω), ¬ 0 < D r ω := by
        by_contra h
        push Not at h
        exact h3 ⟨by rw [min_eq_left h4]; exact hL.2.1, h⟩
      obtain ⟨r, hr, h6⟩ := h5
      rw [uIcc_of_le h4] at hr
      exact ⟨r, by rw [← coe_tm hL.1]; exact WithTop.coe_le_coe.2 hr.1, by rw [← coe_tm ht]; exact WithTop.coe_le_coe.2 hr.2,
        le_antisymm (not_lt.1 h6) (hn r)⟩

/-- If the gap of `σ` ends by `τ`, the cut moves by more than `n` before some time `q` of a given dense sequence, still in the gap. -/
theorem exists_time (E : Exploration γ w P 𝒢 D S H pos) : ∀ᵐ ω ∂P, ω ∈ Ended D S σ τ → ∀ n : ℕ, ∃ i : ℕ,
    σ ω ≤ TopologicalSpace.denseSeq ℝ≥0 i ∧ TopologicalSpace.denseSeq ℝ≥0 i ≤ τ ω ∧
      Together D S ω (tm σ ω) (TopologicalSpace.denseSeq ℝ≥0 i) ∧ (n : ℝ) ≤ pos (TopologicalSpace.denseSeq ℝ≥0 i) ω - pos (tm σ ω) ω := by
  filter_upwards [E.cont, E.nonneg, E.zero, E.exhaust, E.cut] with ω hc hn hz hex hcut hω n
  obtain ⟨hL, s, h1, h2, h3⟩ := hω
  obtain ⟨g, hg⟩ := exists_gap hc hz hex hL.2.1 hL.2.2
  have hpos : ∀ r ∈ Ioo g.1.1 g.1.2, 0 < D r ω := fun r hr => lt_of_le_of_ne (hn r) fun h => g.2.1.empty r hr h.symm
  rw [← coe_tm hL.1, WithTop.coe_le_coe] at h1
  have hbs : g.1.2 ≤ s := by
    by_contra h
    exact (hpos s ⟨hg.1.trans_le h1, not_le.1 h⟩).ne' h3
  obtain ⟨-, hmono, hsurj⟩ := hcut g
  obtain ⟨t, ht, hpt⟩ := (hsurj.symm ▸ mem_univ (pos (tm σ ω) ω + n) : pos (tm σ ω) ω + n ∈ (fun t => pos t ω) '' Ioo g.1.1 g.1.2)
  replace hpt : pos t ω = pos (tm σ ω) ω + n := hpt
  have hst : tm σ ω ≤ t := (hmono.le_iff_le hg ht).1 (by show pos _ ω ≤ pos _ ω; rw [hpt]; exact le_add_of_nonneg_right (Nat.cast_nonneg n))
  obtain ⟨_, ⟨i, rfl⟩, hi⟩ := (TopologicalSpace.denseRange_denseSeq ℝ≥0).exists_between ht.2
  set q := TopologicalSpace.denseSeq ℝ≥0 i
  have hq : q ∈ Ioo g.1.1 g.1.2 := ⟨ht.1.trans hi.1, hi.2⟩
  refine ⟨i, ?_, (WithTop.coe_le_coe.2 (hi.2.le.trans hbs)).trans h2, ⟨?_, fun r hr => hpos r (ordConnected_Ioo.uIcc_subset hg hq hr)⟩, ?_⟩
  · rw [← coe_tm hL.1]; exact WithTop.coe_le_coe.2 (hst.trans hi.1.le)
  · rw [min_eq_left (hst.trans hi.1.le)]; exact hL.2.1
  · have h4 : pos t ω < pos q ω := hmono ht hq hi.1
    rw [hpt] at h4; linarith

/-- What is read at the time `q` of the field on `x < n` in the chart of `σ`. -/
def seenAt (D : ℝ≥0 → Ω → ℝ) (S : ℕ → Ω → ℝ≥0) (H : ℝ≥0 → Ω → Fld quantumStrip) (pos : ℝ≥0 → Ω → ℝ) (σ : Ω → WithTop ℝ≥0)
    (n : ℕ) (q : ℝ≥0) (ω : Ω) : Fld (upTo n) :=
  readBack n (((if S 0 ω ≤ q ∧ 0 < D q ω then some (restrictField leftStrip (H q ω)) else none : Option (Fld leftStrip)).elim 0 id),
    (dispAt D S pos σ (fun _ => q) ω).elim 0 id)

/-- The event that `σ ≤ q` are in one gap, and the cut has moved by at least `n`. -/
def FarBy (D : ℝ≥0 → Ω → ℝ) (S : ℕ → Ω → ℝ≥0) (pos : ℝ≥0 → Ω → ℝ) (σ : Ω → WithTop ℝ≥0) (n : ℕ) (q : ℝ≥0) : Set Ω :=
  dispAt D S pos σ (fun _ => q) ⁻¹' (some '' Ici (n : ℝ))

theorem measurable_dispAt_const (E : Exploration γ w P 𝒢 D S H pos) (hσ : IsStoppingTime (plus P 𝒢) σ) (q : ℝ≥0) :
    Measurable[plus P 𝒢 q] (dispAt D S pos σ fun _ => q) := by
  have h := measurable_dispAt E hσ (isStoppingTime_const (plus P 𝒢) q)
  rwa [IsStoppingTime.measurableSpace_const] at h

theorem measurable_seenAt (E : Exploration γ w P 𝒢 D S H pos) (hσ : IsStoppingTime (plus P 𝒢) σ) (n : ℕ) (q : ℝ≥0) :
    Measurable[plus P 𝒢 q] (seenAt D S H pos σ n q) := by
  have h1 : Measurable[plus P 𝒢 q] fun ω => if S 0 ω ≤ q ∧ 0 < D q ω then some (restrictField leftStrip (H q ω)) else none := by
    have h2 : @Measurable Ω (Iic q × Ω) (𝒢 q) (@Prod.instMeasurableSpace _ _ inferInstance (𝒢 q)) fun ω => (⟨q, self_mem_Iic⟩, ω) :=
      @Measurable.prodMk _ (𝒢 q) _ _ _ (𝒢 q) _ _ (@measurable_const (Iic q) Ω _ (𝒢 q) ⟨q, self_mem_Iic⟩) (@measurable_id _ (𝒢 q))
    exact ((E.left q).comp h2).mono (le_plus P 𝒢 q) le_rfl
  exact (measurable_readBack n).comp (((measurable_elim 0 measurable_id).comp h1).prodMk
    ((measurable_elim 0 measurable_id).comp (measurable_dispAt_const E hσ q)))

/-- On this event the reading is right. -/
theorem seenAt_eq (E : Exploration γ w P 𝒢 D S H pos) : ∀ᵐ ω ∂P, ∀ (n : ℕ) (q : ℝ≥0), ω ∈ FarBy D S pos σ n q →
    seenAt D S H pos σ n q ω = restrictField (upTo n) (cutField H σ ω) := by
  filter_upwards [E.chart] with ω hch n q hω
  obtain ⟨d, hd, hdd⟩ := hω
  replace hdd : dispAt D S pos σ (fun _ => q) ω = some d := hdd.symm
  have h0 := hdd
  unfold dispAt disp at h0
  split_ifs at h0 with h1 h2
  rw [show tm (fun _ : Ω => (q : WithTop ℝ≥0)) ω = q from rfl] at h0 h2
  have h3 : S 0 ω ≤ q ∧ 0 < D q ω := ⟨h2.1.trans (min_le_right _ _), h2.2 q right_mem_uIcc⟩
  unfold seenAt
  rw [hdd, ite_eq_left h3, hch _ _ h2, Option.some.inj h0]
  exact readBack_eq n hd _

/-- The complete field of the gap of `σ`, on `x < n`, is known at `τ` if the gap has ended. -/
theorem star_ended (E : Exploration γ w P 𝒢 D S H pos) (hσ : IsStoppingTime (plus P 𝒢) σ) (hτ : IsStoppingTime (plus P 𝒢) τ) (n : ℕ) :
    Measurable[star hτ.measurableSpace P] fun ω =>
      restrictField (upTo n) (if ω ∈ Ended D S σ τ then cutField H σ ω else 0) := by
  obtain ⟨A, hA, hAe⟩ := ended_eq E hσ hτ
  intro B hB
  let q : ℕ → ℝ≥0 := TopologicalSpace.denseSeq ℝ≥0
  refine ⟨(Aᶜ ∩ {_ω | restrictField (upTo n) (0 : Fld quantumStrip) ∈ B}) ∪ (A ∩ ⋃ i, (FarBy D S pos σ n (q i) ∩ seenAt D S H pos σ n (q i) ⁻¹' B) ∩
    {ω | (q i : WithTop ℝ≥0) ≤ τ ω}), ?_, ?_⟩
  · refine MeasurableSet.union (MeasurableSet.inter hA.compl (MeasurableSet.const _)) (MeasurableSet.inter hA (MeasurableSet.iUnion fun i =>
      measurableSet_before hτ (q i) (MeasurableSet.inter ?_ (measurable_seenAt E hσ n (q i) hB))))
    exact measurable_dispAt_const E hσ (q i) (measurableSet_some measurableSet_Ici)
  · filter_upwards [hAe, exists_time (σ := σ) (τ := τ) E, seenAt_eq (σ := σ) E] with ω h1 h2 h3
    refine propext ?_
    show restrictField (upTo n) (if ω ∈ Ended D S σ τ then cutField H σ ω else 0) ∈ B ↔ _
    by_cases hω : ω ∈ Ended D S σ τ
    · rw [ite_eq_left hω]
      constructor
      · intro hb
        obtain ⟨i, a1, a2, a3, a4⟩ := h2 hω n
        have hf : ω ∈ FarBy D S pos σ n (q i) := by
          refine ⟨_, a4, ?_⟩
          show _ = dispAt D S pos σ (fun _ => (q i : WithTop ℝ≥0)) ω
          unfold dispAt disp
          rw [ite_eq_left ⟨a1, WithTop.coe_ne_top⟩]
          exact (ite_eq_left a3).symm
        exact Or.inr ⟨h1.1 hω, mem_iUnion.2 ⟨i, ⟨hf, by show seenAt D S H pos σ n (q i) ω ∈ B; rw [h3 n _ hf]; exact hb⟩, a2⟩⟩
      · rintro (⟨h, -⟩ | ⟨-, h⟩)
        · exact absurd (h1.1 hω) h
        · obtain ⟨i, ⟨hf, hb⟩, -⟩ := mem_iUnion.1 h
          rw [← h3 n _ hf]; exact hb
    · rw [ite_eq_right hω]
      have h4 : ω ∉ A := fun h => hω (h1.2 h)
      exact ⟨fun h => Or.inl ⟨h4, h⟩, fun h => h.elim (fun h => h.2) fun h => absurd h.1 h4⟩

/-- **6.P1b, what a later stopping time knows of an earlier one.** (a) The displacement between two cuts in one gap is known at the
later one. (b) If the gap of `σ` has ended by the time `τ` then its complete field, in the chart of `σ`, is known at `τ`. -/
theorem later_stop {γ w : ℝ} {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {𝒢 : Filtration ℝ≥0 mΩ} {D : ℝ≥0 → Ω → ℝ} {S : ℕ → Ω → ℝ≥0} {H : ℝ≥0 → Ω → Fld quantumStrip} {pos : ℝ≥0 → Ω → ℝ} (E : Exploration γ w P 𝒢 D S H pos) {σ τ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime (plus P 𝒢) σ) (hτ : IsStoppingTime (plus P 𝒢) τ) :
    (∃ f : Ω → Option ℝ, Measurable[hτ.measurableSpace] f ∧ ∀ᵐ ω ∂P, f ω =
      if ω ∈ Legal D S σ ∧ τ ω ≠ ⊤ ∧ σ ω ≤ τ ω ∧ Together D S ω (tm σ ω) (tm τ ω) then some (pos (tm τ ω) ω - pos (tm σ ω) ω) else none) ∧
    ∃ g : Ω → Option (Fld quantumStrip), Measurable[hτ.measurableSpace] g ∧ ∀ᵐ ω ∂P, g ω =
      if ω ∈ Legal D S σ ∧ ∃ s : ℝ≥0, σ ω ≤ s ∧ s ≤ τ ω ∧ D s ω = 0 then some (cutField H σ ω) else none := by
  refine ⟨⟨dispAt D S pos σ τ, measurable_dispAt E hσ hτ, ae_of_all _ fun ω => ?_⟩, ?_⟩
  · unfold dispAt disp
    by_cases h1 : σ ω ≤ τ ω ∧ τ ω ≠ ⊤
    · by_cases h2 : Together D S ω (tm σ ω) (tm τ ω)
      · have h3 : σ ω ≠ ⊤ := fun h => h1.2 (top_le_iff.1 (h ▸ h1.1))
        have h4 : ω ∈ Legal D S σ := ⟨h3, h2.1.trans (min_le_left _ _), h2.2 _ left_mem_uIcc⟩
        rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left ⟨h4, h1.2, h1.1, h2⟩]
      · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right fun h => h2 h.2.2.2]
    · rw [ite_eq_right h1, ite_eq_right fun h => h1 ⟨h.2.2.1, h.2.1⟩]
  · obtain ⟨A, hA, hAe⟩ := ended_eq E hσ hτ
    obtain ⟨G, hG, hGe⟩ := knownBy_of_star (@measurable_of_upTo Ω (star hτ.measurableSpace P)
      (fun ω => if ω ∈ Ended D S σ τ then cutField H σ ω else 0) (star_ended E hσ hτ))
    refine ⟨fun ω => if ω ∈ A then some (G ω) else none,
      Measurable.ite hA (measurable_some'.comp hG) (@measurable_const _ _ _ hτ.measurableSpace _), ?_⟩
    filter_upwards [hAe, hGe] with ω h1 h2
    by_cases hω : ω ∈ Ended D S σ τ
    · rw [ite_eq_left hω] at h2
      refine (ite_eq_left (h1.1 hω)).trans (Eq.trans ?_ (ite_eq_left (show ω ∈ Legal D S σ ∧ _ from hω)).symm)
      rw [h2]
    · exact (ite_eq_right fun h => hω (h1.2 h)).trans (ite_eq_right (show ¬(ω ∈ Legal D S σ ∧ _) from hω)).symm

end MoT.S06P1B
