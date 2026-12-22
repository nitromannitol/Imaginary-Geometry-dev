import IGBlueprint.Lib.N29_4FinFlat
import IGBlueprint.Lib.N29_4FinClock
import InteractingSLE.Spec.Sec7.PocketWordLife

/-! # Node 29.4: the capacity clock as a time change -/

set_option autoImplicit false
noncomputable section

open Set Metric Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N29_4Fin

open InteractingSLE InteractingSLE.Restart InteractingSLE.Ito
local notation "QH" => QuantumZipper.H

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 mΩ}
  {X : Ω → HalfPath} {w : Word} {G : Set Ω} {Wb : Ω → ℝ≥0 → ℝ} {e : Ω → ℝ} {M : ℝ} {ω : Ω}
  {J : Set ℝ≥0}

theorem Reg.sub {S S' : Ω → ℝ≥0} {f : Ω → ℝ≥0 → ℝ} (h : Reg P F G S f)
    (hG : MeasurableSet[nullAugmented F P 0] G) (hS' : ST (nullAugmented F P) S')
    (hle : ∀ ω, S' ω ≤ S ω) : Reg P F G S' f where
  meas := measurable_stopped_of_agree (𝓖 := nullAugmented F P) (K := St G S f) (X := fun t ω => f ω t)
    hS' h.meas hG 0 (fun _ hω _ hs => St_eq hω (hs.trans (hle _)))
    (fun ω hω => (h.cont ω hω).mono (Iic_subset_Iic.2 (hle ω)))
  cont ω hω := (h.cont ω hω).mono (Iic_subset_Iic.2 (hle ω))
  bdd := by
    obtain ⟨C, hC⟩ := h.bdd
    exact ⟨C, fun ω hω s hs => hC ω hω s (hs.trans (hle ω))⟩

theorem Fair.sub {S S' : Ω → ℝ≥0} {f : Ω → ℝ≥0 → ℝ} (h : Fair P F G S f)
    (hG : MeasurableSet[nullAugmented F P 0] G) (hS' : ST (nullAugmented F P) S')
    (hle : ∀ ω, S' ω ≤ S ω) : Fair P F G S' f :=
  { h.toReg.sub hG hS' hle with fair := fun θ hθ h1 => h.fair θ hθ fun ω => (h1 ω).trans (hle ω) }

/-- The stopped value at a stopping time is measurable for its σ-algebra. -/
theorem Reg.tc {S : Ω → ℝ≥0} {f : Ω → ℝ≥0 → ℝ} (h : Reg P F G S f) {ρ : ℝ≥0 → Ω → ℝ≥0}
    (hρ : ∀ u, ST (nullAugmented F P) (ρ u)) (hmono : ∀ ω, Monotone fun u => ρ u ω) (u : ℝ≥0) :
    Measurable[N1_1.tcFilt hρ hmono u] fun ω => St G S f (ρ u ω) ω := by
  have h1 := isStronglyProgressive_of_rightContinuous (𝓕 := nullAugmented F P)
    (fun t => (h.meas t).stronglyMeasurable) fun ω t => (h.St_cont ω).continuousWithinAt
  have := measurable_stoppedValue h1 (hρ u)
  rwa [stopped_eq] at this

/-- First time the capacity exceeds `u`, or `J` is reached. -/
def Rh (X : Ω → HalfPath) (G : Set Ω) (J : Set ℝ≥0) (u : ℝ≥0) (ω : Ω) : ℝ≥0 :=
  if ω ∈ G then sInf {t | u < (X ω).cap t ∨ t ∈ J} else 0

/-- On good samples the defining sets are nonempty. -/
def Ends (X : Ω → HalfPath) (G : Set Ω) (J : Set ℝ≥0) : Prop :=
  IsUpperSet J ∧ ∀ ω ∈ G, ∀ u : ℝ≥0, ∃ t, u < (X ω).cap t ∨ t ∈ J

theorem Rh_mono (hJ : Ends X G J) (ω : Ω) : Monotone fun u => Rh X G J u ω := by
  intro u v huv
  unfold Rh
  by_cases hω : ω ∈ G
  · simp only [hω, if_true]
    exact csInf_le_csInf (OrderBot.bddBelow _) (hJ.2 ω hω v) fun t ht =>
      ht.imp (fun h => huv.trans_lt h) id
  · simp only [hω, if_false]; exact le_rfl

theorem Rh_lt_iff (hJ : Ends X G J) (hω : ω ∈ G) {u t : ℝ≥0} :
    Rh X G J u ω < t ↔ ∃ r < t, u < (X ω).cap r ∨ r ∈ J := by
  unfold Rh
  rw [if_pos hω]
  constructor
  · intro h
    obtain ⟨r, hr, hrt⟩ := exists_lt_of_csInf_lt (hJ.2 ω hω u) h
    exact ⟨r, hrt, hr⟩
  · rintro ⟨r, hrt, hr⟩
    exact lt_of_le_of_lt (csInf_le (OrderBot.bddBelow _) (show r ∈ {t | u < (X ω).cap t ∨ t ∈ J} from hr)) hrt

theorem Pre.Rh_st (h : Pre P F X w G Wb e) (hF : F.IsRightContinuous) (hJ : Ends X G J) (u : ℝ≥0) :
    ST (nullAugmented F P) (Rh X G J u) := by
  have hR : (nullAugmented F P).IsRightContinuous := Sec7.PocketWordLife.isRightContinuous_nullAugmented
  refine isStoppingTime_of_measurableSet_lt_of_isRightContinuous fun t => ?_
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  have e1 : {ω | ((Rh X G J u ω : ℝ≥0) : WithTop ℝ≥0) < t} =
      (Gᶜ ∩ {_ω | 0 < t}) ∪ ⋃ r ∈ D ∩ Iio t, G ∩ {ω | u < (X ω).cap r ∨ r ∈ J} := by
    ext ω
    show ((Rh X G J u ω : ℝ≥0) : WithTop ℝ≥0) < t ↔ _
    rw [WithTop.coe_lt_coe]
    by_cases hω : ω ∈ G
    · rw [Rh_lt_iff hJ hω]
      simp only [mem_union, mem_inter_iff, mem_compl_iff, hω, not_true, false_and, false_or, mem_iUnion,
        true_and, mem_Iio, mem_ofPred_eq, exists_prop]
      constructor
      · rintro ⟨r, hrt, hr⟩
        obtain ⟨r', hr'D, hr'⟩ := hDd.exists_between hrt
        refine ⟨r', ⟨hr'D, hr'.2⟩, hr.imp (fun h1 => h1.trans_le (cap_mono (h.val ω hω) hr'.1.le))
          fun h1 => hJ.1 hr'.1.le h1⟩
      · rintro ⟨r, hr, h1⟩
        exact ⟨r, hr.2, h1⟩
    · unfold Rh
      rw [if_neg hω]
      simp [hω]
  rw [e1]
  refine ((h.Gt t).compl.inter (MeasurableSet.const _)).union
    (MeasurableSet.biUnion (hDc.mono inter_subset_left) fun r hr => ?_)
  by_cases hrJ : r ∈ J
  · simp only [hrJ, or_true, ofPred_true, inter_univ]; exact h.Gt t
  · have h1 := (h.mcap r).mono ((nullAugmented F P).mono (le_of_lt hr.2)) le_rfl
    have e2 : G ∩ {ω | u < (X ω).cap r ∨ r ∈ J} =
        G ∩ (fun ω => if ω ∈ G then ((X ω).cap r : ℝ) else 0) ⁻¹' Ioi (u : ℝ) := by
      ext ω
      by_cases hω : ω ∈ G <;> simp [hω, hrJ]
    rw [e2]
    exact (h.Gt t).inter (h1 measurableSet_Ioi)

/-- **The clock runs at unit speed** up to `s`. -/
theorem cap_Rh (hJ : Ends X G J) (hω : ω ∈ G) (ha : (X ω).valid) {s : ℝ≥0} (hs : ∀ t ∈ J, s ≤ t)
    (u : ℝ≥0) : (X ω).cap (min (Rh X G J u ω) s) = min u ((X ω).cap s) := by
  set ρ := Rh X G J u ω with hρ
  rcases lt_or_ge u ((X ω).cap s) with hlt | hge
  · have hle : ∀ t < ρ, (X ω).cap t ≤ u := fun t ht => by
      by_contra h1
      exact absurd ((Rh_lt_iff hJ hω (t := ρ)).2 ⟨t, ht, Or.inl (not_le.1 h1)⟩) (lt_irrefl _)
    have h1 : (X ω).cap ρ ≤ u := by
      rcases eq_or_lt_of_le (zero_le (a := ρ)) with h0 | h0
      · rw [← h0, cap_zero ha]; exact zero_le
      · have : (𝓝[<] ρ).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, h0⟩
        have h5 : Tendsto (X ω).cap (𝓝[<] ρ) (𝓝 ((X ω).cap ρ)) :=
          ((cap_cont ha).tendsto ρ).mono_left nhdsWithin_le_nhds
        have h6 : ∀ᶠ t in 𝓝[<] ρ, (X ω).cap t ≤ u := by
          filter_upwards [self_mem_nhdsWithin] with t ht using hle t ht
        exact le_of_tendsto h5 h6
    have h2 : ρ < s := by
      by_contra h3
      exact absurd (hlt.trans_le (cap_mono ha (not_lt.1 h3))) (not_lt.2 h1)
    have h3 : u ≤ (X ω).cap ρ := by
      refine ge_of_tendsto (((cap_cont ha).tendsto ρ).mono_left (nhdsWithin_le_nhds (s := Ioi ρ))) ?_
      filter_upwards [Ioo_mem_nhdsGT h2] with t ht
      obtain ⟨r, hr, h4⟩ := (Rh_lt_iff hJ hω (u := u)).1 ht.1
      rcases h4 with h4 | h4
      · exact h4.le.trans (cap_mono ha hr.le)
      · exact absurd (hs r h4) (not_le.2 (hr.trans ht.2))
    rw [min_eq_left h2.le, min_eq_left hlt.le]
    exact le_antisymm h1 h3
  · have h1 : s ≤ ρ := by
      by_contra h2
      obtain ⟨r, hr, h3⟩ := (Rh_lt_iff hJ hω).1 (not_le.1 h2)
      rcases h3 with h3 | h3
      · exact absurd (h3.trans_le (cap_mono ha hr.le)) (not_lt.2 hge)
      · exact absurd (hs r h3) (not_le.2 hr)
    rw [min_eq_right h1, min_eq_right hge]

/-- `s ≤ ρ_u` says that the capacity at `s` is at most `u`. -/
theorem le_Rh_iff (hJ : Ends X G J) (hω : ω ∈ G) (ha : (X ω).valid) {s : ℝ≥0} (hs : ∀ t ∈ J, s ≤ t)
    (u : ℝ≥0) : s ≤ Rh X G J u ω ↔ (X ω).cap s ≤ u := by
  constructor
  · intro h
    have := cap_Rh hJ hω ha hs u
    rw [min_eq_right h] at this
    rw [this]; exact min_le_left _ _
  · intro h
    by_contra h2
    obtain ⟨r, hr, h3⟩ := (Rh_lt_iff hJ hω).1 (not_le.1 h2)
    rcases h3 with h3 | h3
    · exact absurd (h3.trans_le (cap_mono ha hr.le)) (not_lt.2 h)
    · exact absurd (hs r h3) (not_le.2 hr)

/-- A flat process in the clock is continuous. -/
theorem clock_cont (hJ : Ends X G J) (hω : ω ∈ G) (ha : (X ω).valid) {s : ℝ≥0} (hs : ∀ t ∈ J, s ≤ t)
    {f : ℝ≥0 → ℝ} (hf : ContinuousOn f (Iic s))
    (hfl : ∀ r t, (X ω).cap r = (X ω).cap t → f r = f t) :
    Continuous fun u : ℝ≥0 => f (min (Rh X G J u ω) s) := by
  have h1 := hat_cont ha hfl hf
  have h2 : (fun u : ℝ≥0 => f (min (Rh X G J u ω) s)) =
      fun u : ℝ≥0 => f (inv (X ω) ((min u ((X ω).cap s) : ℝ≥0) : ℝ).toNNReal) := by
    funext u
    rw [Real.toNNReal_coe, ← cap_Rh hJ hω ha hs u, hat_eq hfl]
  rw [h2]
  exact h1.comp_continuous (NNReal.continuous_coe.comp (continuous_id.min continuous_const)) fun u =>
    ⟨NNReal.coe_nonneg _, by exact_mod_cast min_le_right _ _⟩

end IGBlueprint.Lib.N29_4Fin
