import IGBlueprint.Lib.N47_2FinLawSpl
import IGBlueprint.Lib.N1_1LiftMeas

/-!
# Node 47.2, step `LawStep`: Borel conditions on all times

`meas_impl`, `meas_open`: conditions on all times of `[0, 1)` for functions which are continuous in the time are read at rational times.
`meas_eval`: the value of a random continuous map at a random point.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology TopologicalSpace
open scoped Real

namespace IGBlueprint.Lib.N47_2FinLaw

variable {Ω : Type} [MeasurableSpace Ω] {G : Set Ω}

/-- The times `1 - 1 / (m + 1)`. -/
def tm (m : ℕ) : ℝ := 1 - 1 / ((m : ℝ) + 1)

theorem tm_lt (m : ℕ) : tm m < 1 := by
  have : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
  unfold tm; linarith

theorem exists_tm {r : ℝ} (hr : r < 1) : ∃ m, r < tm m := by
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.2 hr)
  exact ⟨m, by unfold tm; linarith⟩

/-- **An implication at all times**: where `d` vanishes, `g` vanishes. -/
theorem meas_impl (hG : MeasurableSet G) {δ g : Ω → ℝ → ℝ} (md : ∀ r, Measurable fun ω => δ ω r) (mg : ∀ r, Measurable fun ω => g ω r)
    (cd : ∀ ω ∈ G, ContinuousOn (δ ω) (Ico 0 1)) (cg : ∀ ω ∈ G, ContinuousOn (g ω) (Ico 0 1)) :
    MeasurableSet {ω | ω ∈ G ∧ ∀ r ∈ Ico (0 : ℝ) 1, δ ω r ≤ 0 → g ω r ≤ 0} := by
  have e : {ω | ω ∈ G ∧ ∀ r ∈ Ico (0 : ℝ) 1, δ ω r ≤ 0 → g ω r ≤ 0} = G ∩ ⋂ m : ℕ, ⋂ n : ℕ, ⋃ k : ℕ, ⋂ p : ℚ,
      {ω | (p : ℝ) ∈ Icc 0 (tm m) → δ ω p < 1 / ((k : ℝ) + 1) → g ω p ≤ 1 / ((n : ℝ) + 1)} := by
    ext ω
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_iUnion]
    refine and_congr_right fun hω => ⟨fun h m n => ?_, fun h r hr hd => ?_⟩
    · have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have hsub : Icc 0 (tm m) ⊆ Ico (0 : ℝ) 1 := fun x hx => ⟨hx.1, hx.2.trans_lt (tm_lt m)⟩
      have hK : IsCompact (Icc 0 (tm m) ∩ g ω ⁻¹' Ici (1 / ((n : ℝ) + 1))) :=
        isCompact_Icc.of_isClosed_subset (((cg ω hω).mono hsub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) inter_subset_left
      rcases (Icc 0 (tm m) ∩ g ω ⁻¹' Ici (1 / ((n : ℝ) + 1))).eq_empty_or_nonempty with h0 | h0
      · refine ⟨0, fun p hp _ => ?_⟩
        by_contra h1
        have : (p : ℝ) ∈ Icc 0 (tm m) ∩ g ω ⁻¹' Ici (1 / ((n : ℝ) + 1)) := ⟨hp, (not_le.1 h1).le⟩
        rw [h0] at this; exact this
      · obtain ⟨r, hr, hmin⟩ := hK.exists_isMinOn h0 (((cd ω hω).mono hsub).mono inter_subset_left)
        have h1 : 0 < δ ω r := by
          by_contra h2
          exact absurd (h r (hsub hr.1) (not_lt.1 h2)) (not_le.2 (hn.trans_le hr.2))
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt h1
        refine ⟨k, fun p hp hd => ?_⟩
        by_contra h2
        have h3 : (p : ℝ) ∈ Icc 0 (tm m) ∩ g ω ⁻¹' Ici (1 / ((n : ℝ) + 1)) := ⟨hp, (not_le.1 h2).le⟩
        have h4 : δ ω r ≤ δ ω p := hmin h3
        linarith
    · by_contra h1
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (not_le.1 h1)
      obtain ⟨m, hm⟩ := exists_tm hr.2
      obtain ⟨k, hk⟩ := h m n
      have hk0 : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      have e1 : ∀ᶠ x in 𝓝[Ico 0 1] r, δ ω x < 1 / ((k : ℝ) + 1) := (cd ω hω r hr).eventually_lt_const (hd.trans_lt hk0)
      have e2 : ∀ᶠ x in 𝓝[Ico 0 1] r, 1 / ((n : ℝ) + 1) < g ω x := (cg ω hω r hr).eventually_const_lt hn
      have e3 : ∀ᶠ x in 𝓝[>] r, δ ω x < 1 / ((k : ℝ) + 1) ∧ 1 / ((n : ℝ) + 1) < g ω x ∧ x ∈ Ioo r (tm m) := by
        have h5 : 𝓝[>] r ≤ 𝓝[Ico 0 1] r := by
          rw [← nhdsWithin_Ioo_eq_nhdsGT hr.2]
          exact nhdsWithin_mono _ fun x hx => ⟨hr.1.trans hx.1.le, hx.2⟩
        exact ((e1.and e2).filter_mono h5).and (Ioo_mem_nhdsGT hm) |>.mono fun x hx => ⟨hx.1.1, hx.1.2, hx.2⟩
      obtain ⟨b, hb, h6⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 e3
      obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn (show r < b from hb)
      obtain ⟨h7, h8, h9⟩ := h6 ⟨hp1, hp2⟩
      exact absurd (hk p ⟨hr.1.trans h9.1.le, h9.2.le⟩ h7) (not_le.2 h8)
  rw [e]
  refine hG.inter (MeasurableSet.iInter fun m => MeasurableSet.iInter fun n => MeasurableSet.iUnion fun k => MeasurableSet.iInter fun p => ?_)
  by_cases hp : (p : ℝ) ∈ Icc 0 (tm m)
  · simp only [hp, true_imp_iff]
    exact (measurableSet_lt (md p) measurable_const).compl.union (measurableSet_le (mg p) measurable_const) |>.congr (by
      ext ω; simp only [mem_union, mem_compl_iff, mem_ofPred_eq]; tauto)
  · simp only [hp, false_imp_iff]; exact MeasurableSet.univ

/-- **A strict inequality at all times.** -/
theorem meas_open (hG : MeasurableSet G) {g : Ω → ℝ → ℝ} (mg : ∀ r, Measurable fun ω => g ω r)
    (cg : ∀ ω ∈ G, ContinuousOn (g ω) (Ico 0 1)) : MeasurableSet {ω | ω ∈ G ∧ ∀ r ∈ Ico (0 : ℝ) 1, 0 < g ω r} := by
  refine (meas_impl hG mg (g := fun _ _ => 1) (fun _ => measurable_const) cg fun _ _ => continuousOn_const).congr ?_
  ext ω
  refine and_congr_right fun _ => forall₂_congr fun r _ => ⟨fun h => ?_, fun h h1 => absurd h (not_lt.2 h1)⟩
  by_contra h1
  exact absurd (h (not_lt.1 h1)) (by norm_num)

/-- **An implication at all times, read where `δ` is positive.** -/
theorem meas_pos (hG : MeasurableSet G) {δ g : Ω → ℝ → ℝ} (md : ∀ r, Measurable fun ω => δ ω r) (mg : ∀ r, Measurable fun ω => g ω r)
    (cd : ∀ ω ∈ G, ContinuousOn (δ ω) (Ico 0 1)) (cg : ∀ ω ∈ G, ∀ r ∈ Ico (0 : ℝ) 1, 0 < δ ω r → ContinuousWithinAt (g ω) (Ico 0 1) r) :
    MeasurableSet {ω | ω ∈ G ∧ ∀ r ∈ Ico (0 : ℝ) 1, 0 < δ ω r → g ω r ≤ 0} := by
  have e : {ω | ω ∈ G ∧ ∀ r ∈ Ico (0 : ℝ) 1, 0 < δ ω r → g ω r ≤ 0} = G ∩ ⋂ p : ℚ,
      {ω | (p : ℝ) ∈ Ico (0 : ℝ) 1 → 0 < δ ω p → g ω p ≤ 0} := by
    ext ω
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter]
    refine and_congr_right fun hω => ⟨fun h p hp hd => h p hp hd, fun h r hr hd => ?_⟩
    by_contra h1
    have e1 : ∀ᶠ x in 𝓝[Ico 0 1] r, 0 < δ ω x := (cd ω hω r hr).eventually_const_lt hd
    have e2 : ∀ᶠ x in 𝓝[Ico 0 1] r, 0 < g ω x := (cg ω hω r hr hd).eventually_const_lt (not_le.1 h1)
    have h5 : 𝓝[>] r ≤ 𝓝[Ico 0 1] r := by
      rw [← nhdsWithin_Ioo_eq_nhdsGT hr.2]
      exact nhdsWithin_mono _ fun x hx => ⟨hr.1.trans hx.1.le, hx.2⟩
    obtain ⟨b, hb, h6⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 (((e1.and e2).filter_mono h5).and (Ioo_mem_nhdsGT hr.2))
    obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn (show r < b from hb)
    obtain ⟨⟨h7, h8⟩, h9⟩ := h6 ⟨hp1, hp2⟩
    exact absurd (h p ⟨hr.1.trans h9.1.le, h9.2⟩ h7) (not_le.2 h8)
  rw [e]
  refine hG.inter (MeasurableSet.iInter fun p => ?_)
  by_cases hp : (p : ℝ) ∈ Ico (0 : ℝ) 1
  · simp only [hp, true_imp_iff]
    exact (measurableSet_lt measurable_const (md p)).compl.union (measurableSet_le (mg p) measurable_const) |>.congr (by
      ext ω; simp only [mem_union, mem_compl_iff, mem_ofPred_eq]; tauto)
  · simp only [hp, false_imp_iff]; exact MeasurableSet.univ

open Classical in
/-- **The value of a random map at a random point.** -/
theorem meas_eval {A T Y : Type} [TopologicalSpace A] [SecondCountableTopology A] [MeasurableSpace A] [BorelSpace A] [LocallyCompactSpace A]
    [TopologicalSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y] [MeasurableSpace T] {S : Set T}
    (hS : MeasurableSet S) {j : S → A} (hj : Measurable j) {φ : Ω → C(A, Y)} (hφ : Measurable φ) {a : Ω → T} (ha : Measurable a) (y : Y) : Measurable fun ω => if h : a ω ∈ S then φ ω (j ⟨a ω, h⟩) else y := by
  have h1 : Measurable fun q : C(A, Y) × A => q.1 q.2 := (ContinuousEval.continuous_eval (F := C(A, Y)) (X := A) (Y := Y)).measurable
  have h2 : Measurable fun ω : a ⁻¹' S => φ ω.1 (j ⟨a ω.1, ω.2⟩) := ?_
  · exact Measurable.dite (s := a ⁻¹' S) h2 (g := fun _ => y) measurable_const (ha hS)
  exact h1.comp ((hφ.comp measurable_subtype_coe).prodMk (hj.comp ((ha.comp measurable_subtype_coe).subtype_mk)))

end IGBlueprint.Lib.N47_2FinLaw
