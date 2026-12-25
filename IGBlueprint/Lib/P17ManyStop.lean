import Mathlib.Probability.Process.Stopping
import InteractingSLE.Frozen.Spec.AdaptedBefore

/-!
# The first time at which a process before the lifetime is not positive

The process `F` is adapted and continuous before the lifetime `ζ`, and `F t ≤ n - t`. The first time at which `F ≤ 0` or the
lifetime is over is a stopping time, at most `n` and at most `ζ`.
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.BoundaryPoint.Many

open MeasureTheory Set Filter Topology
open InteractingSLE
open scoped NNReal ENNReal

theorem exists_stop {Ω : Type*} {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 mΩ} {ζ : Ω → ℝ≥0∞} {F : ℝ≥0 → Ω → ℝ}
    (hF : AdaptedBefore 𝓕 ζ F) (hFc : ∀ ω, ContinuousOn (F · ω) {t : ℝ≥0 | (t : ℝ≥0∞) < ζ ω}) (n : ℕ)
    (hn : ∀ ω (t : ℝ≥0), (t : ℝ≥0∞) < ζ ω → F t ω ≤ (n : ℝ) - t) :
    ∃ σ : Ω → ℝ≥0, IsStoppingTime 𝓕 (fun ω => (σ ω : WithTop ℝ≥0)) ∧ ∀ ω, σ ω ≤ n ∧ (σ ω : ℝ≥0∞) ≤ ζ ω ∧
      (∀ s : ℝ≥0, s < σ ω → (s : ℝ≥0∞) < ζ ω ∧ 0 < F s ω) ∧
      ((σ ω : ℝ≥0∞) < ζ ω → F (σ ω) ω ≤ 0) ∧
      ∀ s : ℝ≥0, (s : ℝ≥0∞) < ζ ω → F s ω ≤ 0 → σ ω ≤ s := by
  classical
  have hbef : ∀ t : ℝ≥0, MeasurableSet[𝓕 t] {ω | (t : ℝ≥0∞) < ζ ω} := fun t => by
    simpa using hF t univ MeasurableSet.univ
  let Bad : Ω → Set ℝ≥0 := fun ω => {s | ζ ω ≤ s ∨ F s ω ≤ 0}
  have hbdd : ∀ ω, BddBelow (Bad ω) := fun ω => OrderBot.bddBelow _
  have hnmem : ∀ ω, (n : ℝ≥0) ∈ Bad ω := by
    intro ω
    rcases le_or_gt (ζ ω) ((n : ℝ≥0) : ℝ≥0∞) with h | h
    · exact Or.inl h
    · refine Or.inr ((hn ω _ h).trans ?_)
      simp
  have hsub : ∀ ω (r : ℝ≥0), (r : ℝ≥0∞) < ζ ω → Iic r ⊆ {t : ℝ≥0 | (t : ℝ≥0∞) < ζ ω} :=
    fun ω r hr s hs => (ENNReal.coe_le_coe.2 hs).trans_lt hr
  have hmem : ∀ ω, sInf (Bad ω) ∈ Bad ω := by
    intro ω
    have hopen : IsOpen (Bad ω)ᶜ := by
      refine isOpen_iff_mem_nhds.2 fun s0 hs0 => ?_
      have hs1 : (s0 : ℝ≥0∞) < ζ ω := not_le.1 fun h => hs0 (Or.inl h)
      have hs2 : 0 < F s0 ω := not_le.1 fun h => hs0 (Or.inr h)
      obtain ⟨r, hr, hr'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hs1
      have hnhds : Iic r ∈ 𝓝 s0 := Iic_mem_nhds (ENNReal.coe_lt_coe.1 hr)
      have h1 := (((hFc ω).mono (hsub ω r hr')).continuousAt hnhds).eventually
        (eventually_gt_nhds hs2)
      filter_upwards [h1, hnhds] with s hs hsr
      rintro (h | h)
      · exact absurd (hsub ω r hr' hsr) (not_lt.2 h)
      · exact absurd hs (not_lt.2 h)
    exact (isOpen_compl_iff.1 hopen).csInf_mem ⟨_, hnmem ω⟩ (hbdd ω)
  refine ⟨fun ω => sInf (Bad ω), ?_, fun ω => ⟨csInf_le (hbdd ω) (hnmem ω), ?_, ?_, ?_, ?_⟩⟩
  · intro t
    haveI : Nonempty (Iic t) := ⟨⟨t, mem_Iic.2 le_rfl⟩⟩
    let d : ℕ → Iic t := TopologicalSpace.denseSeq (Iic t)
    have e : {ω | ((sInf (Bad ω) : ℝ≥0) : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)} =
        {ω | (t : ℝ≥0∞) < ζ ω}ᶜ ∪ ({ω | (t : ℝ≥0∞) < ζ ω} ∩ ⋂ k : ℕ, ⋃ m : ℕ,
          {ω | ((d m : ℝ≥0) : ℝ≥0∞) < ζ ω ∧ F (d m) ω ∈ Iio (1 / ((k : ℝ) + 1))}) := by
      ext ω
      simp only [mem_setOf_eq, WithTop.coe_le_coe, mem_union, mem_compl_iff, mem_inter_iff,
        mem_iInter, mem_iUnion, mem_Iio]
      by_cases ht : (t : ℝ≥0∞) < ζ ω
      swap
      · exact ⟨fun _ => Or.inl ht, fun _ => csInf_le (hbdd ω) (Or.inl (not_lt.1 ht))⟩
      have hcont : ContinuousOn (F · ω) (Iic t) := (hFc ω).mono (hsub ω t ht)
      constructor
      · intro hle
        refine Or.inr ⟨ht, fun k => ?_⟩
        have h0 : F (sInf (Bad ω)) ω ≤ 0 :=
          (hmem ω).resolve_left (not_le.2 (hsub ω t ht hle))
        have hopen : IsOpen {r : Iic t | F r ω < 1 / ((k : ℝ) + 1)} :=
          isOpen_lt hcont.restrict continuous_const
        obtain ⟨m, hm⟩ := (TopologicalSpace.denseRange_denseSeq (Iic t)).exists_mem_open hopen
          ⟨⟨_, hle⟩, h0.trans_lt (show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity)⟩
        exact ⟨m, hsub ω t ht (d m).2, hm⟩
      · rintro (h | ⟨-, hk⟩)
        · exact absurd ht h
        have hK : IsCompact (Iic t) := by
          have e0 : Iic t = Icc 0 t := by
            ext s
            simp
          rw [e0]
          exact isCompact_Icc
        obtain ⟨r, hr, hmin⟩ := hK.exists_isMinOn ⟨t, mem_Iic.2 le_rfl⟩ hcont
        have h0 : F r ω ≤ 0 := by
          by_contra hpos
          obtain ⟨k, hk'⟩ := exists_nat_one_div_lt (not_le.1 hpos)
          obtain ⟨m, -, hm⟩ := hk k
          have h1 : F r ω ≤ F (d m) ω := hmin (d m).2
          exact absurd (h1.trans_lt (hm.trans hk')) (lt_irrefl _)
        exact (csInf_le (hbdd ω) (Or.inr h0)).trans hr
    rw [e]
    refine (hbef t).compl.union ((hbef t).inter (MeasurableSet.iInter fun k =>
      MeasurableSet.iUnion fun m => ?_))
    exact 𝓕.mono (d m).2 _ (hF (d m) _ measurableSet_Iio)
  · rcases eq_or_ne (ζ ω) ⊤ with htop | htop
    · rw [htop]; exact le_top
    have h1 : (ζ ω).toNNReal ∈ Bad ω := Or.inl (ENNReal.coe_toNNReal htop).ge
    calc ((sInf (Bad ω) : ℝ≥0) : ℝ≥0∞) ≤ ((ζ ω).toNNReal : ℝ≥0∞) :=
          ENNReal.coe_le_coe.2 (csInf_le (hbdd ω) h1)
      _ = ζ ω := ENNReal.coe_toNNReal htop
  · intro s hs
    have h1 : s ∉ Bad ω := notMem_of_lt_csInf hs (hbdd ω)
    exact ⟨not_le.1 fun h => h1 (Or.inl h), not_le.1 fun h => h1 (Or.inr h)⟩
  · intro h
    exact (hmem ω).resolve_left (not_le.2 h)
  · intro s _ h
    exact csInf_le (hbdd ω) (Or.inr h)

end IGBlueprint.Lib.BoundaryPoint.Many
