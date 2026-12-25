import IGBlueprint.Lib.PrintedR4ALawCut

/-!
# Stopping times of a singular line

Up to these times the driving function, the force points, the flow of `z`, the integrals of the
inverse distances to the force points and the inverse height of the flow are all bounded.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open QuantumZipper (fwdMap)
open scoped Classical NNReal ENNReal

namespace IGBlueprint.PrintedIV.EndMart

open InteractingSLE IGBlueprint.PrintedIV.DriveLaw

/-- A process at a bounded random time, when its paths are continuous up to that time. -/
theorem measurable_comp_time {Ω E : Type*} {mΩ : MeasurableSpace Ω} [TopologicalSpace E]
    [TopologicalSpace.PseudoMetrizableSpace E] [MeasurableSpace E] [BorelSpace E]
    {𝓖 : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → E} {τ : Ω → ℝ≥0} {t : ℝ≥0}
    (hX : ∀ r ≤ t, Measurable[𝓖 r] (X r)) (hτ : Measurable[𝓖 t] τ) (hτt : ∀ ω, τ ω ≤ t)
    (hc : ∀ ω, ContinuousOn (X · ω) (Iic (τ ω))) : Measurable[𝓖 t] fun ω => X (τ ω) ω := by
  letI : MeasurableSpace Ω := 𝓖 t
  obtain ⟨g, hg⟩ : ∃ g : ℕ → Ω → ℝ≥0,
      g = fun k ω => (⌊τ ω * 2 ^ k⌋₊ : ℝ≥0) / 2 ^ k := ⟨_, rfl⟩
  have hle : ∀ k ω, g k ω ≤ τ ω := fun k ω => by
    rw [hg]
    exact (div_le_iff₀ (pow_pos two_pos k)).2 (Nat.floor_le (zero_le))
  have hlim : ∀ ω, Tendsto (fun k => g k ω) atTop (𝓝 (τ ω)) := fun ω => by
    rw [← NNReal.tendsto_coe]
    have h0 : Tendsto (fun k : ℕ => (τ ω : ℝ) - (1 / 2) ^ k) atTop (𝓝 ((τ ω : ℝ) - 0)) :=
      tendsto_const_nhds.sub (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
    rw [sub_zero] at h0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le h0 tendsto_const_nhds (fun k => ?_)
      fun k => NNReal.coe_le_coe.2 (hle k ω)
    have h1 : ((τ ω * 2 ^ k : ℝ≥0) : ℝ) < ((⌊τ ω * 2 ^ k⌋₊ + 1 : ℝ≥0) : ℝ) :=
      NNReal.coe_lt_coe.2 (Nat.lt_floor_add_one _)
    push_cast at h1
    have h2 : (0 : ℝ) < 2 ^ k := pow_pos two_pos k
    simp only [hg, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_ofNat,
      div_pow, one_pow]
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ h2]
    exact h1.le
  have hm : ∀ k, Measurable fun ω => X (g k ω) ω := fun k => by
    have hfl : Measurable fun ω => ⌊τ ω * 2 ^ k⌋₊ :=
      Nat.measurable_floor.comp (hτ.mul_const _)
    intro A hA
    have e : (fun ω => X (g k ω) ω) ⁻¹' A = ⋃ j : ℕ, (fun ω => ⌊τ ω * 2 ^ k⌋₊) ⁻¹' {j}
        ∩ X (min ((j : ℝ≥0) / 2 ^ k) t) ⁻¹' A := by
      ext ω
      have hgk : g k ω = min ((⌊τ ω * 2 ^ k⌋₊ : ℝ≥0) / 2 ^ k) t := by
        have h1 := (hle k ω).trans (hτt ω)
        rw [hg] at h1 ⊢
        exact (min_eq_left h1).symm
      rw [mem_preimage, hgk, mem_iUnion]
      refine ⟨fun h => ⟨_, rfl, h⟩, ?_⟩
      rintro ⟨j, hj, h⟩
      have hj' : ⌊τ ω * 2 ^ k⌋₊ = j := hj
      rw [hj']
      exact h
    rw [e]
    refine MeasurableSet.iUnion fun j => (hfl (measurableSet_singleton j)).inter ?_
    exact 𝓖.mono (min_le_right _ _) _ (hX _ (min_le_right _ _) hA)
  refine measurable_of_tendsto_metrizable hm (tendsto_pi_nhds.2 fun ω => ?_)
  have hw : Tendsto (fun k => g k ω) atTop (𝓝[Iic (τ ω)] (τ ω)) :=
    tendsto_nhdsWithin_iff.2 ⟨hlim ω, Eventually.of_forall fun k => hle k ω⟩
  exact ((hc ω (τ ω) self_mem_Iic).tendsto).comp hw

variable {nL nR : ℕ} {a α β : ℝ} {z : ℂ} {xL : Fin nL → ℝ} {xR : Fin nR → ℝ}
  {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {𝓕 : Filtration ℝ≥0 mΩ} {B W : ℝ≥0 → Ω → ℝ} {VL : Fin nL → ℝ≥0 → Ω → ℝ}
  {VR : Fin nR → ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞} {G : Set Ω}

/-- All force points in one family. -/
def vv (VL : Fin nL → ℝ≥0 → Ω → ℝ) (VR : Fin nR → ℝ≥0 → Ω → ℝ) :
    Fin nL ⊕ Fin nR → ℝ≥0 → Ω → ℝ := Sum.elim VL VR

/-- The good event and the announcing times. -/
structure Times (𝓖 : Filtration ℝ≥0 mΩ) (G : Set Ω) (ζ : Ω → ℝ≥0∞) (H : Set Ω)
    (T : ℕ → Ω → ℝ≥0∞) : Prop where
  H0 : MeasurableSet[𝓖 0] H
  sub : H ⊆ G
  stop : ∀ m, IsStoppingTime 𝓖 (T m : Ω → WithTop ℝ≥0)
  mono : ∀ ω, Monotone fun m => T m ω
  lt : ∀ ω ∈ H, ∀ m, T m ω < ζ ω
  ex : ∀ ω ∈ H, ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ ω → ∃ m, (t : ℝ≥0∞) < T m ω

theorem exists_times [IsProbabilityMeasure P]
    (S : Setup a α β z xL xR ρL ρR P 𝓕 B W VL VR ζ G) :
    ∃ (H : Set Ω) (T : ℕ → Ω → ℝ≥0∞),
      Times (usualAugmentation 𝓕 P) G ζ H T ∧ ∀ᵐ ω ∂P, ω ∈ H := by
  have hmem : ∀ (r : ℝ≥0) (A : Set (ℝ × (Fin nL → ℝ) × (Fin nR → ℝ))), MeasurableSet A →
      MeasurableSet[𝓕 r]
        {ω | (r : ℝ≥0∞) < ζ ω ∧ (W r ω, fun i => VL i r ω, fun i => VR i r ω) ∈ A} := by
    intro r A hA
    have hζ : ∀ t : ℝ≥0, MeasurableSet[𝓕 t] {ω | (t : ℝ≥0∞) < ζ ω} := fun t => meas_zeta S t
    have hm : Measurable[𝓕 r] fun ω => ((if (r : ℝ≥0∞) < ζ ω then W r ω else 0),
        (fun i => if (r : ℝ≥0∞) < ζ ω then VL i r ω else 0),
        (fun i => if (r : ℝ≥0∞) < ζ ω then VR i r ω else 0)) := by
      letI : MeasurableSpace Ω := 𝓕 r
      exact (measurable_killed_of_adaptedBefore S.adW hζ r).prodMk
        ((Measurable.of_eval fun i => measurable_killed_of_adaptedBefore (S.adVL i) hζ r).prodMk
          (Measurable.of_eval fun i => measurable_killed_of_adaptedBefore (S.adVR i) hζ r))
    have e : {ω | (r : ℝ≥0∞) < ζ ω ∧ (W r ω, fun i => VL i r ω, fun i => VR i r ω) ∈ A}
        = {ω | (r : ℝ≥0∞) < ζ ω} ∩ (fun ω => ((if (r : ℝ≥0∞) < ζ ω then W r ω else 0),
          (fun i => if (r : ℝ≥0∞) < ζ ω then VL i r ω else 0),
          (fun i => if (r : ℝ≥0∞) < ζ ω then VR i r ω else 0))) ⁻¹' A := by
      ext ω
      by_cases h : (r : ℝ≥0∞) < ζ ω <;> simp [h]
    rw [e]
    exact (hζ r).inter (hm hA)
  have hX : IsMeasurableKilledDriving W VL VR ζ := fun r A hA => 𝓕.le r _ (hmem r A hA)
  have hpath : ∀ᵐ ω ∂P, SingularPath xL xR ρL ρR z (fun t => W t ω) (fun i t => VL i t ω)
      (fun i t => VR i t ω) (ζ ω) := S.Gae.mono fun ω hω => S.path ω hω
  obtain ⟨T, hT, hTm, hTae⟩ := exists_stoppingTimes_singularPath hX S.hz hpath
  have hle : drivingFiltration P hX ≤ usualAugmentation 𝓕 P :=
    Ito.usualAugmentation_mono (Ito.killedDrivingFiltration_le S.adW S.adVL S.adVR hX) P
  set N0 : Set Ω := {ω | ¬(0 < ζ ω → (∀ m, T m ω < ζ ω) ∧
    ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ ω → ∃ m, (t : ℝ≥0∞) < T m ω)} with hN0def
  have hN0 : P N0 = 0 := ae_iff.1 hTae
  have hN : P (toMeasurable P N0) = 0 := by rw [measure_toMeasurable, hN0]
  have hprop : ∀ ω ∈ G ∩ (toMeasurable P N0)ᶜ, (∀ m, T m ω < ζ ω) ∧
      ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ ω → ∃ m, (t : ℝ≥0∞) < T m ω := by
    intro ω hω
    have h : ω ∉ N0 := fun h => hω.2 (subset_toMeasurable _ _ h)
    exact (not_not.1 h) (zeta_pos S hω.1)
  refine ⟨G ∩ (toMeasurable P N0)ᶜ, T,
    { H0 := ?_, sub := inter_subset_left, stop := fun m t => hle t _ (hT m t), mono := hTm,
      lt := fun ω hω => (hprop ω hω).1, ex := fun ω hω => (hprop ω hω).2 }, ?_⟩
  · exact MeasurableSet.inter (Ito.le_usualAugmentation 𝓕 P 0 _ S.Gm)
      (Ito.measurableSet_usualAugmentation_of_null (measurableSet_toMeasurable _ _) hN 0).compl
  · filter_upwards [S.Gae, measure_eq_zero_iff_ae_notMem.1 hN] with ω h1 h2
    exact ⟨h1, h2⟩

variable {𝓖 : Filtration ℝ≥0 mΩ} {H : Set Ω} {T : ℕ → Ω → ℝ≥0∞}

/-- The announcing time, cut at `n`, on the good event. -/
def tau (H : Set Ω) (T : ℕ → Ω → ℝ≥0∞) (n : ℕ) (ω : Ω) : ℝ≥0 :=
  if ω ∈ H then (min (T n ω) n).toNNReal else 0

theorem coe_tau {n : ℕ} {ω : Ω} (hω : ω ∈ H) :
    (tau H T n ω : ℝ≥0∞) = min (T n ω) n := by
  rw [tau, if_pos hω]
  exact ENNReal.coe_toNNReal (ne_top_of_le_ne_top (ENNReal.natCast_ne_top n) (min_le_right _ _))

theorem tau_le (n : ℕ) (ω : Ω) : tau H T n ω ≤ n := by
  by_cases hω : ω ∈ H
  · have h : (tau H T n ω : ℝ≥0∞) ≤ ((n : ℝ≥0) : ℝ≥0∞) := by
      rw [coe_tau hω, ENNReal.coe_natCast]
      exact min_le_right _ _
    exact ENNReal.coe_le_coe.1 h
  · rw [tau, if_neg hω]
    exact zero_le

theorem tau_lt (h : Times 𝓖 G ζ H T) (n : ℕ) {ω : Ω} (hω : ω ∈ H) :
    (tau H T n ω : ℝ≥0∞) < ζ ω := by
  rw [coe_tau hω]
  exact lt_of_le_of_lt (min_le_left _ _) (h.lt ω hω n)

theorem tau_mono (h : Times 𝓖 G ζ H T) (ω : Ω) : Monotone fun n => tau H T n ω := by
  intro m n hmn
  by_cases hω : ω ∈ H
  · refine ENNReal.coe_le_coe.1 ?_
    rw [coe_tau hω, coe_tau hω]
    exact min_le_min (h.mono ω hmn) (by exact_mod_cast hmn)
  · simp only [tau, if_neg hω, le_refl]

theorem measurableSet_tau_le (h : Times 𝓖 G ζ H T) (n : ℕ) (t : ℝ≥0) :
    MeasurableSet[𝓖 t] {ω | tau H T n ω ≤ t} := by
  have hH : MeasurableSet[𝓖 t] H := 𝓖.mono zero_le _ h.H0
  have hT : MeasurableSet[𝓖 t] {ω | T n ω ≤ (t : ℝ≥0∞)} := h.stop n t
  have e : {ω | tau H T n ω ≤ t}
      = Hᶜ ∪ (H ∩ ({ω | T n ω ≤ (t : ℝ≥0∞)} ∪ {_ω | (n : ℝ≥0∞) ≤ (t : ℝ≥0∞)})) := by
    ext ω
    by_cases hω : ω ∈ H
    · have hiff : tau H T n ω ≤ t ↔ T n ω ≤ (t : ℝ≥0∞) ∨ (n : ℝ≥0∞) ≤ (t : ℝ≥0∞) := by
        rw [← ENNReal.coe_le_coe, coe_tau hω, min_le_iff]
      simp [hω, hiff]
    · simp [hω, tau]
  rw [e]
  exact hH.compl.union (hH.inter (hT.union (MeasurableSet.const _)))

theorem measurable_min_tau (h : Times 𝓖 G ζ H T) (n : ℕ) (t : ℝ≥0) :
    Measurable[𝓖 t] fun ω => min t (tau H T n ω) := by
  letI : MeasurableSpace Ω := 𝓖 t
  refine measurable_of_Iic fun c => ?_
  by_cases hc : t ≤ c
  · have e : (fun ω => min t (tau H T n ω)) ⁻¹' Iic c = univ :=
      eq_univ_of_forall fun ω => (min_le_left _ _).trans hc
    rw [e]
    exact MeasurableSet.univ
  · have e : (fun ω => min t (tau H T n ω)) ⁻¹' Iic c = {ω | tau H T n ω ≤ c} := by
      ext ω
      simp [hc]
    rw [e]
    exact 𝓖.mono (not_le.1 hc).le _ (measurableSet_tau_le h n c)

/-- A process which lives before `ζ`, stopped at the time `tau`. -/
def stp {E : Type*} (H : Set Ω) (T : ℕ → Ω → ℝ≥0∞) (n : ℕ) (X : ℝ≥0 → Ω → E) (d : E) (t : ℝ≥0)
    (ω : Ω) : E :=
  if ω ∈ H then X (min t (tau H T n ω)) ω else d

theorem continuous_stp {E : Type*} [TopologicalSpace E] {X : ℝ≥0 → Ω → E} {d : E}
    (h : Times 𝓖 G ζ H T) (n : ℕ)
    (hc : ∀ ω ∈ H, ContinuousOn (X · ω) {r : ℝ≥0 | (r : ℝ≥0∞) < ζ ω}) (ω : Ω) :
    Continuous fun t => stp H T n X d t ω := by
  unfold stp
  by_cases hω : ω ∈ H
  · simp only [if_pos hω]
    exact (hc ω hω).comp_continuous (continuous_id.min continuous_const) fun t =>
      lt_of_le_of_lt (ENNReal.coe_le_coe.2 (min_le_right _ _)) (tau_lt h n hω)
  · simp only [if_neg hω]
    exact continuous_const

theorem measurable_stp {E : Type*} [TopologicalSpace E]
    [TopologicalSpace.PseudoMetrizableSpace E] [MeasurableSpace E] [BorelSpace E]
    {X : ℝ≥0 → Ω → E} {d : E} (h : Times 𝓖 G ζ H T) (n : ℕ)
    (hX : ∀ r : ℝ≥0, Measurable[𝓖 r] fun ω => if ω ∈ H ∧ (r : ℝ≥0∞) < ζ ω then X r ω else d)
    (hc : ∀ ω ∈ H, ContinuousOn (X · ω) {r : ℝ≥0 | (r : ℝ≥0∞) < ζ ω}) (t : ℝ≥0) :
    Measurable[𝓖 t] (stp H T n X d t) := by
  have hlt : ∀ ω ∈ H, ∀ r ≤ min t (tau H T n ω), (r : ℝ≥0∞) < ζ ω := fun ω hω r hr =>
    lt_of_le_of_lt (ENNReal.coe_le_coe.2 (hr.trans (min_le_right _ _))) (tau_lt h n hω)
  have hm := measurable_comp_time (𝓖 := 𝓖) (t := t)
    (X := fun r ω => if ω ∈ H ∧ (r : ℝ≥0∞) < ζ ω then X r ω else d)
    (τ := fun ω => min t (tau H T n ω)) (fun r _ => hX r) (measurable_min_tau h n t)
    (fun ω => min_le_left _ _) (fun ω => by
      by_cases hω : ω ∈ H
      · exact ((hc ω hω).mono fun r hr => hlt ω hω r hr).congr fun r hr =>
          if_pos ⟨hω, hlt ω hω r hr⟩
      · exact (continuousOn_const (c := d)).congr fun r _ => if_neg fun h => hω h.1)
  have e : stp H T n X d t = fun ω =>
      if ω ∈ H ∧ ((min t (tau H T n ω) : ℝ≥0) : ℝ≥0∞) < ζ ω then
        X (min t (tau H T n ω)) ω else d := by
    funext ω
    unfold stp
    by_cases hω : ω ∈ H
    · rw [if_pos hω]
      exact (if_pos (show ω ∈ H ∧ ((min t (tau H T n ω) : ℝ≥0) : ℝ≥0∞) < ζ ω from
        ⟨hω, hlt ω hω _ le_rfl⟩)).symm
    · rw [if_neg hω, if_neg fun h => hω h.1]
  rw [e]
  exact_mod_cast hm

end IGBlueprint.PrintedIV.EndMart
