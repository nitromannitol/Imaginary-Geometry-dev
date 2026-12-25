import IGBlueprint.Lib.PrintedR4ALawData
import IGBlueprint.Lib.PrintedR4ARandomWord
import IGBlueprint.Lib.PrintedR4ACausal
import IGBlueprint.Lib.PrintedR4AAnnounce
import InteractingSLE.Spec.Sec2.Assembly3Path
import InteractingSLE.Spec.Sec5.ProbCutDrift
import InteractingSLE.Spec.Sec7.ContinuityProb10Seed

/-!
# Removing the drift up to the cutoff

While the flow of `z` is above `1/N`, the drift of a singular line is bounded. A change of measure
removes it. After the cutoff the path is continued by an evolution without the drift, driven by the
new noise. The result is a full integrated evolution.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open QuantumZipper (fwdHull fwdMap IsForwardSol)
open QuantumZipper.StrongMarkov
open scoped Classical NNReal ENNReal

namespace IGBlueprint.PrintedIV.DriveLaw

open InteractingSLE InteractingSLE.Sec2 InteractingSLE.Sec2.Assembly InteractingSLE.Sec2.Assembly2
open InteractingSLE.Sec5 InteractingSLE.Girsanov

variable {nL nR : ℕ} {a α β : ℝ} {z : ℂ} {xL : Fin nL → ℝ} {xR : Fin nR → ℝ}
  {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ}

/-- The flow of `z` under the driving function `W`. -/
def flow {Ω : Type*} (z : ℂ) (W : ℝ≥0 → Ω → ℝ) (ω : Ω) (s : ℝ≥0) : ℂ :=
  fwdMap (fun r : ℝ => W r.toNNReal ω) s z

/-- One coupling: a singular path with its driving equation. -/
structure Setup (a α β : ℝ) (z : ℂ) (xL : Fin nL → ℝ) (xR : Fin nR → ℝ) (ρL : Fin nL → ℝ)
    (ρR : Fin nR → ℝ) {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    (𝓕 : Filtration ℝ≥0 mΩ) (B W : ℝ≥0 → Ω → ℝ) (VL : Fin nL → ℝ≥0 → Ω → ℝ)
    (VR : Fin nR → ℝ≥0 → Ω → ℝ) (ζ : Ω → ℝ≥0∞) (G : Set Ω) : Prop where
  ha : 0 < a
  hz : 0 < z.im
  hF : IsOrderedForceWord xL xR
  nd : ¬ ForceWord.ThresholdCondition ρL ρR 0 xL xR
  bm : IsFilteredBrownianReal 𝓕 B P
  Bc : ∀ ω, Continuous (B · ω)
  adW : AdaptedBefore 𝓕 ζ W
  adVL : ∀ i, AdaptedBefore 𝓕 ζ (VL i)
  adVR : ∀ j, AdaptedBefore 𝓕 ζ (VR j)
  Gm : MeasurableSet[𝓕 0] G
  Gae : ∀ᵐ ω ∂P, ω ∈ G
  path : ∀ ω ∈ G, SingularPath xL xR ρL ρR z (W · ω) (fun i => (VL i · ω)) (fun j => (VR j · ω))
    (ζ ω)
  eqn : ∀ ω ∈ G, ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ ω →
    W t ω = Real.sqrt a * B t ω
      + (∑ i, ∫ s in (0 : ℝ)..t, ρL i / (W s.toNNReal ω - VL i s.toNNReal ω))
      + (∑ j, ∫ s in (0 : ℝ)..t, ρR j / (W s.toNNReal ω - VR j s.toNNReal ω))
      + Real.sqrt a * ∫ s in (0 : ℝ)..t, thf α β (fwdMap (fun r => W r.toNNReal ω) s z)

/-- A singular path with a driving equation up to `τ` is a local path up to `τ`. -/
theorem upTo_of_singular {w : ℝ≥0 → ℝ} {vL : Fin nL → ℝ≥0 → ℝ} {vR : Fin nR → ℝ≥0 → ℝ}
    {ζ τ : ℝ≥0∞} (h : SingularPath xL xR ρL ρR z w vL vR ζ) {b : ℝ≥0 → ℝ} (hτ : τ ≤ ζ)
    (heq : ∀ t : ℝ≥0, (t : ℝ≥0∞) < τ → w t = Real.sqrt a * b t
      + (∑ i, ∫ s in (0 : ℝ)..t, ρL i / (w s.toNNReal - vL i s.toNNReal))
      + (∑ i, ∫ s in (0 : ℝ)..t, ρR i / (w s.toNNReal - vR i s.toNNReal))) :
    IsSLEPathUpTo a xL xR ρL ρR w vL vR b τ := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, -, -⟩ := h
  have hlt : ∀ {t : ℝ≥0}, (t : ℝ≥0∞) < τ → (t : ℝ≥0∞) < ζ := fun ht => ht.trans_le hτ
  have hsub : {t : ℝ≥0 | (t : ℝ≥0∞) < τ} ⊆ {t | (t : ℝ≥0∞) < ζ} := fun t ht => hlt ht
  refine
    { w_zero := h0
      vL_zero := h1
      vR_zero := h2
      continuousOn_w := h3.mono hsub
      continuousOn_vL := fun i => (h4 i).mono hsub
      continuousOn_vR := fun i => (h5 i).mono hsub
      antitone_vL := fun ht => (h6 _ (hlt ht)).1
      vL_le_w := fun ht => (h6 _ (hlt ht)).2.1
      w_le_vR := fun ht => (h6 _ (hlt ht)).2.2.1
      monotone_vR := fun ht => (h6 _ (hlt ht)).2.2.2
      integrable_gapL := fun ht i => ((h7 _ (hlt ht)).1 i).1
      integrable_gapR := fun ht i => ((h7 _ (hlt ht)).2 i).1
      w_eq := fun ht => heq _ ht
      vL_eq := fun ht i => ((h7 _ (hlt ht)).1 i).2
      vR_eq := fun ht i => ((h7 _ (hlt ht)).2 i).2
      volume_collisionL := fun i => by
        refine measure_mono_null ?_ (h8 i)
        intro s hs
        exact ⟨hs.1, hs.2.1.trans_le hτ, hs.2.2⟩
      volume_collisionR := fun i => by
        refine measure_mono_null ?_ (h9 i)
        intro s hs
        exact ⟨hs.1, hs.2.1.trans_le hτ, hs.2.2⟩
      not_threshold := fun ht => (h10 _ (hlt ht)).1 }

/-- A local path whose limits at its end satisfy the threshold is an integrated path. -/
theorem path_of_upTo {w : ℝ≥0 → ℝ} {vL : Fin nL → ℝ≥0 → ℝ} {vR : Fin nR → ℝ≥0 → ℝ}
    {b : ℝ≥0 → ℝ} {τ : ℝ≥0∞} (h : IsSLEPathUpTo a xL xR ρL ρR w vL vR b τ) (h0 : τ ≠ 0)
    (hlim : ∀ T : ℝ≥0, 0 < T → (T : ℝ≥0∞) = τ →
      ∀ (w₀ : ℝ) (vL₀ : Fin nL → ℝ) (vR₀ : Fin nR → ℝ),
        Tendsto (fun t => (w t, fun i => vL i t, fun i => vR i t)) (𝓝[<] T) (𝓝 (w₀, vL₀, vR₀)) →
        ForceWord.ThresholdCondition ρL ρR w₀ vL₀ vR₀) :
    IsIntegratedSLEPath a xL xR ρL ρR w vL vR b τ :=
  ⟨h.w_zero, h.vL_zero, h.vR_zero, h.continuousOn_w, h.continuousOn_vL, h.continuousOn_vR,
    fun _ ht => h.antitone_vL ht, fun _ ht => h.vL_le_w ht, fun _ ht => h.w_le_vR ht,
    fun _ ht => h.monotone_vR ht, fun _ ht => h.integrable_gapL ht,
    fun _ ht => h.integrable_gapR ht, fun _ ht => h.w_eq ht, fun _ ht => h.vL_eq ht,
    fun _ ht => h.vR_eq ht, h.volume_collisionL, h.volume_collisionR,
    fun _ ht => h.not_threshold ht, fun h => absurd h h0, hlim⟩

/-! ### The cutoff -/

section Cut

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {B W : ℝ≥0 → Ω → ℝ} {VL : Fin nL → ℝ≥0 → Ω → ℝ} {VR : Fin nR → ℝ≥0 → Ω → ℝ}
  {ζ : Ω → ℝ≥0∞} {G : Set Ω}
  (S : Setup a α β z xL xR ρL ρR P 𝓕 B W VL VR ζ G)

include S

theorem contW {ω : Ω} (hω : ω ∈ G) : ContinuousOn (fun s => W s ω) {s | (s : ℝ≥0∞) < ζ ω} :=
  (S.path ω hω).2.2.2.1

theorem contDr {ω : Ω} (hω : ω ∈ G) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < ζ ω) :
    ContinuousOn (fun r : ℝ => W r.toNNReal ω) (Icc 0 (t : ℝ)) :=
  (contW S hω).comp continuous_real_toNNReal.continuousOn fun r hr =>
    lt_of_le_of_lt (ENNReal.coe_le_coe.2
      ((Real.toNNReal_le_toNNReal hr.2).trans_eq Real.toNNReal_coe)) ht

theorem exists_sol {ω : Ω} (hω : ω ∈ G) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < ζ ω) :
    ∃ u, IsForwardSol (fun r : ℝ => W r.toNNReal ω) z t u := by
  refine Ito.exists_isForwardSol_of_mem t.2 ⟨S.hz, ?_⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h, -, -⟩ := S.path ω hω
  exact (h t ht).2

theorem anti_im {ω : Ω} (hω : ω ∈ G) {s t : ℝ≥0} (hst : s ≤ t) (ht : (t : ℝ≥0∞) < ζ ω) :
    (flow z W ω t).im ≤ (flow z W ω s).im :=
  Ito.antitoneOn_im_fwdMap_of_continuousOn t.2 (contDr S hω ht) S.hz (exists_sol S hω ht)
    ⟨s.2, NNReal.coe_le_coe.2 hst⟩ ⟨t.2, le_rfl⟩ (NNReal.coe_le_coe.2 hst)

theorem cont_flow {ω : Ω} (hω : ω ∈ G) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < ζ ω) :
    ContinuousOn (flow z W ω) (Iic t) :=
  (Ito.continuousOn_fwdMap_of_continuousOn t.2 (contDr S hω ht) S.hz (exists_sol S hω ht)).comp
    NNReal.continuous_coe.continuousOn fun s hs => ⟨s.2, NNReal.coe_le_coe.2 hs⟩

omit S in
/-- The times at which the cutoff has happened. -/
def hit (z : ℂ) (W : ℝ≥0 → Ω → ℝ) (ζ : Ω → ℝ≥0∞) (N : ℕ) (ω : Ω) : Set ℝ≥0 :=
  {s | (N : ℝ≥0) ≤ s ∨ ζ ω ≤ s ∨ (flow z W ω s).im ≤ 1 / (N : ℝ)}

omit S in
def nu (z : ℂ) (W : ℝ≥0 → Ω → ℝ) (ζ : Ω → ℝ≥0∞) (G : Set Ω) (N : ℕ) (ω : Ω) : ℝ≥0 :=
  if ω ∈ G then sInf (hit z W ζ N ω) else 0

theorem hit_up {N : ℕ} {ω : Ω} (hω : ω ∈ G) {s s' : ℝ≥0} (hs : s ∈ hit z W ζ N ω)
    (h : s ≤ s') : s' ∈ hit z W ζ N ω := by
  rcases hs with hs | hs | hs
  · exact Or.inl (hs.trans h)
  · exact Or.inr (Or.inl (hs.trans (ENNReal.coe_le_coe.2 h)))
  · rcases le_or_gt (ζ ω) s' with h' | h'
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr ((anti_im S hω h h').trans hs))

theorem nu_mem {N : ℕ} {ω : Ω} (hω : ω ∈ G) : nu z W ζ G N ω ∈ hit z W ζ N ω := by
  have hne : (hit z W ζ N ω).Nonempty := ⟨N, Or.inl le_rfl⟩
  unfold nu
  rw [if_pos hω]
  set s0 := sInf (hit z W ζ N ω) with hs0
  by_contra hcon
  have hcon' := hcon
  simp only [hit, mem_ofPred_eq, not_or, not_le] at hcon'
  obtain ⟨-, hζ, him⟩ := hcon'
  obtain ⟨T, hT1, hT2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hζ
  have hsT : s0 < T := ENNReal.coe_lt_coe.1 hT1
  have hc : ContinuousAt (flow z W ω) s0 := (cont_flow S hω hT2).continuousAt (Iic_mem_nhds hsT)
  have hev : ∀ᶠ s in 𝓝 s0, 1 / (N : ℝ) < (flow z W ω s).im ∧ s < T ∧ (s : ℝ≥0∞) < ζ ω ∧
      s < N := by
    have hN : s0 < (N : ℝ≥0) := by
      by_contra h
      exact hcon (Or.inl (not_lt.1 h))
    refine ((Complex.continuous_im.continuousAt.comp hc).eventually (lt_mem_nhds him)).and
      ((gt_mem_nhds hsT).and (Eventually.and ?_ (gt_mem_nhds hN)))
    exact (gt_mem_nhds hsT).mono fun s hs => (ENNReal.coe_lt_coe.2 hs).trans hT2
  obtain ⟨u, hu, hsub⟩ := exists_Ico_subset_of_mem_nhds hev (exists_gt s0)
  have : u ≤ s0 := by
    refine le_csInf hne fun s hs => ?_
    by_contra h
    have hs0le : s0 ≤ s := csInf_le (OrderBot.bddBelow _) hs
    obtain ⟨h1, -, h2, h3⟩ := hsub ⟨hs0le, not_le.1 h⟩
    rcases hs with hs | hs | hs
    · exact absurd h3 (not_lt.2 hs)
    · exact absurd h2 (not_lt.2 hs)
    · exact absurd h1 (not_lt.2 hs)
  exact absurd hu (not_lt.2 this)

theorem nu_le_iff {N : ℕ} {ω : Ω} (hω : ω ∈ G) {s : ℝ≥0} :
    nu z W ζ G N ω ≤ s ↔ s ∈ hit z W ζ N ω := by
  refine ⟨fun h => hit_up S hω (nu_mem S hω) h, fun h => ?_⟩
  unfold nu
  rw [if_pos hω]
  exact csInf_le (OrderBot.bddBelow _) h

theorem nu_le_N (N : ℕ) (ω : Ω) : nu z W ζ G N ω ≤ N := by
  by_cases hω : ω ∈ G
  · exact (nu_le_iff S hω).2 (Or.inl le_rfl)
  · simp [nu, hω]

theorem nu_le_zeta (N : ℕ) (ω : Ω) : (nu z W ζ G N ω : ℝ≥0∞) ≤ ζ ω := by
  by_cases hω : ω ∈ G
  · rcases eq_or_ne (ζ ω) ⊤ with h | h
    · rw [h]; exact le_top
    have hmem : (ζ ω).toNNReal ∈ hit z W ζ N ω := Or.inr (Or.inl (ENNReal.coe_toNNReal h).ge)
    exact (ENNReal.coe_le_coe.2 ((nu_le_iff S hω).2 hmem)).trans (ENNReal.coe_toNNReal h).le
  · simp [nu, hω]

theorem of_lt_nu {N : ℕ} {ω : Ω} (hω : ω ∈ G) {t : ℝ≥0} (ht : t < nu z W ζ G N ω) :
    t < N ∧ (t : ℝ≥0∞) < ζ ω ∧ 1 / (N : ℝ) < (flow z W ω t).im := by
  have h : t ∉ hit z W ζ N ω := fun h => absurd ((nu_le_iff S hω).2 h) (not_le.2 ht)
  simpa only [hit, mem_ofPred_eq, not_or, not_le] using h

theorem zeta_pos {ω : Ω} (hω : ω ∈ G) : 0 < ζ ω := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h, -⟩ := S.path ω hω
  exact pos_iff_ne_zero.2 fun h0 => S.nd (h h0)

theorem flow_zero {ω : Ω} (hω : ω ∈ G) : flow z W ω 0 = z := by
  have h0 : ((0 : ℝ≥0) : ℝ≥0∞) < ζ ω := by simpa using zeta_pos S hω
  have hsol : ∃ u, IsForwardSol (fun r : ℝ => W r.toNNReal ω) z 0 u := by
    simpa using exists_sol S hω h0
  have hW0 : W 0 ω = 0 := (S.path ω hω).1
  unfold flow fwdMap
  rw [NNReal.coe_zero, dif_pos hsol]
  have h := (hsol.choose_spec.2 0 ⟨le_rfl, le_rfl⟩).2
  rw [h]
  simp [hW0]

theorem nu_pos {N : ℕ} (hN0 : 0 < N) (hN : 1 / (N : ℝ) < z.im) {ω : Ω} (hω : ω ∈ G) :
    0 < nu z W ζ G N ω := by
  refine pos_iff_ne_zero.2 fun h => ?_
  have hmem := nu_mem S (N := N) hω
  rw [h] at hmem
  rcases hmem with h1 | h1 | h1
  · exact absurd (lt_of_lt_of_le (Nat.cast_pos.2 hN0) h1) (lt_irrefl _)
  · exact absurd (lt_of_lt_of_le (zeta_pos S hω) h1) (by simp)
  · rw [flow_zero S hω] at h1
    exact absurd hN (not_lt.2 h1)

/-! ### The cutoff is a stopping time -/

omit S in
/-- The driving function stopped at `s`, on the good event before `ζ`. -/
def wst (W : ℝ≥0 → Ω → ℝ) (ζ : Ω → ℝ≥0∞) (G : Set Ω) (s : ℝ≥0) (ω : Ω) : ℝ → ℝ := fun r =>
  if ω ∈ G ∧ (s : ℝ≥0∞) < ζ ω then W (min r.toNNReal s) ω else 0

omit S in
def flowM (z : ℂ) (W : ℝ≥0 → Ω → ℝ) (ζ : Ω → ℝ≥0∞) (G : Set Ω) (s : ℝ≥0) (ω : Ω) : ℂ :=
  fwdMap (wst W ζ G s ω) s z

theorem flowM_eq {s : ℝ≥0} {ω : Ω} (hω : ω ∈ G) (hs : (s : ℝ≥0∞) < ζ ω) :
    flowM z W ζ G s ω = flow z W ω s := by
  refine Ito.fwdMap_congr_of_eqOn fun r hr => ?_
  have h : r.toNNReal ≤ s := (Real.toNNReal_le_toNNReal hr.2).trans_eq Real.toNNReal_coe
  simp only [wst, if_pos (And.intro hω hs), min_eq_left h]

theorem meas_zeta (s : ℝ≥0) : MeasurableSet[𝓕 s] {ω | (s : ℝ≥0∞) < ζ ω} := by
  simpa using S.adW s univ MeasurableSet.univ

theorem meas_G (s : ℝ≥0) : MeasurableSet[𝓕 s] G := 𝓕.mono bot_le _ S.Gm

theorem measurable_flowM (s : ℝ≥0) : Measurable[𝓕 s] (flowM z W ζ G s) := by
  letI : MeasurableSpace Ω := 𝓕 s
  have hgood : MeasurableSet {ω | ω ∈ G ∧ (s : ℝ≥0∞) < ζ ω} := (meas_G S s).inter (meas_zeta S s)
  refine (Exist.StagedLaw.measurable_fwdMap_param (W := wst W ζ G s) (fun ω => ?_) (fun r => ?_)
    (fun ω => ?_) (τ := fun _ => (s : ℝ)) measurable_const (fun _ => s.2) (y := fun _ => z)
    measurable_const).1
  · unfold wst
    by_cases h : ω ∈ G ∧ (s : ℝ≥0∞) < ζ ω
    · simp only [if_pos h]
      exact (contW S h.1).comp_continuous (continuous_real_toNNReal.min continuous_const)
        fun r => lt_of_le_of_lt (ENNReal.coe_le_coe.2 (min_le_right _ _)) h.2
    · simp only [if_neg h]
      exact continuous_const
  · have hq : min r.toNNReal s ≤ s := min_le_right _ _
    have hm : Measurable fun ω => if (min r.toNNReal s : ℝ≥0∞) < ζ ω then
        W (min r.toNNReal s) ω else 0 := by
      have h := measurable_killed_of_adaptedBefore S.adW (fun t => meas_zeta S t)
        (min r.toNNReal s)
      exact h.mono (𝓕.mono hq) le_rfl
    have e : (fun ω => wst W ζ G s ω r) = fun ω => if ω ∈ G ∧ (s : ℝ≥0∞) < ζ ω then
        (if (min r.toNNReal s : ℝ≥0∞) < ζ ω then W (min r.toNNReal s) ω else 0) else 0 := by
      funext ω
      unfold wst
      split_ifs with h h'
      · rfl
      · exact absurd (lt_of_le_of_lt (ENNReal.coe_le_coe.2 hq) h.2) h'
      · rfl
    rw [e]
    exact Measurable.ite hgood hm measurable_const
  · unfold wst
    split_ifs with h
    · simpa using (S.path ω h.1).1
    · rfl

theorem isStoppingTime_nu (N : ℕ) :
    IsStoppingTime 𝓕 fun ω => (nu z W ζ G N ω : WithTop ℝ≥0) := by
  intro s
  simp only [WithTop.coe_le_coe]
  have e : {ω | nu z W ζ G N ω ≤ s} = Gᶜ ∪ (G ∩ ({_ω | (N : ℝ≥0) ≤ s} ∪
      ({ω | (s : ℝ≥0∞) < ζ ω}ᶜ ∪ ({ω | (s : ℝ≥0∞) < ζ ω} ∩
        {ω | (flowM z W ζ G s ω).im ≤ 1 / (N : ℝ)})))) := by
    ext ω
    by_cases hω : ω ∈ G
    swap
    · simp [nu, hω]
    simp only [mem_ofPred_eq, mem_union, mem_compl_iff, hω, not_true_eq_false, false_or,
      mem_inter_iff, true_and, nu_le_iff S hω, hit, not_lt]
    refine or_congr Iff.rfl ?_
    rcases le_or_gt (ζ ω) s with h | h
    · simp [h]
    · simp [not_le.2 h, h, flowM_eq S hω h]
  rw [e]
  exact (meas_G S s).compl.union ((meas_G S s).inter ((MeasurableSet.const _).union
    ((meas_zeta S s).compl.union ((meas_zeta S s).inter
      (measurableSet_le (Complex.measurable_im.comp (measurable_flowM S s)) measurable_const)))))

/-! ### The drift and the change of measure -/

omit S in
def Ud (α β : ℝ) (z : ℂ) (W : ℝ≥0 → Ω → ℝ) (ζ : Ω → ℝ≥0∞) (G : Set Ω) (s : ℝ≥0) (ω : Ω) : ℝ :=
  if ω ∈ G ∧ (s : ℝ≥0∞) < ζ ω then thf α β (flow z W ω s) else 0

omit S in
def Cb (α β : ℝ) (N : ℕ) : ℝ := 2 * (|α| + |β|) * N

omit S in
def Fd (α β : ℝ) (N : ℕ) (_ : ℝ≥0) (_ : ℝ) (u : Fin 1 → ℝ) : ℝ :=
  max (-Cb α β N) (min (Cb α β N) (u 0))

omit S in
/-- The bounded drift which is removed. -/
def th (α β : ℝ) (z : ℂ) (W : ℝ≥0 → Ω → ℝ) (ζ : Ω → ℝ≥0∞) (G : Set Ω) (N : ℕ) :
    ℝ≥0 → Ω → ℝ :=
  cutDriftT (fun ω => (nu z W ζ G N ω : ℝ≥0∞)) ζ (Fd α β N) W (fun _ => Ud α β z W ζ G)

omit S in
def Qm (α β : ℝ) (z : ℂ) (P : Measure Ω) (𝓕 : Filtration ℝ≥0 mΩ) (B W : ℝ≥0 → Ω → ℝ)
    (ζ : Ω → ℝ≥0∞) (G : Set Ω) (N : ℕ) : Measure Ω :=
  girsanovMeasure P 𝓕 B (th α β z W ζ G N) (N + 1)

omit S in
def be (α β : ℝ) (z : ℂ) (B W : ℝ≥0 → Ω → ℝ) (ζ : Ω → ℝ≥0∞) (G : Set Ω) (N : ℕ) :
    ℝ≥0 → Ω → ℝ :=
  girsanovProcess B (th α β z W ζ G N)

omit S in
theorem Cb_nonneg (α β : ℝ) (N : ℕ) : 0 ≤ Cb α β N := by
  unfold Cb
  positivity

omit S in
theorem abs_Fd_le (N : ℕ) (t : ℝ≥0) (w : ℝ) (u : Fin 1 → ℝ) : |Fd α β N t w u| ≤ Cb α β N := by
  have h := Cb_nonneg α β N
  exact abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

omit S in
theorem continuous_Fd (N : ℕ) : Continuous (uncurry3 (Fd α β N)) := by
  unfold uncurry3 Fd
  fun_prop

theorem adapted_Ud : AdaptedBefore 𝓕 ζ (Ud α β z W ζ G) := by
  intro t A hA
  have e : {ω | (t : ℝ≥0∞) < ζ ω ∧ Ud α β z W ζ G t ω ∈ A} =
      {ω | (t : ℝ≥0∞) < ζ ω} ∩ ((G ∩ {ω | thf α β (flowM z W ζ G t ω) ∈ A}) ∪
        (Gᶜ ∩ {_ω | (0 : ℝ) ∈ A})) := by
    ext ω
    simp only [mem_ofPred_eq, mem_inter_iff, mem_union, mem_compl_iff]
    refine and_congr_right fun ht => ?_
    by_cases hω : ω ∈ G
    · simp [Ud, hω, ht, flowM_eq S hω ht]
    · simp [Ud, hω]
  rw [e]
  exact (meas_zeta S t).inter (((meas_G S t).inter
    (((measurable_thf α β).comp (measurable_flowM S t)) hA)).union
      ((meas_G S t).compl.inter (MeasurableSet.const _)))

theorem cont_Ud {ω : Ω} (hω : ω ∈ G) :
    ContinuousOn (fun s => Ud α β z W ζ G s ω) {s | (s : ℝ≥0∞) < ζ ω} := by
  intro s hs
  obtain ⟨T, hT1, hT2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 (show (s : ℝ≥0∞) < ζ ω from hs)
  have hsT : s < T := ENNReal.coe_lt_coe.1 hT1
  have hc : ContinuousAt (flow z W ω) s := (cont_flow S hω hT2).continuousAt (Iic_mem_nhds hsT)
  have hne : flow z W ω s ≠ 0 := by
    obtain ⟨u, hu⟩ := exists_sol S hω (show (s : ℝ≥0∞) < ζ ω from hs)
    have h : ∃ u, IsForwardSol (fun r : ℝ => W r.toNNReal ω) z s u := ⟨u, hu⟩
    unfold flow fwdMap
    rw [dif_pos h]
    exact (h.choose_spec.2 s ⟨s.2, le_rfl⟩).1
  have h1 : ContinuousAt (fun s => thf α β (flow z W ω s)) s := by
    have hi := hc.inv₀ hne
    unfold thf
    exact continuousAt_const.mul
      ((continuousAt_const.mul (Complex.continuous_im.continuousAt.comp hi)).sub
        (continuousAt_const.mul (Complex.continuous_re.continuousAt.comp hi)))
  refine (h1.congr ?_).continuousWithinAt
  filter_upwards [gt_mem_nhds hsT] with r hr
  have : (r : ℝ≥0∞) < ζ ω := (ENNReal.coe_lt_coe.2 hr).trans hT2
  simp [Ud, hω, this]

theorem abs_Ud_le {N : ℕ} (hN0 : 0 < N) {ω : Ω} (hω : ω ∈ G) {t : ℝ≥0}
    (ht : t < nu z W ζ G N ω) : |Ud α β z W ζ G t ω| ≤ Cb α β N := by
  obtain ⟨-, htζ, him⟩ := of_lt_nu S hω ht
  have hNr : (0 : ℝ) < N := Nat.cast_pos.2 hN0
  set f := flow z W ω t with hf
  have hnorm : ‖f⁻¹‖ ≤ N := by
    rw [norm_inv]
    have h1 : 1 / (N : ℝ) ≤ ‖f‖ := him.le.trans (Complex.im_le_norm f)
    have h2 : (0 : ℝ) < 1 / N := by positivity
    calc ‖f‖⁻¹ ≤ (1 / (N : ℝ))⁻¹ := inv_anti₀ h2 h1
      _ = N := by rw [one_div, inv_inv]
  have hi : |(f⁻¹).im| ≤ N := (Complex.abs_im_le_norm _).trans hnorm
  have hr : |(f⁻¹).re| ≤ N := (Complex.abs_re_le_norm _).trans hnorm
  have e : Ud α β z W ζ G t ω = thf α β f := by simp [Ud, hω, htζ, hf]
  rw [e, thf, Cb, abs_mul, abs_two, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) zero_le_two
  rw [abs_mul, abs_mul, add_mul, add_comm (|α| * _)]
  exact add_le_add (mul_le_mul_of_nonneg_left hi (abs_nonneg _))
    (mul_le_mul_of_nonneg_left hr (abs_nonneg _))

theorem th_eq {N : ℕ} (hN0 : 0 < N) {ω : Ω} (hω : ω ∈ G) {t : ℝ≥0}
    (ht : t < nu z W ζ G N ω) : th α β z W ζ G N t ω = thf α β (flow z W ω t) := by
  have htζ := (of_lt_nu S hω ht).2.1
  unfold th
  rw [cutDriftT_eq_of_lt (nu_le_zeta S N ω) (contW S hω) (fun _ => cont_Ud S hω)
    (ENNReal.coe_lt_coe.2 ht) (continuous_Fd N).continuousAt]
  have h := abs_le.1 (abs_Ud_le (α := α) (β := β) S hN0 hω ht)
  unfold Fd
  rw [min_eq_right h.2, max_eq_right h.1]
  simp [Ud, hω, htζ]

theorem th_zero {N : ℕ} {ω : Ω} {t : ℝ≥0} (ht : nu z W ζ G N ω < t) :
    th α β z W ζ G N t ω = 0 :=
  cutDriftT_eq_zero (ENNReal.coe_lt_coe.2 ht)

theorem abs_th_le (N : ℕ) (t : ℝ≥0) (ω : Ω) : |th α β z W ζ G N t ω| ≤ Cb α β N :=
  abs_cutDriftT_le (abs_Fd_le N) t ω

theorem progressive_th (N : ℕ) : IsStronglyProgressive 𝓕 (th α β z W ζ G N) :=
  isStronglyProgressive_cutDriftT (continuous_Fd N).measurable S.adW (fun _ => adapted_Ud S)
    fun s => by simpa only [ENNReal.coe_le_coe, WithTop.coe_le_coe] using isStoppingTime_nu S N s

theorem ae_cont : ∀ᵐ ω ∂P, ContinuousOn (fun s => W s ω) {s | (s : ℝ≥0∞) < ζ ω} ∧
    ∀ _j : Fin 1, ContinuousOn (fun s => Ud α β z W ζ G s ω) {s | (s : ℝ≥0∞) < ζ ω} :=
  S.Gae.mono fun _ hω => ⟨contW S hω, fun _ => cont_Ud S hω⟩

theorem regular_th (N : ℕ) : IsRiemannRegular P (th α β z W ζ G N) :=
  isRiemannRegular_cutDriftT (abs_Fd_le N) (nu_le_zeta S N) (ae_cont S)
    (ae_of_all _ fun _ => ae_of_all _ fun _ _ _ => (continuous_Fd N).continuousAt)

theorem girsanov [IsProbabilityMeasure P] (N : ℕ) :
    MathFin.IsEquivProbMeasure P (Qm α β z P 𝓕 B W ζ G N) ∧
      IsFilteredBrownianReal 𝓕 (be α β z B W ζ G N) (Qm α β z P 𝓕 B W ζ G N) := by
  have h := girsanov_cutDriftT S.bm (continuous_Fd (α := α) (β := β) N).measurable (abs_Fd_le N)
    S.adW (fun _ => adapted_Ud S)
    (τ := fun ω => (nu z W ζ G N ω : ℝ≥0∞))
    (fun s => by simpa only [ENNReal.coe_le_coe, WithTop.coe_le_coe] using
      isStoppingTime_nu S N s)
    (nu_le_zeta S N) (T := N) (fun ω => ENNReal.coe_le_coe.2 (nu_le_N S N ω)) (ae_cont S)
    (ae_of_all _ fun _ => ae_of_all _ fun _ _ _ => (continuous_Fd N).continuousAt)
  exact ⟨h.1, h.2.1⟩

omit S in
/-- A progressive process is measurable in time along each sample. -/
theorem measurable_time_of_progressive {θ : ℝ≥0 → Ω → ℝ} (h : IsStronglyProgressive 𝓕 θ)
    (ω : Ω) : Measurable fun t : ℝ≥0 => θ t ω := by
  have hjoint : ∀ n : ℕ, Measurable fun t : ℝ≥0 => θ (min t n) ω := by
    intro n
    letI : MeasurableSpace Ω := 𝓕 n
    have hn : StronglyMeasurable fun p : Iic (n : ℝ≥0) × Ω => θ p.1 p.2 := h n
    have hf : Measurable fun t : ℝ≥0 =>
        ((⟨min t n, min_le_right t (n : ℝ≥0)⟩, ω) : Iic (n : ℝ≥0) × Ω) :=
      (Measurable.subtype_mk (measurable_id.min measurable_const)).prodMk measurable_const
    exact hn.measurable.comp hf
  refine measurable_of_tendsto_metrizable hjoint (tendsto_pi_nhds.2 fun t => ?_)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop ⌈t⌉₊] with n hn
  rw [min_eq_left ((Nat.le_ceil t).trans (Nat.cast_le.2 hn))]

theorem intervalIntegrable_th (N : ℕ) (ω : Ω) (c d : ℝ) :
    IntervalIntegrable (fun u : ℝ => th α β z W ζ G N u.toNNReal ω) volume c d := by
  have hm : Measurable fun t : ℝ≥0 => th α β z W ζ G N t ω :=
    measurable_time_of_progressive (progressive_th (α := α) (β := β) S N) ω
  refine (intervalIntegrable_const (c := Cb α β N)).mono_fun'
    (hm.comp measurable_real_toNNReal).aestronglyMeasurable (ae_of_all _ fun u => ?_)
  show ‖th α β z W ζ G N u.toNNReal ω‖ ≤ Cb α β N
  rw [Real.norm_eq_abs]
  exact abs_th_le S N _ ω

theorem cont_be (N : ℕ) (ω : Ω) : Continuous fun t => be α β z B W ζ G N t ω := by
  have h := intervalIntegral.continuous_primitive (intervalIntegrable_th (α := α) (β := β) S N ω) 0
  exact (S.Bc ω).add (h.comp NNReal.continuous_coe)

/-- Before the cutoff the driving function solves the equation without drift. -/
theorem eqn_be {N : ℕ} (hN0 : 0 < N) {ω : Ω} (hω : ω ∈ G) {t : ℝ≥0}
    (ht : t < nu z W ζ G N ω) :
    W t ω = Real.sqrt a * be α β z B W ζ G N t ω
      + (∑ i, ∫ s in (0 : ℝ)..t, ρL i / (W s.toNNReal ω - VL i s.toNNReal ω))
      + (∑ j, ∫ s in (0 : ℝ)..t, ρR j / (W s.toNNReal ω - VR j s.toNNReal ω)) := by
  have hd : (∫ s in (0 : ℝ)..t, thf α β (fwdMap (fun r => W r.toNNReal ω) s z)) =
      ∫ u in (0 : ℝ)..t, th α β z W ζ G N u.toNNReal ω := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    have h0 : (0 : ℝ) ≤ t := NNReal.coe_nonneg t
    have hs' : s ∈ Icc (0 : ℝ) t := (Set.ext_iff.1 (uIcc_of_le h0) s).1 hs
    have h : s.toNNReal ≤ t := (Real.toNNReal_le_toNNReal hs'.2).trans_eq Real.toNNReal_coe
    show thf α β (fwdMap (fun r => W r.toNNReal ω) s z) = th α β z W ζ G N s.toNNReal ω
    rw [th_eq S hN0 hω (h.trans_lt ht), flow, Real.coe_toNNReal s hs'.1]
  have e : be α β z B W ζ G N t ω = B t ω + ∫ u in (0 : ℝ)..t, th α β z W ζ G N u.toNNReal ω :=
    rfl
  rw [S.eqn ω hω t (of_lt_nu S hω ht).2.1, hd, e]
  ring

/-! ### The word at the cutoff and the continuation -/

omit S in
def stepX (z : ℂ) (W : ℝ≥0 → Ω → ℝ) (ζ : Ω → ℝ≥0∞) (G : Set Ω) (N : ℕ) (X : ℝ≥0 → Ω → ℝ)
    (n : ℕ) (ω : Ω) : ℝ :=
  if (dyad n (flr n (nu z W ζ G N ω)) : ℝ≥0∞) < ζ ω then
    X (dyad n (flr n (nu z W ζ G N ω))) ω else 0

omit S in
def atNu (z : ℂ) (W : ℝ≥0 → Ω → ℝ) (ζ : Ω → ℝ≥0∞) (G : Set Ω) (N : ℕ) (X : ℝ≥0 → Ω → ℝ)
    (ω : Ω) : ℝ :=
  liminf (fun n => stepX z W ζ G N X n ω) atTop

theorem measurable_stepX {N : ℕ} {X : ℝ≥0 → Ω → ℝ} (hX : AdaptedBefore 𝓕 ζ X) (n : ℕ) :
    Measurable[(isStoppingTime_nu S N).measurableSpace] (stepX z W ζ G N X n) := by
  intro A hA
  set ν := nu z W ζ G N with hν
  set K : ℕ → Ω → ℝ := fun k ω => if (dyad n k : ℝ≥0∞) < ζ ω then X (dyad n k) ω else 0 with hK
  have hKm : ∀ k, Measurable[𝓕 (dyad n k)] (K k) := fun k =>
    measurable_killed_of_adaptedBefore hX (fun t => meas_zeta S t) (dyad n k)
  have hst : ∀ t, MeasurableSet[𝓕 t] {ω | ν ω ≤ t} := fun t => by
    simpa only [WithTop.coe_le_coe] using isStoppingTime_nu S N t
  have hmin : ∀ t, Measurable[𝓕 t] fun ω => min (ν ω) t := by
    intro t
    letI : MeasurableSpace Ω := 𝓕 t
    refine measurable_of_Iic fun s => ?_
    rcases lt_or_ge s t with h | h
    · have e : (fun ω => min (ν ω) t) ⁻¹' Iic s = {ω | ν ω ≤ s} := by
        ext ω
        simp [min_le_iff, not_le.2 h]
      rw [e]
      exact 𝓕.mono h.le _ (hst s)
    · have e : (fun ω => min (ν ω) t) ⁻¹' Iic s = univ := by
        ext ω
        simp [min_le_iff, h]
      rw [e]
      exact MeasurableSet.univ
  have key : ∀ t, MeasurableSet[𝓕 t] (stepX z W ζ G N X n ⁻¹' A ∩ {ω | ν ω ≤ t}) := by
    intro t
    have e : stepX z W ζ G N X n ⁻¹' A ∩ {ω | ν ω ≤ t} =
        ⋃ k : ℕ, ({ω | ν ω ≤ t} ∩ {ω | flr n (min (ν ω) t) = k}) ∩
          {ω | dyad n k ≤ t ∧ K k ω ∈ A} := by
      ext ω
      simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, mem_iUnion]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨flr n (ν ω), ⟨h2, by rw [min_eq_left h2]⟩, (dyad_flr_le n _).trans h2, ?_⟩
        simpa only [stepX, hK, ← hν] using h1
      · rintro ⟨k, ⟨h2, h3⟩, -, h4⟩
        rw [min_eq_left h2] at h3
        refine ⟨?_, h2⟩
        subst h3
        simpa only [stepX, hK, ← hν] using h4
    rw [e]
    refine MeasurableSet.iUnion fun k => MeasurableSet.inter ?_ ?_
    · refine (hst t).inter ?_
      have hfl : Measurable fun s : ℝ≥0 => flr n s :=
        Nat.measurable_floor.comp (measurable_id.mul_const _)
      exact (hfl.comp (hmin t)) (measurableSet_singleton k)
    · by_cases h : dyad n k ≤ t
      · simp only [h, true_and]
        exact 𝓕.mono h _ (hKm k hA)
      · simp only [h, false_and, Set.setOf_false, MeasurableSet.empty]
  refine ((isStoppingTime_nu S N).measurableSet _).2 ⟨?_, fun t => ?_⟩
  · have e : stepX z W ζ G N X n ⁻¹' A =
        ⋃ m : ℕ, stepX z W ζ G N X n ⁻¹' A ∩ {ω | ν ω ≤ (m : ℝ≥0)} := by
      ext ω
      simp only [mem_iUnion, mem_inter_iff, mem_ofPred_eq, exists_and_left, iff_self_and]
      exact fun _ => ⟨⌈ν ω⌉₊, Nat.le_ceil _⟩
    rw [e]
    exact MeasurableSet.iUnion fun m => le_iSup (fun t : ℝ≥0 => 𝓕 t) (m : ℝ≥0) _ (key m)
  · simpa only [WithTop.coe_le_coe] using key t

theorem measurable_atNu {N : ℕ} {X : ℝ≥0 → Ω → ℝ} (hX : AdaptedBefore 𝓕 ζ X) :
    Measurable[(isStoppingTime_nu S N).measurableSpace] (atNu z W ζ G N X) :=
  Measurable.liminf fun n => measurable_stepX S hX n

theorem atNu_eq {N : ℕ} {X : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hX : ContinuousOn (fun s => X s ω) {s | (s : ℝ≥0∞) < ζ ω})
    (h : (nu z W ζ G N ω : ℝ≥0∞) < ζ ω) : atNu z W ζ G N X ω = X (nu z W ζ G N ω) ω := by
  set ν := nu z W ζ G N ω with hν
  have hlt : ∀ n, (dyad n (flr n ν) : ℝ≥0∞) < ζ ω := fun n =>
    lt_of_le_of_lt (ENNReal.coe_le_coe.2 (dyad_flr_le n ν)) h
  have hopen : IsOpen {s : ℝ≥0 | (s : ℝ≥0∞) < ζ ω} :=
    isOpen_lt ENNReal.continuous_coe continuous_const
  have ht : Tendsto (fun n => stepX z W ζ G N X n ω) atTop (𝓝 (X ν ω)) := by
    have := (hX.continuousAt (hopen.mem_nhds h)).tendsto.comp (tendsto_dyad_flr ν)
    refine this.congr fun n => ?_
    simp only [stepX, ← hν, if_pos (hlt n), Function.comp_apply]
  exact ht.liminf_eq

/-- The word of force points seen from the driving value at the cutoff. -/
def pw (z : ℂ) (W : ℝ≥0 → Ω → ℝ) (VL : Fin nL → ℝ≥0 → Ω → ℝ) (VR : Fin nR → ℝ≥0 → Ω → ℝ)
    (ζ : Ω → ℝ≥0∞) (G : Set Ω) (N : ℕ) (ω : Ω) : MWord nL nR :=
  (fun i => atNu z W ζ G N (VL i) ω - atNu z W ζ G N W ω,
    fun j => atNu z W ζ G N (VR j) ω - atNu z W ζ G N W ω)

omit S in
def pg (ρL : Fin nL → ℝ) (ρR : Fin nR → ℝ) (z : ℂ) (W : ℝ≥0 → Ω → ℝ)
    (VL : Fin nL → ℝ≥0 → Ω → ℝ) (VR : Fin nR → ℝ≥0 → Ω → ℝ) (ζ : Ω → ℝ≥0∞) (G : Set Ω) (N : ℕ)
    (ω : Ω) : MWord nL nR :=
  if GoodWord ρL ρR (pw z W VL VR ζ G N ω) then pw z W VL VR ζ G N ω
  else (fun _ => -1, fun _ => 1)

omit S in
theorem good_dummy (ρL : Fin nL → ℝ) (ρR : Fin nR → ℝ) :
    GoodWord ρL ρR ((fun _ => -1, fun _ => 1) : MWord nL nR) := by
  refine ⟨fun _ _ => by norm_num, ⟨antitone_const, fun _ => by norm_num, monotone_const,
    fun _ => by norm_num⟩, ?_⟩
  have h1 : (-1 : ℝ) ≠ 0 := by norm_num
  have h2 : (1 : ℝ) ≠ 0 := one_ne_zero
  simp [ForceWord.ThresholdCondition, h1, h2]

omit S in
theorem good_pg (N : ℕ) (ω : Ω) : GoodWord ρL ρR (pg ρL ρR z W VL VR ζ G N ω) := by
  unfold pg
  split_ifs with h
  exacts [h, good_dummy ρL ρR]

theorem measurable_pg (N : ℕ) :
    Measurable[(isStoppingTime_nu S N).measurableSpace] (pg ρL ρR z W VL VR ζ G N) := by
  letI : MeasurableSpace Ω := (isStoppingTime_nu S N).measurableSpace
  have h : Measurable (pw z W VL VR ζ G N) :=
    (measurable_pi_iff.2 fun i => (measurable_atNu S (S.adVL i)).sub (measurable_atNu S S.adW)).prodMk
      (measurable_pi_iff.2 fun j => (measurable_atNu S (S.adVR j)).sub (measurable_atNu S S.adW))
  exact Measurable.ite (measurableSet_goodWord.preimage h) h measurable_const

/-- The word at the cutoff is good. -/
theorem pg_eq {N : ℕ} (hN0 : 0 < N) (hN : 1 / (N : ℝ) < z.im) {ω : Ω} (hω : ω ∈ G)
    (h : (nu z W ζ G N ω : ℝ≥0∞) < ζ ω) :
    pg ρL ρR z W VL VR ζ G N ω =
      (fun i => VL i (nu z W ζ G N ω) ω - W (nu z W ζ G N ω) ω,
        fun j => VR j (nu z W ζ G N ω) ω - W (nu z W ζ G N ω) ω) := by
  have hp := S.path ω hω
  have ew : atNu z W ζ G N W ω = W (nu z W ζ G N ω) ω := atNu_eq S (contW S hω) h
  have eL : ∀ i, atNu z W ζ G N (VL i) ω = VL i (nu z W ζ G N ω) ω := fun i =>
    atNu_eq S (hp.2.2.2.2.1 i) h
  have eR : ∀ j, atNu z W ζ G N (VR j) ω = VR j (nu z W ζ G N ω) ω := fun j =>
    atNu_eq S (hp.2.2.2.2.2.1 j) h
  have e : pw z W VL VR ζ G N ω =
      (fun i => VL i (nu z W ζ G N ω) ω - W (nu z W ζ G N ω) ω,
        fun j => VR j (nu z W ζ G N ω) ω - W (nu z W ζ G N ω) ω) := by
    unfold pw
    simp only [ew, eL, eR]
  have hgood : GoodWord ρL ρR (pw z W VL VR ζ G N ω) := by
    obtain ⟨T, hT1, hT2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 h
    have hb : IsSLEPathUpTo a xL xR ρL ρR (W · ω) (fun i => (VL i · ω)) (fun j => (VR j · ω))
        (fun t => (W t ω - (∑ i, ∫ s in (0 : ℝ)..t, ρL i / (W s.toNNReal ω - VL i s.toNNReal ω))
          - ∑ j, ∫ s in (0 : ℝ)..t, ρR j / (W s.toNNReal ω - VR j s.toNNReal ω)) / Real.sqrt a)
        (T : ℝ≥0∞) := by
      refine upTo_of_singular hp hT2.le fun t _ => ?_
      rw [mul_div_cancel₀ _ (Real.sqrt_pos.2 S.ha).ne']
      ring
    rw [e]
    exact Sec7.goodWord_of_isSLEPathUpTo hb S.hF (nu_pos S hN0 hN hω) hT1
  rw [pg, if_pos hgood, e]

omit S in
def cd (a α β : ℝ) (ρL : Fin nL → ℝ) (ρR : Fin nR → ℝ) (z : ℂ) (B W : ℝ≥0 → Ω → ℝ)
    (VL : Fin nL → ℝ≥0 → Ω → ℝ) (VR : Fin nR → ℝ≥0 → Ω → ℝ) (ζ : Ω → ℝ≥0∞) (G : Set Ω) (N : ℕ)
    (ω : Ω) : PCode :=
  enc (smPath (be α β z B W ζ G N) (nu z W ζ G N) ω)

/-- The lifetime of the continued evolution. -/
def zY (a α β : ℝ) (ρL : Fin nL → ℝ) (ρR : Fin nR → ℝ) (z : ℂ) (B W : ℝ≥0 → Ω → ℝ)
    (VL : Fin nL → ℝ≥0 → Ω → ℝ) (VR : Fin nR → ℝ≥0 → Ω → ℝ) (ζ : Ω → ℝ≥0∞) (G : Set Ω) (N : ℕ)
    (ω : Ω) : ℝ≥0∞ :=
  if (nu z W ζ G N ω : ℝ≥0∞) < ζ ω then
    (nu z W ζ G N ω : ℝ≥0∞) + lifeMax a ρL ρR (pg ρL ρR z W VL VR ζ G N ω)
      (cd a α β ρL ρR z B W VL VR ζ G N ω)
  else (nu z W ζ G N ω : ℝ≥0∞)

def wY (a α β : ℝ) (ρL : Fin nL → ℝ) (ρR : Fin nR → ℝ) (z : ℂ) (B W : ℝ≥0 → Ω → ℝ)
    (VL : Fin nL → ℝ≥0 → Ω → ℝ) (VR : Fin nR → ℝ≥0 → Ω → ℝ) (ζ : Ω → ℝ≥0∞) (G : Set Ω) (N : ℕ)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  if (nu z W ζ G N ω : ℝ≥0∞) < ζ ω then
    concatAt (nu z W ζ G N ω) (W · ω) (W (nu z W ζ G N ω) ω)
      (cw (maxCode a ρL ρR (pg ρL ρR z W VL VR ζ G N ω)
        (cd a α β ρL ρR z B W VL VR ζ G N ω))) t
  else W t ω

def vLY (a α β : ℝ) (ρL : Fin nL → ℝ) (ρR : Fin nR → ℝ) (z : ℂ) (B W : ℝ≥0 → Ω → ℝ)
    (VL : Fin nL → ℝ≥0 → Ω → ℝ) (VR : Fin nR → ℝ≥0 → Ω → ℝ) (ζ : Ω → ℝ≥0∞) (G : Set Ω) (N : ℕ)
    (i : Fin nL) (t : ℝ≥0) (ω : Ω) : ℝ :=
  if (nu z W ζ G N ω : ℝ≥0∞) < ζ ω then
    concatAt (nu z W ζ G N ω) (VL i · ω) (W (nu z W ζ G N ω) ω)
      (cvL (maxCode a ρL ρR (pg ρL ρR z W VL VR ζ G N ω)
        (cd a α β ρL ρR z B W VL VR ζ G N ω)) i) t
  else VL i t ω

def vRY (a α β : ℝ) (ρL : Fin nL → ℝ) (ρR : Fin nR → ℝ) (z : ℂ) (B W : ℝ≥0 → Ω → ℝ)
    (VL : Fin nL → ℝ≥0 → Ω → ℝ) (VR : Fin nR → ℝ≥0 → Ω → ℝ) (ζ : Ω → ℝ≥0∞) (G : Set Ω) (N : ℕ)
    (j : Fin nR) (t : ℝ≥0) (ω : Ω) : ℝ :=
  if (nu z W ζ G N ω : ℝ≥0∞) < ζ ω then
    concatAt (nu z W ζ G N ω) (VR j · ω) (W (nu z W ζ G N ω) ω)
      (cvR (maxCode a ρL ρR (pg ρL ρR z W VL VR ζ G N ω)
        (cd a α β ρL ρR z B W VL VR ζ G N ω)) j) t
  else VR j t ω

theorem lt_zY {N : ℕ} {t : ℝ≥0} {ω : Ω} (ht : t < nu z W ζ G N ω) :
    (t : ℝ≥0∞) < zY a α β ρL ρR z B W VL VR ζ G N ω := by
  unfold zY
  split_ifs
  · exact lt_of_lt_of_le (ENNReal.coe_lt_coe.2 ht) le_self_add
  · exact ENNReal.coe_lt_coe.2 ht

theorem stateY_eq {N : ℕ} {t : ℝ≥0} {ω : Ω} (ht : t < nu z W ζ G N ω) :
    wY a α β ρL ρR z B W VL VR ζ G N t ω = W t ω ∧
      (∀ i, vLY a α β ρL ρR z B W VL VR ζ G N i t ω = VL i t ω) ∧
      ∀ j, vRY a α β ρL ρR z B W VL VR ζ G N j t ω = VR j t ω := by
  refine ⟨?_, fun i => ?_, fun j => ?_⟩
  · unfold wY; split_ifs
    exacts [concatAt_of_lt ht, rfl]
  · unfold vLY; split_ifs
    exacts [concatAt_of_lt ht, rfl]
  · unfold vRY; split_ifs
    exacts [concatAt_of_lt ht, rfl]

/-- The path up to the cutoff, continued, is an integrated path driven by the new noise. -/
theorem ae_pathY [IsProbabilityMeasure P] [𝓕.IsRightContinuous] {N : ℕ} (hN0 : 0 < N)
    (hN : 1 / (N : ℝ) < z.im) :
    ∀ᵐ ω ∂(Qm α β z P 𝓕 B W ζ G N),
      IsIntegratedSLEPath a xL xR ρL ρR (wY a α β ρL ρR z B W VL VR ζ G N · ω)
        (fun i => (vLY a α β ρL ρR z B W VL VR ζ G N i · ω))
        (fun j => (vRY a α β ρL ρR z B W VL VR ζ G N j · ω))
        (be α β z B W ζ G N · ω) (zY a α β ρL ρR z B W VL VR ζ G N ω) := by
  obtain ⟨hQ, hbm⟩ := girsanov S (α := α) (β := β) N
  have := hQ.isProb
  have hcont := ae_solution_random_word (ρL := ρL) (ρR := ρR) S.ha hbm (cont_be S N)
    (isStoppingTime_nu S N) (measurable_pg (ρL := ρL) (ρR := ρR) S N)
    (ae_of_all _ (good_pg (ρL := ρL) (ρR := ρR) (z := z) (W := W) (VL := VL) (VR := VR)
      (ζ := ζ) (G := G) N))
  filter_upwards [hQ.ac.ae_le S.Gae, hcont] with ω hω hsol
  set ν := nu z W ζ G N ω with hν
  have hp := S.path ω hω
  have hν0 : 0 < ν := nu_pos S hN0 hN hω
  have hup : IsSLEPathUpTo a xL xR ρL ρR (W · ω) (fun i => (VL i · ω)) (fun j => (VR j · ω))
      (be α β z B W ζ G N · ω) (ν : ℝ≥0∞) :=
    upTo_of_singular hp (nu_le_zeta S N ω) fun t ht =>
      eqn_be S hN0 hω (ENNReal.coe_lt_coe.1 ht)
  by_cases h : (ν : ℝ≥0∞) < ζ ω
  · have hopen : IsOpen {s : ℝ≥0 | (s : ℝ≥0∞) < ζ ω} :=
      isOpen_lt ENNReal.continuous_coe continuous_const
    have hc : ContinuousAt (fun t => (W t ω, fun i => VL i t ω, fun j => VR j t ω)) ν :=
      ((contW S hω).continuousAt (hopen.mem_nhds h)).prodMk
        ((continuousAt_pi.2 fun i => (hp.2.2.2.2.1 i).continuousAt (hopen.mem_nhds h)).prodMk
          (continuousAt_pi.2 fun j => (hp.2.2.2.2.2.1 j).continuousAt (hopen.mem_nhds h)))
    have h2 := hsol.1
    have eword := pg_eq (ρL := ρL) (ρR := ρR) S hN0 hN hω h
    have e1 := congrArg Prod.fst eword
    have e2 := congrArg Prod.snd eword
    dsimp only at e1 e2
    rw [← hν] at e1 e2
    have h2' : IsIntegratedSLEPath a (fun i => VL i ν ω - W ν ω) (fun j => VR j ν ω - W ν ω) ρL ρR
        (cw (maxCode a ρL ρR (pg ρL ρR z W VL VR ζ G N ω)
          (cd a α β ρL ρR z B W VL VR ζ G N ω)))
        (cvL (maxCode a ρL ρR (pg ρL ρR z W VL VR ζ G N ω)
          (cd a α β ρL ρR z B W VL VR ζ G N ω)))
        (cvR (maxCode a ρL ρR (pg ρL ρR z W VL VR ζ G N ω)
          (cd a α β ρL ρR z B W VL VR ζ G N ω)))
        (smPath (be α β z B W ζ G N) (nu z W ζ G N) ω)
        (lifeMax a ρL ρR (pg ρL ρR z W VL VR ζ G N ω)
          (cd a α β ρL ρR z B W VL VR ζ G N ω)) := by
      rw [← e1, ← e2]
      exact h2
    have key := Sec2.IsSLEPathUpTo.isIntegratedSLEPath_concat_closed hup hν0 hc
      (cont_be S N ω).continuousAt h2' fun _ => rfl
    have h' : (nu z W ζ G N ω : ℝ≥0∞) < ζ ω := h
    have ew : (wY a α β ρL ρR z B W VL VR ζ G N · ω) = concatAt ν (W · ω) (W ν ω)
        (cw (maxCode a ρL ρR (pg ρL ρR z W VL VR ζ G N ω)
          (cd a α β ρL ρR z B W VL VR ζ G N ω))) := by
      funext t; simp only [wY, if_pos h', hν]
    have eL : (fun i => (vLY a α β ρL ρR z B W VL VR ζ G N i · ω)) = fun i =>
        concatAt ν (VL i · ω) (W ν ω) (cvL (maxCode a ρL ρR (pg ρL ρR z W VL VR ζ G N ω)
          (cd a α β ρL ρR z B W VL VR ζ G N ω)) i) := by
      funext i t; simp only [vLY, if_pos h', hν]
    have eR : (fun j => (vRY a α β ρL ρR z B W VL VR ζ G N j · ω)) = fun j =>
        concatAt ν (VR j · ω) (W ν ω) (cvR (maxCode a ρL ρR (pg ρL ρR z W VL VR ζ G N ω)
          (cd a α β ρL ρR z B W VL VR ζ G N ω)) j) := by
      funext j t; simp only [vRY, if_pos h', hν]
    have ez : zY a α β ρL ρR z B W VL VR ζ G N ω = (ν : ℝ≥0∞) +
        lifeMax a ρL ρR (pg ρL ρR z W VL VR ζ G N ω)
          (cd a α β ρL ρR z B W VL VR ζ G N ω) := by
      simp only [zY, if_pos h', hν]
    rw [ew, eL, eR, ez]
    exact key
  · have h' : ¬ (nu z W ζ G N ω : ℝ≥0∞) < ζ ω := h
    have hνζ : (ν : ℝ≥0∞) = ζ ω := le_antisymm (nu_le_zeta S N ω) (not_lt.1 h)
    have ew : (wY a α β ρL ρR z B W VL VR ζ G N · ω) = (W · ω) := by
      funext t; simp only [wY, if_neg h']
    have eL : (fun i => (vLY a α β ρL ρR z B W VL VR ζ G N i · ω)) = fun i => (VL i · ω) := by
      funext i t; simp only [vLY, if_neg h']
    have eR : (fun j => (vRY a α β ρL ρR z B W VL VR ζ G N j · ω)) = fun j => (VR j · ω) := by
      funext j t; simp only [vRY, if_neg h']
    have ez : zY a α β ρL ρR z B W VL VR ζ G N ω = (ν : ℝ≥0∞) := by
      simp only [zY, if_neg h', hν]
    rw [ew, eL, eR, ez]
    refine path_of_upTo hup (by simpa using hν0.ne') fun T hT0 hT => ?_
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hlim⟩ := hp
    refine (hlim T hT0 (hT.trans hνζ)).resolve_left fun hto => ?_
    have hTν : T = ν := by exact_mod_cast hT
    have hN' : (0 : ℝ) < 1 / N := one_div_pos.2 (Nat.cast_pos.2 hN0)
    have hT0' : (0 : ℝ) < T := NNReal.coe_pos.2 hT0
    have : NeBot (𝓝[<] (T : ℝ)) := inferInstance
    obtain ⟨s, h1, h2⟩ := ((hto.eventually (gt_mem_nhds hN')).and
      (Ioo_mem_nhdsLT hT0')).exists
    have hsν : s.toNNReal < nu z W ζ G N ω := by
      rw [← hν, ← hTν]
      exact (Real.toNNReal_lt_iff_lt_coe h2.1.le).2 h2.2
    have h3 := (of_lt_nu S hω hsν).2.2
    rw [flow, Real.coe_toNNReal s h2.1.le] at h3
    exact absurd h3 (not_lt.2 h1.le)

/-- The continued process is adapted before its lifetime. -/
theorem adapted_Y [𝓕.IsRightContinuous] [IsProbabilityMeasure P] (N : ℕ) (t : ℝ≥0) (A : Set ℝ)
    (hA : MeasurableSet A) (X : ℝ≥0 → Ω → ℝ) (hX : AdaptedBefore 𝓕 ζ X)
    (pr : ℝ × (Fin nL → ℝ) × (Fin nR → ℝ) → ℝ) (hpr : Measurable pr) (Y : ℝ≥0 → Ω → ℝ)
    (hY1 : ∀ ω s, s < nu z W ζ G N ω → Y s ω = X s ω)
    (hY2 : ∀ ω, (nu z W ζ G N ω : ℝ≥0∞) < ζ ω → nu z W ζ G N ω ≤ t →
      Y t ω = W (nu z W ζ G N ω) ω +
        pr (stateAt (maxCode a ρL ρR (pg ρL ρR z W VL VR ζ G N ω)
          (cd a α β ρL ρR z B W VL VR ζ G N ω)) (t - nu z W ζ G N ω))) :
    MeasurableSet[𝓕 t] {ω | (t : ℝ≥0∞) < zY a α β ρL ρR z B W VL VR ζ G N ω ∧ Y t ω ∈ A} := by
  set ν := nu z W ζ G N with hν
  set p := pg ρL ρR z W VL VR ζ G N with hp
  have hst := isStoppingTime_nu S N
  have hle : MeasurableSet[𝓕 t] {ω | ν ω ≤ t} := by
    simpa only [WithTop.coe_le_coe] using hst t
  -- the state of the continuation
  set E : Set Ω := {ω | ν ω ≤ t ∧ ((t - ν ω : ℝ≥0) : ℝ≥0∞) < lifeMax a ρL ρR (p ω)
    (cd a α β ρL ρR z B W VL VR ζ G N ω)} with hE
  set st : Ω → ℝ × (Fin nL → ℝ) × (Fin nR → ℝ) := fun ω =>
    stateAt (maxCode a ρL ρR (p ω) (cd a α β ρL ρR z B W VL VR ζ G N ω)) (t - ν ω) with hstd
  have hbm := (girsanov S (α := α) (β := β) N).2
  have hkey : ∀ D : Set (ℝ × (Fin nL → ℝ) × (Fin nR → ℝ)), MeasurableSet D →
      MeasurableSet[𝓕 t] (E ∩ st ⁻¹' D) := by
    intro D hD
    have h := measurableSet_state_continued (a := a) (ρL := ρL) (ρR := ρR) hst
      (measurable_pg (ρL := ρL) (ρR := ρR) S N)
      (fun ω => (good_pg (ρL := ρL) (ρR := ρR) (z := z) (W := W) (VL := VL) (VR := VR)
        (ζ := ζ) (G := G) N ω).1)
      (B := be α β z B W ζ G N) hbm.2.1 (cont_be S N) t hD
    have e : E ∩ st ⁻¹' D = {ω | ν ω ≤ t ∧
        ((t - ν ω : ℝ≥0) : ℝ≥0∞) < lifeMax a ρL ρR (p ω)
          (enc fun v => be α β z B W ζ G N (ν ω + v) ω - be α β z B W ζ G N (ν ω) ω) ∧
        stateAt (maxCode a ρL ρR (p ω)
          (enc fun v => be α β z B W ζ G N (ν ω + v) ω - be α β z B W ζ G N (ν ω) ω))
            (t - ν ω) ∈ D} := by
      ext ω
      exact and_assoc
    rw [e]
    exact h
  set K : Ω → Prop := fun ω => (ν ω : ℝ≥0∞) < ζ ω with hKd
  have hK : MeasurableSet[𝓕 t] ({ω | ν ω ≤ t} ∩ {ω | K ω}) := by
    have e : {ω | ν ω ≤ t} ∩ {ω | K ω} =
        (⋃ q : ℚ, {ω | ν ω ≤ min (Real.toNNReal q) t} ∩
          {ω | ((min (Real.toNNReal q) t : ℝ≥0) : ℝ≥0∞) < ζ ω}) ∪
        ({ω | ν ω ≤ t} ∩ {ω | (t : ℝ≥0∞) < ζ ω}) := by
      ext ω
      simp only [mem_inter_iff, mem_ofPred_eq, mem_union, mem_iUnion, hKd]
      constructor
      · rintro ⟨h1, h2⟩
        by_cases h3 : (t : ℝ≥0∞) < ζ ω
        · exact Or.inr ⟨h1, h3⟩
        obtain ⟨r, -, hr1, hr2⟩ := ENNReal.lt_iff_exists_rat_btwn.1 h2
        have hr3 : Real.toNNReal r ≤ t :=
          ENNReal.coe_le_coe.1 (hr2.le.trans (not_lt.1 h3))
        refine Or.inl ⟨r, ?_, ?_⟩
        · rw [min_eq_left hr3]
          exact (ENNReal.coe_lt_coe.1 hr1).le
        · rw [min_eq_left hr3]
          exact hr2
      · rintro (⟨r, h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨h1.trans (min_le_right _ _), lt_of_le_of_lt (ENNReal.coe_le_coe.2 h1) h2⟩
        · exact ⟨h1, lt_of_le_of_lt (ENNReal.coe_le_coe.2 h1) h2⟩
    rw [e]
    refine MeasurableSet.union (MeasurableSet.iUnion fun q => ?_)
      (hle.inter (meas_zeta S t))
    have hq : min (Real.toNNReal q) t ≤ t := min_le_right _ _
    refine 𝓕.mono hq _ (MeasurableSet.inter ?_ (meas_zeta S _))
    simpa only [WithTop.coe_le_coe] using hst (min (Real.toNNReal q) t)
  have hat : ∀ ω, K ω → atNu z W ζ G N W ω = W (ν ω) ω := by
    intro ω h
    by_cases hω : ω ∈ G
    · exact atNu_eq S (contW S hω) h
    have h0 : ν ω = 0 := by simp [hν, nu, hω]
    have h0' : nu z W ζ G N ω = 0 := h0
    have hζ0 : 0 < ζ ω := by simpa [hKd, h0] using h
    have hd : ∀ n, dyad n (flr n 0) = 0 := fun n => by simp [dyad, flr]
    have : (fun n => stepX z W ζ G N W n ω) = fun _ => W 0 ω := by
      funext n
      simp [stepX, h0', hd, hζ0]
    unfold atNu
    rw [this, h0]
    exact liminf_const _
  have hum : Measurable[𝓕 t] fun ω => if ν ω ≤ t ∧ K ω then W (ν ω) ω else 0 := by
    intro D hD
    have hm := measurable_atNu (N := N) S S.adW
    have h1 : MeasurableSet[𝓕 t] (atNu z W ζ G N W ⁻¹' D ∩ {ω | ν ω ≤ t}) := by
      have h := ((hst.measurableSet _).1 (hm hD)).2 t
      simpa only [WithTop.coe_le_coe] using h
    have e : (fun ω => if ν ω ≤ t ∧ K ω then W (ν ω) ω else 0) ⁻¹' D =
        (({ω | ν ω ≤ t} ∩ {ω | K ω}) ∩ (atNu z W ζ G N W ⁻¹' D ∩ {ω | ν ω ≤ t})) ∪
          (({ω | ν ω ≤ t} ∩ {ω | K ω})ᶜ ∩ {_ω | (0 : ℝ) ∈ D}) := by
      ext ω
      by_cases h : ν ω ≤ t ∧ K ω
      · have h2 : ω ∈ {ω | ν ω ≤ t} ∩ {ω | K ω} := h
        constructor
        · intro hD'
          rw [mem_preimage, if_pos h] at hD'
          exact Or.inl ⟨h2, show atNu z W ζ G N W ω ∈ D by rw [hat ω h.2]; exact hD', h.1⟩
        · rintro (⟨-, h3, -⟩ | ⟨h3, -⟩)
          · rw [mem_preimage, hat ω h.2] at h3
            rwa [mem_preimage, if_pos h]
          · exact absurd h2 h3
      · have h2 : ω ∉ {ω | ν ω ≤ t} ∩ {ω | K ω} := h
        constructor
        · intro hD'
          rw [mem_preimage, if_neg h] at hD'
          exact Or.inr ⟨h2, hD'⟩
        · rintro (⟨h3, -⟩ | ⟨-, h3⟩)
          · exact absurd h3 h2
          · rw [mem_preimage, if_neg h]
            exact h3
    rw [e]
    exact (hK.inter h1).union (hK.compl.inter (MeasurableSet.const _))
  have hEm : MeasurableSet[𝓕 t] E := by simpa using hkey univ MeasurableSet.univ
  have hstm : Measurable[𝓕 t] fun ω => if ω ∈ E then st ω else 0 := by
    intro D hD
    have e : (fun ω => if ω ∈ E then st ω else 0) ⁻¹' D =
        (E ∩ st ⁻¹' D) ∪ (Eᶜ ∩ {_ω | (0 : ℝ × (Fin nL → ℝ) × (Fin nR → ℝ)) ∈ D}) := by
      ext ω
      by_cases h : ω ∈ E <;> simp [h]
    rw [e]
    exact (hkey D hD).union (hEm.compl.inter (MeasurableSet.const _))
  have e : {ω | (t : ℝ≥0∞) < zY a α β ρL ρR z B W VL VR ζ G N ω ∧ Y t ω ∈ A} =
      ({ω | ν ω ≤ t}ᶜ ∩ {ω | (t : ℝ≥0∞) < ζ ω ∧ X t ω ∈ A}) ∪
        (({ω | ν ω ≤ t} ∩ {ω | K ω}) ∩ (E ∩ (fun ω =>
          (if ν ω ≤ t ∧ K ω then W (ν ω) ω else 0) + pr (if ω ∈ E then st ω else 0)) ⁻¹' A)) := by
    ext ω
    by_cases h : ν ω ≤ t
    swap
    · have h' : t < nu z W ζ G N ω := not_le.1 h
      have h1 := lt_zY S (a := a) (α := α) (β := β) (ρL := ρL) (ρR := ρR) (B := B) (VL := VL)
        (VR := VR) h'
      have h2 : (t : ℝ≥0∞) < ζ ω :=
        lt_of_lt_of_le (ENNReal.coe_lt_coe.2 h') (nu_le_zeta S N ω)
      simp [h, h1, h2, hY1 ω t h']
    by_cases hk : K ω
    swap
    · have h1 : ¬ (t : ℝ≥0∞) < zY a α β ρL ρR z B W VL VR ζ G N ω := by
        have hk' : ¬ (nu z W ζ G N ω : ℝ≥0∞) < ζ ω := hk
        rw [zY, if_neg hk', not_lt]
        exact ENNReal.coe_le_coe.2 h
      simp [h, hk, h1]
    have hk' : (nu z W ζ G N ω : ℝ≥0∞) < ζ ω := hk
    have hz : (t : ℝ≥0∞) < zY a α β ρL ρR z B W VL VR ζ G N ω ↔ ω ∈ E := by
      have h1 : ((t - ν ω : ℝ≥0) : ℝ≥0∞) = (t : ℝ≥0∞) - (ν ω : ℝ≥0∞) := ENNReal.coe_sub
      rw [zY, if_pos hk']
      show _ ↔ ν ω ≤ t ∧ _
      rw [and_iff_right h, h1, ENNReal.sub_lt_iff_lt_left ENNReal.coe_ne_top
        (ENNReal.coe_le_coe.2 h)]
    simp only [mem_ofPred_eq, mem_union, mem_inter_iff, mem_compl_iff, mem_preimage, h, hk,
      not_true_eq_false, false_and, false_or, true_and, and_self, if_true, hz]
    refine and_congr_right fun hE' => ?_
    rw [hY2 ω hk' h, if_pos hE']
  rw [e]
  exact (hle.compl.inter (hX t A hA)).union (hK.inter (hEm.inter ((hum.add (hpr.comp hstm)) hA)))

end Cut

end IGBlueprint.PrintedIV.DriveLaw
