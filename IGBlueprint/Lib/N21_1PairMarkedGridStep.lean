import IGBlueprint.Lib.N21_1PairMarkedValidity
import IGBlueprint.Lib.N21_1PairMarkedReflect
import IGBlueprint.Lib.N21_1PairGrid
import InteractingSLE.Spec.Sec4.RepulsionNoncollision

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal Real

namespace IGBlueprint.Lib.N21_1Pair

/-- Keep the two gap coordinates nonnegative on unsuccessful grid cells.
Successful cells already have nonnegative gaps and are unaffected. -/
def nonnegMarkedPair {ι : Type*} (v : MarkedPairState ι) : MarkedPairState ι :=
  (max 0 v.1,(max 0 v.2.1,v.2.2))

theorem continuous_nonnegMarkedPair {ι : Type*} [Fintype ι] : Continuous (@nonnegMarkedPair ι) :=
  (continuous_const.max continuous_fst).prodMk ((continuous_const.max (continuous_fst.comp continuous_snd)).prodMk
    (continuous_snd.comp continuous_snd))

theorem nonnegMarkedPair_of_nonneg {ι : Type*} {v : MarkedPairState ι} (hx : 0 ≤ v.1) (hy : 0 ≤ v.2.1) :
    nonnegMarkedPair v=v := by rcases v with ⟨x,y,w,z⟩; simp [nonnegMarkedPair,max_eq_right hx,max_eq_right hy]

/-- Choose a one-sided marked window from the initially larger gap and
solve it on the original filtered Brownian experiment. On each sample
satisfying the crossing criterion the chosen window is the actual full
marked pair solution throughout that cell. -/
theorem exists_chosen_marked_window {Ω : Type} {ι : Type*} [mΩ : MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} {q μ l r m : ℝ}
    (hq : 0 < q) (hl : -2 < l) (hr : -2 < r) (hm : 0 < m)
    {z : Ω → MarkedPairState ι} (hzm : Measurable[F 0] z) (hz : ∀ ω, 0 ≤ (z ω).1 ∧ 0 ≤ (z ω).2.1)
    (hnull : ∀ A : Set Ω, MeasurableSet A → P A = 0 → MeasurableSet[F 0] A)
    {B : ℝ≥0 → Ω → ℝ} (hB : IsFilteredBrownianReal F B P)
    (hBc : ∀ ω, Continuous (B · ω)) (hB₀ : ∀ ω, B 0 ω = 0)
    {rem c : ℝ → ℝ} {L M : ℝ≥0} (dr : MarkedPairDrifts ι)
    (hR : LipschitzWith 51 rem) (hRb : ∀ x, |rem x| ≤ 5)
    (hc : LipschitzWith L c) (hcb : ∀ y, |c y| ≤ (M:ℝ))
    (hce : ∀ y ≥ m/4, c y=2/y+rem y) (T : ℝ≥0) :
    ∃ U : IterPaths F z, (∀ t ω, 0 ≤ (U.1 t ω).1 ∧ 0 ≤ (U.1 t ω).2.1) ∧
      ∀ᵐ ω ∂P, m ≤ (z ω).1+(z ω).2.1 →
      ∀ D ≥ 0, (∀ t ≤ T, |Real.sqrt q*B t ω| ≤ D) →
      (let A := D+markedDriftBound dr q μ l r M*T
       A+|r/(r+2)| *(A+Real.sqrt (2*(r+2)*(T:ℝ))) < m/4) →
      (let A := D+markedDriftBound dr.reflect q (-μ) r l M*T
       A+|l/(l+2)| *(A+Real.sqrt (2*(l+2)*(T:ℝ))) < m/4) →
      MarkedPairPath q μ l r rem dr (B · ω) (fun t => U.1 t ω) T := by
  classical
  obtain ⟨U₁,hU₁⟩ := exists_marked_left_window (μ := μ) (l := l) hq hr dr hR hRb hc hcb hzm
    (fun ω => (hz ω).1) hnull hB hBc hB₀ T
  let z' (ω : Ω) := markedReflectState (z ω)
  have hz'm : Measurable[F 0] z' := continuous_markedReflectState.measurable.comp hzm
  have hB' : IsFilteredBrownianReal F (fun t ω => -B t ω) P := hB.neg
  obtain ⟨U₂,hU₂⟩ := exists_marked_left_window (μ := -μ) (l := r) (r := l) hq hl dr.reflect hR hRb hc hcb hz'm
    (fun ω => (hz ω).2) hnull hB' (fun ω => (hBc ω).neg) (fun ω => by simp [hB₀]) T
  let S := {ω | (z ω).1 ≤ (z ω).2.1}
  have hS : MeasurableSet[F 0] S := by
    letI : MeasurableSpace Ω := F 0
    exact measurableSet_le hzm.fst hzm.snd.fst
  let U (t : ℝ≥0) (ω : Ω) := nonnegMarkedPair (if ω ∈ S then U₁.1 t ω else markedReflectState (U₂.1 t ω))
  have hUm (t : ℝ≥0) : Measurable[F t] (U t) :=
    continuous_nonnegMarkedPair.measurable.comp (Measurable.ite (F.mono zero_le S hS) (U₁.2.1 t)
      (continuous_markedReflectState.measurable.comp (U₂.2.1 t)))
  have hUc (ω : Ω) : Continuous (U · ω) := by
    by_cases hω : ω ∈ S
    · have he : (fun t => U t ω) = nonnegMarkedPair ∘ (fun t => U₁.1 t ω) := by funext t; simp [U,hω]
      rw [he]; exact continuous_nonnegMarkedPair.comp (U₁.2.2.1 ω)
    · have he : (fun t => U t ω) = nonnegMarkedPair ∘ markedReflectState ∘ (fun t => U₂.1 t ω) := by funext t; simp [U,hω]
      rw [he]; exact continuous_nonnegMarkedPair.comp (continuous_markedReflectState.comp (U₂.2.2.1 ω))
  have hU₀ (ω : Ω) : U 0 ω=z ω := by
    simp only [U,U₁.2.2.2,U₂.2.2.2,z',markedReflectState_involutive,ite_self]
    exact nonnegMarkedPair_of_nonneg (hz ω).1 (hz ω).2
  refine ⟨⟨U,hUm,hUc,hU₀⟩,fun t ω => ⟨le_max_left _ _,le_max_left _ _⟩,?_⟩
  filter_upwards [hU₁,hU₂] with ω hw₁ hw₂
  intro hm₀ D hD hnoise hsmall₁ hsmall₂
  have hpos (v : Ω → MarkedPairState ι) (V : IterPaths F v)
      (hv : ∀ t, 0 ≤ (V.1 t ω).1) (hn : volume {u : ℝ | 0 ≤ u ∧ (V.1 u.toNNReal ω).1=0}=0) :
      ∀ᵐ u ∂volume.restrict (Icc 0 (T:ℝ)), 0 < (V.1 u.toNNReal ω).1 := by
    have ha : ∀ᵐ u : ℝ ∂volume, ¬(0 ≤ u ∧ (V.1 u.toNNReal ω).1=0) := by
      rw [ae_iff]; simpa only [not_not] using hn
    filter_upwards [ae_restrict_of_ae ha,ae_restrict_mem measurableSet_Icc] with u hu hmem
    exact lt_of_le_of_ne (hv _) (fun he => hu ⟨hmem.1,he.symm⟩)
  by_cases hω : ω ∈ S
  · have hY₀ : m/2 ≤ (U₁.1 0 ω).2.1 := by
      rw [U₁.2.2.2]
      have hh : (z ω).1 ≤ (z ω).2.1 := hω
      linarith
    have hEq (t : ℝ≥0) (ht : t ≤ T) := hw₁.2.2.2 t ht
    have hpos' := hpos z U₁ hw₁.1 hw₁.2.1
    have hbound := marked_left_window_valid hq hr hm M.2 hD dr hR.continuous hc.continuous hRb hcb
      (U₁.2.2.1 ω) (hw₁.1 0) hY₀ hnoise (hw₁.2.2.1 T) hpos'
      (fun t ht => by simpa only [U₁.2.2.2] using hEq t ht) hsmall₁
    have hh := markedPairPath_of_left_window dr (show 0 < m/4 by positivity) hR.continuous hc.continuous hce
      (U₁.2.2.1 ω) (fun t _ => hw₁.1 t) (fun t ht => (hbound t ht).le) (hw₁.2.2.1 T) hpos'
      (fun t ht => by simpa only [U₁.2.2.2] using hEq t ht)
    exact hh.congr fun t ht => by
      simp only [U,hω,if_true]
      rw [nonnegMarkedPair_of_nonneg (hw₁.1 t) ((show 0 ≤ m/4 by positivity).trans (hbound t ht).le)]
  · have hY₀ : m/2 ≤ (U₂.1 0 ω).2.1 := by
      rw [U₂.2.2.2]
      have hh : (z ω).2.1 ≤ (z ω).1 := le_of_not_ge hω
      change m/2 ≤ (z ω).1
      linarith
    have hnoise' (t : ℝ≥0) (ht : t ≤ T) : |Real.sqrt q*(-B t ω)| ≤ D := by simpa only [mul_neg,abs_neg] using hnoise t ht
    have hpos' := hpos z' U₂ hw₂.1 hw₂.2.1
    have hbound := marked_left_window_valid hq hl hm M.2 hD dr.reflect hR.continuous hc.continuous hRb hcb
      (U₂.2.2.1 ω) (hw₂.1 0) hY₀ hnoise' (hw₂.2.2.1 T) hpos'
      (fun t ht => by simpa only [U₂.2.2.2] using hw₂.2.2.2 t ht) hsmall₂
    have hh := markedPairPath_of_left_window dr.reflect (show 0 < m/4 by positivity) hR.continuous hc.continuous hce
      (U₂.2.2.1 ω) (fun t _ => hw₂.1 t) (fun t ht => (hbound t ht).le) (hw₂.2.2.1 T) hpos'
      (fun t ht => by simpa only [U₂.2.2.2] using hw₂.2.2.2 t ht)
    have hh' : MarkedPairPath q μ l r rem dr (B · ω) (fun t => markedReflectState (U₂.1 t ω)) T := by
      have hnoiseEq : -(fun t => -B t ω) = (B · ω) := by funext t; simp
      simpa only [neg_neg,MarkedPairDrifts.reflect_reflect,hnoiseEq] using hh.reflect
    exact hh'.congr fun t ht => by
      simp only [U,hω,if_false]
      rw [nonnegMarkedPair_of_nonneg ((show 0 ≤ m/4 by positivity).trans (hbound t ht).le) (hw₂.1 t)]

end IGBlueprint.Lib.N21_1Pair
