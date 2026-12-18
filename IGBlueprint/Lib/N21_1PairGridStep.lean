import IGBlueprint.Lib.N21_1PairExtendedPath
import IGBlueprint.Lib.N21_1PairGrid
import InteractingSLE.Spec.Sec4.RepulsionNoncollision

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal Real

namespace IGBlueprint.Lib.N21_1Pair

/-- Reflect the pair state when the second gap is the singular one. -/
def reflectPair (v : ℝ × (ℝ × ℝ)) : ℝ × (ℝ × ℝ) := (v.2.1,(v.1,-v.2.2))

theorem continuous_reflectPair : Continuous reflectPair :=
  (continuous_fst.comp continuous_snd).prodMk (continuous_fst.prodMk (continuous_snd.comp continuous_snd).neg)

theorem reflectPair_reflectPair (v : ℝ × (ℝ × ℝ)) : reflectPair (reflectPair v) = v := by
  rcases v with ⟨x,y,w⟩
  simp [reflectPair]

/-- Project the two gaps to nonnegative values on the exceptional sample
paths and after an unsuccessful grid cell. On a successful cell the
projection is the identity. -/
def nonnegPair (v : ℝ × (ℝ × ℝ)) : ℝ × (ℝ × ℝ) := (max 0 v.1,(max 0 v.2.1,v.2.2))

theorem continuous_nonnegPair : Continuous nonnegPair :=
  (continuous_const.max continuous_fst).prodMk
    ((continuous_const.max (continuous_fst.comp continuous_snd)).prodMk (continuous_snd.comp continuous_snd))

theorem nonnegPair_of_nonneg {v : ℝ × (ℝ × ℝ)} (hx : 0 ≤ v.1) (hy : 0 ≤ v.2.1) :
    nonnegPair v = v := by
  rcases v with ⟨x,y,w⟩
  simp [nonnegPair,max_eq_right hx,max_eq_right hy]

/-- An adapted extended pair window chosen from the initial larger gap.
The conclusion is the actual two-sided extended system on every sample
where the Brownian oscillation ensures validity through the cell. -/
theorem exists_chosen_pair_window {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} {q μ l r m : ℝ}
    (hq : 0 < q) (hl : -2 < l) (hr : -2 < r) (hm : 0 < m)
    {z : Ω → ℝ × (ℝ × ℝ)} (hzm : Measurable[F 0] z) (hz : ∀ ω, 0 ≤ (z ω).1 ∧ 0 ≤ (z ω).2.1)
    (hnull : ∀ A : Set Ω, MeasurableSet A → P A = 0 → MeasurableSet[F 0] A)
    {B : ℝ≥0 → Ω → ℝ} (hB : IsFilteredBrownianReal F B P)
    (hBc : ∀ ω, Continuous (B · ω)) (hB₀ : ∀ ω, B 0 ω = 0)
    {R c : ℝ → ℝ} {L M : ℝ≥0}
    (hR : LipschitzWith 51 R) (hRb : ∀ x, |R x| ≤ 5)
    (hc : LipschitzWith L c) (hcb : ∀ y, |c y| ≤ (M:ℝ))
    (hce : ∀ y ≥ m/4, c y = 2/y+R y) (T : ℝ≥0) :
    ∃ U : IterPaths F z, (∀ t ω, 0 ≤ (U.1 t ω).1 ∧ 0 ≤ (U.1 t ω).2.1) ∧
    ∀ᵐ ω ∂P, m ≤ (z ω).1+(z ω).2.1 →
      ∀ D ≥ 0, (∀ t ≤ T, |Real.sqrt q*B t ω| ≤ D) →
      (let A := D+extendedDriftBound q μ l r M*T
       A+|r/(r+2)| *(A+Real.sqrt (2*(r+2)*(T:ℝ))) < m/4) →
      (let A := D+extendedDriftBound q (-μ) r l M*T
       A+|l/(l+2)| *(A+Real.sqrt (2*(l+2)*(T:ℝ))) < m/4) →
      ExtendedPairPath q μ l r R (B · ω) (fun t => (U.1 t ω).1)
        (fun t => (U.1 t ω).2.1) (fun t => (U.1 t ω).2.2) T := by
  classical
  obtain ⟨U₁,hU₁⟩ := exists_extended_pair_window (μ := μ) (l := l) hq hr hzm
    (fun ω => (hz ω).1) hnull hB hBc hB₀ hR hRb hc hcb T
  let z' (ω : Ω) := reflectPair (z ω)
  have hz'm : Measurable[F 0] z' := continuous_reflectPair.measurable.comp hzm
  have hb' : IsFilteredBrownianReal F (fun t ω => -B t ω) P := hB.neg
  obtain ⟨U₂,hU₂⟩ := exists_extended_pair_window (μ := -μ) (l := r) (r := l) hq hl hz'm
    (fun ω => (hz ω).2) hnull hb' (fun ω => (hBc ω).neg) (fun ω => by simp [hB₀])
    hR hRb hc hcb T
  let S := {ω | (z ω).1 ≤ (z ω).2.1}
  have hS : MeasurableSet[F 0] S := by
    letI : MeasurableSpace Ω := F 0
    exact measurableSet_le hzm.fst hzm.snd.fst
  let U (t : ℝ≥0) (ω : Ω) := nonnegPair (if ω ∈ S then U₁.1 t ω else reflectPair (U₂.1 t ω))
  have hUm (t : ℝ≥0) : Measurable[F t] (U t) :=
    continuous_nonnegPair.measurable.comp (Measurable.ite (F.mono zero_le S hS) (U₁.2.1 t)
      (continuous_reflectPair.measurable.comp (U₂.2.1 t)))
  have hUc (ω : Ω) : Continuous (U · ω) := by
    by_cases hω : ω ∈ S
    · have he : (fun t => U t ω) = nonnegPair ∘ (fun t => U₁.1 t ω) := by funext t; simp [U,hω]
      rw [he]
      exact continuous_nonnegPair.comp (U₁.2.2.1 ω)
    · have he : (fun t => U t ω) = nonnegPair ∘ reflectPair ∘ (fun t => U₂.1 t ω) := by funext t; simp [U,hω]
      rw [he]
      exact continuous_nonnegPair.comp (continuous_reflectPair.comp (U₂.2.2.1 ω))
  have hU0 (ω : Ω) : U 0 ω = z ω := by
    simp only [U,U₁.2.2.2,U₂.2.2.2,z',reflectPair_reflectPair,ite_self]
    exact nonnegPair_of_nonneg (hz ω).1 (hz ω).2
  refine ⟨⟨U,hUm,hUc,hU0⟩,fun t ω => ⟨le_max_left _ _,le_max_left _ _⟩,?_⟩
  filter_upwards [hU₁,hU₂] with ω hw₁ hw₂
  intro hm₀ D hD hnoise hsmall₁ hsmall₂
  have hleft (v : Ω → ℝ × (ℝ × ℝ)) (V : IterPaths F v) (p : ℝ)
      (hv : ∀ t, 0 ≤ (V.1 t ω).1)
      (hn : volume {u : ℝ | 0 ≤ u ∧ (V.1 u.toNNReal ω).1 = 0} = 0) :
      ∀ᵐ u ∂volume.restrict (Icc 0 (T:ℝ)), 0 < (V.1 u.toNNReal ω).1 := by
    have ha : ∀ᵐ u : ℝ ∂volume, ¬(0 ≤ u ∧ (V.1 u.toNNReal ω).1 = 0) := by
      rw [ae_iff]
      simpa only [not_not] using hn
    filter_upwards [ae_restrict_of_ae ha,ae_restrict_mem measurableSet_Icc] with u hu hmem
    exact lt_of_le_of_ne (hv _) (fun he => hu ⟨hmem.1,he.symm⟩)
  by_cases hω : ω ∈ S
  · let X (t : ℝ≥0) := (U₁.1 t ω).1
    let Y (t : ℝ≥0) := (U₁.1 t ω).2.1
    let W (t : ℝ≥0) := (U₁.1 t ω).2.2
    have hy0 : m/2 ≤ Y 0 := by
      change m/2 ≤ (U₁.1 0 ω).2.1
      rw [U₁.2.2.2]
      have h : (z ω).1 ≤ (z ω).2.1 := hω
      linarith
    have he (t : ℝ≥0) (ht : t ≤ T) :
        let I := ∫ u in (0:ℝ)..t, 2/X u.toNNReal+R (X u.toNNReal)
        let J := ∫ u in (0:ℝ)..t, c (Y u.toNNReal)
        X t = X 0+Real.sqrt q*B t ω+q*μ*t+(1+r/2)*I-l/2*J ∧
        Y t = Y 0-Real.sqrt q*B t ω-q*μ*t+(1+l/2)*J-r/2*I ∧
        W t = W 0+Real.sqrt q*B t ω+q*μ*t+r/2*I-l/2*J := by
      simpa only [X,Y,W,U₁.2.2.2] using hw₁.2.2.2 t ht
    have hpos := hleft z U₁ (r+2) hw₁.1 hw₁.2.1
    have hY := extended_left_window_valid hr hm M.2 hD (U₁.2.2.1 ω).fst
      (U₁.2.2.1 ω).snd.fst (hw₁.1 0) hy0 hR.continuous hc.continuous hRb hcb hnoise
      (hw₁.2.2.1 T) hpos (fun t ht => ⟨(he t ht).1,(he t ht).2.1⟩) hsmall₁
    have hp := extendedPairPath_of_left_window (show 0 < m/4 by positivity) hce (U₁.2.2.1 ω).snd.fst
      hw₁.1 (fun t ht => (hY t ht).le) (hw₁.2.2.1 T) hpos he
    have heq (t : ℝ≥0) (ht : t ≤ T) : U t ω = U₁.1 t ω := by
      simp only [U,hω,if_true]
      exact nonnegPair_of_nonneg (hw₁.1 t) ((show 0 ≤ m/4 by positivity).trans (hY t ht).le)
    exact hp.congr (fun t ht => congrArg Prod.fst (heq t ht).symm)
      (fun t ht => congrArg (fun v => v.2.1) (heq t ht).symm) (fun t ht => congrArg (fun v => v.2.2) (heq t ht).symm)
  · let X (t : ℝ≥0) := (U₂.1 t ω).1
    let Y (t : ℝ≥0) := (U₂.1 t ω).2.1
    let W (t : ℝ≥0) := (U₂.1 t ω).2.2
    have hy0 : m/2 ≤ Y 0 := by
      change m/2 ≤ (U₂.1 0 ω).2.1
      rw [U₂.2.2.2]
      have h : (z ω).2.1 ≤ (z ω).1 := le_of_not_ge hω
      change m/2 ≤ (z ω).1
      linarith
    have he (t : ℝ≥0) (ht : t ≤ T) :
        let I := ∫ u in (0:ℝ)..t, 2/X u.toNNReal+R (X u.toNNReal)
        let J := ∫ u in (0:ℝ)..t, c (Y u.toNNReal)
        X t = X 0+Real.sqrt q*(-B t ω)+q*(-μ)*t+(1+l/2)*I-r/2*J ∧
        Y t = Y 0-Real.sqrt q*(-B t ω)-q*(-μ)*t+(1+r/2)*J-l/2*I ∧
        W t = W 0+Real.sqrt q*(-B t ω)+q*(-μ)*t+l/2*I-r/2*J := by
      simpa only [X,Y,W,U₂.2.2.2] using hw₂.2.2.2 t ht
    have hpos := hleft z' U₂ (l+2) hw₂.1 hw₂.2.1
    have hnoise' (t : ℝ≥0) (ht : t ≤ T) : |Real.sqrt q*(-B t ω)| ≤ D := by simpa only [mul_neg,abs_neg] using hnoise t ht
    have hY := extended_left_window_valid hl hm M.2 hD (U₂.2.2.1 ω).fst
      (U₂.2.2.1 ω).snd.fst (hw₂.1 0) hy0 hR.continuous hc.continuous hRb hcb hnoise'
      (hw₂.2.2.1 T) hpos (fun t ht => ⟨(he t ht).1,(he t ht).2.1⟩) hsmall₂
    have hp := extendedPairPath_of_left_window (show 0 < m/4 by positivity) hce (U₂.2.2.1 ω).snd.fst
      hw₂.1 (fun t ht => (hY t ht).le) (hw₂.2.2.1 T) hpos he
    have hp' := hp.reflect
    simp only [neg_neg,Pi.neg_def] at hp'
    have heq (t : ℝ≥0) (ht : t ≤ T) : U t ω = reflectPair (U₂.1 t ω) := by
      simp only [U,hω,if_false]
      exact nonnegPair_of_nonneg ((show 0 ≤ m/4 by positivity).trans (hY t ht).le) (hw₂.1 t)
    exact hp'.congr (fun t ht => congrArg Prod.fst (heq t ht).symm)
      (fun t ht => congrArg (fun v => v.2.1) (heq t ht).symm) (fun t ht => congrArg (fun v => v.2.2) (heq t ht).symm)

end IGBlueprint.Lib.N21_1Pair
