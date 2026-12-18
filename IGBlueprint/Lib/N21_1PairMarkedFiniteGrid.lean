import IGBlueprint.Lib.N21_1PairMarkedGridStep
import IGBlueprint.Lib.N21_1PairMarkedShift
import IGBlueprint.Lib.N21_1PairFiniteGrid

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal Real

namespace IGBlueprint.Lib.N21_1Pair

open LP.LP4HB

/-- The full marked equation holds on a zero-duration window. -/
theorem markedPairPath_zero {ι : Type*} [Fintype ι] {q μ l r : ℝ} (hq : 0 < q)
    {rem : ℝ → ℝ} {dr : MarkedPairDrifts ι} {B : Angle} {V : ℝ≥0 → MarkedPairState ι}
    (hB : B 0 = 0) (hx : 0 ≤ (V 0).1) (hy : 0 ≤ (V 0).2.1) :
    MarkedPairPath q μ l r rem dr B V 0 := by
  refine markedPairPath_of_extended hq (extendedPairPath_zero (by simp [markedEffectiveInput,hB]) hx hy) ?_
  intro t ht
  have he : t = 0 := le_antisymm ht zero_le
  simp [he]

/-- The finite original-clock grid construction succeeds on every sample
where the noise oscillation on all grid cells satisfies the deterministic
crossing criterion. The same width lower bound is inherited at the next
cell by monotonicity of the extended width. -/
theorem exists_marked_finite_grid {Ω : Type} {ι : Type*} [mΩ : MeasurableSpace Ω] [Fintype ι] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} {q μ l r m D : ℝ}
    (hq : 0 < q) (hl : -2 < l) (hr : -2 < r) (hm : 0 < m) (hD : 0 ≤ D)
    {z : Ω → MarkedPairState ι} (hzm : Measurable[F 0] z)
    (hz : ∀ ω, 0 ≤ (z ω).1 ∧ 0 ≤ (z ω).2.1) (hzw : ∀ ω, m ≤ (z ω).1+(z ω).2.1)
    (hnull : ∀ A : Set Ω, MeasurableSet A → P A = 0 → MeasurableSet[F 0] A)
    {B : ℝ≥0 → Ω → ℝ} (hB : IsFilteredBrownianReal F B P)
    (hBc : ∀ ω, Continuous (B · ω)) (hB₀ : ∀ ω, B 0 ω = 0)
    {R c : ℝ → ℝ} {L M : ℝ≥0} (dr : MarkedPairDrifts ι)
    (hR : LipschitzWith 51 R) (hRb : ∀ x, |R x| ≤ 5)
    (hRpos : ∀ x > 0, 1/x ≤ 2/x+R x)
    (hc : LipschitzWith L c) (hcb : ∀ y, |c y| ≤ (M:ℝ))
    (hce : ∀ y ≥ m/4, c y = 2/y+R y) (h : ℝ≥0)
    (hsmall₁ : let A := D+markedDriftBound dr q μ l r M*h
      A+|r/(r+2)| *(A+Real.sqrt (2*(r+2)*(h:ℝ))) < m/4)
    (hsmall₂ : let A := D+markedDriftBound dr.reflect q (-μ) r l M*h
      A+|l/(l+2)| *(A+Real.sqrt (2*(l+2)*(h:ℝ))) < m/4)
    (N : ℕ) :
    ∃ U : IterPaths F z, (∀ t ω, 0 ≤ (U.1 t ω).1 ∧ 0 ≤ (U.1 t ω).2.1) ∧
      ∀ᵐ ω ∂P, (∀ n < N, ∀ s ≤ h, |Real.sqrt q*(B ((n:ℝ≥0)*h+s) ω-B ((n:ℝ≥0)*h) ω)| ≤ D) →
      MarkedPairPath q μ l r R dr (B · ω) (U.1 · ω) ((N:ℝ≥0)*h) := by
  let Inv (v : MarkedPairState ι) := 0 ≤ v.1 ∧ 0 ≤ v.2.1
  let Good (n : ℕ) (ω : Ω) (v : MarkedPairState ι) (X : ℝ≥0 → MarkedPairState ι) :=
    m ≤ v.1+v.2.1 →
    (∀ s ≤ h, |Real.sqrt q*(B ((n:ℝ≥0)*h+s) ω-B ((n:ℝ≥0)*h) ω)| ≤ D) →
    MarkedPairPath q μ l r R dr (fun s => B ((n:ℝ≥0)*h+s) ω-B ((n:ℝ≥0)*h) ω) X h
  have hcongr (n : ℕ) (ω : Ω) (v : MarkedPairState ι) (X Y : ℝ≥0 → MarkedPairState ι)
      (he : ∀ t ≤ h, X t = Y t) (hg : Good n ω v X) : Good n ω v Y := by
    intro hv hn
    exact (hg hv hn).congr he
  have hstep (n : ℕ) (w : Ω → MarkedPairState ι) (hwm : Measurable[F ((n:ℝ≥0)*h)] w)
      (hw : ∀ ω, Inv (w ω)) : ∃ V : IterPaths (shiftFiltration F ((n:ℝ≥0)*h)) w,
      (∀ t ω, Inv (V.1 t ω)) ∧ ∀ᵐ ω ∂P, Good n ω (w ω) (V.1 · ω) := by
    let a : ℝ≥0 := (n:ℝ≥0)*h
    have hwm' : Measurable[shiftFiltration F a 0] w := by
      change Measurable[F (a+0)] w
      rw [show a+0 = (n:ℝ≥0)*h by simp [a]]
      exact hwm
    have hb := isFilteredBrownianReal_shift hB a
    have hbc (ω : Ω) : Continuous (fun t => B (a+t) ω-B a ω) :=
      ((hBc ω).comp (continuous_const.add continuous_id)).sub continuous_const
    obtain ⟨V,hVI,hV⟩ := exists_chosen_marked_window (μ := μ) (l := l) (r := r) hq hl hr hm
      hwm' hw (null_shift a hnull) hb hbc (fun ω => by simp) dr hR hRb hc hcb hce h
    exact ⟨V,hVI,hV.mono fun ω hv hwidth hnoise => hv hwidth D hD hnoise hsmall₁ hsmall₂⟩
  obtain ⟨U,hUI,hU⟩ := exists_finite_grid hzm Inv hz h Good hcongr hstep N
  refine ⟨U,hUI,hU.mono fun ω hu hnoise => ?_⟩
  have hglobal (n : ℕ) (hn : n ≤ N) :
      MarkedPairPath q μ l r R dr (B · ω) (U.1 · ω) ((n:ℝ≥0)*h) := by
    induction n with
    | zero =>
      simpa only [Nat.cast_zero,zero_mul] using markedPairPath_zero (μ := μ) (l := l) (r := r) (rem := R) (dr := dr) (V := fun t => U.1 t ω) hq (hB₀ ω) (hUI 0 ω).1 (hUI 0 ω).2
    | succ n ih =>
      let a : ℝ≥0 := (n:ℝ≥0)*h
      have hprev := ih (Nat.le_of_succ_le hn)
      have hwidth := (hprev.width_growth hq (U.2.2.1 ω) hR.continuous hRpos a le_rfl).2
      have hstart : m ≤ (U.1 a ω).1+(U.1 a ω).2.1 := by
        rw [U.2.2.2] at hwidth
        exact (hzw ω).trans hwidth
      have hnext := hu n (Nat.lt_of_succ_le hn) hstart (hnoise n (Nat.lt_of_succ_le hn))
      have hall := hprev.append hq hnext (U.2.2.1 ω) hR.continuous
      simpa only [a,Nat.cast_succ,add_mul,one_mul] using hall
  exact hglobal N le_rfl

end IGBlueprint.Lib.N21_1Pair
