import IGBlueprint.Lib.N21_1PairGridStep
import IGBlueprint.Lib.N21_1PairAppend

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal Real

namespace IGBlueprint.Lib.N21_1Pair

open LP.LP4HB

/-- On a zero-duration window the extended equation is automatic for a
nonnegative initial pair and anchored driving path. -/
theorem extendedPairPath_zero {q μ l r : ℝ} {R : ℝ → ℝ} {B X Y W : ℝ≥0 → ℝ}
    (hB : B 0 = 0) (hx : 0 ≤ X 0) (hy : 0 ≤ Y 0) :
    ExtendedPairPath q μ l r R B X Y W 0 := by
  refine ⟨fun t ht => ?_,?_,by simp,by simp,fun t ht => ?_⟩
  · have he : t = 0 := le_antisymm ht zero_le
    simpa only [he] using And.intro hx hy
  · simp [Icc_self,Measure.restrict_singleton]
  · have he : t = 0 := le_antisymm ht zero_le
    simp [he,hB]

/-- The finite original-clock grid construction succeeds on every sample
where the noise oscillation on all grid cells satisfies the deterministic
crossing criterion. The same width lower bound is inherited at the next
cell by monotonicity of the extended width. -/
theorem exists_extended_finite_grid {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} {q μ l r m D : ℝ}
    (hq : 0 < q) (hl : -2 < l) (hr : -2 < r) (hm : 0 < m) (hD : 0 ≤ D)
    {z : Ω → ℝ × (ℝ × ℝ)} (hzm : Measurable[F 0] z)
    (hz : ∀ ω, 0 ≤ (z ω).1 ∧ 0 ≤ (z ω).2.1) (hzw : ∀ ω, m ≤ (z ω).1+(z ω).2.1)
    (hnull : ∀ A : Set Ω, MeasurableSet A → P A = 0 → MeasurableSet[F 0] A)
    {B : ℝ≥0 → Ω → ℝ} (hB : IsFilteredBrownianReal F B P)
    (hBc : ∀ ω, Continuous (B · ω)) (hB₀ : ∀ ω, B 0 ω = 0)
    {R c : ℝ → ℝ} {L M : ℝ≥0}
    (hR : LipschitzWith 51 R) (hRb : ∀ x, |R x| ≤ 5)
    (hRpos : ∀ x > 0, 1/x ≤ 2/x+R x)
    (hc : LipschitzWith L c) (hcb : ∀ y, |c y| ≤ (M:ℝ))
    (hce : ∀ y ≥ m/4, c y = 2/y+R y) (h : ℝ≥0)
    (hsmall₁ : let A := D+extendedDriftBound q μ l r M*h
      A+|r/(r+2)| *(A+Real.sqrt (2*(r+2)*(h:ℝ))) < m/4)
    (hsmall₂ : let A := D+extendedDriftBound q (-μ) r l M*h
      A+|l/(l+2)| *(A+Real.sqrt (2*(l+2)*(h:ℝ))) < m/4)
    (N : ℕ) :
    ∃ U : IterPaths F z, (∀ t ω, 0 ≤ (U.1 t ω).1 ∧ 0 ≤ (U.1 t ω).2.1) ∧
      ∀ᵐ ω ∂P, (∀ n < N, ∀ s ≤ h, |Real.sqrt q*(B ((n:ℝ≥0)*h+s) ω-B ((n:ℝ≥0)*h) ω)| ≤ D) →
      ExtendedPairPath q μ l r R (B · ω) (fun t => (U.1 t ω).1)
        (fun t => (U.1 t ω).2.1) (fun t => (U.1 t ω).2.2) ((N:ℝ≥0)*h) := by
  let Inv (v : ℝ × (ℝ × ℝ)) := 0 ≤ v.1 ∧ 0 ≤ v.2.1
  let Good (n : ℕ) (ω : Ω) (v : ℝ × (ℝ × ℝ)) (X : ℝ≥0 → ℝ × (ℝ × ℝ)) :=
    m ≤ v.1+v.2.1 →
    (∀ s ≤ h, |Real.sqrt q*(B ((n:ℝ≥0)*h+s) ω-B ((n:ℝ≥0)*h) ω)| ≤ D) →
    ExtendedPairPath q μ l r R (fun s => B ((n:ℝ≥0)*h+s) ω-B ((n:ℝ≥0)*h) ω)
      (fun t => (X t).1) (fun t => (X t).2.1) (fun t => (X t).2.2) h
  have hcongr (n : ℕ) (ω : Ω) (v : ℝ × (ℝ × ℝ)) (X Y : ℝ≥0 → ℝ × (ℝ × ℝ))
      (he : ∀ t ≤ h, X t = Y t) (hg : Good n ω v X) : Good n ω v Y := by
    intro hv hn
    exact (hg hv hn).congr (fun t ht => congrArg Prod.fst (he t ht))
      (fun t ht => congrArg (fun v => v.2.1) (he t ht))
      (fun t ht => congrArg (fun v => v.2.2) (he t ht))
  have hstep (n : ℕ) (w : Ω → ℝ × (ℝ × ℝ)) (hwm : Measurable[F ((n:ℝ≥0)*h)] w)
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
    obtain ⟨V,hVI,hV⟩ := exists_chosen_pair_window (μ := μ) (l := l) (r := r) hq hl hr hm
      hwm' hw (null_shift a hnull) hb hbc (fun ω => by simp) hR hRb hc hcb hce h
    exact ⟨V,hVI,hV.mono fun ω hv hwidth hnoise => hv hwidth D hD hnoise hsmall₁ hsmall₂⟩
  obtain ⟨U,hUI,hU⟩ := exists_finite_grid hzm Inv hz h Good hcongr hstep N
  refine ⟨U,hUI,hU.mono fun ω hu hnoise => ?_⟩
  have hglobal (n : ℕ) (hn : n ≤ N) :
      ExtendedPairPath q μ l r R (B · ω) (fun t => (U.1 t ω).1)
        (fun t => (U.1 t ω).2.1) (fun t => (U.1 t ω).2.2) ((n:ℝ≥0)*h) := by
    induction n with
    | zero =>
      simpa only [Nat.cast_zero,zero_mul] using extendedPairPath_zero (q := q) (μ := μ) (l := l) (r := r)
        (R := R) (W := fun t => (U.1 t ω).2.2) (hB₀ ω) (hUI 0 ω).1 (hUI 0 ω).2
    | succ n ih =>
      let a : ℝ≥0 := (n:ℝ≥0)*h
      have hprev := ih (Nat.le_of_succ_le hn)
      have hwidth := (hprev.width_growth (U.2.2.1 ω).fst (U.2.2.1 ω).snd.fst hR.continuous hRpos a le_rfl).2
      have hstart : m ≤ (U.1 a ω).1+(U.1 a ω).2.1 := by
        rw [U.2.2.2] at hwidth
        exact (hzw ω).trans hwidth
      have hnext := hu n (Nat.lt_of_succ_le hn) hstart (hnoise n (Nat.lt_of_succ_le hn))
      have hall := hprev.append hnext (U.2.2.1 ω).fst (U.2.2.1 ω).snd.fst hR.continuous
      simpa only [a,Nat.cast_succ,add_mul,one_mul] using hall
  exact hglobal N le_rfl

end IGBlueprint.Lib.N21_1Pair
