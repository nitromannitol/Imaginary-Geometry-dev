import IGBlueprint.Lib.N1_1Stage
import IGBlueprint.Lib.ContinuousLevy

/-!
# Node 1.1, step 6: the driving pair evolves

"For `σ > 0`, Lévy's characterization gives the Bessel equation ... Since `W = O - X`, the result
follows with `κ = σ²`, `ρ = b - 2`" (IG.tex 340-355). Here: if the gap `X = O - W` between the
right mark image `O` and the driver `W` satisfies `X = x - σ B + ∫ b / X` with `b = ρ + 2`, the
mark follows `dO = 2 / (O - W) dt`, and `B` and `B² - t` are continuous local martingales, then
the drive evolves as one right force of weight `ρ` with variance `σ²` and Brownian motion `B`
(`evolves_one_right`). Lévy's characterization is Leo's
`MathFin.LevyCharacterization.isFilteredPreBrownian_of_localMartingale`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N1_1

open IGBlueprint

/-- The pathwise data of one right mark: driver `a.W`, mark image `a.V .right 0`, noise `b`. -/
structure OneRightPath (σ x ρ : ℝ) (a : Drive) (b : ℝ≥0 → ℝ) : Prop where
  cont_w : Continuous a.W
  cont_v : Continuous (a.V .right 0)
  w0 : a.W 0 = 0
  v0 : a.V .right 0 0 = x
  le : ∀ t, a.W t ≤ a.V .right 0 t
  integrable : ∀ t : ℝ≥0,
    IntervalIntegrable (fun s : ℝ => (a.V .right 0 s.toNNReal - a.W s.toNNReal)⁻¹) volume 0 t
  v_eq : ∀ t : ℝ≥0,
    a.V .right 0 t = x + ∫ s in (0 : ℝ)..t, 2 / (a.V .right 0 s.toNNReal - a.W s.toNNReal)
  gap_eq : ∀ t : ℝ≥0, a.V .right 0 t - a.W t =
    x - σ * b t + ∫ s in (0 : ℝ)..t, (ρ + 2) / (a.V .right 0 s.toNNReal - a.W s.toNNReal)
  null : volume {s : ℝ | 0 ≤ s ∧ a.W s.toNNReal = a.V .right 0 s.toNNReal} = 0

theorem val_one_right (x ρ : ℝ) (i : Fin (Word.one .right x ρ).right.length) :
    (i : ℕ) = 0 := by
  rcases i with ⟨k, hk⟩
  have h1 : (Word.one .right x ρ).right.length = 1 := rfl
  show k = 0
  omega

theorem ρR_one_right (x ρ : ℝ) (i : Fin (Word.one .right x ρ).right.length) :
    (Word.one .right x ρ).ρR i = ρ := by
  rcases i with ⟨k, hk⟩
  have h1 : (Word.one .right x ρ).right.length = 1 := rfl
  obtain rfl : k = 0 := by omega
  rfl

/-- **Step 6**: the drive evolves as one right force. For `σ = 0`, `B` is any Brownian motion
of the filtration (an independent one, IG.tex 352-355). -/
theorem evolves_one_right {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ} (X : Ω → Drive) (B : ℝ≥0 → Ω → ℝ)
    {σ x ρ : ℝ} (hσ : 0 ≤ σ) (hρ : -2 < ρ) (hlife : ∀ ω, (X ω).life = ⊤)
    (hW : Adapted 𝓕 fun t ω => (X ω).W t) (hV : Adapted 𝓕 fun t ω => (X ω).V .right 0 t)
    (hBa : StronglyAdapted 𝓕 B) (hBc : ∀ ω, Continuous fun t => B t ω) (hB0 : ∀ ω, B 0 ω = 0)
    (hB : IsLocalMartingale B 𝓕 P)
    (hB2 : IsLocalMartingale (fun t ω => B t ω ^ 2 - (t : ℝ)) 𝓕 P)
    (hpath : ∀ᵐ ω ∂P, OneRightPath σ x ρ (X ω) (fun t => B t ω)) :
    Evolves (σ ^ 2) (Word.one .right x ρ) P 𝓕 X B := by
  have hBF := MathFin.LevyCharacterization.isFilteredPreBrownian_of_localMartingale hBa hBc hB0
    hB hB2
  have hBB := MathFin.LevyCharacterization.isBrownianReal_of_localMartingale hBa hBc hB0 hB hB2
  have hset : ∀ (t : ℝ≥0) (f : Ω → ℝ) (A : Set ℝ),
      {ω | (t : ℝ≥0∞) < (Drive.life ∘ X) ω ∧ f ω ∈ A} = f ⁻¹' A := fun t f A => by
    ext ω
    simp [hlife]
  refine ⟨inferInstance, ⟨hBB, hBa.adapted, fun s t hst => hBF.indep s t hst⟩, ?_, ?_, ?_, ?_⟩
  · intro t A hA
    rw [hset]
    exact hW t hA
  · intro i
    exact i.elim0
  · intro i t A hA
    rw [hset]
    beta_reduce
    have e : (fun ω => (X ω).right (Word.one .right x ρ) i t) = fun ω => (X ω).V .right 0 t := by
      funext ω
      simp only [Drive.right, val_one_right x ρ i]
    rw [e]
    exact hV t hA
  filter_upwards [hpath] with ω h
  have hR : ∀ (i : Fin (Word.one .right x ρ).right.length) (t : ℝ≥0),
      (X ω).right (Word.one .right x ρ) i t = (X ω).V .right 0 t := fun i t => by
    simp only [Drive.right, val_one_right x ρ i]
  have hlt : ∀ t : ℝ≥0, (t : ℝ≥0∞) < (Drive.life ∘ X) ω := fun t => by
    simp [hlife]
  have hint2 : ∀ t : ℝ≥0, IntervalIntegrable
      (fun s : ℝ => 2 / ((X ω).V .right 0 s.toNNReal - (X ω).W s.toNNReal)) volume 0 t :=
    fun t => by simpa [div_eq_mul_inv] using (h.integrable t).const_mul 2
  have hintρ : ∀ t : ℝ≥0, IntervalIntegrable
      (fun s : ℝ => (ρ + 2) / ((X ω).V .right 0 s.toNNReal - (X ω).W s.toNNReal)) volume 0 t :=
    fun t => by simpa [div_eq_mul_inv] using (h.integrable t).const_mul (ρ + 2)
  let i0 : Fin (Word.one .right x ρ).right.length := ⟨0, by show 0 < 1; norm_num⟩
  have hsum0 : ∀ f : Fin (Word.one .right x ρ).left.length → ℝ, ∑ i, f i = 0 := fun f =>
    Finset.sum_eq_zero fun i _ => i.elim0
  have hsum1 : ∀ f : Fin (Word.one .right x ρ).right.length → ℝ, ∑ i, f i = f i0 := fun f =>
    Fin.sum_univ_one f
  have hthr : ∀ (p : Fin (Word.one .right x ρ).right.length → Prop) [DecidablePred p],
      -2 < ∑ i ∈ Finset.univ.filter p, (Word.one .right x ρ).ρR i := by
    intro p _
    rw [Finset.sum_filter, hsum1 (fun i => if p i then (Word.one .right x ρ).ρR i else 0)]
    split_ifs
    · rw [ρR_one_right]
      exact hρ
    · norm_num
  refine ⟨h.w0, fun i => i.elim0, fun i => ?_, h.cont_w.continuousOn, fun i => i.elim0,
    fun i => ?_, fun t _ i => i.elim0, fun t _ i => i.elim0, fun t _ i => ?_, fun t _ i j _ => ?_,
    fun t _ i => i.elim0, fun t _ i => ?_, fun t _ => ?_, fun t _ i => i.elim0, fun t _ i => ?_,
    fun i => i.elim0, fun i => ?_, fun t _ => ?_, fun h0 => ?_, fun T _ hT => ?_⟩
  · -- vR_zero
    beta_reduce
    rw [hR, xR_one_right]
    exact h.v0
  · -- continuousOn_vR
    beta_reduce
    have e : (fun t => (X ω).right (Word.one .right x ρ) i t) = (X ω).V .right 0 := by
      funext t
      exact hR i t
    rw [e]
    exact h.cont_v.continuousOn
  · -- w_le_vR
    beta_reduce
    rw [hR]
    exact h.le t
  · -- monotone_vR
    have : i = j := Fin.ext (by rw [val_one_right x ρ i, val_one_right x ρ j])
    subst this
    exact le_rfl
  · -- integrable_gapR
    have e : (fun s : ℝ => ((X ω).W s.toNNReal - (X ω).right (Word.one .right x ρ) i s.toNNReal)⁻¹)
        = fun s : ℝ => -((X ω).V .right 0 s.toNNReal - (X ω).W s.toNNReal)⁻¹ := by
      funext s
      rw [hR, ← inv_neg, neg_sub]
    rw [e]
    exact (h.integrable t).neg
  · -- w_eq
    have e1 : ∀ s : ℝ, 2 / ((X ω).V .right 0 s.toNNReal - (X ω).W s.toNNReal) -
        (ρ + 2) / ((X ω).V .right 0 s.toNNReal - (X ω).W s.toNNReal) =
        ρ / ((X ω).W s.toNNReal - (X ω).V .right 0 s.toNNReal) := fun s => by
      rw [show (X ω).W s.toNNReal - (X ω).V .right 0 s.toNNReal =
        -((X ω).V .right 0 s.toNNReal - (X ω).W s.toNNReal) by ring, div_neg]
      ring
    beta_reduce
    rw [hsum0, hsum1, ρR_one_right, Real.sqrt_sq hσ]
    simp only [hR]
    have hv := h.v_eq t
    have hg := h.gap_eq t
    calc (X ω).W t = (X ω).V .right 0 t - ((X ω).V .right 0 t - (X ω).W t) := by ring
      _ = σ * B t ω + ((∫ s in (0 : ℝ)..t, 2 / ((X ω).V .right 0 s.toNNReal - (X ω).W s.toNNReal))
          - ∫ s in (0 : ℝ)..t, (ρ + 2) / ((X ω).V .right 0 s.toNNReal - (X ω).W s.toNNReal)) := by
          rw [hg]
          nth_rewrite 1 [hv]
          ring
      _ = σ * B t ω + ∫ s in (0 : ℝ)..t,
          ρ / ((X ω).W s.toNNReal - (X ω).V .right 0 s.toNNReal) := by
          rw [← intervalIntegral.integral_sub (hint2 t) (hintρ t)]
          simp_rw [e1]
      _ = _ := by ring
  · -- vR_eq
    beta_reduce
    rw [hR, xR_one_right]
    simp only [hR]
    exact h.v_eq t
  · -- volume_collisionR
    have e : {s : ℝ | 0 ≤ s ∧ (s.toNNReal : ℝ≥0∞) < (Drive.life ∘ X) ω ∧
        (X ω).W s.toNNReal = (X ω).right (Word.one .right x ρ) i s.toNNReal} =
        {s : ℝ | 0 ≤ s ∧ (X ω).W s.toNNReal = (X ω).V .right 0 s.toNNReal} := by
      ext s
      simp only [Set.mem_setOf_eq, hR, hlt, true_and]
    rw [e]
    exact h.null
  · -- not_threshold
    beta_reduce
    rintro (h1 | h1)
    · rw [Finset.sum_eq_zero fun i _ => i.elim0] at h1
      linarith
    · exact absurd h1 (not_le.2 (hthr _))
  · -- threshold_of_eq_zero
    simp [hlife] at h0
  · -- threshold_of_tendsto
    simp [hlife] at hT

end IGBlueprint.Lib.N1_1
