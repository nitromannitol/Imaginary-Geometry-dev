import IGBlueprint.Lib.ExtZhanMart

/-! # Subsolutions and martingales up to infinite time -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open QuantumZipper (IsForwardSol fwdMap drive)
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtZhan

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {𝓕 : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {κ l : ℝ} {W : ℝ → ℝ}
  {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The weights with the pair weight added. -/
def wp (κ l : ℝ) (a b : ι) (m : ι → ι → ℝ) : ι → ι → ℝ := fun i j => m i j + sg a b (pl κ l) i j

theorem Frame.lim_sub (fr : Frame κ P 𝓕 B) (hκ : 0 < κ) (hκ4 : κ < 4) (hl : lc κ < l) {a b : ι}
    {x : ι → ℝ} (hx : x ∈ Cfg a b) {m : ι → ι → ℝ} (hm : ∀ i j, 0 ≤ m i j) {F : (ι → ℝ) → ℝ}
    (hF : ContDiffOn ℝ 3 F (Ord x)) {K : ℝ} (hK : 0 ≤ K)
    (hFK : ∀ y ∈ Ord x, |F y| ≤ K * (y a / y b) ^ l)
    (hgen : ∀ y ∈ Ord x, 0 ≤ gen κ F y - lamR (wp κ l a b m) y * F y) (t : ℝ≥0) {A : Set Ω}
    (hA : MeasurableSet[𝓕 t] A) {L : Ω → ℝ}
    (hL : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => disc (drive κ B ω) x (lamR (wp κ l a b m)) F (n : ℝ≥0))
      atTop (𝓝 (L ω))) :
    Integrable L P ∧ Integrable (fun ω => disc (drive κ B ω) x (lamR (wp κ l a b m)) F t) P ∧
      ∫ ω in A, disc (drive κ B ω) x (lamR (wp κ l a b m)) F t ∂P ≤ ∫ ω in A, L ω ∂P := by
  have hP := fr.bm.isProbabilityMeasure'
  have hne : Nonempty ι := ⟨a⟩
  have hx0 := Cfg.pos hx
  obtain ⟨δ, l', hδ, hmom⟩ := moment_pow (ι := ι) hκ hκ4 hl
  have hAm : MeasurableSet A := 𝓕.le t _ hA
  have hR := contOn_lamR (wp κ l a b m)
  have hdom : ∀ T : ℝ≥0, ∀ σ : Ω → ℝ≥0, IsStoppingTime 𝓕 (fun ω => (σ ω : WithTop ℝ≥0)) →
      (∀ ω, σ ω ≤ T) → ∫⁻ ω, ENNReal.ofReal (|disc (drive κ B ω) x (lamR (wp κ l a b m)) F (σ ω)| ^
        (1 + δ)) ∂P ≤ ENNReal.ofReal (K ^ (1 + δ) * (x a / x b) ^ l') := fun T σ h1 h2 =>
    moment_dom hδ fr hx (fun σ h1 h2 => hmom fr hx σ h1 h2) hm hK hFK σ h1 h2
  have hst : ∀ T : ℝ≥0, IsStoppingTime 𝓕 fun _ : Ω => ((T : ℝ≥0) : WithTop ℝ≥0) := fun T =>
    isStoppingTime_const 𝓕 T
  have hdm : ∀ T : ℝ≥0, Measurable fun ω => disc (drive κ B ω) x (lamR (wp κ l a b m)) F T :=
    fun T => fr.measurable_stop hx0 hF.continuousOn hR (hst T) fun _ => le_rfl
  have hstep : ∀ T : ℝ≥0, t ≤ T →
      Integrable (fun ω => disc (drive κ B ω) x (lamR (wp κ l a b m)) F t) P ∧
      Integrable (fun ω => disc (drive κ B ω) x (lamR (wp κ l a b m)) F T) P ∧
      ∫ ω in A, disc (drive κ B ω) x (lamR (wp κ l a b m)) F t ∂P ≤
        ∫ ω in A, disc (drive κ B ω) x (lamR (wp κ l a b m)) F T ∂P := by
    intro T hT
    classical
    let τ : Ω → ℝ≥0 := A.piecewise (fun _ => T) fun _ => t
    have hτ : IsStoppingTime 𝓕 fun ω => (τ ω : WithTop ℝ≥0) := by
      have := (hst T).piecewise_of_le (hst t) (i := t) (s := A) (fun _ => by exact_mod_cast hT)
        (fun _ => le_rfl) hA
      have e : (fun ω => (τ ω : WithTop ℝ≥0)) =
          A.piecewise (fun _ => (T : WithTop ℝ≥0)) fun _ => (t : WithTop ℝ≥0) := by
        funext ω
        by_cases hω : ω ∈ A
        · rw [Set.piecewise_eq_of_mem _ _ _ hω]; simp [τ, hω]; rfl
        · rw [Set.piecewise_eq_of_notMem _ _ _ hω]; simp [τ, hω]; rfl
      rw [e]; exact this
    have hτ1 : ∀ ω, t ≤ τ ω := fun ω => by by_cases hω : ω ∈ A <;> simp [τ, hω, hT]
    have hτ2 : ∀ ω, τ ω ≤ T := fun ω => by by_cases hω : ω ∈ A <;> simp [τ, hω, hT]
    obtain ⟨i1, i2, h12⟩ := fr.sub_dyn hκ hx0 hF hR hgen hδ (hdom T) (hst t) hτ hτ1 hτ2
    obtain ⟨-, i3, -⟩ := fr.sub_dyn hκ hx0 hF hR hgen hδ (hdom T) (hst t) (hst T) (fun _ => hT)
      (fun _ => le_rfl)
    refine ⟨i1, i3, ?_⟩
    rw [← integral_add_compl hAm i1, ← integral_add_compl hAm i2] at h12
    have e1 : ∫ ω in A, disc (drive κ B ω) x (lamR (wp κ l a b m)) F (τ ω) ∂P =
        ∫ ω in A, disc (drive κ B ω) x (lamR (wp κ l a b m)) F T ∂P :=
      setIntegral_congr_fun hAm fun ω hω => by simp [τ, hω]
    have e2 : ∫ ω in Aᶜ, disc (drive κ B ω) x (lamR (wp κ l a b m)) F (τ ω) ∂P =
        ∫ ω in Aᶜ, disc (drive κ B ω) x (lamR (wp κ l a b m)) F t ∂P :=
      setIntegral_congr_fun hAm.compl fun ω hω => by
        have : ω ∉ A := hω
        simp [τ, this]
    rw [e1, e2] at h12
    linarith
  obtain ⟨iL, -⟩ := tendsto_integral_of_moment (fun n : ℕ => (hdm (n : ℝ≥0)).aestronglyMeasurable) hL
    hδ fun n => hdom n _ (hst n) fun _ => le_rfl
  refine ⟨iL, (hstep t le_rfl).1, ?_⟩
  have hlim := (tendsto_integral_of_moment (P := P) (δ := δ)
    (C := K ^ (1 + δ) * (x a / x b) ^ l')
    (Y := fun (n : ℕ) => A.indicator fun ω => disc (drive κ B ω) x (lamR (wp κ l a b m)) F (n : ℝ≥0))
    (Z := A.indicator L) (fun n => ((hdm (n : ℝ≥0)).indicator hAm).aestronglyMeasurable) (by
      filter_upwards [hL] with ω h
      by_cases hω : ω ∈ A
      · simpa [hω] using h
      · simp [hω]) hδ fun n => (lintegral_mono fun ω => by
        by_cases hω : ω ∈ A
        · simp [hω]
        · simp [hω, Real.zero_rpow (by linarith : (1 + δ) ≠ 0)]).trans
          (hdom n _ (hst n) fun _ => le_rfl)).2
  simp only [integral_indicator hAm] at hlim
  refine ge_of_tendsto hlim ?_
  obtain ⟨n₀, hn₀⟩ := exists_nat_ge t
  filter_upwards [eventually_ge_atTop n₀] with n hn
  exact (hstep n (hn₀.trans (by exact_mod_cast hn))).2.2

/-- The martingale version. -/
theorem Frame.lim_mart (fr : Frame κ P 𝓕 B) (hκ : 0 < κ) (hκ4 : κ < 4) (hl : lc κ < l) {a b : ι}
    {x : ι → ℝ} (hx : x ∈ Cfg a b) {m : ι → ι → ℝ} (hm : ∀ i j, 0 ≤ m i j) {F : (ι → ℝ) → ℝ}
    (hF : ContDiffOn ℝ 3 F (Ord x)) {K : ℝ} (hK : 0 ≤ K)
    (hFK : ∀ y ∈ Ord x, |F y| ≤ K * (y a / y b) ^ l)
    (hgen : ∀ y ∈ Ord x, gen κ F y = lamR (wp κ l a b m) y * F y) (t : ℝ≥0) {A : Set Ω}
    (hA : MeasurableSet[𝓕 t] A) {L : Ω → ℝ}
    (hL : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => disc (drive κ B ω) x (lamR (wp κ l a b m)) F (n : ℝ≥0))
      atTop (𝓝 (L ω))) :
    Integrable L P ∧ Integrable (fun ω => disc (drive κ B ω) x (lamR (wp κ l a b m)) F t) P ∧
      ∫ ω in A, disc (drive κ B ω) x (lamR (wp κ l a b m)) F t ∂P = ∫ ω in A, L ω ∂P := by
  obtain ⟨h1, h2, h3⟩ := fr.lim_sub hκ hκ4 hl hx hm hF hK hFK
    (fun y hy => by rw [hgen y hy, sub_self]) t hA hL
  have e : ∀ W : ℝ → ℝ, ∀ R, ∀ t, disc W x R (fun z => -F z) t = -disc W x R F t := fun W R t => by
    simp [disc]
  obtain ⟨-, -, h4⟩ := fr.lim_sub hκ hκ4 hl hx hm (F := fun z => -F z) (L := fun ω => -L ω) hF.neg hK
    (fun y hy => by rw [abs_neg]; exact hFK y hy) (fun y hy => by
      rw [gen_neg', hgen y hy]; ring_nf; rfl) t hA (by
      filter_upwards [hL] with ω h
      simpa only [e] using h.neg)
  simp only [e, integral_neg] at h4
  exact ⟨h1, h2, le_antisymm h3 (by linarith)⟩

end IGBlueprint.Lib.ExtZhan
