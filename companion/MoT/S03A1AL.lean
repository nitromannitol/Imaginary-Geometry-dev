import MoT.S03A1AK

/-!
# A1a, part L: the rate on compact sets, and the limit in `L¹`

`cpt_rate`: a finite cover. `far_rate`: the sum over the scales `s, s+1, …`. `exists_lim`: the limit `X_f`, the same for
all averages.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open MoT.S03F1 (kerC Ker pair IsGauss)
open scoped NNReal ENNReal Real

namespace MoT.S03A1A

variable {U : Window} {K g : ℂ → ℂ → ℝ} {a : ℂ → ℝ} {φ φ' : ℂ → ℝ} {P : Measure (Fld U)} {γ : ℝ}

/-- `∫ f dM_ε`. -/
def ms (γ : ℝ) (φ : ℂ → ℝ) {U : Window} (f : ℂ → ℝ) (s : ℝ) (h : Fld U) : ℝ := ∫ z, f z * molDens γ φ h s z

/-- `f · density` is integrable on the product. -/
def OK (P : Measure (Fld U)) (γ : ℝ) (φ : ℂ → ℝ) (f : ℂ → ℝ) (s : ℝ) : Prop :=
  Integrable (fun p : ℂ × Fld U => f p.1 * molDens γ φ p.2 s p.1) (volume.prod P)

theorem OK.int [SFinite P] {f : ℂ → ℝ} {s : ℝ} (h : OK P γ φ f s) : Integrable (ms γ φ f s) P := h.integral_prod_right

/-- The distance in `L¹`. -/
def d1 (P : Measure (Fld U)) (X Y : Fld U → ℝ) : ℝ := ∫ h, |X h - Y h| ∂P

theorem d1_tri {X Y Z : Fld U → ℝ} (hX : Integrable X P) (hY : Integrable Y P) (hZ : Integrable Z P) :
    d1 P X Z ≤ d1 P X Y + d1 P Y Z := by
  refine le_trans (integral_mono (hX.sub hZ).abs ((hX.sub hY).abs.add (hY.sub hZ).abs) fun h => ?_)
    (le_of_eq (integral_add (hX.sub hY).abs (hY.sub hZ).abs))
  exact abs_sub_le _ _ _

theorem d1_comm (X Y : Fld U → ℝ) : d1 P X Y = d1 P Y X := by
  unfold d1; simp_rw [abs_sub_comm]

theorem d1_nonneg (X Y : Fld U → ℝ) : 0 ≤ d1 P X Y := integral_nonneg fun _ => abs_nonneg _

/-- The rate for functions which vanish off `A`, for neighbouring scales. -/
def Rate (P : Measure (Fld U)) (γ : ℝ) (φ φ' : ℂ → ℝ) (A : Set ℂ) (C s₀ : ℝ) : Prop :=
  ∀ s, s₀ ≤ s → ∀ s' ∈ Icc s (s + 1), ∀ (f : ℂ → ℝ) (M : ℝ), Measurable f → (∀ z, |f z| ≤ M) → (∀ z ∉ A, f z = 0) →
    OK P γ φ f s ∧ OK P γ φ' f s' ∧ d1 P (ms γ φ f s) (ms γ φ' f s') ≤ C * M * Real.exp (-brate γ * s)

theorem cpt_rate (hγ : γ ∈ Ioo 0 2) (H : Split U K g a) (hP : IsGauss U K P id) (Hφ : IsMoll φ) (Hφ' : IsMoll φ')
    {A : Set ℂ} (hA : IsCompact A) (hAU : A ⊆ points U) :
    ∃ A' : Set ℂ, A ⊆ A' ∧ MeasurableSet A' ∧ ∃ C s₀, 0 ≤ C ∧ Rate P γ φ φ' A' C s₀ := by
  have hprob := hP.prob
  refine hA.induction_on (p := fun A => ∃ A' : Set ℂ, A ⊆ A' ∧ MeasurableSet A' ∧ ∃ C s₀, 0 ≤ C ∧ Rate P γ φ φ' A' C s₀)
    ?_ ?_ ?_ ?_
  · refine ⟨∅, Subset.rfl, MeasurableSet.empty, 0, 0, le_rfl, fun s _ s' _ f M _ _ h0 => ?_⟩
    have e : f = fun _ => 0 := funext fun z => h0 z (notMem_empty z)
    subst e
    refine ⟨?_, ?_, ?_⟩
    · unfold OK; simp
    · unfold OK; simp
    · unfold d1 ms; simp
  · rintro A B hAB ⟨A', h1, h2⟩
    exact ⟨A', hAB.trans h1, h2⟩
  · rintro A B ⟨A', h1, h2, C₁, s₁, hC₁, R₁⟩ ⟨B', h3, h4, C₂, s₂, hC₂, R₂⟩
    refine ⟨A' ∪ B', union_subset_union h1 h3, h2.union h4, C₁ + C₂, max s₁ s₂, by positivity,
      fun s hs s' hs' f M hf hM h0 => ?_⟩
    have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
    have ind : ∀ (D : Set ℂ) (z : ℂ), |D.indicator f z| ≤ M := fun D z => by
      by_cases hz : z ∈ D
      · rw [indicator_of_mem hz]; exact hM z
      · rw [indicator_of_notMem hz, abs_zero]; exact hM0
    obtain ⟨a1, a2, a3⟩ := R₁ s ((le_max_left _ _).trans hs) s' hs' (A'.indicator f) M (hf.indicator h2) (ind _)
      fun z hz => indicator_of_notMem hz _
    obtain ⟨b1, b2, b3⟩ := R₂ s ((le_max_right _ _).trans hs) s' hs' (A'ᶜ.indicator f) M (hf.indicator h2.compl) (ind _)
      fun z hz => by
        by_cases hz' : z ∈ A'
        · exact indicator_of_notMem (fun h : z ∈ A'ᶜ => h hz') _
        · rw [indicator_of_mem hz']; exact h0 z (by simp [hz, hz'])
    have e : ∀ z, f z = A'.indicator f z + A'ᶜ.indicator f z := fun z => (congrFun (indicator_self_add_compl A' f) z).symm
    have ok : ∀ (ψ : ℂ → ℝ) (σ : ℝ), OK P γ ψ (A'.indicator f) σ → OK P γ ψ (A'ᶜ.indicator f) σ → OK P γ ψ f σ := by
      intro ψ σ h h'
      refine (h.add h').congr (Eventually.of_forall fun p => ?_)
      change A'.indicator f p.1 * _ + A'ᶜ.indicator f p.1 * _ = f p.1 * _
      rw [e p.1]; ring
    have sm : ∀ (ψ : ℂ → ℝ) (σ : ℝ), OK P γ ψ (A'.indicator f) σ → OK P γ ψ (A'ᶜ.indicator f) σ →
        ∀ᵐ h ∂P, ms γ ψ f σ h = ms γ ψ (A'.indicator f) σ h + ms γ ψ (A'ᶜ.indicator f) σ h := by
      intro ψ σ h h'
      filter_upwards [h.prod_left_ae, h'.prod_left_ae] with ω q1 q2
      unfold ms
      rw [← integral_add q1 q2]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      simp only
      rw [← add_mul, ← e]
    refine ⟨ok _ _ a1 b1, ok _ _ a2 b2, ?_⟩
    calc d1 P (ms γ φ f s) (ms γ φ' f s') ≤ d1 P (ms γ φ (A'.indicator f) s) (ms γ φ' (A'.indicator f) s') +
          d1 P (ms γ φ (A'ᶜ.indicator f) s) (ms γ φ' (A'ᶜ.indicator f) s') := by
          refine le_trans (integral_mono_ae ((ok _ _ a1 b1).int.sub (ok _ _ a2 b2).int).abs
            ((a1.int.sub a2.int).abs.add (b1.int.sub b2.int).abs) ?_)
            (le_of_eq (integral_add (a1.int.sub a2.int).abs (b1.int.sub b2.int).abs))
          filter_upwards [sm _ _ a1 b1, sm _ _ a2 b2] with h q1 q2
          change |ms γ φ f s h - ms γ φ' f s' h| ≤ |_ - _| + |_ - _|
          rw [q1, q2, add_sub_add_comm]
          exact abs_add_le _ _
      _ ≤ _ := (add_le_add a3 b3).trans (le_of_eq (by ring))
  · intro z hz
    obtain ⟨r, q, B, L⟩ := exists_loc H (hAU hz)
    obtain ⟨C, s₀, hC, hR⟩ := loc_rate hγ L hP Hφ Hφ'
    exact ⟨Metric.closedBall z r, mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds z L.r_pos),
      Metric.closedBall z r, Subset.rfl, Metric.isClosed_closedBall.measurableSet, C, s₀, hC, hR⟩

/-- **All finer scales.** -/
theorem far_rate (hγ : γ ∈ Ioo 0 2) (H : Split U K g a) (hP : IsGauss U K P id) (Hφ : IsMoll φ) (Hφ' : IsMoll φ')
    {A : Set ℂ} (hA : IsCompact A) (hAU : A ⊆ points U) :
    ∃ C s₀ : ℝ, 0 ≤ C ∧ ∀ s, s₀ ≤ s → ∀ s', s ≤ s' → ∀ (f : ℂ → ℝ) (M : ℝ), Measurable f → (∀ z, |f z| ≤ M) →
      (∀ z ∉ A, f z = 0) → OK P γ φ f s ∧ OK P γ φ' f s' ∧
        d1 P (ms γ φ f s) (ms γ φ' f s') ≤ C * M * Real.exp (-brate γ * s) := by
  have hprob := hP.prob
  obtain ⟨A₁, h1, -, C₁, s₁, hC₁, R₁⟩ := cpt_rate hγ H hP Hφ Hφ' hA hAU
  obtain ⟨A₂, h2, -, C₂, s₂, hC₂, R₂⟩ := cpt_rate hγ H hP Hφ' Hφ' hA hAU
  have hβ := brate_pos hγ
  set β := brate γ
  have hx1 : Real.exp (-β) < 1 := by rw [Real.exp_lt_one_iff]; linarith
  set G := (1 - Real.exp (-β))⁻¹ with hG
  have hG0 : 0 < G := inv_pos.2 (by linarith)
  have hG1 : 1 + Real.exp (-β) * G = G := by
    have h3 : G * (1 - Real.exp (-β)) = 1 := inv_mul_cancel₀ (by linarith)
    linear_combination (-1) * h3
  have hG2 : 1 ≤ G := by nlinarith [mul_pos (Real.exp_pos (-β)) hG0]
  have step : ∀ n : ℕ, ∀ s, max s₁ s₂ ≤ s → ∀ s' ∈ Icc s (s + n), ∀ (f : ℂ → ℝ) (M : ℝ), Measurable f → (∀ z, |f z| ≤ M) →
      (∀ z ∉ A, f z = 0) → OK P γ φ' f s ∧ OK P γ φ' f s' ∧
        d1 P (ms γ φ' f s) (ms γ φ' f s') ≤ C₂ * M * G * Real.exp (-β * s) := by
    intro n
    induction n with
    | zero =>
      intro s hs s' hs' f M hf hM h0
      have e : s' = s := le_antisymm (by simpa using hs'.2) hs'.1
      subst e
      have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
      obtain ⟨a1, a2, -⟩ := R₂ s' ((le_max_right _ _).trans hs) s' ⟨le_rfl, by linarith⟩ f M hf hM fun z hz => h0 z fun h => hz (h2 h)
      refine ⟨a1, a1, ?_⟩
      unfold d1
      simp only [sub_self, abs_zero, integral_zero]
      positivity
    | succ n ih =>
      intro s hs s' hs' f M hf hM h0
      have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
      have h0' : ∀ z ∉ A₂, f z = 0 := fun z hz => h0 z fun h => hz (h2 h)
      have hs2 := (le_max_right s₁ s₂).trans hs
      by_cases hc : s' ≤ s + 1
      · obtain ⟨a1, a2, a3⟩ := R₂ s hs2 s' ⟨hs'.1, hc⟩ f M hf hM h0'
        refine ⟨a1, a2, a3.trans ?_⟩
        have : C₂ * M * 1 ≤ C₂ * M * G := mul_le_mul_of_nonneg_left hG2 (by positivity)
        nlinarith [mul_le_mul_of_nonneg_right this (Real.exp_pos (-β * s)).le]
      · obtain ⟨a1, a2, a3⟩ := R₂ s hs2 (s + 1) ⟨by linarith, le_rfl⟩ f M hf hM h0'
        obtain ⟨b1, b2, b3⟩ := ih (s + 1) (by linarith) s'
          ⟨(not_le.1 hc).le, by have := hs'.2; push_cast at this; linarith⟩ f M hf hM h0
        refine ⟨a1, b2, (d1_tri a1.int a2.int b2.int).trans ((add_le_add a3 b3).trans (le_of_eq ?_))⟩
        have : Real.exp (-β * (s + 1)) = Real.exp (-β) * Real.exp (-β * s) := by rw [← Real.exp_add]; ring_nf
        rw [this]
        linear_combination C₂ * M * Real.exp (-β * s) * hG1
  refine ⟨C₁ + C₂ * G, max s₁ s₂, by positivity, fun s hs s' hs' f M hf hM h0 => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_ge (s' - s)
  obtain ⟨a1, a2, a3⟩ := R₁ s ((le_max_left _ _).trans hs) s ⟨le_rfl, by linarith⟩ f M hf hM fun z hz => h0 z fun h => hz (h1 h)
  obtain ⟨b1, b2, b3⟩ := step n s hs s' ⟨hs', by linarith⟩ f M hf hM h0
  refine ⟨a1, b2, (d1_tri a1.int b1.int b2.int).trans ((add_le_add a3 b3).trans (le_of_eq (by ring)))⟩

theorem d1_eq_dist {X Y : Fld U → ℝ} (hX : Integrable X P) (hY : Integrable Y P) : dist (hX.toL1 X) (hY.toL1 Y) = d1 P X Y := by
  rw [L1.dist_eq_integral_dist]
  refine integral_congr_ae ?_
  filter_upwards [hX.coeFn_toL1, hY.coeFn_toL1] with h h1 h2
  rw [h1, h2, Real.dist_eq]

/-- **The limit in `L¹`**, the same for all averages, with the rate. -/
theorem exists_lim (hγ : γ ∈ Ioo 0 2) (H : Split U K g a) (hP : IsGauss U K P id) {A : Set ℂ} (hA : IsCompact A)
    (hAU : A ⊆ points U) (f : ℂ → ℝ) {M : ℝ} (hf : Measurable f) (hM : ∀ z, |f z| ≤ M) (h0 : ∀ z ∉ A, f z = 0) :
    ∃ X : Fld U → ℝ, Integrable X P ∧ ∀ φ, IsMoll φ → ∃ C s₀ : ℝ, 0 ≤ C ∧ ∀ s, s₀ ≤ s → OK P γ φ f s ∧
      d1 P (ms γ φ f s) X ≤ C * Real.exp (-brate γ * s) := by
  have hprob := hP.prob
  have hβ := brate_pos hγ
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  obtain ⟨C, s₀, hC, R⟩ := far_rate hγ H hP isMoll_bulkBump isMoll_bulkBump hA hAU
  have ok : ∀ n : ℕ, OK P γ bulkBump f (s₀ + n) := fun n => (R _ (by simp) _ le_rfl f M hf hM h0).1
  set Z : ℕ → (Fld U →₁[P] ℝ) := fun n => (ok n).int.toL1 _ with hZ
  have hc : CauchySeq Z := by
    refine cauchySeq_of_le_geometric (Real.exp (-brate γ)) (C * M * Real.exp (-brate γ * s₀))
      (by rw [Real.exp_lt_one_iff]; linarith) fun n => ?_
    rw [hZ, d1_eq_dist]
    refine (R (s₀ + n) (by simp) (s₀ + (n + 1 : ℕ)) (by push_cast; linarith) f M hf hM h0).2.2.trans (le_of_eq ?_)
    rw [mul_assoc (C * M), ← Real.exp_nat_mul, ← Real.exp_add]; ring_nf
  obtain ⟨X, hX⟩ := cauchySeq_tendsto_of_complete hc
  have hXi : Integrable (X : Fld U → ℝ) P := L1.integrable_coeFn X
  refine ⟨X, hXi, fun φ Hφ => ?_⟩
  obtain ⟨C', s₁, hC', R'⟩ := far_rate hγ H hP Hφ isMoll_bulkBump hA hAU
  refine ⟨C' * M, s₁, by positivity, fun s hs => ?_⟩
  have o1 : OK P γ φ f s := (R' s hs s le_rfl f M hf hM h0).1
  refine ⟨o1, ?_⟩
  have h1 : Tendsto (fun n : ℕ => C' * M * Real.exp (-brate γ * s) + d1 P (ms γ bulkBump f (s₀ + n)) X) atTop
      (𝓝 (C' * M * Real.exp (-brate γ * s) + 0)) := by
    refine tendsto_const_nhds.add ?_
    have h2 := tendsto_iff_dist_tendsto_zero.1 hX
    refine h2.congr fun n => ?_
    rw [← d1_eq_dist (ok n).int hXi, Integrable.toL1_coeFn]
  rw [add_zero] at h1
  refine ge_of_tendsto h1 ?_
  obtain ⟨N, hN⟩ := exists_nat_ge (s - s₀)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
  exact (d1_tri o1.int (ok n).int hXi).trans
    (add_le_add (R' s hs (s₀ + n) (by linarith) f M hf hM h0).2.2 le_rfl)

end MoT.S03A1A
