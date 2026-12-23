import IGBlueprint.Lib.ExtZhanDecay

/-! # Uniqueness for the generator equation under a decaying bound -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric ProbabilityTheory
open scoped NNReal ENNReal
open QuantumZipper

namespace IGBlueprint.Lib.ExtZhan

variable {κ : ℝ} {ι : Type} [Fintype ι]

/-- The homogeneous two-point function. -/
def bf (r r' s u v : ℝ) : ℝ := Real.exp (r * Real.log u + r' * Real.log v + s * Real.log (v - u))

theorem bf_pos (r r' s u v : ℝ) : 0 < bf r r' s u v := Real.exp_pos _

theorem Alive.bf_V2 {W : ℝ → ℝ} (h : Alive W) {u v : ℝ} (hu : 0 < u) (huv : u < v) {t : ℝ} (ht : 0 ≤ t)
    (m r r' s : ℝ) : Real.exp (-(m * L2 W u v t)) * bf r r' s (X W u t) (X W v t) =
      Real.exp (s * Real.log (v - u)) * V2 W u v m r r' 0 0 s t := by
  rw [h.V2_eq hu (hu.trans huv) ht, bf, h.Jn_eq hu huv ht, ← Real.exp_add, ← Real.exp_add]
  congr 1; ring

/-- **Uniqueness.** A bounded-by-`bf` solution of the generator equation vanishes. -/
theorem eq_zero_of_bound [Nonempty ι] (hκ : 0 < κ) {r r' s : ℝ} (hneg : Ng κ (r + r') s < 0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
      {B : ℝ≥0 → Ω → ℝ}, Frame κ P 𝓕 B → ∀ {a b : ι} {m : ι → ι → ℝ}, (∀ i j, 0 ≤ m i j) → M ≤ m a b →
      ∀ {F : (ι → ℝ) → ℝ}, ContDiffOn ℝ 3 F (Cfg a b) →
      (∀ x ∈ Cfg a b, gen κ F x = lamR m x * F x) → ∀ {C : ℝ}, 0 ≤ C →
      (∀ x ∈ Cfg a b, |F x| ≤ C * bf r r' s (x a) (x b)) → ∀ x ∈ Cfg a b, F x = 0 := by
  obtain ⟨M1, hM1, H1⟩ := sup_int (r := r) (r' := r') hκ hneg
  obtain ⟨M2, hM2, H2⟩ := decay (r := r) (r' := r') hκ hneg
  refine ⟨max M1 M2, le_max_of_le_left hM1, fun {Ω mΩ P 𝓕 B} fr {a b m} hm hM {F} hF hgen {C} hC hb x hx => ?_⟩
  have hP := fr.bm.isProbabilityMeasure'
  have hu := hx.1
  have huv := hx.2.1
  have hv := hu.trans huv
  set u := x a
  set v := x b
  set c := C * Real.exp (s * Real.log (v - u)) with hc
  have hc0 : 0 ≤ c := by positivity
  set V : ℝ≥0 → Ω → ℝ := fun t ω => V2 (drive κ B ω) u v (m a b) r r' 0 0 s t with hV
  obtain ⟨p1, p2, p3⟩ := fr.V2_props hu hv (m a b) r r' 0 0 s
  have hdom : ∀ (t : ℝ≥0) ω, |disc (drive κ B ω) x (lamR m) F t| ≤ c * V t ω := by
    intro t ω
    have hal := fr.alive ω
    have h1 := hb _ (hal.Xv_mem_Cfg hx t.coe_nonneg)
    have h2 := L2_le_acc hal hm hx t.coe_nonneg
    rw [disc, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (-acc (drive κ B ω) x (lamR m) t) * |F (Xv (drive κ B ω) x t)|
        ≤ Real.exp (-(m a b * L2 (drive κ B ω) u v t)) *
          (C * bf r r' s (X (drive κ B ω) u t) (X (drive κ B ω) v t)) :=
          mul_le_mul (Real.exp_le_exp.2 (neg_le_neg h2)) h1 (abs_nonneg _) (Real.exp_pos _).le
      _ = C * (Real.exp (-(m a b * L2 (drive κ B ω) u v t)) *
          bf r r' s (X (drive κ B ω) u t) (X (drive κ B ω) v t)) := by ring
      _ = _ := by rw [hal.bf_V2 hu huv t.coe_nonneg, hc]; ring
  have hsupm : Measurable (supr V) := measurable_supr (fun t => (p1 t).mono (𝓕.le t) le_rfl) p2
  have hsupf : ∫⁻ ω, supr V ω ∂P ≠ ⊤ := H1 _ ((le_max_left _ _).trans hM) fr hu hv
  have hfin : ∀ᵐ ω ∂P, supr V ω < ⊤ := ae_lt_top hsupm hsupf
  have hVle : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, V t ω ≤ (supr V ω).toReal := by
    filter_upwards [hfin] with ω hω t
    exact (ENNReal.ofReal_le_iff_le_toReal hω.ne).1
      (le_iSup (fun t : ℝ≥0 => ENNReal.ofReal (V t ω)) t)
  have hdm : ∀ t : ℝ≥0, Measurable fun ω => disc (drive κ B ω) x (lamR m) F t := fun t =>
    (fr.measurable_disc (Cfg.pos hx) (contOn_lamR m) (hF.continuousOn.mono (Ord_subset_Cfg hx)) t).mono
      (𝓕.le t) le_rfl
  -- the value is preserved at every time
  have hval : ∀ T : ℝ≥0, F x = ∫ ω, disc (drive κ B ω) x (lamR m) F T ∂P := by
    intro T
    obtain ⟨σ, hσ, hσT, hσK, hσe⟩ := fr.exists_exit (Cfg.pos hx) T
    have hst : ∀ n, Integrable (fun ω => disc (drive κ B ω) x (lamR m) F (σ n ω)) P ∧
        ∫ ω, disc (drive κ B ω) x (lamR m) F (σ n ω) ∂P = F x := by
      intro n
      obtain ⟨K, hK, hKO, hKp⟩ := hσK n
      have h1 := fr.ito hκ (Cfg.pos hx) (isOpen_Cfg a b) (fun y hy => Cfg.pos hy) hF (contOn_lamR m) hK
        (hKO.trans (Ord_subset_Cfg hx)) (hσ n) (hσT n) hKp
      refine ⟨h1.1, h1.2.2.trans ?_⟩
      have h2 : ∀ ω, (∫ s in (0 : ℝ)..σ n ω, Real.exp (-acc (drive κ B ω) x (lamR m) s) *
          (gen κ F (Xv (drive κ B ω) x s) - lamR m (Xv (drive κ B ω) x s) * F (Xv (drive κ B ω) x s))) = 0 := by
        intro ω
        refine (intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun s hs => ?_).trans (by simp)
        rw [uIcc_of_le (σ n ω).coe_nonneg] at hs
        simp only [hgen _ ((fr.alive ω).Xv_mem_Cfg hx hs.1), sub_self, mul_zero]
      simp [h2]
    have hlim : Tendsto (fun n => ∫ ω, disc (drive κ B ω) x (lamR m) F (σ n ω) ∂P) atTop
        (𝓝 (∫ ω, disc (drive κ B ω) x (lamR m) F T ∂P)) := by
      refine tendsto_integral_of_dominated_convergence (fun ω => c * (supr V ω).toReal)
        (fun n => (hst n).1.aestronglyMeasurable)
        ((integrable_toReal_of_lintegral_ne_top hsupm.aemeasurable hsupf).const_mul c)
        (fun n => ?_) (ae_of_all _ fun ω => ?_)
      · filter_upwards [hVle] with ω hω
        exact (hdom _ ω).trans (mul_le_mul_of_nonneg_left (hω _) hc0)
      · obtain ⟨n₀, hn₀⟩ := hσe ω
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop n₀] with n hn
        rw [hn₀ n hn]
    simp only [(hst _).2] at hlim
    exact tendsto_nhds_unique tendsto_const_nhds hlim
  -- decay
  by_contra hne
  have hpos : 0 < |F x| := abs_pos.2 hne
  obtain ⟨t, ht⟩ := H2 _ ((le_max_right _ _).trans hM) fr hu hv (|F x| / (2 * (c + 1))) (by positivity)
  have hVi : ∫ ω, V t ω ∂P ≤ |F x| / (2 * (c + 1)) := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω => p3 t ω)
      ((p1 t).mono (𝓕.le t) le_rfl).aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) ht
  have hVint : Integrable (V t) P := by
    refine ⟨((p1 t).mono (𝓕.le t) le_rfl).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ω => p3 t ω)]
    exact ht.trans_lt ENNReal.ofReal_lt_top
  have h3 : |F x| ≤ c * ∫ ω, V t ω ∂P := by
    calc |F x| = ‖∫ ω, disc (drive κ B ω) x (lamR m) F t ∂P‖ := by rw [← hval t]; rfl
      _ ≤ ∫ ω, c * V t ω ∂P := norm_integral_le_of_norm_le (hVint.const_mul c) (ae_of_all _ fun ω => hdom t ω)
      _ = _ := integral_const_mul _ _
  have h4 : c * (|F x| / (2 * (c + 1))) < |F x| := by
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    nlinarith
  linarith [mul_le_mul_of_nonneg_left hVi hc0]

end IGBlueprint.Lib.ExtZhan
