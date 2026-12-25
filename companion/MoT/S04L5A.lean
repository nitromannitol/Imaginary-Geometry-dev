import MoT.S04L5AA

/-!
# Node 4.L5a: decay of the conditioned motion (text (4.3) `eq:Rdecay`, 06-levels lines 139 to 153 and 467 to 473)

For `λ > 0`, `v > 0`: `E sup_{j ≤ t ≤ j+1} e^{-λ R^{v,d}_t} ≤ C (1+j)^{-3/2}`, uniformly for `0 ≤ d ≤ D`, every `D` (`decay_uniform`); for a fixed
`d > 0` the bound is `C e^{-cj}` (`decay_exp`). `decay` is both together, word for word the numbered statement `Anc.anc_4_text_decay`.
A moment `(sup e^{-λR})^q` is the case `qλ`. `measurable_sup_exp` is the measurability of the supremum, for sums over `j`.

The proof does not use the density of `R`: the norm is at least a third of the sum of the absolute values of the three coordinates, and each
coordinate gives the factor `(1+j)^{-1/2}` (file `S04L5AA`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace MoT.S04L5A

/-- The supremum over one time interval is measurable in the Brownian motions. -/
theorem measurable_sup_exp (v d lam : ℝ) (s : Set ℝ≥0) :
    Measurable fun b : Fin 3 → HalfPath => ⨆ t ∈ s, ENNReal.ofReal (Real.exp (-lam * condPos v d b t)) :=
  (lowerSemicontinuous_biSup fun t _ =>
    (show Continuous fun b : Fin 3 → HalfPath => ENNReal.ofReal (Real.exp (-lam * condPos v d b t)) from
      ENNReal.continuous_ofReal.comp (by unfold condPos; fun_prop)).lowerSemicontinuous).measurable

/-- The mean of the supremum is at most a product over the three coordinates. -/
theorem lintegral_sup_le {v lam : ℝ} (hv : 0 < v) (hl : 0 < lam) (d : ℝ) (j : ℕ) :
    ∫⁻ b, (⨆ t ∈ Icc (j : ℝ≥0) (j + 1), ENNReal.ofReal (Real.exp (-lam * condPos v d b t))) ∂(Measure.pi fun _ : Fin 3 => wiener) ≤
      coordM v (lam / 3) d j * (coordM v (lam / 3) 0 j * coordM v (lam / 3) 0 j) *
        (ENNReal.ofReal (Real.exp (lam / 3 * |d|)) * (∫⁻ w, gSup (lam / 3 * √v) w ∂wiener) ^ 3) := by
  have hm := fun d => measurable_coordB v (lam / 3) d j
  have hq2 : Measurable fun q : HalfPath × HalfPath => coordB v (lam / 3) 0 j q.1 * coordB v (lam / 3) 0 j q.2 :=
    ((hm 0).comp measurable_fst).mul ((hm 0).comp measurable_snd)
  have hq : Measurable fun q : HalfPath × HalfPath × HalfPath =>
      coordB v (lam / 3) d j q.1 * (coordB v (lam / 3) 0 j q.2.1 * coordB v (lam / 3) 0 j q.2.2) :=
    ((hm d).comp measurable_fst).mul (hq2.comp measurable_snd)
  calc _ ≤ ∫⁻ b : Fin 3 → HalfPath, coordB v (lam / 3) d j (b 0) * (coordB v (lam / 3) 0 j (b 1) * coordB v (lam / 3) 0 j (b 2))
        ∂(Measure.pi fun _ : Fin 3 => wiener) := by
        refine lintegral_mono fun b => iSup₂_le fun t ht => ?_
        refine (ENNReal.ofReal_le_ofReal (S04B1.exp_condPos_le hl.le hv b t)).trans ?_
        rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_mul (Real.exp_pos _).le]
        have h0 := fun i => le_coordB (v := v) (κ := lam / 3) (by positivity) 0 j (b i) ht
        simp only [zero_mul] at h0
        exact mul_le_mul' (le_coordB (by positivity) d j (b 0) ht) (mul_le_mul' (h0 1) (h0 2))
    _ = ∫⁻ q : HalfPath × HalfPath × HalfPath, coordB v (lam / 3) d j q.1 * (coordB v (lam / 3) 0 j q.2.1 * coordB v (lam / 3) 0 j q.2.2)
        ∂wiener.prod (wiener.prod wiener) := S04B1.measurePreserving_three.lintegral_comp hq
    _ = _ := by
        rw [lintegral_prod_mul (g := fun q : HalfPath × HalfPath => coordB v (lam / 3) 0 j q.1 * coordB v (lam / 3) 0 j q.2)
          (hm d).aemeasurable hq2.aemeasurable, lintegral_prod_mul (hm 0).aemeasurable (hm 0).aemeasurable]
        simp only [lintegral_coordB, abs_zero, mul_zero, Real.exp_zero, ENNReal.ofReal_one, one_mul]
        ring

/-- **Decay of the conditioned motion**, (4.3) `eq:Rdecay`: the rate `(1+j)^{-3/2}`, uniformly for drifts in `[0,D]`. -/
theorem decay_uniform {v lam : ℝ} (hv : 0 < v) (hl : 0 < lam) (D : ℝ) :
    ∃ C : ℝ, ∀ d ∈ Icc 0 D, ∀ j : ℕ,
      ∫⁻ b, (⨆ t ∈ Icc (j : ℝ≥0) (j + 1), ENNReal.ofReal (Real.exp (-lam * condPos v d b t))) ∂(Measure.pi fun _ : Fin 3 => wiener) ≤
        ENNReal.ofReal (C * (1 + (j : ℝ)) ^ (-(3 / 2) : ℝ)) := by
  set K : ℝ≥0∞ := 1 + ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-(lam / 3 * √v) * |x|))
  set G : ℝ≥0∞ := ∫⁻ w, gSup (lam / 3 * √v) w ∂wiener
  have hK : K ≠ ∞ := ENNReal.add_ne_top.2
    ⟨ENNReal.one_ne_top, (S04B1.integrable_exp_abs (b := lam / 3 * √v) (by positivity)).lintegral_lt_top.ne⟩
  have hG : G ≠ ∞ := (lintegral_gSup_lt_top _).ne
  set M : ℝ≥0∞ := K ^ 3 * (ENNReal.ofReal (Real.exp (lam / 3 * D)) * G ^ 3) with hM
  have hMt : M ≠ ∞ := by finiteness
  refine ⟨M.toReal, fun d hd j => (lintegral_sup_le hv hl d j).trans ?_⟩
  have h1 : (0 : ℝ) < 1 + j := by positivity
  set r : ℝ≥0∞ := ENNReal.ofReal ((1 + (j : ℝ)) ^ (-(1 / 2) : ℝ))
  have hr : ENNReal.ofReal ((1 + (j : ℝ)) ^ (-(3 / 2) : ℝ)) = r * (r * r) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add h1, ← Real.rpow_add h1]
    norm_num
  have hc : ∀ e, coordM v (lam / 3) e j ≤ r * K := fun e => coordM_le hv (by positivity) e j
  have he : ENNReal.ofReal (Real.exp (lam / 3 * |d|)) ≤ ENNReal.ofReal (Real.exp (lam / 3 * D)) :=
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by rw [abs_of_nonneg hd.1]; exact hd.2) (by positivity)))
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hMt, hr]
  refine (mul_le_mul' (mul_le_mul' (hc d) (mul_le_mul' (hc 0) (hc 0))) (mul_le_mul' he le_rfl)).trans (le_of_eq ?_)
  rw [hM]; ring

/-- **Exponential decay** for a fixed positive drift (06-levels lines 467 to 473, used for the disks). -/
theorem decay_exp {v lam : ℝ} (hv : 0 < v) (hl : 0 < lam) {d : ℝ} (hd : 0 < d) :
    ∃ C c : ℝ, 0 < c ∧ ∀ j : ℕ,
      ∫⁻ b, (⨆ t ∈ Icc (j : ℝ≥0) (j + 1), ENNReal.ofReal (Real.exp (-lam * condPos v d b t))) ∂(Measure.pi fun _ : Fin 3 => wiener) ≤
        ENNReal.ofReal (C * Real.exp (-c * j)) := by
  obtain ⟨c, hc, h⟩ := coordM_exp (κ := lam / 3) hv (by positivity) hd
  have hG : ∫⁻ w, gSup (lam / 3 * √v) w ∂wiener ≠ ∞ := (lintegral_gSup_lt_top _).ne
  set M : ℝ≥0∞ := ENNReal.ofReal (Real.exp (lam / 3 * |d|)) * (∫⁻ w, gSup (lam / 3 * √v) w ∂wiener) ^ 3
  have hMt : M ≠ ∞ := by finiteness
  refine ⟨M.toReal, c, hc, fun j => (lintegral_sup_le hv hl d j).trans ?_⟩
  have h0 := coordM_le_one (κ := lam / 3) (by positivity) v 0 j
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hMt, mul_comm M]
  exact mul_le_mul' ((mul_le_mul' (h j) (mul_le_one' h0 h0)).trans (mul_one _).le) le_rfl

/-- **Node 4.L5a**, word for word the numbered statement `Anc.anc_4_text_decay`. -/
theorem decay {v lam : ℝ} (hv : 0 < v) (hl : 0 < lam) :
    (∀ D : ℝ, 0 ≤ D → ∃ C : ℝ, ∀ d ∈ Icc 0 D, ∀ j : ℕ,
      ∫⁻ b, (⨆ t ∈ Icc (j : ℝ≥0) (j + 1), ENNReal.ofReal (Real.exp (-lam * condPos v d b t))) ∂(Measure.pi fun _ : Fin 3 => wiener) ≤
        ENNReal.ofReal (C * (1 + (j : ℝ)) ^ (-(3 / 2) : ℝ))) ∧
    ∀ d : ℝ, 0 < d → ∃ C c : ℝ, 0 < c ∧ ∀ j : ℕ,
      ∫⁻ b, (⨆ t ∈ Icc (j : ℝ≥0) (j + 1), ENNReal.ofReal (Real.exp (-lam * condPos v d b t))) ∂(Measure.pi fun _ : Fin 3 => wiener) ≤
        ENNReal.ofReal (C * Real.exp (-c * j)) :=
  ⟨fun D _ => decay_uniform hv hl D, fun _ hd => decay_exp hv hl hd⟩

end MoT.S04L5A
