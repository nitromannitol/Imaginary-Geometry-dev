import IGBlueprint.Lib.ExtZhanGirC
import IGBlueprint.Lib.ExtZhanDet

/-! # Inversion symmetry of the tilted laws -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open QuantumZipper (IsForwardSol fwdMap drive)
open InteractingSLE (IsFilteredBrownianReal)
open scoped NNReal ENNReal unitInterval

namespace IGBlueprint.Lib.ExtZhan

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {κ l : ℝ} {P : Measure Ω}
  {𝓕 : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {ι : Type} [Fintype ι] {W : ℝ → ℝ}

theorem lamR_lin (m m' : ι → ι → ℝ) (c c' : ℝ) (y : ι → ℝ) :
    lamR (fun i j => c * m i j + c' * m' i j) y = c * lamR m y + c' * lamR m' y := by
  simp only [lamR, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]

theorem Lam_lin (h : Alive W) (hT : Tame W) (m m' : ι → ι → ℝ) (c c' : ℝ) {a b : ι} {x : ι → ℝ}
    (hx : x ∈ Cfg a b) :
    Lam W (fun i j => c * m i j + c' * m' i j) x = c * Lam W m x + c' * Lam W m' x := by
  refine tendsto_nhds_unique (tendsto_acc h hT _ hx) ?_
  refine (((tendsto_acc h hT m hx).const_mul c).add ((tendsto_acc h hT m' hx).const_mul c')).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  have hx0 := Cfg.pos hx
  rw [acc, acc, acc, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add
    ((intervalIntegrable_of_Ici (h.contOn_comp hx0 (contOn_lamR m)) le_rfl ht).const_mul c)
    ((intervalIntegrable_of_Ici (h.contOn_comp hx0 (contOn_lamR m')) le_rfl ht).const_mul c')]
  exact intervalIntegral.integral_congr fun s _ => (lamR_lin m m' c c' _).symm

variable [DecidableEq ι] {a b : ι} {x : ι → ℝ}

theorem Lam_sg_swap (a b : ι) (p : ℝ) (x : ι → ℝ) : Lam W (sg b a p) x = Lam W (sg a b p) x := by
  unfold Lam lamT
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  simp only [lamR_sg]; ring

theorem Lam_sg_smul (h : Alive W) (hT : Tame W) (p : ℝ) (hx : x ∈ Cfg a b) :
    Lam W (sg a b p) x = p * Lam W (sg a b 1) x := by
  have h1 := Lam_lin h hT (sg a b 1) (sg a b 1) p 0 hx
  have e : (fun i j => p * sg a b 1 i j + 0 * sg a b 1 i j) = sg a b p := by
    funext i j; simp [sg]
  rw [e] at h1; rw [h1]; ring

/-- The pair of observables, as a point of the square. -/
def obsY (κ : ℝ) (B : ℝ≥0 → Ω → ℝ) (m m' : ι → ι → ℝ) (x : ι → ℝ) (ω : Ω) : Fin 2 → I :=
  ![projIcc 0 1 zero_le_one (Real.exp (-Lam (drive κ B ω) m x)),
    projIcc 0 1 zero_le_one (Real.exp (-Lam (drive κ B ω) m' x))]

omit [DecidableEq ι] in
theorem obsY_val {m m' : ι → ι → ℝ} (hm : ∀ i j, 0 ≤ m i j) (hm' : ∀ i j, 0 ≤ m' i j) (x : ι → ℝ) (ω : Ω) :
    (obsY κ B m m' x ω 0 : ℝ) = Real.exp (-Lam (drive κ B ω) m x) ∧
      (obsY κ B m m' x ω 1 : ℝ) = Real.exp (-Lam (drive κ B ω) m' x) := by
  have h : ∀ {m : ι → ι → ℝ}, (∀ i j, 0 ≤ m i j) → Real.exp (-Lam (drive κ B ω) m x) ∈ Icc (0 : ℝ) 1 :=
    fun hm => ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (neg_nonpos.2 (Lam_nonneg hm x))⟩
  constructor
  · simp [obsY, projIcc_of_mem zero_le_one (h hm)]
  · simp [obsY, projIcc_of_mem zero_le_one (h hm')]

omit [DecidableEq ι] in
theorem obsY_meas (tf : TFrame κ P 𝓕 B) (m m' : ι → ι → ℝ) (hx : x ∈ Cfg a b) :
    Measurable (obsY κ B m m' x) := by
  refine measurable_pi_iff.2 fun i => ?_
  fin_cases i
  · exact (continuous_projIcc (h := zero_le_one' ℝ)).measurable.comp (Real.measurable_exp.comp (measurable_Lam tf m hx).neg)
  · exact (continuous_projIcc (h := zero_le_one' ℝ)).measurable.comp (Real.measurable_exp.comp (measurable_Lam tf m' hx).neg)

theorem exists_pow (L : Multiset (Fin 2)) : ∃ j k : ℕ, ∀ y : Fin 2 → I,
    (L.map fun k => (y k : ℝ)).prod = (y 0 : ℝ) ^ j * (y 1 : ℝ) ^ k := by
  induction L using Multiset.induction with
  | empty => exact ⟨0, 0, fun y => by simp⟩
  | cons i L ih =>
    obtain ⟨j, k, h⟩ := ih
    fin_cases i
    · exact ⟨j + 1, k, fun y => by simp [h]; ring⟩
    · exact ⟨j, k + 1, fun y => by simp [h]; ring⟩

/-- **Symmetry of mixed weights of any real order.** -/
theorem TFrame.sym (tf : TFrame κ P 𝓕 B) (hκ : 0 < κ) (hκ4 : κ < 4) (hx : x ∈ Cfg a b)
    {m : ι → ι → ℝ} (hm : ∀ i j, 0 ≤ m i j) (p : ℝ) :
    ∫ ω, Real.exp (-Lam (drive κ B ω) (sg a b p) x) * Real.exp (-Lam (drive κ B ω) m x) ∂P =
      ∫ ω, Real.exp (-Lam (drive κ B ω) (sg b a p) x⁻¹) * Real.exp (-Lam (drive κ B ω) m x⁻¹) ∂P := by
  have hP := tf.bm.isProbabilityMeasure'
  obtain ⟨M, hM, hinv⟩ := FF_inv (ι := ι) hκ hκ4
  obtain ⟨N, hN⟩ := exists_nat_ge M
  have hx' := (Cfg.inv hx)
  have hab : a ≠ b := fun h => (h ▸ hx.2.1).ne rfl
  have h1 : ∀ i j, 0 ≤ sg a b (1 : ℝ) i j := fun i j => by unfold sg; split_ifs <;> norm_num
  set u : (ι → ℝ) → Ω → ℝ := fun x ω => Real.exp (-Lam (drive κ B ω) (sg a b 1) x) with hu
  set v : (ι → ℝ) → Ω → ℝ := fun x ω => Real.exp (-Lam (drive κ B ω) m x) with hv
  have hu01 : ∀ x ω, 0 ≤ u x ω ∧ u x ω ≤ 1 := fun x ω =>
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (neg_nonpos.2 (Lam_nonneg h1 x))⟩
  -- moments
  have hmo : ∀ j k : ℕ, ∫ ω, u x ω ^ (2 * N) * (u x ω ^ j * v x ω ^ k) ∂P =
      ∫ ω, u x⁻¹ ω ^ (2 * N) * (u x⁻¹ ω ^ j * v x⁻¹ ω ^ k) ∂P := by
    intro j k
    let w : ι → ι → ℝ := fun i i' => 1 * ((N + j : ℝ) * sg a b 1 i i' + (N : ℝ) * sg b a 1 i i') +
      (k : ℝ) * m i i'
    have hba : ∀ i j, 0 ≤ sg b a (1 : ℝ) i j := fun i j => by unfold sg; split_ifs <;> norm_num
    have hw : ∀ i i', 0 ≤ w i i' := fun i i' => by
      have := h1 i i'; have := hba i i'; have := hm i i'; positivity
    have hw1 : M ≤ w a b := by
      have := mul_nonneg k.cast_nonneg (hm a b)
      have : w a b = N + j + k * m a b := by simp [w, sg, hab]
      rw [this]; have := j.cast_nonneg (α := ℝ); linarith
    have hw2 : M ≤ w b a := by
      have := mul_nonneg k.cast_nonneg (hm b a)
      have : w b a = N + k * m b a := by simp [w, sg, hab.symm]
      rw [this]; linarith
    have hval : ∀ {a' b' : ι} {z : ι → ℝ}, z ∈ Cfg a' b' → ∀ ω, Real.exp (-Lam (drive κ B ω) w z) =
        u z ω ^ (2 * N) * (u z ω ^ j * v z ω ^ k) := fun {a' b' z} hz ω => by
      have e1 := Lam_lin (tf.alive ω) (tf.tame ω) (fun i i' => (N + j : ℝ) * sg a b 1 i i' +
        (N : ℝ) * sg b a 1 i i') m 1 k hz
      have e2 := Lam_lin (tf.alive ω) (tf.tame ω) (sg a b 1) (sg b a 1) (N + j : ℝ) N hz
      rw [e2, Lam_sg_swap a b] at e1
      rw [e1, hu, hv]
      simp only [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1; push_cast; ring
    have h2 := hinv tf a b w hw hw1 hw2 x hx
    simp only [FF, hval hx, hval hx'] at h2
    exact h2.symm
  -- equality of the weighted laws
  have hum : ∀ {a' b' : ι} {z : ι → ℝ}, z ∈ Cfg a' b' → Measurable (u z) := fun hz =>
    Real.measurable_exp.comp (measurable_Lam tf _ hz).neg
  set μ : (ι → ℝ) → Measure (Fin 2 → I) := fun z =>
    (P.withDensity fun ω => ENNReal.ofReal (u z ω ^ (2 * N))).map (obsY κ B (sg a b 1) m z) with hμ
  have hint : ∀ {a' b' : ι} {z : ι → ℝ}, z ∈ Cfg a' b' → ∀ f : (Fin 2 → I) → ℝ, Measurable f →
      ∫ y, f y ∂μ z = ∫ ω, u z ω ^ (2 * N) * f (obsY κ B (sg a b 1) m z ω) ∂P := fun {a' b' z} hz f hf => by
    rw [hμ, integral_map (obsY_meas tf _ _ hz).aemeasurable hf.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul₀ ((hum hz).pow_const _).ennreal_ofReal.aemeasurable
      (ae_of_all _ fun ω => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp [ENNReal.toReal_ofReal (pow_nonneg (hu01 z ω).1 _)]
  have hfin : ∀ z, IsFiniteMeasure (μ z) := fun z => by
    have : IsFiniteMeasure (P.withDensity fun ω => ENNReal.ofReal (u z ω ^ (2 * N))) := by
      refine isFiniteMeasure_withDensity (ne_top_of_le_ne_top ENNReal.one_ne_top ?_)
      calc _ ≤ ∫⁻ _, 1 ∂P := lintegral_mono fun ω => by
            rw [← ENNReal.ofReal_one]
            exact ENNReal.ofReal_le_ofReal (pow_le_one₀ (hu01 z ω).1 (hu01 z ω).2)
        _ = 1 := by simp
    rw [hμ]; infer_instance
  have hmeq : μ x = μ x⁻¹ := by
    have := hfin x; have := hfin x⁻¹
    refine ext_of_moments fun L => ?_
    obtain ⟨j, k, hL⟩ := exists_pow L
    simp only [hL]
    have hfm : Measurable fun y : Fin 2 → I => (y 0 : ℝ) ^ j * (y 1 : ℝ) ^ k := by fun_prop
    rw [hint hx _ hfm, hint hx' _ hfm]
    simp only [(obsY_val h1 hm _ _).1, (obsY_val h1 hm _ _).2]
    exact hmo j k
  have hfm : Measurable fun y : Fin 2 → I => (y 0 : ℝ) ^ (p - (2 * N : ℕ)) * (y 1 : ℝ) := by fun_prop
  have hfin2 := (hint hx _ hfm).symm.trans ((congrArg (fun ν => ∫ y : Fin 2 → I,
    (y 0 : ℝ) ^ (p - (2 * N : ℕ)) * (y 1 : ℝ) ∂ν) hmeq).trans (hint hx' _ hfm))
  simp only [(obsY_val h1 hm _ _).1, (obsY_val h1 hm _ _).2] at hfin2
  have hpt : ∀ {a' b' : ι} {z : ι → ℝ}, z ∈ Cfg a' b' → (∀ ω, Lam (drive κ B ω) (sg a b p) z =
      p * Lam (drive κ B ω) (sg a b 1) z) → ∀ ω, u z ω ^ (2 * N) *
      (Real.exp (-Lam (drive κ B ω) (sg a b 1) z) ^ (p - (2 * N : ℕ)) *
        Real.exp (-Lam (drive κ B ω) m z)) =
      Real.exp (-Lam (drive κ B ω) (sg a b p) z) * Real.exp (-Lam (drive κ B ω) m z) :=
    fun hz he ω => by
      rw [he, hu, ← mul_assoc]
      congr 1
      simp only [← Real.exp_nat_mul, ← Real.exp_mul, ← Real.exp_add]
      congr 1; ring
  have e' : ∀ ω, Lam (drive κ B ω) (sg a b p) x⁻¹ = p * Lam (drive κ B ω) (sg a b 1) x⁻¹ := fun ω => by
    rw [← Lam_sg_swap a b, Lam_sg_smul (tf.alive ω) (tf.tame ω) p hx', Lam_sg_swap a b]
  simp only [hpt hx fun ω => Lam_sg_smul (tf.alive ω) (tf.tame ω) p hx, hpt hx' e'] at hfin2
  simp only [Lam_sg_swap a b]
  exact hfin2

/-- **The tilted laws are exchanged by inversion.** -/
theorem TFrame.sym_Q (tf : TFrame κ P 𝓕 B) (hκ : 0 < κ) (hκ4 : κ < 4) (hl : lc κ < l) (hx : x ∈ Cfg a b)
    {m : ι → ι → ℝ} (hm : ∀ i j, 0 ≤ m i j) :
    ∫ ω, Real.exp (-Lam (drive κ B ω) m x) ∂Qm κ l P B a b x =
      ∫ ω, Real.exp (-Lam (drive κ B ω) m x⁻¹) ∂Qm κ l P B b a x⁻¹ := by
  rw [tf.integral_Q hκ hκ4 hl hx, tf.integral_Q hκ hκ4 hl (Cfg.inv hx)]
  have e : x⁻¹ b / x⁻¹ a = x a / x b := by simp [div_eq_mul_inv, mul_comm]
  have h := tf.sym hκ hκ4 hx hm (pl κ l)
  simp only [dens, e]
  have r : ∀ A H F V : ℝ, A * F / H * V = F / H * (A * V) := fun A H F V => by ring
  simp only [r, integral_const_mul]
  rw [h]

end IGBlueprint.Lib.ExtZhan
