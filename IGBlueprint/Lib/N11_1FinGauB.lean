import IGBlueprint.Lib.N11_1FinGau

/-!
# Node 11.1: the affinity of two Gaussian vectors with a common part

* `gs_mix`: a Gaussian law with variance form `S + K`, `S` diagonal, is a mixture of product laws;
* `diag_af`: the affinity bound in diagonal coordinates.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Complex
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N11_1FinAff

/-- The product law with means `h` and variances `s`. -/
def prodG {n : ℕ} (s : Fin n → ℝ≥0) (h : Fin n → ℝ) : Measure (Fin n → ℝ) :=
  Measure.pi fun i => gaussianReal (h i) (s i)

theorem prodG_eq {n : ℕ} (s : Fin n → ℝ≥0) (h : Fin n → ℝ) :
    prodG s h = (Measure.pi fun i => gaussianReal 0 (s i)).map (fun x => fun i => h i + x i) := by
  rw [Measure.pi_map_pi (μ := fun i => gaussianReal 0 (s i)) (f := fun i x => h i + x)
    (fun i => (measurable_const_add _).aemeasurable)]
  unfold prodG
  congr 1
  ext1 i
  rw [gaussianReal_map_const_add, zero_add]

theorem prodG_apply {n : ℕ} (s : Fin n → ℝ≥0) (h : Fin n → ℝ) {A : Set (Fin n → ℝ)} (hA : MeasurableSet A) :
    prodG s h A = (Measure.pi fun i => gaussianReal 0 (s i)) (Prod.mk h ⁻¹'
      ((fun z : (Fin n → ℝ) × (Fin n → ℝ) => fun i => z.1 i + z.2 i) ⁻¹' A)) := by
  rw [prodG_eq, Measure.map_apply (by fun_prop) hA]
  rfl

theorem measurable_prodG {n : ℕ} (s : Fin n → ℝ≥0) : Measurable (prodG s) := by
  refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
  have hj : Measurable fun z : (Fin n → ℝ) × (Fin n → ℝ) => fun i => z.1 i + z.2 i := by fun_prop
  have h := measurable_measure_prodMk_left (ν := Measure.pi fun i => gaussianReal 0 (s i)) (hj hA)
  have he : (fun h => prodG s h A) = fun h => (Measure.pi fun i => gaussianReal 0 (s i)) (Prod.mk h ⁻¹'
      ((fun z : (Fin n → ℝ) × (Fin n → ℝ) => fun i => z.1 i + z.2 i) ⁻¹' A)) :=
    funext fun h => prodG_apply s h hA
  rw [he]
  exact h

instance {n : ℕ} (s : Fin n → ℝ≥0) (h : Fin n → ℝ) : IsProbabilityMeasure (prodG s h) := by
  unfold prodG; infer_instance

/-- A Gaussian law is a mixture of product laws. -/
theorem gs_mix {n : ℕ} {P N : Measure (Fin n → ℝ)} {m : Fin n → ℝ} {K : (Fin n → ℝ) → ℝ} (s : Fin n → ℝ≥0)
    (hP : Gs P m (fun a => ∑ i, (s i : ℝ)*(a i)^2 + K a)) (hN : Gs N m K) : P = N.bind (prodG s) := by
  have := hP.1
  have := hN.1
  let μ₀ := Measure.pi fun i => gaussianReal 0 (s i)
  let j : (Fin n → ℝ) × (Fin n → ℝ) → (Fin n → ℝ) := fun z => fun i => z.1 i + z.2 i
  have hj : Measurable j := by fun_prop
  have h1 : N.bind (prodG s) = (N.prod μ₀).map j := by
    ext A hA
    rw [Measure.bind_apply hA (measurable_prodG s).aemeasurable, Measure.map_apply hj hA,
      Measure.prod_apply (hj hA)]
    exact lintegral_congr fun h => prodG_apply s h hA
  rw [h1]
  refine ext_char fun u => ?_
  rw [hP.2 u, integral_map hj.aemeasurable (measurable_cis u).aestronglyMeasurable]
  have h2 : ∀ z : (Fin n → ℝ) × (Fin n → ℝ), cexp (((∑ k, u k * j z k : ℝ) : ℂ)*I) =
      cexp (((∑ k, u k * z.1 k : ℝ) : ℂ)*I) * cexp (((∑ k, u k * z.2 k : ℝ) : ℂ)*I) := by
    intro z
    rw [← Complex.exp_add, ← add_mul, ← ofReal_add, ← Finset.sum_add_distrib]
    simp only [j, mul_add]
  rw [integral_congr_ae (ae_of_all _ h2), integral_prod_mul (f := fun x : Fin n → ℝ => cexp (((∑ k, u k * x k : ℝ) : ℂ)*I)) (g := fun x : Fin n → ℝ => cexp (((∑ k, u k * x k : ℝ) : ℂ)*I)), hN.2 u]
  have h3 : ∀ x : Fin n → ℝ, cexp (((∑ k, u k * x k : ℝ) : ℂ)*I) = ∏ k, cexp ((u k : ℂ)*(x k)*I) := by
    intro x
    rw [← Complex.exp_sum]
    congr 1
    push_cast
    rw [Finset.sum_mul]
  have h4 : ∫ x, cexp (((∑ k, u k * x k : ℝ) : ℂ)*I) ∂μ₀ = cexp (-((∑ i, (s i : ℝ)*(u i)^2 : ℝ) : ℂ)/2) := by
    rw [integral_congr_ae (ae_of_all _ h3)]
    rw [integral_fintype_prod_eq_prod (μ := fun i => gaussianReal 0 (s i)) (fun k (y : ℝ) => cexp ((u k : ℂ)*y*I))]
    have h5 : ∀ k, ∫ y : ℝ, cexp ((u k : ℂ)*(y : ℂ)*I) ∂gaussianReal 0 (s k) = cexp (-((s k : ℝ)*(u k)^2 : ℝ)/2) := by
      intro k
      have h := charFun_gaussianReal (μ := 0) (v := s k) (u k)
      rw [charFun_apply_real] at h
      rw [h]
      congr 1
      push_cast
      ring
    simp only [h5]
    rw [← Complex.exp_sum]
    congr 1
    push_cast
    rw [← Finset.sum_neg_distrib, Finset.sum_div]
  rw [h4, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- The affinity bound in diagonal coordinates. -/
theorem diag_af {n : ℕ} {P P' : Measure (Fin n → ℝ)} {m m' : Fin n → ℝ} (s : Fin n → ℝ≥0)
    (K K' : LinearMap.BilinForm ℝ (Fin n → ℝ)) (hKs : ∀ u v, K u v = K v u) (hKs' : ∀ u v, K' u v = K' v u)
    (hK0 : ∀ u, 0 ≤ K u u) (hK0' : ∀ u, 0 ≤ K' u u)
    (hP : Gs P m (fun a => ∑ i, (s i : ℝ)*(a i)^2 + K a a))
    (hP' : Gs P' m' (fun a => ∑ i, (s i : ℝ)*(a i)^2 + K' a a))
    (hs : ∀ i, s i = 1 ∨ s i = 0 ∧ m i = m' i ∧ K (Pi.single i 1) (Pi.single i 1) = 0 ∧
      K' (Pi.single i 1) (Pi.single i 1) = 0) :
    Real.exp (-(∑ i, ((m i - m' i)^2 + K (Pi.single i 1) (Pi.single i 1) +
      K' (Pi.single i 1) (Pi.single i 1)))/8) ≤ af P P' := by
  obtain ⟨N,hN,mN⟩ := exists_gs m K hKs hK0
  obtain ⟨N',hN',mN'⟩ := exists_gs m' K' hKs' hK0'
  have := hN.1
  have := hN'.1
  have := hP.1
  have := hP'.1
  let M := N.prod N'
  have e1 : P = M.bind (fun z => prodG s z.1) := by
    rw [gs_mix s hP hN]
    have : N = M.map Prod.fst := by rw [Measure.map_fst_prod]; simp
    conv_lhs => rw [this]
    ext A hA
    have hm : Measurable fun z : (Fin n → ℝ) × (Fin n → ℝ) => prodG s z.1 :=
      (measurable_prodG s).comp measurable_fst
    rw [Measure.bind_apply hA (measurable_prodG s).aemeasurable, Measure.bind_apply hA hm.aemeasurable]
    exact lintegral_map (f := fun a => prodG s a A)
      ((Measure.measurable_coe hA).comp (measurable_prodG s)) measurable_fst
  have e2 : P' = M.bind (fun z => prodG s z.2) := by
    rw [gs_mix s hP' hN']
    have : N' = M.map Prod.snd := by rw [Measure.map_snd_prod]; simp
    conv_lhs => rw [this]
    ext A hA
    have hm : Measurable fun z : (Fin n → ℝ) × (Fin n → ℝ) => prodG s z.2 :=
      (measurable_prodG s).comp measurable_snd
    rw [Measure.bind_apply hA (measurable_prodG s).aemeasurable, Measure.bind_apply hA hm.aemeasurable]
    exact lintegral_map (f := fun a => prodG s a A)
      ((Measure.measurable_coe hA).comp (measurable_prodG s)) measurable_snd
  -- the total square
  let Y : (Fin n → ℝ) × (Fin n → ℝ) → ℝ := fun z => ∑ i, (z.1 i - z.2 i)^2
  let c := ∑ i, ((m i - m' i)^2 + K (Pi.single i 1) (Pi.single i 1) + K' (Pi.single i 1) (Pi.single i 1))
  have hfst : ∀ {f : (Fin n → ℝ) → ℝ}, Integrable f N → Integrable (fun z => f z.1) M := fun h => h.comp_fst N'
  have hsnd : ∀ {f : (Fin n → ℝ) → ℝ}, Integrable f N' → Integrable (fun z => f z.2) M := fun h => h.comp_snd N
  have ifst : ∀ {f : (Fin n → ℝ) → ℝ}, ∫ z, f z.1 ∂M = ∫ x, f x ∂N := by
    intro f; simp only [M]; rw [integral_fun_fst]; simp
  have isnd : ∀ {f : (Fin n → ℝ) → ℝ}, ∫ z, f z.2 ∂M = ∫ x, f x ∂N' := by
    intro f; simp only [M]; rw [integral_fun_snd]; simp
  have hsq : ∀ i, Integrable (fun x : Fin n → ℝ => (x i - m i)^2) N := by
    intro i
    have h := ((mN i).2.1.sub ((mN i).1.const_mul (2*m i))).add (integrable_const ((m i)^2))
    refine h.congr (ae_of_all _ fun x => ?_)
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  have hsq' : ∀ i, Integrable (fun x : Fin n → ℝ => (x i - m' i)^2) N' := by
    intro i
    have h := ((mN' i).2.1.sub ((mN' i).1.const_mul (2*m' i))).add (integrable_const ((m' i)^2))
    refine h.congr (ae_of_all _ fun x => ?_)
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  have hl : ∀ i, Integrable (fun x : Fin n → ℝ => x i - m i) N := fun i => (mN i).1.sub (integrable_const _)
  have hl' : ∀ i, Integrable (fun x : Fin n → ℝ => x i - m' i) N' := fun i => (mN' i).1.sub (integrable_const _)
  have il : ∀ i, ∫ x, (x i - m i) ∂N = 0 := by
    intro i; rw [integral_sub (mN i).1 (integrable_const _), (mN i).2.2.1]; simp
  have il' : ∀ i, ∫ x, (x i - m' i) ∂N' = 0 := by
    intro i; rw [integral_sub (mN' i).1 (integrable_const _), (mN' i).2.2.1]; simp
  have hterm : ∀ i, Integrable (fun z : (Fin n → ℝ) × (Fin n → ℝ) => (z.1 i - z.2 i)^2) M ∧
      ∫ z, (z.1 i - z.2 i)^2 ∂M = (m i - m' i)^2 + K (Pi.single i 1) (Pi.single i 1) +
        K' (Pi.single i 1) (Pi.single i 1) := by
    intro i
    let d := m i - m' i
    have hexp : ∀ z : (Fin n → ℝ) × (Fin n → ℝ), (z.1 i - z.2 i)^2 =
        (z.1 i - m i)^2 + ((z.2 i - m' i)^2 + ((-2)*((z.1 i - m i)*(z.2 i - m' i)) +
          ((2*d)*(z.1 i - m i) + ((-2*d)*(z.2 i - m' i) + d^2)))) := by
      intro z; simp only [d]; ring
    have i1 := hfst (hsq i)
    have i2 := hsnd (hsq' i)
    have i3 : Integrable (fun z : (Fin n → ℝ) × (Fin n → ℝ) => (z.1 i - m i)*(z.2 i - m' i)) M :=
      (hl i).mul_prod (hl' i)
    have i4 := hfst (hl i)
    have i5 := hsnd (hl' i)
    have i6 : Integrable (fun _ : (Fin n → ℝ) × (Fin n → ℝ) => d^2) M := integrable_const _
    have j5 := (i5.const_mul (-2*d)).add i6
    have j4 := (i4.const_mul (2*d)).add j5
    have j3 := (i3.const_mul (-2)).add j4
    have j2 := i2.add j3
    have j1 := i1.add j2
    refine ⟨j1.congr (ae_of_all _ fun z => (hexp z).symm), ?_⟩
    rw [integral_congr_ae (ae_of_all _ hexp)]
    have k1 := integral_add i1 j2
    have k2 := integral_add i2 j3
    have k3 := integral_add (i3.const_mul (-2)) j4
    have k4 := integral_add (i4.const_mul (2*d)) j5
    have k5 := integral_add (i5.const_mul (-2*d)) i6
    simp only [Pi.add_apply] at k1 k2 k3 k4 k5
    rw [k1,k2,k3,k4,k5]
    rw [ifst (f := fun x => (x i - m i)^2), isnd (f := fun x => (x i - m' i)^2), integral_const_mul,
      integral_const_mul, integral_const_mul, ifst (f := fun x => x i - m i), isnd (f := fun x => x i - m' i),
      il, il', (mN i).2.2.2, (mN' i).2.2.2]
    have k6 : ∫ z : (Fin n → ℝ) × (Fin n → ℝ), (z.1 i - m i)*(z.2 i - m' i) ∂M = 0 := by
      have := integral_prod_mul (μ := N) (ν := N') (fun x : Fin n → ℝ => x i - m i) (fun x => x i - m' i)
      rw [il, zero_mul] at this
      exact this
    rw [k6]
    simp only [mul_zero, zero_add, integral_const, probReal_univ, one_smul, d]
    ring
  have hYi : Integrable Y M := integrable_finsetSum _ fun i _ => (hterm i).1
  have hY : ∫ z, Y z ∂M = c := by
    simp only [Y]
    rw [integral_finsetSum _ fun i _ => (hterm i).1]
    exact Finset.sum_congr rfl fun i _ => (hterm i).2
  -- the degenerate coordinates
  have hdeg : ∀ᵐ z ∂M, ∀ i, s i = 1 ∨ s i = 0 ∧ z.1 i = z.2 i := by
    rw [ae_all_iff]
    intro i
    rcases hs i with h | ⟨h,hm,hk,hk'⟩
    · exact ae_of_all _ fun z => Or.inl h
    · have h0 := (hterm i).2
      rw [hm,hk,hk',sub_self] at h0
      norm_num at h0
      rw [integral_eq_zero_iff_of_nonneg (fun z => sq_nonneg _) (hterm i).1] at h0
      filter_upwards [h0] with z hz
      exact Or.inr ⟨h, sub_eq_zero.1 (pow_eq_zero_iff (two_ne_zero) |>.1 hz)⟩
  have hge : ∫⁻ z, ENNReal.ofReal (Real.exp (-(Y z)/8)) ∂M ≤ aff P P' := by
    rw [e1,e2]
    refine aff_mix ((measurable_prodG s).comp measurable_fst) ((measurable_prodG s).comp measurable_snd) ?_
    filter_upwards [hdeg] with z hz
    exact aff_pi z.1 z.2 s hz
  -- Jensen, by the tangent line
  have hYm : Measurable Y := by fun_prop
  have hlow : Real.exp (-c/8) ≤ ∫ z, Real.exp (-(Y z)/8) ∂M := by
    have hY0 : ∀ z, 0 ≤ Y z := fun z => Finset.sum_nonneg fun i _ => sq_nonneg _
    have hei : Integrable (fun z => Real.exp (-(Y z)/8)) M := by
      refine (integrable_const (1:ℝ)).mono' (by fun_prop) (ae_of_all _ fun z => ?_)
      rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
      have := hY0 z
      linarith
    have hlin : Integrable (fun z => Real.exp (-c/8)*(1 + c/8) - Real.exp (-c/8)/8 * Y z) M :=
      (integrable_const _).sub (hYi.const_mul _)
    have : Real.exp (-c/8) = ∫ z, (Real.exp (-c/8)*(1 + c/8) - Real.exp (-c/8)/8 * Y z) ∂M := by
      rw [integral_sub (integrable_const _) (hYi.const_mul _), integral_const_mul (Real.exp (-c/8)/8) Y, hY]
      simp only [integral_const, probReal_univ, one_smul]
      ring
    rw [this]
    refine integral_mono hlin hei fun z => ?_
    have h := Real.add_one_le_exp (-(Y z)/8 + c/8)
    have h2 : Real.exp (-(Y z)/8) = Real.exp (-c/8) * Real.exp (-(Y z)/8 + c/8) := by
      rw [← Real.exp_add]; congr 1; ring
    simp only
    rw [h2]
    have := mul_le_mul_of_nonneg_left h (Real.exp_nonneg (-c/8))
    refine le_trans (le_of_eq ?_) this
    ring
  refine hlow.trans ?_
  rw [af, ← ENNReal.ofReal_le_iff_le_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (aff_le_one P P'))]
  refine le_trans (le_of_eq ?_) hge
  rw [ofReal_integral_eq_lintegral_ofReal]
  · refine (integrable_const (1:ℝ)).mono' (by fun_prop) (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
    have : 0 ≤ Y z := Finset.sum_nonneg fun i _ => sq_nonneg _
    linarith
  · exact ae_of_all _ fun z => Real.exp_nonneg _

/-- The affinity of two Gaussian vectors whose variance forms have a common part `S`. -/
theorem gauss_af {n : ℕ} {P P' : Measure (Fin n → ℝ)} {m m' : Fin n → ℝ}
    (S K K' : LinearMap.BilinForm ℝ (Fin n → ℝ)) (hSs : ∀ u v, S u v = S v u)
    (hKs : ∀ u v, K u v = K v u) (hKs' : ∀ u v, K' u v = K' v u)
    (hS0 : ∀ u, 0 ≤ S u u) (hK0 : ∀ u, 0 ≤ K u u) (hK0' : ∀ u, 0 ≤ K' u u)
    (hP : Gs P m (fun a => S a a + K a a)) (hP' : Gs P' m' (fun a => S a a + K' a a))
    (hN : ∀ u, S u u = 0 → K u u = 0 ∧ K' u u = 0) {τ τ' d : ℝ} (hd : 0 ≤ d)
    (hτ : ∀ (r : ℕ) (v : Fin r → Fin n → ℝ), (∀ i j, S (v i) (v j) = if i = j then 1 else 0) →
      ∑ i, K (v i) (v i) ≤ τ)
    (hτ' : ∀ (r : ℕ) (v : Fin r → Fin n → ℝ), (∀ i j, S (v i) (v j) = if i = j then 1 else 0) →
      ∑ i, K' (v i) (v i) ≤ τ')
    (hm : ∀ u, (∑ j, u j * (m j - m' j))^2 ≤ d * S u u) :
    Real.exp (-(τ + τ' + d)/8) ≤ af P P' := by
  classical
  have := hP.1
  have := hP'.1
  obtain ⟨b,hb⟩ := LinearMap.BilinForm.exists_orthogonal_basis (B := S) ⟨fun u v => by
    simpa using hSs u v⟩
  have hfr : Module.finrank ℝ (Fin n → ℝ) = n := by simp
  let e : Fin n ≃ Fin (Module.finrank ℝ (Fin n → ℝ)) := finCongr hfr.symm
  let w := b.reindex e.symm
  have hw : ∀ i j, i ≠ j → S (w i) (w j) = 0 := by
    intro i j h
    have := hb (show e i ≠ e j from fun h' => h (e.injective h'))
    simpa [w] using this
  let c : Fin n → ℝ := fun i => if S (w i) (w i) = 0 then 1 else (√(S (w i) (w i)))⁻¹
  have hc : ∀ i, c i ≠ 0 := by
    intro i
    simp only [c]
    split_ifs with h
    · exact one_ne_zero
    · exact inv_ne_zero (Real.sqrt_ne_zero'.2 (lt_of_le_of_ne (hS0 _) (Ne.symm h)))
  let v : Fin n → Fin n → ℝ := fun i => c i • w i
  let s : Fin n → ℝ≥0 := fun i => if S (w i) (w i) = 0 then 0 else 1
  have hv : ∀ i j, S (v i) (v j) = if i = j then (s i : ℝ) else 0 := by
    intro i j
    simp only [v, map_smul, LinearMap.smul_apply, smul_eq_mul]
    split_ifs with h
    · subst h
      simp only [c,s]
      split_ifs with h
      · simp [h]
      · have hpos : 0 < S (w i) (w i) := lt_of_le_of_ne (hS0 _) (Ne.symm h)
        have hsq := Real.mul_self_sqrt hpos.le
        have hne : √(S (w i) (w i)) ≠ 0 := Real.sqrt_ne_zero'.2 hpos
        field_simp
        simp only [NNReal.coe_one]
        nlinarith
    · rw [hw i j h]; simp
  -- the change of coordinates and its inverse
  let T : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) := (Matrix.of v).mulVecLin
  have hT : ∀ x, T x = rows v x := by
    intro x
    ext k
    simp [T, rows, Matrix.mulVec, dotProduct]
  have hTi : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have h1 : ∀ i, ∑ j, w i j * x j = 0 := by
      intro i
      have h := congrFun hx i
      rw [hT] at h
      simp only [rows, v, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_assoc] at h
      rw [← Finset.mul_sum] at h
      exact (mul_eq_zero.1 h).resolve_left (hc i)
    have h2 : ∀ y : Fin n → ℝ, ∑ j, y j * x j = 0 := by
      intro y
      rw [← w.sum_repr y]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun i _ => ?_
      simp only [mul_assoc]
      rw [← Finset.mul_sum, h1, mul_zero]
    ext j
    have := h2 (Pi.single j 1)
    simpa [Pi.single_apply] using this
  let E := LinearEquiv.ofInjectiveEndo T hTi
  have hinv : ∀ x, E.symm (rows v x) = x := by
    intro x
    rw [← hT]
    exact E.symm_apply_apply x
  have hEm : Measurable E.symm := (LinearMap.continuous_of_finiteDimensional E.symm.toLinearMap).measurable
  have hback : ∀ R : Measure (Fin n → ℝ), (R.map (rows v)).map E.symm = R := by
    intro R
    rw [Measure.map_map hEm (measurable_rows v)]
    have : (E.symm : (Fin n → ℝ) → Fin n → ℝ) ∘ rows v = id := funext hinv
    rw [this, Measure.map_id]
  -- the forms in the new coordinates
  let L : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) := (Matrix.of v).vecMulLinear
  have hL : ∀ a : Fin n → ℝ, L a = fun j => ∑ k, a k * v k j := by
    intro a
    ext j
    simp [L, Matrix.vecMul, dotProduct]
  have hLs : ∀ i, L (Pi.single i 1) = v i := by
    intro i
    rw [hL]
    ext j
    simp [Pi.single_apply]
  have hLsum : ∀ a : Fin n → ℝ, L a = ∑ k, a k • v k := by
    intro a
    rw [hL]
    ext j
    simp
  have hform : ∀ a : Fin n → ℝ, S (L a) (L a) = ∑ i, (s i : ℝ)*(a i)^2 := by
    intro a
    rw [hLsum]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, hv]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp
    ring
  let K₁ := K.compl₁₂ L L
  let K₁' := K'.compl₁₂ L L
  have hK₁ : ∀ a b, K₁ a b = K (L a) (L b) := fun a b => rfl
  have hK₁' : ∀ a b, K₁' a b = K' (L a) (L b) := fun a b => rfl
  have hQ : Gs (P.map (rows v)) (rows v m) (fun a => ∑ i, (s i : ℝ)*(a i)^2 + K₁ a a) := by
    have h := hP.map v
    refine ⟨h.1, fun u => (h.2 u).trans ?_⟩
    simp only [← hL, hform, hK₁]
  have hQ' : Gs (P'.map (rows v)) (rows v m') (fun a => ∑ i, (s i : ℝ)*(a i)^2 + K₁' a a) := by
    have h := hP'.map v
    refine ⟨h.1, fun u => (h.2 u).trans ?_⟩
    simp only [← hL, hform, hK₁']
  have hdiff : ∀ i, rows v m i - rows v m' i = ∑ j, v i j * (m j - m' j) := by
    intro i
    simp only [rows, ← Finset.sum_sub_distrib, mul_sub]
  have hsv : ∀ i, s i = 1 ∨ s i = 0 ∧ S (v i) (v i) = 0 := by
    intro i
    have h := hv i i
    simp only [if_true] at h
    simp only [s] at h ⊢
    split_ifs at h ⊢ with h0
    · exact Or.inr ⟨rfl, by simpa using h⟩
    · exact Or.inl rfl
  have hs : ∀ i, s i = 1 ∨ s i = 0 ∧ rows v m i = rows v m' i ∧ K₁ (Pi.single i 1) (Pi.single i 1) = 0 ∧
      K₁' (Pi.single i 1) (Pi.single i 1) = 0 := by
    intro i
    rcases hsv i with h | ⟨h,h0⟩
    · exact Or.inl h
    · refine Or.inr ⟨h, ?_, ?_, ?_⟩
      · have h1 := hm (v i)
        rw [h0, mul_zero, ← hdiff] at h1
        exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h1 (sq_nonneg _)))
      · rw [hK₁, hLs]; exact (hN _ h0).1
      · rw [hK₁', hLs]; exact (hN _ h0).2
  have key := diag_af s K₁ K₁' (fun u v => hKs _ _) (fun u v => hKs' _ _) (fun u => hK0 _) (fun u => hK0' _)
    hQ hQ' hs
  have h1 : af (P.map (rows v)) (P'.map (rows v)) ≤ af P P' := by
    have h := aff_map (P := P.map (rows v)) (Q := P'.map (rows v)) hEm
    rw [hback, hback] at h
    exact ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (aff_le_one P P')) h
  refine le_trans ?_ (key.trans h1)
  rw [Real.exp_le_exp]
  -- sums over the nondegenerate coordinates
  let A : Finset (Fin n) := Finset.univ.filter fun i => s i = 1
  let r := A.card
  let ι : Fin r ≃ A := (A.equivFin).symm
  have hon : ∀ i j : Fin r, S (v (ι i)) (v (ι j)) = if i = j then 1 else 0 := by
    intro i j
    rw [hv]
    have h1 : s (ι i) = 1 := (Finset.mem_filter.1 (ι i).2).2
    by_cases h : i = j
    · subst h; simp [h1]
    · rw [if_neg h, if_neg]
      intro h'
      exact h (ι.injective (Subtype.ext h'))
  have hsum : ∀ f : Fin n → ℝ, (∀ i, s i = 0 → f i = 0) → ∑ i, f i = ∑ i : Fin r, f (ι i) := by
    intro f hf
    rw [Equiv.sum_comp ι (fun i : A => f i), Finset.sum_coe_sort A f]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => hf i ?_
    rcases hsv i with h | h
    · exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ i,h⟩) hi
    · exact h.1
  have hzero : ∀ i, s i = 0 → rows v m i - rows v m' i = 0 ∧ K (v i) (v i) = 0 ∧ K' (v i) (v i) = 0 := by
    intro i h
    rcases hs i with h' | ⟨-,h1,h2,h3⟩
    · rw [h] at h'; exact absurd h' zero_ne_one
    · rw [hK₁, hLs] at h2
      rw [hK₁', hLs] at h3
      exact ⟨sub_eq_zero.2 h1,h2,h3⟩
  simp only [hK₁, hK₁', hLs, Finset.sum_add_distrib]
  rw [hsum _ fun i h => (hzero i h).2.1, hsum _ fun i h => (hzero i h).2.2,
    hsum (fun i => (rows v m i - rows v m' i)^2) fun i h => by simp only [(hzero i h).1]; simp]
  have b1 := hτ r (fun i => v (ι i)) hon
  have b2 := hτ' r (fun i => v (ι i)) hon
  have b3 : ∑ i : Fin r, (rows v m (ι i) - rows v m' (ι i))^2 ≤ d := by
    let x : Fin r → ℝ := fun i => rows v m (ι i) - rows v m' (ι i)
    let u : Fin n → ℝ := ∑ i : Fin r, x i • v (ι i)
    have hSu : S u u = ∑ i, (x i)^2 := by
      simp only [u, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, hon]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp
      ring
    have hmu : ∑ j, u j * (m j - m' j) = ∑ i, (x i)^2 := by
      simp only [u, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [mul_assoc]
      rw [← Finset.mul_sum, ← hdiff]
      ring
    have h := hm u
    rw [hSu, hmu] at h
    change ∑ i, (x i)^2 ≤ d
    have h0 : 0 ≤ ∑ i, (x i)^2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    by_contra hlt
    push Not at hlt
    nlinarith
  linarith

end IGBlueprint.Lib.N11_1FinAff
