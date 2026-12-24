import IGBlueprint.Lib.N72_3FinNulGen
import QuantumZipper.Proofs.RS.BasePointHit

/-!
# Node 72.3, `NullStep`: the estimate for one pair of curves

`nuU`: the state of the two curves driven by a Brownian motion, tamed at `ε`. `Stay`: the state keeps away from the ends up to the time `T`, by `ε`,
and by `η` at the time `T`. `nu_est`: the mean of the derivative of the flow on `Stay` is at most the weight at the start, up to a factor which depends on
`η` only.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory QuantumZipper QuantumZipper.RS
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_3Fin

open IGBlueprint.Lib.GapPath

variable {ε κ : ℝ}

/-- The gap of a curve with the noise `w`, tamed at `ε`. -/
def Ys (ε x : ℝ) (w : ℝ → ℝ) : ℝ → ℝ := pathSol (gDrift 1 0 ε) x w

/-- The logarithm of the derivative of the flow. -/
def Dl (ε x : ℝ) (w : ℝ → ℝ) (t : ℝ) : ℝ := ∫ r in (0 : ℝ)..t, -(1 + gDrift 1 0 ε (Ys ε x w r) ^ 2) / 2

theorem adm1 (hε : 0 < ε) (hεπ : ε < π) : Admissible (gDrift 1 0 ε) := admissible_gDrift zero_le_one hε hεπ

theorem Ys_cont (hε : 0 < ε) (hεπ : ε < π) (x : ℝ) {w : ℝ → ℝ} (hw : Continuous w) : ContinuousOn (Ys ε x w) (Ici 0) :=
  continuousOn_pathSol_Ici (adm1 hε hεπ) hw

/-- The state of the two curves. -/
def nuU (ε x M : ℝ) (w w' : ℝ → ℝ) (t : ℝ) : ℝ × ℝ × ℝ := (Ys ε x w t, Ys ε M w' t, Dl ε x w t)

theorem Dl_nonpos (x : ℝ) (w : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) : Dl ε x w t ≤ 0 := by
  unfold Dl
  rw [← neg_nonneg, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_nonneg ht fun r _ => ?_
  have := sq_nonneg (gDrift 1 0 ε (Ys ε x w r))
  linarith

/-! ### The tamed drift -/

theorem lip_nuB (hε : 0 < ε) (hεπ : ε < π) : ∃ L, LipschitzWith L (nuB ε) := by
  obtain ⟨⟨K, hK⟩, M, hM⟩ := adm1 hε hεπ
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have h1 : LipschitzWith K fun v : ℝ × ℝ × ℝ => gDrift 1 0 ε v.1 := by
    have := hK.comp (LipschitzWith.prod_fst (α := ℝ) (β := ℝ × ℝ)); rwa [mul_one] at this
  have h2 : LipschitzWith K fun v : ℝ × ℝ × ℝ => gDrift 1 0 ε v.2.1 := by
    have := hK.comp ((LipschitzWith.prod_fst (α := ℝ) (β := ℝ)).comp (LipschitzWith.prod_snd (α := ℝ) (β := ℝ × ℝ)))
    rwa [mul_one, mul_one] at this
  have h3 : LipschitzWith (M.toNNReal * K) fun v : ℝ × ℝ × ℝ => -(1 + gDrift 1 0 ε v.1 ^ 2) / 2 := by
    refine LipschitzWith.of_dist_le_mul fun v u => ?_
    have h4 := h1.dist_le_mul v u
    have h5 := abs_le.1 (hM v.1)
    have h6 := abs_le.1 (hM u.1)
    rw [Real.dist_eq] at h4 ⊢
    rw [show -(1 + gDrift 1 0 ε v.1 ^ 2) / 2 - -(1 + gDrift 1 0 ε u.1 ^ 2) / 2 =
      -((gDrift 1 0 ε v.1 + gDrift 1 0 ε u.1) / 2) * (gDrift 1 0 ε v.1 - gDrift 1 0 ε u.1) by ring, abs_mul, abs_neg]
    push_cast
    rw [Real.coe_toNNReal _ hM0, mul_assoc]
    exact mul_le_mul (abs_le.2 ⟨by linarith, by linarith⟩) h4 (abs_nonneg _) hM0
  exact ⟨_, h1.prodMk (h2.prodMk h3)⟩

theorem bdd_nuB (hε : 0 < ε) (hεπ : ε < π) : ∃ M, ∀ v, ‖nuB ε v‖ ≤ M := by
  obtain ⟨-, M, hM⟩ := adm1 hε hεπ
  refine ⟨M + (1 + M ^ 2) / 2, fun v => ?_⟩
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have h2 : gDrift 1 0 ε v.1 ^ 2 ≤ M ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hM _) 2
  have h3 := sq_nonneg (gDrift 1 0 ε v.1)
  have h4 := sq_nonneg M
  refine norm_prod_le_iff.2 ⟨?_, norm_prod_le_iff.2 ⟨?_, ?_⟩⟩
  · exact (hM _).trans (by linarith)
  · exact (hM _).trans (by linarith)
  · show |-(1 + gDrift 1 0 ε v.1 ^ 2) / 2| ≤ _
    exact abs_le.2 ⟨by linarith, by linarith⟩

theorem int_pair {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {f : ℝ → ℝ} {g : ℝ → F} (hf : Continuous f) (hg : Continuous g)
    (t : ℝ) : ∫ r in (0 : ℝ)..t, (f r, g r) = (∫ r in (0 : ℝ)..t, f r, ∫ r in (0 : ℝ)..t, g r) := by
  have h := (hf.prodMk hg).intervalIntegrable (μ := volume) 0 t
  exact Prod.ext ((ContinuousLinearMap.fst ℝ ℝ F).intervalIntegral_comp_comm h).symm ((ContinuousLinearMap.snd ℝ ℝ F).intervalIntegral_comp_comm h).symm

/-- **The equation of the state.** -/
theorem nuU_eq (hε : 0 < ε) (hεπ : ε < π) (x M : ℝ) {β : ℝ≥0 → ℝ} (hβ : Continuous β) (t : ℝ≥0) :
    nuU ε x M (fun r => -Real.sqrt κ * β r.toNNReal) (fun r => Real.sqrt κ * β r.toNNReal) t = (x, M, 0) +
      (∫ r in (0 : ℝ)..t, nuB ε (nuU ε x M (fun r => -Real.sqrt κ * β r.toNNReal) (fun r => Real.sqrt κ * β r.toNNReal) (r.toNNReal : ℝ))) +
      β t • nuE κ := by
  set w : ℝ → ℝ := fun r => -Real.sqrt κ * β r.toNNReal
  set w' : ℝ → ℝ := fun r => Real.sqrt κ * β r.toNNReal
  have hβ' : Continuous fun r : ℝ => β r.toNNReal := hβ.comp continuous_real_toNNReal
  have hw : Continuous w := continuous_const.mul hβ'
  have hw' : Continuous w' := continuous_const.mul hβ'
  have had := adm1 hε hεπ
  have hgc : Continuous (gDrift 1 0 ε) := continuous_gDrift zero_le_one hε hεπ
  have hto : Continuous fun r : ℝ => (r.toNNReal : ℝ) := NNReal.continuous_coe.comp continuous_real_toNNReal
  have h1 : Continuous fun r : ℝ => gDrift 1 0 ε (Ys ε x w (r.toNNReal : ℝ)) :=
    hgc.comp ((Ys_cont hε hεπ x hw).comp_continuous hto fun r => NNReal.coe_nonneg _)
  have h2 : Continuous fun r : ℝ => gDrift 1 0 ε (Ys ε M w' (r.toNNReal : ℝ)) :=
    hgc.comp ((Ys_cont hε hεπ M hw').comp_continuous hto fun r => NNReal.coe_nonneg _)
  have h3 : Continuous fun r : ℝ => -(1 + gDrift 1 0 ε (Ys ε x w (r.toNNReal : ℝ)) ^ 2) / 2 := by fun_prop
  have hint : (∫ r in (0 : ℝ)..t, nuB ε (nuU ε x M w w' (r.toNNReal : ℝ))) = (∫ r in (0 : ℝ)..t, gDrift 1 0 ε (Ys ε x w (r.toNNReal : ℝ)),
      ∫ r in (0 : ℝ)..t, gDrift 1 0 ε (Ys ε M w' (r.toNNReal : ℝ)), ∫ r in (0 : ℝ)..t, -(1 + gDrift 1 0 ε (Ys ε x w (r.toNNReal : ℝ)) ^ 2) / 2) := by
    have e1 : Continuous fun r : ℝ => (gDrift 1 0 ε (Ys ε M w' (r.toNNReal : ℝ)), -(1 + gDrift 1 0 ε (Ys ε x w (r.toNNReal : ℝ)) ^ 2) / 2) := h2.prodMk h3
    exact (int_pair h1 e1 _).trans (congrArg _ (int_pair h2 h3 _))
  have hc : ∀ f : ℝ → ℝ, ∫ r in (0 : ℝ)..t, f (r.toNNReal : ℝ) = ∫ r in (0 : ℝ)..t, f r := fun f =>
    intervalIntegral.integral_congr fun r hr => by
      rw [uIcc_of_le t.coe_nonneg] at hr
      simp only [Real.coe_toNNReal r hr.1]
  rw [hint, hc fun r => gDrift 1 0 ε (Ys ε x w r), hc fun r => gDrift 1 0 ε (Ys ε M w' r), hc fun r => -(1 + gDrift 1 0 ε (Ys ε x w r) ^ 2) / 2]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · show pathSol (gDrift 1 0 ε) x w t = _
    rw [pathSol_eq had hw t.coe_nonneg]
    simp only [Prod.fst_add, Prod.smul_fst, nuE, smul_eq_mul, w, Real.toNNReal_coe]
    simp only [Ys]; ring
  · show pathSol (gDrift 1 0 ε) M w' t = _
    rw [pathSol_eq had hw' t.coe_nonneg]
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, nuE, smul_eq_mul, w', Real.toNNReal_coe]
    simp only [Ys]; ring
  · simp only [Prod.snd_add, Prod.smul_snd, nuE, smul_zero, add_zero, zero_add]
    rfl

/-! ### The region -/

/-- The region. -/
def nuK (ε : ℝ) : Set (ℝ × ℝ × ℝ) := {v | ε ≤ v.1 ∧ ε ≤ v.2.1 ∧ v.1 + v.2.1 ≤ 2 * π - ε ∧ v.2.2 ≤ 0}

/-- The exit set. -/
def nuC (ε : ℝ) : Set (ℝ × ℝ × ℝ) := {v | v.1 ≤ ε ∨ v.2.1 ≤ ε ∨ 2 * π - ε ≤ v.1 + v.2.1}

theorem closed_nuK (ε : ℝ) : IsClosed (nuK ε) := by
  have c1 : Continuous fun v : ℝ × ℝ × ℝ => v.1 := continuous_fst
  have c2 : Continuous fun v : ℝ × ℝ × ℝ => v.2.1 := continuous_fst.comp continuous_snd
  have c3 : Continuous fun v : ℝ × ℝ × ℝ => v.2.2 := continuous_snd.comp continuous_snd
  exact (isClosed_le continuous_const c1).inter ((isClosed_le continuous_const c2).inter
    ((isClosed_le (c1.add c2) continuous_const).inter (isClosed_le c3 continuous_const)))

theorem closed_nuC (ε : ℝ) : IsClosed (nuC ε) := by
  have c1 : Continuous fun v : ℝ × ℝ × ℝ => v.1 := continuous_fst
  have c2 : Continuous fun v : ℝ × ℝ × ℝ => v.2.1 := continuous_fst.comp continuous_snd
  exact (isClosed_le c1 continuous_const).union ((isClosed_le c2 continuous_const).union (isClosed_le continuous_const (c1.add c2)))

theorem nuK_sub (hε : 0 < ε) : nuK ε ⊆ nuO := fun _ hv => ⟨hε.trans_le hv.1, hε.trans_le hv.2.1, by linarith [hv.2.2.1]⟩

theorem nα_pos (hκ : 4 < κ) : 0 < nα κ := by
  unfold nα; rw [sub_pos, div_lt_one (by linarith)]; exact hκ

theorem nγ_pos (hκ : 4 < κ) : 0 < nγ κ := by unfold nγ; linarith

theorem log_sin_nonpos (x : ℝ) (h : 0 < Real.sin x) : Real.log (Real.sin x) ≤ 0 := Real.log_nonpos h.le (Real.sin_le_one x)

theorem nuF_le_one (hκ : 4 < κ) {v : ℝ × ℝ × ℝ} (hv : v ∈ nuO) (hl : v.2.2 ≤ 0) : nuF κ v ≤ 1 := by
  obtain ⟨s1, s2, s3⟩ := nuO_sin hv
  refine Real.exp_le_one_iff.2 ?_
  unfold nuL
  have h2 := mul_nonpos_of_nonneg_of_nonpos (nα_pos hκ).le (log_sin_nonpos _ s2)
  have h3 := mul_nonpos_of_nonneg_of_nonpos (nγ_pos hκ).le (log_sin_nonpos _ s3)
  linarith [log_sin_nonpos _ s1]

/-- The lower bound of the weight, with the derivative taken out, at the distance `η` of the ends. -/
def nuc (κ η : ℝ) : ℝ := Real.exp ((1 + nα κ + nγ κ) * Real.log (Real.sin (η / 2)))

theorem sin_low {η x : ℝ} (hη : 0 < η) (hηπ : η ≤ π) (hx : x ∈ Icc η (2 * π - η)) : Real.sin (η / 2) ≤ Real.sin (x / 2) := by
  rcases le_total x π with h | h
  · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith) (by linarith [hx.1])
  · rw [← Real.sin_pi_sub (x / 2)]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith) (by linarith [hx.2])

theorem nuF_low (hκ : 4 < κ) {η : ℝ} (hη : 0 < η) (hηπ : η ≤ π) {v : ℝ × ℝ × ℝ} (h1 : η ≤ v.1) (h2 : η ≤ v.2.1) (h3 : v.1 + v.2.1 ≤ 2 * π - η) :
    nuc κ η * Real.exp v.2.2 ≤ nuF κ v := by
  unfold nuc nuF
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have s0 : 0 < Real.sin (η / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have k1 := Real.log_le_log s0 (sin_low hη hηπ ⟨h1, by linarith⟩)
  have k2 := Real.log_le_log s0 (sin_low hη hηπ ⟨h2, by linarith⟩)
  have k3 := Real.log_le_log s0 (sin_low hη hηπ (x := v.1 + v.2.1) ⟨by linarith, h3⟩)
  have k4 := mul_le_mul_of_nonneg_left k2 (nα_pos hκ).le
  have k5 := mul_le_mul_of_nonneg_left k3 (nγ_pos hκ).le
  unfold nuL
  linarith

end IGBlueprint.Lib.N72_3Fin
