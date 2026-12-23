import IGBlueprint.Lib.N72_7FinKsuGen
import IGBlueprint.Lib.N72_3FinNulEst

/-!
# Node 72.7, `SurvP`: the tamed state of two gaps

`st`: the two gaps with the drift tamed at `ε`, for every continuous noise. The gap `T` solves an equation of its own; its drift is then a part of the
noise of `U`. `st_eq`: the equation of the state. `gaps_st`: two gaps which stay above `ε` are the tamed state.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal Real

namespace IGBlueprint.Lib.N72_7Fin.Ksu

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.GapPath
open IGBlueprint.Lib.N72_7Fin.Ksi (Gaps)

variable {K ε u z : ℝ}

/-- The inverse, tamed at `ε`. -/
def ge (ε x : ℝ) : ℝ := (max ε x)⁻¹

theorem ge_eq {x : ℝ} (h : ε ≤ x) : ge ε x = x⁻¹ := by unfold ge; rw [max_eq_right h]

theorem ge_abs (hε : 0 < ε) (x : ℝ) : |ge ε x| ≤ ε⁻¹ := by
  have h : ε ≤ max ε x := le_max_left _ _
  unfold ge
  rw [abs_of_pos (inv_pos.2 (hε.trans_le h))]
  exact inv_anti₀ hε h

theorem ge_lip (hε : 0 < ε) : LipschitzWith (ε⁻¹ ^ 2).toNNReal (ge ε) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, Real.dist_eq]
  have hx : 0 < max ε x := hε.trans_le (le_max_left _ _)
  have hy : 0 < max ε y := hε.trans_le (le_max_left _ _)
  have e : ge ε x - ge ε y = ge ε x * ge ε y * (max ε y - max ε x) := by unfold ge; field_simp
  rw [e, abs_mul, abs_mul]
  have h1 : |max ε y - max ε x| ≤ |x - y| := by
    rw [abs_sub_comm x y]
    simpa [max_comm] using abs_max_sub_max_le_abs y x ε
  have h2 : |ge ε x| * |ge ε y| ≤ ε⁻¹ ^ 2 := by
    rw [sq]; exact mul_le_mul (ge_abs hε x) (ge_abs hε y) (abs_nonneg _) (by positivity)
  exact mul_le_mul h2 h1 (abs_nonneg _) (by positivity)

theorem lip_mul {E : Type*} [PseudoMetricSpace E] {L : ℝ≥0} {f : E → ℝ} (hf : LipschitzWith L f) (c : ℝ) : LipschitzWith (‖c‖₊ * L) fun x => c * f x := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.dist_eq, ← mul_sub, abs_mul]
  push_cast
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hf.dist_le_mul x y) (abs_nonneg _)

theorem adm (hε : 0 < ε) (c : ℝ) : Admissible fun y => c * ge ε y :=
  ⟨⟨_, lip_mul (ge_lip hε) c⟩, |c| * ε⁻¹, fun y => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (ge_abs hε y) (abs_nonneg _)⟩

/-! ### The state -/

/-- The noise of the gap `T`. -/
def nT (K : ℝ) (β : ℝ≥0 → ℝ) (r : ℝ) : ℝ := -(√K * β r.toNNReal)

/-- The tamed gap `T`. -/
def Te (K ε z : ℝ) (β : ℝ≥0 → ℝ) : ℝ → ℝ := pathSol (fun y => (crit K + 2) * ge ε y) z (nT K β)

/-- The noise of the gap `U`. -/
def nU (K ε z : ℝ) (β : ℝ≥0 → ℝ) (r : ℝ) : ℝ := √K * β r.toNNReal - ∫ s in (0 : ℝ)..r, crit K * ge ε (Te K ε z β (s.toNNReal : ℝ))

/-- The tamed gap `U`. -/
def Ue (K ε u z : ℝ) (β : ℝ≥0 → ℝ) : ℝ → ℝ := pathSol (fun y => 2 * ge ε y) u (nU K ε z β)

/-- The tamed state. -/
def st (K ε u z : ℝ) (β : ℝ≥0 → ℝ) (t : ℝ) : ℝ × ℝ := (Ue K ε u z β t, Te K ε z β t)

/-- The tamed drift. -/
def dr (K ε : ℝ) (v : ℝ × ℝ) : ℝ × ℝ := (2 * ge ε v.1 - crit K * ge ε v.2, (crit K + 2) * ge ε v.2)

theorem lip_dr (hε : 0 < ε) : ∃ L, LipschitzWith L (dr K ε) := by
  have h1 : LipschitzWith _ fun v : ℝ × ℝ => ge ε v.1 := (ge_lip hε).comp LipschitzWith.prod_fst
  have h2 : LipschitzWith _ fun v : ℝ × ℝ => ge ε v.2 := (ge_lip hε).comp LipschitzWith.prod_snd
  exact ⟨_, ((lip_mul h1 2).sub (lip_mul h2 (crit K))).prodMk (lip_mul h2 (crit K + 2))⟩

theorem bdd_dr (hε : 0 < ε) : ∃ M, ∀ v, ‖dr K ε v‖ ≤ M := by
  refine ⟨2 * ε⁻¹ + |crit K| * ε⁻¹ + |crit K + 2| * ε⁻¹, fun v => ?_⟩
  have h : ∀ c x : ℝ, |c * ge ε x| ≤ |c| * ε⁻¹ := fun c x => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (ge_abs hε x) (abs_nonneg _)
  have h1 := h 2 v.1
  have h2 := h (crit K) v.2
  have h3 := h (crit K + 2) v.2
  rw [abs_two] at h1
  have p : ∀ c : ℝ, 0 ≤ |c| * ε⁻¹ := fun c => by positivity
  refine norm_prod_le_iff.2 ⟨?_, ?_⟩
  · exact (abs_sub _ _).trans (by linarith [p (crit K + 2)])
  · exact h3.trans (by linarith [p (crit K), show 0 ≤ 2 * ε⁻¹ by positivity])

section
variable (hε : 0 < ε) {β : ℝ≥0 → ℝ} (hβ : Continuous β)
include hε hβ

omit hε in
theorem nT_cont : Continuous (nT K β) := (continuous_const.mul (hβ.comp continuous_real_toNNReal)).neg

theorem Te_cont : Continuous fun r : ℝ => Te K ε z β (r.toNNReal : ℝ) :=
  (continuousOn_pathSol_Ici (adm hε _) (nT_cont hβ)).comp_continuous (NNReal.continuous_coe.comp continuous_real_toNNReal) fun _ => NNReal.coe_nonneg _

theorem gT_cont (c : ℝ) : Continuous fun r : ℝ => c * ge ε (Te K ε z β (r.toNNReal : ℝ)) :=
  continuous_const.mul ((ge_lip hε).continuous.comp (Te_cont hε hβ))

theorem nU_cont : Continuous (nU K ε z β) :=
  (continuous_const.mul (hβ.comp continuous_real_toNNReal)).sub
    (intervalIntegral.continuous_primitive (fun a b => (gT_cont hε hβ (crit K)).intervalIntegrable a b) 0)

theorem gU_cont : Continuous fun r : ℝ => 2 * ge ε (Ue K ε u z β (r.toNNReal : ℝ)) :=
  continuous_const.mul ((ge_lip hε).continuous.comp
    ((continuousOn_pathSol_Ici (adm hε _) (nU_cont hε hβ)).comp_continuous (NNReal.continuous_coe.comp continuous_real_toNNReal) fun _ => NNReal.coe_nonneg _))

/-- **The equation of the state.** -/
theorem st_eq (t : ℝ≥0) : st K ε u z β t = (u, z) + (∫ r in (0 : ℝ)..t, dr K ε (st K ε u z β (r.toNNReal : ℝ))) + β t • en K := by
  have c1 := gU_cont (K := K) (u := u) (z := z) hε hβ
  have c2 := gT_cont (K := K) (z := z) hε hβ (crit K)
  have c3 := gT_cont (K := K) (z := z) hε hβ (crit K + 2)
  have hc : ∀ f : ℝ → ℝ, ∫ r in (0 : ℝ)..t, f (r.toNNReal : ℝ) = ∫ r in (0 : ℝ)..t, f r := fun f =>
    intervalIntegral.integral_congr fun r hr => by
      rw [uIcc_of_le t.coe_nonneg] at hr
      simp only [Real.coe_toNNReal r hr.1]
  have hint : (∫ r in (0 : ℝ)..t, dr K ε (st K ε u z β (r.toNNReal : ℝ))) =
      ((∫ r in (0 : ℝ)..t, 2 * ge ε (Ue K ε u z β (r.toNNReal : ℝ))) - ∫ r in (0 : ℝ)..t, crit K * ge ε (Te K ε z β (r.toNNReal : ℝ)),
        ∫ r in (0 : ℝ)..t, (crit K + 2) * ge ε (Te K ε z β (r.toNNReal : ℝ))) := by
    refine (N72_3Fin.int_pair (c1.sub c2) c3 _).trans ?_
    rw [← intervalIntegral.integral_sub (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _)]
    rfl
  rw [hint]
  refine Prod.ext ?_ ?_
  · show pathSol _ u (nU K ε z β) t = _
    rw [pathSol_eq (adm hε 2) (nU_cont hε hβ) t.coe_nonneg]
    simp only [Prod.fst_add, Prod.smul_fst, en, smul_eq_mul, nU, Real.toNNReal_coe]
    rw [hc fun r => 2 * ge ε (Ue K ε u z β r)]
    simp only [Ue]; ring
  · show pathSol _ z (nT K β) t = _
    rw [pathSol_eq (adm hε (crit K + 2)) (nT_cont hβ) t.coe_nonneg]
    simp only [Prod.snd_add, Prod.smul_snd, en, smul_eq_mul, nT, Real.toNNReal_coe]
    rw [hc fun r => (crit K + 2) * ge ε (Te K ε z β r)]
    simp only [Te]; ring

/-- **Two gaps which stay above `ε` are the tamed state.** -/
theorem gaps_st {t : ℝ} (ht : 0 ≤ t) {U T : ℝ → ℝ} (h : Gaps K u z β t U T) (hU : ∀ s ∈ Icc 0 t, ε ≤ U s) (hT : ∀ s ∈ Icc 0 t, ε ≤ T s) :
    ∀ s ∈ Icc 0 t, st K ε u z β s = (U s, T s) := by
  have sub : ∀ {s r : ℝ}, s ∈ Icc 0 t → r ∈ uIcc 0 s → r ∈ Icc 0 t := fun hs hr => by
    rw [uIcc_of_le hs.1] at hr; exact ⟨hr.1, hr.2.trans hs.2⟩
  have eT : ∀ s ∈ Icc 0 t, T s = Te K ε z β s := by
    refine eq_pathSol (adm hε _) (nT_cont hβ) ht h.cT fun s hs => ?_
    rw [h.eT s hs, intervalIntegral.integral_congr (g := fun r => (crit K + 2) * ge ε (T r)) fun r hr => ?_]
    · unfold nT; ring
    · simp only [ge_eq (hT r (sub hs hr)), div_eq_mul_inv]
  have eU : ∀ s ∈ Icc 0 t, U s = Ue K ε u z β s := by
    refine eq_pathSol (adm hε _) (nU_cont hε hβ) ht h.cU fun s hs => ?_
    have i1 : IntervalIntegrable (fun r => 2 / U r) volume 0 s :=
      (continuousOn_const.div (h.cU.mono fun r hr => sub hs hr) fun r hr => (h.pos r (sub hs hr)).1.ne').intervalIntegrable
    have i2 : IntervalIntegrable (fun r => crit K / T r) volume 0 s :=
      (continuousOn_const.div (h.cT.mono fun r hr => sub hs hr) fun r hr => (h.pos r (sub hs hr)).2.ne').intervalIntegrable
    have e1 : ∫ r in (0 : ℝ)..s, 2 * ge ε (U r) = ∫ r in (0 : ℝ)..s, 2 / U r := intervalIntegral.integral_congr fun r hr => by
      simp only [ge_eq (hU r (sub hs hr)), div_eq_mul_inv]
    have e2 : ∫ r in (0 : ℝ)..s, crit K * ge ε (Te K ε z β (r.toNNReal : ℝ)) = ∫ r in (0 : ℝ)..s, crit K / T r := intervalIntegral.integral_congr fun r hr => by
      have h1 := sub hs hr
      simp only [Real.coe_toNNReal r h1.1, ← eT r h1, ge_eq (hT r h1), div_eq_mul_inv]
    rw [h.eU s hs, intervalIntegral.integral_sub i1 i2, e1]
    unfold nU
    rw [e2]; ring
  exact fun s hs => Prod.ext (eU s hs).symm (eT s hs).symm

end

end IGBlueprint.Lib.N72_7Fin.Ksu
