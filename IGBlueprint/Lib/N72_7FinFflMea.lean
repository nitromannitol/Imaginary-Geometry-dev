import IGBlueprint.Lib.N72_7FinFflRea
import IGBlueprint.Lib.N1_1Runs
import IGBlueprint.Lib.N9_3FinStages

/-!
# Node 72.7, `FlowStep`: the new numbers are read measurably from the piece of the strand

`e'` is the image of `e` and `κ' = κ e'² / (e² D)` with `D` the right derivative at `e` of the forward map on the line (`Tre.lim`).
`Fq` computes both from `e`, `κ` and the stopped strand (`Tre.Fq_eq`); it is measurable (`measurable_Fq`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_7Fin.Fot.Tu.Ffl

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin IGBlueprint.Lib.N7_3Fin IGBlueprint.Lib.N6_4Fin
open IGBlueprint.Lib.N1_1 (wR)
open IGBlueprint.Lib.StageLaw (reg reg_eq continuous_reg)
open InteractingSLE.MartChar.RealFlow
open QuantumZipper (H Hbar fwdHull fwdMap fwdMapInv)

/-! ### The images of real points, jointly measurable -/

/-- The image of `y` at the lifetime. -/
def gz (a : Stage) (y : ℝ) : ℝ := rightImg (wR (reg a.W)) y a.life.toNNReal

theorem cont_wR (a : Stage) : Continuous (wR (reg a.W)) := (continuous_reg _).comp continuous_real_toNNReal

theorem measurable_gz {Ω : Type} [MeasurableSpace Ω] {X : Ω → Stage} {y : Ω → ℝ} (hX : Measurable X) (hy : Measurable y) : Measurable fun ω => gz (X ω) (y ω) := by
  have hL : Measurable fun ω => (X ω).life.toNNReal := (PathMeasurable.measurable_life.comp hX).ennreal_toNNReal
  refine measurable_of_Iio fun c => ?_
  have e : (fun ω => gz (X ω) (y ω)) ⁻¹' Iio c = ⋃ q : ℚ, {ω | y ω < q} ∩ {ω | rightImg (wR (reg (X ω).W)) q ((X ω).life.toNNReal) < c} := by
    ext ω
    simp only [mem_preimage, mem_Iio, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    exact N9_3Fin.rightImg_iio (cont_wR _) (NNReal.coe_nonneg _)
  rw [e]
  refine MeasurableSet.iUnion fun q => (measurableSet_lt hy measurable_const).inter ?_
  have h1 : Measurable (Function.uncurry fun (t : ℝ≥0) (a : Stage) => rightImg (wR (reg a.W)) q t) :=
    measurable_uncurry_of_continuous_of_measurable (fun a => (continuousOn_rightImg (cont_wR a) _).comp_continuous NNReal.continuous_coe fun t => t.coe_nonneg)
      fun t => N1_1.measurable_rightImg_reg _ t
  exact (h1.comp (hL.prodMk hX)) measurableSet_Iio

theorem measurable_drv : Measurable fun a : Stage => wR (reg a.W) a.life.toNNReal := by
  have h1 : Measurable (Function.uncurry fun (t : ℝ≥0) (a : Stage) => wR (reg a.W) t) :=
    measurable_uncurry_of_continuous_of_measurable (fun a => (cont_wR a).comp NNReal.continuous_coe) fun t => by
      have h2 : ∀ u, Measurable fun a : Stage => reg a.W u := fun u =>
        (measurable_pi_apply u).comp (StageLaw.measurable_reg (X := fun u (a : Stage) => a.W u) fun s => (measurable_pi_apply s).comp N1_1.stage_meas.1)
      exact h2 _
  exact h1.comp (PathMeasurable.measurable_life.ennreal_toNNReal.prodMk measurable_id)

/-- The image of `e`. -/
def ep (e : ℝ) (a : Stage) : ℝ := gz a e - wR (reg a.W) a.life.toNNReal

/-- The difference quotients. -/
def dq (e : ℝ) (a : Stage) (n : ℕ) : ℝ := ((n : ℝ) + 1) * (gz a (e + 1 / ((n : ℝ) + 1)) - gz a e)

/-- **The new numbers.** -/
def Fq (p : (ℝ × ℝ) × Stage) : ℝ × ℝ :=
  if p.2.life = 0 then p.1 else (ep p.1.1 p.2, p.1.2 * ep p.1.1 p.2 ^ 2 / (p.1.1 ^ 2 * limsup (dq p.1.1 p.2) atTop))

theorem measurable_Fq : Measurable Fq := by
  have m1 : Measurable fun p : (ℝ × ℝ) × Stage => p.1.1 := measurable_fst.comp measurable_fst
  have m2 : Measurable fun p : (ℝ × ℝ) × Stage => p.1.2 := measurable_snd.comp measurable_fst
  have m3 : Measurable fun p : (ℝ × ℝ) × Stage => ep p.1.1 p.2 := (measurable_gz measurable_snd m1).sub (measurable_drv.comp measurable_snd)
  have m4 : Measurable fun p : (ℝ × ℝ) × Stage => limsup (dq p.1.1 p.2) atTop :=
    Measurable.limsup fun n => measurable_const.mul ((measurable_gz measurable_snd (m1.add_const _)).sub (measurable_gz measurable_snd m1))
  exact Measurable.ite ((PathMeasurable.measurable_life.comp measurable_snd) (measurableSet_singleton 0)) measurable_fst
    (m3.prodMk ((m2.mul (m3.pow_const 2)).div ((m1.pow_const 2).mul m4)))

/-! ### The formula -/

/-- The images of alive points stay near the points. -/
theorem img_near {W : ℝ → ℝ} {t : ℝ} {A : Set ℂ} {Z : SphereMap} (C : Cut W t A Z) : ∃ K, ∀ x, Al W t x → |img W t x - x| ≤ K := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0:ℝ)) (b := t)).exists_bound_of_continuousOn C.cont.continuousOn
  refine ⟨24 * M + 8 * Real.sqrt t, fun x hx => ?_⟩
  have := Cut.neBot_H x
  obtain ⟨u, hu⟩ := id hx
  have h1 := (InteractingSLE.RealContact.Term.continuousAt_fwdMap_of_alive C.cont C.pos.le hu).tendsto.mono_left (nhdsWithin_le_nhds (s := H))
  have h2 : Tendsto (fun z : ℂ => z) (𝓝[H] (x : ℂ)) (𝓝 (x : ℂ)) := nhdsWithin_le_nhds
  have h3 := le_of_tendsto (h1.sub h2).norm ((C.ev_dom hx).mono fun z hz =>
    InteractingSLE.norm_fwdMap_sub_self_le C.cont C.zero C.pos.le hM hz ⟨C.pos.le, le_rfl⟩)
  rwa [C.img_real hx, ← Complex.ofReal_sub, Complex.norm_real] at h3

variable {v v' : Word} {a a' : Stage} {e κ e' κ' : ℝ} {T T' : ℝ≥0}

theorem Tre.lim (h : Tre v v' a a' e κ T T' e' κ') :
    Tendsto (fun n : ℕ => ((n : ℝ) + 1) * (img (dr a) T (e + 1 / ((n : ℝ) + 1)) - img (dr a) T e)) atTop (𝓝 (κ * e' ^ 2 / (κ' * e ^ 2))) := by
  have he := h.he
  have hκ := h.hκ
  have he' := h.pe'
  have hκ' := h.pk'
  obtain ⟨K, hK⟩ := img_near h.o'.cut
  set x : ℕ → ℝ := fun n => mi e κ (e + 1 / ((n : ℝ) + 1)) with hx
  have hn : ∀ n : ℕ, 0 < (n : ℝ) + 1 := fun n => by positivity
  have hy : ∀ n : ℕ, e < e + 1 / ((n : ℝ) + 1) := fun n => by have := hn n; have : 0 < 1 / ((n : ℝ) + 1) := by positivity
                                                              linarith
  have hal : ∀ n, Al (dr a') T' (x n) := fun n => h.al_mi (h.al (hy n).le) (hy n).ne'
  have e1 : ∀ n : ℕ, e + κ * x n = -(e ^ 2 * ((n : ℝ) + 1)) := fun n => by
    have h1 := (mr_inv he hκ (hy n).ne').2
    show e + κ * (e * (e + 1 / ((n : ℝ) + 1)) / (κ * (e - (e + 1 / ((n : ℝ) + 1))))) = _
    rw [h1]
    have := (hn n).ne'
    field_simp
    ring
  set r : ℕ → ℝ := fun n => img (dr a') T' (x n) with hr
  have e2 : ∀ n : ℕ, (e' + κ' * r n) ≠ 0 ∧ img (dr a) T (e + 1 / ((n : ℝ) + 1)) = mr e' κ' (r n) := fun n => by
    have h0 : e + κ * x n ≠ 0 := by
      rw [e1]; have := hn n; exact neg_ne_zero.2 (by positivity)
    have h1 := h.img_mr (hal n) h0
    rwa [show mr e κ (x n) = e + 1 / ((n : ℝ) + 1) from (mr_inv he hκ (hy n).ne').1] at h1
  have e3 : ∀ n : ℕ, ((n : ℝ) + 1) * (img (dr a) T (e + 1 / ((n : ℝ) + 1)) - img (dr a) T e) = -(e' ^ 2) / ((e' - κ' * e / κ + κ' * (r n - x n)) / ((n : ℝ) + 1) - κ' * e ^ 2 / κ) := fun n => by
    obtain ⟨h1, h2⟩ := e2 n
    have h3 := hn n
    have h4 : (e' - κ' * e / κ + κ' * (r n - x n)) / ((n : ℝ) + 1) - κ' * e ^ 2 / κ = (e' + κ' * r n) / ((n : ℝ) + 1) := by
      have h5 : x n = (-(e ^ 2 * ((n : ℝ) + 1)) - e) / κ := by rw [← e1 n]; field_simp; ring
      rw [h5]; field_simp; ring
    rw [h2, h.ee, h4]
    unfold mr
    field_simp
    ring
  have e4 : Tendsto (fun n : ℕ => (e' - κ' * e / κ + κ' * (r n - x n)) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun n : ℕ => (|e' - κ' * e / κ| + κ' * K) / ((n : ℝ) + 1)) (fun n => ?_) ?_
    · rw [Real.norm_eq_abs, abs_div, abs_of_pos (hn n)]
      refine div_le_div_of_nonneg_right ((abs_add_le _ _).trans ?_) (hn n).le
      rw [abs_mul, abs_of_pos hκ']
      have := mul_le_mul_of_nonneg_left (hK _ (hal n)) hκ'.le
      linarith
    · have h1 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      have h2 := h1.const_mul (|e' - κ' * e / κ| + κ' * K)
      rw [mul_zero] at h2
      refine h2.congr fun n => ?_
      ring
  have e5 := (tendsto_const_nhds (x := -(e' ^ 2))).div (e4.sub_const (κ' * e ^ 2 / κ)) (by rw [zero_sub]; exact neg_ne_zero.2 (by positivity))
  refine (e5.congr fun n => (e3 n).symm).congr' (EventuallyEq.rfl) |>.trans (le_of_eq ?_)
  congr 1
  rw [zero_sub]; field_simp

theorem cut_life (hl : (T : ℝ≥0∞) ≤ a.life) : (cutStage a T).life.toNNReal = T := by rw [cutStage_life hl, ENNReal.toNNReal_coe]

theorem cut_drv (hW : Continuous a.W) {s : ℝ} (hs : s ≤ T) : wR (reg (cutStage a T).W) s = dr a s := by
  have e1 : (cutStage a T).W = a.W ∘ fun t => cutT t T := funext fun t => cutStage_W a T t
  have h1 : Continuous (cutStage a T).W := by rw [e1]; exact hW.comp (continuous_cutT _)
  rw [reg_eq h1]
  show (cutStage a T).W s.toNNReal = a.W s.toNNReal
  rw [cutStage_W, cutT_coe, min_eq_left (Real.toNNReal_le_iff_le_coe.2 hs)]

theorem Tre.Fq_eq (h : Tre v v' a a' e κ T T' e' κ') (hW : Continuous a.W) (hl : (T : ℝ≥0∞) ≤ a.life) : Fq ((e, κ), cutStage a T) = (e', κ') := by
  have he := h.he
  have hκ := h.hκ
  have he' := h.pe'
  have hκ' := h.pk'
  have hT : (0 : ℝ) < T := h.o.drv.pos
  have h1 : ∀ y, gz (cutStage a T) y = rightImg (dr a) y T := fun y => by
    unfold gz
    rw [cut_life hl]
    exact N40_1Fin.rightImg_congr (cont_wR _) h.o.drv.cont hT.le (fun s hs => cut_drv hW hs.2) y
  have h2 : ∀ y, e ≤ y → img (dr a) T y = gz (cutStage a T) y - dr a T := fun y hy => by
    rw [h1, ← h.o.drv.loc_self (s := .right) (by simpa [Side.sign] using he.trans_le hy) (h.al hy)]; rfl
  have h3 : ep e (cutStage a T) = e' := by
    unfold ep
    rw [cut_life hl, cut_drv hW le_rfl, ← h2 e le_rfl, h.ee]
  have h4 : limsup (dq e (cutStage a T)) atTop = κ * e' ^ 2 / (κ' * e ^ 2) := by
    refine (h.lim.congr fun n => ?_).limsup_eq
    unfold dq
    rw [h2 e le_rfl, h2 _ (by have : 0 < 1 / ((n : ℝ) + 1) := by positivity
                              linarith)]
    ring
  have h5 : (cutStage a T).life ≠ 0 := by
    rw [cutStage_life hl]
    exact (ENNReal.coe_pos.2 (NNReal.coe_pos.1 hT)).ne'
  unfold Fq
  rw [ite_eq_right h5]
  refine Prod.ext h3 ?_
  show κ * ep e (cutStage a T) ^ 2 / (e ^ 2 * limsup (dq e (cutStage a T)) atTop) = κ'
  rw [h3, h4]
  field_simp

end IGBlueprint.Lib.N72_7Fin.Fot.Tu.Ffl
