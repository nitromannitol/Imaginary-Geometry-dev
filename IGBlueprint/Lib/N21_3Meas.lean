import IGBlueprint.Lib.N21_3Rec
import IGBlueprint.Lib.OneStrong

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal Real

/-! # Node 21.3: the separator as a measurable function of the unmarked record

The unmarked record `e.unmarked t` keeps the driver only as `cis U`. Its increments are read off by
summing principal arguments along finer and finer partitions (`liftInc`); for a continuous `U` the
sum is eventually exact. Decoding from dyadic values (`OneStrong.decP`) gives a driver path that is
continuous for every record. The regularized solutions of `N21_3Rec` driven by it are measurable
(Picard iteration, `QuantumZipper.Dynkin.measurable_of_integralEq`), hence so is the recovered
separator `xRec`, and `markMap t (e.unmarked t) = e.past t` whenever `U` is continuous and `X` is
passive from every cut (`markMap_unmarked`). -/

namespace IGBlueprint.Lib.N21_3

open IGBlueprint IGBlueprint.Lib.GapPath IGBlueprint.Lib.OneStrong

/-! ### Lifting the circle driver -/

/-- Sum of principal arguments of the ratios along the partition of `[c, c+r]` in `k+1` steps. -/
def liftSum (z : ℝ → ℂ) (c r : ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1),
    Complex.arg (z (c + (j + 1) * r / (k + 1)) / z (c + j * r / (k + 1)))

/-- The lifted increment of a circle path on `[c, c+r]`. -/
def liftInc (z : ℝ → ℂ) (c r : ℝ) : ℝ := limsup (fun k => liftSum z c r k) atTop

theorem arg_cis_of_mem {θ : ℝ} (h : θ ∈ Ioo (-π) π) : Complex.arg (cis θ) = θ := by
  unfold cis
  rw [Complex.exp_mul_I]
  exact Complex.arg_cos_add_sin_mul_I ⟨h.1, h.2.le⟩

theorem cis_div (a b : ℝ) : cis a / cis b = cis (a - b) := by
  unfold cis
  rw [← Complex.exp_sub]; congr 1; push_cast; ring

theorem liftInc_eq {V : ℝ → ℝ} (hV : Continuous V) (c : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    liftInc (fun s => cis (V s)) c r = V (c + r) - V c := by
  have huc := (isCompact_Icc (a := c) (b := c + r)).uniformContinuousOn_of_continuous
    hV.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, hδV⟩ := huc π Real.pi_pos
  have hev : ∀ᶠ k : ℕ in atTop, r / (k + 1) < δ := by
    have h : Tendsto (fun k : ℕ => r / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).const_div_atTop r
    exact h.eventually (gt_mem_nhds hδ)
  unfold liftInc
  refine (tendsto_const_nhds.congr' ?_).limsup_eq
  filter_upwards [hev] with k hk
  have hk1 : (0 : ℝ) < k + 1 := by positivity
  set p : ℕ → ℝ := fun j => c + j * r / (k + 1) with hp
  have hpm : ∀ j ≤ k + 1, p j ∈ Icc c (c + r) := by
    intro j hj
    have hj' : (j : ℝ) ≤ k + 1 := by exact_mod_cast hj
    have a0 : 0 ≤ (j : ℝ) * r / (k + 1) := by positivity
    have a1 : (j : ℝ) * r / (k + 1) ≤ r := by
      rw [div_le_iff₀ hk1]; nlinarith
    simp only [hp]
    exact ⟨by linarith, by linarith⟩
  have hterm : ∀ j ∈ Finset.range (k + 1),
      Complex.arg (cis (V (c + (j + 1) * r / (k + 1))) / cis (V (c + j * r / (k + 1)))) =
        V (p (j + 1)) - V (p j) := by
    intro j hj
    rw [Finset.mem_range] at hj
    have hpj := hpm j (by omega)
    have hpj1 := hpm (j + 1) (by omega)
    have hdist : dist (p (j + 1)) (p j) < δ := by
      rw [Real.dist_eq]
      have : p (j + 1) - p j = r / (k + 1) := by simp only [hp]; push_cast; field_simp; ring
      rw [this, abs_of_nonneg (by positivity)]; exact hk
    have h := hδV _ hpj1 _ hpj hdist
    rw [Real.dist_eq, abs_lt] at h
    rw [cis_div]
    have : (c + ((j : ℝ) + 1) * r / (k + 1)) = p (j + 1) := by simp only [hp]; push_cast; ring
    rw [this]
    exact arg_cis_of_mem ⟨h.1, h.2⟩
  unfold liftSum
  rw [Finset.sum_congr rfl hterm, Finset.sum_range_sub (fun j => V (p j))]
  have h1 : p (k + 1) = c + r := by
    simp only [hp]; push_cast; field_simp
  have h0 : p 0 = c := by simp [hp]
  rw [h1, h0]

theorem measurable_liftSum (c r : ℝ) (k : ℕ) :
    Measurable fun y : ℝ → ℂ × ℂ => liftSum (fun s => (y s).1) c r k := by
  unfold liftSum
  refine Finset.measurable_sum _ fun j _ => Complex.measurable_arg.comp ?_
  exact ((measurable_pi_apply _).fst).div ((measurable_pi_apply _).fst)

theorem measurable_liftInc (c r : ℝ) :
    Measurable fun y : ℝ → ℂ × ℂ => liftInc (fun s => (y s).1) c r :=
  Measurable.limsup fun k => measurable_liftSum c r k

/-! ### The driver of the regularized equation -/

/-- The driver from the cut `c`, as a path on `ℝ≥0`, continuous for every record. -/
def drv (y : ℝ → ℂ × ℂ) (c : ℝ) : ℝ≥0 → ℝ :=
  decP fun r : ℝ≥0 => -liftInc (fun s => (y s).1) c r

theorem continuous_drv (y : ℝ → ℂ × ℂ) (c : ℝ) : Continuous (drv y c) := continuous_decP _

theorem measurable_drv (c : ℝ) : Measurable fun y : ℝ → ℂ × ℂ => drv y c :=
  measurable_decP.comp (Measurable.of_eval fun r => (measurable_liftInc c r).neg)

theorem drv_eq {y : ℝ → ℂ × ℂ} {V : ℝ → ℝ} (hV : Continuous V)
    (hy : ∀ s, (y s).1 = cis (V s)) (c : ℝ) (r : ℝ≥0) : drv y c r = -(V (c + r) - V c) := by
  have hz : (fun s => (y s).1) = fun s => cis (V s) := funext hy
  have hg : (fun r : ℝ≥0 => -liftInc (fun s => (y s).1) c r) =
      fun r : ℝ≥0 => -(V (c + r) - V c) := by
    funext r; rw [hz, liftInc_eq hV c r.coe_nonneg]
  unfold drv
  rw [hg, decP_of_continuous]
  exact ((hV.comp (continuous_const.add NNReal.continuous_coe)).sub continuous_const).neg

/-- The drivers of the recovery at time `u`. -/
def wfam (y : ℝ → ℂ × ℂ) (u : ℝ) (n : ℕ) : ℝ → ℝ := fun s => drv y (u - n) s.toNNReal

theorem continuous_wfam (y : ℝ → ℂ × ℂ) (u : ℝ) (n : ℕ) : Continuous (wfam y u n) :=
  (continuous_drv y _).comp continuous_real_toNNReal

/-- The recovered separator. -/
def xRec (y : ℝ → ℂ × ℂ) (u : ℝ) : ℝ := recVal (wfam y u)

/-! ### Measurability -/

theorem measurable_recSeq (u : ℝ) (n k : ℕ) :
    Measurable fun y : ℝ → ℂ × ℂ => recSeq (wfam y u) n k := by
  set B : ℝ≥0 → (ℝ → ℂ × ℂ) → ℝ := fun r y => drv y (u - n) r with hB
  have hBm : ∀ r, Measurable (B r) := fun r => (measurable_pi_apply r).comp (measurable_drv _)
  have hBc : ∀ y, Continuous (B · y) := fun y => continuous_drv y _
  have hε := epsK_pos k
  have hεπ := epsK_lt k
  have hadm := admissible_sDrift (L := 2 * π) (by positivity) hε hεπ
  obtain ⟨K, hK⟩ := hadm.1
  obtain ⟨M, hM⟩ := hadm.2
  set Up : ℝ≥0 → (ℝ → ℂ × ℂ) → ℝ := fun t y =>
    pathSol (sDrift (epsK k) (2 * π)) π (fun s => B s.toNNReal y) t with hUp
  have hw : ∀ y, Continuous fun s : ℝ => B s.toNNReal y :=
    fun y => (hBc y).comp continuous_real_toNNReal
  have hU : ∀ y (t : ℝ≥0), Up t y = π + (∫ r in (0 : ℝ)..t,
      sDrift (epsK k) (2 * π) (Up r.toNNReal y)) + B t y • (1 : ℝ) := by
    intro y t
    simp only [hUp, smul_eq_mul, mul_one]
    rw [pathSol_eq hadm (hw y) t.coe_nonneg, Real.toNNReal_coe]
    have : ∫ s in (0 : ℝ)..t, sDrift (epsK k) (2 * π)
        (pathSol (sDrift (epsK k) (2 * π)) π (fun s => B s.toNNReal y) s) =
        ∫ r in (0 : ℝ)..t, sDrift (epsK k) (2 * π)
          (pathSol (sDrift (epsK k) (2 * π)) π (fun s => B s.toNNReal y) (r.toNNReal : ℝ)) := by
      refine intervalIntegral.integral_congr fun r hr => ?_
      rw [uIcc_of_le t.coe_nonneg] at hr
      simp only [Real.coe_toNNReal _ hr.1]
    rw [this]; ring
  have hUc : ∀ y, Continuous (Up · y) := fun y =>
    (continuousOn_pathSol_Ici hadm (hw y)).comp_continuous NNReal.continuous_coe
      fun t => t.coe_nonneg
  have hmeas := QuantumZipper.Dynkin.measurable_of_integralEq
    (InteractingSLE.Bessel.natFilt hBm) (InteractingSLE.Bessel.natFilt_adapted hBm) hBc
    (b := sDrift (epsK k) (2 * π)) hK (fun x => by rw [Real.norm_eq_abs]; exact hM x) hU hUc
    (n : ℝ≥0)
  have hm := hmeas.mono ((InteractingSLE.Bessel.natFilt hBm).le _) le_rfl
  have heq : (fun y : ℝ → ℂ × ℂ => recSeq (wfam y u) n k) = Up (n : ℝ≥0) := by
    funext y
    simp only [recSeq, hUp, NNReal.coe_natCast]
    rfl
  rw [heq]; exact hm

theorem measurable_xRec (u : ℝ) : Measurable fun y : ℝ → ℂ × ℂ => xRec y u :=
  Measurable.limsup fun n => Measurable.limsup fun k => measurable_recSeq u n k

/-- The mark map at time `t`: driver and trace as recorded, separator recovered. -/
def markMap (t : ℝ) (y : ℝ → ℂ × ℂ) : ℝ → ℂ × ℝ × ℂ :=
  fun s => ((y s).1, xRec y (min s t), (y s).2)

theorem measurable_markMap (t : ℝ) : Measurable (markMap t) := by
  refine Measurable.of_eval fun s => ?_
  exact ((measurable_pi_apply s).fst).prodMk ((measurable_xRec _).prodMk
    (measurable_pi_apply s).snd)

/-- **Recovery of the past from the unmarked record.** -/
theorem markMap_unmarked {e : PlaneRay} (hU : Continuous e.U) (hX : ∀ c, PassiveFrom e.U e.X c)
    (t : ℝ) : markMap t (e.unmarked t) = e.past t := by
  funext s
  set u := min s t with hu
  have hut : u ≤ t := min_le_right _ _
  set V : ℝ → ℝ := fun s => e.U (min s t) with hVdef
  have hV : Continuous V := hU.comp (continuous_id.min continuous_const)
  have hy : ∀ s, (e.unmarked t s).1 = cis (V s) := fun s => rfl
  have hrec : xRec (e.unmarked t) u = e.X u := by
    refine recover_eq hX u (continuous_wfam _ u) fun n r hr => ?_
    simp only [wfam]
    rw [drv_eq hV hy, Real.coe_toNNReal _ hr.1]
    simp only [hVdef]
    have h1 : u - n + r ≤ t := by linarith [hr.2]
    have h2 : u - n ≤ t := by linarith [hr.1]
    rw [min_eq_left h1, min_eq_left h2]
  simp only [markMap, PlaneRay.past, PlaneRay.unmarked]
  rw [← hu, hrec]

end IGBlueprint.Lib.N21_3
