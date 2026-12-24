import IGBlueprint.Lib.N78_KmeRun
import IGBlueprint.Lib.N4_5MeanObserve
import InteractingSLE.Spec.Sec4.HistBorel

/-!
# Node 78.1, `FlowMeasStmt`: the mean at one time, explicit and jointly measurable

`expl q w x y v`: the bounded harmonic extension of the heights of `w` with the marks moved to `x` (left) and `y` (right), at `v` in the
half-plane. It gives `Word.mean` (`mean_eq`) and `runMeanAt` (`runMeanAt_eq`). `flow_time`: the flow of a code at a measurable random time before the
swallowing of the point is measurable.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N78_Kme

open IGBlueprint QuantumZipper InteractingSLE

local notation "QH" => QuantumZipper.H

/-! ### The explicit extension -/

/-- The explicit extension. -/
def expl (q : ℝ) (w : Word) (x y : ℕ → ℝ) (v : ℂ) : ℝ :=
  1 / Real.sqrt q * (Real.pi * (1 + ∑ i ∈ Finset.range w.right.length, (w.right.getD i (0, 0)).2) - 2 * Complex.arg v
    - (∑ i ∈ Finset.range w.left.length, (w.left.getD i (0, 0)).2 * Complex.arg (v - ((min 0 (x i) : ℝ) : ℂ)))
    - ∑ i ∈ Finset.range w.right.length, (w.right.getD i (0, 0)).2 * Complex.arg (v - ((max 0 (y i) : ℝ) : ℂ)))

theorem expl_eq (q : ℝ) (w : Word) (x y : ℕ → ℝ) (v : ℂ) : expl q w x y v =
    Ito.meanHarmonic q w.ρL w.ρR (fun i => min 0 (x i)) (fun i => max 0 (y i)) v := by
  have hL : ∀ i : Fin w.left.length, (w.left.getD i (0, 0)).2 = w.ρL i := fun i => by rw [List.getD_eq_getElem _ _ i.2]; rfl
  have hR : ∀ i : Fin w.right.length, (w.right.getD i (0, 0)).2 = w.ρR i := fun i => by rw [List.getD_eq_getElem _ _ i.2]; rfl
  unfold expl Ito.meanHarmonic
  simp only [Finset.sum_range, hL, hR]

/-- Every bounded extension, in particular the chosen one, is the explicit one. -/
theorem ext_eq (q : ℝ) (w : Word) (x y : ℕ → ℝ) {v : ℂ} (hv : v ∈ QH) :
    Classical.epsilon (IsBoundedHarmonicExtension (forceBoundaryData q w.ρL w.ρR (fun i => x i) fun i => y i)
      (forceJumpSet (fun i : Fin w.left.length => x i) fun i : Fin w.right.length => y i)) v = expl q w x y v := by
  rw [expl_eq]
  have h : IsBoundedHarmonicExtension (forceBoundaryData q w.ρL w.ρR (fun i => x i) fun i => y i)
      (forceJumpSet (fun i : Fin w.left.length => x i) fun i : Fin w.right.length => y i)
      (Impl.forceExt q (Ito.weightWord w.ρL w.ρR) (fun i => x i) fun i => y i) :=
    Impl.isBoundedHarmonicExtension_forceExt q (Ito.weightWord w.ρL w.ρR) (fun i => x i) fun i => y i
  exact Sec4.eq_meanHarmonic_of_isBoundedHarmonicExtension q w.ρL w.ρR (Classical.epsilon_spec ⟨_, h⟩) hv

theorem mean_eq (q : ℝ) (w : Word) {z : ℂ} (hz : z ∈ QH) :
    w.mean q z = expl q w (fun i => ((w.atSide .left).getD i (0, 0)).1) (fun i => ((w.atSide .right).getD i (0, 0)).1) z := by
  rw [← ext_eq q w _ _ hz]
  have hL : (fun i : Fin w.left.length => ((w.atSide .left).getD i (0, 0)).1) = w.xL := funext fun i => by
    show (w.left.getD i (0, 0)).1 = (w.left.get i).1
    rw [List.getD_eq_getElem _ _ i.2]; rfl
  have hR : (fun i : Fin w.right.length => ((w.atSide .right).getD i (0, 0)).1) = w.xR := funext fun i => by
    show (w.right.getD i (0, 0)).1 = (w.right.get i).1
    rw [List.getD_eq_getElem _ _ i.2]; rfl
  rw [hL, hR]
  rfl

theorem meas_sum {α : Type*} [MeasurableSpace α] {n : α → ℕ} (hn : Measurable n) {f : ℕ → α → ℝ} (hf : ∀ i, Measurable (f i)) :
    Measurable fun a => ∑ i ∈ Finset.range (n a), f i a := by
  have h : Measurable fun p : α × ℕ => ∑ i ∈ Finset.range p.2, f i p.1 :=
    measurable_from_prod_countable_left fun k =>
      Finset.measurable_sum (Finset.range k) (f := f) fun i _ => hf i
  exact h.comp (measurable_id.prodMk hn)

theorem meas_expl {α : Type*} [MeasurableSpace α] (q : ℝ) {w : α → Word} (hw : Measurable w) {x y : α → ℕ → ℝ} (hx : ∀ i, Measurable fun a => x a i)
    (hy : ∀ i, Measurable fun a => y a i) {v : α → ℂ} (hv : Measurable v) : Measurable fun a => expl q (w a) (x a) (y a) (v a) := by
  have hl : Measurable fun a => (w a).left.length := (meas_len .left).comp hw
  have hr : Measurable fun a => (w a).right.length := (meas_len .right).comp hw
  have hL : ∀ i, Measurable fun a => ((w a).left.getD i (0, 0)).2 := fun i => measurable_snd.comp ((N42_1WordReads.measurable_getD .left i).comp hw)
  have hR : ∀ i, Measurable fun a => ((w a).right.getD i (0, 0)).2 := fun i => measurable_snd.comp ((N42_1WordReads.measurable_getD .right i).comp hw)
  have hA := Complex.measurable_arg
  have h1 := meas_sum hr hR
  have h2 := meas_sum hl (f := fun i a => ((w a).left.getD i (0, 0)).2 * Complex.arg (v a - ((min 0 (x a i) : ℝ) : ℂ)))
    fun i => (hL i).mul (hA.comp (hv.sub (Complex.measurable_ofReal.comp (measurable_const.min (hx i)))))
  have h3 := meas_sum hr (f := fun i a => ((w a).right.getD i (0, 0)).2 * Complex.arg (v a - ((max 0 (y a i) : ℝ) : ℂ)))
    fun i => (hR i).mul (hA.comp (hv.sub (Complex.measurable_ofReal.comp (measurable_const.max (hy i)))))
  have h4 : Measurable fun a => Complex.arg (v a) := hA.comp hv
  unfold expl
  exact measurable_const.mul ((((measurable_const.mul (measurable_const.add h1)).sub (measurable_const.mul h4)).sub h2).sub h3)

/-! ### The flow of a code -/

/-- The driver of a code. -/
def drv (c : Cod) (s : ℝ) : ℝ := (dcd c).W s.toNNReal

theorem drv_cont (c : Cod) : Continuous (drv c) := (cont_W c).comp continuous_real_toNNReal

def Wt (t : ℝ≥0) (c : Cod) : ℝ := (dcd c).W t

theorem drv_eq (c : Cod) : drive 1 Wt c = drv c := by
  funext s; simp only [drive, Real.sqrt_one, one_mul, Wt, drv]

def alive (t : ℝ≥0) : Set (ℂ × Cod) := {p | p.1 ∈ QH \ fwdHull (drv p.2) t}

theorem alive_meas (t : ℝ≥0) : MeasurableSet (alive t) := by
  have h := Thm11Asm.MeasTamed.measurableSet_dom_prod_at (B := Wt) meas_W cont_W 1 t.coe_nonneg
  simp only [drv_eq] at h
  exact h

/-- The map and the argument of its derivative at the time `t`, `0` for a swallowed point. -/
def flo (t : ℝ≥0) (p : ℂ × Cod) : ℂ × ℝ :=
  (alive t).indicator (fun p => (fwdMap (drv p.2) t p.1, (logDerivFwd (drv p.2) t p.1).im)) p

theorem flo_meas (t : ℝ≥0) : Measurable (flo t) := by
  let F (n : ℕ) : ℂ × Cod → ℂ × ℝ := (alive t).indicator fun p =>
    (tamedZ (drv p.2) (1 / ((n : ℝ) + 1)) p.1 t, tamedA (drv p.2) (1 / ((n : ℝ) + 1)) p.1 t)
  refine measurable_of_tendsto_metrizable (f := F) (fun n => ?_) ?_
  · obtain ⟨hZ, hA⟩ := QuantumZipper.measurable_tamed_drive 1 (c := 1 / ((n : ℝ) + 1)) (by positivity) Wt cont_W t.coe_nonneg (fun r _ => meas_W r)
    simp only [drv_eq] at hZ hA
    exact (hZ.prodMk hA).indicator (alive_meas t)
  · rw [tendsto_pi_nhds]
    intro p
    by_cases hp : p ∈ alive t
    · simp only [F, flo, indicator_of_mem hp]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Thm11Asm.MeasTamed.eventually_tamed_eq_at (drv_cont p.2) hp.1 t.coe_nonneg hp.2] with n hn
      rw [hn.1, hn.2]
    · simp only [F, flo, indicator_of_notMem hp]
      exact tendsto_const_nhds

theorem flo_cont {t : ℝ≥0} {p : ℂ × Cod} (h : p ∈ alive t) :
    ContinuousOn (fun s : ℝ => fwdMap (drv p.2) s p.1) (Icc 0 t) ∧ ContinuousOn (fun s : ℝ => logDerivFwd (drv p.2) s p.1) (Icc 0 t) := by
  have hs := Ito.exists_isForwardSol_of_mem t.coe_nonneg h
  exact ⟨Ito.continuousOn_fwdMap_of_continuousOn t.coe_nonneg (drv_cont _).continuousOn h.1 hs,
    Ito.continuousOn_logDerivFwd_of_continuousOn t.coe_nonneg (drv_cont _).continuousOn h.1 hs⟩

theorem alive_le {s t : ℝ≥0} (hs : s ≤ t) {p : ℂ × Cod} (h : p ∈ alive t) : p ∈ alive s :=
  Ito.mem_diff_fwdHull_of_le h (NNReal.coe_le_coe.2 hs)

/-- The dyadic time `m / 2^n`. -/
@[irreducible] def dyn (n m : ℕ) : ℝ≥0 := InteractingSLE.LawUnique.dyadicTime (n, m)

/-- The number of dyadic steps before `t`. -/
@[irreducible] def idx (n : ℕ) (t : ℝ≥0) : ℕ := ⌊(2 : ℝ≥0) ^ n * t⌋₊

theorem idx_meas (n : ℕ) : Measurable (idx n) := by
  unfold idx; exact Nat.measurable_floor.comp (measurable_const.mul measurable_id)

theorem dyn_idx (n : ℕ) (t : ℝ≥0) : dyn n (idx n t) = InteractingSLE.LawUnique.dyadicTime (InteractingSLE.LawUnique.lowerDyadic t n) := by
  unfold dyn idx; rfl

theorem dyn_le (n : ℕ) (t : ℝ≥0) : dyn n (idx n t) ≤ t := by
  rw [dyn_idx]; exact InteractingSLE.LawUnique.dyadicTime_lowerDyadic_le t n

theorem dyn_tendsto (t : ℝ≥0) : Tendsto (fun n => dyn n (idx n t)) atTop (𝓝 t) := by
  simp only [dyn_idx]; exact InteractingSLE.LawUnique.tendsto_dyadicTime_lowerDyadic t

/-- The flow at a measurable random time. -/
def floAt {α : Type*} (p : α → ℂ × Cod) (τ : α → ℝ≥0) (a : α) : ℂ × ℝ := limUnder atTop fun n => flo (dyn n (idx n (τ a))) (p a)

theorem flo_joint (n : ℕ) : Measurable fun x : (ℂ × Cod) × ℕ => flo (dyn n x.2) x.1 :=
  measurable_from_prod_countable_left (f := fun x : (ℂ × Cod) × ℕ => flo (dyn n x.2) x.1) fun k => flo_meas (dyn n k)

theorem floAt_meas {α : Type*} [MeasurableSpace α] {p : α → ℂ × Cod} (hp : Measurable p) {τ : α → ℝ≥0} (hτ : Measurable τ) : Measurable (floAt p τ) := by
  have h : ∀ n, Measurable fun a => flo (dyn n (idx n (τ a))) (p a) := fun n =>
    (flo_joint n).comp (g := fun x : (ℂ × Cod) × ℕ => flo (dyn n x.2) x.1) (f := fun a => (p a, idx n (τ a))) (hp.prodMk ((idx_meas n).comp hτ))
  exact (StronglyMeasurable.limUnder fun n => (h n).stronglyMeasurable).measurable

theorem floAt_eq {α : Type*} {p : α → ℂ × Cod} {τ : α → ℝ≥0} {a : α} (h : p a ∈ alive (τ a)) :
    floAt p τ a = (fwdMap (drv (p a).2) (τ a) (p a).1, (logDerivFwd (drv (p a).2) (τ a) (p a).1).im) := by
  refine Tendsto.limUnder_eq ?_
  obtain ⟨h1, h2⟩ := flo_cont h
  have hle := fun n => dyn_le n (τ a)
  have ht : Tendsto (fun n => ((dyn n (idx n (τ a)) : ℝ≥0) : ℝ)) atTop (𝓝[Icc 0 ((τ a : ℝ≥0) : ℝ)] ((τ a : ℝ≥0) : ℝ)) :=
    tendsto_nhdsWithin_iff.2 ⟨(NNReal.continuous_coe.tendsto _).comp (dyn_tendsto (τ a)),
      Eventually.of_forall fun n => ⟨NNReal.coe_nonneg _, NNReal.coe_le_coe.2 (hle n)⟩⟩
  have hm : ((τ a : ℝ≥0) : ℝ) ∈ Icc (0 : ℝ) ((τ a : ℝ≥0) : ℝ) := ⟨NNReal.coe_nonneg _, le_rfl⟩
  have h3 := ((h1 _ hm).tendsto.comp ht).prodMk_nhds ((Complex.continuous_im.tendsto _).comp ((h2 _ hm).tendsto.comp ht))
  refine h3.congr fun n => ?_
  unfold flo
  rw [indicator_of_mem (alive_le (hle n) h)]
  rfl

/-! ### The mean at one time -/

theorem runMeanAt_eq (q : ℝ) (w : Word) (c : Cod) {t : ℝ≥0} {z : ℂ} (h : (z, c) ∈ alive t) : E3.runMeanAt q w (dcd c) t z =
    expl q w (fun i => (dcd c).V .left i t - (dcd c).W t) (fun i => (dcd c).V .right i t - (dcd c).W t) (fwdMap (drv c) t z) -
      chiC q * (logDerivFwd (drv c) t z).im := by
  have hv : fwdMap (drv c) t z ∈ QH := Ito.im_fwdMap_pos (drv_cont c) t.coe_nonneg h ⟨t.coe_nonneg, le_rfl⟩
  rw [← ext_eq q w _ _ hv]
  rfl

/-- The mean is continuous in time while the point is alive. -/
theorem runMeanAt_cont (q : ℝ) (w : Word) (c : Cod) {t : ℝ≥0} {z : ℂ} (h : (z, c) ∈ alive t) :
    ContinuousOn (fun s => E3.runMeanAt q w (dcd c) s z) (Iic t) := by
  obtain ⟨h1, h2⟩ := flo_cont h
  have hm : MapsTo (fun s : ℝ≥0 => (s : ℝ)) (Iic t) (Icc 0 (t : ℝ)) := fun s hs => ⟨s.coe_nonneg, NNReal.coe_le_coe.2 hs⟩
  have h3 := h1.comp NNReal.continuous_coe.continuousOn hm
  have h4 := h2.comp NNReal.continuous_coe.continuousOn hm
  have hL : Continuous fun s : ℝ≥0 => fun i : Fin w.left.length => min 0 ((dcd c).V .left i s - (dcd c).W s) :=
    continuous_pi fun i => continuous_const.min ((cont_V c .left i).sub (cont_W c))
  have hR : Continuous fun s : ℝ≥0 => fun i : Fin w.right.length => max 0 ((dcd c).V .right i s - (dcd c).W s) :=
    continuous_pi fun i => continuous_const.max ((cont_V c .right i).sub (cont_W c))
  have h5 := (InteractingSLE.Coupling.continuousOn_meanHarmonic_prod q w.ρL w.ρR).comp (hL.continuousOn.prodMk (hR.continuousOn.prodMk h3)) fun s hs =>
    Ito.im_fwdMap_pos (drv_cont c) t.coe_nonneg h (hm hs)
  refine (h5.sub ((continuousOn_const (c := chiC q)).mul (Complex.continuous_im.comp_continuousOn h4))).congr fun s hs => ?_
  rw [runMeanAt_eq q w c (alive_le hs h), expl_eq]
  rfl

end IGBlueprint.Lib.N78_Kme
