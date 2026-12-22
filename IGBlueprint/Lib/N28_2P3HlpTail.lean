import IGBlueprint.Lib.N28_2P3FibSeg
import IGBlueprint.Lib.N24_3FinStop
import IGBlueprint.Lib.N24_1FinCrv
import IGBlueprint.Lib.N27_1FinTps

/-!
# Node 28.2, piece P3: the opened tail is measurable

`aemeas_tail`: the ray after an exit stop, seen in the half-plane of the opening at the stop, is an almost everywhere
measurable curve.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal
open IGBlueprint

namespace IGBlueprint.Lib.N28_2P3

open IGBlueprint.Lib.N22_1Fin
open IGBlueprint.Lib.N20_1T (tipM tipM_eq measurable_tipM measurable_W)
open IGBlueprint.Lib.N24_1Fin (flr tendsto_flr)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

theorem flr_le (n : ℕ) (t : ℝ≥0) : flr n t ≤ t := by
  rw [flr, div_le_iff₀ (pow_pos two_pos n), mul_comm]
  exact Nat.floor_le (by positivity)

/-- The tip at a dyadic time below a given time. -/
def tipF (n : ℕ) (p : ℝ≥0 × Radial) : ℂ := tipM (flr n p.1) p.2.W

theorem meas_tipF (n : ℕ) : Measurable (tipF n) := by
  have hG : Measurable fun p : Radial × ℕ => tipM ((p.2 : ℝ≥0) / 2 ^ n) p.1.W :=
    measurable_from_prod_countable_left fun k => N24_1Fin.measurable_tipW ((k : ℝ≥0) / 2 ^ n)
  have hN : Measurable fun p : ℝ≥0 × Radial => ⌊(2 : ℝ≥0) ^ n * p.1⌋₊ :=
    Nat.measurable_floor.comp (measurable_fst.const_mul _)
  have h := hG.comp (measurable_snd.prodMk hN)
  simp only [Function.comp_def] at h
  unfold tipF flr
  exact h

/-- The tip of a random path at a random time. -/
theorem aemeas_tip {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {R : Ω → Radial} (hR : AEMeasurable R P) {t : Ω → ℝ≥0}
    (ht : AEMeasurable t P) (h : ∀ᵐ x ∂P, Continuous (R x).W ∧ ContinuousOn (R x).tip (Iic (t x)) ∧
      ∀ v ≤ t x, diskGenerated (R x).W v) : AEMeasurable (fun x => (R x).tip (t x)) P := by
  refine aemeasurable_of_tendsto_metrizable_ae atTop (f := fun n x => tipF n (t x, R x))
    (fun n => (meas_tipF n).comp_aemeasurable (ht.prodMk hR)) ?_
  filter_upwards [h] with x hx
  have h6 : (fun n => tipF n (t x, R x)) = fun n => (R x).tip (flr n (t x)) :=
    funext fun n => tipM_eq hx.1 (hx.2.2 _ (flr_le n _))
  rw [h6]
  exact (hx.2.1 _ (mem_Iic.2 le_rfl)).tendsto.comp
    (tendsto_nhdsWithin_iff.2 ⟨tendsto_flr _, .of_forall fun n => flr_le n _⟩)

/-- The root on the circle, read from the driver. -/
theorem meas_root : Measurable fun R : Radial => cis (R.W 0) := by
  have h4 : Continuous cis := by unfold cis; fun_prop
  exact h4.measurable.comp ((measurable_pi_apply 0).comp measurable_W)

section
attribute [-instance] curveTopology

/-- A family of points which is almost surely a curve is a random curve. -/
theorem aemeas_curve {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {E : ℝ → Ω → Sph}
    (h2 : ∀ u : unitInterval, AEMeasurable (E u) P) (h3 : ∀ᵐ x ∂P, Continuous fun u : unitInterval => E u x) :
    AEMeasurable (fun x => Curve.ofFun fun t => E t x) P := by
  classical
  set X : Ω → RawCurve := fun x => if h : Continuous fun u : unitInterval => E u x then ⟨_, h⟩ else
    ContinuousMap.const _ pole with hX
  have h4 : ∀ x, (Continuous fun u : unitInterval => E u x) → ∀ u, X x u = E u x := fun x hx u => by
    simp only [hX, dite_eq_left hx]; rfl
  have h5 : AEMeasurable X P := by
    refine NullMeasurable.aemeasurable ?_
    refine (ContinuousMap.measurable_iff_eval (X := unitInterval) (Y := Sph) (Z := NullMeasurableSpace Ω P) (g := X)).2 fun u => ?_
    exact ((h2 u).congr (h3.mono fun x hx => (h4 x hx u).symm)).nullMeasurable
  refine (CurveBorel.continuous_ofRaw.measurable.comp_aemeasurable h5).congr ?_
  filter_upwards [h3] with x hx
  exact (N17_2Chart.ofFun_eq fun u => h4 x hx u).symm

end

/-- The inverse of the opening, read from the root on the circle. -/
def sr (z : ℂ) (p : ℂ × ℂ) : Sph := open Classical in
  if p.2 = p.1 * star z / z then pole else pt ((p.2 * star z - p.1 * star z / z * z) / (p.2 - p.1 * star z / z))

theorem meas_sr (z : ℂ) : Measurable (sr z) := by
  have h1 : Measurable fun p : ℂ × ℂ => p.1 * star z / z := (measurable_fst.mul_const _).div_const _
  exact Measurable.ite (measurableSet_eq_fun measurable_snd h1) measurable_const (PathMeasurable.measurable_pt.comp
    (((measurable_snd.mul_const _).sub (h1.mul_const _)).div (measurable_snd.sub h1)))

variable {U V : Window} {p : Seed}

/-- **The opened tail is a random curve.** -/
theorem aemeas_tail {J : Measure (ExitPair U)} [IsFiniteMeasure J]
    (hJ : ∀ᵐ x ∂J, Adm p V x.1) {T : PlaneRay → ℝ} (hT : exitStop V J T) {r : ℝ} (hr : r ∈ Ioo 0 fullTurn) (s : Side) :
    AEMeasurable (fun x : ExitPair U => tail (opn p.ρ r s x.1 (T x.1)) x.1 (T x.1) (x.1.exitTime V)) J := by
  have hg := N24_3Fin.ae_good hJ
  have hτ : AEMeasurable (fun x : ExitPair U => T x.1) J := hT.1.1.comp_measurable measurable_fst
  have hS : AEMeasurable (fun x : ExitPair U => x.1.exitTime V) J := by
    refine ((measurable_onGood (f := fun e => e.exitTime V) (measurable_exitTime V)).comp measurable_fst).aemeasurable.congr ?_
    filter_upwards [hg] with x hx
    exact onGood_eq hx
  have hI : AEMeasurable (fun x : ExitPair U => x.1.inward (T x.1)) J := by
    refine (N20_0.aemeasurable_plane_inward ?_ hT.1.1).comp_measurable measurable_fst
    refine (ae_map_iff measurable_fst.aemeasurable N20_0.measurableSet_planeCont).2 ?_
    filter_upwards [hg] with x hx
    exact ⟨⟨hx.1, hx.2.1⟩, hx.2.2⟩
  have hle : ∀ᵐ x ∂J, ∀ u : unitInterval, T x.1 + ((((x.1.exitTime V - T x.1) * u).toNNReal : ℝ≥0) : ℝ) ≤
      x.1.exitTime V := by
    filter_upwards [hT.2] with x hx u
    rw [Real.coe_toNNReal _ (mul_nonneg (sub_nonneg.2 hx) u.2.1)]
    nlinarith [u.2.2, sub_nonneg.2 hx]
  have h1 : ∀ u : unitInterval, AEMeasurable (fun x : ExitPair U =>
      (x.1.inward (T x.1)).tip ((x.1.exitTime V - T x.1) * u).toNNReal) J := fun u => by
    refine aemeas_tip hI ((hS.sub hτ).mul_const _).real_toNNReal ?_
    filter_upwards [hJ, hT.2, hle] with x hx hx' hl
    obtain ⟨-, -, h3, h4⟩ := hx.2.1.1.2.2.2 _ hx'
    have h5 : ∀ v ≤ ((x.1.exitTime V - T x.1) * u).toNNReal, T x.1 + ((v : ℝ≥0) : ℝ) ≤ x.1.exitTime V := fun v hv =>
      (add_le_add_right (NNReal.coe_le_coe.2 hv) _).trans (hl u)
    exact ⟨continuous_const.sub ((hx.continuous_U.comp (continuous_const.add NNReal.continuous_coe)).sub
      continuous_const), h3.mono h5, fun v hv => (h4 v (h5 v hv)).1⟩
  refine aemeas_curve (E := fun (t : ℝ) (x : ExitPair U) => sinv (opn p.ρ r s x.1 (T x.1))
    ((x.1.inward (T x.1)).tip ((x.1.exitTime V - T x.1) * t).toNNReal)) (fun u => ?_) ?_
  · have h4 : (fun x : ExitPair U => sinv (opn p.ρ r s x.1 (T x.1))
        ((x.1.inward (T x.1)).tip ((x.1.exitTime V - T x.1) * u).toNNReal)) = fun x => sr (seat r)
          (cis ((x.1.inward (T x.1)).W 0), (x.1.inward (T x.1)).tip ((x.1.exitTime V - T x.1) * u).toNNReal) := by
      funext x
      have h5 := N24_3Fin.cis_inward x.1 (T x.1) 0
      rw [NNReal.coe_zero, add_zero] at h5
      rw [h5]; rfl
    rw [h4]
    exact (meas_sr _).comp_aemeasurable ((meas_root.comp_aemeasurable hI).prodMk (h1 u))
  · filter_upwards [hJ, hT.2, hle] with x hx hx' hl
    refine (continuous_sinv (o := opn p.ρ r s x.1 (T x.1)) one_pos).comp
      ((hx.2.1.1.2.2.2 _ hx').2.2.1.comp_continuous ?_ hl)
    exact continuous_real_toNNReal.comp (continuous_const.mul continuous_subtype_val)

end IGBlueprint.Lib.N28_2P3
