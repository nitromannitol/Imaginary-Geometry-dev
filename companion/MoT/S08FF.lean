import IGBlueprint.Lib.N29_7WallsBase
import IGBlueprint.Lib.N37_4FinPck
import IGBlueprint.Lib.N40_3FinWall
import MoT.S08FD
import MoT.Sk08Def

/-!
# Piece 8f, part F: the future curve in the disk, read from the driver

`p : C(ℝ≥0, ℂ × ℝ)` is the path of the driving point on the circle and the angular gap.
* `tauD p`: the first collision; `drvD p`: a real lift of the driver, stopped there; `invD p r`: the inverse map at the time `r`;
* `eD p`: the curve of the driver with the time scaled by `tauD p`, frozen after `1`; `VD p`: the force point at the start.
They are Borel, and `read` says what they are if `p` agrees with the driver of the ray after `v` up to the next collision.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory IGBlueprint IGBlueprint.Lib
open InteractingSLE.Sec2.Assembly
open scoped Real NNReal

namespace MoT.S08F

/-- The path `s ↦ p (r + s)`. -/
def shf {E : Type*} [TopologicalSpace E] (p : C(ℝ≥0, E)) (r : ℝ≥0) : C(ℝ≥0, E) := ⟨fun s => p (r + s), p.continuous.comp (continuous_const.add continuous_id)⟩

theorem measurable_ev {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [TopologicalSpace.PseudoMetrizableSpace E] (s : ℝ≥0) : Measurable fun p : C(ℝ≥0, E) => p s :=
  (continuous_eval_const s).measurable

/-- The gap as a function which is zero exactly at the collisions. -/
def gapD (p : C(ℝ≥0, ℂ × ℝ)) : C(ℝ≥0, ℝ) := ⟨fun s => Real.sin ((p s).2 / 2), by fun_prop⟩

/-- The first collision. -/
def tauD (p : C(ℝ≥0, ℂ × ℝ)) : ℝ≥0 := hit (gapD p)

/-- The driving point. -/
def ptD (p : C(ℝ≥0, ℂ × ℝ)) : C(ℝ≥0, ℂ) := ⟨fun s => (p s).1, by fun_prop⟩

/-- A real lift of the driving point, stopped at the first collision. -/
def drvD (p : C(ℝ≥0, ℂ × ℝ)) (t : ℝ≥0) : ℝ := lft (ptD p) (min t (tauD p))

/-- The inverse map at the time `r`. -/
def invD (p : C(ℝ≥0, ℂ × ℝ)) (r : ℝ≥0) (z : ℂ) : ℂ := N21_1Pair.diskInvRead (enc (drvD p), (r, z))

/-- The curve of the driver. -/
def tipD (p : C(ℝ≥0, ℂ × ℝ)) (t : ℝ≥0) : ℂ := N72_3Fin.invM (drvD p) t (cis (drvD p t))

/-- The curve with the time scaled to `[0, 1]`. -/
def eD (p : C(ℝ≥0, ℂ × ℝ)) : C(ℝ≥0, ℂ) := mkP fun θ => tipD p (min θ 1 * tauD p)

/-- The force point at the start. -/
def VD (p : C(ℝ≥0, ℂ × ℝ)) : ℂ := (p 0).1 * cis (-(p 0).2)

theorem measurable_tauD : Measurable tauD := by
  refine measurable_hit.comp (ContinuousMap.measurable_iff_eval.2 fun s => ?_)
  exact Real.measurable_sin.comp ((measurable_snd.comp (measurable_ev s)).div_const 2)

theorem measurable_drvD : Measurable drvD :=
  measurable_pi_iff.2 fun _ => measurable_lft (fun s => measurable_fst.comp (measurable_ev s)) (measurable_const.min measurable_tauD)

theorem measurable_invD : Measurable fun x : C(ℝ≥0, ℂ × ℝ) × (ℝ≥0 × ℂ) => invD x.1 x.2.1 x.2.2 :=
  N21_1Pair.measurable_diskInvRead.comp ((OneStrong.measurable_enc.comp (measurable_drvD.comp measurable_fst)).prodMk measurable_snd)

theorem measurable_drvD_at {X : Type*} [MeasurableSpace X] {p : X → C(ℝ≥0, ℂ × ℝ)} (hp : Measurable p) {t : X → ℝ≥0} (ht : Measurable t) :
    Measurable fun x => drvD (p x) (t x) :=
  measurable_lft (fun s => measurable_fst.comp ((measurable_ev s).comp hp)) (ht.min (measurable_tauD.comp hp))

theorem measurable_cis : Measurable cis := by
  have : Continuous cis := by unfold cis; fun_prop
  exact this.measurable

theorem measurable_eD : Measurable eD := by
  refine measurable_mkP fun θ => ?_
  have ht : Measurable fun p => min θ 1 * tauD p := measurable_tauD.const_mul _
  exact N72_3Fin.measurable_invM measurable_drvD ht (measurable_cis.comp (measurable_drvD_at measurable_id ht))

theorem measurable_VD : Measurable VD :=
  (measurable_fst.comp (measurable_ev 0)).mul (measurable_cis.comp (measurable_snd.comp (measurable_ev 0)).neg)

theorem measurable_shf {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [TopologicalSpace.PseudoMetrizableSpace E]
    [RegularSpace E] : Measurable fun x : C(ℝ≥0, E) × ℝ≥0 => shf x.1 x.2 :=
  ContinuousMap.measurable_iff_eval.2 fun s => measurable_at (p := fun x : C(ℝ≥0, E) × ℝ≥0 => x.1) (t := fun x => x.2 + s)
    (fun t => (measurable_ev t).comp measurable_fst) (measurable_snd.add_const s)

/-! ### The values -/

theorem cis_inward (a : PlaneRay) (v : ℝ) (t : ℝ≥0) : cis ((a.inward v).W t) = cis (a.w (v + t)) := by
  show cis (a.w v - (a.U (v + t) - a.U v)) = _
  rw [show a.w v - (a.U (v + t) - a.U v) = a.w v + (a.U v + -a.U (v + t)) by ring, N29_6Fin.cis_add, N29_6Fin.cis_w, ← N29_6Fin.cis_add,
    N29_6Fin.cis_w]
  congr 1; ring

/-- What the reading gives for the driver of a ray after `v`, up to the first collision `v + τ`. -/
theorem readD {a : PlaneRay} (hg : a.generated) {v : ℝ} {τ : ℝ≥0} (h1 : a.X (v + τ) = 0 ∨ a.X (v + τ) = 2 * π)
    (h0 : ∀ s < τ, a.X (v + s) ∈ Ioo 0 (2 * π)) {p : C(ℝ≥0, ℂ × ℝ)} (hp : ∀ s ≤ τ, p s = Sk08.aheadD a v s) :
    tauD p = τ ∧ (∀ θ ≤ 1, eD p θ = (a.inward v).tip (θ * τ)) ∧ VD p = cis (a.v v) ∧
      ∀ r ≤ τ, ∀ z ∈ D, invD p r z = (a.inward v).inv r z := by
  have hA := N28_1Fin.inward_allGen hg v
  set W := (a.inward v).W with hW
  have ht : tauD p = τ := by
    refine hit_eq ?_ fun s hs => ?_
    · show Real.sin ((p τ).2 / 2) = 0
      rw [hp τ le_rfl]
      show Real.sin (a.X (v + τ) / 2) = 0
      rcases h1 with h | h <;> rw [h]
      · simp
      · rw [mul_div_cancel_left₀ _ two_ne_zero, Real.sin_pi]
    · show Real.sin ((p s).2 / 2) ≠ 0
      rw [hp s hs.le]
      have := h0 s hs
      exact (Real.sin_pos_of_pos_of_lt_pi (by show 0 < a.X (v + s) / 2; linarith [this.1]) (by show a.X (v + s) / 2 < π; linarith [this.2])).ne'
  have hu : ∀ s ≤ τ, ptD p s = cis (W s) := fun s hs => by
    show (p s).1 = _
    rw [hp s hs, cis_inward]; rfl
  have hd : ∀ t, drvD p t = (cis (W 0)).arg + (W (min t τ) - W 0) := fun t => by
    rw [drvD, ht]
    exact lft_eq hA.cont fun s hs => hu s (hs.trans (min_le_right _ _))
  have hdc : Continuous (drvD p) := by
    have : drvD p = fun t => (cis (W 0)).arg + (W (min t τ) - W 0) := funext hd
    rw [this]
    exact continuous_const.add ((hA.cont.comp (continuous_id.min continuous_const)).sub continuous_const)
  have hcis : ∀ t, cis (drvD p t) = cis (W (min t τ)) := fun t => by
    have h3 : cis (cis (W 0)).arg = cis (W 0) := by
      have := Complex.norm_mul_exp_arg_mul_I (cis (W 0))
      rwa [ArcNonconstancy.norm_cis, Complex.ofReal_one, one_mul] at this
    rw [hd, N29_6Fin.cis_add, h3, ← N29_6Fin.cis_add]; congr 1; ring
  have hpre : ∀ r ≤ τ, EqOn W (fun t => W (min t τ)) (Iic r) := fun r hr t ht => by
    show W t = W (min t τ); rw [min_eq_left ((show t ≤ r from ht).trans hr)]
  have hinv : ∀ r ≤ τ, radialInv (drvD p) r = radialInv W r := fun r hr => by
    rw [(N20_0.radial_geometry_of_cis hcis).2.2.1, N23_1.radialInv_eq_of_prefix (hpre r hr)]
  have hgen : ∀ r ≤ τ, diskGenerated (drvD p) r := fun r hr =>
    (N20_0.diskGenerated_of_cis hcis r).2 (N23_1.diskGenerated_of_prefix (hpre r hr) (hA.gen0 r))
  have htip : ∀ r ≤ τ, tipD p r = (a.inward v).tip r := fun r hr => by
    rw [tipD, N72_3Fin.invM_eq hdc (hgen r hr).1, hinv r hr, hcis, min_eq_left hr]; rfl
  refine ⟨ht, fun θ hθ => ?_, ?_, fun r hr z hz => ?_⟩
  · have h5 : (fun θ => tipD p (min θ 1 * tauD p)) = fun θ => (a.inward v).tip (min θ 1 * τ) := funext fun θ => by
      rw [ht]; exact htip _ (mul_le_of_le_one_left bot_le (min_le_right _ _))
    have h6 : Continuous fun θ => tipD p (min θ 1 * tauD p) := by
      rw [h5]
      exact (show Continuous (a.inward v).tip from hA.tip0).comp ((continuous_id.min continuous_const).mul continuous_const)
    rw [eD, mkP_eq h6, congrFun h5 θ, min_eq_left hθ]
  · rw [VD, hp 0 bot_le]
    show cis (a.w (v + (0 : ℝ≥0))) * cis (-a.X (v + (0 : ℝ≥0))) = _
    rw [← N29_6Fin.cis_add, NNReal.coe_zero, add_zero]; rfl
  · show N21_1Pair.diskInvRead _ = radialInv W r z
    rw [← hinv r hr]
    unfold N21_1Pair.diskInvRead
    rw [ite_eq_left hz]
    show radialInv (N21_1Pair.decodeAngle (enc (drvD p))) r z = _
    rw [N21_1Pair.decodeAngle_enc hdc]

end MoT.S08F
