import IGBlueprint.Lib.N29_7WallsBase
import IGBlueprint.Lib.N37_4FinPck
import IGBlueprint.Lib.N40_3FinWall
import IGBlueprint.Lib.N72_3FinNulDefs
import MoT.SrfBase

/-!
# Pieces 8i1, 8i, part B: the marked path of a reverse block and its transition maps

A reverse block is a continuous path `q : ℝ≥0 → ℝ × ℝ` (driving point and force point at the reverse times).
* `bk q t`: the driver read backwards from the time `t`; `tr q s t`: the transition from the frame at `s` to the frame at `t ≥ s`
  (the inverse of the centered forward map of `bk q t` at the time `t - s`);
* `tr_comp`: transitions compose; `conf_tr`: they are conformal; `measurable_tr`: they are Borel in the times and the path;
* `lk q t`: the marked path ahead of the time `t`, seen from the frame at `t` (the path which 8f reads);
* `mk2`: a continuous path decoded from its values.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint IGBlueprint.Lib
open QuantumZipper (fwdMap fwdMapInv fwdHull)
open scoped Real NNReal

namespace MoT.S08I

/-- The continuous path with the given values. -/
def mk2 (g : ℝ≥0 → ℝ × ℝ) : C(ℝ≥0, ℝ × ℝ) :=
  ⟨fun t => (OneStrong.decP (fun s => (g s).1) t, OneStrong.decP (fun s => (g s).2) t),
    (OneStrong.continuous_decP _).prodMk (OneStrong.continuous_decP _)⟩

theorem mk2_eq {g : ℝ≥0 → ℝ × ℝ} (hg : Continuous g) (t : ℝ≥0) : mk2 g t = g t := by
  show (OneStrong.decP (fun s => (g s).1) t, OneStrong.decP (fun s => (g s).2) t) = g t
  have h1 : Continuous fun s => (g s).1 := continuous_fst.comp hg
  have h2 : Continuous fun s => (g s).2 := continuous_snd.comp hg
  rw [OneStrong.decP_of_continuous h1, OneStrong.decP_of_continuous h2]

theorem measurable_mk2 : Measurable mk2 := by
  refine ContinuousMap.measurable_iff_eval.2 fun t => ?_
  have h1 : Measurable fun g : ℝ≥0 → ℝ × ℝ => fun s => (g s).1 := measurable_pi_iff.2 fun s => measurable_fst.comp (measurable_pi_apply s)
  have h2 : Measurable fun g : ℝ≥0 → ℝ × ℝ => fun s => (g s).2 := measurable_pi_iff.2 fun s => measurable_snd.comp (measurable_pi_apply s)
  exact ((measurable_pi_apply t).comp (OneStrong.measurable_decP.comp h1)).prodMk ((measurable_pi_apply t).comp (OneStrong.measurable_decP.comp h2))

variable (q : C(ℝ≥0, ℝ × ℝ)) (s t u : ℝ≥0)

/-- The driver read backwards from the time `t`. -/
def bk (r : ℝ≥0) : ℝ := (q (t - r)).1 - (q t).1

/-- The transition from the frame at the time `s` to the frame at the time `t`. -/
def tr : ℂ → ℂ := fwdMapInv (fun r : ℝ => bk q t r.toNNReal) ((t - s : ℝ≥0) : ℝ)

theorem continuous_bk : Continuous (bk q t) :=
  (continuous_fst.comp (q.continuous.comp (continuous_const.sub continuous_id))).sub continuous_const

theorem continuous_bk' : Continuous fun r : ℝ => bk q t r.toNNReal := (continuous_bk q t).comp continuous_real_toNNReal

theorem bk_zero : bk q t 0 = 0 := by simp [bk]

theorem bk_zero' : (fun r : ℝ => bk q t r.toNNReal) 0 = 0 := by simp [bk_zero]

theorem tr_mem {z : ℂ} (hz : z ∈ H) : tr q s t z ∈ H :=
  (QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull (continuous_bk' q t) (bk_zero' q t) (NNReal.coe_nonneg _) hz).1

theorem conf_tr : Conf (tr q s t) hWin hWin := by
  have hc : Continuous fun r : ℝ => bk q t (t - s - r).toNNReal := (continuous_bk q t).comp (continuous_real_toNNReal.comp (by fun_prop))
  set V : ℝ → ℝ := fun r => bk q t (((t - s : ℝ≥0) : ℝ) - r).toNNReal - bk q t (((t - s : ℝ≥0) : ℝ)).toNNReal with hV
  have hVc : Continuous V := ((continuous_bk' q t).comp (continuous_const.sub continuous_id)).sub continuous_const
  have e : EqOn (tr q s t) (QuantumZipper.revMap V ((t - s : ℝ≥0) : ℝ)) H := fun z hz =>
    QuantumZipper.UnzipInvariance.fwdMapInv_eq_revMap_timeRev _ (continuous_bk' q t) (bk_zero' q t) (NNReal.coe_nonneg _) hz
  have h0 := QuantumZipper.differentiableOn_revMap V hVc (NNReal.coe_nonneg (t - s))
  have h1 := QuantumZipper.injOn_revMap V hVc (NNReal.coe_nonneg (t - s))
  exact ⟨h0.congr e, h1.congr e.symm, fun z hz => tr_mem q s t hz⟩

theorem tr_self {z : ℂ} (hz : z ∈ H) : tr q t t z = z := by
  unfold tr
  rw [tsub_self, NNReal.coe_zero]
  exact InteractingSLE.SLE8.fwdMapInv_zero_eq_self (continuous_bk' q t) (bk_zero' q t) hz

variable {s t u}

/-- **The transitions compose.** -/
theorem tr_comp (hst : s ≤ t) (htu : t ≤ u) {z : ℂ} (hz : z ∈ H) : tr q t u (tr q s t z) = tr q s u z := by
  have hs' : (0 : ℝ) ≤ ((u - t : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
  have hu' : (0 : ℝ) ≤ ((t - s : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
  have h := QuantumZipper.RS.fwdMapInv_add_shift (continuous_bk' q u) (bk_zero' q u) hs' hu' hz
  have e : ((u - t : ℝ≥0) : ℝ) + ((t - s : ℝ≥0) : ℝ) = ((u - s : ℝ≥0) : ℝ) := by
    rw [NNReal.coe_sub htu, NNReal.coe_sub hst, NNReal.coe_sub (hst.trans htu)]; ring
  rw [e] at h
  unfold tr
  rw [h]
  congr 1
  refine InteractingSLE.LP.fwdMapInv_eq_of_eqOn_Icc (continuous_bk' q t) (QuantumZipper.RS.continuous_shiftDrive (continuous_bk' q u) _)
    (bk_zero' q t) (QuantumZipper.RS.shiftDrive_zero _ _) hu' (fun r hr => ?_) hz
  show bk q t r.toNNReal = bk q u (((u - t : ℝ≥0) : ℝ) + r).toNNReal - bk q u (((u - t : ℝ≥0) : ℝ)).toNNReal
  have h1 : (((u - t : ℝ≥0) : ℝ) + r).toNNReal = (u - t) + r.toNNReal := by
    rw [Real.toNNReal_add hs' hr.1, Real.toNNReal_coe]
  rw [h1, Real.toNNReal_coe]
  unfold bk
  have h2 : u - (u - t + r.toNNReal) = t - r.toNNReal := by rw [← tsub_tsub, tsub_tsub_cancel_of_le htu]
  rw [h2, tsub_tsub_cancel_of_le htu]
  ring

/-- A transition is known from the path up to its end. -/
theorem measurable_tr {X : Type*} [MeasurableSpace X] {q : X → C(ℝ≥0, ℝ × ℝ)} {s t : X → ℝ≥0} (hs : Measurable s) (ht : Measurable t)
    (hq : ∀ r : ℝ≥0, Measurable fun x => q x (t x - r)) {z : ℂ} (hz : z ∈ H) : Measurable fun x => tr (q x) (s x) (t x) z := by
  have h0 : Measurable fun x => q x (t x) := by simpa using hq 0
  exact InteractingSLE.Theorem14.WalkLaw.measurable_fwdMapInv_randomTime (B := fun r x => bk (q x) (t x) r)
    (fun r => (measurable_fst.comp (hq r)).sub (measurable_fst.comp h0)) (fun x => continuous_bk (q x) (t x)) (fun x => bk_zero (q x) (t x))
    (T := fun x => t x - s x) (ht.sub hs) (Z := fun _ => z) measurable_const fun _ => hz

variable (t)

/-- The marked path ahead of the time `t`, seen from the frame at `t`. -/
def lk : C(ℝ≥0, ℝ × ℝ) :=
  ⟨fun r => ((q (t - r)).1 - (q t).1, (q (t - r)).2 - (q t).1), by
    have h : Continuous fun r => q (t - r) := q.continuous.comp (continuous_const.sub continuous_id)
    exact ((continuous_fst.comp h).sub continuous_const).prodMk ((continuous_snd.comp h).sub continuous_const)⟩

theorem lk_apply (r : ℝ≥0) : lk q t r = ((q (t - r)).1 - (q t).1, (q (t - r)).2 - (q t).1) := rfl

theorem measurable_lk {X : Type*} [MeasurableSpace X] {q : X → C(ℝ≥0, ℝ × ℝ)} {t : X → ℝ≥0}
    (hq : ∀ r : ℝ≥0, Measurable fun x => q x (t x - r)) : Measurable fun x => lk (q x) (t x) := by
  have h0 : Measurable fun x => q x (t x) := by simpa using hq 0
  refine ContinuousMap.measurable_iff_eval.2 fun r => ?_
  exact ((measurable_fst.comp (hq r)).sub (measurable_fst.comp h0)).prodMk ((measurable_snd.comp (hq r)).sub (measurable_fst.comp h0))

end MoT.S08I
