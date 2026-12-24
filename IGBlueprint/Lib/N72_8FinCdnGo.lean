import IGBlueprint.Lib.N72_5FinTal
import IGBlueprint.Lib.N72_3FinRooNeb
import IGBlueprint.Lib.N72_3FinRfl
import IGBlueprint.Lib.N72_3FinNulDefs

/-!
# Node 72.8, `CurDown`: the path up to the collision, for both signs of the collision

`N72_3Fin.Good` holds at the increasing collision only. `Go` keeps what the tails of the old sides need, and holds almost surely at both collisions (`ae_go`): at the
decreasing one by the reflected profile. The lemmas on the lift are ADAPTED COPIES of those of `N72_3Fin.Good` (N72_3FinRnn, N72_3FinTop), with `Go` for `Good`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical ComplexConjugate

namespace IGBlueprint.Lib.N72_8Fin.Cdn

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_1Pair IGBlueprint.Lib.N72_3Fin
open IGBlueprint.Lib.N23_1 (radialCoverTip)
open IGBlueprint.Lib.N47_2Fin (Whole)
open IGBlueprint.Lib.N62_7Fin (up up_inj up_ne Clocked exists_clocked)
open IGBlueprint.Lib.N60_2Fin (contOn_up contOn_base lift_is lift_eq)
open IGBlueprint.Lib.N60_4Fin (cover_cont)

variable {p : ConeProfile} {r : Radial}

/-- What the tails of the old sides need of the path. -/
structure Go (p : ConeProfile) (r : Radial) : Prop where
  sound : Sound p r
  lg_new : ∀ {v : ℝ}, v ∈ Ico (0 : ℝ) 1 → lg p r v ≠ lg p r 1

theorem Go.of_good (h : Good p r) : Go p r := ⟨h.sound, h.lg_new⟩

/-- The logarithm of the reflected path. -/
theorem lg_mir (hs : Sound p r) (s : ℝ) : lg (reflected p) (mirN (markedWord p).data.length r) s = conj (lg p r s) := by
  unfold lg
  rw [T_mir]
  have := Roo.cover_neg hs.gen ((T p r : ℝ) * s).toNNReal
  show Complex.I * radialCoverTip (fun u => -r.W u) _ = _
  rw [this, map_mul, Complex.conj_I]; ring

/-- **Both collisions.** -/
theorem ae_go (hp : Fit p) : ∀ᵐ r ∂rad p, Go p r := by
  have hq := fit_rfl hp
  have hm := (measurable_mirN (markedWord p).data.length).aemeasurable (μ := rad p)
  have h1 := ae_good used72 hq
  rw [← mir_rad hp] at h1
  filter_upwards [ae_of_ae_map hm h1, ae_good used72 hp, sound' p hp] with r a1 a2 a3
  rcases a3.time with h | h
  · exact Go.of_good (a2 h)
  · have hg := a1 (by rw [T_mir]; exact (full_mir _).2 h)
    refine ⟨a3, fun hv e => hg.lg_new hv ?_⟩
    rw [lg_mir a3, lg_mir a3, e]

namespace Go

variable (h : Go p r)
include h

theorem T_pos : (0 : ℝ) < T p r := h.sound.pos

theorem lg_cont : Continuous (lg p r) :=
  continuous_const.mul ((N23_1Fin.continuous_coverTip h.sound.gen).comp (continuous_real_toNNReal.comp (continuous_const.mul continuous_id)))

theorem lg_zero : lg p r 0 = 0 := by
  unfold lg
  rw [mul_zero, Real.toNNReal_zero, N23_1.radialCoverTip_zero h.sound.cont (h.sound.gen.gen0 0), h.sound.seed]; simp

theorem lg_exp (s : ℝ) : Complex.exp (lg p r s) = r.tip ((T p r : ℝ) * s).toNNReal := N64_1Fin.exp_path h.sound.gen _

theorem lg_re (s : ℝ) : (lg p r s).re ≤ 0 := by
  have h1 := N49_3Fin.norm_tip h.sound.gen ((T p r : ℝ) * s).toNNReal
  rw [show radialTip r.W _ = r.tip _ from rfl, ← h.lg_exp, Complex.norm_exp] at h1
  exact Real.exp_le_one_iff.1 h1

theorem scaled (c : ℝ) : ContinuousOn (fun s => lg p r (c * s)) (Icc 0 1) := (h.lg_cont.comp (continuous_const.mul continuous_id)).continuousOn

theorem tip_zero : r.tip 0 = 1 := by
  have := h.lg_exp 0
  rw [h.lg_zero, Complex.exp_zero, mul_zero, Real.toNNReal_zero] at this
  exact this.symm

theorem tip_cont : Continuous r.tip := Whole.tip_cont ⟨h.sound.life, h.sound.valid, h.sound.zero, h.sound.cont⟩

theorem arc_eq (t : ℝ≥0) : r.arc t = Curve.ofFun fun s => pt (cis (2 * (1 : ℂ).arg) * Complex.exp (lg p r ((t / T p r : ℝ) * s))) := by
  rw [N47_2Fin.arc_def]
  refine N1_2.ofFun_congr fun s hs => ?_
  rw [cis_1, h.lg_exp]
  show pt (r.tip _) = pt (r.tip _)
  have := h.T_pos.ne'
  congr 3
  field_simp

/-- The lift up to the time `t`. -/
theorem lift_at (t : ℝ≥0) : LiftAt r t (Curve.ofFun fun s => up (lg p r ((t / T p r : ℝ) * s))) ∧
    ∀ X, LiftAt r t X → X = Curve.ofFun fun s => up (lg p r ((t / T p r : ℝ) * s)) := by
  have h0 : lg p r ((t / T p r : ℝ) * 0) = 0 := by rw [mul_zero, h.lg_zero]
  have hc := h.scaled (t / T p r)
  have h1 := lift_is (u := 1) hc h0 fun s _ => h.lg_re _
  rw [← h.arc_eq] at h1
  refine ⟨⟨h1.2.1, h1.2.2.1, ?_, by rw [cone_eq]; exact h1.2.2.2.2.2⟩, fun X hX => ?_⟩
  · obtain ⟨φ, hφ⟩ := exists_clocked (contOn_up hc)
    rw [hφ.trace]; rintro ⟨s, -, e⟩; exact up_ne _ e
  · have h2 := hX.lifts (arc_one h.tip_cont h.tip_zero t)
    rw [h.arc_eq] at h2
    exact lift_eq hc h0 h2

theorem old_lift : LiftAt r (T p r) (old p r) := by
  have := (h.lift_at (T p r)).1
  simp only [div_self h.T_pos.ne', one_mul] at this; exact this

theorem exists_clock : ∃ φ, Clocked (fun s => up (lg p r s)) φ := exists_clocked (contOn_up h.lg_cont.continuousOn)

variable {φ : ℝ → ℝ} (hφ : Clocked (fun s => up (lg p r s)) φ)
include hφ

theorem run_old {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) : (old p r).run (φ v) = up (lg p r v) := hφ.run v hv

theorem clock_lt {v : ℝ} (hv : v ∈ Ico (0 : ℝ) 1) : φ v < 1 :=
  lt_of_le_of_ne (hφ.maps ⟨hv.1, hv.2.le⟩).2 fun e => h.lg_new hv (up_inj (by
    have h1 := h.run_old hφ ⟨hv.1, hv.2.le⟩
    have h2 := h.run_old hφ (v := 1) ⟨zero_le_one, le_rfl⟩
    rw [e] at h1; rw [hφ.one] at h2
    exact h1.symm.trans h2))

/-- **The last point is new.** -/
theorem old_new : (old p r).times (old p r).finish = {1} := by
  have h1 : (old p r).run 1 = up (lg p r 1) := by
    have := h.run_old hφ (v := 1) ⟨zero_le_one, le_rfl⟩; rwa [hφ.one] at this
  refine Subset.antisymm ?_ ?_
  · rintro t ⟨ht, e⟩
    obtain ⟨v, hv, rfl⟩ := hφ.surj ht
    rw [h.run_old hφ hv, show (old p r).finish = up (lg p r 1) from h1] at e
    by_contra hn
    have hv1 : v ≠ 1 := fun e => hn (by rw [e]; exact hφ.one)
    exact h.lg_new ⟨hv.1, lt_of_le_of_ne hv.2 hv1⟩ (up_inj e)
  · rintro _ rfl; exact ⟨⟨zero_le_one, le_rfl⟩, rfl⟩

theorem stop {t : ℝ≥0} (ht : t ≤ T p r) {X : Curve} (hX : LiftAt r t X) : X = (old p r).part 0 (φ (t / T p r)) := by
  have hc : ((t : ℝ) / T p r) ∈ Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one h.T_pos).2 ht⟩
  have h1 := N47_2Fin.part_of (d := old p r) (G := fun s => up (lg p r s)) (σ := φ) hc.1 (hφ.toClk.cont.mono (Icc_subset_Icc_right hc.2))
    (hφ.mono.mono (Icc_subset_Icc_right hc.2)) fun v hv => h.run_old hφ ⟨hv.1, hv.2.trans hc.2⟩
  rw [show φ 0 = 0 from hφ.toClk.zero] at h1
  rw [(h.lift_at t).2 X hX, h1]
  simp only [zero_add, sub_zero]

end Go

end IGBlueprint.Lib.N72_8Fin.Cdn
