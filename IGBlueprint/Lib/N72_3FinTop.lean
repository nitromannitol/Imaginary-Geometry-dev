import IGBlueprint.Lib.N72_3FinRnn
import IGBlueprint.Lib.N72_3FinDen
import IGBlueprint.Lib.N60_4FinAsm
import IGBlueprint.Lib.N60_4FinBan

/-!
# Node 72.3: the band of the lifted path at the collision

In the coordinate `toModel` the lifted path runs in the disc from a point of the circle, also when it touches the real line. The last point is new in the
cover (`lg_new`), the cuts with bands are dense (`Dense`), and so the whole lifted path has a band (`N60_4Fin.limitStep`, with the constant `5`, for which the
clause of the band on filling is empty).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_7Fin (up up_inj up_ne Clocked exists_clocked)
open IGBlueprint.Lib.N60_2Fin (contOn_up contOn_base lift_is lift_eq)
open IGBlueprint.Lib.N60_4Fin (toModel toModel_cont toModel_inj toModel_pole toModel_half Fresh limitStep modelStep one_disc one_cdisc cover_cont)
open IGBlueprint.Lib.N47_2Fin (Seen exists_seen)

variable {p : ConeProfile} {r : Radial}

/-- The path up to the collision, lifted from the opening. -/
def old (p : ConeProfile) (r : Radial) : Curve := Curve.ofFun fun s => up (lg p r s)

theorem narrow5 : IGBlueprint.narrow 5 := ⟨by norm_num, by norm_num⟩

theorem cis_1 (z : ℂ) : cis (2 * (1 : ℂ).arg) * z = z := by rw [arg_1, cis_0, one_mul]

/-- A lift is a lift in the sense of the radial cover. -/
theorem LiftAt.lifts {t : ℝ≥0} {X : Curve} (h : LiftAt r t X) (h0 : (r.arc t).start = pt 1) : X.liftsFrom 1 (r.arc t) := by
  refine ⟨?_, h.start, h.sub, fun hx => h.zero ?_, fun x hx => (cover_cont 1 fun e => h.zero (e ▸ hx)).continuousWithinAt, by rw [← cone_eq]; exact h.map⟩
  · rw [h0]; show _ = pt (cis _); rw [arg_1, cis_0]
  · obtain ⟨s, hs, e⟩ := hx; exact ⟨s, Ioo_subset_Icc_self hs, e⟩

namespace Good

variable (h : Good p r)
include h

theorem lg_new {v : ℝ} (hv : v ∈ Ico (0 : ℝ) 1) : lg p r v ≠ lg p r 1 := fun e => by
  obtain ⟨q, hq, h1⟩ := h.lg_end
  have h2 : Complex.exp (lg p r v) = Complex.exp (lg p r q) := by rw [e, h1, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have h3 := h.lg_same hv hq h2
  rw [h3, h1] at e
  exact Complex.two_pi_I_ne_zero (by linear_combination -e)

theorem scaled (c : ℝ) : ContinuousOn (fun s => lg p r (c * s)) (Icc 0 1) := (h.lg_cont.comp (continuous_const.mul continuous_id)).continuousOn

theorem tip_zero : r.tip 0 = 1 := by
  have := h.lg_exp 0
  rw [h.lg_zero, Complex.exp_zero, mul_zero, Real.toNNReal_zero] at this
  exact this.symm

theorem tip_cont : Continuous r.tip := h.run.whole.tip_cont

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

/-- The lifted path in the disc. -/
theorem fresh (hd : Dense p r) : Fresh 5 ((old p r).map toModel) := by
  obtain ⟨σ, hσ⟩ := exists_seen (c := old p r) (Φ := toModel) toModel_cont.continuousOn toModel_inj.injOn
  have hl := h.old_lift
  have hst : ((old p r).map toModel).start = pt 1 := by rw [hσ.start, hl.start, toModel_pole]
  have i0' : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  refine ⟨by rw [hst]; exact one_disc, by rw [hst]; exact one_cdisc, ?_, ?_, fun a b ha hab hb => ?_⟩
  · rw [hσ.trace, hst]
    rintro _ ⟨x, hx, rfl⟩
    by_cases hp : x = pole
    · left; rw [hp, toModel_pole]
    · right; exact toModel_half (hl.sub hx) hp
  · have h1 := hσ.times (z := (old p r).finish) ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
    rw [h.old_new hφ, image_singleton, hσ.one] at h1
    rw [hσ.finish]; exact h1
  · have hcont : ContinuousOn (fun v => σ (φ v)) (Icc 0 1) := hσ.cont.comp_continuousOn hφ.toClk.cont
    have hiv := intermediate_value_Icc zero_le_one hcont
    simp only [show φ 0 = 0 from hφ.toClk.zero, hφ.one, hσ.zero, hσ.one] at hiv
    have hm : ∀ {v v' : ℝ}, v ∈ Icc (0 : ℝ) 1 → v' ∈ Icc (0 : ℝ) 1 → v ≤ v' → σ (φ v) ≤ σ (φ v') := fun hv hv' hvv =>
      hσ.mono.monotoneOn (hφ.maps hv) (hφ.maps hv') (hφ.mono hv hv' hvv)
    obtain ⟨t₁, h1, e1⟩ := hiv (show a + (b - a) / 3 ∈ Icc (0 : ℝ) 1 from ⟨by linarith, by linarith⟩)
    obtain ⟨t₂, h2, e2⟩ := hiv (show a + 2 * (b - a) / 3 ∈ Icc (0 : ℝ) 1 from ⟨by linarith, by linarith⟩)
    simp only at e1 e2
    have h12 : t₁ < t₂ := by
      by_contra hn
      have := hm h2 h1 (not_lt.1 hn)
      rw [e1, e2] at this; linarith
    have hT := h.T_pos
    obtain ⟨v, hv, X, W, hX, hW, -, -⟩ := hd (T p r * t₁.toNNReal) (T p r * t₂.toNNReal)
      (by rw [← NNReal.coe_lt_coe, NNReal.coe_mul, NNReal.coe_mul, Real.coe_toNNReal _ h1.1, Real.coe_toNNReal _ h2.1]
          exact mul_lt_mul_of_pos_left h12 hT)
      (by rw [← NNReal.coe_le_coe, NNReal.coe_mul, Real.coe_toNNReal _ h2.1]; exact mul_le_of_le_one_right hT.le h2.2)
    have g1 := NNReal.coe_lt_coe.2 hv.1
    have g2 := NNReal.coe_lt_coe.2 hv.2
    rw [NNReal.coe_mul, Real.coe_toNNReal _ h1.1, ← lt_div_iff₀' hT] at g1
    rw [NNReal.coe_mul, Real.coe_toNNReal _ h2.1, ← div_lt_iff₀' hT] at g2
    have hvI : (v : ℝ) / T p r ∈ Icc (0 : ℝ) 1 := ⟨h1.1.trans g1.le, g2.le.trans h2.2⟩
    have hvT : v ≤ T p r := (div_le_one hT).1 hvI.2
    have h3 := hm h1 hvI g1.le
    have h4 := hm hvI h2 g2.le
    rw [e1] at h3
    rw [e2] at h4
    refine ⟨σ (φ (v / T p r)), ⟨by linarith, by linarith⟩, W.projected toModel, ?_⟩
    have h5 := hσ.part i0' (hφ.maps hvI) (hφ.maps hvI).1
    rw [hσ.zero] at h5
    rw [h5, ← h.stop hφ hvT hX]
    exact (modelStep 5 X narrow5 hX.sub hX.zero).1 W hW

omit hφ in
/-- **The lifted path at the collision has a band.** -/
theorem exists_band (hd : Dense p r) : ∃ W : BankPair, W.encloses (old p r) := by
  obtain ⟨φ, hφ⟩ := h.exists_clock
  obtain ⟨Z, hZ⟩ := limitStep 5 _ narrow5 (h.fresh hφ hd)
  exact ⟨_, (modelStep 5 (old p r) narrow5 h.old_lift.sub h.old_lift.zero).2 Z hZ⟩

end Good

end IGBlueprint.Lib.N72_3Fin
