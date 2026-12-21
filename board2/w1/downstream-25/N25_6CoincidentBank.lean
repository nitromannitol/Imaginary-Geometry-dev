import IGBlueprint.Lib.N25_6CollarPhaseOrder
import IGBlueprint.Lib.N25_6AbsoluteChartLift

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex
open scoped Real
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib N29_1

/-- Coincident driver and force at the zero end of the separator.
The right bank retains its ordinary value, while the left bank
has the additional force-height jump. -/
theorem coincident_zero_bank {k U δ : ℝ} (hk : flowing k)
    (hδ : δ+U∈Ioo (-fullTurn) 0∨δ+U∈Ioo 0 fullTurn) :
    let p := Seed.flow k 0 0
    (CircleWord.reciprocal (-U) (-U) p.ρ).harmonic k p.C (cis δ)=
      -chi k*δ+π*chi k/2+
        (if 0<δ+U then lam k else -(p.ρ+1)*lam k) := by
  intro p
  have hp:=ordinary_seed_good hk
  have hk0:=hp.1
  have hfull : 0<fullTurn:=by unfold fullTurn;positivity
  have hr : p.r=fullTurn*chi k := by
    have he:=(div_eq_iff (N4_3.lam_pos hk0).ne').1 (N4_3.period_div_lam hk0)
    unfold p Seed.flow Seed.r
    simp only [mul_zero,zero_div,add_zero]
    rw [show 2-k+2=4-k by ring,←he];rfl
  have hcoef : p.r/fullTurn=chi k:=by rw [hr];field_simp [hfull.ne']
  have hC : p.C=π*chi k/2-p.ρ*lam k/2 := by unfold Seed.C Seed.σ lam p;ring
  have hr' : p.r=(p.ρ+2)*lam k:=rfl
  have hrr : fullTurn*chi k=(p.ρ+2)*lam k:=hr.symm.trans hr'
  have hX : (0:ℝ)∈Icc 0 fullTurn:=⟨le_rfl,hfull.le⟩
  rcases hδ with hn|hpos
  · have hgap : δ+U+fullTurn∈Ioo 0 fullTurn:=⟨by linarith [hn.1],by linarith [hn.2]⟩
    have hm:=reciprocal_boundary_mean hp U 0 hX hgap (by simpa using hgap.2.ne)
    rw [add_zero,sub_zero,show δ+U+fullTurn-U=δ+fullTurn by ring,
      N21_2.cis_add,show cis fullTurn=1 by unfold fullTurn;simpa using N21_2.cis_int 1,
      mul_one,if_pos hgap.2,hcoef,hC,hr'] at hm
    change (CircleWord.reciprocal (-U) (-U) p.ρ).harmonic p.q p.C (cis δ)=_
    rw [hm,if_neg (not_lt_of_gt hn.2)]
    linear_combination -hrr
  · have hm:=reciprocal_boundary_mean hp U 0 hX hpos (by simpa using hpos.2.ne)
    rw [add_zero,sub_zero,show δ+U-U=δ by ring,if_pos hpos.2,hcoef,hC,hr'] at hm
    change (CircleWord.reciprocal (-U) (-U) p.ρ).harmonic p.q p.C (cis δ)=_
    rw [hm,if_pos hpos.1];ring

/-- Coincidence at the other end of the separator exchanges the
exceptional bank. The left bank keeps its ordinary value. -/
theorem coincident_full_bank {k U δ : ℝ} (hk : flowing k)
    (hδ : δ+U∈Ioo (-fullTurn) 0∨δ+U∈Ioo 0 fullTurn) :
    let p := Seed.flow k 0 0
    (CircleWord.reciprocal (-U) (-(U+fullTurn)) p.ρ).harmonic k p.C (cis δ)=
      -chi k*δ+π*chi k/2+
        (if 0<δ+U then (p.ρ+1)*lam k else -lam k) := by
  intro p
  have hp:=ordinary_seed_good hk
  have hk0:=hp.1
  have hfull : 0<fullTurn:=by unfold fullTurn;positivity
  have hr : p.r=fullTurn*chi k := by
    have he:=(div_eq_iff (N4_3.lam_pos hk0).ne').1 (N4_3.period_div_lam hk0)
    unfold p Seed.flow Seed.r
    simp only [mul_zero,zero_div,add_zero]
    rw [show 2-k+2=4-k by ring,←he];rfl
  have hcoef : p.r/fullTurn=chi k:=by rw [hr];field_simp [hfull.ne']
  have hC : p.C=π*chi k/2-p.ρ*lam k/2 := by unfold Seed.C Seed.σ lam p;ring
  have hr' : p.r=(p.ρ+2)*lam k:=rfl
  have hrr : fullTurn*chi k=(p.ρ+2)*lam k:=hr.symm.trans hr'
  have hX : fullTurn∈Icc 0 fullTurn:=⟨hfull.le,le_rfl⟩
  rcases hδ with hn|hpos
  · have hgap : δ+U+fullTurn∈Ioo 0 fullTurn:=⟨by linarith [hn.1],by linarith [hn.2]⟩
    have hm:=reciprocal_boundary_mean hp U fullTurn hX hgap (by simpa using hgap.1.ne')
    rw [sub_self,show δ+U+fullTurn-U=δ+fullTurn by ring,
      N21_2.cis_add,show cis fullTurn=1 by unfold fullTurn;simpa using N21_2.cis_int 1,
      mul_one,if_neg (not_lt_of_ge hgap.1.le),hcoef,hC,hr'] at hm
    change (CircleWord.reciprocal (-U) (-(U+fullTurn)) p.ρ).harmonic p.q p.C (cis δ)=_
    rw [hm,if_neg (not_lt_of_gt hn.2)]
    linear_combination -hrr
  · have hm:=reciprocal_boundary_mean hp U fullTurn hX hpos (by simpa using hpos.1.ne')
    rw [sub_self,show δ+U-U=δ by ring,if_neg (not_lt_of_ge hpos.1.le),hcoef,hC,hr'] at hm
    change (CircleWord.reciprocal (-U) (-(U+fullTurn)) p.ρ).harmonic p.q p.C (cis δ)=_
    rw [hm,if_pos hpos.1];ring

/-- A common additive lift shift cannot hide a coincident force
jump when the two required ordinary bank heights both hold. -/
theorem coincident_calibration_zero {k c : ℝ} (hk : flowing k)
    (hRight : lam k-chi k*c=lam k)
    (hLeft : -((Seed.flow k 0 0).ρ+1)*lam k-chi k*c= -lam k) :
    c=0∧(Seed.flow k 0 0).ρ=0 := by
  have hλ := N4_3.lam_pos hk.1
  have hP := (div_eq_iff hλ.ne').1 (N4_3.period_div_lam hk.1)
  have hχ : 0<chi k := by
    unfold period at hP
    by_contra! h
    have hn:=mul_nonpos_of_nonneg_of_nonpos (show 0≤2*π by positivity) h
    have hp:=mul_pos (sub_pos.2 hk.2) hλ
    linarith
  have hc : c=0 := (mul_eq_zero.1 (show chi k*c=0 by linarith)).resolve_left hχ.ne'
  rw [hc,mul_zero,sub_zero] at hLeft
  exact ⟨hc,(mul_eq_zero.1 (show (Seed.flow k 0 0).ρ*lam k=0 by
    linear_combination -hLeft)).resolve_right hλ.ne'⟩

theorem coincident_calibration_full {k c : ℝ} (hk : flowing k)
    (hRight : ((Seed.flow k 0 0).ρ+1)*lam k-chi k*c=lam k)
    (hLeft : -lam k-chi k*c= -lam k) :
    c=0∧(Seed.flow k 0 0).ρ=0 := by
  have hλ := N4_3.lam_pos hk.1
  have hP := (div_eq_iff hλ.ne').1 (N4_3.period_div_lam hk.1)
  have hχ : 0<chi k := by
    unfold period at hP
    by_contra! h
    have hn:=mul_nonpos_of_nonneg_of_nonpos (show 0≤2*π by positivity) h
    have hp:=mul_pos (sub_pos.2 hk.2) hλ
    linarith
  have hc : c=0 := (mul_eq_zero.1 (show chi k*c=0 by linarith)).resolve_left hχ.ne'
  rw [hc,mul_zero,sub_zero] at hRight
  exact ⟨hc,(mul_eq_zero.1 (show (Seed.flow k 0 0).ρ*lam k=0 by
    linear_combination hRight)).resolve_right hλ.ne'⟩

end IGBlueprint.Lib.N25_6
