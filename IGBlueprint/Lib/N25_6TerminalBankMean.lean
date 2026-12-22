import IGBlueprint.Lib.N25_6CollarLift
import IGBlueprint.Lib.N25_6ProperSeed
import IGBlueprint.Lib.N29_1HarmonicBank

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex
open scoped Real
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib N29_1

/-- Exact ordinary flow bank heights in the absolute disk argument,
on the two adjacent unforced sides of a separated reciprocal mark. -/
theorem flow_bank_right {k U X δ : ℝ} (hk : flowing k)
    (hX : X∈Ioo 0 fullTurn) (hδ : δ+U∈Ioo 0 (fullTurn-X)) :
    let p := Seed.flow k 0 0
    (CircleWord.reciprocal (-U) (-(U+X)) p.ρ).harmonic k p.C (cis δ)
      = -chi k*δ+π*chi k/2+lam k := by
  intro p
  have hp := ordinary_seed_good hk
  have hk0 := hp.1
  have hgap : δ+U∈Ioo 0 fullTurn := ⟨hδ.1,by linarith [hδ.2,hX.1]⟩
  have hm:=reciprocal_boundary_mean hp U X (Ioo_subset_Icc_self hX) hgap hδ.2.ne
  rw [show δ+U-U=δ by ring,if_pos hδ.2] at hm
  have hr : p.r=fullTurn*chi k := by
    have he:=(div_eq_iff (N4_3.lam_pos hk0).ne').1 (N4_3.period_div_lam hk0)
    unfold p Seed.flow Seed.r
    simp only [mul_zero,zero_div,add_zero]
    rw [show 2-k+2=4-k by ring]
    exact he.symm
  have hturn : fullTurn≠0:=by unfold fullTurn;positivity
  have hcoef : p.r/fullTurn=chi k:=by rw [hr];field_simp
  rw [hcoef] at hm
  change (CircleWord.reciprocal (-U) (-(U+X)) p.ρ).harmonic p.q p.C (cis δ)=_
  rw [hm]
  have hC : p.C=π*chi k/2-p.ρ*lam k/2 := by
    unfold Seed.C Seed.σ lam InteractingSLE.sleLambda p
    simp only [Seed.flow]
    ring
  have hr' : p.r=(p.ρ+2)*lam k:=rfl
  rw [hC,hr'];ring

theorem flow_bank_left {k U X δ : ℝ} (hk : flowing k)
    (hX : X∈Ioo 0 fullTurn) (hδ : δ+U∈Ioo (-X) 0) :
    let p := Seed.flow k 0 0
    (CircleWord.reciprocal (-U) (-(U+X)) p.ρ).harmonic k p.C (cis δ)
      = -chi k*δ+π*chi k/2-lam k := by
  intro p
  have hp := ordinary_seed_good hk
  have hk0 := hp.1
  have hgap : δ+U+fullTurn∈Ioo 0 fullTurn := ⟨by linarith [hδ.1,hX.2],by linarith [hδ.2]⟩
  have hside : fullTurn-X<δ+U+fullTurn := by linarith [hδ.1]
  have hm:=reciprocal_boundary_mean hp U X (Ioo_subset_Icc_self hX) hgap hside.ne'
  rw [show δ+U+fullTurn-U=δ+fullTurn by ring,if_neg (not_lt_of_gt hside),
    N21_2.cis_add,show cis fullTurn=1 by unfold fullTurn;simpa using N21_2.cis_int 1,mul_one] at hm
  have hr : p.r=fullTurn*chi k := by
    have he:=(div_eq_iff (N4_3.lam_pos hk0).ne').1 (N4_3.period_div_lam hk0)
    unfold p Seed.flow Seed.r
    simp only [mul_zero,zero_div,add_zero]
    rw [show 2-k+2=4-k by ring]
    exact he.symm
  have hturn : fullTurn≠0:=by unfold fullTurn;positivity
  have hcoef : p.r/fullTurn=chi k:=by rw [hr];field_simp
  rw [hcoef] at hm
  change (CircleWord.reciprocal (-U) (-(U+X)) p.ρ).harmonic p.q p.C (cis δ)=_
  rw [hm]
  have hC : p.C=π*chi k/2-p.ρ*lam k/2 := by
    unfold Seed.C Seed.σ lam InteractingSLE.sleLambda p
    simp only [Seed.flow]
    ring
  have hr' : p.r=(p.ρ+2)*lam k:=rfl
  have hrr : fullTurn*chi k=(p.ρ+2)*lam k:=hr.symm.trans hr'
  rw [hC,hr']
  have hl : lam k=π*(√(Seed.flow k 0 0).q)⁻¹ := by
    show lam k=π*(√k)⁻¹
    unfold lam InteractingSLE.sleLambda
    rw [div_eq_mul_inv]
  linear_combination -hrr - p.ρ*hl

end IGBlueprint.Lib.N25_6
