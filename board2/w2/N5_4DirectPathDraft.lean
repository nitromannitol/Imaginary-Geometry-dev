import IGBlueprint.Lib.N5_4FirstVisit
import IGBlueprint.Lib.N1_1Lift

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N5_4

open IGBlueprint
open N4_3Rep

local notation "I" => unitInterval

/-- A physical first landing with no earlier real visit gives a direct
landing for the canonical clock-speed curve, with its initial point
excluded from the open arc. -/
theorem direct_landing_path {a : Stage} (hg : a.generated) {J : Set ℝ}
    {T U : Region} {τ : ℝ≥0} {y : ℝ} (hyJ : y ∈ J) (hy0 : y ≠ 0) (he : a.η τ = y)
    (hT : ∀ t ≤ τ, pt (a.η t) ∈ T)
    (hH : ∀ t : ℝ≥0, 0 < t → t < τ → pt (a.η t) ∈ half) :
    ConfinedLanding a.path J T U True := by
  let p := PathMeasurable.raw a
  have hgood := PathMeasurable.good_of_generated hg
  have hp (u : I) : p u = a.fromTime u := by
    change PathMeasurable.raw a u = a.fromTime u
    rw [PathMeasurable.raw_apply,if_pos hgood]
  have hpath : a.path = Curve.ofRaw p := PathMeasurable.path_eq_raw hgood
  let σ : I := ⟨(τ:ℝ)/(1+τ),div_nonneg τ.coe_nonneg (by positivity),
    (N15_1.phi_lt_one τ.coe_nonneg).le⟩
  have hσ1 : (σ : ℝ) < 1 := N15_1.phi_lt_one τ.coe_nonneg
  have hσ : p σ = realPt y := by
    rw [hp,show (σ:ℝ) = (τ:ℝ)/(1+τ) from rfl,N15_1.fromTime_phi,he]
    rfl
  have hp0 : p 0 = pt 0 := by
    rw [hp,N6_2.fromTime_of_lt (show ((0:I):ℝ) < 1 by norm_num)]
    simp [hg.1.1]
  have hne : p σ ≠ p 0 := by
    rw [hσ,hp0]
    intro h
    exact hy0 (by exact_mod_cast OnePoint.coe_injective h)
  have hL : 0 < Curve.clock p 1 := by
    by_contra hn
    have hz := le_antisymm (le_of_not_gt hn) (clock_nonneg p 1)
    have hσz := le_antisymm ((clock_mono p (show σ ≤ 1 from σ.2.2)).trans (le_of_eq hz)) (clock_nonneg p σ)
    exact hne ((eq_of_clock_eq p (show 0 ≤ σ from σ.2.1) (by rw [clock_zero,hσz])).symm)
  let s := Phi p σ
  have hs0 : 0 < (s:ℝ) := by
    by_contra hn
    have hs : s = 0 := Subtype.ext (le_antisymm (le_of_not_gt hn) s.2.1)
    exact hne (eq_of_Phi_eq p hL ((show Phi p σ = 0 from hs).trans (Phi_zero p hL).symm))
  have hrep (u : I) : a.path.rep (Phi p u) = p u := by rw [hpath,N1_1.rep_ofRaw_Phi hL]
  have htσ : N15_1.tau σ = τ := NNReal.eq (by rw [N15_1.coe_tau σ.2.1 hσ1]; exact N15_1.tau_inv τ.coe_nonneg)
  have hpu (u : I) (hu : u < σ) : p u = pt (a.η (N15_1.tau u)) := by
    rw [hp,N6_2.fromTime_of_lt ((show (u:ℝ) < (σ:ℝ) from hu).trans hσ1)]
    rfl
  have earlier {v : ℝ} (hv : v ∈ Ioo 0 (s:ℝ)) : a.path.run v ∈ half := by
    let vI : I := ⟨v,hv.1.le,hv.2.le.trans s.2.2⟩
    obtain ⟨u,hu⟩ := Phi_surj p hL vI
    have huσ : u < σ := by
      by_contra hn
      have h := Phi_mono p (le_of_not_gt hn)
      rw [hu] at h
      exact hv.2.not_ge h
    have hu0 : 0 < (u:ℝ) := by
      by_contra hn
      have he0 : u = 0 := Subtype.ext (le_antisymm (le_of_not_gt hn) u.2.1)
      rw [he0,Phi_zero p hL] at hu
      exact hv.1.ne' (congrArg Subtype.val hu).symm
    have ht0 : 0 < N15_1.tau u := Real.toNNReal_pos.2 (div_pos hu0 (by linarith [((show (u:ℝ) < (σ:ℝ) from huσ).trans hσ1)]))
    have htτ : N15_1.tau u < τ := by
      rw [← htσ]
      exact N15_1.tau_lt u.2.1 huσ hσ1
    rw [N1_2.run_eq_rep a.path vI,← hu,hrep,hpu u huσ]
    exact hH _ ht0 htτ
  refine ⟨(s:ℝ),⟨hs0,s.2.2⟩,?_,?_,?_,?_⟩
  · rw [N1_2.run_eq_rep a.path s,hrep,hσ]
    exact ⟨y,hyJ,rfl⟩
  · rintro _ ⟨v,hv,rfl⟩
    rcases hv.2.lt_or_eq with hl | heq
    · let vI : I := ⟨v,hv.1,hv.2.trans s.2.2⟩
      obtain ⟨u,hu⟩ := Phi_surj p hL vI
      have huσ : u < σ := by
        by_contra hn
        have h := Phi_mono p (le_of_not_gt hn)
        rw [hu] at h
        exact hl.not_ge h
      have htτ : N15_1.tau u ≤ τ := by
        rw [← htσ]
        exact N15_1.tau_le u.2.1 huσ.le hσ1
      rw [N1_2.run_eq_rep a.path vI,← hu,hrep,hpu u huσ]
      exact hT _ htτ
    · rw [heq,N1_2.run_eq_rep a.path s,hrep,hσ]
      change pt (y : ℂ) ∈ T
      rw [← he]
      exact hT τ le_rfl
  · intro v hv hnot
    exact (hnot (earlier hv)).elim
  · intro _
    rintro _ ⟨v,hv,rfl⟩
    exact earlier hv

end IGBlueprint.Lib.N5_4
