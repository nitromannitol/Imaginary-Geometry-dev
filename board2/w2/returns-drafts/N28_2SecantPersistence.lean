import IGBlueprint.Lib.N28_2LocalRuleTransport
import IGBlueprint.Lib.N29_1Secants

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N28_2
open IGBlueprint N29_1

/-- On two matching simple time intervals the difference of the
actual lifted secants is constant. One weighted bank identity
therefore identifies the weighted secants across the entire local
interval, including pairs crossing a joining time. -/
theorem weighted_secants_persist {a b : Passage} {k r t u v : ℝ} {R : ℝ → ℝ}
    (hR : ContinuousOn R (Icc r t)) (hRm : StrictMonoOn R (Icc r t))
    (hRI : MapsTo R (Icc r t) (Icc u v))
    (hpos : ∀ x∈Icc r t,b.pos (R x)=a.pos x)
    (ha : liftedSecants (Icc r t) a.pos a.arg)
    (hb : liftedSecants (Icc u v) b.pos b.arg)
    {x y : ℝ} (hx : x∈Icc r t) (hy : y∈Icc r t) (hxy : x<y)
    (hbank : a.offset+chi k*a.arg x y=b.offset+chi k*b.arg (R x) (R y)) :
    ∀ z∈Icc r t, ∀ w∈Icc r t, z<w →
      a.offset+chi k*a.arg z w=b.offset+chi k*b.arg (R z) (R w) := by
  let D := secantDomain (Icc r t)
  let F := fun p : ℝ × ℝ => (R p.1,R p.2)
  have hFD : MapsTo F D (secantDomain (Icc u v)) :=
    fun p hp => ⟨hRI hp.1,hRI hp.2.1,hRm hp.1 hp.2.1 hp.2.2⟩
  have hFc : ContinuousOn F D := (hR.comp continuous_fst.continuousOn (fun p hp => hp.1)).prodMk
    (hR.comp continuous_snd.continuousOn (fun p hp => hp.2.1))
  let δ := fun p : ℝ × ℝ => a.arg p.1 p.2-b.arg (R p.1) (R p.2)
  have hδc : ContinuousOn δ D := ha.1.sub (hb.1.comp hFc hFD)
  have hδint (p : ℝ × ℝ) (hp : p∈D) : ∃ j : ℤ, δ p=j*fullTurn := by
    have h₁ := ha.2 p hp
    have h₂ := hb.2 (F p) (hFD hp)
    change ArgOf (b.arg (R p.1) (R p.2)) (b.pos (R p.2)-b.pos (R p.1)) at h₂
    rw [hpos p.2 hp.2.1,hpos p.1 hp.1] at h₂
    have hcis : cis (a.arg p.1 p.2)=cis (b.arg (R p.1) (R p.2)) := by
      apply mul_left_cancel₀ (show (‖a.pos p.2-a.pos p.1‖:ℂ) ≠ 0 from by exact_mod_cast norm_ne_zero_iff.2 h₁.1)
      exact h₁.2.symm.trans h₂.2
    unfold cis at hcis
    obtain ⟨j,hj⟩ := Complex.exp_eq_exp_iff_exists_int.1 hcis
    refine ⟨j,?_⟩
    have hh := congrArg Complex.im hj
    simp [Complex.mul_im] at hh
    unfold δ fullTurn
    linarith
  have hDpre : IsPreconnected D := by
    apply Convex.isPreconnected
    intro P hP Q hQ α β hα hβ hsum
    refine ⟨?_,?_,?_⟩
    · exact (convex_Icc r t) hP.1 hQ.1 hα hβ hsum
    · exact (convex_Icc r t) hP.2.1 hQ.2.1 hα hβ hsum
    · change α*P.1+β*Q.1<α*P.2+β*Q.2
      rcases eq_or_lt_of_le hα with h|h
      · have hβ' : 0<β := by linarith
        simpa [← h] using mul_lt_mul_of_pos_left hQ.2.2 hβ'
      · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hP.2.2 h)
          (mul_le_mul_of_nonneg_left hQ.2.2.le hβ)
  intro z hz w hw hzw
  have hconstant := connected_turn_constant hDpre hδc hδint
    (show (x,y)∈D from ⟨hx,hy,hxy⟩) (show (z,w)∈D from ⟨hz,hw,hzw⟩)
  change a.arg x y-b.arg (R x) (R y)=a.arg z w-b.arg (R z) (R w) at hconstant
  linear_combination hbank-chi k*hconstant

end IGBlueprint.Lib.N28_2
