import IGBlueprint.Lib.N27_5OpeningLogLift
import IGBlueprint.Lib.N27_5ConicCalibration
import IGBlueprint.Lib.N29_1HarmonicBank
import IGBlueprint.Lib.N4_3

/-! The ordinary physical opening is the actual reciprocal disk
mean with its literal derivative argument. The two free flanks
have heights -λ and +λ even though the ordinary radial force
weight is 2-k. The calculation keeps the lifted angular branch
on the negative flank, including its whole-turn correction. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex
open scoped Real Classical

namespace IGBlueprint.Lib.N27_5OrdinaryOpeningMean

theorem ordinary_seed_good {k : ℝ} (hk : flowing k) : (Seed.flow k 0 0).good := by
  refine ⟨hk.1,?_⟩
  simp only [Seed.flow,mul_zero,zero_div,add_zero]
  linarith [hk.2]

theorem ordinary_seed_turn {k : ℝ} (hk : 0<k) :
    fullTurn*chi k=(Seed.flow k 0 0).r := by
  have h := (div_eq_iff (N4_3.lam_pos hk).ne').1 (N4_3.period_div_lam hk)
  change fullTurn*chi k=(4-k)*lam k at h
  rw [h]
  unfold Seed.r Seed.flow
  simp <;> ring

theorem ordinary_coeff {k : ℝ} (hk : 0<k) :
    let p := Seed.flow k 0 0
    p.A=0 ∧ p.a=2*chi k ∧ p.r/fullTurn=chi k ∧ p.b=0 := by
  intro p
  have hT : fullTurn*chi k=p.r := ordinary_seed_turn hk
  have hr : p.r/fullTurn=chi k := by
    rw [←hT,mul_comm,mul_div_cancel_right₀ _ (by unfold fullTurn;positivity : fullTurn≠0)]
  have hA : p.A=0 := by
    change p.r/fullTurn-chi k=0
    rw [hr,sub_self]
  exact ⟨hA,by unfold Seed.a;rw [hA,add_zero];rfl,hr,rfl⟩

/-- In the actual physical exterior, the ordinary mean minus its
composite derivative lift is exactly the unshifted opening
prescription. The angle label is a separate constant in the
physical translation of the grounded record. -/
theorem ordinary_exterior {k : ℝ} (hk : flowing k) (e : PlaneRay) (s : ℝ)
    (o : Opening) (ho : o.a=e.lifted (Seed.flow k 0 0).ρ s)
    {z w : ℂ} (hz : z∈e.exterior s) (hJ : e.jCoord s z=o.f w) :
    let p := Seed.flow k 0 0
    let Q := e.extLog s (fun x=>x*e.jCoord s x/Real.exp s) z
    let L := e.extLog s (fun x=>-x^2*deriv (e.jCoord s) x/Real.exp s) z
    let b := 2*Q.im-L.im-π-2*(o.lift w).im+(o.dlift w).im
    e.mean p s z-chi k*b=o.a.harmonic p.q p.C (o.f w)+o.correction p.q p.b w := by
  intro p Q L b
  obtain ⟨_,ha,_,hb⟩ := ordinary_coeff hk.1
  have hS : o.a.strength p.q=p.a := by
    rw [ho]
    exact N27_5ConicCalibration.reciprocal_strength p (ordinary_seed_good hk) e s
  unfold PlaneRay.mean PlaneRay.extMean PlaneRay.chartTerm Opening.correction
  rw [if_pos hz,←ho,hJ,hS]
  change o.a.harmonic p.q p.C (o.f w)+
      (p.a*Q.im-p.σ*L.im+p.b*Q.re+p.b*s-π*p.σ)-chi k*b=_
  rw [ha,hb,show p.σ=chi k from rfl]
  dsimp [b]
  ring

/-- On a free ordinary flank, the corrected disk bank reading
has the literal chordal height. The negative flank lies in the
preceding lifted angular interval and therefore carries the
whole-turn correction. -/
theorem ordinary_real_height {k U X θ : ℝ} (hk : flowing k)
    (hX : X∈Ioo 0 fullTurn) (right : Bool)
    (hθ : if right then θ+U∈Ioo 0 (fullTurn-X) else θ+U∈Ioo (-X) 0) :
    let p := Seed.flow k 0 0
    (CircleWord.reciprocal (-U) (-(U+X)) p.ρ).harmonic p.q p.C (cis θ)+
      2*chi k*θ-chi k*(θ+π/2)=(if right then lam k else -lam k) := by
  intro p
  obtain ⟨_,_,hr,_⟩ := ordinary_coeff hk.1
  have hBase : p.C+p.r/2-chi k*π/2=lam k := by
    unfold Seed.C Seed.r
    change π*chi k/2-p.ρ*π/(2*Real.sqrt k)+(p.ρ+2)*lam k/2-chi k*π/2=lam k
    rw [show lam k=π/Real.sqrt k from rfl]
    ring
  have hTurn : p.ρ*π/Real.sqrt k-chi k*fullTurn= -2*lam k := by
    have hT : fullTurn*chi k=(p.ρ+2)*lam k := ordinary_seed_turn hk.1
    rw [show p.ρ*π/Real.sqrt k=p.ρ*lam k by rw [show lam k=π/Real.sqrt k from rfl];ring]
    linarith
  have hp := ordinary_seed_good hk
  have hX' : X∈Icc 0 fullTurn := ⟨hX.1.le,hX.2.le⟩
  cases right
  · simp only [Bool.false_eq_true,if_false] at hθ ⊢
    have hGap : θ+U+fullTurn∈Ioo 0 fullTurn := by constructor <;> linarith [hθ.1,hθ.2,hX.2]
    have hSide : fullTurn-X<θ+U+fullTurn := by linarith [hθ.1]
    have h := N29_1.reciprocal_boundary_mean hp U X hX' hGap hSide.ne'
    have he : cis (θ+U+fullTurn-U)=cis θ := by
      rw [show θ+U+fullTurn-U=θ+fullTurn by ring,N21_2.cis_add,
        show cis fullTurn=1 by unfold fullTurn;simpa using N21_2.cis_int 1,mul_one]
    rw [he,show θ+U+fullTurn-U=θ+fullTurn by ring,hr,if_neg (not_lt_of_gt hSide)] at h
    rw [h]
    linarith
  · simp only [if_true] at hθ ⊢
    have hGap : θ+U∈Ioo 0 fullTurn := ⟨hθ.1,by linarith [hθ.2,hX.1]⟩
    have h := N29_1.reciprocal_boundary_mean hp U X hX' hGap hθ.2.ne
    rw [add_sub_cancel_right,hr,if_pos hθ.2,add_zero] at h
    rw [h]
    linarith

/-- Full approach continuity of the corrected disk prescription
at a real point distinct from the original driver and force
marks. The real value from ordinary_real_height can therefore be
used for the actual field flank limit. -/
theorem corrected_mean_continuous {o : Opening} {p : Seed} {x : ℝ} {θ : ℝ}
    (hF : ContinuousAt o.f (x:ℂ)) (hL : ContinuousAt o.lift (x:ℂ))
    (hD : ContinuousAt o.dlift (x:ℂ))
    (hθ : o.f x=cis θ) (hw : cis θ≠cis o.a.w)
    (hv : ∀ i,cis θ≠cis (o.a.v i)) :
    ContinuousAt (fun z=>o.a.harmonic p.q p.C (o.f z)+o.correction p.q p.b z) (x:ℂ) := by
  have hh : ContinuousAt (o.a.harmonic p.q p.C) (o.f x) := by
    rw [hθ]
    exact N29_1.harmonic_continuousAt_cis _ _ _ _ hw hv
  unfold Opening.correction
  exact (hh.comp hF).add ((((continuous_im.continuousAt.comp hL).const_mul _).add
    ((continuous_re.continuousAt.comp hL).const_mul _)).sub
      ((continuous_im.continuousAt.comp hD).const_mul _))

end IGBlueprint.Lib.N27_5OrdinaryOpeningMean

#print axioms IGBlueprint.Lib.N27_5OrdinaryOpeningMean.ordinary_exterior
#print axioms IGBlueprint.Lib.N27_5OrdinaryOpeningMean.ordinary_real_height
#print axioms IGBlueprint.Lib.N27_5OrdinaryOpeningMean.corrected_mean_continuous
