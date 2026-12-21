import IGBlueprint.Lib.N24_3CircleLift
import IGBlueprint.Lib.N29_1OldBank
import IGBlueprint.Lib.PlaneTurn

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex
namespace IGBlueprint.Lib.N24_3
open IGBlueprint IGBlueprint.Lib

/-- At an ordinary seed, the exact reciprocal Poisson means on
matched unmarked bank intervals differ by minus chi times the
difference of the circle angle lifts. This uses the complete force
jump, including the nonzero ordinary weight 2-k. -/
theorem ordinary_circle_bank_difference {k U X U' X' θ θ' : ℝ}
    (hk : flowing k) (hX : X∈Icc 0 fullTurn) (hX' : X'∈Icc 0 fullTurn)
    (hθ : θ+U∈Ioo 0 fullTurn) (hθ' : θ'+U'∈Ioo 0 fullTurn)
    (hn : θ+U≠fullTurn-X) (hn' : θ'+U'≠fullTurn-X')
    (hside : θ+U<fullTurn-X ↔ θ'+U'<fullTurn-X') :
    let p := Seed.flow k 0 0
    (CircleWord.reciprocal (-U') (-(U'+X')) p.ρ).harmonic p.q p.C (cis θ')-
      (CircleWord.reciprocal (-U) (-(U+X)) p.ρ).harmonic p.q p.C (cis θ)
      = -chi k*(θ'-θ) := by
  dsimp
  let p := Seed.flow k 0 0
  have hp := PlaneTurn.flow_good hk
  have h1 := N29_1.reciprocal_boundary_mean hp U X hX hθ hn
  have h2 := N29_1.reciprocal_boundary_mean hp U' X' hX' hθ' hn'
  have hr : p.r/fullTurn=chi k := by
    have h := PlaneTurn.flow_turn hk.1
    change fullTurn*chi k=p.r at h
    rw [←h,mul_comm,mul_div_cancel_right₀ _ (by unfold fullTurn;positivity : fullTurn≠0)]
  simp only [add_sub_cancel_right] at h1 h2
  change (CircleWord.reciprocal (-U') (-(U'+X')) p.ρ).harmonic p.q p.C (cis θ')-
    (CircleWord.reciprocal (-U) (-(U+X)) p.ρ).harmonic p.q p.C (cis θ)
      = -chi k*(θ'-θ)
  rw [h1,h2,hr]
  by_cases h : θ+U<fullTurn-X
  · simp only [if_pos h,if_pos (hside.mp h)];ring
  · simp only [if_neg h,if_neg (fun hh=>h (hside.mpr hh))];ring

/-- At an unmarked point of the reflected reciprocal collar the
regular physical means match exactly when their logarithm lifts
obey the chain rule. The two logarithmic correction terms and the
Poisson-word slope cancel the oriented derivative argument. -/
theorem ordinary_bank_chain_cancellation {k θ θ' m m' Q Q' L L' a b : ℝ}
    (hmean : m'-m=-chi k*(θ'-θ))
    (hlogQ : Q'-Q=b+(θ'-θ))
    (hlogL : L'-L=2*b+2*(θ'-θ)-(θ'-θ)-a) :
    m'+2*chi k*Q'-chi k*L'-(m+2*chi k*Q-chi k*L)=chi k*a := by
  calc
    _=(m'-m)+2*chi k*(Q'-Q)-chi k*(L'-L) := by ring
    _=chi k*a := by rw [hmean,hlogQ,hlogL];ring

end IGBlueprint.Lib.N24_3
