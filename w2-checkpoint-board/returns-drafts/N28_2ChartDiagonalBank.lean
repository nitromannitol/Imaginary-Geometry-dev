import IGBlueprint.Lib.N28_2ChartLogSecants

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N28_2
open IGBlueprint N29_1

/-- The carried real log-coordinate diagonal and the two exponential
phases give exactly the prescribed physical derivative argument.
The initial absolute marked-coordinate comparison fixes the full
turn before continuation along the live path. -/
theorem chart_diagonal_bank {I : Set ℝ} (hI : IsPreconnected I) (hIn : I.Nonempty)
    (hDown : ∀ t∈I,Iic t⊆I) {U : Set ℂ} (hU : IsOpen U) {x : ℂ}
    {F Φ : ℂ→ℂ} (hF : DifferentiableOn ℂ F U)
    (hΦ : DifferentiableOn ℂ Φ {z|Complex.exp z+x∈U})
    (hExp : ∀ z,Complex.exp z+x∈U→Complex.exp (Φ z)=F (Complex.exp z+x)-F x)
    {a : ℝ→ℂ} (ha : ContinuousOn a I) (haU : MapsTo (fun t=>Complex.exp (a t)+x) I U)
    {α : ℂ→ℝ} (hα : Lift U F α) {L : ℝ→ℝ→ℝ}
    (hL : ContinuousOn (Function.uncurry L) (I×ˢI))
    (hArg : ∀ s∈I,ArgOf (L s s) (deriv Φ (a s)))
    (hEarlyL : ∀ᶠ s in atBot,|L s s|<Real.pi/2)
    (hEarlyMark : ∀ᶠ s in atBot,|(Φ (a s)).im-(a s).im-α (Complex.exp (a s)+x)|<Real.pi/2) :
    ∀ s∈I,L s s+(Φ (a s)).im-(a s).im=α (Complex.exp (a s)+x) := by
  let P := fun u=>Complex.exp (a u)+x
  let A := fun u=>L u u+(Φ (a u)).im-(a u).im
  let B := fun u=>α (P u)
  let V := {z : ℂ|Complex.exp z+x∈U}
  have hV : IsOpen V := hU.preimage (Complex.continuous_exp.add continuous_const)
  have hPa : ContinuousOn P I := (Complex.continuous_exp.comp_continuousOn ha).add continuousOn_const
  have hDiag : MapsTo (fun s : ℝ=>(s,s)) I (I×ˢI) := fun s hs=>⟨hs,hs⟩
  have hAc : ContinuousOn A I := ((hL.comp (continuous_id.prodMk continuous_id).continuousOn hDiag).add
    (Complex.continuous_im.comp_continuousOn (hΦ.continuousOn.comp ha haU))).sub
      (Complex.continuous_im.comp_continuousOn ha)
  have hBc : ContinuousOn B I := hα.1.comp hPa haU
  have hargs (u : ℝ) (hu : u∈I) : ArgOf (A u) (deriv F (P u)) ∧ ArgOf (B u) (deriv F (P u)) := by
    have hEq : (fun z=>Complex.exp (Φ z))=ᶠ[𝓝 (a u)] fun z=>F (Complex.exp z+x)-F x := by
      filter_upwards [hV.mem_nhds (haU hu)] with z hz
      exact hExp z hz
    have hD1 := (Complex.hasDerivAt_exp (Φ (a u))).comp (a u)
      (hΦ.differentiableAt (hV.mem_nhds (haU hu))).hasDerivAt
    have hD2 := ((hF.differentiableAt (hU.mem_nhds (haU hu))).hasDerivAt.comp (a u)
      ((Complex.hasDerivAt_exp (a u)).add_const x)).sub_const (F x)
    have hChain : Complex.exp (Φ (a u))*deriv Φ (a u)=deriv F (P u)*Complex.exp (a u) :=
      hD1.unique (hD2.congr_of_eventuallyEq hEq)
    have hPhase := argOf_exp_im (Φ (a u)-a u)
    have hProd := argOf_product (hArg u hu) hPhase
    rw [Complex.sub_im,Complex.exp_sub] at hProd
    have hMul : deriv Φ (a u)*(Complex.exp (Φ (a u))/Complex.exp (a u))=deriv F (P u) := by
      -- Rearrange the exact chain identity.
      rw [mul_div_assoc,mul_comm (deriv Φ (a u)),hChain,mul_div_cancel_right₀ _ (Complex.exp_ne_zero _)]
    rw [hMul] at hProd
    exact ⟨by simpa [A,sub_eq_add_neg,add_assoc] using hProd,hα.2 _ (haU hu)⟩
  obtain ⟨t,ht⟩ := hIn
  obtain ⟨u,hu,h1,h2⟩ := ((eventually_le_atBot t).and (hEarlyL.and hEarlyMark)).exists
  have huI := hDown t ht hu
  have hClose : |A u-B u|<fullTurn := by
    have h₁ := abs_lt.1 h1
    have h₂ := abs_lt.1 h2
    dsimp [A,B,P]
    rw [abs_lt]
    unfold fullTurn
    constructor <;> linarith [Real.pi_pos]
  have hZero := arg_close_eq (hargs u huI).1 (hargs u huI).2 hClose
  intro s hs
  have he := arg_lifts_sub_const hI hAc hBc hargs hs huI
  change A s=B s
  linarith

end IGBlueprint.Lib.N28_2
