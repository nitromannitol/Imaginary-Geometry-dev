import IGBlueprint.Lib.N27_5OpeningLogLift
import IGBlueprint.Lib.N27_5OldBankSecant
import IGBlueprint.Lib.N27_5BankMeanRead

/-! Transport the calibrated log-plane secants through the original
opening and the literal exponential turn. Both real bank orientations
retain the same chart derivative lift and their true directed offset. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped Real

namespace IGBlueprint.Lib.N27_5BankCarry
open N27_5LogExterior N27_5OpeningLogLift N29_1

/-- The composed physical pair lift has the actual joint access limit:
opening turn, normalized log-exterior turn, literal exponential turn,
and the absolute deck contribution. -/
theorem physical_pair_tendsto {e : PlaneRay} {s : ℝ} {U : Set ℂ} (W : ℂ→ℂ)
    {p q x y v w : ℂ}
    (hp : Tendsto W (𝓝[U] p) (𝓝[RightHalf] x))
    (hq : Tendsto W (𝓝[U] q) (𝓝[RightHalf] y))
    (hx : Tendsto (Psi e s) (𝓝[RightHalf] x) (𝓝 v))
    (hy : Tendsto (Psi e s) (𝓝[RightHalf] y) (𝓝 w))
    {A L : ℂ→ℂ→ℝ} {a b : ℝ}
    (hA : Tendsto (Function.uncurry A) (𝓝[U×ˢ U] (p,q)) (𝓝 a))
    (hL : Tendsto (Function.uncurry L) (𝓝[RightHalf×ˢ RightHalf] (x,y)) (𝓝 b))
    {c : ℂ} {r : ℝ} (hv : v∈ball c r) (hw : w∈ball c r)
    (hE : ContinuousOn (Function.uncurry expTurn) (ball c r×ˢ ball c r)) (j : ℤ) :
    Tendsto (fun z : ℂ×ℂ=>A z.1 z.2+L (W z.1) (W z.2)+
      expTurn (Psi e s (W z.1)) (Psi e s (W z.2))+(j:ℝ)*fullTurn)
      (𝓝[U×ˢ U] (p,q)) (𝓝 (a+b+expTurn v w+(j:ℝ)*fullTurn)) := by
  have hfst : Tendsto Prod.fst (𝓝[U×ˢ U] (p,q)) (𝓝[U] p) := by rw [nhdsWithin_prod_eq];exact tendsto_fst
  have hsnd : Tendsto Prod.snd (𝓝[U×ˢ U] (p,q)) (𝓝[U] q) := by rw [nhdsWithin_prod_eq];exact tendsto_snd
  have hW : Tendsto (fun z : ℂ×ℂ=>(W z.1,W z.2)) (𝓝[U×ˢ U] (p,q))
      (𝓝[RightHalf×ˢ RightHalf] (x,y)) := by
    rw [nhdsWithin_prod_eq]
    exact (hp.comp hfst).prodMk (hq.comp hsnd)
  have hG : Tendsto (fun z : ℂ×ℂ=>(Psi e s (W z.1),Psi e s (W z.2))) (𝓝[U×ˢ U] (p,q)) (𝓝 (v,w)) := by
    rw [nhds_prod_eq]
    exact (hx.comp (hp.comp hfst)).prodMk (hy.comp (hq.comp hsnd))
  have hEt := (hE.continuousAt ((isOpen_ball.prod isOpen_ball).mem_nhds ⟨hv,hw⟩)).tendsto.comp hG
  exact ((hA.add (hL.comp hW)).add hEt).add_const _

/-- The actual projected ordered secant differs from the chart's
normalized physical turn by zero or by π, according to the direction
of the two log accesses. The whole-turn contribution cancels exactly. -/
theorem projected_secant_minus_turn {u v x y : ℂ} {b B C : ℝ} (j : ℤ)
    (hlog : b=Complex.arg (y-x)+B)
    (hturn : C= -(π/2)+B+expTurn u v+(j:ℝ)*fullTurn) :
    b+expTurn (deck j u) (deck j v)-C=Complex.arg (y-x)+π/2 := by
  rw [expTurn_deck,hlog,hturn]
  ring

/-- On the real opening base the direction of the log access secant
is determined by the actual strictly increasing opening angle. -/
theorem opening_access_arg (o : Opening) {J : Set ℝ}
    (hRe : ∀ x∈J,(o.lift (x:ℂ)).re=0)
    (hIm : StrictMonoOn (fun x : ℝ=>(o.lift (x:ℂ)).im) J)
    {x y : ℝ} (hx : x∈J) (hy : y∈J) (hne : x≠y) :
    Complex.arg (openingLog o (y:ℂ)-openingLog o (x:ℂ))=(if x<y then -(π/2) else π/2) := by
  have hre : (openingLog o (y:ℂ)-openingLog o (x:ℂ)).re=0 := by
    simp [openingLog,hRe x hx,hRe y hy]
  rcases lt_or_gt_of_ne hne with hxy|hyx
  · rw [if_pos hxy,Complex.arg_eq_neg_pi_div_two_iff]
    refine ⟨hre,?_⟩
    simp only [openingLog,Complex.sub_im,Complex.neg_im]
    linarith [hIm hx hy hxy]
  · rw [if_neg (not_lt_of_gt hyx),Complex.arg_eq_pi_div_two_iff]
    refine ⟨hre,?_⟩
    simp only [openingLog,Complex.sub_im,Complex.neg_im]
    linarith [hIm hy hx hyx]

/-- At a genuine exposed bank the actual real carried secant is
calibrated by the same normalized derivative/quotient branch as the
physical field correction. The opposite orientation contributes the
literal half-turn, rather than an arbitrary multiple of the period. -/
theorem real_bank_carry (o : Opening) {J : Set ℝ}
    (hRe : ∀ x∈J,(o.lift (x:ℂ)).re=0)
    (hIm : StrictMonoOn (fun x : ℝ=>(o.lift (x:ℂ)).im) J)
    {x y : ℝ} (hx : x∈J) (hy : y∈J) (hne : x≠y)
    {u v : ℂ} {b B C : ℝ} (j : ℤ)
    (hlog : b=Complex.arg (openingLog o (y:ℂ)-openingLog o (x:ℂ))+B)
    (hturn : C= -(π/2)+B+expTurn u v+(j:ℝ)*fullTurn) :
    b+expTurn (deck j u) (deck j v)-C=(if x<y then 0 else π) := by
  rw [projected_secant_minus_turn j hlog hturn,opening_access_arg o hRe hIm hx hy hne]
  split_ifs <;> ring

/-- The scalar field height and the actual real secant height coincide
in the forward direction after a common chart change. -/
theorem forward_bank_height (o : Opening) {J : Set ℝ}
    (hRe : ∀ x∈J,(o.lift (x:ℂ)).re=0)
    (hIm : StrictMonoOn (fun x : ℝ=>(o.lift (x:ℂ)).im) J)
    {x y : ℝ} (hx : x∈J) (hy : y∈J) (hxy : x<y)
    {u v : ℂ} {b B C k height : ℝ} (j : ℤ)
    (hlog : b=Complex.arg (openingLog o (y:ℂ)-openingLog o (x:ℂ))+B)
    (hturn : C= -(π/2)+B+expTurn u v+(j:ℝ)*fullTurn) :
    height+chi k*(b+expTurn (deck j u) (deck j v))=height+chi k*C := by
  have h := real_bank_carry o hRe hIm hx hy hxy.ne j hlog hturn
  rw [if_pos hxy] at h
  rw [sub_eq_zero.1 h]

end IGBlueprint.Lib.N27_5BankCarry

#print axioms IGBlueprint.Lib.N27_5BankCarry.physical_pair_tendsto
#print axioms IGBlueprint.Lib.N27_5BankCarry.projected_secant_minus_turn
#print axioms IGBlueprint.Lib.N27_5BankCarry.opening_access_arg
#print axioms IGBlueprint.Lib.N27_5BankCarry.real_bank_carry
#print axioms IGBlueprint.Lib.N27_5BankCarry.forward_bank_height
