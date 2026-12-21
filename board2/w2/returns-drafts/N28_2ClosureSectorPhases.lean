import IGBlueprint.Lib.N28_2ClosureSectorGeometry

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric

namespace IGBlueprint.Lib.N28_2
open N29_1 N27_5LogExterior N27_5BoundaryPairLift

/-- The small exponential chord lift is symmetric as a real
argument. Continuity through the diagonal fixes the possible
integer there. -/
theorem expTurn_small_symmetric : ∃ ε>0,
    ContinuousOn (Function.uncurry expTurn) {p : ℂ×ℂ|‖p.2-p.1‖<ε} ∧
    (∀ u v : ℂ,‖v-u‖<ε → expTurn u v=expTurn v u) ∧
    ∀ u v : ℂ,‖v-u‖<ε → u≠v →
      ArgOf (expTurn u v) ((Complex.exp v-Complex.exp u)/(v-u)) := by
  obtain ⟨ε,hε,hC,hDiag,hArg⟩ := expTurn_small_diagonal
  let D : Set (ℂ×ℂ) := {p|‖p.2-p.1‖<ε}
  let T : ℂ×ℂ→ₗ[ℝ] ℂ := LinearMap.snd ℝ ℂ ℂ-LinearMap.fst ℝ ℂ ℂ
  have hD : Convex ℝ D := by
    convert (convex_ball (0:ℂ) ε).linear_preimage T using 1
    ext p
    simp [D,T,mem_ball,dist_zero_right]
  have hS : MapsTo Prod.swap D D := by
    intro p hp
    change ‖p.1-p.2‖<ε
    rwa [norm_sub_rev]
  let Q := fun p : ℂ×ℂ=>N4_2.dd Complex.exp p.1 p.2
  have hA (p : ℂ×ℂ) (hp : p∈D) : ArgOf (expTurn p.1 p.2) (Q p) := by
    by_cases he : p.1=p.2
    · rw [Q,N4_2.dd,if_pos he,Complex.deriv_exp,he,hDiag]
      exact argOf_exp_im _
    · rw [Q,N4_2.dd,if_neg he]
      have h := hArg _ _ hp he
      rwa [←neg_sub (Complex.exp p.1),←neg_sub p.1,neg_div_neg_eq] at h
  have hQ (p : ℂ×ℂ) : Q p.swap=Q p := by
    by_cases he : p.1=p.2
    · simp [Q,N4_2.dd,he]
    · simp only [Q,Prod.fst_swap,Prod.snd_swap,N4_2.dd,if_neg he,if_neg he.symm]
      rw [←neg_sub (Complex.exp p.1),←neg_sub p.1,neg_div_neg_eq]
  have he := N5_3LiftBase.arg_lifts_eqOn hD.isPreconnected hC
    (hC.comp continuous_swap.continuousOn hS) hA
    (fun p hp=>by rw [←hQ p];exact hA p.swap (hS hp))
    (show ((0:ℂ),0)∈D by simpa [D] using hε) rfl
  exact ⟨ε,hε,hC,fun u v huv=>he (show (u,v)∈D from huv),hArg⟩

/-- The exterior pair phase has a continuous real symmetric
extension over every distinct closure pair with distinct actual
log images. -/
theorem closure_exterior_extended_pair {a : PlaneRay} {s : ℝ}
    (hf : reciprocalDisk (a.trace s) s (a.inv s))
    {G : ℂ→ℂ} (hGc : ContinuousOn G (closure RightHalf))
    (hG : EqOn G (Psi a s) RightHalf)
    {L : ℂ→ℂ→ℝ} (hL : PairLift RightHalf (Psi a s) L)
    (hLc : ContinuousOn (Function.uncurry L) (RightHalf×ˢRightHalf))
    (hDiag : ∀ z∈RightHalf,L z z=phase a s z) :
    let S : Set (ℂ×ℂ) := {p|p.1∈closure RightHalf ∧ p.2∈closure RightHalf ∧ p.1≠p.2 ∧ G p.1≠G p.2}
    let B := extendFrom (RightHalf×ˢRightHalf) (Function.uncurry L)
    ContinuousOn B S ∧
      ∀ p∈S,ArgOf (B p) ((G p.2-G p.1)/(p.2-p.1)) ∧ B p=B p.swap := by
  let S : Set (ℂ×ℂ) := {p|p.1∈closure RightHalf ∧ p.2∈closure RightHalf ∧ p.1≠p.2 ∧ G p.1≠G p.2}
  let U := RightHalf×ˢRightHalf
  let B := extendFrom U (Function.uncurry L)
  have hsub : S⊆closure U := by rw [show U=RightHalf×ˢRightHalf from rfl,closure_prod_eq];exact fun p hp=>⟨hp.1,hp.2.1⟩
  have hT (x : ℂ) (hx : x∈closure RightHalf) :
      Tendsto (Psi a s) (𝓝[RightHalf] x) (𝓝 (G x)) :=
    ((hGc x hx).mono subset_closure).tendsto.congr' (self_mem_nhdsWithin.mono fun _ hz=>hG hz)
  have hlim (p : ℂ×ℂ) (hp : p∈S) := pair_limit hf hL hLc hDiag hp.1 hp.2.1 hp.2.2.1 hp.2.2.2
    (hT _ hp.1) (hT _ hp.2.1)
  refine ⟨continuousOn_extendFrom hsub (fun p hp=>?_ ),?_⟩
  · obtain ⟨b,_,hb⟩ := hlim p hp
    exact ⟨b,hb⟩
  · intro p hp
    obtain ⟨b,hb,hbt⟩ := hlim p hp
    have hps : p.swap∈S := ⟨hp.2.1,hp.1,hp.2.2.1.symm,hp.2.2.2.symm⟩
    obtain ⟨c,_,hct⟩ := hlim p.swap hps
    have hswap : Tendsto Prod.swap (𝓝[U] p) (𝓝[U] p.swap) := by
      refine tendsto_nhdsWithin_iff.2 ⟨continuous_swap.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,?_⟩
      exact self_mem_nhdsWithin.mono (fun q hq=>⟨hq.2,hq.1⟩)
    have hEq : EqOn (fun q : ℂ×ℂ=>L q.1 q.2) (fun q=>L q.2 q.1) U := by
      intro q hq
      by_cases he : q.1=q.2
      · simp [he]
      · exact (hL.2 q.1 hq.1 q.2 hq.2 he).2
    have hct' : Tendsto (Function.uncurry L) (𝓝[U] p) (𝓝 c) :=
      (hct.comp hswap).congr' (self_mem_nhdsWithin.mono (fun q hq=>(hEq hq).symm))
    haveI : NeBot (𝓝[U] p) := mem_closure_iff_nhdsWithin_neBot.1 (hsub hp)
    have he := tendsto_nhds_unique hbt hct'
    rw [show B p=b from extendFrom_eq (hsub hp) hbt,
      show B p.swap=c from extendFrom_eq (hsub hps) hct]
    exact ⟨hb,he⟩

end IGBlueprint.Lib.N28_2
