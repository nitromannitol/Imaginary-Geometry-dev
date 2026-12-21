import IGBlueprint.Lib.N28_2ClosureDeckOffsets
import IGBlueprint.Lib.N5_3LiftDivide

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex

namespace IGBlueprint.Lib.N28_2
open IGBlueprint N29_1

/-- The full analytic divided-difference lift is periodic under a
common deck translation of its two arguments, whenever the
holomorphic map and its calibrated diagonal derivative are.
The equality holds on the real lifted branch. -/
theorem periodic_full_pair_lift {U : Set ℂ} (hU : Convex ℝ U) {x : ℂ} (hx : x∈U)
    {c : ℂ} (hShift : MapsTo (fun z=>z+c) U U)
    {f : ℂ→ℂ} (hF : ∀ z∈U,f (z+c)=f z+c)
    (hDeriv : ∀ z∈U,deriv f (z+c)=deriv f z)
    {L : ℂ×ℂ→ℝ} (hLc : ContinuousOn L (U×ˢU))
    (hL : ∀ p∈U×ˢU,ArgOf (L p) (N4_2.dd f p.1 p.2))
    (hDiag : L (x+c,x+c)=L (x,x)) :
    ∀ z∈U,∀ w∈U,L (z+c,w+c)=L (z,w) := by
  let D := U×ˢU
  let R := fun p : ℂ×ℂ=>(p.1+c,p.2+c)
  have hR : MapsTo R D D := fun p hp=>⟨hShift hp.1,hShift hp.2⟩
  have hRc : Continuous R := (continuous_fst.add continuous_const).prodMk (continuous_snd.add continuous_const)
  have hEq (p : ℂ×ℂ) (hp : p∈D) : N4_2.dd f (p.1+c) (p.2+c)=N4_2.dd f p.1 p.2 := by
    by_cases he : p.1=p.2
    · simp [N4_2.dd,he,hDeriv _ hp.2]
    · have hne : p.1+c≠p.2+c := fun h=>he (add_right_cancel h)
      rw [N4_2.dd,if_neg hne,N4_2.dd,if_neg he,hF _ hp.1,hF _ hp.2]
      simp only [add_sub_add_right_eq_sub]
  have he := N5_3LiftBase.arg_lifts_eqOn (hU.prod hU).isPreconnected
    (hLc.comp hRc.continuousOn hR) hLc
    (fun p hp=>by rw [←hEq p hp];exact hL (R p) (hR hp)) hL
    (show (x,x)∈D from ⟨hx,hx⟩) hDiag
  exact fun z hz w hw=>he (show (z,w)∈D from ⟨hz,hw⟩)

/-- The same periodic pair phase persists at every distinct
boundary pair where both actual analytic logarithmic images
have finite continuous limits. -/
theorem periodic_pair_boundary {U : Set ℂ} {L : ℂ×ℂ→ℝ} {c x y : ℂ}
    (hShift : MapsTo (fun z=>z+c) U U)
    (hL : ∀ z∈U,∀ w∈U,L (z+c,w+c)=L (z,w))
    (hx : x∈closure U) (hy : y∈closure U)
    {a b : ℝ} (ha : Tendsto L (𝓝[U×ˢU] (x,y)) (𝓝 a))
    (hb : Tendsto L (𝓝[U×ˢU] (x+c,y+c)) (𝓝 b)) : a=b := by
  let D := U×ˢU
  let R := fun p : ℂ×ℂ=>(p.1+c,p.2+c)
  have hRc : Continuous R := (continuous_fst.add continuous_const).prodMk (continuous_snd.add continuous_const)
  have hR : MapsTo R D D := fun p hp=>⟨hShift hp.1,hShift hp.2⟩
  haveI : NeBot (𝓝[D] (x,y)) := mem_closure_iff_nhdsWithin_neBot.1 (by rw [show D=U×ˢU from rfl,closure_prod_eq];exact ⟨hx,hy⟩)
  have hT : Tendsto R (𝓝[D] (x,y)) (𝓝[D] (x+c,y+c)) := hRc.continuousWithinAt.tendsto_nhdsWithin hR
  exact tendsto_nhds_unique ha ((hb.comp hT).congr' (self_mem_nhdsWithin.mono (fun p hp=>hL p.1 hp.1 p.2 hp.2)))

end IGBlueprint.Lib.N28_2
