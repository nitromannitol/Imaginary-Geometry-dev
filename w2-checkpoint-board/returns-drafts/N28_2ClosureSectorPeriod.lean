import IGBlueprint.Lib.N28_2ActualClosureSector
import IGBlueprint.Lib.N28_2ClosureExteriorPeriod

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex

namespace IGBlueprint.Lib.N28_2
open N29_1 N27_5LogExterior N27_5BoundaryPairLift

/-- The actual continuous closed exterior log inherits the full
integer translation of the interior holomorphic branch. -/
theorem closure_extended_log_period {a : PlaneRay} {u s : ℝ}
    (hg : a.geometricTo s) (hc : a.closes u s) (n : ℤ) :
    let c : ℂ := (n:ℂ)*(2*Real.pi*Complex.I)
    let G := extendFrom RightHalf (Psi a s)
    ∀ z∈closure RightHalf,G (z+c)=G z+c := by
  let c : ℂ := (n:ℂ)*(2*Real.pi*Complex.I)
  let G := extendFrom RightHalf (Psi a s)
  obtain ⟨hShift,hP,_⟩ := closure_exterior_period (a := a) (s := s) n
  obtain ⟨hGc,hG,_,_⟩ := closure_exterior_extended hg hc
  have hSc : Continuous (fun z : ℂ=>z+c) := continuous_id.add continuous_const
  have hM : MapsTo (fun z : ℂ=>z+c) (closure RightHalf) (closure RightHalf) :=
    fun z hz=>closure_minimal (fun x hx=>subset_closure (hShift hx))
      (isClosed_closure.preimage hSc) hz
  have hEq : EqOn (fun z=>G (z+c)) (fun z=>G z+c) RightHalf := by
    intro z hz
    rw [hG (hShift hz),hG hz,hP]
  exact hEq.of_subset_closure (hGc.comp hSc.continuousOn hM) (hGc.add continuousOn_const)
    subset_closure Subset.rfl

/-- A common full deck does not change the real extended normalized
exterior pair argument, including distinct points on the old
Jordan circle. -/
theorem closure_extended_pair_period {a : PlaneRay} {u s : ℝ}
    (hg : a.geometricTo s) (hc : a.closes u s) (n : ℤ)
    {L : ℂ→ℂ→ℝ} (hL : PairLift RightHalf (Psi a s) L)
    (hLc : ContinuousOn (Function.uncurry L) (RightHalf×ˢRightHalf))
    (hDiag : ∀ z∈RightHalf,L z z=phase a s z) :
    let c : ℂ := (n:ℂ)*(2*Real.pi*Complex.I)
    let G := extendFrom RightHalf (Psi a s)
    let B := extendFrom (RightHalf×ˢRightHalf) (Function.uncurry L)
    ∀ x∈closure RightHalf,∀ y∈closure RightHalf,x≠y→G x≠G y→
      B (x+c,y+c)=B (x,y) := by
  let c : ℂ := (n:ℂ)*(2*Real.pi*Complex.I)
  let G := extendFrom RightHalf (Psi a s)
  let U := RightHalf×ˢRightHalf
  let B := extendFrom U (Function.uncurry L)
  have hf := ((hg.2.2.2 s le_rfl).2.1).1
  obtain ⟨hShift,_,_⟩ := closure_exterior_period (a := a) (s := s) n
  obtain ⟨hGc,hG,_,_⟩ := closure_exterior_extended hg hc
  have hP := closure_extended_log_period hg hc n
  have hLPer := closure_exterior_pair_period hf n hL hLc hDiag
  have hSc : Continuous (fun z : ℂ=>z+c) := continuous_id.add continuous_const
  have hM : MapsTo (fun z : ℂ=>z+c) (closure RightHalf) (closure RightHalf) :=
    fun z hz=>closure_minimal (fun x hx=>subset_closure (hShift hx))
      (isClosed_closure.preimage hSc) hz
  have hT (z : ℂ) (hz : z∈closure RightHalf) :
      Tendsto (Psi a s) (𝓝[RightHalf] z) (𝓝 (G z)) :=
    ((hGc z hz).mono subset_closure).tendsto.congr' (self_mem_nhdsWithin.mono fun _ hp=>hG hp)
  intro x hx y hy hne hGne
  obtain ⟨b,_,hb⟩ := pair_limit hf hL hLc hDiag hx hy hne hGne (hT _ hx) (hT _ hy)
  obtain ⟨d,_,hd⟩ := pair_limit hf hL hLc hDiag (hM hx) (hM hy)
    (fun he=>hne (add_right_cancel he))
    (by rw [hP _ hx,hP _ hy];exact fun he=>hGne (add_right_cancel he)) (hT _ (hM hx)) (hT _ (hM hy))
  have hbEq : (x,y)∈closure U := by rw [show U=RightHalf×ˢRightHalf from rfl,closure_prod_eq];exact ⟨hx,hy⟩
  have hdEq : (x+c,y+c)∈closure U := by rw [show U=RightHalf×ˢRightHalf from rfl,closure_prod_eq];exact ⟨hM hx,hM hy⟩
  rw [show B (x,y)=b from extendFrom_eq hbEq hb,show B (x+c,y+c)=d from extendFrom_eq hdEq hd]
  exact (periodic_pair_boundary hShift hLPer hx hy hb hd).symm

end IGBlueprint.Lib.N28_2
