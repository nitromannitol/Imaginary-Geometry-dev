import IGBlueprint.Lib.N4_5
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Normed.Module.Connected

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped Real
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib

/-- On a connected time interval where the projected path has a single
continuous logarithm, the actual injective continuous logarithmic lift
forces the projected path itself to be injective. -/
theorem injOn_of_lift_branch {η L : ℝ→ℂ} {S : Set ℝ} (hS : IsPreconnected S)
    (hL : ContinuousOn L S) (hLi : InjOn L S) (hExp : ∀ t∈S,Complex.exp (L t)=η t)
    {D : Set ℂ} {b : ℂ→ℂ} (hb : ContinuousOn b D)
    (hbExp : ∀ z∈D,Complex.exp (b z)=z)
    (hη : ContinuousOn η S) (hηD : MapsTo η S D) : InjOn η S := by
  let a (t : ℝ) := (L t).im-(b (η t)).im
  have ha : ContinuousOn a S := (Complex.continuous_im.comp_continuousOn hL).sub
    (Complex.continuous_im.comp_continuousOn (hb.comp hη hηD))
  have haT : MapsTo a S N4_5.TT := by
    intro t ht
    obtain ⟨n,hn⟩ := Complex.exp_eq_exp_iff_exists_int.1
      ((hExp t ht).trans (hbExp (η t) (hηD ht)).symm)
    have hi := congrArg Complex.im hn
    simp [Complex.mul_im] at hi
    have he : a t=(n : ℝ)*(2*Real.pi) := by dsimp [a];linarith
    rw [he]
    exact N4_5.mem_TT n
  intro s hs t ht he
  have haEq := hS.constant_of_mapsTo N4_5.isDiscrete_TT ha haT hs ht
  apply hLi hs ht
  have hsExp : Complex.exp (L s)=Complex.exp (L t) := (hExp s hs).trans (he.trans (hExp t ht).symm)
  obtain ⟨n,hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 hsExp
  have him := congrArg Complex.im hn
  simp [Complex.mul_im] at him
  have hsame : (L s).im=(L t).im := by
    dsimp [a] at haEq
    rw [he] at haEq
    linarith
  have hmul : (n:ℝ)*(2*Real.pi)=0 := by linarith
  have hnzero : (n:ℝ)=0 := (mul_eq_zero.1 hmul).resolve_right (by positivity)
  have hn0 : n=0 := by exact_mod_cast hnzero
  simpa [hn0] using hn

/-- A terminal neighborhood that avoids the seed has a continuous
branch of the logarithm. Any actual simple lift is injective there. -/
theorem injOn_of_lift_ball {η L : ℝ→ℂ} {S : Set ℝ} (hS : IsPreconnected S)
    (hL : ContinuousOn L S) (hLi : InjOn L S) (hExp : ∀ t∈S,Complex.exp (L t)=η t)
    (hη : ContinuousOn η S) {c : ℂ} {r : ℝ} (hr : 0<r) (hrc : r≤‖c‖)
    (hηD : MapsTo η S (Metric.ball c r)) : InjOn η S := by
  let D := Metric.ball c r
  have hD : IsSimplyConnected D := by
    letI : ContractibleSpace D := Metric.contractibleSpace_ball (x:=c) hr
    show SimplyConnectedSpace D
    infer_instance
  have hD0 : (0:ℂ)∉ id '' D := by
    rintro ⟨z,hz,hz0⟩
    have h : ‖c‖<r := by simpa [D,show z=0 from hz0,Metric.mem_ball,dist_eq_norm] using hz
    exact h.not_ge hrc
  obtain ⟨b,hb,he⟩ := Complex.exists_continuousOn_eqOn_exp_comp hD Metric.isOpen_ball continuousOn_id hD0
  exact injOn_of_lift_branch hS hL hLi hExp hb (fun z hz=>he hz) hη hηD

end IGBlueprint.Lib.N25_6
