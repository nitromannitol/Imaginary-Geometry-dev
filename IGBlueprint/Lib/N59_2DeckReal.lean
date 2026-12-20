import IGBlueprint.Lib.N59_2DeckExterior
import IGBlueprint.Lib.N59_2MobiusArgument

set_option autoImplicit false
noncomputable section
open Set Filter Topology Function Complex
open QuantumZipper.CA
namespace IGBlueprint.Lib.N59_2

theorem coverShift_mobius {n : ℤ} :
    EqOn (coverShift n) (mobiusSphere 1 0 (-(fullTurn*(n:ℝ))) 1) (closure half) := by
  let t := fullTurn*(n:ℝ)
  have hdet : 0<(1:ℝ)*1-0*(-t) := by norm_num
  have he : EqOn (coverShift n) (mobiusSphere 1 0 (-t) 1) half := by
    rintro _ ⟨z,hz,rfl⟩
    rw [coverShift_pt hz n,mobiusSphere_pt hdet (realMobius_denom_ne_zero hdet hz)]
    congr 1
    simp [realMobius,t,sub_eq_add_neg,add_comm]
  exact he.of_subset_closure (coverShift_continuous n).continuousOn
    (mobiusSphere_continuous hdet).continuousOn subset_closure subset_rfl

theorem coverShift_real_regular (n : ℤ) {x : ℝ} (hx : 1-fullTurn*(n:ℝ)*x≠0) :
    coverShift n (realPt x)=realPt (x/(1-fullTurn*(n:ℝ)*x)) := by
  rw [coverShift_mobius (N4_5B.realPt_mem_frontier x).1]
  have hdet : 0<(1:ℝ)*1-0*(-(fullTurn*(n:ℝ))) := by norm_num
  rw [show realPt x=pt (x:ℂ) from rfl,mobiusSphere_pt hdet (by
    intro h
    have he := congrArg Complex.re h
    apply hx
    simp [sub_eq_add_neg,add_comm,mul_re] at he ⊢
    exact he)]
  congr 1
  simp [realMobius,realPt,sub_eq_add_neg,add_comm]

theorem coverShift_real_pole (n : ℤ) (hn : n≠0) :
    coverShift n (realPt ((fullTurn*(n:ℝ))⁻¹))=pole := by
  let t := fullTurn*(n:ℝ)
  have ht : t≠0 := mul_ne_zero (by unfold fullTurn; positivity) (by exact_mod_cast hn)
  have hx : ((t⁻¹:ℝ):ℂ)≠0 := by exact_mod_cast inv_ne_zero ht
  rw [show coverShift n=exchange ∘ translate (t:ℂ) ∘ exchange from by
    simp only [coverShift,t,Complex.ofReal_mul,Complex.ofReal_intCast]]
  change exchange (translate (t:ℂ) (exchange (pt ((t⁻¹:ℝ):ℂ))))=pole
  rw [N6_3.exchange_pt hx]
  have he : translate (t:ℂ) (pt (-((t⁻¹:ℝ):ℂ)⁻¹))=pt 0 := by
    change pt (-((t⁻¹:ℝ):ℂ)⁻¹+(t:ℂ))=pt 0
    congr 1
    rw [Complex.ofReal_inv,inv_inv,neg_add_cancel]
  rw [he,N17_2Ends.exchange_pt_zero]

end IGBlueprint.Lib.N59_2
