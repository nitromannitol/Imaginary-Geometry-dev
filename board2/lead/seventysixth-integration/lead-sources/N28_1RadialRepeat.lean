import IGBlueprint.S20
import IGBlueprint.Lib.N20_1G
import IGBlueprint.Lib.N23_1CoverDomain
import InteractingSLE.Foundations.Loewner.YuanCharacterisationArc

/-! Q011 A. Compact containment of the radial target forces a repeat
of the actual disk tip by arc nonseparation. -/

set_option autoImplicit false
noncomputable section
open Set Filter Metric Topology MeasureTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N28_1RadialRepeat

/-- A compactly contained survivor of a generated disk exploration
cannot have a simple trace through the observation horizon. -/
theorem noninjective_of_compact_domain {r : Radial} {T : ℝ≥0} (hT : 0<T)
    (hW : Continuous r.W) (hc : Continuous r.tip) (hg : ∀ t,diskGenerated r.W t)
    (hcompact : closure (r.dom T)⊆D) : ¬InjOn r.tip (Icc 0 T) := by
  let K := r.trace T
  let U := r.dom T
  have hK : K⊆closure D := by
    rintro _ ⟨u,hu,rfl⟩
    exact RadSew.tip_mem_closure hW (hg u)
  have hU : U=connectedComponentIn (D\K) 0 := (hg T).2.2.2.2.2
  have hUo : IsOpen U := RadGen.isOpen_radialDomain (RadSew.contW hW T)
  have h0 : (0:ℂ)∈U := RadGen.zero_mem_radialDomain (RadSew.contW hW T)
  have hUsub : U⊆D\K := hU ▸ connectedComponentIn_subset _ _
  have hUpre : IsPreconnected U := hU ▸ isPreconnected_connectedComponentIn
  have hclosed : closure U∩Kᶜ⊆U := by
    rintro z ⟨hz,hzK⟩
    have hzU : IsPreconnected (insert z U) := hUpre.subset_closure
      (subset_insert _ _) (insert_subset hz subset_closure)
    have hsub : insert z U⊆D\K := insert_subset ⟨hcompact hz,hzK⟩ hUsub
    rw [hU]
    exact hzU.subset_connectedComponentIn (mem_insert_of_mem _ h0) hsub (mem_insert _ _)
  intro hI
  let Q (t : ℝ) := r.tip t.toNNReal
  have hQ : ContinuousOn Q (Icc (0:ℝ) T) := (hc.comp continuous_real_toNNReal).continuousOn
  have hQI : InjOn Q (Icc (0:ℝ) T) := by
    intro a ha b hb hab
    have he := hI ⟨bot_le,(Real.toNNReal_le_iff_le_coe).2 ha.2⟩
      ⟨bot_le,(Real.toNNReal_le_iff_le_coe).2 hb.2⟩ hab
    have he' := congrArg NNReal.toReal he
    simpa [Real.coe_toNNReal _ ha.1,Real.coe_toNNReal _ hb.1] using he'
  have hK_eq : Q '' Icc (0:ℝ) T=K := by
    ext z
    constructor
    · rintro ⟨a,ha,rfl⟩
      exact ⟨a.toNNReal,⟨bot_le,(Real.toNNReal_le_iff_le_coe).2 ha.2⟩,rfl⟩
    · rintro ⟨a,ha,rfl⟩
      exact ⟨(a:ℝ),⟨a.coe_nonneg,by exact_mod_cast ha.2⟩,by simp [Q]⟩
  have hconn := InteractingSLE.YuanCharacterisation.isConnected_compl_image_Icc
    (show (0:ℝ)<T by exact_mod_cast hT) hQ hQI
  rw [hK_eq] at hconn
  have hAll := hconn.isPreconnected.subset_of_closure_inter_subset hUo
    (show (Kᶜ∩U).Nonempty from ⟨0,(hUsub h0).2,h0⟩) hclosed
  have hFar : (2:ℂ)∉closure D := by
    rw [D,closure_ball _ one_ne_zero,mem_closedBall_zero_iff]
    norm_num
  have h2 : (2:ℂ)∈Kᶜ := fun h=>hFar (hK h)
  exact hFar (subset_closure (hcompact (subset_closure (hAll h2))))

/-- A positive-weight antipodal radial experiment has a finite repeat
almost surely in the boundary-colliding range. -/
theorem ae_finite_repeat {q ρ μ w : ℝ} (hq : 0<q) (hρ : -2<ρ) (hρa : ρ<avoid q) :
    ∀ᵐ r∂OneRadial q ρ μ w Real.pi,∃ T : ℝ≥0,0<T ∧ ¬InjOn r.tip (Icc 0 T) := by
  have hx : Real.pi∈Icc (0:ℝ) (2*Real.pi) := ⟨Real.pi_pos.le,by linarith [Real.pi_pos]⟩
  filter_upwards [N20_1G.good (μ:=μ) (w:=w) hq hρ hx,
    (n20_1 q ρ μ hq hρ).1 w Real.pi (by simpa [fullTurn] using hx)] with r hr hcompact
  obtain ⟨T,hT⟩ := hcompact.2 hρa
  let U := T+1
  have hU : 0<U := by positivity
  have hgen (v : ℝ≥0) : diskGenerated r.W v := hr.2.1.2 v (by rw [hr.1]; exact ENNReal.coe_lt_top)
  have hc : Continuous r.tip := continuousOn_univ.1 (by simpa [hr.1] using hr.2.1.1)
  have hsub : r.dom U⊆r.dom T := N23_1.radialDomain_mono_of_generated (hgen T) (hgen U) (by dsimp [U];exact le_self_add)
  exact ⟨U,hU,noninjective_of_compact_domain hU hr.2.2.1 hc hgen ((closure_mono hsub).trans hT.2)⟩

end IGBlueprint.Lib.N28_1RadialRepeat

#print axioms IGBlueprint.Lib.N28_1RadialRepeat.noninjective_of_compact_domain
#print axioms IGBlueprint.Lib.N28_1RadialRepeat.ae_finite_repeat
