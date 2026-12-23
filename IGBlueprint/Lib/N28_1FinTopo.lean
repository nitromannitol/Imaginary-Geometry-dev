import IGBlueprint.Lib.N23_1FinPlane
import QuantumZipper.Proofs.Complex.TopoEilenberg

/-! Logarithms along planar paths and separation of the origin from
infinity. A closed path whose logarithm does not close up separates the
origin from every far point, and a compact set carrying a continuous
logarithm does not. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N28_1Fin
open IGBlueprint IGBlueprint.Lib QuantumZipper.CA.Topo

/-- The principal logarithm of `z-p` on a disk around zero not containing `p`. -/
def farLog (p z : ℂ) : ℂ := Complex.log (1-z/p)+Complex.log (-p)

theorem farLog_exp {p z : ℂ} (h : ‖z‖ < ‖p‖) : Complex.exp (farLog p z) = z-p := by
  have hp : p ≠ 0 := norm_pos_iff.1 ((norm_nonneg z).trans_lt h)
  have hs : 1-z/p ≠ 0 := by
    intro h0
    have h1 : z = p := by
      have : z/p = 1 := by linear_combination -h0
      exact (div_eq_one_iff_eq hp).1 this
    rw [h1] at h
    exact lt_irrefl _ h
  rw [farLog,Complex.exp_add,Complex.exp_log hs,Complex.exp_log (neg_ne_zero.2 hp)]
  field_simp
  ring

theorem continuousOn_farLog {p : ℂ} {J : Set ℂ} (h : ∀ z ∈ J, ‖z‖ < ‖p‖) : ContinuousOn (farLog p) J := by
  intro z hz
  have hp : 0 < ‖p‖ := (norm_nonneg z).trans_lt (h z hz)
  have hs : 1-z/p ∈ Complex.slitPlane := by
    left
    have h1 : (z/p).re ≤ ‖z/p‖ := Complex.re_le_norm _
    have h2 : ‖z/p‖ < 1 := by rw [norm_div,div_lt_one hp]; exact h z hz
    rw [Complex.sub_re,Complex.one_re]
    linarith
  exact (((continuousAt_const.sub (continuousAt_id.div_const p)).clog hs).add continuousAt_const).continuousWithinAt

/-- A closed path whose trace does not separate zero from some far point has
a closed logarithm. -/
theorem lift_eq_of_unsep {γ l : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b) (hγ : ContinuousOn γ (Icc a b))
    (hl : ContinuousOn l (Icc a b)) (he : ∀ t ∈ Icc a b, Complex.exp (l t) = γ t) (hc : γ a = γ b) {p : ℂ}
    (hp : ∀ t ∈ Icc a b, ‖γ t‖ < ‖p‖) (hsep : p ∈ connectedComponentIn (γ '' Icc a b)ᶜ 0) : l a = l b := by
  obtain ⟨L,hLc,hL⟩ := hasLogOn_of_not_separates (isCompact_Icc.image_of_continuousOn hγ) hsep
  have hfar : ∀ z ∈ γ '' Icc a b, ‖z‖ < ‖p‖ := by rintro _ ⟨t,ht,rfl⟩; exact hp t ht
  have hm : MapsTo γ (Icc a b) (γ '' Icc a b) := mapsTo_image _ _
  have h := N23_1Fin.const_of_exp_eq_one (h := fun t => l t-L (γ t)-farLog p (γ t)) hab
    ((hl.sub (hLc.comp hγ hm)).sub ((continuousOn_farLog hfar).comp hγ hm)) (fun t ht => by
      have h0 : γ t ≠ 0 := by rw [←he t ht]; exact Complex.exp_ne_zero _
      have h1 : γ t-p ≠ 0 := by
        rw [←farLog_exp (hp t ht)]
        exact Complex.exp_ne_zero _
      rw [Complex.exp_sub,Complex.exp_sub,he t ht,hL _ (hm ht),farLog_exp (hp t ht)]
      simp only [sub_zero]
      field_simp)
  simp only [hc] at h
  linear_combination h

/-- A compact set with a continuous logarithm does not separate zero from
far points. -/
theorem unsep_of_log {J : Set ℂ} (hJ : IsCompact J) {L : ℂ → ℂ} (hL : ContinuousOn L J)
    (he : ∀ z ∈ J, Complex.exp (L z) = z) {p : ℂ} (hp : ∀ z ∈ J, ‖z‖ < ‖p‖) : p ∈ connectedComponentIn Jᶜ 0 := by
  have h0 : (0 : ℂ) ∉ J := fun h => Complex.exp_ne_zero _ (he 0 h)
  have hpJ : p ∉ J := fun h => lt_irrefl _ (hp p h)
  refine not_separates_of_hasLogOn hJ h0 hpJ ⟨fun z => L z-farLog p z,hL.sub (continuousOn_farLog hp),fun z hz => ?_⟩
  rw [Complex.exp_sub,he z hz,farLog_exp (hp z hz)]
  simp only [sub_zero]

/-- If the unbounded spherical component contains zero, the planar
component of zero has points of arbitrarily large modulus. -/
theorem exists_far_of_mem_unbounded {K : Set ℂ} (hK : IsCompact K) (h : pt 0 ∈ unboundedComp K) (R : ℝ) :
    ∃ p ∈ connectedComponentIn Kᶜ (0 : ℂ), R < ‖p‖ := by
  by_contra! hb
  let V := connectedComponentIn Kᶜ (0 : ℂ)
  have hKo : IsOpen Kᶜ := hK.isClosed.isOpen_compl
  have hVo : IsOpen V := hKo.connectedComponentIn
  have h0K : (0 : ℂ) ∈ Kᶜ := fun h0 => (connectedComponentIn_subset _ _ h) ⟨0,h0,rfl⟩
  have h0V : (0 : ℂ) ∈ V := mem_connectedComponentIn h0K
  have hVc : IsCompact (closure V) := by
    apply Metric.isCompact_of_isClosed_isBounded isClosed_closure
    exact (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := R)).subset
      (closure_minimal (fun p hp => mem_closedBall_zero_iff.2 (hb p hp)) Metric.isClosed_closedBall)
  have hclV : closure V ⊆ V ∪ K := by
    intro z hz
    by_cases hzK : z ∈ K
    · exact Or.inr hzK
    · left
      by_contra hzV
      have hf : z ∈ frontier V := by rw [hVo.frontier_eq]; exact ⟨hz,hzV⟩
      exact hzK (frontier_connectedComponentIn_compl_subset hK.isClosed 0 hf)
  have hU : IsPreconnected (unboundedComp K) := isPreconnected_connectedComponentIn
  have hsub := connectedComponentIn_subset (pt '' K)ᶜ pole
  have ho1 : IsOpen (pt '' V) := OnePoint.isOpenEmbedding_coe.isOpenMap _ hVo
  have ho2 : IsOpen (pt '' closure V)ᶜ := (hVc.image OnePoint.continuous_coe).isClosed.isOpen_compl
  have hcover : unboundedComp K ⊆ pt '' V ∪ (pt '' closure V)ᶜ := by
    intro x hx
    by_cases hxV : x ∈ pt '' closure V
    · obtain ⟨z,hz,rfl⟩ := hxV
      rcases hclV hz with h1 | h1
      · exact Or.inl ⟨z,h1,rfl⟩
      · exact (hsub hx ⟨z,h1,rfl⟩).elim
    · exact Or.inr hxV
  have hpole : pole ∈ unboundedComp K := by
    apply mem_connectedComponentIn
    rintro ⟨z,-,hz⟩
    exact OnePoint.coe_ne_infty _ hz
  obtain ⟨x,-,hx1,hx2⟩ := hU _ _ ho1 ho2 hcover ⟨pt 0,h,⟨0,h0V,rfl⟩⟩
    ⟨pole,hpole,fun ⟨z,_,hz⟩ => OnePoint.coe_ne_infty _ hz⟩
  exact hx2 (image_mono subset_closure hx1)

/-- A closed path around zero in the sphere: if its logarithm does not close
up, zero is not in the unbounded component. -/
theorem zero_notMem_unbounded {γ l : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b) (hγ : ContinuousOn γ (Icc a b))
    (hl : ContinuousOn l (Icc a b)) (he : ∀ t ∈ Icc a b, Complex.exp (l t) = γ t) (hc : γ a = γ b)
    (hne : l a ≠ l b) : pt 0 ∉ unboundedComp (γ '' Icc a b) := by
  intro h
  obtain ⟨R,hR⟩ := isCompact_Icc.exists_bound_of_continuousOn hγ
  obtain ⟨p,hp,hpR⟩ := exists_far_of_mem_unbounded (isCompact_Icc.image_of_continuousOn hγ) h R
  exact hne (lift_eq_of_unsep hab hγ hl he hc (fun t ht => (hR t ht).trans_lt hpR) hp)

/-- In the unit disk, a closed path around zero hides the unvisited circle
points from the component of zero. -/
theorem circle_notMem_closure_of_loop {γ l : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b) (hγ : ContinuousOn γ (Icc a b))
    (hl : ContinuousOn l (Icc a b)) (he : ∀ t ∈ Icc a b, Complex.exp (l t) = γ t) (hc : γ a = γ b)
    (hne : l a ≠ l b) (hD : ∀ t ∈ Icc a b, γ t ∈ closure D) {p : ℂ} (hp : p ∈ circle)
    (hpγ : p ∉ γ '' Icc a b) : p ∉ closure (connectedComponentIn (D \ γ '' Icc a b) 0) := by
  intro hcl
  let K := γ '' Icc a b
  have hK : IsCompact K := isCompact_Icc.image_of_continuousOn hγ
  have hpn : ‖p‖ = 1 := mem_sphere_zero_iff_norm.1 hp
  obtain ⟨r,hr,hrK⟩ := Metric.isOpen_iff.1 hK.isClosed.isOpen_compl p hpγ
  obtain ⟨q,hq,hqU⟩ := mem_closure_iff.1 hcl (ball p r) isOpen_ball (mem_ball_self hr)
  have h0 : (0 : ℂ) ∈ D \ K := by
    by_contra h
    have he : connectedComponentIn (D \ γ '' Icc a b) (0 : ℂ) = ∅ := connectedComponentIn_eq_empty h
    rw [he] at hqU
    exact hqU
  have h0' : (0 : ℂ) ∈ connectedComponentIn (D \ K) 0 := mem_connectedComponentIn h0
  let S := connectedComponentIn (D \ K) 0 ∪ ball p r
  have hS : IsPreconnected S := IsPreconnected.union q hqU hq isPreconnected_connectedComponentIn
    (convex_ball p r).isPreconnected
  have hSK : S ⊆ Kᶜ := union_subset (fun z hz => (connectedComponentIn_subset _ _ hz).2) hrK
  let p' : ℂ := (1+r/2 : ℝ)*p
  have hp'S : p' ∈ S := by
    right
    rw [mem_ball,dist_eq_norm,show p'-p = (r/2 : ℝ)*p by simp only [p']; push_cast; ring,norm_mul,hpn,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith)]
    linarith
  have hp'n : ‖p'‖ = 1+r/2 := by
    rw [norm_mul,hpn,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith),mul_one]
  refine hne (lift_eq_of_unsep hab hγ hl he hc (p := p') (fun t ht => ?_)
    (hS.subset_connectedComponentIn (Or.inl h0') hSK hp'S))
  have h1 := hD t ht
  rw [D,closure_ball _ one_ne_zero,mem_closedBall_zero_iff] at h1
  rw [hp'n]
  linarith

end IGBlueprint.Lib.N28_1Fin
