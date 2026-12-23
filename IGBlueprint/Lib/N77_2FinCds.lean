import IGBlueprint.Lib.N77_2FinBnk
import IGBlueprint.Lib.N77_2FinTai
import IGBlueprint.Lib.N30_1FinKoebeRiemann
import IGBlueprint.Lib.N74_1Kernel
import QuantumZipper.Proofs.Complex.TopoJaniszewski
import QuantumZipper.Proofs.Thm14.DoubledHull

/-!
# Node 77.2: the closed exterior does not change along a fresh piece

`closure_after`: if no point of the path after time `v` is a repeat, the exteriors at `v` and at a later time have the same closure.
`closure_fresh`: before the first repeat the closed exterior is the sphere.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N77_2Fin
open IGBlueprint IGBlueprint.Lib

/-- The planar component of a point of the unbounded spherical component has far points. -/
theorem exists_far {K : Set ℂ} (hK : IsCompact K) {z : ℂ} (h : pt z ∈ unboundedComp K) (R : ℝ) :
    ∃ p ∈ connectedComponentIn Kᶜ z, R < ‖p‖ := by
  by_contra! hb
  let V := connectedComponentIn Kᶜ z
  have hVo : IsOpen V := hK.isClosed.isOpen_compl.connectedComponentIn
  have h0V : z ∈ V := mem_connectedComponentIn fun h0 => (connectedComponentIn_subset _ _ h) ⟨z,h0,rfl⟩
  have hVc : IsCompact (closure V) := Metric.isCompact_of_isClosed_isBounded isClosed_closure
    ((Metric.isBounded_closedBall (x := (0 : ℂ)) (r := R)).subset
      (closure_minimal (fun p hp => mem_closedBall_zero_iff.2 (hb p hp)) Metric.isClosed_closedBall))
  have hclV : closure V ⊆ V ∪ K := by
    intro y hy
    by_cases hyK : y ∈ K
    · exact Or.inr hyK
    · left
      by_contra hyV
      exact hyK (QuantumZipper.CA.Topo.frontier_connectedComponentIn_compl_subset hK.isClosed z (by rw [hVo.frontier_eq]; exact ⟨hy,hyV⟩))
  have hsub := connectedComponentIn_subset (pt '' K)ᶜ pole
  have hcover : unboundedComp K ⊆ pt '' V ∪ (pt '' closure V)ᶜ := by
    intro x hx
    by_cases hxV : x ∈ pt '' closure V
    · obtain ⟨y,hy,rfl⟩ := hxV
      rcases hclV hy with h1 | h1
      · exact Or.inl ⟨y,h1,rfl⟩
      · exact (hsub hx ⟨y,h1,rfl⟩).elim
    · exact Or.inr hxV
  obtain ⟨x,-,hx1,hx2⟩ := (isPreconnected_connectedComponentIn : IsPreconnected (unboundedComp K)) _ _
    (OnePoint.isOpenEmbedding_coe.isOpenMap _ hVo) (hVc.image OnePoint.continuous_coe).isClosed.isOpen_compl hcover
    ⟨pt z,h,⟨z,h0V,rfl⟩⟩ ⟨pole,N21_3.pole_mem_unboundedComp K,fun ⟨_,_,hz⟩ => OnePoint.coe_ne_infty _ hz⟩
  exact hx2 (image_mono subset_closure hx1)

/-- Planar connection to a far point gives the unbounded component. -/
theorem mem_unb {K : Set ℂ} {z p : ℂ} {R : ℝ} (hK : K ⊆ closedBall 0 R) (hp : R < ‖p‖)
    (h : p ∈ connectedComponentIn Kᶜ z) : pt z ∈ unboundedComp K := by
  let C := connectedComponentIn Kᶜ z
  have hz : z ∈ Kᶜ := connectedComponentIn_nonempty_iff.1 ⟨p,h⟩
  by_cases hR : 0 ≤ R
  · have h2 : IsPreconnected (C ∪ (closedBall (0 : ℂ) R)ᶜ) := isPreconnected_connectedComponentIn.union p h
      (fun h3 => (not_le.2 hp) (mem_closedBall_zero_iff.1 h3)) (N74_1Cross.isPreconnected_compl_closedBall _ hR)
    have h3 : (closedBall (0 : ℂ) R)ᶜ ⊆ C := subset_union_right.trans (h2.subset_connectedComponentIn
      (Or.inl (mem_connectedComponentIn hz)) (union_subset (connectedComponentIn_subset _ _) (compl_subset_compl.2 hK)))
    have hpole : pole ∈ closure (pt '' C) := by
      refine mem_closure_of_tendsto N74_1Ray.tendsto_pt_cobounded ?_
      filter_upwards [Bornology.isBounded_def.1 (isBounded_closedBall (x := (0 : ℂ)) (r := R))] with y hy
        using mem_image_of_mem pt (h3 hy)
    have hpre : IsPreconnected (insert pole (pt '' C)) :=
      (isPreconnected_connectedComponentIn.image pt OnePoint.continuous_coe.continuousOn).subset_closure
        (subset_insert _ _) (insert_subset hpole subset_closure)
    refine hpre.subset_connectedComponentIn (mem_insert _ _) ?_ (Or.inr ⟨z,mem_connectedComponentIn hz,rfl⟩)
    rintro _ (rfl | ⟨x,hx,rfl⟩) ⟨y,hy,he⟩
    · exact OnePoint.coe_ne_infty y he
    · exact connectedComponentIn_subset _ _ hx (OnePoint.coe_injective he ▸ hy)
  · have hKe : K = ∅ := by
      rw [closedBall_eq_empty.2 (not_le.1 hR)] at hK; exact subset_empty_iff.1 hK
    subst hKe
    unfold unboundedComp
    simp only [image_empty,compl_empty,connectedComponentIn_univ,PreconnectedSpace.connectedComponent_eq_univ,mem_univ]

/-- Every nonempty open set of the sphere has finite points off a set without interior. -/
theorem exists_off {W : Set Sph} (hW : IsOpen W) (hne : W.Nonempty) {B : Set ℂ} (hB : interior B = ∅) :
    ∃ y : ℂ, pt y ∈ W ∧ y ∉ B := by
  obtain ⟨x,hx⟩ := hne
  obtain ⟨y,hy⟩ := (OnePoint.denseRange_coe (X := ℂ)).exists_mem_open hW ⟨x,hx⟩
  by_contra! hn
  have h1 : pt ⁻¹' W ⊆ interior B := interior_maximal (fun y hy => hn y hy) (hW.preimage OnePoint.continuous_coe)
  rw [hB] at h1
  exact h1 hy

variable {e : PlaneRay}

theorem isOpen_domain (hg : e.generated) (t : ℝ) : IsOpen (e.domain t) :=
  (N24_5Ray.atTip_of_generated hg t).1.1.1.2.1.1

/-- **Along a fresh piece after a repeat the closed exterior does not change.** -/
theorem closure_after (h : Rep e) {u v t : ℝ} (huv : u < v) (he : e.η u = e.η v) (hvt : v ≤ t)
    (hf : ∀ r, v < r → r ≤ t → ∀ q < r, e.η q ≠ e.η r) : closure (e.domain v) ⊆ closure (e.domain t) := by
  have hη := N24_5.continuous_η_of_generated h.gen
  have hi : InjOn e.η (Icc v t) := by
    intro a ha b hb hab
    rcases lt_trichotomy a b with h1 | h1 | h1
    · exact absurd hab (hf b (ha.1.trans_lt h1) hb.2 a h1)
    · exact h1
    · exact absurd hab.symm (hf a (hb.1.trans_lt h1) ha.2 b h1)
  set A := e.η '' Icc u v
  set B := e.η '' Icc v t
  have hA : IsCompact A := isCompact_Icc.image hη
  have hB : IsCompact B := isCompact_Icc.image hη
  have hAB : A ∪ B = e.η '' Icc u t := by rw [←image_union,Icc_union_Icc_eq_Icc huv.le hvt]
  have hBi : interior B = ∅ := QuantumZipper.interior_image_Icc_eq_empty_of_injOn hη.continuousOn hi
  have hin : A ∩ B = {e.η v} := by
    refine Subset.antisymm ?_ (singleton_subset_iff.2 ⟨⟨v,⟨huv.le,le_rfl⟩,rfl⟩,⟨v,⟨le_rfl,hvt⟩,rfl⟩⟩)
    rintro _ ⟨⟨a,ha,rfl⟩,⟨b,hb,hab⟩⟩
    rcases hb.1.eq_or_lt with h1 | h1
    · rw [mem_singleton_iff,←hab,h1]
    · exact absurd hab.symm (hf b h1 hb.2 a (ha.2.trans_lt h1))
  obtain ⟨R,hR⟩ := (hA.union hB).isBounded.subset_closedBall 0
  refine isClosed_closure.closure_subset_iff.2 fun x hx => mem_closure_iff.2 fun O hO hxO => ?_
  obtain ⟨y,⟨hyO,hyD⟩,hyB⟩ := exists_off (hO.inter (isOpen_domain h.gen v)) ⟨x,hxO,hx⟩ hBi
  refine ⟨pt y,hyO,?_⟩
  rw [domain_after h huv hvt he,←hAB]
  rw [(domain_of_repeat h huv he).2.2] at hyD
  obtain ⟨p,hp,hpR⟩ := exists_far hA hyD R
  have hpK : p ∉ A ∪ B := fun h1 => (not_le.2 hpR) (mem_closedBall_zero_iff.1 (hR h1))
  have hyA : y ∉ A := connectedComponentIn_nonempty_iff.1 ⟨p,hp⟩
  have hpB : p ∈ connectedComponentIn Bᶜ y := by
    rcases hvt.eq_or_lt with h1 | h1
    · have h2 : B = {e.η v} := by change e.η '' Icc v t = _; rw [←h1,Icc_self,image_singleton]
      have h3 : IsPreconnected (Bᶜ : Set ℂ) := by
        rw [h2]; exact (isConnected_compl_singleton_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num) _).isPreconnected
      rw [h3.connectedComponentIn hyB]
      exact fun h4 => hpK (Or.inr h4)
    · rw [(InteractingSLE.YuanCharacterisation.isConnected_compl_image_Icc h1 hη.continuousOn hi).isPreconnected.connectedComponentIn hyB]
      exact fun h4 => hpK (Or.inr h4)
  exact mem_unb hR hpR (QuantumZipper.CA.Topo.janiszewski hA hB (hin ▸ isPreconnected_singleton)
    (fun h1 => h1.elim hyA hyB) hpK hp hpB)

/-- **Before the first repeat the closed exterior is everything.** -/
theorem closure_fresh (h : Rep e) {t : ℝ} (hf : ∀ r ≤ t, ∀ q < r, e.η q ≠ e.η r) : closure (e.domain t) = univ := by
  have hi : InjOn (N74_1Ray.arcFun e t) (Icc 0 1) := by
    intro a ha b hb hab
    unfold N74_1Ray.arcFun at hab
    have key (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) (hx0 : 0 < x) : t+Real.log x ≤ t := by linarith [Real.log_nonpos hx.1 hx.2]
    by_cases h₁ : a ≤ 0 <;> by_cases h₂ : b ≤ 0
    · linarith [ha.1,hb.1]
    · simp only [h₁,h₂,ite_true,ite_false] at hab; exact absurd hab.symm (h.ne _)
    · simp only [h₁,h₂,ite_true,ite_false] at hab; exact absurd hab (h.ne _)
    · simp only [h₁,h₂,ite_false] at hab
      rw [not_le] at h₁ h₂
      rcases lt_trichotomy a b with h3 | h3 | h3
      · exact absurd hab (hf _ (key b hb h₂) _ (by linarith [Real.log_lt_log h₁ h3]))
      · exact h3
      · exact absurd hab.symm (hf _ (key a ha h₁) _ (by linarith [Real.log_lt_log h₂ h3]))
  have hc := N74_1Ray.continuousOn_arcFun h.gen t
  have hd : e.domain t = (pt '' e.trace t)ᶜ := by
    change unboundedComp (e.trace t) = _
    rw [←N74_1Ray.image_arcFun e t]; exact N74_1Arc.unboundedComp_arc hc hi
  have hint : interior (e.trace t) = ∅ := by
    rw [←N74_1Ray.image_arcFun e t]; exact N74_1Kernel.interior_arc_eq_empty hc hi
  refine eq_univ_of_forall fun x => mem_closure_iff.2 fun O hO hxO => ?_
  obtain ⟨y,hyO,hyB⟩ := exists_off hO ⟨x,hxO⟩ hint
  refine ⟨pt y,hyO,?_⟩
  rw [hd]
  rintro ⟨z,hz,hzy⟩
  exact hyB (OnePoint.coe_injective hzy ▸ hz)

end IGBlueprint.Lib.N77_2Fin
