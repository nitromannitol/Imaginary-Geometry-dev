import InteractingSLE.Foundations.Loewner.ConformalImageUnion
import InteractingSLE.Spec.Sec7.ContinuityTargetChange
import InteractingSLE.Spec.Sec7.CounterflowProb2Hull
import InteractingSLE.Spec.Supplement.SB2FinHull

/-! The common cap map carries the filled path hull to the filling
of the actual mapped trace. The proof uses the relative frontier
inside the half-plane and therefore also applies to nonsimple traces. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric
open InteractingSLE QuantumZipper ConformalImage SupercriticalConformalCovariance
namespace IGBlueprint.Lib.N4_1

set_option maxHeartbeats 500000 in
theorem mapped_filling_of_chart {Γ D : Set ℂ} (hΓ : IsCompact Γ)
    (hΓH : ∀ z∈Γ, 0≤z.im) (hA : IsHPHull (fillH Γ))
    (hD : IsOpen D) (hDH : D⊆H) (hAD : fillH Γ⊆D)
    {φ g : ℂ → ℂ} (hφ : IsConformalBijection φ D H) (hφA : IsHPHull (φ '' fillH Γ))
    (hg : ContinuousOn g Γ) (he : ∀ z∈Γ, z∈H → g z=φ z)
    (hr : ∀ z∈Γ, z.im=0 → (g z).im=0) :
    fillH (g '' Γ)=φ '' fillH Γ := by
  let A := fillH Γ
  have hopen : ∀ U : Set ℂ, IsOpen U → U ⊆ D → IsOpen (φ '' U) :=
    fun U hU hUD => QuantumZipper.CA.isOpen_image_of_injOn hD hφ.1 hφ.2.injOn hU hUD
  apply (Sec7.Coding.eq_fillH_of_frontier_subset (hΓ.image_of_continuousOn hg).isClosed hφA.1 hφA.2.1
    hφA.2.2.2.isPathConnected.isConnected.isPreconnected ?_ ?_).symm
  · rintro z ⟨⟨x,hx,rfl⟩,hz⟩
    have hxH : x ∈ H := by
      change 0 < x.im
      rcases (hΓH x hx).eq_or_lt with hx'|hx'
      · exact (ne_of_gt (show 0 < (g x).im from hz) (hr x hx hx'.symm)).elim
      · exact hx'
    exact ⟨x,⟨hxH,Or.inl (subset_closure hx)⟩,(he x hx hxH).symm⟩
  · intro z hz
    obtain ⟨x,hxD,rfl⟩ := hφ.2.surjOn hz.2
    have hxcl : x ∈ closure A := by
      by_contra hn
      let U := D ∩ (closure A)ᶜ
      have hU : IsOpen U := hD.inter isClosed_closure.isOpen_compl
      have hUφ := hopen U hU inter_subset_left
      have hxU : x ∈ U := ⟨hxD,hn⟩
      obtain ⟨y,hy,hya⟩ := mem_closure_iff_nhds.1 hz.1.1 _ (hUφ.mem_nhds ⟨x,hxU,rfl⟩)
      obtain ⟨u,hu,rfl⟩ := hy
      obtain ⟨v,hv,hev⟩ := hya
      have huv := hφ.2.injOn (hAD hv) hu.1 hev
      exact hu.2 (subset_closure (huv ▸ hv))
    have hxfr : x ∈ frontier A := by
      refine ⟨hxcl,fun h => hz.1.2 ?_⟩
      have hiD := interior_subset.trans hAD
      exact mem_interior_iff_mem_nhds.2 (mem_of_superset
        ((hopen (interior A) isOpen_interior hiD).mem_nhds ⟨x,h,rfl⟩) (image_mono interior_subset))
    have hxΓ : x ∈ Γ := hΓ.isClosed.closure_eq ▸
      InteractingSLE.Theorem14.SB.FinRel.frontier_fillH_inter_H_subset Γ ⟨hxfr,(hDH hxD)⟩
    exact ⟨x,hxΓ,he x hxΓ (hDH hxD)⟩

set_option maxHeartbeats 500000 in
theorem mapped_filling {Γ K : Set ℂ} (hΓ : IsCompact Γ)
    (hΓH : ∀ z ∈ Γ, 0 ≤ z.im) (hA : IsHPHull (fillH Γ)) (hK : IsHPHull K)
    (hd : Disjoint (closure K) (closure (fillH Γ)))
    {φ g : ℂ → ℂ} (hφ : IsMapOut K φ) (hg : ContinuousOn g Γ)
    (he : ∀ z ∈ Γ, z ∈ H → g z = φ z)
    (hr : ∀ z ∈ Γ, z.im = 0 → (g z).im = 0) :
    fillH (g '' Γ) = φ '' fillH Γ := by
  let D := H \ K
  let A := fillH Γ
  have hAD : A ⊆ D := fun z hz => ⟨hA.1 hz,fun hk => disjoint_left.1 hd (subset_closure hk) (subset_closure hz)⟩
  have hφA : IsHPHull (φ '' A) := hφ.isHPHull_image_of_disjoint_closure hK hA hd
  exact mapped_filling_of_chart hΓ hΓH hA hK.isOpen sdiff_subset hAD hφ.1 hφA hg he hr

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.mapped_filling

/-! Passive re-targeting maps the filling of every finite protected
trace to the filling of its actual Möbius image. Subsequent
obstacle removal therefore acts on the generating trace itself. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex
open InteractingSLE QuantumZipper SupercriticalConformalCovariance
namespace IGBlueprint.Lib.N4_1

theorem targetChange_filling {a : ℝ} (ha : 0<a) {Γ : Set ℂ}
    (hΓ : IsCompact Γ) (hΓH : ∀ z∈Γ, 0≤z.im) (hne : (a:ℂ)∉Γ)
    (hA : IsHPHull (fillH Γ)) (hφA : IsHPHull (Sec7.targetChange a '' fillH Γ)) :
    fillH (Sec7.targetChange a '' Γ)=Sec7.targetChange a '' fillH Γ := by
  have hhol : DifferentiableOn ℂ (Sec7.targetChange a) H := by
    unfold Sec7.targetChange
    exact differentiableOn_id.div ((differentiableOn_const (a:ℂ)).sub differentiableOn_id)
      (fun z hz => sub_ne_zero.2 (Sec7.ne_ofReal_of_mem_H hz a).symm)
  have hφ : IsConformalBijection (Sec7.targetChange a) H H := ⟨hhol,Sec7.bijOn_targetChange_H ha⟩
  have hc : ContinuousOn (Sec7.targetChange a) Γ := by
    unfold Sec7.targetChange
    exact continuousOn_id.div (continuousOn_const.sub continuousOn_id)
      (fun z hz => sub_ne_zero.2 (fun e => hne (e ▸ hz)))
  exact mapped_filling_of_chart hΓ hΓH hA isOpen_H subset_rfl hA.1 hφ hφA hc
    (fun _ _ _ => rfl) (fun z hz hzi => by rw [Sec7.im_targetChange,hzi,mul_zero,zero_div])

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.targetChange_filling
