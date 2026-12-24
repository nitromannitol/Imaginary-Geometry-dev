import IGBlueprint.Lib.N35_1Growth
import IGBlueprint.Lib.N35_1Swept
import IGBlueprint.Lib.SphereTopology
import IGBlueprint.Lib.P6bDefs

/-!
The capacities of the exits of the growth diverge in the inverted domain (`DivStmt`). On the sphere
the complement of the inverted domain is the image of the compact set removed from the plane under
`v ↦ (v - a)⁻¹`, so each of its components has more than one point. Then a path which leaves every
window of an exhaustion has divergent capacity.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.P6b
open IGBlueprint IGBlueprint.Lib

/-- Every component of the complement of the inverted domain has more than one point. -/
private theorem thick_Dt {U : Window} {a : ℂ} {m : ℂ → ℝ} (hD : Dom U m a)
    (hpt : points (Dt U a) = dt U a) : thickBoundary (Dt U a) := by
  set φ : Sph → Sph := invert ∘ translate (-a) with hφ
  have hφc : Continuous φ :=
    SphereTopology.continuous_invert.comp (Homeomorph.addRight (-a)).onePointCongr.continuous
  have hφpt : ∀ v : ℂ, φ (pt v) = if v - a = 0 then pole else pt (v - a)⁻¹ := by
    intro v
    change invert (pt (v + -a)) = _
    rw [← sub_eq_add_neg]
    rfl
  set C : Set Sph := (onSphere U)ᶜ with hC
  set C' : Set Sph := pt '' (points U)ᶜ with hC'
  have hmemC : ∀ v : ℂ, pt v ∈ C ↔ v ∉ points U := by
    intro v
    change ¬(pt v ∈ pt '' points U) ↔ _
    rw [(show Function.Injective pt from OnePoint.coe_injective).mem_set_image]
  have hC'C : C' ⊆ C := by
    rintro _ ⟨v, hv, rfl⟩
    exact (hmemC v).2 hv
  -- the compact part is closed and does not contain the point at infinity
  have hC'cl : IsClosed C' := by
    obtain ⟨R, hR⟩ := hD.outer
    have hKc : IsCompact (points U)ᶜ := by
      refine (isCompact_closedBall (0 : ℂ) R).of_isClosed_subset U.isOpen.isClosed_compl
        fun v hv => ?_
      rw [mem_closedBall, dist_zero_right]
      by_contra h
      exact hv (hR v (not_le.1 h))
    exact (hKc.image OnePoint.continuous_coe).isClosed
  have hinf : IsClosed ({pole} : Set Sph) := isClosed_singleton
  have hsplit : C ⊆ {pole} ∪ C' := by
    intro x hx
    induction x using OnePoint.rec with
    | infty => exact Or.inl rfl
    | coe v => exact Or.inr ⟨v, (hmemC v).1 hx, rfl⟩
  have hinj : InjOn φ C' := by
    rintro _ ⟨v, hv, rfl⟩ _ ⟨v', hv', rfl⟩ h
    change φ (pt v) = φ (pt v') at h
    rw [hφpt, hφpt] at h
    by_cases h1 : v - a = 0 <;> by_cases h2 : v' - a = 0
    · rw [sub_eq_zero.1 h1, sub_eq_zero.1 h2]
    · rw [ite_eq_left h1, ite_eq_right h2] at h
      exact absurd h.symm (OnePoint.coe_ne_infty _)
    · rw [ite_eq_right h1, ite_eq_left h2] at h
      exact absurd h (OnePoint.coe_ne_infty _)
    · rw [ite_eq_right h1, ite_eq_right h2] at h
      have h' := inv_injective (OnePoint.coe_injective h)
      rw [sub_left_injective h']
  have hmaps : MapsTo φ C' (onSphere (Dt U a))ᶜ := by
    rintro _ ⟨v, hv, rfl⟩ ⟨y, hy, h⟩
    rw [hφpt] at h
    by_cases h1 : v - a = 0
    · rw [ite_eq_left h1] at h
      exact OnePoint.coe_ne_infty _ h
    · rw [ite_eq_right h1] at h
      rw [hpt, OnePoint.coe_injective h] at hy
      rcases hy with hy | hy
      · exact inv_ne_zero h1 hy
      · refine hv ?_
        have e : back a (v - a)⁻¹ = v := by
          simp only [back, inv_inv]
          ring
        rwa [e] at hy
  have honto : (onSphere (Dt U a))ᶜ ⊆ φ '' C' := by
    intro x hx
    induction x using OnePoint.rec with
    | infty =>
      refine ⟨pt a, ⟨a, hD.centre, rfl⟩, ?_⟩
      rw [hφpt, ite_eq_left (sub_self a)]
      rfl
    | coe y =>
      have hy : y ∉ dt U a := fun h => hx ⟨y, hpt.symm ▸ h, rfl⟩
      have hy0 : y ≠ 0 := fun h => hy (Or.inl h)
      have hyU : back a y ∉ points U := fun h => hy (Or.inr h)
      have e : back a y - a = y⁻¹ := by
        unfold back
        ring
      refine ⟨pt (back a y), ⟨_, hyU, rfl⟩, ?_⟩
      rw [hφpt, e, ite_eq_right (inv_ne_zero hy0), inv_inv]
      rfl
  -- components
  rintro A ⟨z, hz, rfl⟩
  obtain ⟨x, hx, rfl⟩ := honto hz
  set B : Set Sph := connectedComponentIn C x with hB
  have hxC : x ∈ C := hC'C hx
  have hBC : B ⊆ C := connectedComponentIn_subset _ _
  have hBC' : B ⊆ C' := by
    have hdisj : Disjoint C' ({pole} : Set Sph) := by
      rw [disjoint_singleton_right]
      rintro ⟨v, -, h⟩
      exact OnePoint.coe_ne_infty _ h
    rcases isPreconnected_iff_subset_of_disjoint_closed.1
        (isPreconnected_connectedComponentIn (x := x) (F := C)) C' {pole} hC'cl hinf
        (hBC.trans (hsplit.trans (union_comm _ _).subset))
        (by rw [disjoint_iff_inter_eq_empty.1 hdisj, inter_empty]) with h | h
    · exact h
    · have h1 : x = pole := h (mem_connectedComponentIn hxC)
      exact absurd h1 (disjoint_singleton_right.1 hdisj <| · ▸ hx)
  have hBn : B.Nontrivial :=
    hD.parts B ⟨x, hxC, rfl⟩ fun h => by
      obtain ⟨v, -, hv⟩ := hBC' h
      exact OnePoint.coe_ne_infty _ hv
  have hsub : φ '' B ⊆ connectedComponentIn (onSphere (Dt U a))ᶜ (φ x) :=
    (isPreconnected_connectedComponentIn.image _ hφc.continuousOn).subset_connectedComponentIn
      ⟨x, mem_connectedComponentIn hxC, rfl⟩ (image_subset_iff.2 (hBC'.trans hmaps))
  exact (hBn.image_of_injOn (hinj.mono hBC')).mono hsub

/-- **The capacities of the exits of the growth diverge.** -/
theorem divStmt (h1 : DomainStmt) : DivStmt := by
  intro U a m hD c J hJ
  obtain ⟨hop, hprop, -⟩ := h1 U a m hD
  have hpt : points (Dt U a) = dt U a := hop.interior_eq
  have hm := hprop c
  let W : Window := Dt U a
  let p : Seed := ordinaryInversion 2
  have hp : p.good := N35_1.good_inversion
  have h22 := n22_1 p W (nu a m c) hp hm
  have hE : Exhausts W (exhauster W) := Classical.epsilon_spec h22.2.1
  have hlevel : ∀ n, ∀ᵐ y ∂J, (y.1 n).stoppedAt (exhauster W n) ∧
      (y.1 n).geometricTo (Ray.endTime W y.1 n) := by
    intro n
    have hX : ExitPrescription p (nu a m c) (exhauster W n)
        (exitJoint p (nu a m c) (exhauster W n) W) :=
      Classical.epsilon_spec (h22.1 _ (hE.1 n).1).1.exists
    have h2 : ∀ᵐ x ∂exitJoint p (nu a m c) (exhauster W n) W,
        x.1.stoppedAt (exhauster W n) ∧ x.1.geometricTo (x.1.exitTime (exhauster W n)) := by
      filter_upwards [hX.2.1] with x hx
      exact ⟨hx.1, hx.2.1.1⟩
    have hlaw := hJ.2.2 n
    rw [← hlaw.2] at h2
    exact ae_of_ae_map hlaw.1 h2
  filter_upwards [ae_all_iff.2 hlevel] with y hy
  have h0 : around W 0 = W := N27_5.around_zero W
  have hdiv : divergent W (Ray.geometry W 0 y.1) := by
    refine N26_3.exit_escape hm.2.2.2.1 hm.2.2.1 (thick_Dt hD hpt)
      (by rw [h0]; exact hE) (fun n => ?_)
    rw [h0]
    exact hy n
  have e : (fun n => capacity W (Ray.geometry W 0 y.1 n).finiteTrace) =
      fun n => capacity W ((y.1 n).exitPath (exhauster W n)).finiteTrace := by
    funext n
    have hg : (y.1 n).geometricTo (Ray.endTime (around W 0) y.1 n) := by
      rw [h0]
      exact (hy n).2
    have h1 : (Ray.geometry W 0 y.1 n).finiteTrace =
        (fun w : ℂ => w + 0) '' (y.1 n).trace (Ray.endTime (around W 0) y.1 n) :=
      (N26_3.move_trace hg 0).1
    have h2 : ((y.1 n).exitPath (exhauster W n)).finiteTrace =
        (y.1 n).trace (Ray.endTime W y.1 n) := N26_1.prefixTo_finiteTrace_eq (hy n).2
    rw [h1, h2, h0]
    simp
  unfold divergent at hdiv ⊢
  rwa [e] at hdiv

end IGBlueprint.Lib.P6b
