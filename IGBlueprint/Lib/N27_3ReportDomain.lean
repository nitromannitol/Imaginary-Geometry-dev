import IGBlueprint.Lib.SphereTopology
import IGBlueprint.Lib.N8_2Jordan
import IGBlueprint.Lib.N4_6Component

/-! The chart domain of the launch in node 27.3: the component of a listed
disk minus two reported pasts is simply connected. -/

set_option autoImplicit false
noncomputable section
open Set Topology Metric

namespace IGBlueprint.Lib.N27_3
open IGBlueprint

/-- What a listed disk provides for the topology of its complement. -/
def ConformalDisk (U : Window) : Prop :=
  IsCompact (closure (points U)) ∧ ∃ f : ℂ → ℂ,
    DifferentiableOn ℂ f (ball 0 1) ∧ ContinuousOn f (closure (ball 0 1)) ∧
    InjOn f (closure (ball 0 1)) ∧ f '' ball 0 1 = points U

theorem isOpen_points (U : Window) : IsOpen (points U) := U.isOpen

theorem disk_frontier_connected {U : Window} (hU : ConformalDisk U) :
    IsPreconnected (frontier (points U)) := by
  obtain ⟨-, f, -, hc, hi, hf⟩ := hU
  have hcl : closure (ball (0 : ℂ) 1) = closedBall 0 1 := closure_ball _ one_ne_zero
  rw [hcl] at hc hi
  have hK : IsCompact (f '' closedBall (0 : ℂ) 1) :=
    (isCompact_closedBall _ _).image_of_continuousOn hc
  have hclim : closure (points U) = f '' closedBall (0 : ℂ) 1 := by
    rw [← hf]
    refine Subset.antisymm
      (closure_minimal (image_mono ball_subset_closedBall) hK.isClosed) ?_
    have := ContinuousOn.image_closure (s := ball (0 : ℂ) 1) (f := f) (by rwa [hcl])
    rwa [hcl] at this
  have hfr : frontier (points U) = f '' sphere (0 : ℂ) 1 := by
    rw [(isOpen_points U).frontier_eq, hclim, ← hf,
      ← hi.image_sdiff_subset ball_subset_closedBall, closedBall_sdiff_ball]
  rw [hfr]
  have hr : (1 : Cardinal) < Module.rank ℝ ℂ := by
    rw [Complex.rank_real_complex]; norm_num
  exact (isPreconnected_sphere hr _ _).image f (hc.mono sphere_subset_closedBall)

theorem disk_compl_connected {U : Window} (hU : ConformalDisk U) :
    IsConnected ((onSphere U)ᶜ : Set Sph) := by
  have hA : IsPreconnected (points U)ᶜ :=
    Lib.N8_2Jordan.isPreconnected_compl (isOpen_points U) (disk_frontier_connected hU)
  have himg : IsPreconnected (pt '' (points U)ᶜ) :=
    hA.image _ OnePoint.continuous_coe.continuousOn
  have hpole : pole ∈ closure (pt '' (points U)ᶜ) := by
    rw [_root_.mem_closure_iff]
    intro O hO hp
    have hK := (OnePoint.isOpen_iff_of_mem hp).1 hO
    obtain ⟨z, hz⟩ : ∃ z, z ∉ pt ⁻¹' Oᶜ ∪ closure (points U) := by
      by_contra h
      push_neg at h
      exact noncompact_univ ℂ
        ((hK.2.union hU.1).of_isClosed_subset isClosed_univ fun z _ => h z)
    rw [mem_union, not_or] at hz
    exact ⟨pt z, not_not.1 hz.1, z, fun h => hz.2 (subset_closure h), rfl⟩
  have he : ((onSphere U)ᶜ : Set Sph) = insert pole (pt '' (points U)ᶜ) := by
    ext p
    induction p using OnePoint.rec with
    | infty =>
      refine ⟨fun _ => mem_insert _ _, fun _ => ?_⟩
      rintro ⟨z, -, hz⟩
      exact OnePoint.coe_ne_infty z hz
    | coe z =>
      have h1 : (z : Sph) ∈ onSphere U ↔ z ∈ points U :=
        OnePoint.coe_injective.mem_set_image
      have h2 : (z : Sph) ∈ pt '' (points U)ᶜ ↔ z ∈ (points U)ᶜ :=
        OnePoint.coe_injective.mem_set_image
      have h3 : (z : Sph) ≠ pole := OnePoint.coe_ne_infty z
      rw [mem_compl_iff, h1, mem_insert_iff, or_iff_right h3, h2, mem_compl_iff]
  rw [he]
  exact ⟨⟨pole, mem_insert _ _⟩,
    himg.subset_closure (subset_insert _ _) (insert_subset hpole subset_closure)⟩

/-- A compact connected past which reaches the outside of the disk. -/
def Arm (U : Window) (P : Set ℂ) : Prop :=
  IsCompact P ∧ IsPreconnected P ∧ ∃ z ∈ P, z ∉ points U

theorem domain_component {U : Window} (hU : ConformalDisk U) {P₀ P₁ : Set ℂ}
    (h₀ : Arm U P₀) (h₁ : Arm U P₁) {x : ℂ} (hx : x ∈ points U \ (P₀ ∪ P₁)) :
    let W := connectedComponentIn (points U \ (P₀ ∪ P₁)) x
    IsOpen W ∧ IsConnected W ∧ IsSimplyConnected W := by
  intro W
  set F : Set Sph := (onSphere U)ᶜ ∪ pt '' P₀ ∪ pt '' P₁ with hF
  have hcl : ∀ P : Set ℂ, IsCompact P → IsClosed (pt '' P) := fun P hP =>
    (hP.image OnePoint.continuous_coe).isClosed
  have hopen : IsOpen (onSphere U) :=
    OnePoint.isOpenEmbedding_coe.isOpenMap _ (isOpen_points U)
  have hFc : IsClosed F :=
    (hopen.isClosed_compl.union (hcl _ h₀.1)).union (hcl _ h₁.1)
  have hmem : ∀ z : ℂ, pt z ∈ onSphere U ↔ z ∈ points U := fun z =>
    OnePoint.coe_injective.mem_set_image
  have hpiece : ∀ (A : Set Sph) (P : Set ℂ), IsPreconnected A → Arm U P →
      (onSphere U)ᶜ ⊆ A → IsPreconnected (A ∪ pt '' P) := by
    intro A P hA hP hsub
    obtain ⟨z, hzP, hzU⟩ := hP.2.2
    exact hA.union (pt z) (hsub fun h => hzU ((hmem z).1 h))
      (mem_image_of_mem _ hzP) (hP.2.1.image _ OnePoint.continuous_coe.continuousOn)
  have hVc := disk_compl_connected hU
  have hpole : pole ∈ ((onSphere U)ᶜ : Set Sph) := by
    rintro ⟨z, -, hz⟩
    exact OnePoint.coe_ne_infty z hz
  have hFcon : IsConnected F :=
    ⟨⟨pole, Or.inl (Or.inl hpole)⟩,
      hpiece _ _ (hpiece _ _ hVc.isPreconnected h₀ Subset.rfl) h₁ subset_union_left⟩
  have hpre : pt ⁻¹' Fᶜ = points U \ (P₀ ∪ P₁) := by
    ext z
    have hinj : ∀ P : Set ℂ, pt z ∈ pt '' P ↔ z ∈ P := fun P =>
      OnePoint.coe_injective.mem_set_image
    simp only [hF, mem_preimage, mem_compl_iff, mem_union, mem_sdiff, hinj, hmem,
      not_or, not_not, and_assoc]
  have hxF : pt x ∈ Fᶜ := by
    change x ∈ pt ⁻¹' Fᶜ
    rw [hpre]
    exact hx
  set C := connectedComponentIn Fᶜ (pt x) with hC
  have h := Lib.SphereTopology.isSimplyConnected_preimage_pt hFc hFcon
    (Or.inl (Or.inl hpole)) (U := C) ⟨pt x, hxF, rfl⟩
  have heq : pt ⁻¹' C = W := by
    refine Subset.antisymm ?_ ?_
    · refine h.2.1.isPreconnected.subset_connectedComponentIn
        (show x ∈ pt ⁻¹' C from mem_connectedComponentIn hxF) ?_
      rw [← hpre]
      exact preimage_mono (connectedComponentIn_subset _ _)
    · have himg : IsPreconnected (pt '' W) :=
        isPreconnected_connectedComponentIn.image _ OnePoint.continuous_coe.continuousOn
      have hsub : pt '' W ⊆ C := by
        refine himg.subset_connectedComponentIn
          (mem_image_of_mem _ (mem_connectedComponentIn hx)) ?_
        rintro _ ⟨z, hz, rfl⟩
        change z ∈ pt ⁻¹' Fᶜ
        rw [hpre]
        exact connectedComponentIn_subset _ _ hz
      exact fun z hz => hsub (mem_image_of_mem _ hz)
  rwa [heq] at h

end IGBlueprint.Lib.N27_3
