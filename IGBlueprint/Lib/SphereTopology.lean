import IGBlueprint.Geometry
import Mathlib.Topology.Compactification.OnePoint.Sphere
import InteractingSLE.Foundations.Topology.SimplyConnected

/-!
# Topology of the sphere `Sph = OnePoint ℂ`

* `Sph` is locally connected (and connected).
* Components of an open subset of `Sph` (for instance of the complement of a compact set)
  are regions; their frontier lies in the complement.
* In a connected, locally connected space, the complement of a component of the complement
  of a closed connected set is connected.
* For a closed connected `F ⊆ Sph` through `pole`, the planar part `pt ⁻¹' U` of each
  component `U` of `Fᶜ` is open, connected and simply connected.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.SphereTopology

/-! ## Local connectedness -/

instance locallyConnectedSpace_sph : LocallyConnectedSpace Sph := by
  have hfin : Module.finrank ℝ ℂ + 1 = Fintype.card (Fin 3) := by
    simp [Complex.finrank_real_complex]
  let e : OnePoint ℂ ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    onePointEquivSphereOfFinrankEq hfin
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  have : LocallyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) _
  exact e.isOpenEmbedding.locallyConnectedSpace

instance connectedSpace_sph : ConnectedSpace Sph := inferInstance

/-! ## Components of open sets -/

section General

variable {X : Type} [TopologicalSpace X]

lemma isRegion_of_isComp [LocallyConnectedSpace X] {A U : Set X} (hA : IsOpen A)
    (hU : IsComp A U) : IsRegion U := by
  obtain ⟨z, hz, rfl⟩ := hU
  exact ⟨hA.connectedComponentIn, isConnected_connectedComponentIn_iff.mpr hz⟩

lemma isComp_subset {A U : Set X} (hU : IsComp A U) : U ⊆ A := by
  obtain ⟨z, -, rfl⟩ := hU
  exact connectedComponentIn_subset _ _

/-- The frontier of a component of an open set avoids the open set. -/
lemma frontier_subset_compl_of_isComp [LocallyConnectedSpace X] {A U : Set X} (hA : IsOpen A)
    (hU : IsComp A U) : frontier U ⊆ Aᶜ := by
  obtain ⟨z, hz, rfl⟩ := hU
  intro x hx hxA
  have hxU : x ∉ connectedComponentIn A z := by
    rw [(hA.connectedComponentIn).frontier_eq] at hx
    exact hx.2
  have hW : IsOpen (connectedComponentIn A x) := hA.connectedComponentIn
  have hxW : x ∈ connectedComponentIn A x := mem_connectedComponentIn hxA
  obtain ⟨y, hyW, hyU⟩ := mem_closure_iff.mp (frontier_subset_closure hx) _ hW hxW
  have h1 := connectedComponentIn_eq hyW
  have h2 := connectedComponentIn_eq hyU
  exact hxU (h2 ▸ h1.symm ▸ hxW)

/-- Components of the complement of a closed set are closed only when they are everything:
in a connected, locally connected space, a component `W` of `Cᶜ` for a nonempty closed `C`
has a closure point in `C`. -/
lemma closure_inter_nonempty [LocallyConnectedSpace X] [ConnectedSpace X] {C : Set X}
    (hC : IsClosed C) (hCne : C.Nonempty) {y : X} (hy : y ∉ C) :
    (closure (connectedComponentIn Cᶜ y) ∩ C).Nonempty := by
  by_contra hne
  rw [not_nonempty_iff_eq_empty] at hne
  set W := connectedComponentIn Cᶜ y
  have hWo : IsOpen W := hC.isOpen_compl.connectedComponentIn
  have hcl : closure W ⊆ Cᶜ := fun x hx hxC => (eq_empty_iff_forall_notMem.mp hne) x ⟨hx, hxC⟩
  have hWc : IsPreconnected W := isPreconnected_connectedComponentIn
  have hsub : closure W ⊆ W :=
    hWc.closure.subset_connectedComponentIn (subset_closure (mem_connectedComponentIn hy)) hcl
  have hWcl : IsClosed W := closure_subset_iff_isClosed.mp hsub
  have hWne : W.Nonempty := ⟨y, mem_connectedComponentIn hy⟩
  have huniv : W = univ := (isClopen_iff.mp ⟨hWcl, hWo⟩).resolve_left hWne.ne_empty
  obtain ⟨c, hc⟩ := hCne
  have : c ∈ W := huniv ▸ mem_univ c
  exact connectedComponentIn_subset _ _ this hc

/-- In a connected, locally connected space, the complement of a component of the complement
of a nonempty closed preconnected set is connected. -/
lemma isConnected_compl_of_isComp [LocallyConnectedSpace X] [ConnectedSpace X] {C U : Set X}
    (hC : IsClosed C) (hCc : IsConnected C) (hU : IsComp Cᶜ U) : IsConnected Uᶜ := by
  obtain ⟨c, hc⟩ := hCc.nonempty
  have hCU : C ⊆ Uᶜ := fun x hx hxU => isComp_subset hU hxU hx
  refine ⟨⟨c, hCU hc⟩, isPreconnected_of_forall c fun y hy => ?_⟩
  by_cases hyC : y ∈ C
  · exact ⟨C, hCU, hc, hyC, hCc.isPreconnected⟩
  set W := connectedComponentIn Cᶜ y
  obtain ⟨d, hdW, hdC⟩ := closure_inter_nonempty hC hCc.nonempty hyC
  have hWU : W ⊆ Uᶜ := by
    obtain ⟨z, hz, rfl⟩ := hU
    intro x hxW hxU
    have h1 := connectedComponentIn_eq hxW
    have h2 := connectedComponentIn_eq hxU
    exact hy (h2 ▸ h1.symm ▸ mem_connectedComponentIn hyC)
  have hWd : IsPreconnected (insert d W) :=
    isPreconnected_connectedComponentIn.subset_closure (subset_insert _ _)
      (insert_subset hdW subset_closure)
  refine ⟨C ∪ insert d W, union_subset hCU (insert_subset (hCU hdC) hWU), Or.inl hc,
    Or.inr (mem_insert_of_mem _ (mem_connectedComponentIn hyC)), ?_⟩
  exact hCc.isPreconnected.union d hdC (mem_insert _ _) hWd

end General

/-! ## Regions of the sphere -/

lemma isRegion_of_isComp_compl {F U : Set Sph} (hF : IsCompact F) (hU : IsComp Fᶜ U) :
    IsRegion U :=
  isRegion_of_isComp hF.isClosed.isOpen_compl hU

lemma frontier_subset_of_isComp_compl {F U : Set Sph} (hF : IsClosed F) (hU : IsComp Fᶜ U) :
    frontier U ⊆ F := by
  have := frontier_subset_compl_of_isComp hF.isOpen_compl hU
  rwa [compl_compl] at this

/-! ## Planar parts -/

lemma isOpen_preimage_pt {U : Set Sph} (hU : IsOpen U) : IsOpen (pt ⁻¹' U) :=
  hU.preimage OnePoint.continuous_coe

lemma image_preimage_pt {U : Set Sph} (hU : pole ∉ U) : pt '' (pt ⁻¹' U) = U := by
  refine image_preimage_eq_of_subset fun x hx => ?_
  induction x using OnePoint.rec with
  | infty => exact absurd hx hU
  | coe z => exact ⟨z, rfl⟩

lemma isConnected_preimage_pt {U : Set Sph} (hU : IsConnected U) (hpole : pole ∉ U) :
    IsConnected (pt ⁻¹' U) := by
  have hne : (pt ⁻¹' U).Nonempty := by
    obtain ⟨x, hx⟩ := hU.nonempty
    induction x using OnePoint.rec with
    | infty => exact absurd hx hpole
    | coe z => exact ⟨z, hx⟩
  have h := (OnePoint.isOpenEmbedding_coe (X := ℂ)).isInducing.isPreconnected_image
    (s := pt ⁻¹' U)
  have : ((↑) : ℂ → OnePoint ℂ) '' (pt ⁻¹' U) = U := image_preimage_pt hpole
  rw [this] at h
  exact ⟨hne, h.mp hU.isPreconnected⟩

/-- A bounded component of the complement of the planar part of `U` would split `Uᶜ`. -/
lemma not_isBounded_component {U : Set Sph} (hUc : IsConnected Uᶜ) (hpole : pole ∉ U)
    {a : ℂ} (ha : a ∉ pt ⁻¹' U) (hUo : IsOpen U) :
    ¬ Bornology.IsBounded (connectedComponentIn (pt ⁻¹' U)ᶜ a) := by
  intro hb
  have hcl : IsClosed (pt ⁻¹' U)ᶜ := (isOpen_preimage_pt hUo).isClosed_compl
  obtain ⟨K, hKF, hK, haK, hFK⟩ :=
    InteractingSLE.exists_isCompact_isClosed_diff_of_isBounded_connectedComponentIn hcl ha hb
  set P : Set Sph := pt '' K
  set Q : Set Sph := insert pole (pt '' ((pt ⁻¹' U)ᶜ \ K))
  have hPc : IsClosed P := (hK.image OnePoint.continuous_coe).isClosed
  have hQc : IsClosed Q := by
    refine (OnePoint.isClosed_iff_of_mem (s := Q) (mem_insert _ _)).mpr ?_
    have : ((↑) : ℂ → OnePoint ℂ) ⁻¹' Q = (pt ⁻¹' U)ᶜ \ K := by
      ext z
      simp only [Q, pt, mem_preimage, mem_insert_iff, mem_image]
      constructor
      · rintro (h | ⟨w, hw, hwz⟩)
        · exact absurd h (OnePoint.coe_ne_infty z)
        · rwa [← OnePoint.coe_injective hwz]
      · intro h; exact Or.inr ⟨z, h, rfl⟩
    rw [this]; exact hFK
  have hcover : Uᶜ ⊆ P ∪ Q := by
    intro x hx
    induction x using OnePoint.rec with
    | infty => exact Or.inr (mem_insert _ _)
    | coe z =>
      by_cases hzK : z ∈ K
      · exact Or.inl ⟨z, hzK, rfl⟩
      · exact Or.inr (mem_insert_of_mem _ ⟨z, ⟨hx, hzK⟩, rfl⟩)
  have hPne : (Uᶜ ∩ P).Nonempty := ⟨pt a, hKF haK, a, haK, rfl⟩
  have hQne : (Uᶜ ∩ Q).Nonempty := ⟨pole, hpole, mem_insert _ _⟩
  have hdisj : Disjoint P Q := by
    rw [disjoint_iff_forall_ne]
    rintro _ ⟨z, hz, rfl⟩ y hy rfl
    rcases hy with h | ⟨w, hw, hwz⟩
    · exact OnePoint.coe_ne_infty z h
    · exact hw.2 ((OnePoint.coe_injective hwz) ▸ hz)
  have hinter : Uᶜ ∩ (P ∩ Q) = ∅ := by rw [hdisj.inter_eq, inter_empty]
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp hUc.isPreconnected P Q hPc hQc hcover
    hinter with hP | hQ
  · obtain ⟨y, hyU, hyQ⟩ := hQne
    exact disjoint_left.mp hdisj (hP hyU) hyQ
  · obtain ⟨y, hyU, hyP⟩ := hPne
    exact disjoint_left.mp hdisj hyP (hQ hyU)

/-- **Planar simple connectivity of complementary components.** For a closed connected
`F ⊆ Sph` containing `pole`, the planar part of each component of `Fᶜ` is a simply connected
plane domain. -/
theorem isSimplyConnected_preimage_pt {F U : Set Sph} (hF : IsClosed F) (hFc : IsConnected F)
    (hpole : pole ∈ F) (hU : IsComp Fᶜ U) :
    IsOpen (pt ⁻¹' U) ∧ IsConnected (pt ⁻¹' U) ∧ IsSimplyConnected (pt ⁻¹' U) := by
  have hR := isRegion_of_isComp hF.isOpen_compl hU
  have hpU : pole ∉ U := fun h => isComp_subset hU h hpole
  have hUc : IsConnected Uᶜ := isConnected_compl_of_isComp hF hFc hU
  have ho := isOpen_preimage_pt hR.1
  have hc := isConnected_preimage_pt hR.2 hpU
  exact ⟨ho, hc, InteractingSLE.isSimplyConnected_of_forall_not_isBounded ho hc
    fun a ha => not_isBounded_component hUc hpU ha hR.1⟩

/-! ## Inversion and translation of the sphere -/

lemma invert_pt_of_ne {z : ℂ} (hz : z ≠ 0) : invert (pt z) = pt z⁻¹ := by
  show (if z = 0 then pole else pt z⁻¹) = pt z⁻¹
  simp [hz]

lemma invert_pt_zero : invert (pt 0) = pole := by
  show (if (0 : ℂ) = 0 then pole else pt (0 : ℂ)⁻¹) = pole
  simp

lemma invert_pole : invert pole = pt 0 := rfl

lemma invert_invert (x : Sph) : invert (invert x) = x := by
  induction x using OnePoint.rec with
  | infty => rw [show (OnePoint.infty : Sph) = pole from rfl, invert_pole, invert_pt_zero]
  | coe z =>
    show invert (invert (pt z)) = pt z
    by_cases hz : z = 0
    · rw [hz, invert_pt_zero, invert_pole]
    · rw [invert_pt_of_ne hz, invert_pt_of_ne (inv_ne_zero hz), inv_inv]

lemma continuous_invert : Continuous invert := by
  rw [OnePoint.continuous_iff]
  have hcc : coclosedCompact ℂ = Bornology.cobounded ℂ := by
    rw [coclosedCompact_eq_cocompact, Metric.cobounded_eq_cocompact]
  constructor
  · rw [hcc]
    have h1 : Tendsto (fun z : ℂ => pt z⁻¹) (Bornology.cobounded ℂ) (𝓝 (pt 0)) :=
      (OnePoint.continuous_coe.tendsto 0).comp tendsto_inv₀_cobounded
    have h2 : ∀ᶠ z in Bornology.cobounded ℂ, pt z⁻¹ = invert (z : Sph) := by
      filter_upwards [Bornology.isBounded_singleton (x := (0 : ℂ))] with z hz
      exact (invert_pt_of_ne hz).symm
    exact h1.congr' h2
  · rw [continuous_iff_continuousAt]
    intro z
    by_cases hz : z = 0
    · subst hz
      rw [← continuousWithinAt_compl_self, ContinuousWithinAt]
      have e0 : invert ((0 : ℂ) : Sph) = pole := invert_pt_zero
      rw [e0]
      have h1 : Tendsto (fun z : ℂ => pt z⁻¹) (𝓝[≠] 0) (𝓝 pole) := by
        have := (OnePoint.tendsto_coe_infty (X := ℂ)).comp
          (hcc ▸ (tendsto_inv₀_nhdsNE_zero (α := ℂ)))
        exact this
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with w hw
      exact (invert_pt_of_ne hw).symm
    · have h1 : ContinuousAt (fun w : ℂ => pt w⁻¹) z :=
        OnePoint.continuous_coe.continuousAt.comp (continuousAt_inv₀ hz)
      refine h1.congr ?_
      filter_upwards [isOpen_ne.mem_nhds hz] with w hw
      exact (invert_pt_of_ne hw).symm

/-- `invert` as a homeomorphism of the sphere. -/
def invertHomeo : Sph ≃ₜ Sph where
  toFun := invert
  invFun := invert
  left_inv := invert_invert
  right_inv := invert_invert
  continuous_toFun := continuous_invert
  continuous_invFun := continuous_invert

/-- The homeomorphism `x ↦ 1/(x - p)` of the sphere, sending `pt p` to `pole`. -/
def toPole (p : ℂ) : Sph ≃ₜ Sph :=
  ((Homeomorph.addRight (-p)).onePointCongr).trans invertHomeo

lemma toPole_apply_pt (p z : ℂ) : toPole p (pt z) = invert (pt (z - p)) := by
  simp [toPole, invertHomeo, Homeomorph.onePointCongr, pt, sub_eq_add_neg]

lemma toPole_self (p : ℂ) : toPole p (pt p) = pole := by
  rw [toPole_apply_pt, sub_self, invert_pt_zero]

lemma isComp_image {F U : Set Sph} (h : Sph ≃ₜ Sph) (hU : IsComp F U) : IsComp (h '' F) (h '' U) := by
  obtain ⟨z, hz, rfl⟩ := hU
  exact ⟨h z, mem_image_of_mem h hz, h.image_connectedComponentIn hz⟩

/-- **Simple connectivity of complementary components of a sphere continuum.** For a closed
connected `F ⊆ Sph` and `pt p ∈ F`, the planar part of the image of a component `U` of `Fᶜ`
under `x ↦ 1/(x - p)` is a simply connected plane domain. -/
theorem isSimplyConnected_toPole {F U : Set Sph} (hF : IsClosed F) (hFc : IsConnected F)
    {p : ℂ} (hp : pt p ∈ F) (hU : IsComp Fᶜ U) :
    IsOpen (pt ⁻¹' (toPole p '' U)) ∧ IsConnected (pt ⁻¹' (toPole p '' U)) ∧
      IsSimplyConnected (pt ⁻¹' (toPole p '' U)) := by
  have hU' : IsComp (toPole p '' F)ᶜ (toPole p '' U) := by
    rw [← (toPole p).image_compl]
    exact isComp_image _ hU
  exact isSimplyConnected_preimage_pt ((toPole p).isClosed_image.mpr hF)
    ((toPole p).isConnected_image.mpr hFc) ⟨pt p, hp, toPole_self p⟩ hU'

end IGBlueprint.Lib.SphereTopology
