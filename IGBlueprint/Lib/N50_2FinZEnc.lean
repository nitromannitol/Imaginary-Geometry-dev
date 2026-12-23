import IGBlueprint.Lib.N50_2FinZNea
import IGBlueprint.Lib.N49_2FinUni

/-!
# Node 50.2, step `LastStep`: small neighbourhoods which a curve encloses

`Enc E x O`: a connected neighbourhood of `x` in `O` with the boundary in `E`. `Enc.map`: it passes through a homeomorphism.
`Nst A v`: the curve `A` encloses arbitrarily small neighbourhoods of `v` before a visit of `v`, and after a visit.
`Nst.block`: this passes from a filling to the filling which has it as a block.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real unitInterval

namespace IGBlueprint.Lib.N50_2Fin.LastZ

open IGBlueprint IGBlueprint.Lib

variable {E E' O O' C V W : Set Sph} {x : Sph} {f : SphereMap} {A B : Curve} {u v : ℂ}

/-- **A connected neighbourhood of `x` inside `O`** with its boundary in `E`. -/
def Enc (E : Set Sph) (x : Sph) (O : Set Sph) : Prop := ∃ C, IsOpen C ∧ IsPreconnected C ∧ x ∈ C ∧ closure C ⊆ O ∧ frontier C ⊆ E

theorem Enc.mono (h : Enc E x O) (hE : E ⊆ E') (hO : O ⊆ O') : Enc E' x O' := by
  obtain ⟨C, h1, h2, h3, h4, h5⟩ := h
  exact ⟨C, h1, h2, h3, h4.trans hO, h5.trans hE⟩

/-- The component off `E` is small. -/
theorem Enc.comp (h : Enc E x O) : connectedComponentIn Eᶜ x ⊆ O := by
  obtain ⟨C, h1, h2, h3, h4, h5⟩ := h
  by_cases hx : x ∈ Eᶜ
  · refine Subset.trans (fun y hy => ?_) (subset_closure.trans h4)
    by_contra hn
    have hp : IsPreconnected (connectedComponentIn Eᶜ x) := isPreconnected_connectedComponentIn
    have hcov : connectedComponentIn Eᶜ x ⊆ C ∪ (closure C)ᶜ := fun z hz => by
      by_cases h : z ∈ C
      · exact .inl h
      · refine .inr fun hc => connectedComponentIn_subset _ _ hz (h5 ⟨hc, ?_⟩)
        rwa [h1.interior_eq]
    obtain ⟨z, -, z1, z2⟩ := hp C (closure C)ᶜ h1 isClosed_closure.isOpen_compl hcov ⟨x, mem_connectedComponentIn hx, h3⟩
      ⟨y, hy, (hcov hy).resolve_left hn⟩
    exact z2 (subset_closure z1)
  · rw [connectedComponentIn_eq_empty hx]; exact empty_subset _

/-- **The neighbourhood passes through a homeomorphism.** -/
theorem Enc.map (e : OpenPartialHomeomorph Sph Sph) (h : Enc E x O) (hO : O ⊆ e.source) : Enc (e '' (E ∩ e.source)) (e x) (e '' O) := by
  obtain ⟨C, h1, h2, h3, h4, h5⟩ := h
  have hC : C ⊆ e.source := (subset_closure.trans h4).trans hO
  have hcc : IsClosed (e '' closure C) := (isClosed_closure.isCompact.image_of_continuousOn (e.continuousOn.mono (h4.trans hO))).isClosed
  have h6 : closure (e '' C) ⊆ e '' closure C := closure_minimal (image_mono subset_closure) hcc
  have h7 : IsOpen (e '' C) := e.isOpen_image_of_subset_source h1 hC
  refine ⟨e '' C, h7, h2.image _ (e.continuousOn.mono hC), mem_image_of_mem _ h3, h6.trans (image_mono h4), ?_⟩
  rintro y ⟨y1, y2⟩
  obtain ⟨z, hz, rfl⟩ := h6 y1
  rw [h7.interior_eq] at y2
  refine ⟨z, ⟨h5 ⟨hz, ?_⟩, hO (h4 hz)⟩, rfl⟩
  rw [h1.interior_eq]
  exact fun h => y2 ⟨z, h, rfl⟩

/-- **The chart of a disk is a homeomorphism.** -/
theorem exists_homeo (h : IsUniformization f half V) (hc : ContinuousOn f half) (hV : pole ∉ V) :
    ∃ e : OpenPartialHomeomorph Sph Sph, ⇑e = f ∧ e.source = half ∧ e.target = V := by
  have hb := h.2.2.1
  have ho : IsOpen half := h.1.1
  let e₀ : PartialEquiv Sph Sph := BijOn.toPartialEquiv f half V hb
  have hop : IsOpenMap (half.domRestrict f) := by
    rintro _ ⟨B, hB, rfl⟩
    have e1 : half.domRestrict f '' (Subtype.val ⁻¹' B) = f '' (pt '' (pt ⁻¹' (B ∩ half))) := by
      rw [image_preimage_eq_of_subset (show B ∩ half ⊆ range pt from fun x hx => by obtain ⟨y, -, h⟩ := hx.2; exact ⟨y, h⟩)]
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩; exact ⟨x, ⟨hx, x.2⟩, rfl⟩
      · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, hx.2⟩, hx.1, rfl⟩
    rw [e1]
    refine N36_2Fin.open_img h hV ((hB.inter ho).preimage OnePoint.continuous_coe) fun z hz => ?_
    obtain ⟨w, hw, e⟩ := hz.2
    exact OnePoint.coe_injective e ▸ hw
  exact ⟨OpenPartialHomeomorph.ofContinuousOpenRestrict e₀ hc hop ho, rfl, rfl, rfl⟩

/-! ### Curves -/

/-- **The curve encloses small neighbourhoods** of `v`, before a visit of `v` and after a visit. -/
structure Nst (A : Curve) (v : ℂ) : Prop where
  early : ∀ O ∈ 𝓝 (pt v), ∃ s t : I, s < t ∧ A.run t = pt v ∧ Enc ((fun r : I => A.run r) '' Iic s) (pt v) O
  late : ∀ O ∈ 𝓝 (pt v), ∃ s t : I, t < s ∧ A.run t = pt v ∧ Enc ((fun r : I => A.run r) '' Ici s) (pt v) O

/-- **From a block to the curve.** -/
theorem Nst.push {J : I → I} (hJ : StrictMono J) (hr : ∀ t : I, A.run (J t) = f (B.run t)) (e : OpenPartialHomeomorph Sph Sph) (he : ⇑e = f)
    (hv : pt v ∈ e.source) (hu : f (pt v) = pt u) (h : Nst B v) : Nst A u := by
  have key : ∀ O ∈ 𝓝 (pt u), e.source ∩ f ⁻¹' O ∈ 𝓝 (pt v) := fun O hO => by
    refine inter_mem (e.open_source.mem_nhds hv) ?_
    have := (e.continuousAt hv).preimage_mem_nhds (t := O) (by rw [he, hu]; exact hO)
    rwa [he] at this
  have sub : ∀ O, f '' (e.source ∩ f ⁻¹' O) ⊆ O := fun O => by rintro _ ⟨z, hz, rfl⟩; exact hz.2
  constructor
  · intro O hO
    obtain ⟨s, t, h1, h2, h3⟩ := h.early _ (key O hO)
    have h4 := h3.map e inter_subset_left
    rw [he, hu] at h4
    refine ⟨J s, J t, hJ h1, by rw [hr, h2, hu], h4.mono ?_ (sub O)⟩
    rintro _ ⟨_, ⟨⟨r, hrs, rfl⟩, -⟩, rfl⟩
    exact ⟨J r, hJ.monotone hrs, hr r⟩
  · intro O hO
    obtain ⟨s, t, h1, h2, h3⟩ := h.late _ (key O hO)
    have h4 := h3.map e inter_subset_left
    rw [he, hu] at h4
    refine ⟨J s, J t, hJ h1, by rw [hr, h2, hu], h4.mono ?_ (sub O)⟩
    rintro _ ⟨_, ⟨⟨r, hrs, rfl⟩, -⟩, rfl⟩
    exact ⟨J r, hJ.monotone hrs, hr r⟩

/-- **From the filling of a block to the filling.** -/
theorem Nst.block (hA : N36_2Fin.Sparse A) (hB : N36_2Fin.Sparse B) (tB : B.trace = closure half) (hf : Extended f half V) (hV : pole ∉ V)
    (h1 : A.singleBlock V) (h2 : A.inBlock V = B.map f) (hv : v ∈ H) (hu : f (pt v) = pt u) (h : Nst B v) : Nst A u := by
  obtain ⟨J, j1, -, j2, -⟩ := N49_2Fin.block_clock hA hB tB hf h1 h2
  obtain ⟨e, e1, e2, -⟩ := exists_homeo hf.1 (hf.2.mono subset_closure) hV
  exact h.push j1 j2 e e1 (by rw [e2]; exact ⟨v, hv, rfl⟩) hu

end IGBlueprint.Lib.N50_2Fin.LastZ
