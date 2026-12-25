import MoT.Pf.S01_M4de

open Set Function Topology

namespace MoT.Pf.S01_M9

open MoT.Top.Moore

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-! ## Arcs -/

/-- An arc inside another arc with the same ends is the whole of it. -/
lemma arc_eq_of_subset [T2Space X] {A B : Set X} {p q : X} (hA : IsArc A p q) (hB : IsArc B p q)
    (h : A ⊆ B) : A = B := by
  have hAc := MoT.Pf.S01_M4.isPreconnected_of_isArc hA
  obtain ⟨hpA, hqA⟩ := MoT.Pf.S01_M4.ends_mem_of_isArc hA
  obtain ⟨β, hβ, hβi, h0, h1, rfl⟩ := hB
  have he : IsEmbedding β := (hβ.isClosedEmbedding hβi).isEmbedding
  have hs : IsPreconnected (β ⁻¹' A) := by
    rw [← he.isInducing.isPreconnected_image, image_preimage_eq_of_subset h]
    exact hAc
  have hall : Icc (0 : unitInterval) 1 ⊆ β ⁻¹' A :=
    hs.Icc_subset (show β 0 ∈ A by rwa [h0]) (show β 1 ∈ A by rwa [h1])
  refine h.antisymm ?_
  rintro _ ⟨t, rfl⟩
  exact hall ⟨unitInterval.nonneg t, unitInterval.le_one t⟩

/-- A circle which is split into two arcs holds no third arc between the same ends. -/
lemma arc_eq_or [T2Space X] {A B₁ B₂ : Set X} {p q : X} (hA : IsArc A p q) (h1 : IsArc B₁ p q)
    (h2 : IsArc B₂ p q) (hi : B₁ ∩ B₂ = {p, q}) (hAJ : A ⊆ B₁ ∪ B₂) : A = B₁ ∨ A = B₂ := by
  obtain ⟨γ, hγ, hγi, h0, h1', hr⟩ := hA
  have hA : IsArc A p q := ⟨γ, hγ, hγi, h0, h1', hr⟩
  set A' := γ '' Ioo 0 1 with hA'
  have hA'A : A' ⊆ A := hr ▸ image_subset_range _ _
  have hA'c : IsPreconnected A' := isPreconnected_Ioo.image _ hγ.continuousOn
  have hdense : A ⊆ closure A' := by
    rw [← hr]
    rintro _ ⟨t, rfl⟩
    refine image_closure_subset_closure_image hγ ⟨t, ?_, rfl⟩
    rw [closure_Ioo (zero_ne_one' unitInterval)]
    exact ⟨unitInterval.nonneg t, unitInterval.le_one t⟩
  have hdisj : ¬ (A' ∩ (B₁ ∩ B₂)).Nonempty := by
    rintro ⟨x, ⟨t, ht, rfl⟩, hx⟩
    rw [hi] at hx
    rcases hx with hx | hx
    · rw [← h0] at hx
      exact ht.1.ne' (hγi hx)
    · rw [mem_singleton_iff, ← h1'] at hx
      exact ht.2.ne (hγi hx)
  have hB₁ := MoT.Pf.S01_M4.isClosed_of_isArc h1
  have hB₂ := MoT.Pf.S01_M4.isClosed_of_isArc h2
  have hside : A' ⊆ B₁ ∨ A' ⊆ B₂ := by
    by_contra h
    rw [not_or, not_subset, not_subset] at h
    obtain ⟨⟨x, hxA, hx1⟩, ⟨y, hyA, hy2⟩⟩ := h
    exact hdisj (isPreconnected_closed_iff.1 hA'c _ _ hB₁ hB₂ (hA'A.trans hAJ)
      ⟨y, hyA, (hAJ (hA'A hyA)).resolve_right hy2⟩ ⟨x, hxA, (hAJ (hA'A hxA)).resolve_left hx1⟩)
  exact hside.imp (fun h => arc_eq_of_subset hA h1 (hdense.trans (closure_minimal h hB₁)))
    (fun h => arc_eq_of_subset hA h2 (hdense.trans (closure_minimal h hB₂)))

/-- Two arcs with the same ends which together make up the circle are its two halves. -/
lemma arcs_match [T2Space X] {A₁ A₂ B₁ B₂ : Set X} {p q : X} (hA₁ : IsArc A₁ p q)
    (hA₂ : IsArc A₂ p q) (hB₁ : IsArc B₁ p q) (hB₂ : IsArc B₂ p q) (hi : B₁ ∩ B₂ = {p, q})
    (hu : A₁ ∪ A₂ = B₁ ∪ B₂) : A₁ = B₁ ∧ A₂ = B₂ ∨ A₁ = B₂ ∧ A₂ = B₁ := by
  have h1 := arc_eq_or hA₁ hB₁ hB₂ hi (hu ▸ subset_union_left)
  have h2 := arc_eq_or hA₂ hB₁ hB₂ hi (hu ▸ subset_union_right)
  have no : ∀ C D : Set X, IsArc C p q → IsArc D p q → C ∩ D = {p, q} → ¬ D ⊆ C := by
    intro C D _ hD hCD h
    obtain ⟨x, hx, hx'⟩ := MoT.Pf.S01_M4.interior_nonempty_of_isArc hD
    exact hx' (hCD ▸ ⟨h hx, hx⟩)
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · rw [h1, h2, union_self] at hu
    exact absurd (hu ▸ subset_union_right : B₂ ⊆ B₁) (no B₁ B₂ hB₁ hB₂ hi)
  · exact Or.inl ⟨h1, h2⟩
  · exact Or.inr ⟨h1, h2⟩
  · rw [h1, h2, union_self] at hu
    exact absurd (hu ▸ subset_union_left : B₁ ⊆ B₂)
      (no B₂ B₁ hB₂ hB₁ (by rwa [inter_comm]))

/-! ## Faces and tilings -/

/-- A face is one of the two sides of its frontier. -/
lemma face_other (h : SphereLike X) {W : Set X} (hW : IsFace W) :
    ∃ V, IsFace V ∧ frontier V = frontier W ∧ Disjoint W V ∧ (frontier W)ᶜ = W ∪ V := by
  obtain ⟨U, V, hU, hV, hfU, hfV, hUV, hc⟩ := MoT.Pf.S01_M4.SphereLike.jordan h hW.2.2
  have hWc : W ⊆ U ∪ V := by
    rw [← hc]
    intro x hx hxf
    rw [hW.1.frontier_eq] at hxf
    exact hxf.2 hx
  have side : ∀ A B : Set X, IsFace A → frontier A = frontier W → Disjoint A B →
      (frontier W)ᶜ = A ∪ B → W ⊆ A → W = A := by
    intro A B hA hfA _ _ hWA
    refine hWA.antisymm ?_
    refine MoT.Pf.S01_M4.subset_of_disjoint_frontier hW.1 hA.2.1.isPreconnected ?_ ?_
    · rw [← hfA, hA.1.frontier_eq]
      exact disjoint_sdiff_right
    · obtain ⟨x, hx⟩ := hW.2.1.nonempty
      exact ⟨x, hWA hx, hx⟩
  rcases hW.2.1.isPreconnected.subset_or_subset hU.1 hV.1 hUV hWc with h' | h'
  · obtain rfl := side U V hU hfU hUV hc h'
    exact ⟨V, hV, hfV, hUV, hc⟩
  · rw [union_comm] at hc
    obtain rfl := side V U hV hfV hUV.symm hc h'
    exact ⟨U, hU, hfU, hUV.symm, hc⟩

/-- A face is the interior of its closure. -/
lemma face_regular (h : SphereLike X) {W : Set X} (hW : IsFace W) :
    interior (closure W) = W := by
  refine Subset.antisymm (fun x hx => ?_) (interior_maximal subset_closure hW.1)
  obtain ⟨V, hV, hfV, hWV, hc⟩ := face_other h hW
  by_contra hxW
  have hxf : x ∈ frontier W := by
    rw [hW.1.frontier_eq]
    exact ⟨interior_subset hx, hxW⟩
  rw [← hfV, hV.1.frontier_eq] at hxf
  obtain ⟨y, hy, hyV⟩ := mem_closure_iff.1 hxf.1 _ isOpen_interior hx
  exact disjoint_left.1 (hWV.symm.closure_right hV.1) hyV (interior_subset hy)

lemma isClosed_graph (𝒯 : Tiling X) : IsClosed 𝒯.graph :=
  𝒯.finite.isClosed_biUnion fun _ _ => isClosed_frontier

lemma frontier_subset_graph (𝒯 : Tiling X) {W : Set X} (hW : W ∈ 𝒯.faces) :
    frontier W ⊆ 𝒯.graph :=
  subset_biUnion_of_mem (u := frontier) hW

lemma disjoint_graph (𝒯 : Tiling X) {W : Set X} (hW : W ∈ 𝒯.faces) : Disjoint W 𝒯.graph := by
  refine disjoint_iUnion₂_right.2 fun Z hZ => ?_
  by_cases hZW : Z = W
  · subst hZW
    rw [(𝒯.face _ hZ).1.frontier_eq]
    exact disjoint_sdiff_right
  · have : Disjoint Z W := 𝒯.disj hZ hW hZW
    exact ((this.closure_left (𝒯.face _ hW).1).mono_left frontier_subset_closure).symm

/-- A nonempty set lies in only one face of a tiling. -/
lemma face_unique (𝒯 : Tiling X) {W Z A : Set X} (hW : W ∈ 𝒯.faces) (hZ : Z ∈ 𝒯.faces)
    (hA : A.Nonempty) (h₁ : A ⊆ W) (h₂ : A ⊆ Z) : W = Z := by
  by_contra h
  obtain ⟨x, hx⟩ := hA
  exact disjoint_left.1 (𝒯.disj hW hZ h) (h₁ hx) (h₂ hx)

/-- The two faces into which a crosscut cuts a face, with the arcs of the old frontier. -/
lemma split (h : SphereLike X) {W c U₁ U₂ : Set X} {p q : X} (hW : IsFace W)
    (hc : IsCrosscut W c p q) (hU₁ : IsFace U₁) (hU₂ : IsFace U₂) (hd : Disjoint U₁ U₂)
    (hU : W \ c = U₁ ∪ U₂) : ∃ J₁ J₂, IsArc J₁ p q ∧ IsArc J₂ p q ∧ J₁ ∪ J₂ = frontier W ∧
      J₁ ∩ J₂ = {p, q} ∧ frontier U₁ = J₁ ∪ c ∧ frontier U₂ = J₂ ∪ c := by
  obtain ⟨A₁, A₂, J₁, J₂, hA₁, hA₂, hA, hAu, hJ₁, hJ₂, hu, hi, hf₁, hf₂⟩ :=
    MoT.Pf.S01_M4de.SphereLike.theta h hW hc
  have ne : ∀ {A B : Set X}, IsFace A → Disjoint A B → ¬ A ⊆ B := by
    intro A B hA hd h
    obtain ⟨x, hx⟩ := hA.2.1.nonempty
    exact disjoint_left.1 hd hx (h hx)
  have h1 : ∀ A : Set X, IsFace A → A ⊆ W \ c → A ⊆ U₁ ∨ A ⊆ U₂ := fun A hA' hs =>
    hA'.2.1.isPreconnected.subset_or_subset hU₁.1 hU₂.1 hd (hU ▸ hs)
  have h2 : ∀ U : Set X, IsFace U → U ⊆ W \ c → U ⊆ A₁ ∨ U ⊆ A₂ := fun U hU' hs =>
    hU'.2.1.isPreconnected.subset_or_subset hA₁.1 hA₂.1 hA (hAu ▸ hs)
  have hcase : A₁ = U₁ ∧ A₂ = U₂ ∨ A₁ = U₂ ∧ A₂ = U₁ := by
    have a1 := h1 A₁ hA₁ (hAu ▸ subset_union_left)
    have a2 := h1 A₂ hA₂ (hAu ▸ subset_union_right)
    have u1 := h2 U₁ hU₁ (hU ▸ subset_union_left)
    have u2 := h2 U₂ hU₂ (hU ▸ subset_union_right)
    rcases a1 with a1 | a1
    · left
      have e1 : A₁ = U₁ :=
        a1.antisymm (u1.resolve_right fun h => ne hA₁ hA (a1.trans h))
      have a2' : A₂ ⊆ U₂ := a2.resolve_left fun h => ne hA₂ hA.symm (e1 ▸ h)
      exact ⟨e1, a2'.antisymm (u2.resolve_left fun h => ne hU₂ hd.symm (e1 ▸ h))⟩
    · right
      have e1 : A₁ = U₂ :=
        a1.antisymm (u2.resolve_right fun h => ne hA₁ hA (a1.trans h))
      have a2' : A₂ ⊆ U₁ := a2.resolve_right fun h => ne hA₂ hA.symm (e1 ▸ h)
      exact ⟨e1, a2'.antisymm (u1.resolve_left fun h => ne hU₁ hd (e1 ▸ h))⟩
  rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨J₁, J₂, hJ₁, hJ₂, hu, hi, hf₁, hf₂⟩
  · exact ⟨J₂, J₁, hJ₂, hJ₁, by rwa [union_comm], by rwa [inter_comm], hf₂, hf₁⟩

/-! ## The copy of a step -/

/-- The image of an arc under a map which is continuous and injective on a set around it. -/
lemma arc_image {g : X → Y} {Γ A : Set X} {p q : X} (hg : ContinuousOn g Γ) (hi : InjOn g Γ)
    (hA : IsArc A p q) (hAΓ : A ⊆ Γ) : IsArc (g '' A) (g p) (g q) := by
  obtain ⟨γ, hγ, hγi, h0, h1, rfl⟩ := hA
  have hm : ∀ t, γ t ∈ Γ := fun t => hAΓ (mem_range_self t)
  refine ⟨g ∘ γ, hg.comp_continuous hγ hm, fun s t h => hγi (hi (hm s) (hm t) h), ?_, ?_,
    range_comp _ _⟩
  · rw [comp_apply, h0]
  · rw [comp_apply, h1]

/-- The inverse of a continuous injective map on a compact space is continuous on the range. -/
lemma continuousOn_invFun {K : Type*} [TopologicalSpace K] [CompactSpace K] [Nonempty K] [T2Space X]
    {γ : K → X} (hγ : Continuous γ) (hi : Injective γ) : ContinuousOn (invFun γ) (range γ) := by
  rw [continuousOn_iff_isClosed]
  intro t ht
  refine ⟨γ '' t, (ht.isCompact.image hγ).isClosed, ?_⟩
  ext x
  constructor
  · rintro ⟨hx, s, rfl⟩
    rw [mem_preimage, leftInverse_invFun hi] at hx
    exact ⟨⟨s, hx, rfl⟩, mem_range_self _⟩
  · rintro ⟨⟨s, hs, rfl⟩, -⟩
    refine ⟨?_, mem_range_self _⟩
    rw [mem_preimage, leftInverse_invFun hi]
    exact hs

/-- **M9.** A step in `X` is copied in `Y`. -/
theorem SphereLike.copy (hX : SphereLike X) (hY : SphereLike Y) {𝒯 𝒯' : Tiling X} {𝒮 : Tiling Y}
    (m : Match 𝒯 𝒮) (hs : Step 𝒯 𝒯') : ∃ (𝒮' : Tiling Y) (m' : Match 𝒯' 𝒮'), Step 𝒮 𝒮' ∧
      EqOn m'.g m.g 𝒯.graph ∧ ∀ W ∈ 𝒯.faces, ∀ W' ∈ 𝒯'.faces, W' ⊆ W → m'.σ W' ⊆ m.σ W := by
  classical
  have : T2Space X := by
    have := hX.metrizable
    infer_instance
  have : T2Space Y := by
    have := hY.metrizable
    infer_instance
  have : Nonempty Y := by
    have := hY.nontrivial
    infer_instance
  obtain ⟨W, hW, c, p, q, U₁, U₂, hc, hne, hU, hf⟩ := hs
  have hWf := 𝒯.face W hW
  have hZ : m.σ W ∈ 𝒮.faces := m.bij.mapsTo hW
  have hZf := 𝒮.face _ hZ
  have hU₁m : U₁ ∈ 𝒯'.faces := by rw [hf]; exact Or.inr (Or.inl rfl)
  have hU₂m : U₂ ∈ 𝒯'.faces := by rw [hf]; exact Or.inr (Or.inr rfl)
  have hU₁ := 𝒯'.face _ hU₁m
  have hU₂ := 𝒯'.face _ hU₂m
  have hd : Disjoint U₁ U₂ := 𝒯'.disj hU₁m hU₂m hne
  obtain ⟨J₁, J₂, hJ₁, hJ₂, hJu, hJi, hfU₁, hfU₂⟩ := split hX hWf hc hU₁ hU₂ hd hU
  obtain ⟨hpq, hcarc, hpW, hqW, hcW⟩ := hc
  have hfW : frontier W ⊆ 𝒯.graph := frontier_subset_graph 𝒯 hW
  have hpΓ := hfW hpW
  have hqΓ := hfW hqW
  have hfZ : m.g '' frontier W = frontier (m.σ W) := m.bdry W hW
  have hgpq : m.g p ≠ m.g q := fun h => hpq (m.inj hpΓ hqΓ h)
  -- the crosscut of the corresponding face
  obtain ⟨d, hdc⟩ := MoT.Pf.S01_M4de.SphereLike.exists_crosscut hY hZf
    (hfZ ▸ mem_image_of_mem _ hpW) (hfZ ▸ mem_image_of_mem _ hqW) hgpq
  obtain ⟨V₁, V₂, K₁, K₂, hV₁, hV₂, hVd, hVu, hK₁, hK₂, hKu, hKi, hfV₁, hfV₂⟩ :=
    MoT.Pf.S01_M4de.SphereLike.theta hY hZf hdc
  have hJ₁Γ : J₁ ⊆ 𝒯.graph := (hJu ▸ subset_union_left).trans hfW
  have hJ₂Γ : J₂ ⊆ 𝒯.graph := (hJu ▸ subset_union_right).trans hfW
  obtain ⟨V₁, V₂, hV₁, hV₂, hVd, hVu, hfV₁, hfV₂⟩ : ∃ V₁ V₂ : Set Y, IsFace V₁ ∧ IsFace V₂ ∧
      Disjoint V₁ V₂ ∧ m.σ W \ d = V₁ ∪ V₂ ∧ frontier V₁ = m.g '' J₁ ∪ d ∧
      frontier V₂ = m.g '' J₂ ∪ d := by
    have hu : m.g '' J₁ ∪ m.g '' J₂ = K₁ ∪ K₂ := by rw [← image_union, hJu, hfZ, hKu]
    rcases arcs_match (arc_image m.cont m.inj hJ₁ hJ₁Γ) (arc_image m.cont m.inj hJ₂ hJ₂Γ)
      hK₁ hK₂ hKi hu with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact ⟨V₁, V₂, hV₁, hV₂, hVd, hVu, e1 ▸ hfV₁, e2 ▸ hfV₂⟩
    · exact ⟨V₂, V₁, hV₂, hV₁, hVd.symm, by rwa [union_comm], e1 ▸ hfV₂, e2 ▸ hfV₁⟩
  obtain ⟨-, hdarc, hpZ, hqZ, hdZ⟩ := hdc
  -- the parametrizations of the two crosscuts
  have hcarc' := hcarc
  have hdarc' := hdarc
  obtain ⟨γ, hγ, hγi, hγ0, hγ1, hγr⟩ := hcarc'
  obtain ⟨δ, hδ, hδi, hδ0, hδ1, hδr⟩ := hdarc'
  set k : X → Y := δ ∘ invFun γ with hk
  have hkγ : ∀ t, k (γ t) = δ t := fun t => by
    rw [hk, comp_apply, leftInverse_invFun hγi]
  have hkp : k p = m.g p := by rw [← hγ0, hkγ, hδ0, hγ0]
  have hkq : k q = m.g q := by rw [← hγ1, hkγ, hδ1, hγ1]
  have hkimg : k '' c = d := by
    rw [← hγr, ← hδr, ← range_comp]
    exact congrArg range (funext hkγ)
  have hkinj : InjOn k c := by
    rw [← hγr]
    rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ h
    rw [hkγ, hkγ] at h
    rw [hδi h]
  have hkcont : ContinuousOn k c := by
    rw [← hγr]
    exact hδ.comp_continuousOn (continuousOn_invFun hγ hγi)
  have hcΓ : ∀ x ∈ c, x ∈ 𝒯.graph → x = p ∨ x = q := by
    intro x hx hxΓ
    by_contra h
    exact disjoint_left.1 (disjoint_graph 𝒯 hW) (hcW ⟨hx, h⟩) hxΓ
  have hcclosed : IsClosed c := MoT.Pf.S01_M4.isClosed_of_isArc hcarc
  set g' : X → Y := fun x => if x ∈ c then k x else m.g x with hg'
  have hg'c : EqOn g' k c := fun x hx => ite_eq_left hx
  have hg'Γ : EqOn g' m.g 𝒯.graph := by
    intro x hx
    by_cases hxc : x ∈ c
    · rw [hg'c hxc]
      rcases hcΓ x hxc hx with rfl | rfl
      · exact hkp
      · exact hkq
    · exact ite_eq_right hxc
  -- the new faces and graph
  have hgraph : 𝒯'.graph = 𝒯.graph ∪ c := by
    have hfr : frontier U₁ ∪ frontier U₂ = frontier W ∪ c := by
      rw [hfU₁, hfU₂, ← hJu, union_union_union_comm, union_self]
    have hsplit : 𝒯.graph = (⋃ Z ∈ 𝒯.faces \ {W}, frontier Z) ∪ frontier W := by
      conv_lhs => rw [Tiling.graph, ← sdiff_union_of_subset (singleton_subset_iff.2 hW)]
      rw [biUnion_union, biUnion_singleton]
    rw [hsplit, Tiling.graph, hf, biUnion_union, biUnion_pair, hfr, union_assoc]
  have old : ∀ Z ∈ 𝒯.faces \ {W}, Z ≠ U₁ ∧ Z ≠ U₂ := by
    intro Z hZ'
    have : ∀ U : Set X, IsFace U → U ⊆ W → Z ≠ U := by
      rintro U hU' hUW rfl
      exact hZ'.2 (face_unique 𝒯 hZ'.1 hW hU'.2.1.nonempty Subset.rfl hUW)
    exact ⟨this U₁ hU₁ ((hU ▸ subset_union_left : U₁ ⊆ W \ c).trans sdiff_subset),
      this U₂ hU₂ ((hU ▸ subset_union_right : U₂ ⊆ W \ c).trans sdiff_subset)⟩
  have hV₁Z : V₁ ⊆ m.σ W := (hVu ▸ subset_union_left : V₁ ⊆ m.σ W \ d).trans sdiff_subset
  have hV₂Z : V₂ ⊆ m.σ W := (hVu ▸ subset_union_right : V₂ ⊆ m.σ W \ d).trans sdiff_subset
  have hVne : V₁ ≠ V₂ := by
    intro h
    obtain ⟨x, hx⟩ := hV₁.2.1.nonempty
    exact disjoint_left.1 hVd hx (h ▸ hx)
  have hdisjV : ∀ V : Set Y, V ⊆ m.σ W → ∀ Z ∈ 𝒮.faces \ {m.σ W}, Disjoint V Z :=
    fun V hV Z hZ' => (𝒮.disj hZ hZ'.1 (Ne.symm hZ'.2)).mono_left hV
  set F : Set (Set Y) := 𝒮.faces \ {m.σ W} ∪ {V₁, V₂} with hF
  have hV₁F : V₁ ∈ F := Or.inr (Or.inl rfl)
  have hV₂F : V₂ ∈ F := Or.inr (Or.inr rfl)
  have hcl : closure (m.σ W) ⊆ closure V₁ ∪ closure V₂ := by
    have hfr : ∀ V : Set Y, IsFace V → closure V = V ∪ frontier V := fun V hV => by
      rw [hV.1.frontier_eq, union_sdiff_cancel subset_closure]
    rw [hfr _ hZf, hfr _ hV₁, hfr _ hV₂, hfV₁, hfV₂]
    rintro y (hy | hy)
    · by_cases hyd : y ∈ d
      · exact Or.inl (Or.inr (Or.inr hyd))
      · have : y ∈ V₁ ∪ V₂ := hVu ▸ ⟨hy, hyd⟩
        exact this.imp Or.inl Or.inl
    · rw [← hfZ, ← hJu, image_union] at hy
      exact hy.imp (fun h => Or.inr (Or.inl h)) (fun h => Or.inr (Or.inl h))
  let 𝒮' : Tiling Y :=
    { faces := F
      finite := (𝒮.finite.sdiff).union ((finite_singleton _).insert _)
      face := by
        rintro Z (hZ' | rfl | rfl)
        exacts [𝒮.face _ hZ'.1, hV₁, hV₂]
      disj := by
        rintro A (hA | rfl | rfl) B (hB | rfl | rfl) hAB
        · exact 𝒮.disj hA.1 hB.1 hAB
        · exact (hdisjV _ hV₁Z _ hA).symm
        · exact (hdisjV _ hV₂Z _ hA).symm
        · exact hdisjV _ hV₁Z _ hB
        · exact absurd rfl hAB
        · exact hVd
        · exact hdisjV _ hV₂Z _ hB
        · exact hVd.symm
        · exact absurd rfl hAB
      cover := by
        refine eq_univ_of_forall fun y => ?_
        have : y ∈ ⋃ Z ∈ 𝒮.faces, closure Z := by rw [𝒮.cover]; trivial
        obtain ⟨Z, hZ', hy⟩ := mem_iUnion₂.1 this
        by_cases h : Z = m.σ W
        · subst h
          rcases hcl hy with hy | hy
          · exact mem_iUnion₂.2 ⟨V₁, hV₁F, hy⟩
          · exact mem_iUnion₂.2 ⟨V₂, hV₂F, hy⟩
        · exact mem_iUnion₂.2 ⟨Z, Or.inl ⟨hZ', h⟩, hy⟩
      two := ⟨V₁, hV₁F, V₂, hV₂F, hVne⟩ }
  set σ' : Set X → Set Y := fun Z => if Z = U₁ then V₁ else if Z = U₂ then V₂ else m.σ Z with hσ'
  have hσ₁ : σ' U₁ = V₁ := ite_eq_left rfl
  have hσ₂ : σ' U₂ = V₂ := by
    simp only [hσ', ite_eq_right hne.symm, ite_true]
  have hσo : ∀ Z ∈ 𝒯.faces \ {W}, σ' Z = m.σ Z := fun Z hZ' => by
    simp only [hσ', ite_eq_right (old Z hZ').1, ite_eq_right (old Z hZ').2]
  have hσm : ∀ Z ∈ 𝒯.faces \ {W}, m.σ Z ∈ 𝒮.faces \ {m.σ W} := fun Z hZ' =>
    ⟨m.bij.mapsTo hZ'.1, fun h => hZ'.2 (m.bij.injOn hZ'.1 hW h)⟩
  have hnew : ∀ V : Set Y, IsFace V → V ⊆ m.σ W → ∀ Z ∈ 𝒯.faces \ {W}, m.σ Z ≠ V := by
    intro V hV hVZ Z hZ' h
    obtain ⟨x, hx⟩ := hV.2.1.nonempty
    exact disjoint_left.1 (hdisjV V hVZ _ (hσm Z hZ')) hx (h ▸ hx)
  have hbij : BijOn σ' 𝒯'.faces 𝒮'.faces := by
    change BijOn σ' 𝒯'.faces F
    rw [hf]
    refine ⟨?_, ?_, ?_⟩
    · rintro Z (hZ' | rfl | rfl)
      · rw [hσo Z hZ']
        exact Or.inl (hσm Z hZ')
      · rw [hσ₁]
        exact hV₁F
      · rw [hσ₂]
        exact hV₂F
    · rintro A (hA | rfl | rfl) B (hB | rfl | rfl) h
      · rw [hσo A hA, hσo B hB] at h
        exact m.bij.injOn hA.1 hB.1 h
      · rw [hσo A hA, hσ₁] at h
        exact absurd h (hnew V₁ hV₁ hV₁Z A hA)
      · rw [hσo A hA, hσ₂] at h
        exact absurd h (hnew V₂ hV₂ hV₂Z A hA)
      · rw [hσ₁, hσo B hB] at h
        exact absurd h.symm (hnew V₁ hV₁ hV₁Z B hB)
      · rfl
      · rw [hσ₁, hσ₂] at h
        exact absurd h hVne
      · rw [hσ₂, hσo B hB] at h
        exact absurd h.symm (hnew V₂ hV₂ hV₂Z B hB)
      · rw [hσ₂, hσ₁] at h
        exact absurd h.symm hVne
      · rfl
    · rintro V (hV | rfl | rfl)
      · obtain ⟨Z, hZ', rfl⟩ := m.bij.surjOn hV.1
        have hZW : Z ∈ 𝒯.faces \ {W} := ⟨hZ', fun h => hV.2 (congrArg m.σ h)⟩
        exact ⟨Z, Or.inl hZW, hσo Z hZW⟩
      · exact ⟨U₁, Or.inr (Or.inl rfl), hσ₁⟩
      · exact ⟨U₂, Or.inr (Or.inr rfl), hσ₂⟩
  have hcont : ContinuousOn g' 𝒯'.graph := by
    rw [hgraph]
    exact (m.cont.congr hg'Γ).union_of_isClosed (hkcont.congr hg'c) (isClosed_graph 𝒯) hcclosed
  have hgS : ∀ x ∈ 𝒯.graph, m.g x ∈ 𝒮.graph := by
    intro x hx
    obtain ⟨Z, hZ', hxZ⟩ := mem_iUnion₂.1 hx
    exact frontier_subset_graph 𝒮 (m.bij.mapsTo hZ') (m.bdry Z hZ' ▸ mem_image_of_mem _ hxZ)
  have hcross : ∀ x ∈ 𝒯.graph, ∀ y ∈ c, g' x = g' y → x = y := by
    intro x hx y hy h
    rw [hg'Γ hx, hg'c hy] at h
    have hkd : k y ∈ d := hkimg ▸ mem_image_of_mem _ hy
    have hyΓ : y ∈ 𝒯.graph := by
      have : k y = m.g p ∨ k y = m.g q := by
        by_contra hn
        exact disjoint_left.1 (disjoint_graph 𝒮 hZ) (hdZ ⟨hkd, hn⟩) (h ▸ hgS x hx)
      have hpc : p ∈ c := (MoT.Pf.S01_M4.ends_mem_of_isArc hcarc).1
      have hqc : q ∈ c := (MoT.Pf.S01_M4.ends_mem_of_isArc hcarc).2
      rcases this with h' | h'
      · rwa [hkinj hy hpc (h'.trans hkp.symm)]
      · rwa [hkinj hy hqc (h'.trans hkq.symm)]
    refine m.inj hx hyΓ (h.trans ?_)
    rw [← hg'c hy, hg'Γ hyΓ]
  have hinj : InjOn g' 𝒯'.graph := by
    rw [hgraph]
    rintro x (hx | hx) y (hy | hy) h
    · rw [hg'Γ hx, hg'Γ hy] at h
      exact m.inj hx hy h
    · exact hcross x hx y hy h
    · exact (hcross y hy x hx h.symm).symm
    · rw [hg'c hx, hg'c hy] at h
      exact hkinj hx hy h
  have hbdry : ∀ Z ∈ 𝒯'.faces, g' '' frontier Z = frontier (σ' Z) := by
    rw [hf]
    rintro Z (hZ' | rfl | rfl)
    · rw [hσo Z hZ', (hg'Γ.mono (frontier_subset_graph 𝒯 hZ'.1)).image_eq]
      exact m.bdry Z hZ'.1
    · rw [hσ₁, hfU₁, hfV₁, image_union, (hg'Γ.mono hJ₁Γ).image_eq, hg'c.image_eq, hkimg]
    · rw [hσ₂, hfU₂, hfV₂, image_union, (hg'Γ.mono hJ₂Γ).image_eq, hg'c.image_eq, hkimg]
  refine ⟨𝒮', ⟨σ', hbij, g', hcont, hinj, hbdry⟩, ?_, hg'Γ, ?_⟩
  · exact ⟨m.σ W, hZ, d, m.g p, m.g q, V₁, V₂, ⟨hgpq, hdarc, hpZ, hqZ, hdZ⟩, hVne, hVu, rfl⟩
  · intro Z hZ' Z' hZ'' hsub
    change σ' Z' ⊆ m.σ Z
    rw [hf] at hZ''
    rcases hZ'' with h | h | h
    · rw [hσo Z' h]
      have : Z' = Z :=
        face_unique 𝒯 h.1 hZ' (𝒯.face _ h.1).2.1.nonempty Subset.rfl hsub
      rw [this]
    · subst h
      have : W = Z := face_unique 𝒯 hW hZ' hU₁.2.1.nonempty
        ((hU ▸ subset_union_left : Z' ⊆ W \ c).trans sdiff_subset) hsub
      rw [hσ₁, ← this]
      exact hV₁Z
    · rw [mem_singleton_iff] at h
      subst h
      have : W = Z := face_unique 𝒯 hW hZ' hU₂.2.1.nonempty
        ((hU ▸ subset_union_right : Z' ⊆ W \ c).trans sdiff_subset) hsub
      rw [hσ₂, ← this]
      exact hV₂Z

/-! ## Two faces -/

/-- The two faces of a tiling with two faces have the same frontier. -/
lemma two_faces (h : SphereLike X) (𝒯 : Tiling X) (h2 : 𝒯.faces.ncard = 2) :
    ∃ W₁ W₂, W₁ ≠ W₂ ∧ 𝒯.faces = {W₁, W₂} ∧ frontier W₁ = frontier W₂ ∧
      𝒯.graph = frontier W₁ := by
  obtain ⟨W₁, W₂, hne, hf⟩ := ncard_eq_two.1 h2
  have h₁ : W₁ ∈ 𝒯.faces := by rw [hf]; exact Or.inl rfl
  have h₂ : W₂ ∈ 𝒯.faces := by rw [hf]; exact Or.inr rfl
  have hW₁ := 𝒯.face _ h₁
  have hW₂ := 𝒯.face _ h₂
  have hd : Disjoint W₁ W₂ := 𝒯.disj h₁ h₂ hne
  obtain ⟨V, hV, hfV, hWV, hc⟩ := face_other h hW₁
  have hcov : closure W₁ ∪ closure W₂ = univ := by
    have := 𝒯.cover
    rwa [hf, biUnion_pair] at this
  have hVcl : V ⊆ closure W₂ := fun x hx =>
    ((hcov ▸ mem_univ x : x ∈ closure W₁ ∪ closure W₂)).resolve_left fun h' =>
      disjoint_left.1 (hWV.symm.closure_right hV.1) hx h'
  have hVW : V ⊆ W₂ := face_regular h hW₂ ▸ interior_maximal hVcl hV.1
  have hWV₂ : W₂ ⊆ V := by
    intro x hx
    have hx1 : x ∉ closure W₁ := disjoint_left.1 (hd.symm.closure_right hW₂.1) hx
    have : x ∈ (frontier W₁)ᶜ := fun h' => hx1 (frontier_subset_closure h')
    rw [hc] at this
    exact this.resolve_left fun h' => hx1 (subset_closure h')
  have e : W₂ = V := hWV₂.antisymm hVW
  have hfr : frontier W₁ = frontier W₂ := by rw [e, hfV]
  refine ⟨W₁, W₂, hne, hf, hfr, ?_⟩
  rw [Tiling.graph, hf, biUnion_pair, ← hfr, union_self]

/-- **M9'.** Tilings with two faces correspond to each other. -/
theorem SphereLike.match_two (hX : SphereLike X) (hY : SphereLike Y) (𝒯 : Tiling X) (𝒮 : Tiling Y)
    (h₁ : 𝒯.faces.ncard = 2) (h₂ : 𝒮.faces.ncard = 2) : Nonempty (Match 𝒯 𝒮) := by
  classical
  have : T2Space X := by
    have := hX.metrizable
    infer_instance
  have : Nonempty Y := by
    have := hY.nontrivial
    infer_instance
  obtain ⟨W₁, W₂, hW, hf, hfW, hg⟩ := two_faces hX 𝒯 h₁
  obtain ⟨Z₁, Z₂, hZ, hf', hfZ, -⟩ := two_faces hY 𝒮 h₂
  have hW₁ : W₁ ∈ 𝒯.faces := by rw [hf]; exact Or.inl rfl
  have hZ₁ : Z₁ ∈ 𝒮.faces := by rw [hf']; exact Or.inl rfl
  obtain ⟨e, he, hei, her⟩ := (𝒯.face _ hW₁).2.2
  obtain ⟨e', he', hei', her'⟩ := (𝒮.face _ hZ₁).2.2
  have : Nonempty Circle := ⟨1⟩
  set g : X → Y := e' ∘ invFun e with hgd
  have hge : ∀ z, g (e z) = e' z := fun z => by rw [hgd, comp_apply, leftInverse_invFun hei]
  have himg : g '' frontier W₁ = frontier Z₁ := by
    rw [← her, ← her', ← range_comp]
    exact congrArg range (funext hge)
  have hcont : ContinuousOn g (range e) := he'.comp_continuousOn (continuousOn_invFun he hei)
  set σ : Set X → Set Y := fun A => if A = W₁ then Z₁ else Z₂ with hσ
  have hσ₁ : σ W₁ = Z₁ := ite_eq_left rfl
  have hσ₂ : σ W₂ = Z₂ := ite_eq_right hW.symm
  refine ⟨⟨σ, ?_, g, ?_, ?_, ?_⟩⟩
  · rw [hf, hf']
    refine ⟨?_, ?_, ?_⟩
    · rintro A (rfl | rfl)
      · rw [hσ₁]
        exact Or.inl rfl
      · rw [hσ₂]
        exact Or.inr rfl
    · rintro A (rfl | rfl) B (rfl | rfl) h
      · rfl
      · rw [hσ₁, hσ₂] at h
        exact absurd h hZ
      · rw [hσ₂, hσ₁] at h
        exact absurd h.symm hZ
      · rfl
    · rintro B (rfl | rfl)
      · exact ⟨W₁, Or.inl rfl, hσ₁⟩
      · exact ⟨W₂, Or.inr rfl, hσ₂⟩
  · rw [hg, ← her]
    exact hcont
  · rw [hg, ← her]
    rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ h
    rw [hge, hge] at h
    rw [hei' h]
  · rw [hf]
    rintro A (rfl | rfl)
    · rw [hσ₁]
      exact himg
    · rw [hσ₂, ← hfW, ← hfZ]
      exact himg

end MoT.Pf.S01_M9
