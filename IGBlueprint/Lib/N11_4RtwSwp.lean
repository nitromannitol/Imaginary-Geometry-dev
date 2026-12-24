import IGBlueprint.Lib.N11_4RbaTop

/-!
# Node 11.4, `TwinPart`: curves which agree in a window cut the window in the same way

`swap`: two families of points of the sphere, `γ` and `γ'`, over the same compact space, are equal except where both lie in the closed set
`C`; `γ` does not see less than `γ'` (`γ' x = γ' y → γ x = γ y`). Two points which are joined off `C` and off `γ` are joined off `γ'`.
Proof by Eilenberg's criterion: along `C` the function `(z - a)/(z - b)` has a logarithm, and the logarithm along `γ` is carried to `γ'`
by its difference.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric

namespace IGBlueprint.Lib.N11_4Rtw

open IGBlueprint IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N47_2Fin
open QuantumZipper.CA.Topo (HasLogOn hasLogOn_of_not_separates not_separates_of_hasLogOn)

/-- The logarithm is carried from one family to the other. -/
theorem carry {X : Type*} [TopologicalSpace X] [CompactSpace X] {γ γ' : X → ℂ} (h1 : Continuous γ) (h2 : Continuous γ') {C : Set ℂ}
    (hC : IsClosed C) (h : ∀ x, γ x = γ' x ∨ (γ x ∈ C ∧ γ' x ∈ C)) (hf : ∀ x y, γ' x = γ' y → γ x = γ y) {g : ℂ → ℂ}
    (hg : HasLogOn g C) (hK : HasLogOn g (range γ)) : HasLogOn g (range γ') := by
  classical
  obtain ⟨l, lc, le⟩ := hg
  obtain ⟨k, kc, ke⟩ := hK
  set M : X → ℂ := fun x => if γ x = γ' x then 0 else l (γ x) - l (γ' x) with hM
  have M0 : ∀ x, γ x = γ' x → M x = 0 := fun x hx => by rw [hM]; simp [hx]
  have M1 : ∀ x, γ x ∈ C → M x = l (γ x) - l (γ' x) := fun x _ => by
    by_cases e : γ x = γ' x
    · rw [M0 x e, e, sub_self]
    · rw [hM]; simp [e]
  have Mc : Continuous M := by
    rw [← continuousOn_univ]
    have cov : (univ : Set X) = {x | γ x = γ' x} ∪ {x | γ x ∈ C ∧ γ' x ∈ C} := (eq_univ_of_forall h).symm
    rw [cov]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_eq h1 h2) ((hC.preimage h1).inter (hC.preimage h2))
    · exact continuousOn_const.congr fun x hx => M0 x hx
    · exact ((lc.comp h1.continuousOn fun x hx => hx.1).sub (lc.comp h2.continuousOn fun x hx => hx.2)).congr fun x hx => M1 x hx.1
  set F : X → ℂ := fun x => k (γ x) - M x with hF
  have Fc : Continuous F := (continuousOn_univ.1 (kc.comp h1.continuousOn fun x _ => ⟨x, rfl⟩)).sub Mc
  have Ff : Function.FactorsThrough F γ' := fun x y e => by
    have e1 := hf x y e
    have : M x = M y := by rw [hM]; simp only [e1, e]
    show k (γ x) - M x = k (γ y) - M y
    rw [e1, this]
  have ext : ∀ x, Function.extend γ' F 0 (γ' x) = F x := fun x => Ff.extend_apply 0 x
  refine ⟨Function.extend γ' F 0, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have q : IsQuotientMap (rangeFactorization γ') :=
      (h2.subtype_mk _).isClosedMap.isQuotientMap (h2.subtype_mk _) rangeFactorization_surjective
    rw [q.continuous_iff]
    exact Fc.congr fun x => (ext x).symm
  · rintro _ ⟨x, rfl⟩
    rw [ext]
    show Complex.exp (k (γ x) - M x) = _
    by_cases e : γ x = γ' x
    · rw [M0 x e, sub_zero, ke _ ⟨x, rfl⟩, e]
    · obtain ⟨c1, c2⟩ := (h x).resolve_left e
      rw [M1 x c1, Complex.exp_sub, Complex.exp_sub, ke _ ⟨x, rfl⟩, le _ c1, le _ c2]
      have : g (γ x) ≠ 0 := by rw [← le _ c1]; exact Complex.exp_ne_zero _
      field_simp

/-- A point off a closed set and off two points, near a point off the closed set. -/
theorem spare {T : Set Sph} (hT : IsClosed T) {a : Sph} (ha : a ∉ T) (b : Sph) : ∃ l, l ∉ T ∧ l ≠ a ∧ l ≠ b := by
  have ho : T ᶜ ∈ 𝓝 a := hT.isOpen_compl.mem_nhds ha
  have hi : (Tᶜ : Set Sph).Infinite := infinite_of_mem_nhds a ho
  obtain ⟨l, hl, hn⟩ := hi.exists_notMem_finite (toFinite ({a, b} : Set Sph))
  exact ⟨l, hl, fun e => hn (Or.inl e), fun e => hn (Or.inr e)⟩

/-- **Curves which agree in a window cut it in the same way.** -/
theorem swap {X : Type*} [TopologicalSpace X] [CompactSpace X] {γ γ' : X → Sph} (h1 : Continuous γ) (h2 : Continuous γ') {C : Set Sph}
    (hC : IsClosed C) (h : ∀ x, γ x = γ' x ∨ (γ x ∈ C ∧ γ' x ∈ C)) (hf : ∀ x y, γ' x = γ' y → γ x = γ y) {a b : Sph}
    (ha' : a ∉ range γ') (hb' : b ∉ range γ') {P Q : Set Sph} (hP : IsPreconnected P) (hQ : IsPreconnected Q) (hPC : Disjoint P C)
    (hQK : Disjoint Q (range γ)) (aP : a ∈ P) (bP : b ∈ P) (aQ : a ∈ Q) (bQ : b ∈ Q) :
    ∃ E : Set Sph, IsPreconnected E ∧ a ∈ E ∧ b ∈ E ∧ Disjoint E (range γ') := by
  have cK := (isCompact_range h1).isClosed
  have cK' := (isCompact_range h2).isClosed
  have aC := disjoint_left.1 hPC aP
  have bC := disjoint_left.1 hPC bP
  have aK := disjoint_left.1 hQK aQ
  have bK := disjoint_left.1 hQK bQ
  obtain ⟨l, hl, la, lb⟩ := spare ((hC.union cK).union cK') (a := a) (by rintro ((h | h) | h); exacts [aC h, aK h, ha' h]) b
  obtain ⟨m, hm⟩ := SectorSeparation.exists_homeo_pole l
  have fin : ∀ z, z ≠ l → ∃ w : ℂ, pt w = m z := fun z hz =>
    OnePoint.ne_infty_iff_exists.1 fun e => hz (m.injective (e.trans hm.symm))
  have rep : ∀ T : Set Sph, IsClosed T → l ∉ T → ∃ T' : Set ℂ, IsCompact T' ∧ pt '' T' = m '' T := by
    intro T hT hlT
    have hp : pole ∉ m '' T := by
      rintro ⟨q, hq, e⟩
      exact hlT (m.injective (e.trans hm.symm) ▸ hq)
    refine ⟨pt ⁻¹' (m '' T), ((OnePoint.isClosed_iff_of_notMem hp).1 (m.isClosedMap _ hT)).2, ?_⟩
    rw [image_preimage_eq_iff]
    intro q hq
    induction q using OnePoint.rec with
    | infty => exact absurd hq hp
    | coe w => exact ⟨w, rfl⟩
  have lC : l ∉ C := fun x => hl (Or.inl (Or.inl x))
  have lK : ∀ x, γ x ≠ l := fun x e => hl (Or.inl (Or.inr ⟨x, e⟩))
  have lK' : ∀ x, γ' x ≠ l := fun x e => hl (Or.inr ⟨x, e⟩)
  obtain ⟨C₀, cC, eC⟩ := rep C hC lC
  choose δ hδ using fun x => fin (γ x) (lK x)
  choose δ' hδ' using fun x => fin (γ' x) (lK' x)
  have emb : IsOpenEmbedding (pt : ℂ → Sph) := OnePoint.isOpenEmbedding_coe
  have d1 : Continuous δ := emb.isInducing.continuous_iff.2 ((m.continuous.comp h1).congr fun x => (hδ x).symm)
  have d2 : Continuous δ' := emb.isInducing.continuous_iff.2 ((m.continuous.comp h2).congr fun x => (hδ' x).symm)
  have pinj : Function.Injective (pt : ℂ → Sph) := OnePoint.coe_injective
  obtain ⟨a₀, ea⟩ := fin a la.symm
  obtain ⟨b₀, eb⟩ := fin b lb.symm
  have r1 : pt '' range δ = m '' range γ := by
    rw [← range_comp, ← range_comp]; exact congrArg range (funext hδ)
  have r2 : pt '' range δ' = m '' range γ' := by
    rw [← range_comp, ← range_comp]; exact congrArg range (funext hδ')
  have inC : ∀ z w, pt w = m z → (w ∈ C₀ ↔ z ∈ C) := fun z w e => by
    rw [← pinj.mem_set_image, eC, e, m.injective.mem_set_image]
  have join : ∀ {T : Set ℂ} {T' S : Set Sph}, IsCompact T → pt '' T = m '' T' → IsPreconnected S → Disjoint S T' → a ∈ S → b ∈ S →
      b₀ ∈ connectedComponentIn Tᶜ a₀ := by
    intro T T' S hT e hS hd h3 h4
    refine comp_iff hT ?_
    rw [e, ea, eb]
    exact (hS.image m m.continuous.continuousOn).subset_connectedComponentIn (mem_image_of_mem _ h3)
      (by rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, e'⟩; exact disjoint_left.1 hd hs (m.injective e' ▸ ht)) (mem_image_of_mem _ h4)
  have cR : IsCompact (range δ) := isCompact_range d1
  have cR' : IsCompact (range δ') := isCompact_range d2
  have g1 := hasLogOn_of_not_separates cC (join cC eC hP hPC aP bP)
  have g2 := hasLogOn_of_not_separates cR (join cR r1 hQ hQK aQ bQ)
  have g3 : HasLogOn (fun z => (z - a₀) / (z - b₀)) (range δ') := by
    refine carry d1 d2 cC.isClosed (fun x => ?_) (fun x y e => ?_) g1 g2
    · rcases h x with e | ⟨e1, e2⟩
      · left; exact pinj (by rw [hδ, hδ', e])
      · right; exact ⟨(inC _ _ (hδ x)).2 e1, (inC _ _ (hδ' x)).2 e2⟩
    · have : γ' x = γ' y := m.injective (by rw [← hδ', ← hδ', e])
      exact pinj (by rw [hδ, hδ, hf x y this])
  have offr : ∀ z w, pt w = m z → z ∉ range γ' → w ∉ range δ' := by
    rintro z w e hz ⟨x, hx⟩
    exact hz ⟨x, m.injective (by rw [← hδ', hx, e])⟩
  have g4 := not_separates_of_hasLogOn cR' (offr _ _ ea ha') (offr _ _ eb hb') g3
  have a4 : a₀ ∈ (range δ')ᶜ := offr _ _ ea ha'
  refine ⟨m ⁻¹' (pt '' connectedComponentIn (range δ')ᶜ a₀), ?_, ⟨a₀, mem_connectedComponentIn a4, ea⟩, ⟨b₀, g4, eb⟩, ?_⟩
  · rw [show m ⁻¹' (pt '' connectedComponentIn (range δ')ᶜ a₀) = m.symm '' (pt '' connectedComponentIn (range δ')ᶜ a₀) from
      (m.toEquiv.symm.image_eq_preimage_symm _).symm]
    exact (isPreconnected_connectedComponentIn.image _ OnePoint.continuous_coe.continuousOn).image _ m.symm.continuous.continuousOn
  · rw [disjoint_left]
    rintro z ⟨w, hw, e⟩ ⟨x, rfl⟩
    exact connectedComponentIn_subset _ _ hw ⟨x, pinj ((hδ' x).trans e.symm)⟩

end IGBlueprint.Lib.N11_4Rtw
