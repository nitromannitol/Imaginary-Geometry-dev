import IGBlueprint.Lib.SphereTopology
import InteractingSLE.Spec.Sec6.DiskCaratheodory
import InteractingSLE.Foundations.Topology.PathComplement.Torhorst
import InteractingSLE.Foundations.Complex.Kernel

/-!
# Riemann map and Carathéodory extension on the sphere

For a component `U` of the complement of a locally connected continuum `F ⊆ Sph`, an `f` with
`Extended f disc U`. Route: send two points of `F` to `0` and `pole`, take a branch of the square
root (the preimage of `F` under squaring is again a locally connected continuum), invert about a
point of the other sheet to get a bounded plane domain, and apply the Riemann map, Torhorst's
theorem and Carathéodory's extension from Leo's library.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Function

namespace IGBlueprint.Lib.SphereRiemann

open IGBlueprint.Lib.SphereTopology

/-! ## Squaring and negation on the sphere -/

/-- The squaring map of the sphere. -/
def sq : Sph → Sph := OnePoint.map (fun z : ℂ => z ^ 2)

/-- Negation on the sphere. -/
def negS : Sph → Sph := OnePoint.map (fun z : ℂ => -z)

lemma sq_pt (z : ℂ) : sq (pt z) = pt (z ^ 2) := rfl
lemma sq_pole : sq pole = pole := rfl
lemma negS_pt (z : ℂ) : negS (pt z) = pt (-z) := rfl
lemma negS_pole : negS pole = pole := rfl

lemma negS_negS (x : Sph) : negS (negS x) = x := by
  induction x using OnePoint.rec with
  | infty => rfl
  | coe z => show pt (- -z) = pt z; rw [neg_neg]

lemma sq_negS (x : Sph) : sq (negS x) = sq x := by
  induction x using OnePoint.rec with
  | infty => rfl
  | coe z => show pt ((-z) ^ 2) = pt (z ^ 2); rw [neg_sq]

lemma pt_injective : Injective pt := OnePoint.coe_injective

lemma pt_ne_pole (z : ℂ) : pt z ≠ pole := OnePoint.coe_ne_infty z

lemma sq_eq_iff (x y : Sph) : sq x = sq y ↔ y = x ∨ y = negS x := by
  constructor
  · intro h
    induction x using OnePoint.rec with
    | infty =>
      induction y using OnePoint.rec with
      | infty => exact Or.inl rfl
      | coe w => exact absurd h.symm (pt_ne_pole _)
    | coe z =>
      induction y using OnePoint.rec with
      | infty => exact absurd h (pt_ne_pole _)
      | coe w =>
        have h' : z ^ 2 = w ^ 2 := pt_injective h
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp h' with h1 | h1
        · exact Or.inl (congrArg pt h1.symm)
        · exact Or.inr (by show pt w = pt (-z); rw [h1, neg_neg])
  · rintro (rfl | rfl)
    · rfl
    · exact (sq_negS x).symm

lemma sq_surjective : Surjective sq := by
  intro y
  induction y using OnePoint.rec with
  | infty => exact ⟨pole, rfl⟩
  | coe w =>
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq w (by norm_num : 0 < 2)
    exact ⟨pt z, by rw [sq_pt, hz]; rfl⟩

lemma cobounded_eq_coclosedCompact : Bornology.cobounded ℂ = coclosedCompact ℂ := by
  rw [coclosedCompact_eq_cocompact, Metric.cobounded_eq_cocompact]

lemma continuous_sq : Continuous sq := by
  refine OnePoint.continuous_map_iff.mpr ⟨continuous_pow 2, ?_⟩
  rw [← cobounded_eq_coclosedCompact]
  exact tendsto_pow_cobounded_cobounded two_ne_zero

lemma continuous_negS : Continuous negS := by
  refine OnePoint.continuous_map_iff.mpr ⟨continuous_neg, ?_⟩
  rw [← cobounded_eq_coclosedCompact]
  exact tendsto_neg_cobounded

lemma isClosedMap_sq : IsClosedMap sq := continuous_sq.isClosedMap

lemma negS_mem_preimage {N : Set Sph} {x : Sph} (hx : x ∈ sq ⁻¹' N) : negS x ∈ sq ⁻¹' N := by
  simpa [mem_preimage, sq_negS] using hx

/-! ## Preimages of preconnected sets under squaring -/

/-- Separations of `sq ⁻¹' N` by negation-invariant closed sets come from separations of `N`. -/
lemma core {N u v : Set Sph} (hN : IsPreconnected N) (hu : IsClosed u) (hv : IsClosed v)
    (hus : ∀ x, x ∈ u → negS x ∈ u) (hvs : ∀ x, x ∈ v → negS x ∈ v)
    (hcov : sq ⁻¹' N ⊆ u ∪ v) (hdis : sq ⁻¹' N ∩ (u ∩ v) = ∅) :
    sq ⁻¹' N ⊆ u ∨ sq ⁻¹' N ⊆ v := by
  have hcov' : N ⊆ sq '' u ∪ sq '' v := by
    intro y hy
    obtain ⟨x, rfl⟩ := sq_surjective y
    rcases hcov (show x ∈ sq ⁻¹' N from hy) with h | h
    · exact Or.inl ⟨x, h, rfl⟩
    · exact Or.inr ⟨x, h, rfl⟩
  have hdis' : N ∩ (sq '' u ∩ sq '' v) = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr ?_
    rintro y ⟨hy, ⟨a, ha, rfl⟩, ⟨b, hb, hab⟩⟩
    have hbN : b ∈ sq ⁻¹' N := by simpa [mem_preimage, hab] using hy
    have hbu : b ∈ u := by
      rcases (sq_eq_iff a b).mp hab.symm with h | h
      · rw [h]; exact ha
      · rw [h]; exact hus a ha
    exact (eq_empty_iff_forall_notMem.mp hdis) b ⟨hbN, hbu, hb⟩
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp hN _ _ (isClosedMap_sq u hu)
    (isClosedMap_sq v hv) hcov' hdis' with h | h
  · left
    intro x hx
    obtain ⟨a, ha, hax⟩ := h hx
    rcases (sq_eq_iff a x).mp hax with h1 | h1
    · rw [h1]; exact ha
    · rw [h1]; exact hus a ha
  · right
    intro x hx
    obtain ⟨a, ha, hax⟩ := h hx
    rcases (sq_eq_iff a x).mp hax with h1 | h1
    · rw [h1]; exact hv.closure_eq ▸ subset_closure ha
    · rw [h1]; exact hvs a ha

/-- The preimage under squaring of a preconnected set through `sq x₀`, with `x₀` fixed by
negation (that is `pt 0` or `pole`), is preconnected. -/
lemma isPreconnected_preimage_sq {N : Set Sph} (hN : IsPreconnected N) {x₀ : Sph}
    (hx₀ : sq x₀ ∈ N) (hfix : negS x₀ = x₀) : IsPreconnected (sq ⁻¹' N) := by
  rw [isPreconnected_iff_subset_of_disjoint_closed]
  intro u v hu hv hcov hdis
  have hmem : ∀ {x}, x ∈ sq ⁻¹' N → x ∈ u → x ∉ v := fun {x} hx h1 h2 =>
    (eq_empty_iff_forall_notMem.mp hdis) x ⟨hx, h1, h2⟩
  have hc1 := core (u := u ∩ negS ⁻¹' u) (v := v ∪ negS ⁻¹' v) hN
    (hu.inter (hu.preimage continuous_negS)) (hv.union (hv.preimage continuous_negS))
    (fun x hx => ⟨hx.2, by simpa [mem_preimage, negS_negS] using hx.1⟩)
    (fun x hx => by
      rcases hx with h | h
      · exact Or.inr (by simpa [mem_preimage, negS_negS] using h)
      · exact Or.inl h)
    (fun x hx => by
      by_cases h1 : x ∈ u
      · by_cases h2 : negS x ∈ u
        · exact Or.inl ⟨h1, h2⟩
        · rcases hcov (negS_mem_preimage hx) with h | h
          · exact absurd h h2
          · exact Or.inr (Or.inr h)
      · rcases hcov hx with h | h
        · exact absurd h h1
        · exact Or.inr (Or.inl h))
    (eq_empty_iff_forall_notMem.mpr fun x ⟨hx, ⟨h1, h2⟩, h3⟩ => by
      rcases h3 with h | h
      · exact hmem hx h1 h
      · exact hmem (negS_mem_preimage hx) h2 h)
  have hc2 := core (u := u ∪ negS ⁻¹' u) (v := v ∩ negS ⁻¹' v) hN
    (hu.union (hu.preimage continuous_negS)) (hv.inter (hv.preimage continuous_negS))
    (fun x hx => by
      rcases hx with h | h
      · exact Or.inr (by simpa [mem_preimage, negS_negS] using h)
      · exact Or.inl h)
    (fun x hx => ⟨hx.2, by simpa [mem_preimage, negS_negS] using hx.1⟩)
    (fun x hx => by
      by_cases h1 : x ∈ v
      · by_cases h2 : negS x ∈ v
        · exact Or.inr ⟨h1, h2⟩
        · rcases hcov (negS_mem_preimage hx) with h | h
          · exact Or.inl (Or.inr h)
          · exact absurd h h2
      · rcases hcov hx with h | h
        · exact Or.inl (Or.inl h)
        · exact absurd h h1)
    (eq_empty_iff_forall_notMem.mpr fun x ⟨hx, h3, ⟨h1, h2⟩⟩ => by
      rcases h3 with h | h
      · exact hmem hx h h1
      · exact hmem (negS_mem_preimage hx) h h2)
  rcases hc1 with h | h
  · exact Or.inl (h.trans inter_subset_left)
  rcases hc2 with h' | h'
  · have h0 : x₀ ∈ sq ⁻¹' N := hx₀
    have a1 := h h0
    have a2 := h' h0
    rw [mem_union, mem_preimage, hfix, or_self] at a1 a2
    exact absurd (hmem h0 a2 a1) id
  · exact Or.inr (h'.trans inter_subset_left)

/-- Over a set `O` separated from its negation and covering half of the preimage, the part of the
preimage of a preconnected set in `O` is preconnected. -/
lemma isPreconnected_preimage_sq_inter {N O : Set Sph} (hN : IsPreconnected N) (hO : IsOpen O)
    (hOd : ∀ x ∈ O, negS x ∉ O) (hcov : sq ⁻¹' N ⊆ O ∪ negS ⁻¹' O) :
    IsPreconnected (sq ⁻¹' N ∩ O) := by
  set K := (negS ⁻¹' O)ᶜ with hK
  have hKc : IsClosed K := (hO.preimage continuous_negS).isClosed_compl
  have hKO : ∀ x ∈ sq ⁻¹' N, x ∈ K ↔ x ∈ O := by
    intro x hx
    constructor
    · intro h
      rcases hcov hx with h1 | h1
      · exact h1
      · exact absurd h1 h
    · intro h h1
      exact hOd x h h1
  rw [isPreconnected_iff_subset_of_disjoint_closed]
  intro u v hu hv hcovV hdis
  have hmem : ∀ {x}, x ∈ sq ⁻¹' N → x ∈ O → x ∈ u → x ∉ v := fun {x} hx hxO h1 h2 =>
    (eq_empty_iff_forall_notMem.mp hdis) x ⟨⟨hx, hxO⟩, h1, h2⟩
  have hsym : ∀ w : Set Sph, ∀ x, x ∈ (w ∩ K) ∪ negS ⁻¹' (w ∩ K) →
      negS x ∈ (w ∩ K) ∪ negS ⁻¹' (w ∩ K) := by
    intro w x hx
    rcases hx with h | h
    · exact Or.inr (by simpa [mem_preimage, negS_negS] using h)
    · exact Or.inl h
  have hcl : ∀ w : Set Sph, IsClosed w → IsClosed ((w ∩ K) ∪ negS ⁻¹' (w ∩ K)) := fun w hw =>
    (hw.inter hKc).union ((hw.inter hKc).preimage continuous_negS)
  have hc := core (u := (u ∩ K) ∪ negS ⁻¹' (u ∩ K)) (v := (v ∩ K) ∪ negS ⁻¹' (v ∩ K)) hN
    (hcl u hu) (hcl v hv) (hsym u) (hsym v)
    (fun x hx => by
      by_cases hxO : x ∈ O
      · have hxK := (hKO x hx).mpr hxO
        rcases hcovV ⟨hx, hxO⟩ with h | h
        · exact Or.inl (Or.inl ⟨h, hxK⟩)
        · exact Or.inr (Or.inl ⟨h, hxK⟩)
      · have hnO : negS x ∈ O := by
          rcases hcov hx with h | h
          · exact absurd h hxO
          · exact h
        have hn := negS_mem_preimage hx
        have hnK := (hKO _ hn).mpr hnO
        rcases hcovV ⟨hn, hnO⟩ with h | h
        · exact Or.inl (Or.inr ⟨h, hnK⟩)
        · exact Or.inr (Or.inr ⟨h, hnK⟩))
    (eq_empty_iff_forall_notMem.mpr fun x ⟨hx, h1, h2⟩ => by
      have hn := negS_mem_preimage hx
      rcases h1 with ⟨a1, k1⟩ | ⟨a1, k1⟩ <;> rcases h2 with ⟨a2, k2⟩ | ⟨a2, k2⟩
      · exact hmem hx ((hKO x hx).mp k1) a1 a2
      · exact hOd x ((hKO x hx).mp k1) ((hKO _ hn).mp k2)
      · exact hOd x ((hKO x hx).mp k2) ((hKO _ hn).mp k1)
      · exact hmem hn ((hKO _ hn).mp k1) a1 a2)
  rcases hc with h | h
  · left
    rintro x ⟨hx, hxO⟩
    rcases h hx with ⟨a, -⟩ | ⟨-, k⟩
    · exact a
    · exact absurd ((hKO _ (negS_mem_preimage hx)).mp k) (hOd x hxO)
  · right
    rintro x ⟨hx, hxO⟩
    rcases h hx with ⟨a, -⟩ | ⟨-, k⟩
    · exact a
    · exact absurd ((hKO _ (negS_mem_preimage hx)).mp k) (hOd x hxO)

/-! ## Local connectedness of subsets -/

section LocConn

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Local connectedness of a subset, stated in the ambient space. -/
def LocConn (S : Set X) : Prop :=
  ∀ x ∈ S, ∀ O ∈ 𝓝 x, ∃ V ⊆ S ∩ O, IsPreconnected V ∧ V ∈ 𝓝[S] x

lemma locConn_of_locallyConnectedSpace (S : Set X) [hS : LocallyConnectedSpace S] : LocConn S := by
  intro x hx O hO
  have hO' : Subtype.val ⁻¹' O ∈ 𝓝 (⟨x, hx⟩ : S) :=
    continuous_subtype_val.continuousAt.preimage_mem_nhds hO
  obtain ⟨V', hV', hVc, hVO⟩ :=
    (locallyConnectedSpace_iff_connected_subsets.mp inferInstance) _ _ hO'
  refine ⟨Subtype.val '' V', ?_, hVc.image _ continuous_subtype_val.continuousOn, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact ⟨y.2, hVO hy⟩
  · rw [nhdsWithin_eq_map_subtype_coe hx]
    exact image_mem_map hV'

lemma locallyConnectedSpace_of_locConn {S : Set X} (h : LocConn S) : LocallyConnectedSpace S := by
  rw [locallyConnectedSpace_iff_connected_subsets]
  rintro ⟨x, hx⟩ U hU
  obtain ⟨O, hO, hOU⟩ := (mem_nhds_subtype S ⟨x, hx⟩ U).mp hU
  obtain ⟨V, hVS, hVc, hVn⟩ := h x hx O hO
  rw [nhdsWithin_eq_map_subtype_coe hx] at hVn
  refine ⟨Subtype.val ⁻¹' V, hVn, ?_, fun y hy => hOU (hVS hy).2⟩
  rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
    inter_eq_right.mpr (fun y hy => (hVS hy).1)]
  exact hVc

lemma LocConn.image_homeomorph {S : Set X} (hS : LocConn S) (h : X ≃ₜ Y) :
    LocConn (h '' S) := by
  rintro _ ⟨x, hx, rfl⟩ O hO
  obtain ⟨V, hVS, hVc, hVn⟩ := hS x hx (h ⁻¹' O) (h.continuous.continuousAt.preimage_mem_nhds hO)
  refine ⟨h '' V, ?_, hVc.image _ h.continuous.continuousOn, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact ⟨mem_image_of_mem h (hVS hy).1, (hVS hy).2⟩
  · obtain ⟨u, hu, hxu, huV⟩ := mem_nhdsWithin.mp hVn
    refine mem_nhdsWithin.mpr ⟨h '' u, h.isOpenMap u hu, mem_image_of_mem h hxu, ?_⟩
    rintro _ ⟨⟨y, hy, rfl⟩, ⟨y', hy', hyy⟩⟩
    rw [h.injective hyy] at hy'
    exact mem_image_of_mem h (huV ⟨hy, hy'⟩)

end LocConn

lemma locConn_of_pt_image {C : Set ℂ} (h : LocConn (pt '' C)) : LocConn C := by
  intro x hx O hO
  obtain ⟨V, hVS, hVc, hVn⟩ := h (pt x) (mem_image_of_mem pt hx) (pt '' O)
    (OnePoint.isOpenMap_coe.image_mem_nhds hO)
  have hVr : V ⊆ range pt := fun y hy => by
    obtain ⟨z, -, rfl⟩ := (hVS hy).1
    exact mem_range_self z
  refine ⟨pt ⁻¹' V, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨⟨a, ha, hza⟩, ⟨b, hb, hzb⟩⟩ := hVS hz
    exact ⟨pt_injective hza ▸ ha, pt_injective hzb ▸ hb⟩
  · have e : pt '' (pt ⁻¹' V) = V := image_preimage_eq_of_subset hVr
    rw [← OnePoint.isOpenEmbedding_coe.isInducing.isPreconnected_image]
    change IsPreconnected (pt '' (pt ⁻¹' V))
    rw [e]
    exact hVc
  · obtain ⟨u, hu, hxu, huV⟩ := mem_nhdsWithin.mp hVn
    exact mem_nhdsWithin.mpr ⟨pt ⁻¹' u, hu.preimage OnePoint.continuous_coe, hxu,
      fun z ⟨hz1, hz2⟩ => huV ⟨hz1, mem_image_of_mem pt hz2⟩⟩

/-- **Local connectedness of preimages under squaring.** -/
lemma locConn_preimage_sq {F : Set Sph} (hF : LocConn F) : LocConn (sq ⁻¹' F) := by
  intro x hx O hO
  have hO0 : IsOpen (interior O) := isOpen_interior
  have hxO0 : x ∈ interior O := mem_interior_iff_mem_nhds.mpr hO
  -- a neighbourhood of `sq x` whose preimage lies in a given open set containing the fibre
  have key : ∀ O2 : Set Sph, IsOpen O2 → x ∈ O2 → negS x ∈ O2 →
      ∃ O' : Set Sph, IsOpen O' ∧ sq x ∈ O' ∧ sq ⁻¹' O' ⊆ O2 := by
    intro O2 hO2 h1 h2
    refine ⟨(sq '' O2ᶜ)ᶜ, (isClosedMap_sq _ hO2.isClosed_compl).isOpen_compl, ?_, ?_⟩
    · rintro ⟨a, ha, hax⟩
      rcases (sq_eq_iff a x).mp hax with h | h
      · exact ha (h ▸ h1)
      · have : negS x = a := by rw [h, negS_negS]
        exact ha (this ▸ h2)
    · intro y hy
      by_contra hyO
      exact hy ⟨y, hyO, rfl⟩
  by_cases hfix : negS x = x
  · obtain ⟨O', hO', hxO', hsub⟩ := key (interior O) hO0 hxO0 (hfix.symm ▸ hxO0)
    obtain ⟨V, hVS, hVc, hVn⟩ := hF (sq x) hx O' (hO'.mem_nhds hxO')
    have hxV : sq x ∈ V := mem_of_mem_nhdsWithin hx hVn
    refine ⟨sq ⁻¹' V, fun y hy => ⟨(hVS hy).1, interior_subset (hsub (hVS hy).2)⟩,
      isPreconnected_preimage_sq hVc hxV hfix, ?_⟩
    obtain ⟨u, hu, hxu, huV⟩ := mem_nhdsWithin.mp hVn
    exact mem_nhdsWithin.mpr ⟨sq ⁻¹' u, hu.preimage continuous_sq, hxu,
      fun y ⟨hy1, hy2⟩ => huV ⟨hy1, hy2⟩⟩
  · obtain ⟨A, B, hA, hB, hxA, hxB, hAB⟩ := t2_separation (Ne.symm hfix)
    set O1 := interior O ∩ A ∩ negS ⁻¹' B with hO1
    have hO1o : IsOpen O1 := (hO0.inter hA).inter (hB.preimage continuous_negS)
    have hxO1 : x ∈ O1 := ⟨⟨hxO0, hxA⟩, hxB⟩
    have hOd : ∀ y ∈ O1, negS y ∉ O1 := fun y hy hny =>
      disjoint_left.mp hAB hny.1.2 hy.2
    have hnx : negS x ∈ O1 ∪ negS ⁻¹' O1 := Or.inr (by simpa [mem_preimage, negS_negS] using hxO1)
    obtain ⟨O', hO', hxO', hsub⟩ := key (O1 ∪ negS ⁻¹' O1)
      (hO1o.union (hO1o.preimage continuous_negS)) (Or.inl hxO1) hnx
    obtain ⟨V, hVS, hVc, hVn⟩ := hF (sq x) hx O' (hO'.mem_nhds hxO')
    refine ⟨sq ⁻¹' V ∩ O1, fun y hy => ⟨(hVS hy.1).1, interior_subset hy.2.1.1⟩,
      isPreconnected_preimage_sq_inter hVc hO1o hOd
        (fun y hy => hsub (show sq y ∈ O' from (hVS hy).2)), ?_⟩
    obtain ⟨u, hu, hxu, huV⟩ := mem_nhdsWithin.mp hVn
    exact mem_nhdsWithin.mpr ⟨sq ⁻¹' u ∩ O1, (hu.preimage continuous_sq).inter hO1o,
      ⟨hxu, hxO1⟩, fun y ⟨⟨hy1, hy2⟩, hy3⟩ => ⟨huV ⟨hy1, hy3⟩, hy2⟩⟩

/-! ## The plane chart and chart holomorphy -/

lemma value_pt (z : ℂ) : value (pt z) = z := rfl

lemma range_pt_mem_nhds (z : ℂ) : range pt ∈ 𝓝 (pt z) :=
  OnePoint.isOpen_range_coe.mem_nhds (mem_range_self z)

lemma continuousAt_value (z : ℂ) : ContinuousAt value (pt z) :=
  (OnePoint.isOpenEmbedding_coe.continuousAt_iff (g := value)).mp continuousAt_id

/-- Holomorphy of a sphere map at a finite point, read in the plane chart. -/
def HoloAt (g : Sph → Sph) (w : ℂ) : Prop := DifferentiableAt ℂ (value ∘ g ∘ pt) w

lemma HoloAt.comp {g g' : Sph → Sph} {w u : ℂ} (hg : HoloAt g w) (hgc : ContinuousAt g (pt w))
    (hu : g (pt w) = pt u) (hg' : HoloAt g' u) : HoloAt (g' ∘ g) w := by
  have hev : ∀ᶠ w' in 𝓝 w, g (pt w') ∈ range pt := by
    have ht : Tendsto (g ∘ pt) (𝓝 w) (𝓝 (pt u)) := by
      rw [← hu]; exact hgc.comp OnePoint.continuous_coe.continuousAt
    exact ht (range_pt_mem_nhds u)
  have hval : (value ∘ g ∘ pt) w = u := by simp only [Function.comp_apply, hu, value_pt]
  have hd : DifferentiableAt ℂ ((value ∘ g' ∘ pt) ∘ (value ∘ g ∘ pt)) w := by
    refine DifferentiableAt.comp w ?_ hg
    rw [hval]; exact hg'
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [hev] with w' hw'
  obtain ⟨v, hv⟩ := hw'
  simp only [Function.comp_apply, ← hv, value_pt]

lemma holoAt_sq (w : ℂ) : HoloAt sq w := by
  show DifferentiableAt ℂ (fun z : ℂ => z ^ 2) w
  exact differentiableAt_id.pow 2

/-- Translation of the sphere. -/
def shiftH (c : ℂ) : Sph ≃ₜ Sph := (Homeomorph.addRight c).onePointCongr

lemma shiftH_pt (c z : ℂ) : shiftH c (pt z) = pt (z + c) := rfl
lemma shiftH_pole (c : ℂ) : shiftH c pole = pole := rfl

lemma shiftH_symm (a : ℂ) : (shiftH a).symm = shiftH (-a) := by
  ext x
  rw [Homeomorph.symm_apply_eq]
  induction x using OnePoint.rec with
  | infty => rfl
  | coe z =>
    show pt z = shiftH a (shiftH (-a) (pt z))
    rw [shiftH_pt, shiftH_pt, neg_add_cancel_right]

lemma holoAt_shiftH (c w : ℂ) : HoloAt (shiftH c) w := by
  show DifferentiableAt ℂ (fun z : ℂ => z + c) w
  exact differentiableAt_id.add_const c

lemma toPole_pole (p : ℂ) : toPole p pole = pt 0 := rfl

lemma toPole_symm_zero (p : ℂ) : (toPole p).symm (pt 0) = pole := by
  rw [Homeomorph.symm_apply_eq, toPole_pole]

lemma toPole_symm_pt (p : ℂ) {u : ℂ} (hu : u ≠ 0) : (toPole p).symm (pt u) = pt (p + u⁻¹) := by
  rw [Homeomorph.symm_apply_eq, toPole_apply_pt, add_sub_cancel_left,
    invert_pt_of_ne (inv_ne_zero hu), inv_inv]

lemma holoAt_toPole_symm (p : ℂ) {u : ℂ} (hu : u ≠ 0) : HoloAt (toPole p).symm u := by
  have hd : DifferentiableAt ℂ (fun z : ℂ => p + z⁻¹) u :=
    (differentiableAt_inv (𝕜 := ℂ) hu).const_add p
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds hu] with z hz
  simp only [Function.comp_apply, toPole_symm_pt p hz, value_pt]

/-! ## From a planar conformal map to `Extended` -/

open SupercriticalConformalCovariance (IsConformalBijection)

lemma isRegion_disc : IsRegion disc :=
  ⟨OnePoint.isOpenMap_coe _ Metric.isOpen_ball,
    (Metric.isConnected_ball (by norm_num : (0 : ℝ) < 1)).image _ OnePoint.continuous_coe.continuousOn⟩

lemma closure_disc_subset : closure disc ⊆ pt '' Metric.closedBall 0 1 :=
  closure_minimal (image_mono Metric.ball_subset_closedBall : pt '' D ⊆ _)
    ((isCompact_closedBall (0 : ℂ) 1).image OnePoint.continuous_coe).isClosed

/-- A conformal map `φ` of the unit disc onto a bounded plane domain `O` with locally connected
frontier, followed by a continuous `Φ : Sph → Sph`, bijective from the copy of `O` onto `U` and
holomorphic in the plane chart where finite, gives `Extended f disc U`. -/
theorem extended_of_conformal {O : Set ℂ} {φ : ℂ → ℂ} {Φ : Sph → Sph} {U : Set Sph}
    (hOo : IsOpen O) (hOb : Bornology.IsBounded O) (hOl : LocallyConnectedSpace (frontier O))
    (hφ : IsConformalBijection φ (Metric.ball 0 1) O) (hΦc : Continuous Φ)
    (hΦ : BijOn Φ (pt '' O) U) (hU : IsRegion U)
    (hΦh : ∀ w ∈ O, Φ (pt w) ≠ pole → HoloAt Φ w) :
    Extended (Φ ∘ pt ∘ extendFrom (Metric.ball 0 1) φ ∘ value) disc U := by
  obtain ⟨heq, hcont, -⟩ := InteractingSLE.Sec6.continuousOn_extendFrom_ball hOo hOb hOl hφ
  set ψ := extendFrom (Metric.ball (0 : ℂ) 1) φ with hψ
  have hfpt : ∀ z ∈ Metric.ball (0 : ℂ) 1, (Φ ∘ pt ∘ ψ ∘ value) (pt z) = Φ (pt (φ z)) := by
    intro z hz
    simp only [Function.comp_apply, value_pt, heq hz]
  have hcl : ContinuousOn (Φ ∘ pt ∘ ψ ∘ value) (closure disc) := by
    refine ContinuousOn.mono ?_ closure_disc_subset
    rintro _ ⟨z, hz, rfl⟩
    have h1 : ContinuousWithinAt (ψ ∘ value) (pt '' Metric.closedBall 0 1) (pt z) := by
      refine ContinuousWithinAt.comp (t := Metric.closedBall 0 1) (hcont z hz)
        (continuousAt_value z).continuousWithinAt ?_
      rintro _ ⟨y, hy, rfl⟩
      exact hy
    exact (hΦc.comp OnePoint.continuous_coe).continuousAt.comp_continuousWithinAt h1
  refine ⟨⟨isRegion_disc, hU, ⟨?_, ?_, ?_⟩, hcl.mono subset_closure, ?_⟩, hcl⟩
  · rintro _ ⟨z, hz, rfl⟩
    rw [hfpt z hz]
    exact hΦ.mapsTo (mem_image_of_mem pt (hφ.2.mapsTo hz))
  · rintro _ ⟨z, hz, rfl⟩ _ ⟨z', hz', rfl⟩ h
    rw [hfpt z hz, hfpt z' hz'] at h
    have h1 := hΦ.injOn (mem_image_of_mem pt (hφ.2.mapsTo hz))
      (mem_image_of_mem pt (hφ.2.mapsTo hz')) h
    rw [hφ.2.injOn hz hz' (pt_injective h1)]
  · intro y hy
    obtain ⟨_, ⟨w, hw, rfl⟩, rfl⟩ := hΦ.surjOn hy
    obtain ⟨z, hz, rfl⟩ := hφ.2.surjOn hw
    exact ⟨pt z, mem_image_of_mem pt hz, hfpt z hz⟩
  · intro z hz hne
    have hzb : z ∈ Metric.ball (0 : ℂ) 1 := by
      obtain ⟨z', hz', h'⟩ := hz
      rwa [← pt_injective h']
    have hψz : ψ z = φ z := heq hzb
    have hφd : DifferentiableAt ℂ φ z :=
      hφ.1.differentiableAt (Metric.isOpen_ball.mem_nhds hzb)
    have hψd : DifferentiableAt ℂ ψ z := hφd.congr_of_eventuallyEq (by
      filter_upwards [Metric.isOpen_ball.mem_nhds hzb] with y hy using heq hy)
    have hΦd : HoloAt Φ (ψ z) := by
      rw [hψz]
      refine hΦh _ (hφ.2.mapsTo hzb) ?_
      rw [← hfpt z hzb]
      exact hne
    show DifferentiableAt ℂ ((value ∘ Φ ∘ pt) ∘ ψ) z
    exact DifferentiableAt.comp z (hΦd : DifferentiableAt ℂ (value ∘ Φ ∘ pt) (ψ z)) hψd

/-! ## Planar parts of sphere sets -/

lemma isComp_eq_of_mem {X : Type} [TopologicalSpace X] {A U : Set X} (hU : IsComp A U) {x : X}
    (hx : x ∈ U) : U = connectedComponentIn A x := by
  obtain ⟨y, -, rfl⟩ := hU
  exact connectedComponentIn_eq hx

lemma isCompact_preimage_pt {F : Set Sph} (hF : IsClosed F) (hp : pole ∉ F) :
    IsCompact (pt ⁻¹' F) := by
  have h := (OnePoint.isOpen_iff_of_mem (s := Fᶜ) hp).mp hF.isOpen_compl
  have h2 := h.2
  rw [preimage_compl, compl_compl] at h2
  exact h2

lemma preimage_pt_connectedComponentIn {A : Set Sph} {z : ℂ}
    (hpA : pole ∉ connectedComponentIn A (pt z)) :
    pt ⁻¹' connectedComponentIn A (pt z) = connectedComponentIn (pt ⁻¹' A) z := by
  by_cases hz : pt z ∈ A
  · apply Subset.antisymm
    · have hc := isConnected_preimage_pt (isConnected_connectedComponentIn_iff.mpr hz) hpA
      exact hc.isPreconnected.subset_connectedComponentIn (mem_connectedComponentIn hz)
        (preimage_mono (connectedComponentIn_subset A (pt z)))
    · have hT : IsPreconnected (pt '' connectedComponentIn (pt ⁻¹' A) z) :=
        isPreconnected_connectedComponentIn.image _ OnePoint.continuous_coe.continuousOn
      have := hT.subset_connectedComponentIn
        (mem_image_of_mem pt (mem_connectedComponentIn (show z ∈ pt ⁻¹' A from hz)))
        (by
          rintro _ ⟨y, hy, rfl⟩
          exact connectedComponentIn_subset (pt ⁻¹' A) z hy)
      exact fun y hy => this (mem_image_of_mem pt hy)
  · rw [connectedComponentIn_eq_empty hz, connectedComponentIn_eq_empty (show z ∉ pt ⁻¹' A from hz),
      preimage_empty]

/-- Planar simple connectivity of a complementary component not through `pole`. -/
theorem isSimplyConnected_preimage_pt' {F U : Set Sph} (hF : IsClosed F) (hFc : IsConnected F)
    (hU : IsComp Fᶜ U) (hpU : pole ∉ U) :
    IsOpen (pt ⁻¹' U) ∧ IsConnected (pt ⁻¹' U) ∧ IsSimplyConnected (pt ⁻¹' U) := by
  have hR := isRegion_of_isComp hF.isOpen_compl hU
  have hUc : IsConnected Uᶜ := isConnected_compl_of_isComp hF hFc hU
  have ho := isOpen_preimage_pt hR.1
  have hc := isConnected_preimage_pt hR.2 hpU
  exact ⟨ho, hc, InteractingSLE.isSimplyConnected_of_forall_not_isBounded ho hc
    fun a ha => not_isBounded_component hUc hpU ha hR.1⟩

lemma bijOn_symm_image (h : Sph ≃ₜ Sph) (S : Set Sph) : BijOn h.symm (h '' S) S := by
  have := (h.symm.injective.injOn (s := h '' S)).bijOn_image
  rwa [h.image_symm, h.preimage_image] at this

lemma exists_pt_mem {S : Set Sph} (hS : S.Nontrivial) : ∃ b : ℂ, pt b ∈ S := by
  obtain ⟨x, hx, y, hy, hxy⟩ := hS
  induction x using OnePoint.rec with
  | infty =>
    induction y using OnePoint.rec with
    | infty => exact absurd rfl hxy
    | coe w => exact ⟨w, hy⟩
  | coe w => exact ⟨w, hx⟩

/-! ## Main theorem -/

/-- **Riemann map with Carathéodory extension on the sphere.** For a compact connected nontrivial
locally connected `F ⊆ Sph` and a component `U` of `Fᶜ` (which may contain `pole` and may be
dense), some `f` uniformizes the disc onto `U` and extends continuously to the closed disc. -/
theorem exists_extended {F U : Set Sph} (hF : IsCompact F) (hFc : IsConnected F)
    (hFn : F.Nontrivial) (hFl : LocallyConnectedSpace F) (hU : IsComp Fᶜ U) :
    ∃ f, Extended f disc U := by
  have hFcl := hF.isClosed
  have hFL : LocConn F := @locConn_of_locallyConnectedSpace _ _ F hFl
  -- move two points of `F` to `pole` and `pt 0`
  obtain ⟨b, hb⟩ := exists_pt_mem hFn
  obtain ⟨c, hc⟩ := exists_pt_mem (hFn.image (toPole b).injective)
  set G : Sph ≃ₜ Sph := (toPole b).trans (shiftH (-c)) with hGdef
  set F2 := G '' F with hF2def
  set U2 := G '' U with hU2def
  have hF2cl : IsClosed F2 := G.isClosed_image.mpr hFcl
  have hF2c : IsConnected F2 := hFc.image G G.continuous.continuousOn
  have hpole2 : pole ∈ F2 := ⟨pt b, hb, by
    show shiftH (-c) (toPole b (pt b)) = pole
    rw [toPole_self, shiftH_pole]⟩
  have hzero2 : pt 0 ∈ F2 := by
    obtain ⟨x, hx, hxc⟩ := hc
    refine ⟨x, hx, ?_⟩
    show shiftH (-c) (toPole b x) = pt 0
    rw [hxc, shiftH_pt, add_neg_cancel]
  have hU2 : IsComp F2ᶜ U2 := by
    have := isComp_image G hU
    rwa [G.image_compl] at this
  have hU2F : ∀ x ∈ U2, x ∉ F2 := fun x hx => isComp_subset hU2 hx
  have hF2L : LocConn F2 := hFL.image_homeomorph G
  -- the preimage under squaring
  set F3 := sq ⁻¹' F2 with hF3def
  have hF3cl : IsClosed F3 := hF2cl.preimage continuous_sq
  have hpole3 : pole ∈ F3 := hpole2
  have hF3c : IsConnected F3 :=
    ⟨⟨pole, hpole3⟩, isPreconnected_preimage_sq hF2c.isPreconnected (x₀ := pole) hpole2 rfl⟩
  have hF3L : LocConn F3 := locConn_preimage_sq hF2L
  -- a branch of the square root on the planar part of `U2`
  set W := pt ⁻¹' U2 with hWdef
  obtain ⟨hWo, hWc, hWsc⟩ := isSimplyConnected_preimage_pt hF2cl hF2c hpole2 hU2
  have hW0 : (0 : ℂ) ∉ W := fun h => hU2F _ h hzero2
  obtain ⟨s, hs, hs2⟩ := InteractingSLE.hasHoloSqrt_of_isSimplyConnected hWo hWsc id
    differentiableOn_id (fun z hz h0 => hW0 (h0 ▸ hz))
  obtain ⟨z0, hz0⟩ := hWc.nonempty
  set x0 := s z0 with hx0def
  have hx0sq : x0 ^ 2 = z0 := hs2 z0 hz0
  have hx0 : x0 ≠ 0 := by
    intro h
    have : z0 = 0 := by rw [← hx0sq, h]; ring
    exact hW0 (this ▸ hz0)
  -- the two sheets
  set P := {t : ℂ | t ^ 2 ∈ W} with hPdef
  have hPo : IsOpen P := hWo.preimage (continuous_pow 2)
  have hP0 : ∀ t ∈ P, t ≠ 0 := by
    intro t ht h
    apply hW0
    have : t ^ 2 = 0 := by rw [h]; ring
    rw [← this]
    exact ht
  have hsc : ContinuousOn (fun t : ℂ => s (t ^ 2)) P :=
    hs.continuousOn.comp (continuous_pow 2).continuousOn (fun t ht => ht)
  set A := P ∩ (fun t : ℂ => ‖t - s (t ^ 2)‖ - ‖t‖) ⁻¹' Iio 0 with hAdef
  set B := P ∩ (fun t : ℂ => ‖t + s (t ^ 2)‖ - ‖t‖) ⁻¹' Iio 0 with hBdef
  have hAo : IsOpen A :=
    ((continuous_id.continuousOn.sub hsc).norm.sub continuous_norm.continuousOn).isOpen_inter_preimage
      hPo isOpen_Iio
  have hBo : IsOpen B :=
    ((continuous_id.continuousOn.add hsc).norm.sub continuous_norm.continuousOn).isOpen_inter_preimage
      hPo isOpen_Iio
  have hmemA : ∀ t ∈ P, s (t ^ 2) = t → t ∈ A := by
    intro t ht h
    refine ⟨ht, ?_⟩
    show ‖t - s (t ^ 2)‖ - ‖t‖ < 0
    rw [h, sub_self, norm_zero, zero_sub, neg_lt_zero, norm_pos_iff]
    exact hP0 t ht
  have hmemB : ∀ t ∈ P, s (t ^ 2) = -t → t ∈ B := by
    intro t ht h
    refine ⟨ht, ?_⟩
    show ‖t + s (t ^ 2)‖ - ‖t‖ < 0
    rw [h, add_neg_cancel, norm_zero, zero_sub, neg_lt_zero, norm_pos_iff]
    exact hP0 t ht
  have hroot : ∀ t ∈ P, s (t ^ 2) = t ∨ s (t ^ 2) = -t := fun t ht =>
    sq_eq_sq_iff_eq_or_eq_neg.mp (hs2 _ ht)
  have hPAB : P ⊆ A ∪ B := by
    intro t ht
    rcases hroot t ht with h | h
    · exact Or.inl (hmemA t ht h)
    · exact Or.inr (hmemB t ht h)
  have hAB : Disjoint A B := by
    rw [disjoint_left]
    rintro t ⟨-, ht1⟩ ⟨-, ht2⟩
    have ht1' : ‖t - s (t ^ 2)‖ - ‖t‖ < 0 := ht1
    have ht2' : ‖t + s (t ^ 2)‖ - ‖t‖ < 0 := ht2
    have h3 := norm_add_le (t - s (t ^ 2)) (t + s (t ^ 2))
    have e : (t - s (t ^ 2)) + (t + s (t ^ 2)) = 2 * t := by ring
    have e2 : ‖(2 : ℂ) * t‖ = 2 * ‖t‖ := by rw [norm_mul]; norm_num
    rw [e, e2] at h3
    linarith
  have hAs : ∀ t ∈ A, s (t ^ 2) = t := by
    intro t ht
    rcases hroot t ht.1 with h | h
    · exact h
    · exact absurd (hmemB t ht.1 h) (disjoint_left.mp hAB ht)
  have hx0A : x0 ∈ A := hmemA x0 (by show x0 ^ 2 ∈ W; rw [hx0sq]; exact hz0)
    (by rw [hx0sq])
  -- the component `V` of `F3ᶜ` on the sheet through `x0`
  have hx0F3 : pt x0 ∈ F3ᶜ := by
    show sq (pt x0) ∉ F2
    rw [sq_pt, hx0sq]
    exact hU2F _ hz0
  set V := connectedComponentIn F3ᶜ (pt x0) with hVdef
  have hV : IsComp F3ᶜ V := ⟨pt x0, hx0F3, rfl⟩
  have hVR := isRegion_of_isComp hF3cl.isOpen_compl hV
  have hU2eq : U2 = connectedComponentIn F2ᶜ (pt z0) := isComp_eq_of_mem hU2 hz0
  have hmaps : MapsTo sq V U2 := by
    have hT : IsPreconnected (sq '' V) := hVR.2.isPreconnected.image sq continuous_sq.continuousOn
    have hsub := hT.subset_connectedComponentIn (x := pt z0) (F := F2ᶜ)
      ⟨pt x0, mem_connectedComponentIn hx0F3, by rw [sq_pt, hx0sq]⟩
      (by
        rintro _ ⟨x, hx, rfl⟩
        exact isComp_subset hV hx)
    rw [← hU2eq] at hsub
    exact fun x hx => hsub (mem_image_of_mem sq hx)
  have hpoleV : pole ∉ V := fun h => isComp_subset hV h hpole3
  have hVP : pt ⁻¹' V ⊆ P := by
    intro t ht
    have := hmaps ht
    rw [sq_pt] at this
    exact this
  have hVA : pt ⁻¹' V ⊆ A :=
    (isConnected_preimage_pt hVR.2 hpoleV).isPreconnected.subset_left_of_subset_union hAo hBo hAB
      (hVP.trans hPAB) ⟨x0, mem_connectedComponentIn hx0F3, hx0A⟩ |> fun h => h
  have hinj : InjOn sq V := by
    intro x hx y hy hxy
    rcases (sq_eq_iff x y).mp hxy with h | h
    · exact h.symm
    · exfalso
      induction x using OnePoint.rec with
      | infty => exact hpoleV hx
      | coe t =>
        have ht : t ∈ A := hVA hx
        have hnt : -t ∈ A := by
          have : pt (-t) ∈ V := by rw [← negS_pt]; rw [h] at hy; exact hy
          exact hVA this
        have h1 := hAs t ht
        have h2 := hAs (-t) hnt
        rw [neg_sq, h1] at h2
        exact hP0 t ht.1 (by linear_combination h2 / 2)
  have hsurj : SurjOn sq V U2 := by
    intro y hy
    induction y using OnePoint.rec with
    | infty => exact absurd (hU2F _ hy) (fun h => h hpole2)
    | coe w =>
      have hw : w ∈ W := hy
      have hS : IsPreconnected (pt '' (s '' W)) :=
        (hWc.isPreconnected.image s hs.continuousOn).image pt OnePoint.continuous_coe.continuousOn
      have hsub := hS.subset_connectedComponentIn (x := pt x0) (F := F3ᶜ)
        (mem_image_of_mem pt (mem_image_of_mem s hz0))
        (by
          rintro _ ⟨_, ⟨w', hw', rfl⟩, rfl⟩
          show sq (pt (s w')) ∉ F2
          rw [sq_pt, hs2 w' hw']
          exact hU2F _ hw')
      refine ⟨pt (s w), hsub (mem_image_of_mem pt (mem_image_of_mem s hw)), ?_⟩
      rw [sq_pt, hs2 w hw]
      rfl
  have hbij : BijOn sq V U2 := ⟨hmaps, hinj, hsurj⟩
  -- send a point of the other sheet to `pole`
  set q := -x0 with hqdef
  have hqB : q ∈ B := hmemB q (by show (-x0) ^ 2 ∈ W; rw [neg_sq, hx0sq]; exact hz0)
    (by rw [neg_sq, hx0sq, neg_neg])
  have hqV : pt q ∉ closure V := by
    intro h
    obtain ⟨_, ⟨t, htB, rfl⟩, htV⟩ :=
      mem_closure_iff.mp h _ (OnePoint.isOpenMap_coe _ hBo) (mem_image_of_mem pt hqB)
    exact disjoint_left.mp hAB (hVA htV) htB
  have hqF3 : pt q ∉ F3 := by
    show sq (pt (-x0)) ∉ F2
    rw [sq_pt, neg_sq, hx0sq]
    exact hU2F _ hz0
  set K := toPole q with hKdef
  set F4 := K '' F3 with hF4def
  set V4 := K '' V with hV4def
  have hF4cl : IsClosed F4 := K.isClosed_image.mpr hF3cl
  have hF4c : IsConnected F4 := hF3c.image K K.continuous.continuousOn
  have hpoleF4 : pole ∉ F4 := by
    rintro ⟨x, hx, hxe⟩
    rw [← toPole_self q] at hxe
    exact hqF3 (K.injective hxe ▸ hx)
  have hpoleclV4 : pole ∉ closure V4 := by
    rw [← K.image_closure]
    rintro ⟨x, hx, hxe⟩
    rw [← toPole_self q] at hxe
    exact hqV (K.injective hxe ▸ hx)
  have hpoleV4 : pole ∉ V4 := fun h => hpoleclV4 (subset_closure h)
  have hV4 : IsComp F4ᶜ V4 := by
    have := isComp_image K hV
    rwa [K.image_compl] at this
  have h0F4 : pt 0 ∈ F4 := ⟨pole, hpole3, toPole_pole q⟩
  -- the bounded plane domain `O`
  set O := pt ⁻¹' V4 with hOdef
  set C := pt ⁻¹' F4 with hCdef
  obtain ⟨hOo, hOc, hOsc⟩ := isSimplyConnected_preimage_pt' hF4cl hF4c hV4 hpoleV4
  have hOb : Bornology.IsBounded O :=
    (isCompact_preimage_pt isClosed_closure hpoleclV4).isBounded.subset
      (preimage_mono subset_closure)
  have hCc : IsCompact C := isCompact_preimage_pt hF4cl hpoleF4
  have hCconn : IsConnected C := isConnected_preimage_pt hF4c hpoleF4
  have hCl : LocallyConnectedSpace C := by
    refine locallyConnectedSpace_of_locConn (locConn_of_pt_image ?_)
    rw [image_preimage_pt hpoleF4]
    exact hF3L.image_homeomorph K
  have hO0 : (0 : ℂ) ∉ O := fun h => isComp_subset hV4 h h0F4
  obtain ⟨zO, hzO⟩ := hOc.nonempty
  have hOeq : O = connectedComponentIn Cᶜ zO := by
    have h1 : V4 = connectedComponentIn F4ᶜ (pt zO) := isComp_eq_of_mem hV4 hzO
    have h2 := preimage_pt_connectedComponentIn (A := F4ᶜ) (z := zO) (h1 ▸ hpoleV4)
    rw [hOdef, h1, h2, preimage_compl]
  have hzC : zO ∉ C := fun h => isComp_subset hV4 hzO h
  have hfr : LocallyConnectedSpace (frontier O) := by
    rw [hOeq]
    exact (InteractingSLE.isLocallyConnected_frontier_of_peano hCc hCconn hCl hzC).2.2
  have hOne : O ≠ univ := fun h => hO0 (h ▸ mem_univ 0)
  obtain ⟨φ, hφ, -, -⟩ := InteractingSLE.exists_isConformalBijection_ball_onto hOo hOc hOsc hOne hzO
  -- the map back to `U`
  set Φ : Sph → Sph := G.symm ∘ sq ∘ K.symm with hΦdef
  have hΦc : Continuous Φ := G.symm.continuous.comp (continuous_sq.comp K.symm.continuous)
  have hΦbij : BijOn Φ (pt '' O) U := by
    rw [image_preimage_pt hpoleV4]
    exact (bijOn_symm_image G U).comp (hbij.comp (bijOn_symm_image K V))
  have hGs : ⇑G.symm = (toPole b).symm ∘ shiftH c := by
    funext x
    rw [hGdef, Homeomorph.symm_trans_apply, shiftH_symm, neg_neg]
    rfl
  have hΦ' : Φ = (toPole b).symm ∘ (shiftH c ∘ (sq ∘ K.symm)) := by
    rw [hΦdef, hGs]
    rfl
  have hholo : ∀ w ∈ O, Φ (pt w) ≠ pole → HoloAt Φ w := by
    intro w hw hne
    have hw0 : w ≠ 0 := fun h => hO0 (h ▸ hw)
    set u := q + w⁻¹ with hudef
    have hK1 : K.symm (pt w) = pt u := toPole_symm_pt q hw0
    have hv : (shiftH c ∘ (sq ∘ K.symm)) (pt w) = pt (u ^ 2 + c) := by
      simp only [Function.comp_apply, hK1, sq_pt, shiftH_pt]
    have hv0 : u ^ 2 + c ≠ 0 := by
      intro h
      apply hne
      rw [hΦ', Function.comp_apply, hv, h, toPole_symm_zero]
    have h1 : HoloAt (sq ∘ K.symm) w :=
      (holoAt_toPole_symm q hw0).comp K.symm.continuous.continuousAt hK1 (holoAt_sq u)
    have h2 : HoloAt (shiftH c ∘ (sq ∘ K.symm)) w :=
      h1.comp (continuous_sq.comp K.symm.continuous).continuousAt
        (by simp only [Function.comp_apply, hK1, sq_pt]) (holoAt_shiftH c (u ^ 2))
    have h3 := h2.comp ((shiftH c).continuous.comp
      (continuous_sq.comp K.symm.continuous)).continuousAt hv (holoAt_toPole_symm b hv0)
    rw [hΦ']
    exact h3
  exact ⟨_, extended_of_conformal hOo hOb hfr hφ hΦc hΦbij (isRegion_of_isComp_compl hF hU) hholo⟩

end IGBlueprint.Lib.SphereRiemann
