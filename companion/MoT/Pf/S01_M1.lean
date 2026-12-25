import IGBlueprint.Lib.N47_2FinStb
import MoT.TopMoore
import MoT.Pf.S01_M2

open Set Function Topology TopologicalSpace

namespace MoT.Pf.S01_M1

open MoT.Top MoT.Top.Moore

/-- The complement of a point of the sphere is connected. -/
theorem isConnected_compl_point (a : S2) : IsConnected ({a}ᶜ : Set S2) := by
  obtain ⟨ψ, hψ, hr⟩ := MoT.Pf.S01_M2.exists_chart a
  rw [← hr]
  exact isConnected_range hψ.continuous

/-- Janiszewski's property of the sphere, from the library's form of it on the Riemann sphere. -/
lemma jan_S2 {A B : Set S2} (hA : IsClosed A) (hB : IsClosed B) (hAB : IsPreconnected (A ∩ B))
    {a b : S2} (h1 : Off A a b) (h2 : Off B a b) : Off (A ∪ B) a b := by
  have haA : a ∉ A := connectedComponentIn_nonempty_iff.1 ⟨b, h1⟩
  have haB : a ∉ B := connectedComponentIn_nonempty_iff.1 ⟨b, h2⟩
  have hbA : b ∉ A := connectedComponentIn_subset _ _ h1
  have hbB : b ∉ B := connectedComponentIn_subset _ _ h2
  obtain ⟨ψ, hψ, hr⟩ := MoT.Pf.S01_M2.exists_chart a
  set e : OnePoint ℂ ≃ₜ S2 := OnePoint.equivOfIsEmbeddingOfRangeEq a ψ hψ.isEmbedding hr with he
  have hei : e OnePoint.infty = a := rfl
  have hec : ∀ z : ℂ, e (z : OnePoint ℂ) = ψ z := fun z => rfl
  have hsub : ∀ s : Set S2, a ∉ s → s ⊆ range ψ := by
    intro s hs x hx
    rw [hr]
    exact fun h => hs (h ▸ hx)
  have hcp : ∀ s : Set S2, IsClosed s → a ∉ s → IsCompact (ψ ⁻¹' s) := fun s hs has =>
    hψ.isInducing.isCompact_preimage' hs.isCompact (hsub s has)
  have himg : ∀ s : Set S2, a ∉ s → ((↑) : ℂ → OnePoint ℂ) '' (ψ ⁻¹' s) = e ⁻¹' s := by
    intro s has
    ext w
    induction w using OnePoint.rec with
    | infty =>
      refine iff_of_false (fun ⟨z, _, hz⟩ => OnePoint.coe_ne_infty z hz) ?_
      rw [mem_preimage, hei]
      exact has
    | coe z => rw [OnePoint.coe_injective.mem_set_image, mem_preimage, mem_preimage, hec]
  have haAB : a ∉ A ∪ B := fun h => h.elim haA haB
  have hbAB : b ∉ A ∪ B := fun h => h.elim hbA hbB
  have himgU : ((↑) : ℂ → OnePoint ℂ) '' (ψ ⁻¹' A ∪ ψ ⁻¹' B) = e ⁻¹' (A ∪ B) := by
    rw [← preimage_union, himg _ haAB]
  have hinter : IsPreconnected (ψ ⁻¹' A ∩ ψ ⁻¹' B) := by
    rw [← preimage_inter]
    exact hAB.preimage_of_isOpenMap hψ.injective hψ.isOpenMap (hsub _ fun h => haA h.1)
  -- transport of components through `e`
  have htr : ∀ s : Set S2, a ∉ s →
      (b ∈ connectedComponentIn sᶜ a ↔
        e.symm b ∈ connectedComponentIn (e ⁻¹' s)ᶜ OnePoint.infty) := by
    intro s has
    have hmem : OnePoint.infty ∈ (e ⁻¹' s)ᶜ := by
      rw [mem_compl_iff, mem_preimage, hei]
      exact has
    have h := e.image_connectedComponentIn hmem
    rw [image_compl_preimage, e.surjective.range_eq, ← compl_eq_univ_sdiff, hei] at h
    rw [← h]
    constructor
    · rintro ⟨w, hw, rfl⟩
      rwa [e.symm_apply_apply]
    · intro hw
      exact ⟨_, hw, e.apply_symm_apply b⟩
  have h := IGBlueprint.Lib.N47_2Fin.jan_sph (hcp A hA haA) (hcp B hB haB) hinter
    (x := OnePoint.infty) (y := e.symm b)
  change OnePoint.infty ∉ ((↑) : ℂ → OnePoint ℂ) '' (ψ ⁻¹' A ∪ ψ ⁻¹' B) →
    e.symm b ∉ ((↑) : ℂ → OnePoint ℂ) '' (ψ ⁻¹' A ∪ ψ ⁻¹' B) →
    e.symm b ∈ connectedComponentIn (((↑) : ℂ → OnePoint ℂ) '' (ψ ⁻¹' A))ᶜ OnePoint.infty →
    e.symm b ∈ connectedComponentIn (((↑) : ℂ → OnePoint ℂ) '' (ψ ⁻¹' B))ᶜ OnePoint.infty →
    e.symm b ∈
      connectedComponentIn (((↑) : ℂ → OnePoint ℂ) '' (ψ ⁻¹' A ∪ ψ ⁻¹' B))ᶜ OnePoint.infty at h
  rw [himgU, himg A haA, himg B haB] at h
  refine (htr _ haAB).2 (h ?_ ?_ ((htr A haA).1 h1) ((htr B haB).1 h2))
  · rw [mem_preimage, hei]
    exact haAB
  · rw [mem_preimage, e.apply_symm_apply]
    exact hbAB

section Quot

variable (r : Setoid S2)

/-- The quotient map is closed when the relation is closed. -/
lemma isClosedMap_mk (hclosed : IsClosed {p : S2 × S2 | r p.1 p.2}) :
    IsClosedMap (Quotient.mk r) := by
  intro C hC
  refine isQuotientMap_quotient_mk'.isClosed_preimage.1 ?_
  have e : Quotient.mk r ⁻¹' (Quotient.mk r '' C)
      = Prod.snd '' ({p : S2 × S2 | r p.1 p.2} ∩ C ×ˢ univ) := by
    ext b
    constructor
    · rintro ⟨a, ha, h⟩
      exact ⟨(a, b), ⟨Quotient.exact h, ha, mem_univ _⟩, rfl⟩
    · rintro ⟨⟨a, b'⟩, ⟨h, ha, -⟩, rfl⟩
      exact ⟨a, ha, Quotient.sound h⟩
  change IsClosed (Quotient.mk r ⁻¹' (Quotient.mk r '' C))
  rw [e]
  exact ((hclosed.inter (hC.prod isClosed_univ)).isCompact.image continuous_snd).isClosed

lemma fibre_eq (a : S2) : Quotient.mk r ⁻¹' {Quotient.mk r a} = {b | r a b} := by
  ext b
  exact ⟨fun h => Quotient.exact (Eq.symm h), fun h => (Quotient.sound h).symm⟩

/-- The open set of the classes which lie in `U`. -/
lemma isOpen_core (hclosed : IsClosed {p : S2 × S2 | r p.1 p.2}) {U : Set S2} (hU : IsOpen U) :
    IsOpen (Quotient.mk r '' Uᶜ)ᶜ :=
  (isClosedMap_mk r hclosed _ hU.isClosed_compl).isOpen_compl

lemma mem_core {U : Set S2} {y : Quotient r} :
    y ∈ (Quotient.mk r '' Uᶜ)ᶜ ↔ Quotient.mk r ⁻¹' {y} ⊆ U := by
  constructor
  · intro h x hx
    by_contra hxU
    exact h ⟨x, hxU, hx⟩
  · rintro h ⟨x, hxU, hx⟩
    exact hxU (h hx)

lemma t2_quotient (hclosed : IsClosed {p : S2 × S2 | r p.1 p.2}) : T2Space (Quotient r) := by
  have hfib : ∀ y : Quotient r, IsClosed (Quotient.mk r ⁻¹' {y}) := by
    intro y
    obtain ⟨a, rfl⟩ := Quotient.mk_surjective y
    have : IsClosed (Quotient.mk r '' {a}) := isClosedMap_mk r hclosed _ isClosed_singleton
    rw [image_singleton] at this
    exact this.preimage continuous_quotient_mk'
  refine ⟨fun x y hxy => ?_⟩
  have hd : Disjoint (Quotient.mk r ⁻¹' {x}) (Quotient.mk r ⁻¹' {y}) :=
    (disjoint_singleton.2 hxy).preimage _
  obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ := normal_separation (hfib x) (hfib y) hd
  refine ⟨_, _, isOpen_core r hclosed hU, isOpen_core r hclosed hV, (mem_core r).2 hxU,
    (mem_core r).2 hyV, disjoint_left.2 fun z hzU hzV => ?_⟩
  obtain ⟨c, rfl⟩ := Quotient.mk_surjective z
  exact disjoint_left.1 hUV ((mem_core r).1 hzU rfl) ((mem_core r).1 hzV rfl)

lemma secondCountable_quotient (hclosed : IsClosed {p : S2 × S2 | r p.1 p.2}) :
    SecondCountableTopology (Quotient r) := by
  have := t2_quotient r hclosed
  set 𝔅 := countableBasis S2 with h𝔅
  set W : Set (Set S2) → Set (Quotient r) := fun t => (Quotient.mk r '' (⋃₀ t)ᶜ)ᶜ with hW
  have hbasis : IsTopologicalBasis (W '' {t | t.Finite ∧ t ⊆ 𝔅}) := by
    refine isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · rintro _ ⟨t, ⟨-, ht⟩, rfl⟩
      exact isOpen_core r hclosed
        (isOpen_sUnion fun s hs => (isBasis_countableBasis S2).isOpen (ht hs))
    · intro y O hyO hO
      have hK : IsCompact (Quotient.mk r ⁻¹' {y}) :=
        (isClosed_singleton.preimage continuous_quotient_mk').isCompact
      have hcov : Quotient.mk r ⁻¹' {y} ⊆ ⋃ s : {s // s ∈ 𝔅 ∧ s ⊆ Quotient.mk r ⁻¹' O},
          (s : Set S2) := by
        intro x hx
        have hxO : x ∈ Quotient.mk r ⁻¹' O := by
          rw [mem_preimage, show Quotient.mk r x = y from hx]
          exact hyO
        obtain ⟨s, hs, hxs, hsO⟩ := (isBasis_countableBasis S2).exists_subset_of_mem_open hxO
          (hO.preimage continuous_quotient_mk')
        exact mem_iUnion.2 ⟨⟨s, hs, hsO⟩, hxs⟩
      obtain ⟨t, ht⟩ := hK.elim_finite_subcover _
        (fun s => (isBasis_countableBasis S2).isOpen s.2.1) hcov
      set t' : Set (Set S2) := Subtype.val '' (t : Set {s // s ∈ 𝔅 ∧ s ⊆ Quotient.mk r ⁻¹' O})
        with ht'
      have h1 : Quotient.mk r ⁻¹' {y} ⊆ ⋃₀ t' := by
        intro x hx
        obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.1 (ht hx)
        exact ⟨s.1, ⟨s, hs, rfl⟩, hxs⟩
      have h2 : ⋃₀ t' ⊆ Quotient.mk r ⁻¹' O := by
        refine sUnion_subset ?_
        rintro _ ⟨s, -, rfl⟩
        exact s.2.2
      refine ⟨W t', ⟨t', ⟨t.finite_toSet.image _, ?_⟩, rfl⟩, (mem_core r).2 h1, fun z hz => ?_⟩
      · rintro _ ⟨s, -, rfl⟩
        exact s.2.1
      · obtain ⟨c, rfl⟩ := Quotient.mk_surjective z
        exact h2 ((mem_core r).1 hz rfl)
  exact hbasis.secondCountableTopology
    ((countable_ofPred_finite_subset (countable_countableBasis S2)).image _)

/-- The preimage of a preconnected closed set is preconnected. -/
lemma preimage_closed (hclosed : IsClosed {p : S2 × S2 | r p.1 p.2})
    (hconn : ∀ a, IsConnected {b | r a b}) {C : Set (Quotient r)} (hC : IsClosed C)
    (hCc : IsPreconnected C) : IsPreconnected (Quotient.mk r ⁻¹' C) := by
  have hC' : IsClosed (Quotient.mk r ⁻¹' C) := hC.preimage continuous_quotient_mk'
  rw [isPreconnected_closed_iff]
  intro u v hu hv hsub ⟨x, hxC, hxu⟩ ⟨x', hx'C, hx'v⟩
  have himg : ∀ w : Set S2, IsClosed w → IsClosed (Quotient.mk r '' (Quotient.mk r ⁻¹' C ∩ w)) :=
    fun w hw => isClosedMap_mk r hclosed _ (hC'.inter hw)
  have hcov : C ⊆ Quotient.mk r '' (Quotient.mk r ⁻¹' C ∩ u)
      ∪ Quotient.mk r '' (Quotient.mk r ⁻¹' C ∩ v) := by
    intro y hy
    obtain ⟨z, rfl⟩ := Quotient.mk_surjective y
    exact (hsub hy).imp (fun h => ⟨z, ⟨hy, h⟩, rfl⟩) (fun h => ⟨z, ⟨hy, h⟩, rfl⟩)
  obtain ⟨y, hyC, ⟨z, ⟨-, hzu⟩, hzy⟩, ⟨z', ⟨-, hz'v⟩, hz'y⟩⟩ :=
    isPreconnected_closed_iff.1 hCc _ _ (himg u hu) (himg v hv) hcov
      ⟨_, hxC, x, ⟨hxC, hxu⟩, rfl⟩ ⟨_, hx'C, x', ⟨hx'C, hx'v⟩, rfl⟩
  obtain ⟨a, rfl⟩ := Quotient.mk_surjective y
  have hfib : {b | r a b} ⊆ Quotient.mk r ⁻¹' C := by
    intro b hb
    rw [mem_preimage, ← Quotient.sound hb]
    exact hyC
  obtain ⟨w, hw, hwuv⟩ := isPreconnected_closed_iff.1 (hconn a).isPreconnected u v hu hv
    (hfib.trans hsub) ⟨z, Quotient.exact hzy.symm, hzu⟩ ⟨z', Quotient.exact hz'y.symm, hz'v⟩
  exact ⟨w, hfib hw, hwuv⟩

/-- The preimage of a preconnected open set is preconnected. -/
lemma preimage_open (hconn : ∀ a, IsConnected {b | r a b}) {C : Set (Quotient r)} (hC : IsOpen C)
    (hCc : IsPreconnected C) : IsPreconnected (Quotient.mk r ⁻¹' C) := by
  have hC' : IsOpen (Quotient.mk r ⁻¹' C) := hC.preimage continuous_quotient_mk'
  intro u v hu hv hsub ⟨x, hxC, hxu⟩ ⟨x', hx'C, hx'v⟩
  by_contra hne
  -- each class in the preimage lies on one side
  have hside : ∀ u v : Set S2, IsOpen u → IsOpen v → Quotient.mk r ⁻¹' C ⊆ u ∪ v →
      ¬ (Quotient.mk r ⁻¹' C ∩ (u ∩ v)).Nonempty →
      IsOpen (Quotient.mk r '' (Quotient.mk r ⁻¹' C ∩ u)) ∧
      Quotient.mk r ⁻¹' (Quotient.mk r '' (Quotient.mk r ⁻¹' C ∩ u)) = Quotient.mk r ⁻¹' C ∩ u := by
    intro u v hu hv hsub hne
    have e : Quotient.mk r ⁻¹' (Quotient.mk r '' (Quotient.mk r ⁻¹' C ∩ u))
        = Quotient.mk r ⁻¹' C ∩ u := by
      refine Subset.antisymm ?_ (subset_preimage_image _ _)
      rintro z ⟨w, ⟨hwC, hwu⟩, hwz⟩
      have hzC : z ∈ Quotient.mk r ⁻¹' C := by rwa [mem_preimage, ← hwz]
      refine ⟨hzC, (hsub hzC).resolve_right fun hzv => hne ?_⟩
      have hfib : {b | r w b} ⊆ Quotient.mk r ⁻¹' C := by
        intro b hb
        rw [mem_preimage, ← Quotient.sound hb]
        exact hwC
      obtain ⟨t, ht, htuv⟩ := (hconn w).isPreconnected u v hu hv (hfib.trans hsub)
        ⟨w, r.iseqv.refl w, hwu⟩ ⟨z, Quotient.exact hwz, hzv⟩
      exact ⟨t, hfib ht, htuv⟩
    refine ⟨?_, e⟩
    refine isQuotientMap_quotient_mk'.isOpen_preimage.1 ?_
    change IsOpen (Quotient.mk r ⁻¹' (Quotient.mk r '' (Quotient.mk r ⁻¹' C ∩ u)))
    rw [e]
    exact hC'.inter hu
  obtain ⟨hUo, hUe⟩ := hside u v hu hv hsub hne
  obtain ⟨hVo, hVe⟩ := hside v u hv hu (by rwa [union_comm]) (by rwa [inter_comm v u])
  have hcov : C ⊆ Quotient.mk r '' (Quotient.mk r ⁻¹' C ∩ u)
      ∪ Quotient.mk r '' (Quotient.mk r ⁻¹' C ∩ v) := by
    intro y hy
    obtain ⟨z, rfl⟩ := Quotient.mk_surjective y
    exact (hsub hy).imp (fun h => ⟨z, ⟨hy, h⟩, rfl⟩) (fun h => ⟨z, ⟨hy, h⟩, rfl⟩)
  obtain ⟨y, -, hyu, hyv⟩ := hCc _ _ hUo hVo hcov ⟨_, hxC, x, ⟨hxC, hxu⟩, rfl⟩
    ⟨_, hx'C, x', ⟨hx'C, hx'v⟩, rfl⟩
  obtain ⟨z, rfl⟩ := Quotient.mk_surjective y
  have h1 : z ∈ Quotient.mk r ⁻¹' C ∩ u := by rw [← hUe]; exact hyu
  have h2 : z ∈ Quotient.mk r ⁻¹' C ∩ v := by rw [← hVe]; exact hyv
  exact hne ⟨z, h1.1, h1.2, h2.2⟩

end Quot

/-- **M1.** Moore's quotient is sphere-like. -/
theorem sphereLike_quotient (r : Setoid S2) (hclosed : IsClosed {p : S2 × S2 | r p.1 p.2})
    (hconn : ∀ a, IsConnected {b | r a b}) (hcompl : ∀ a, IsConnected {b | r a b}ᶜ) :
    SphereLike (Quotient r) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  have : ConnectedSpace S2 := by
    refine isConnected_iff_connectedSpace.1 (isConnected_sphere ?_ _ zero_le_one)
    rw [← Module.finrank_eq_rank]
    simp
  have : LocallyPathConnectedSpace S2 :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) S2
  have := t2_quotient r hclosed
  have := secondCountable_quotient r hclosed
  have hq : Continuous (Quotient.mk r) := continuous_quotient_mk'
  refine
    { compact := inferInstance
      metrizable := inferInstance
      connected := Quotient.mk_surjective.connectedSpace hq
      locPath := inferInstance
      nontrivial := ?_
      noCut := ?_
      jan := ?_
      sep := ?_ }
  · obtain ⟨x⟩ : Nonempty S2 := inferInstance
    obtain ⟨y, hy⟩ := (hcompl x).nonempty
    exact ⟨Quotient.mk r x, Quotient.mk r y, fun h => hy (Quotient.exact h)⟩
  · intro x
    obtain ⟨a, rfl⟩ := Quotient.mk_surjective x
    have e : ({Quotient.mk r a}ᶜ : Set (Quotient r)) = Quotient.mk r '' {b | r a b}ᶜ := by
      rw [← fibre_eq r a, ← preimage_compl, image_preimage_eq _ Quotient.mk_surjective]
    rw [e]
    exact (hcompl a).isPreconnected.image _ hq.continuousOn
  · intro A B hA hB hAB a b h1 h2
    obtain ⟨x, rfl⟩ := Quotient.mk_surjective a
    obtain ⟨y, rfl⟩ := Quotient.mk_surjective b
    have lift : ∀ s : Set (Quotient r), IsClosed s → Off s (Quotient.mk r x) (Quotient.mk r y) →
        Off (Quotient.mk r ⁻¹' s) x y := by
      intro s hs h
      have hx : Quotient.mk r x ∈ sᶜ := connectedComponentIn_nonempty_iff.1 ⟨_, h⟩
      have hp := preimage_open r hconn (hs.isOpen_compl.connectedComponentIn (x := Quotient.mk r x))
        isPreconnected_connectedComponentIn
      exact hp.subset_connectedComponentIn (mem_connectedComponentIn hx)
        (preimage_mono (connectedComponentIn_subset _ _)) h
    have hAB' : IsPreconnected (Quotient.mk r ⁻¹' A ∩ Quotient.mk r ⁻¹' B) :=
      preimage_closed r hclosed hconn (hA.inter hB) hAB
    have h := jan_S2 (hA.preimage hq) (hB.preimage hq) hAB' (lift A hA h1) (lift B hB h2)
    have hx : x ∈ (Quotient.mk r ⁻¹' (A ∪ B))ᶜ := connectedComponentIn_nonempty_iff.1 ⟨_, h⟩
    have himg := (isPreconnected_connectedComponentIn (F := (Quotient.mk r ⁻¹' (A ∪ B))ᶜ)
      (x := x)).image _ hq.continuousOn
    refine himg.subset_connectedComponentIn ⟨x, mem_connectedComponentIn hx, rfl⟩ ?_ ⟨y, h, rfl⟩
    rintro _ ⟨z, hz, rfl⟩
    have hz' := connectedComponentIn_subset _ _ hz
    exact hz'
  · rintro J ⟨γ, hγ, hγi, rfl⟩ hJ
    -- the two halves of the circle
    set S₁ : Set Circle := Circle.exp '' Icc 0 Real.pi with hS₁
    set S₂ : Set Circle := Circle.exp '' Icc (-Real.pi) 0 with hS₂
    have hcover : S₁ ∪ S₂ = univ := by
      refine eq_univ_of_forall fun z => ?_
      rcases le_total 0 (Complex.arg z) with h | h
      · exact Or.inl ⟨_, ⟨h, Complex.arg_le_pi _⟩, Circle.exp_arg z⟩
      · exact Or.inr ⟨_, ⟨(Complex.neg_pi_lt_arg _).le, h⟩, Circle.exp_arg z⟩
    have hinter : S₁ ∩ S₂ = {Circle.exp 0, Circle.exp Real.pi} := by
      have hpi := Real.pi_pos
      have hm : Circle.exp (-Real.pi) = Circle.exp Real.pi :=
        Circle.exp_eq_exp.2 ⟨-1, by push_cast; ring⟩
      refine Subset.antisymm ?_ ?_
      · rintro z ⟨⟨s, hs, rfl⟩, t, ht, hts⟩
        obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 hts.symm
        have h0 : (0 : ℝ) ≤ m := by
          by_contra h
          have : m ≤ -1 := by
            have : m < 0 := by exact_mod_cast not_le.1 h
            omega
          have : (m : ℝ) ≤ -1 := by exact_mod_cast this
          nlinarith [hs.1, ht.2]
        have h1 : (m : ℝ) ≤ 1 := by
          by_contra h
          have : 2 ≤ m := by
            have : 1 < m := by exact_mod_cast not_le.1 h
            omega
          have : (2 : ℝ) ≤ m := by exact_mod_cast this
          nlinarith [hs.2, ht.1]
        have h0' : 0 ≤ m := by exact_mod_cast h0
        have h1' : m ≤ 1 := by exact_mod_cast h1
        rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl
        · have : s = 0 := by
            simp at hm
            linarith [hs.1, ht.2]
          exact Or.inl (by rw [this])
        · have : s = Real.pi := by
            simp at hm
            linarith [hs.2, ht.1]
          exact Or.inr (by rw [this]; rfl)
      · rintro z (rfl | rfl)
        · exact ⟨⟨0, ⟨le_rfl, hpi.le⟩, rfl⟩, 0, ⟨by linarith, le_rfl⟩, rfl⟩
        · exact ⟨⟨Real.pi, ⟨hpi.le, le_rfl⟩, rfl⟩, -Real.pi, ⟨le_rfl, by linarith⟩, hm⟩
    have hne : Circle.exp 0 ≠ Circle.exp Real.pi := by
      intro h
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
      have : ((2 * m : ℤ) : ℝ) * Real.pi = ((-1 : ℤ) : ℝ) * Real.pi := by
        push_cast
        linarith
      have := mul_right_cancel₀ Real.pi_ne_zero this
      have : 2 * m = -1 := by exact_mod_cast this
      omega
    have harc : ∀ S : Set Circle, IsCompact S → IsConnected S →
        IsClosed (Quotient.mk r ⁻¹' (γ '' S)) ∧ IsConnected (Quotient.mk r ⁻¹' (γ '' S)) := by
      intro S hSc hS
      have hcl : IsClosed (γ '' S) := (hSc.image hγ).isClosed
      refine ⟨hcl.preimage hq, ?_, preimage_closed r hclosed hconn hcl
        (hS.isPreconnected.image _ hγ.continuousOn)⟩
      obtain ⟨z, hz⟩ := hS.nonempty
      obtain ⟨a, ha⟩ := Quotient.mk_surjective (γ z)
      exact ⟨a, ⟨z, hz, ha.symm⟩⟩
    have hexp : Continuous Circle.exp := Circle.exp.continuous
    obtain ⟨hc₁, hn₁⟩ := harc S₁ (isCompact_Icc.image hexp)
      ((isConnected_Icc Real.pi_pos.le).image _ hexp.continuousOn)
    obtain ⟨hc₂, hn₂⟩ := harc S₂ (isCompact_Icc.image hexp)
      ((isConnected_Icc (neg_nonpos.2 Real.pi_pos.le)).image _ hexp.continuousOn)
    refine MoT.Pf.S01_M2.union_separates hc₁ hc₂ hn₁ hn₂ ?_ ?_
    · intro h
      have h' := h.image _ hq.continuousOn
      rw [← preimage_inter, image_preimage_eq _ Quotient.mk_surjective, ← image_inter hγi,
        hinter, image_pair] at h'
      exact ((h'.infinite_of_nontrivial (nontrivial_pair (hγi.ne hne))).mono subset_rfl)
        (toFinite _)
    · have e : (Quotient.mk r ⁻¹' (γ '' S₁) ∪ Quotient.mk r ⁻¹' (γ '' S₂))ᶜ
          = Quotient.mk r ⁻¹' (range γ)ᶜ := by
        rw [← preimage_union, ← image_union, hcover, image_univ, preimage_compl]
      rw [e]
      exact preimage_open r hconn (isCompact_range hγ).isClosed.isOpen_compl hJ

end MoT.Pf.S01_M1
