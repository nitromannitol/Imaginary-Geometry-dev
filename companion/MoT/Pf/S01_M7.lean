import MoT.Pf.S01_M4de
import MoT.Pf.S01_M6

/-!
# Absorbing a tame crosscut into the graph, and a first tiling

The pieces of a tame crosscut which lie off the graph are crosscuts of faces; adding them one at
a time,
each by one step, puts the whole crosscut into the graph. A first tiling is given by the two
sides of a
simple closed curve.
-/

open Set Function Topology MoT.Top.Moore MoT.Pf.S01_M4
open scoped unitInterval

namespace MoT.Pf.S01_M7

variable {X : Type*} [TopologicalSpace X]

/-- A part of an arc is an arc. -/
theorem isArc_sub {γ : I → X} (hc : Continuous γ) (hi : Injective γ) {a b : I} (hab : a < b) :
    IsArc (γ '' Icc a b) (γ a) (γ b) := by
  obtain ⟨φ, hm, hφc, hφ0, hφ1, hφI⟩ := MoT.Pf.S01_M6.exists_affine hab
  refine ⟨γ ∘ φ, hc.comp hφc, hi.comp hm.injective, by simp [hφ0], by simp [hφ1], ?_⟩
  rw [range_comp]
  congr 1
  refine Subset.antisymm (range_subset_iff.2 hφI) ?_
  have h := intermediate_value_Icc (show (0 : I) ≤ 1 from unitInterval.nonneg') hφc.continuousOn
  rw [hφ0, hφ1] at h
  exact h.trans (image_subset_range _ _)

theorem isClosed_graph (𝒯 : Tiling X) : IsClosed 𝒯.graph :=
  𝒯.finite.isClosed_biUnion fun _ _ => isClosed_frontier

/-- A point of a face is on no frontier. -/
theorem notMem_graph (𝒯 : Tiling X) {U : Set X} (hU : U ∈ 𝒯.faces) {x : X} (hx : x ∈ U) :
    x ∉ 𝒯.graph := by
  intro hxg
  obtain ⟨V, hV, hxV⟩ := mem_iUnion₂.1 hxg
  rw [(𝒯.face V hV).1.frontier_eq] at hxV
  have hUV : U = V := by
    by_contra hne
    obtain ⟨y, hyU, hyV⟩ := mem_closure_iff.1 hxV.1 U (𝒯.face U hU).1 hx
    exact disjoint_left.1 (𝒯.disj hU hV hne) hyU hyV
  exact hxV.2 (hUV ▸ hx)

/-- A connected set off the graph lies in one face. -/
theorem exists_face (𝒯 : Tiling X) {C : Set X} (hC : IsPreconnected C) (hne : C.Nonempty)
    (hd : Disjoint C 𝒯.graph) : ∃ U ∈ 𝒯.faces, C ⊆ U := by
  obtain ⟨x, hx⟩ := hne
  have hcov : x ∈ ⋃ W ∈ 𝒯.faces, closure W := by
    rw [𝒯.cover]
    trivial
  obtain ⟨U, hU, hxU⟩ := mem_iUnion₂.1 hcov
  have hfr : frontier U ⊆ 𝒯.graph := subset_biUnion_of_mem (u := fun W => frontier W) hU
  have hxU' : x ∈ U := by
    by_contra h
    refine disjoint_left.1 hd hx (hfr ?_)
    rw [(𝒯.face U hU).1.frontier_eq]
    exact ⟨hxU, h⟩
  exact ⟨U, hU, subset_of_disjoint_frontier (𝒯.face U hU).1 hC (hd.mono_right hfr) ⟨x, hx, hxU'⟩⟩

/-- A crosscut of a face gives a step, which adds the crosscut to the graph. -/
theorem exists_step (h : SphereLike X) (𝒯 : Tiling X) {U c : Set X} {p q : X} (hU : U ∈ 𝒯.faces)
    (hc : IsCrosscut U c p q) : ∃ 𝒯', Step 𝒯 𝒯' ∧ 𝒯'.graph = 𝒯.graph ∪ c := by
  have := h.metrizable
  obtain ⟨U₁, U₂, J₁, J₂, h1, h2, hdis, hdiff, -, -, hun, -, hf1, hf2⟩ :=
    MoT.Pf.S01_M4de.SphereLike.theta h (𝒯.face U hU) hc
  have hne1 : U₁.Nonempty := h1.2.1.nonempty
  have hne : U₁ ≠ U₂ := fun e => by
    obtain ⟨x, hx⟩ := hne1
    exact disjoint_left.1 hdis hx (e ▸ hx)
  have hsub1 : U₁ ⊆ U := (subset_union_left.trans hdiff.symm.subset).trans sdiff_subset
  have hsub2 : U₂ ⊆ U := (subset_union_right.trans hdiff.symm.subset).trans sdiff_subset
  have hcl : closure U ⊆ closure U₁ ∪ closure U₂ := by
    refine closure_minimal (fun x hx => ?_) (isClosed_closure.union isClosed_closure)
    by_cases hxc : x ∈ c
    · exact Or.inl (frontier_subset_closure (hf1.symm ▸ Or.inr hxc))
    · rcases (hdiff ▸ ⟨hx, hxc⟩ : x ∈ U₁ ∪ U₂) with hx' | hx'
      exacts [Or.inl (subset_closure hx'), Or.inr (subset_closure hx')]
  have hother : ∀ V ∈ 𝒯.faces \ {U}, ∀ A ⊆ U, Disjoint A V := fun V hV A hA =>
    (𝒯.disj hU hV.1 (Ne.symm hV.2)).mono_left hA
  refine ⟨⟨𝒯.faces \ {U} ∪ {U₁, U₂}, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨U, hU, c, p, q, U₁, U₂, hc, hne, hdiff, rfl⟩, ?_⟩
  · exact (𝒯.finite.sdiff).union ((finite_singleton _).insert _)
  · rintro V (hV | rfl | rfl)
    exacts [𝒯.face V hV.1, h1, h2]
  · rintro V (hV | rfl | rfl) V' (hV' | rfl | rfl) hVV'
    · exact 𝒯.disj hV.1 hV'.1 hVV'
    · exact (hother V hV _ hsub1).symm
    · exact (hother V hV _ hsub2).symm
    · exact hother V' hV' _ hsub1
    · exact absurd rfl hVV'
    · exact hdis
    · exact hother V' hV' _ hsub2
    · exact hdis.symm
    · exact absurd rfl hVV'
  · refine eq_univ_of_univ_subset ?_
    rw [← 𝒯.cover]
    refine iUnion₂_subset fun V hV => ?_
    by_cases hVU : V = U
    · subst hVU
      exact hcl.trans (union_subset
        (subset_biUnion_of_mem (u := fun W => closure W) (Or.inr (Or.inl rfl)))
        (subset_biUnion_of_mem (u := fun W => closure W) (Or.inr (Or.inr rfl))))
    · exact subset_biUnion_of_mem (u := fun W => closure W) (Or.inl ⟨hV, hVU⟩)
  · exact ⟨U₁, Or.inr (Or.inl rfl), U₂, Or.inr (Or.inr rfl), hne⟩
  · have h12 : frontier U₁ ∪ frontier U₂ = frontier U ∪ c := by
      rw [hf1, hf2, ← hun]
      exact (union_union_distrib_right J₁ J₂ c).symm
    show (⋃ W ∈ 𝒯.faces \ {U} ∪ {U₁, U₂}, frontier W) = (⋃ W ∈ 𝒯.faces, frontier W) ∪ c
    have hsplit : (⋃ W ∈ 𝒯.faces, frontier W) =
        (⋃ W ∈ 𝒯.faces \ {U}, frontier W) ∪ frontier U := by
      conv_lhs => rw [← sdiff_union_of_subset (singleton_subset_iff.2 hU)]
      rw [biUnion_union, biUnion_singleton]
    rw [hsplit, biUnion_union, biUnion_pair, h12, union_assoc]

/-- **M7.** After finitely many steps the graph contains a given tame crosscut of a face of an
earlier
tiling. -/
theorem SphereLike.absorb (h : SphereLike X) (𝒯 : Tiling X) {W c : Set X} {p q : X}
    (hc : IsCrosscut W c p q) (hW : frontier W ⊆ 𝒯.graph) (ht : Tame 𝒯.graph c) :
    ∃ 𝒯', Relation.ReflTransGen Step 𝒯 𝒯' ∧ c ⊆ 𝒯'.graph := by
  have := h.metrizable
  obtain ⟨γ, hγc, hγi, hrange, S, hS⟩ := ht
  -- the ends of the parametrisation are on the graph
  have hends : γ 0 ∈ 𝒯.graph ∧ γ 1 ∈ 𝒯.graph := by
    obtain ⟨-, ⟨δ, hδc, hδi, hδ0, hδ1, hδr⟩, hp, hq, -⟩ := hc
    have hemb : IsEmbedding δ := (hδc.isClosedEmbedding hδi).isEmbedding
    have hmem : ∀ u, γ u ∈ range δ := fun u => by
      rw [hδr, ← hrange]
      exact mem_range_self u
    choose φ hφ using hmem
    have hφc : Continuous φ := by
      rw [hemb.continuous_iff]
      exact hγc.congr fun u => (hφ u).symm
    have hφi : Injective φ := fun u v e => hγi (by rw [← hφ u, ← hφ v, e])
    have hφs : Surjective φ := fun v => by
      have : δ v ∈ range γ := by
        rw [hrange, ← hδr]
        exact mem_range_self v
      obtain ⟨u, hu⟩ := this
      exact ⟨u, hδi (by rw [hφ u, hu])⟩
    have h01 : (φ 0 = 0 ∨ φ 0 = 1) ∧ (φ 1 = 0 ∨ φ 1 = 1) := by
      obtain ⟨u, hu⟩ := hφs 0
      obtain ⟨v, hv⟩ := hφs 1
      rcases hφc.strictMono_of_inj hφi with hm | hm
      · exact ⟨Or.inl (le_antisymm ((hm.monotone (show (0 : I) ≤ u from unitInterval.nonneg')).trans
            hu.le) unitInterval.nonneg'),
          Or.inr (le_antisymm unitInterval.le_one'
            (hv.symm.le.trans (hm.monotone (show v ≤ (1 : I) from unitInterval.le_one'))))⟩
      · exact ⟨Or.inr (le_antisymm unitInterval.le_one'
            (hv.symm.le.trans (hm.antitone (show (0 : I) ≤ v from unitInterval.nonneg')))),
          Or.inl (le_antisymm ((hm.antitone (show u ≤ (1 : I) from unitInterval.le_one')).trans
            hu.le) unitInterval.nonneg')⟩
    have hδmem : ∀ v : I, v = 0 ∨ v = 1 → δ v ∈ 𝒯.graph := by
      rintro v (rfl | rfl)
      · rw [hδ0]
        exact hW hp
      · rw [hδ1]
        exact hW hq
    exact ⟨hφ 0 ▸ hδmem _ h01.1, hφ 1 ▸ hδmem _ h01.2⟩
  classical
  set T : Finset I := insert 0 (insert 1 S) with hT
  have h0T : (0 : I) ∈ T := Finset.mem_insert_self _ _
  have h1T : (1 : I) ∈ T := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hST : ∀ u ∈ S, u ∈ T := fun u hu => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu)
  -- the intervals between points of `T` which are not yet in the graph
  set bad : Tiling X → Finset (I × I) := fun 𝒮 => (T ×ˢ T).filter fun st =>
    st.1 < st.2 ∧ (∀ u ∈ T, u ∉ Ioo st.1 st.2) ∧ ¬ γ '' Ioo st.1 st.2 ⊆ 𝒮.graph with hbad
  -- induction on the number of these
  have main : ∀ n, ∀ 𝒮 : Tiling X, (bad 𝒮).card = n → γ 0 ∈ 𝒮.graph → γ 1 ∈ 𝒮.graph →
      (∀ s t, s < t → (∀ u ∈ T, u ∉ Ioo s t) →
        γ '' Ioo s t ⊆ 𝒮.graph ∨ Disjoint (γ '' Ioo s t) 𝒮.graph) →
      ∃ 𝒯', Relation.ReflTransGen Step 𝒮 𝒯' ∧ c ⊆ 𝒯'.graph := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro 𝒮 hn h0 h1 htame
      rcases (bad 𝒮).eq_empty_or_nonempty with he | ⟨⟨s, t⟩, hst⟩
      · refine ⟨𝒮, Relation.ReflTransGen.refl, ?_⟩
        have hoff : ∀ u : I, u ∉ T → γ u ∈ 𝒮.graph := by
          intro u hu
          have hbelow : (T.filter (· < u)).Nonempty := ⟨0, Finset.mem_filter.2
            ⟨h0T, lt_of_le_of_ne unitInterval.nonneg' fun e => hu (e ▸ h0T)⟩⟩
          have habove : (T.filter (u < ·)).Nonempty := ⟨1, Finset.mem_filter.2
            ⟨h1T, lt_of_le_of_ne unitInterval.le_one' fun e => hu (e ▸ h1T)⟩⟩
          set s := (T.filter (· < u)).max' hbelow with hs
          set t := (T.filter (u < ·)).min' habove with ht
          have hsm := Finset.mem_filter.1 ((T.filter (· < u)).max'_mem hbelow)
          have htm := Finset.mem_filter.1 ((T.filter (u < ·)).min'_mem habove)
          have hfree : ∀ v ∈ T, v ∉ Ioo s t := by
            intro v hv hvI
            rcases lt_trichotomy v u with h | rfl | h
            · exact not_le.2 hvI.1 (Finset.le_max' _ v (Finset.mem_filter.2 ⟨hv, h⟩))
            · exact hu hv
            · exact not_le.2 hvI.2 (Finset.min'_le _ v (Finset.mem_filter.2 ⟨hv, h⟩))
          have hst : s < t := hsm.2.trans htm.2
          by_contra hne
          have : (s, t) ∈ bad 𝒮 := Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hsm.1, htm.1⟩,
            hst, hfree, fun hsub => hne (hsub ⟨u, ⟨hsm.2, htm.2⟩, rfl⟩)⟩
          rw [he] at this
          exact Finset.notMem_empty _ this
        have hdense : Dense ((T : Set I)ᶜ) := by
          refine dense_of_exists_between fun a b hab => ?_
          obtain ⟨x, hx, hxT⟩ := (Ioo_infinite hab).exists_notMem_finset T
          exact ⟨x, hxT, hx.1, hx.2⟩
        have hall : ∀ u, γ u ∈ 𝒮.graph := by
          intro u
          have hcl : IsClosed (γ ⁻¹' 𝒮.graph) := (isClosed_graph 𝒮).preimage hγc
          exact hcl.closure_subset_iff.2 (fun v hv => hoff v hv) (hdense u)
        rw [← hrange]
        exact range_subset_iff.2 hall
      · obtain ⟨hmem, hst', hfree, hnsub⟩ := Finset.mem_filter.1 hst
        obtain ⟨hsT, htT⟩ := Finset.mem_product.1 hmem
        have hdis : Disjoint (γ '' Ioo s t) 𝒮.graph := (htame s t hst' hfree).resolve_left hnsub
        obtain ⟨m, hsm, hmt⟩ := exists_between hst'
        have hm : γ m ∉ 𝒮.graph := disjoint_left.1 hdis ⟨m, ⟨hsm, hmt⟩, rfl⟩
        -- the piece of the arc off the graph which contains this interval
        have hcl : IsClosed (γ ⁻¹' 𝒮.graph) := (isClosed_graph 𝒮).preimage hγc
        obtain ⟨a, ⟨haΓ, ham⟩, hamax⟩ :=
          (hcl.inter (isClosed_Iic (a := m))).isCompact.exists_isGreatest
            ⟨0, h0, show (0 : I) ≤ m from unitInterval.nonneg'⟩
        obtain ⟨b, ⟨hbΓ, hmb⟩, hbmin⟩ :=
          (hcl.inter (isClosed_Ici (a := m))).isCompact.exists_isLeast
            ⟨1, h1, show m ≤ (1 : I) from unitInterval.le_one'⟩
        have ham' : a < m := lt_of_le_of_ne ham fun e => hm (e ▸ haΓ)
        have hmb' : m < b := lt_of_le_of_ne hmb fun e => hm (e ▸ hbΓ)
        have hab : a < b := ham'.trans hmb'
        have hint : ∀ u ∈ Ioo a b, γ u ∉ 𝒮.graph := by
          intro u hu hΓu
          rcases le_total u m with h | h
          · exact not_le.2 hu.1 (hamax ⟨hΓu, h⟩)
          · exact not_le.2 hu.2 (hbmin ⟨hΓu, h⟩)
        have has : a ≤ s := not_lt.1 fun h => disjoint_left.1 hdis ⟨a, ⟨h, ham'.trans hmt⟩, rfl⟩ haΓ
        have htb : t ≤ b := not_lt.1 fun h => disjoint_left.1 hdis ⟨b, ⟨hsm.trans hmb', h⟩, rfl⟩ hbΓ
        obtain ⟨U, hU, hUsub⟩ := exists_face 𝒮 (isPreconnected_Ioo.image γ hγc.continuousOn)
          ⟨γ m, m, ⟨ham', hmb'⟩, rfl⟩ (disjoint_left.2 (by
            rintro _ ⟨u, hu, rfl⟩
            exact hint u hu))
        have hfr : ∀ u : I, u = a ∨ u = b → γ u ∈ frontier U := by
          intro u hu
          have huΓ : γ u ∈ 𝒮.graph := by
            rcases hu with rfl | rfl
            exacts [haΓ, hbΓ]
          have hucl : u ∈ closure (Ioo a b) := by
            rw [closure_Ioo hab.ne]
            rcases hu with rfl | rfl
            exacts [left_mem_Icc.2 hab.le, right_mem_Icc.2 hab.le]
          rw [(𝒮.face U hU).1.frontier_eq]
          refine ⟨closure_mono hUsub (image_closure_subset_closure_image hγc ⟨u, hucl, rfl⟩),
            fun h => notMem_graph 𝒮 hU h huΓ⟩
        have hcross : IsCrosscut U (γ '' Icc a b) (γ a) (γ b) := by
          refine ⟨hγi.ne hab.ne, isArc_sub hγc hγi hab, hfr a (Or.inl rfl), hfr b (Or.inr rfl), ?_⟩
          rintro _ ⟨⟨u, hu, rfl⟩, hne⟩
          refine hUsub ⟨u, ⟨lt_of_le_of_ne hu.1 fun e => hne (Or.inl (by rw [e])),
            lt_of_le_of_ne hu.2 fun e => hne (Or.inr (by rw [e]; rfl))⟩, rfl⟩
        obtain ⟨𝒮', hstep, hgraph⟩ := exists_step h 𝒮 hU hcross
        have hmono : 𝒮.graph ⊆ 𝒮'.graph := hgraph ▸ subset_union_left
        have htame' : ∀ s t, s < t → (∀ u ∈ T, u ∉ Ioo s t) →
            γ '' Ioo s t ⊆ 𝒮'.graph ∨ Disjoint (γ '' Ioo s t) 𝒮'.graph := by
          intro x y hxy hxyfree
          rcases htame x y hxy hxyfree with h | h
          · exact Or.inl (h.trans hmono)
          by_cases hmeet : (Ioo x y ∩ Ioo a b).Nonempty
          · -- it lies in the new piece
            obtain ⟨z, hzxy, hzab⟩ := hmeet
            have hax : a ≤ x := not_lt.1 fun h' =>
              disjoint_left.1 h ⟨a, ⟨h', hzab.1.trans hzxy.2⟩, rfl⟩ haΓ
            have hyb : y ≤ b := not_lt.1 fun h' =>
              disjoint_left.1 h ⟨b, ⟨hzxy.1.trans hzab.2, h'⟩, rfl⟩ hbΓ
            refine Or.inl ((image_mono ?_).trans (hgraph ▸ subset_union_right))
            exact fun u hu => ⟨hax.trans hu.1.le, hu.2.le.trans hyb⟩
          · refine Or.inr (hgraph ▸ disjoint_union_right.2 ⟨h, disjoint_left.2 ?_⟩)
            rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, e⟩
            obtain rfl := hγi e
            have huΓ : γ v ∉ 𝒮.graph := disjoint_left.1 h ⟨v, hu, rfl⟩
            exact hmeet ⟨v, hu, lt_of_le_of_ne hv.1 fun e => huΓ (e ▸ haΓ),
              lt_of_le_of_ne hv.2 fun e => huΓ (e.symm ▸ hbΓ)⟩
        have hfewer : (bad 𝒮').card < n := by
          rw [← hn]
          refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset ?_).2 ⟨(s, t), hst, ?_⟩)
          · intro st hst
            obtain ⟨h1, h2, h3, h4⟩ := Finset.mem_filter.1 hst
            exact Finset.mem_filter.2 ⟨h1, h2, h3, fun h => h4 (h.trans hmono)⟩
          · intro hcon
            refine (Finset.mem_filter.1 hcon).2.2.2 ((image_mono ?_).trans
              (hgraph ▸ subset_union_right))
            exact fun u hu => ⟨has.trans hu.1.le, hu.2.le.trans htb⟩
        obtain ⟨𝒯', hsteps, hc'⟩ := ih _ hfewer 𝒮' rfl (hmono h0) (hmono h1) htame'
        exact ⟨𝒯', Relation.ReflTransGen.head hstep hsteps, hc'⟩
  exact main _ 𝒯 rfl hends.1 hends.2 fun s t hst hfree =>
    hS s t hst fun u hu => hfree u (hST u hu)

/-- **M7'.** There is a tiling. -/
theorem SphereLike.exists_tiling (h : SphereLike X) : ∃ 𝒯 : Tiling X, 𝒯.faces.ncard = 2 := by
  have := h.metrizable
  have := h.locPath
  have := h.connected
  have := h.nontrivial
  have : PathConnectedSpace X := pathConnectedSpace_iff_connectedSpace.2 h.connected
  obtain ⟨p, q, hpq⟩ := exists_pair_ne X
  obtain ⟨A, hA, -⟩ := MoT.Pf.S01_M3.exists_arc_of_path hpq (PathConnectedSpace.somePath p q)
  obtain ⟨α, hαc, hαi, hα0, hα1, -⟩ := hA
  obtain ⟨m, hm0, hm1⟩ := exists_between (zero_lt_one : (0 : I) < 1)
  have hpm : p ∈ ({α m}ᶜ : Set X) := fun e => hm0.ne (hαi (hα0.trans e))
  have hqm : q ∈ ({α m}ᶜ : Set X) := fun e => hm1.ne' (hαi (hα1.trans e))
  -- a second arc, which avoids an inner point of the first
  have hpc : IsPathConnected ({α m}ᶜ : Set X) :=
    isOpen_compl_singleton.isConnected_iff_isPathConnected.1 ⟨⟨p, hpm⟩, h.noCut _⟩
  have hj := hpc.joinedIn p hpm q hqm
  obtain ⟨B, hB, hBsub⟩ := MoT.Pf.S01_M3.exists_arc_of_path hpq hj.somePath
  have hmB : α m ∉ B := fun hmB => by
    obtain ⟨u, hu⟩ := hBsub hmB
    exact hj.somePath_mem u hu
  obtain ⟨β, hβc, hβi, hβ0, hβ1, rfl⟩ := hB
  have hcl : IsClosed (α ⁻¹' range β) := (isCompact_range hβc).isClosed.preimage hαc
  obtain ⟨a, ⟨haB, ham⟩, hamax⟩ :=
    (hcl.inter (isClosed_Iic (a := m))).isCompact.exists_isGreatest
      ⟨0, show α 0 ∈ range β from ⟨0, by rw [hβ0, hα0]⟩, show (0 : I) ≤ m from hm0.le⟩
  obtain ⟨b, ⟨hbB, hmb⟩, hbmin⟩ :=
    (hcl.inter (isClosed_Ici (a := m))).isCompact.exists_isLeast
      ⟨1, show α 1 ∈ range β from ⟨1, by rw [hβ1, hα1]⟩, show m ≤ (1 : I) from hm1.le⟩
  have ham' : a < m := lt_of_le_of_ne ham fun e => hmB (e ▸ haB)
  have hmb' : m < b := lt_of_le_of_ne hmb fun e => hmB (e ▸ hbB)
  have hab : a < b := ham'.trans hmb'
  obtain ⟨s, hs⟩ := haB
  obtain ⟨t, ht⟩ := hbB
  have hst : s ≠ t := fun e => hab.ne (hαi (by rw [← hs, ← ht, e]))
  obtain ⟨K, hK, hKsub⟩ : ∃ K, IsArc K (α a) (α b) ∧ K ⊆ range β := by
    rcases lt_or_gt_of_ne hst with h | h
    · exact ⟨_, hs ▸ ht ▸ isArc_sub hβc hβi h, image_subset_range _ _⟩
    · exact ⟨_, hs ▸ ht ▸ isArc_symm (isArc_sub hβc hβi h), image_subset_range _ _⟩
  have hL := isArc_sub hαc hαi hab
  have hLK : α '' Icc a b ∩ K = {α a, α b} := by
    refine Subset.antisymm ?_ (subset_inter ?_ ?_)
    · rintro _ ⟨⟨u, hu, rfl⟩, huK⟩
      have huB : α u ∈ range β := hKsub huK
      rcases le_total u m with h | h
      · exact Or.inl (by rw [le_antisymm (hamax ⟨huB, h⟩) hu.1])
      · exact Or.inr (by rw [mem_singleton_iff, le_antisymm hu.2 (hbmin ⟨huB, h⟩)])
    · exact insert_subset ⟨a, left_mem_Icc.2 hab.le, rfl⟩
        (singleton_subset_iff.2 ⟨b, right_mem_Icc.2 hab.le, rfl⟩)
    · exact insert_subset (ends_mem_of_isArc hK).1
        (singleton_subset_iff.2 (ends_mem_of_isArc hK).2)
  have hJ := MoT.Pf.S01_M4de.isSCC_union hL hK hLK
  obtain ⟨U, V, hU, hV, hUf, hVf, hUV, hcov⟩ := MoT.Pf.S01_M4.SphereLike.jordan h hJ
  have hne : U ≠ V := fun e => by
    obtain ⟨x, hx⟩ := hU.2.1.nonempty
    exact disjoint_left.1 hUV hx (e ▸ hx)
  refine ⟨⟨{U, V}, (finite_singleton _).insert _, ?_, ?_, ?_, ?_⟩, ncard_pair hne⟩
  · rintro W (rfl | rfl)
    exacts [hU, hV]
  · exact pairwise_pair.2 fun _ => ⟨hUV, hUV.symm⟩
  · rw [biUnion_pair, closure_eq_self_union_frontier, closure_eq_self_union_frontier, hUf, hVf]
    refine eq_univ_of_forall fun x => ?_
    by_cases hx : x ∈ α '' Icc a b ∪ K
    · exact Or.inl (Or.inr hx)
    · rcases (hcov ▸ hx : x ∈ U ∪ V) with h | h
      exacts [Or.inl (Or.inl h), Or.inr (Or.inl h)]
  · exact ⟨U, Or.inl rfl, V, Or.inr rfl, hne⟩

end MoT.Pf.S01_M7
