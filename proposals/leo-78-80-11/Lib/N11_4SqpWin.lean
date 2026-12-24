import IGBlueprint.Lib.N11_4SqgDefs
import IGBlueprint.Lib.HydroTrack

/-! # Node 11.4, `GateStep`, part T3: two windows for one pair (`WindowStep`)

The closed half plane is a finite union of small connected pieces, none of which meets both `N` and `C`. `C₀` is the component of `C` in the union of `C` and the pieces off
`N`; `N₁` is `N` with all other pieces. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Sqp
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sqg

/-- The image of a compact convex set is locally connected (the proof of `N11_4FrD.locConn_convex_image`, whose module does not go with the words of the walks). -/
theorem locConn_convex {g : ℂ → Sph} {A : Set ℂ} (hA : Convex ℝ A) (hc : IsCompact A) (hg : ContinuousOn g A) : SphereRiemann.LocConn (g '' A) := by
  have : LocallyPathConnectedSpace A := hA.locallyPathConnectedSpace
  have : CompactSpace A := isCompact_iff_compactSpace.1 hc
  let h : A → g '' A := fun t => ⟨g t, mem_image_of_mem g t.2⟩
  have hk : Continuous h := Continuous.subtype_mk (hg.comp_continuous continuous_subtype_val Subtype.prop) _
  have hs : Function.Surjective h := by
    rintro ⟨_, t, ht, rfl⟩
    exact ⟨⟨t, ht⟩, rfl⟩
  have hq : IsQuotientMap h := IsClosedMap.isQuotientMap hk.isClosedMap hk hs
  have := hq.locallyPathConnectedSpace
  exact @SphereRiemann.locConn_of_locallyConnectedSpace _ _ (g '' A) inferInstance

/-- The closed half plane is a union of finitely many small pieces. -/
theorem pieces {N C : Set Sph} (hN : IsClosed N) (hC : IsClosed C) (hd : Disjoint N C) : ∃ (n : ℕ) (T : Fin n → Set Sph), (⋃ i, T i) = closure half ∧
    ∀ i, IsClosed (T i) ∧ IsPreconnected (T i) ∧ SphereRiemann.LocConn (T i) ∧ (Disjoint (T i) N ∨ Disjoint (T i) C) := by
  have hcv : Convex ℝ {z : ℂ | 0 ≤ z.im} := convex_halfSpace_im_ge 0
  have hci : IsClosed {z : ℂ | 0 ≤ z.im} := isClosed_le continuous_const Complex.continuous_im
  have hin : ∀ z : ℂ, 0 ≤ z.im → pt z ∈ closure half := fun z hz => by
    have h1 : z ∈ closure {w : ℂ | 0 < w.im} := by rw [Complex.closure_setOfPred_lt_im]; exact hz
    exact map_mem_closure OnePoint.continuous_coe h1 fun w hw => ⟨w, hw, rfl⟩
  have hex : MapsTo exchange (closure half) (closure half) := MapsTo.closure N17_2Raw.mapsTo_exchange_half N17_2Rev.continuous_exchange
  -- a small piece under a chart `g`
  have small : ∀ (g : ℂ → Sph) (z : ℂ), Continuous g → (∀ w : ℂ, 0 ≤ w.im → g w ∈ closure half) → ∃ r : ℝ, 0 < r ∧
      let T := g '' (closedBall z r ∩ {w : ℂ | 0 ≤ w.im})
      T ⊆ closure half ∧ IsClosed T ∧ IsPreconnected T ∧ SphereRiemann.LocConn T ∧ (Disjoint T N ∨ Disjoint T C) := by
    intro g z hg hm
    obtain ⟨S, hS, hz⟩ : ∃ S : Set Sph, IsOpen S ∧ g z ∈ S ∧ (Disjoint S N ∨ Disjoint S C) := by
      by_cases h : g z ∈ N
      · exact ⟨Cᶜ, hC.isOpen_compl, disjoint_left.1 hd h, Or.inr disjoint_compl_left⟩
      · exact ⟨Nᶜ, hN.isOpen_compl, h, Or.inl disjoint_compl_left⟩
    obtain ⟨r, hr, h⟩ := Metric.nhds_basis_closedBall.mem_iff.1 ((hS.preimage hg).mem_nhds hz.1)
    have cv := (convex_closedBall z r).inter hcv
    have cp := (isCompact_closedBall z r).inter_right hci
    have sb : g '' (closedBall z r ∩ {w : ℂ | 0 ≤ w.im}) ⊆ S := by rintro _ ⟨w, hw, rfl⟩; exact h hw.1
    refine ⟨r, hr, ?_, (cp.image hg).isClosed, cv.isPreconnected.image _ hg.continuousOn, locConn_convex cv cp hg.continuousOn,
      hz.2.imp (fun k => k.mono_left sb) fun k => k.mono_left sb⟩
    rintro _ ⟨w, hw, rfl⟩; exact hm w hw.2
  have loc : ∀ x ∈ closure half, ∃ T : Set Sph, T ∈ 𝓝[closure half] x ∧ T ⊆ closure half ∧ IsClosed T ∧ IsPreconnected T ∧ SphereRiemann.LocConn T ∧
      (Disjoint T N ∨ Disjoint T C) := by
    intro x hx
    induction x using OnePoint.rec with
    | coe z =>
      obtain ⟨r, hr, h⟩ := small pt z OnePoint.continuous_coe hin
      refine ⟨_, ?_, h⟩
      have h1 : pt '' ball z r ∈ 𝓝 (pt z) := (OnePoint.isOpenMap_coe _ isOpen_ball).mem_nhds ⟨z, mem_ball_self hr, rfl⟩
      filter_upwards [mem_nhdsWithin_of_mem_nhds h1, self_mem_nhdsWithin] with y hy hy'
      obtain ⟨w, hw, rfl⟩ := hy
      exact ⟨w, ⟨ball_subset_closedBall hw, N6_3Fin.closure_half_coe hy'⟩, rfl⟩
    | infty =>
      obtain ⟨r, hr, h⟩ := small (fun z => exchange (pt z)) 0 (N17_2Rev.continuous_exchange.comp OnePoint.continuous_coe) fun w hw => hex (hin w hw)
      refine ⟨_, ?_, h⟩
      have h1 : pt '' ball 0 r ∈ 𝓝 (exchange pole) := by
        rw [N15_7.stripChart_exchange.1.2.2]
        exact (OnePoint.isOpenMap_coe _ isOpen_ball).mem_nhds ⟨0, mem_ball_self hr, rfl⟩
      filter_upwards [mem_nhdsWithin_of_mem_nhds (N17_2Rev.continuous_exchange.continuousAt.preimage_mem_nhds h1), self_mem_nhdsWithin] with y hy hy'
      obtain ⟨w, hw, e⟩ := hy
      refine ⟨w, ⟨ball_subset_closedBall hw, N6_3Fin.closure_half_coe (e ▸ hex hy')⟩, ?_⟩
      show exchange (pt w) = y
      rw [e]; exact N3_2.exchange_exchange y
  choose! T h1 h2 using loc
  obtain ⟨t, ht, hs⟩ := (isClosed_closure (s := half)).isCompact.elim_nhdsWithin_subcover T h1
  refine ⟨t.card, fun i => T (t.equivFin.symm i), Subset.antisymm (iUnion_subset fun i => (h2 _ (ht _ (t.equivFin.symm i).2)).1) fun x hx => ?_,
    fun i => (h2 _ (ht _ (t.equivFin.symm i).2)).2⟩
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hs hx)
  exact mem_iUnion.2 ⟨t.equivFin ⟨y, hy⟩, by simpa using hxy⟩

theorem locConn_iUnion {ι : Type*} [Finite ι] {T : ι → Set Sph} (hc : ∀ i, IsClosed (T i)) (h : ∀ i, SphereRiemann.LocConn (T i)) :
    SphereRiemann.LocConn (⋃ i, T i) := by
  have key : ∀ s : Finset ι, SphereRiemann.LocConn (⋃ i ∈ s, T i) := by
    have := Fintype.ofFinite ι
    intro s
    induction s using Finset.induction_on with
    | empty => intro x hx; simp at hx
    | insert a s _ ih =>
      rw [Finset.set_biUnion_insert]
      exact HydroTrack.locConn_union (hc a) (s.finite_toSet.isClosed_biUnion fun i _ => hc i) (h a) ih
  have := Fintype.ofFinite ι
  simpa using key Finset.univ

/-- The pieces with the property `q`. -/
def pk {n : ℕ} (T : Fin n → Set Sph) (q : Fin n → Prop) : Set Sph := {x | ∃ i, q i ∧ x ∈ T i}

theorem pk_eq {n : ℕ} (T : Fin n → Set Sph) (q : Fin n → Prop) : (⋃ i : {i // q i}, T i.1) = pk T q := by
  ext x
  rw [mem_iUnion]
  exact ⟨fun ⟨i, hi⟩ => ⟨i.1, i.2, hi⟩, fun ⟨i, h1, h2⟩ => ⟨⟨i, h1⟩, h2⟩⟩

/-- **`WindowStep`.** -/
theorem windowStep : WindowStep := by
  intro N C p
  obtain ⟨n, T, hT, h⟩ := pieces p.nClosed p.cClosed p.disj
  obtain ⟨c, hc, hcl⟩ := p.cLine
  obtain ⟨m, hm, hml⟩ := p.nLine
  -- the pieces off `N`
  set U : Set Sph := C ∪ pk T (fun i => Disjoint (T i) N) with hU
  have clT : ∀ (q : Fin n → Prop), IsClosed (pk T q) := fun q => pk_eq T q ▸ isClosed_iUnion_of_finite fun i => (h i.1).1
  have loT : ∀ (q : Fin n → Prop), SphereRiemann.LocConn (pk T q) := fun q => pk_eq T q ▸ locConn_iUnion (fun i => (h i.1).1) fun i => (h i.1).2.2.1
  have suT : ∀ (q : Fin n → Prop), pk T q ⊆ closure half := fun q x ⟨i, _, hx⟩ => hT ▸ mem_iUnion.2 ⟨i, hx⟩
  have cU : IsClosed U := p.cClosed.union (clT _)
  have hcU : c ∈ U := Or.inl hc
  set K := connectedComponentIn U c with hK
  have KU : K ⊆ U := connectedComponentIn_subset _ _
  have Kc : IsPreconnected K := isPreconnected_connectedComponentIn
  have Kcl : IsClosed K := by
    have h1 : closure K ⊆ K := Kc.closure.subset_connectedComponentIn (subset_closure (mem_connectedComponentIn hcU)) (closure_minimal KU cU)
    exact isClosed_of_closure_subset h1
  have CK : C ⊆ K := p.cConn.subset_connectedComponentIn hc subset_union_left
  have stay : ∀ i, Disjoint (T i) N → ∀ x ∈ T i, x ∈ K → T i ⊆ K := fun i hi x hx hx' => by
    rw [hK, connectedComponentIn_eq hx']
    exact (h i).2.1.subset_connectedComponentIn hx fun y hy => Or.inr (⟨i, hi, hy⟩)
  have UN : Disjoint N U := disjoint_left.2 fun x hx hx' => hx'.elim (disjoint_left.1 p.disj hx) fun k => by
    obtain ⟨i, hi, k⟩ := k
    exact disjoint_left.1 hi k hx
  have eK : K = C ∪ pk T (fun i => T i ⊆ K ∧ Disjoint (T i) N) := by
    refine Subset.antisymm (fun x hx => ?_) (union_subset CK fun x hx => ?_)
    · rcases KU hx with k | k
      · exact Or.inl k
      · obtain ⟨i, hi, k⟩ := k
        exact Or.inr (⟨i, ⟨stay i hi x k hx, hi⟩, k⟩)
    · obtain ⟨i, hi, k⟩ := hx
      exact hi.1 k
  have Klo : SphereRiemann.LocConn K := by
    rw [eK]; exact HydroTrack.locConn_union p.cClosed (clT _) p.cLoc (loT _)
  have Ksu : K ⊆ closure half := KU.trans (union_subset p.cSub (suT _))
  -- the other pieces
  set M : Set Sph := N ∪ pk T (fun i => ¬ (T i ⊆ K)) with hM
  have cM : IsClosed M := p.nClosed.union (clT _)
  have cov : closure half ⊆ K ∪ M := fun x hx => by
    rw [← hT] at hx
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    by_cases k : T i ⊆ K
    · exact Or.inl (k hi)
    · exact Or.inr (Or.inr (⟨i, k, hi⟩))
  have Msu : M ⊆ closure half := union_subset p.nSub (suT _)
  have hmM : m ∈ M := Or.inl hm
  have MC : Disjoint M C := disjoint_left.2 fun x hx hx' => hx.elim (fun k => disjoint_left.1 p.disj k hx') fun k => by
    obtain ⟨i, hi, k⟩ := k
    rcases (h i).2.2.2 with h1 | h1
    · exact hi (stay i h1 x k (CK hx'))
    · exact disjoint_left.1 h1 k hx'
  have Mc : IsPreconnected M := by
    set J := connectedComponentIn M m with hJ
    have JM : J ⊆ M := connectedComponentIn_subset _ _
    have Jc : IsPreconnected J := isPreconnected_connectedComponentIn
    have NJ : N ⊆ J := p.nConn.subset_connectedComponentIn hm subset_union_left
    have Jcl : IsClosed J := isClosed_of_closure_subset
      (Jc.closure.subset_connectedComponentIn (subset_closure (mem_connectedComponentIn hmM)) (closure_minimal JM cM))
    have stJ : ∀ i, ¬ (T i ⊆ K) → ∀ x ∈ T i, x ∈ J → T i ⊆ J := fun i hi x hx hx' => by
      rw [hJ, connectedComponentIn_eq hx']
      exact (h i).2.1.subset_connectedComponentIn hx fun y hy => Or.inr (⟨i, hi, hy⟩)
    set R : Set Sph := pk T (fun i => ¬ (T i ⊆ K) ∧ ¬ (T i ⊆ J)) with hR
    have RJ : Disjoint R J := disjoint_left.2 fun x hx hx' => by
      obtain ⟨i, hi, k⟩ := hx
      exact hi.2 (stJ i hi.1 x k hx')
    have RK : Disjoint R K := disjoint_left.2 fun x hx hx' => by
      obtain ⟨i, hi, k⟩ := hx
      by_cases h1 : Disjoint (T i) N
      · exact hi.1 (stay i h1 x k hx')
      · obtain ⟨y, hy, hy'⟩ := not_disjoint_iff.1 h1
        exact hi.2 (stJ i hi.1 y hy (NJ hy'))
    have MR : M ⊆ J ∪ R := fun x hx => hx.elim (fun k => Or.inl (NJ k)) fun k => by
      obtain ⟨i, hi, k⟩ := k
      by_cases h1 : T i ⊆ J
      · exact Or.inl (h1 k)
      · exact Or.inr (⟨i, ⟨hi, h1⟩, k⟩)
    have : M = J := by
      refine Subset.antisymm (fun x hx => ?_) JM
      by_contra hn
      have hxR : x ∈ R := (MR hx).resolve_left hn
      have hH : IsPreconnected (closure half) :=
        ((convex_halfSpace_im_gt 0).isPreconnected.image pt OnePoint.continuous_coe.continuousOn).closure
      obtain ⟨y, -, hy, hy'⟩ := isPreconnected_closed_iff.1 hH (K ∪ J) R (Kcl.union Jcl) (clT _)
        (fun y hy => (cov hy).elim (fun k => Or.inl (Or.inl k)) fun k => (MR k).elim (fun k => Or.inl (Or.inr k)) Or.inr)
        ⟨m, Msu hmM, Or.inr (mem_connectedComponentIn hmM)⟩ ⟨x, Msu hx, hxR⟩
      exact hy.elim (disjoint_left.1 RK hy') (disjoint_left.1 RJ hy')
    rw [this]; exact Jc
  have Mlo : SphereRiemann.LocConn M := HydroTrack.locConn_union p.nClosed (clT _) p.nLoc (loT _)
  exact ⟨N, K, M, C, ⟨p.nClosed, Kcl, p.nConn, Kc, p.nLoc, Klo, p.nSub, Ksu, UN.mono_right KU, p.nLine, ⟨c, CK hc, hcl⟩⟩,
    ⟨cM, p.cClosed, Mc, p.cConn, Mlo, p.cLoc, Msu, p.cSub, MC, ⟨m, hmM, hml⟩, p.cLine⟩, Subset.rfl, CK, subset_union_left, Subset.rfl,
    fun x hx => (cov hx.1).elim (fun k => absurd (Or.inr k) hx.2) Or.inl⟩

end IGBlueprint.Lib.N11_4Sqp
