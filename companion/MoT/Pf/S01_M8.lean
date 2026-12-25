import MoT.Pf.S01_M5
import MoT.Pf.S01_M7

/-!
# Every tiling has a refinement with small faces

One face at a time: its closure is covered by finitely many small closed connected sets, and for each
pair of them which are far apart a crosscut which separates them is added to the graph.
-/

open Set Function Topology Metric MoT.Top.Moore

namespace MoT.Pf.S01_M8

/-- Each face of a later tiling lies in a face of an earlier one. -/
theorem refines {X : Type*} [TopologicalSpace X] {𝒯 𝒯' : Tiling X}
    (hs : Relation.ReflTransGen Step 𝒯 𝒯') : ∀ V ∈ 𝒯'.faces, ∃ W ∈ 𝒯.faces, V ⊆ W := by
  induction hs with
  | refl => exact fun V hV => ⟨V, hV, Subset.rfl⟩
  | tail _ hstep ih =>
    intro V hV
    obtain ⟨W, hW, c, p, q, U₁, U₂, -, -, hdiff, hfaces⟩ := hstep
    rw [hfaces] at hV
    rcases hV with hV | hV
    · exact ih V hV.1
    obtain ⟨W', hW', hsub⟩ := ih W hW
    refine ⟨W', hW', Subset.trans ?_ (diff_subset.trans hsub : W \ c ⊆ W')⟩
    rw [hdiff]
    rcases hV with rfl | rfl
    exacts [subset_union_left, subset_union_right]

/-- The graph only grows. -/
theorem graph_mono {X : Type*} [TopologicalSpace X] {𝒯 𝒯' : Tiling X}
    (hs : Relation.ReflTransGen Step 𝒯 𝒯') : 𝒯.graph ⊆ 𝒯'.graph := by
  intro x hx
  obtain ⟨W, hW, hxW⟩ := mem_iUnion₂.1 hx
  by_contra hx'
  have hcov : x ∈ ⋃ V ∈ 𝒯'.faces, closure V := 𝒯'.cover.symm ▸ mem_univ x
  obtain ⟨V, hV, hxV⟩ := mem_iUnion₂.1 hcov
  have hxV' : x ∈ V := by
    rw [closure_eq_self_union_frontier] at hxV
    exact hxV.resolve_right fun c => hx' (mem_iUnion₂.2 ⟨V, hV, c⟩)
  obtain ⟨W', hW', hsub⟩ := refines hs V hV
  have hne : (W' ∩ W).Nonempty := mem_closure_iff.1 (frontier_subset_closure hxW) W'
    (𝒯.face W' hW').1 (hsub hxV')
  have e : W' = W := 𝒯.disj.elim hW' hW (not_disjoint_iff_nonempty_inter.2 hne)
  rw [(𝒯.face W hW).1.frontier_eq] at hxW
  exact hxW.2 (e ▸ hsub hxV')

/-- The closure of a face is covered by finitely many small closed connected parts of it. -/
theorem exists_cover {X : Type*} [MetricSpace X] (h : SphereLike X) {W : Set X} (hW : IsFace W)
    {η : ℝ} (hη : 0 < η) : ∃ t : Finset (Set X),
      (∀ A ∈ t, IsClosed A ∧ IsConnected A ∧ A ⊆ closure W ∧ diam A ≤ η) ∧
      closure W ⊆ ⋃ A ∈ t, A := by
  classical
  have := h.compact
  have := h.locPath
  have near : ∀ x ∈ closure W, ∃ N C : Set X, IsOpen N ∧ x ∈ N ∧ IsConnected C ∧ C ⊆ W ∧
      C ⊆ ball x (η / 2) ∧ N ∩ W ⊆ C := by
    intro x hx
    have hxb : x ∈ ball x (η / 2) := mem_ball_self (half_pos hη)
    by_cases hxW : x ∈ W
    · set C := connectedComponentIn (W ∩ ball x (η / 2)) x with hC
      have hxC : x ∈ C := mem_connectedComponentIn ⟨hxW, hxb⟩
      have hsub : C ⊆ W ∩ ball x (η / 2) := connectedComponentIn_subset _ _
      exact ⟨C, C, (hW.1.inter isOpen_ball).connectedComponentIn, hxC,
        ⟨⟨x, hxC⟩, isPreconnected_connectedComponentIn⟩, hsub.trans inter_subset_left,
        hsub.trans inter_subset_right, inter_subset_left⟩
    have hxf : x ∈ frontier W := by
      rw [hW.1.frontier_eq]
      exact ⟨hx, hxW⟩
    obtain ⟨N, hN, hjoin⟩ :=
      MoT.Pf.S01_M4.SphereLike.local_access h hW hxf (ball_mem_nhds x (half_pos hη))
    obtain ⟨y, hyN, hyW⟩ := mem_closure_iff.1 hx (interior N) isOpen_interior
      (mem_interior_iff_mem_nhds.2 hN)
    have hy : y ∈ N ∩ W := ⟨interior_subset hyN, hyW⟩
    set C := connectedComponentIn (ball x (η / 2) ∩ W) y with hC
    have hsub : C ⊆ ball x (η / 2) ∩ W := connectedComponentIn_subset _ _
    have hyC : y ∈ C := mem_connectedComponentIn (hsub (hjoin y hy y hy))
    exact ⟨interior N, C, isOpen_interior, mem_interior_iff_mem_nhds.2 hN,
      ⟨⟨y, hyC⟩, isPreconnected_connectedComponentIn⟩, hsub.trans inter_subset_right,
      hsub.trans inter_subset_left, fun z hz => hjoin y hy z ⟨interior_subset hz.1, hz.2⟩⟩
  choose! N C hNo hxN hCc hCW hCb hNC using near
  obtain ⟨s, hs, hcov⟩ := (isClosed_closure (s := W)).isCompact.elim_nhds_subcover N
    fun x hx => (hNo x hx).mem_nhds (hxN x hx)
  refine ⟨s.image fun x => closure (C x), ?_, fun z hz => ?_⟩
  · intro A hA
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hA
    have hx' := hs x hx
    refine ⟨isClosed_closure, (hCc x hx').closure, closure_mono (hCW x hx'), ?_⟩
    rw [Metric.diam_closure]
    refine (diam_mono (hCb x hx') isBounded_ball).trans ((diam_ball (half_pos hη).le).trans ?_)
    linarith
  · obtain ⟨x, hx, hzN⟩ := mem_iUnion₂.1 (hcov hz)
    have hx' := hs x hx
    refine mem_iUnion₂.2 ⟨_, Finset.mem_image_of_mem _ hx, ?_⟩
    exact closure_mono (hNC x hx') ((hNo x hx').inter_closure ⟨hzN, hz⟩)

/-- **M8.** Every tiling has a refinement with small faces. -/
theorem SphereLike.exists_small {X : Type*} [MetricSpace X] (h : SphereLike X) (𝒯 : Tiling X)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ 𝒯', Relation.ReflTransGen Step 𝒯 𝒯' ∧ ∀ W ∈ 𝒯'.faces, Metric.diam W < ε := by
  classical
  have := h.compact
  have bdd : ∀ S : Set X, Bornology.IsBounded S := fun S =>
    isCompact_univ.isBounded.subset (subset_univ S)
  -- one face
  have key : ∀ W, IsFace W → ∀ 𝒯₀ : Tiling X, frontier W ⊆ 𝒯₀.graph →
      ∃ 𝒯', Relation.ReflTransGen Step 𝒯₀ 𝒯' ∧
        ∀ V ∈ 𝒯'.faces, V ⊆ W → diam V ≤ 2 * ε / 3 := by
    intro W hW 𝒯₀ h₀
    obtain ⟨η, hη, sep⟩ := MoT.Pf.S01_M5.SphereLike.separate h hW (ρ := ε / 3) (by linarith)
    obtain ⟨t, ht, hcov⟩ := exists_cover h hW (η := min η (ε / 6)) (lt_min hη (by linarith))
    have pairs : ∀ s : Finset (Set X × Set X), s ⊆ t ×ˢ t →
        ∃ 𝒯', Relation.ReflTransGen Step 𝒯₀ 𝒯' ∧ ∀ V ∈ 𝒯'.faces, V ⊆ W → ∀ P ∈ s,
          (∀ a ∈ P.1, ∀ b ∈ P.2, ε / 3 ≤ dist a b) →
          ¬ ((closure V ∩ P.1).Nonempty ∧ (closure V ∩ P.2).Nonempty) := by
      intro s
      induction s using Finset.induction_on with
      | empty => exact fun _ => ⟨𝒯₀, .refl, fun V _ _ P hP => absurd hP (Finset.notMem_empty P)⟩
      | insert Q s _ ih =>
        intro hs
        obtain ⟨𝒯₁, h01, h1⟩ := ih ((Finset.subset_insert _ _).trans hs)
        by_cases hfar : ∀ a ∈ Q.1, ∀ b ∈ Q.2, ε / 3 ≤ dist a b
        swap
        · refine ⟨𝒯₁, h01, fun V hV hVW P hP hP' => ?_⟩
          rcases Finset.mem_insert.1 hP with rfl | hP
          exacts [absurd hP' hfar, h1 V hV hVW P hP hP']
        obtain ⟨hQ1, hQ2⟩ := Finset.mem_product.1 (hs (Finset.mem_insert_self _ _))
        obtain ⟨c1, n1, w1, d1⟩ := ht _ hQ1
        obtain ⟨c2, n2, w2, d2⟩ := ht _ hQ2
        have hW1 := h₀.trans (graph_mono h01)
        obtain ⟨c, p, q, hc, htame, hsep⟩ := sep 𝒯₁ Q.1 Q.2 hW1 c1 c2 n1 n2 w1 w2
          (d1.trans (min_le_left _ _)) (d2.trans (min_le_left _ _)) hfar
        obtain ⟨𝒯₂, h12, hc2⟩ := MoT.Pf.S01_M7.SphereLike.absorb h 𝒯₁ hc hW1 htame
        refine ⟨𝒯₂, h01.trans h12, fun V hV hVW P hP hP' => ?_⟩
        rcases Finset.mem_insert.1 hP with rfl | hP
        · refine hsep V (fun z hz => ⟨hVW hz, fun hzc => ?_⟩) (𝒯₂.face V hV).2.1
          exact MoT.Pf.S01_M7.notMem_graph 𝒯₂ hV hz (hc2 hzc)
        obtain ⟨V₁, hV₁, hsub⟩ := refines h12 V hV
        have hV₁W : V₁ ⊆ W := by
          obtain ⟨z, hz⟩ := (𝒯₂.face V hV).2.1.nonempty
          refine MoT.Pf.S01_M4.subset_of_disjoint_frontier hW.1
            (𝒯₁.face V₁ hV₁).2.1.isPreconnected ?_ ⟨z, hsub hz, hVW hz⟩
          exact disjoint_left.2 fun u hu hu' =>
            MoT.Pf.S01_M7.notMem_graph 𝒯₁ hV₁ hu (hW1 hu')
        intro hmeet
        have mono : ∀ A : Set X, (closure V ∩ A).Nonempty → (closure V₁ ∩ A).Nonempty :=
          fun A hA => hA.mono (inter_subset_inter_left _ (closure_mono hsub))
        exact h1 V₁ hV₁ hV₁W P hP hP' ⟨mono _ hmeet.1, mono _ hmeet.2⟩
    obtain ⟨𝒯', h', hfin⟩ := pairs _ Subset.rfl
    refine ⟨𝒯', h', fun V hV hVW => diam_le_of_forall_dist_le (by linarith) fun x hx y hy => ?_⟩
    obtain ⟨A, hA, hxA⟩ := mem_iUnion₂.1 (hcov (subset_closure (hVW hx)))
    obtain ⟨B, hB, hyB⟩ := mem_iUnion₂.1 (hcov (subset_closure (hVW hy)))
    have hnear : ¬ ∀ a ∈ A, ∀ b ∈ B, ε / 3 ≤ dist a b := fun hfar =>
      hfin V hV hVW (A, B) (Finset.mem_product.2 ⟨hA, hB⟩) hfar
        ⟨⟨x, subset_closure hx, hxA⟩, ⟨y, subset_closure hy, hyB⟩⟩
    push Not at hnear
    obtain ⟨a, ha, b, hb, hab⟩ := hnear
    have h1 : dist x a ≤ ε / 6 :=
      (dist_le_diam_of_mem (bdd A) hxA ha).trans ((ht A hA).2.2.2.trans (min_le_right _ _))
    have h2 : dist b y ≤ ε / 6 :=
      (dist_le_diam_of_mem (bdd B) hb hyB).trans ((ht B hB).2.2.2.trans (min_le_right _ _))
    linarith [dist_triangle4 x a b y]
  -- all faces
  have all : ∀ s : Finset (Set X), (∀ W ∈ s, W ∈ 𝒯.faces) →
      ∃ 𝒯', Relation.ReflTransGen Step 𝒯 𝒯' ∧
        ∀ V ∈ 𝒯'.faces, ∀ W ∈ s, V ⊆ W → diam V ≤ 2 * ε / 3 := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact fun _ => ⟨𝒯, .refl, fun V _ W hW => absurd hW (Finset.notMem_empty W)⟩
    | insert W₀ s _ ih =>
      intro hs
      obtain ⟨𝒯₁, h01, h1⟩ := ih fun W hW => hs W (Finset.mem_insert_of_mem hW)
      have hW₀ := hs W₀ (Finset.mem_insert_self _ _)
      have hfr : frontier W₀ ⊆ 𝒯.graph := fun z hz => mem_iUnion₂.2 ⟨W₀, hW₀, hz⟩
      obtain ⟨𝒯₂, h12, h2⟩ := key W₀ (𝒯.face W₀ hW₀) 𝒯₁ (hfr.trans (graph_mono h01))
      refine ⟨𝒯₂, h01.trans h12, fun V hV W hW hVW => ?_⟩
      rcases Finset.mem_insert.1 hW with rfl | hW
      · exact h2 V hV hVW
      obtain ⟨V₁, hV₁, hsub⟩ := refines h12 V hV
      obtain ⟨W₁, hW₁, hsub₁⟩ := refines h01 V₁ hV₁
      obtain ⟨z, hz⟩ := (𝒯₂.face V hV).2.1.nonempty
      have e : W₁ = W := 𝒯.disj.elim hW₁ (hs W (Finset.mem_insert_of_mem hW))
        (not_disjoint_iff.2 ⟨z, hsub₁ (hsub hz), hVW hz⟩)
      exact (diam_mono hsub (bdd _)).trans (h1 V₁ hV₁ W hW (e ▸ hsub₁))
  obtain ⟨𝒯', h', hfin⟩ := all 𝒯.finite.toFinset fun W hW => 𝒯.finite.mem_toFinset.1 hW
  refine ⟨𝒯', h', fun V hV => ?_⟩
  obtain ⟨W, hW, hsub⟩ := refines h' V hV
  exact (hfin V hV W (𝒯.finite.mem_toFinset.2 hW) hsub).trans_lt (by linarith)

end MoT.Pf.S01_M8
