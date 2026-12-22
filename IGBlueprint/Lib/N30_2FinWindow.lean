import IGBlueprint.Lib.SphereRiemann
import IGBlueprint.S30AccessData

/-! Smooth windows around a compact set, bounded by level curves of Riemann maps of the finitely
many complementary components that must be cut off (Lib for node 30.2). -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Function
open SupercriticalConformalCovariance (IsConformalBijection)

namespace IGBlueprint.Lib.N30_2Fin

open IGBlueprint.Lib.SphereTopology IGBlueprint.Lib.SphereRiemann

/-- Finitely many components of an open set cover a compact subset. -/
theorem exists_pieces {O T : Set ℂ} (hO : IsOpen O) (hT : IsCompact T) (hTO : T ⊆ O) :
    ∃ (l : ℕ) (c : Fin l → ℂ), (∀ i, c i ∈ T) ∧
      (∀ i j, i ≠ j → Disjoint (connectedComponentIn O (c i)) (connectedComponentIn O (c j))) ∧
      T ⊆ ⋃ i, connectedComponentIn O (c i) := by
  classical
  obtain ⟨t, ht⟩ := hT.elim_finite_subcover (fun c : T => connectedComponentIn O (c : ℂ))
    (fun _ => hO.connectedComponentIn) (fun z hz => mem_iUnion.2 ⟨⟨z, hz⟩, mem_connectedComponentIn (hTO hz)⟩)
  let F : Finset (Set ℂ) := t.image fun c : T => connectedComponentIn O (c : ℂ)
  have hF : ∀ W : F, ∃ c ∈ T, connectedComponentIn O c = W.1 := fun W => by
    obtain ⟨c, -, hc⟩ := Finset.mem_image.1 W.2
    exact ⟨c, c.2, hc⟩
  choose c hcT hc using hF
  let e := F.equivFin
  refine ⟨F.card, fun i => c (e.symm i), fun i => hcT _, fun i j hij => ?_, fun z hz => ?_⟩
  · rw [Set.disjoint_left]
    intro z h1 h2
    have h3 : (e.symm i).1 = (e.symm j).1 := by
      rw [← hc, ← hc, connectedComponentIn_eq h1, connectedComponentIn_eq h2]
    exact hij (e.symm.injective (Subtype.ext h3))
  · obtain ⟨a, ha, hza⟩ := mem_iUnion₂.1 (ht hz)
    let W : F := ⟨connectedComponentIn O (a:ℂ), Finset.mem_image_of_mem _ ha⟩
    refine mem_iUnion.2 ⟨e W, ?_⟩
    simp only [Equiv.symm_apply_apply]
    rw [hc W]
    exact hza

/-- Riemann maps of the pieces, with a smaller disc covering the compact set. -/
theorem exists_piece_map {O T : Set ℂ} (hO : IsOpen O) (hT : IsCompact T) {l : ℕ} {c : Fin l → ℂ}
    (hcT : ∀ i, c i ∈ T) (hTO : T ⊆ O)
    (hd : ∀ i j, i ≠ j → Disjoint (connectedComponentIn O (c i)) (connectedComponentIn O (c j)))
    (hcov : T ⊆ ⋃ i, connectedComponentIn O (c i))
    (hsc : ∀ z ∈ O, IsSimplyConnected (connectedComponentIn O z)) (hne : O ≠ univ) (i : Fin l) :
    ∃ (φ : ℂ → ℂ) (ρ : ℝ), 0 < ρ ∧ ρ < 1 ∧ IsConformalBijection φ (ball 0 1) (connectedComponentIn O (c i)) ∧
      T ∩ connectedComponentIn O (c i) ⊆ φ '' ball 0 ρ := by
  have hi := hTO (hcT i)
  obtain ⟨φ, hφ, -, -⟩ := InteractingSLE.exists_isConformalBijection_ball_onto hO.connectedComponentIn
    (isConnected_connectedComponentIn_iff.2 hi) (hsc _ hi)
    (fun h => hne (univ_subset_iff.1 (h ▸ connectedComponentIn_subset O (c i))))
    (mem_connectedComponentIn hi)
  have hC : IsCompact (T ∩ connectedComponentIn O (c i)) := by
    have he : T ∩ connectedComponentIn O (c i) = T \ ⋃ j ∈ {j | j ≠ i}, connectedComponentIn O (c j) := by
      ext z
      simp only [mem_inter_iff, Set.mem_sdiff, mem_iUnion, mem_ofPred_eq, not_exists]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h1, fun j hj hz => Set.disjoint_left.1 (hd i j hj.symm) h2 hz⟩
      · rintro ⟨h1, h2⟩
        obtain ⟨j, hj⟩ := mem_iUnion.1 (hcov h1)
        by_cases hji : j = i
        · exact ⟨h1, hji ▸ hj⟩
        · exact absurd hj (h2 j hji)
    rw [he]
    exact hT.diff (isOpen_biUnion fun _ _ => hO.connectedComponentIn)
  have hinv := InteractingSLE.isConformalBijection_invFunOn isOpen_ball hφ
  have hC' : IsCompact (invFunOn φ (ball 0 1) '' (T ∩ connectedComponentIn O (c i))) :=
    hC.image_of_continuousOn (hinv.1.continuousOn.mono inter_subset_right)
  have hsub : invFunOn φ (ball 0 1) '' (T ∩ connectedComponentIn O (c i)) ⊆ ball 0 1 := by
    rintro _ ⟨z, hz, rfl⟩
    exact hinv.2.mapsTo hz.2
  obtain ⟨ρ, hρ1, hρ⟩ := exists_pos_lt_subset_ball one_pos hC'.isClosed hsub
  exact ⟨φ, ρ, hρ1.1, hρ1.2, hφ, fun z hz => ⟨invFunOn φ (ball 0 1) z, hρ ⟨z, hz, rfl⟩,
    invFunOn_eq (hφ.2.surjOn hz.2)⟩⟩

/-- A compact subset of a planar region lies in a compact connected subset with two points. -/
theorem exists_connected_superset {U K : Set ℂ} (hU : IsOpen U) (hUc : IsConnected U) (hK : IsCompact K)
    (hKU : K ⊆ U) : ∃ K', IsCompact K' ∧ IsConnected K' ∧ K'.Nontrivial ∧ K ⊆ K' ∧ K' ⊆ U := by
  obtain ⟨a, ha⟩ := hUc.nonempty
  have hball : ∀ z : U, ∃ r > 0, closedBall (z:ℂ) r ⊆ U := fun z =>
    Metric.nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds z.2)
  choose r hr hrU using hball
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun z : U => ball (z:ℂ) (r z)) (fun _ => isOpen_ball)
    (fun z hz => mem_iUnion.2 ⟨⟨z, hKU hz⟩, mem_ball_self (hr _)⟩)
  have hpc : IsPathConnected U := (hU.isConnected_iff_isPathConnected).1 hUc
  have hpath : ∀ z : U, ∃ γ : Path a (z:ℂ), range γ ⊆ U := fun z => by
    have hj := hpc.joinedIn a ha z z.2
    exact ⟨hj.somePath, by rintro _ ⟨s, rfl⟩; exact hj.somePath_mem s⟩
  choose γ hγ using hpath
  let a' : U := ⟨a, ha⟩
  let P : U → Set ℂ := fun z => range (γ z) ∪ closedBall (z:ℂ) (r z)
  have hPc : ∀ z, IsCompact (P z) := fun z => (isCompact_range (γ z).continuous).union (isCompact_closedBall _ _)
  have hPa : ∀ z, a ∈ P z := fun z => Or.inl ⟨0, (γ z).source⟩
  have hPcon : ∀ z, IsPreconnected (P z) := fun z =>
    IsPreconnected.union (z:ℂ) ⟨1, (γ z).target⟩ (mem_closedBall_self (hr z).le)
      (isPreconnected_range (γ z).continuous) (convex_closedBall _ _).isPreconnected
  refine ⟨P a' ∪ ⋃ z ∈ t, P z, (hPc _).union (t.isCompact_biUnion fun z _ => hPc z), ⟨⟨a, Or.inl (hPa _)⟩, ?_⟩, ?_, ?_, ?_⟩
  · by_cases hte : t.Nonempty
    · obtain ⟨z₀, hz₀⟩ := hte
      refine IsPreconnected.union a (hPa _) (mem_iUnion₂.2 ⟨z₀, hz₀, hPa _⟩) (hPcon _) ?_
      exact isPreconnected_of_forall a fun y hy => by
        obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.1 hy
        exact ⟨P z, subset_biUnion_of_mem (u := P) hz, hPa z, hyz, hPcon z⟩
    · rw [Finset.not_nonempty_iff_eq_empty.1 hte]
      simpa using hPcon a'
  · refine ⟨a, Or.inl (hPa _), a + (r a' : ℂ), Or.inl (Or.inr ?_), fun h => ?_⟩
    · change a + (r a' : ℂ) ∈ closedBall a (r a')
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hr a')]
    · have : (r a' : ℂ) = 0 := by linear_combination -h
      exact (hr a').ne' (by exact_mod_cast this)
  · intro z hz
    obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.1 (ht hz)
    exact Or.inr (mem_iUnion₂.2 ⟨y, hy, Or.inr (ball_subset_closedBall hzy)⟩)
  · refine union_subset (union_subset (hγ _) (hrU _)) (iUnion₂_subset fun z _ => union_subset (hγ _) (hrU _))

end IGBlueprint.Lib.N30_2Fin
