import IGBlueprint.Lib.N56_2FinDefs
import IGBlueprint.Lib.ArcNonconstancy
import IGBlueprint.Lib.N45_1FinDisk

/-!
# Node 56.2: step 3: one boundary value along a half disk

`val_cluster`: a cluster point of preimages is a preimage of the limit. `inv_cont`: the inverse of a disk map is continuous. `accessStep`: the cluster
points along half disks which shrink to a point are a connected subset of the circle on which the map is constant, so there is only one.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N56_2Fin

open IGBlueprint IGBlueprint.Lib

variable {f : SphereMap} {U : Region}

/-- A point of the closed disc which is not in the disc is on the circle. -/
theorem circle_of {x : Sph} (h : x ∈ closure disc) (h' : x ∉ disc) : x ∈ unitCircle := by
  obtain ⟨z, hz, rfl⟩ := SphereRiemann.closure_disc_subset h
  refine ⟨z, ?_, rfl⟩
  rcases (mem_closedBall.1 hz).lt_or_eq with h1 | h1
  · exact absurd ⟨z, h1, rfl⟩ h'
  · exact h1

/-- A point of the closed disc over a point of the domain is in the disc. -/
theorem disc_of (hf : Extended f disc U) {x : Sph} (h : x ∈ closure disc) (h' : f x ∈ U) : x ∈ disc := by
  by_contra hn
  have := ArcNonconstancy.mapsTo_frontier hf (circle_of h hn)
  rw [hf.1.2.1.1.frontier_eq] at this
  exact this.2 h'

theorem val_cluster {ι : Type*} {l : Filter ι} {g : ι → Sph} {y ξ : Sph} (hf : Extended f disc U) (hg : ∀ᶠ i in l, g i ∈ closure disc)
    (h : Tendsto (f ∘ g) l (𝓝 y)) (hξ : MapClusterPt ξ l g) : ξ ∈ closure disc ∧ f ξ = y := by
  have h1 : ξ ∈ closure disc := isClosed_closure.mem_of_frequently_of_tendsto (f := id) (b := 𝓝 ξ)
    ((mapClusterPt_iff_frequently.1 hξ |> fun h => by
      rw [Filter.frequently_iff]
      intro W hW
      obtain ⟨i, h2, h3⟩ := ((h W hW).and_eventually hg).exists
      exact ⟨g i, h2, h3⟩)) tendsto_id
  refine ⟨h1, ?_⟩
  by_contra hne
  obtain ⟨A, B, hA, hB, a1, a2, a3⟩ := t2_separation hne
  have h2 : ∀ᶠ x in 𝓝[closure disc] ξ, f x ∈ A := (hf.2 ξ h1).eventually_mem (hA.mem_nhds a1)
  rw [eventually_nhdsWithin_iff] at h2
  obtain ⟨i, h3, h4, h5⟩ := ((mapClusterPt_iff_frequently.1 hξ _ h2).and_eventually (hg.and (h.eventually_mem (hB.mem_nhds a2)))).exists
  exact Set.disjoint_left.1 a3 (h3 h4) h5

theorem inv_mem (hf : Extended f disc U) {y : Sph} (hy : y ∈ U) : InverseOn f disc y ∈ disc ∧ f (InverseOn f disc y) = y := by
  obtain ⟨x, hx, e⟩ := hf.1.2.2.1.surjOn hy
  exact Classical.epsilon_spec (p := fun x => x ∈ disc ∧ f x = y) ⟨x, hx, e⟩

/-- **The inverse of a disk map is continuous.** -/
theorem inv_cont (hf : Extended f disc U) : ContinuousOn (InverseOn f disc) U := by
  intro y hy
  refine le_nhds_of_unique_clusterPt fun ξ hξ => ?_
  have hg : ∀ᶠ x in 𝓝[U] y, InverseOn f disc x ∈ closure disc := eventually_mem_nhdsWithin.mono fun x hx => subset_closure (inv_mem hf hx).1
  have h1 : Tendsto (f ∘ InverseOn f disc) (𝓝[U] y) (𝓝 y) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).congr' (eventually_mem_nhdsWithin.mono fun x hx => (inv_mem hf hx).2.symm)
  obtain ⟨h2, h3⟩ := val_cluster hf hg h1 hξ
  have h4 := inv_mem hf hy
  exact hf.1.2.2.1.injOn (disc_of hf h2 (h3 ▸ hy)) h4.1 (h3.trans h4.2.symm)

/-- **Step 3.** -/
theorem accessStep : AccessStep := by
  intro f U x φ ε hε hf hc hm hx hxU
  set g := InverseOn f disc ∘ φ with hg
  have hB : (𝓝[H] (0:ℂ)).HasBasis (fun r : ℝ => 0 < r ∧ r ≤ ε) fun r => H ∩ ball 0 r := by
    have h1 : (𝓝 (0:ℂ)).HasBasis (fun r : ℝ => 0 < r ∧ r ≤ ε) (ball 0) := nhds_basis_ball.to_hasBasis
      (fun r hr => ⟨min r ε, ⟨lt_min hr hε, min_le_right _ _⟩, ball_subset_ball (min_le_left _ _)⟩) fun r hr => ⟨r, hr.1, Subset.rfl⟩
    exact (nhdsWithin_hasBasis h1 H).to_hasBasis (fun r hr => ⟨r, hr, by rw [inter_comm]⟩) fun r hr => ⟨r, hr, by rw [inter_comm]⟩
  have hin : ∀ᶠ w in 𝓝[H] (0:ℂ), w ∈ H ∩ ball 0 ε := hB.mem_of_mem ⟨hε, le_rfl⟩
  have h0 : ∀ r > 0, (H ∩ ball (0:ℂ) r).Nonempty := fun r hr => by
    refine ⟨((r / 2 : ℝ) : ℂ) * Complex.I, ?_, ?_⟩
    · show 0 < (((r / 2 : ℝ) : ℂ) * Complex.I).im
      simp; exact hr
    · rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_of_nonneg (by linarith)]; linarith
  have hgc : ContinuousOn g (H ∩ ball 0 ε) := (inv_cont hf).comp hc hm
  have hgm : ∀ w ∈ H ∩ ball 0 ε, g w ∈ disc := fun w hw => (inv_mem hf (hm hw)).1
  have hfg : Tendsto (f ∘ g) (𝓝[H] 0) (𝓝 x) := hx.congr' (hin.mono fun w hw => (inv_mem hf (hm hw)).2.symm)
  have hcl : ∀ ξ, MapClusterPt ξ (𝓝[H] 0) g → ξ ∈ unitCircle ∧ f ξ = x := fun ξ hξ => by
    obtain ⟨h1, h2⟩ := val_cluster hf (hin.mono fun w hw => subset_closure (hgm w hw)) hfg hξ
    exact ⟨circle_of h1 fun h => hxU (h2 ▸ hf.1.2.2.1.mapsTo h), h2⟩
  -- the cluster points are connected
  set K : ℕ → Set Sph := fun n => closure (g '' (H ∩ ball 0 (ε / (n + 1)))) with hK
  have hr : ∀ n : ℕ, 0 < ε / (n + 1) ∧ ε / (n + 1) ≤ ε := fun n =>
    ⟨by positivity, div_le_self hε.le (by have : (0:ℝ) ≤ n := n.cast_nonneg; linarith)⟩
  have hconv : ∀ r, Convex ℝ (H ∩ ball (0:ℂ) r) := fun r => (convex_halfSpace_im_gt 0).inter (convex_ball _ _)
  have hKc : IsConnected (⋂ n, K n) := by
    refine N4_1BVCluster.connected_nested_inter (fun n => isClosed_closure) (fun m n hmn => closure_mono (image_mono (inter_subset_inter_right _
      (ball_subset_ball (div_le_div_of_nonneg_left hε.le (by positivity) (by exact_mod_cast Nat.succ_le_succ hmn)))))) fun n => ?_
    exact (IsConnected.image ⟨h0 _ (hr n).1, (hconv _).isPreconnected⟩ g
      (hgc.mono (inter_subset_inter_right _ (ball_subset_ball (hr n).2)))).closure
  have hKe : ∀ ξ, ξ ∈ (⋂ n, K n) ↔ MapClusterPt ξ (𝓝[H] 0) g := fun ξ => by
    have h1 := (hB.map g).clusterPt_iff_forall_mem_closure (x := ξ)
    rw [mapClusterPt_def, h1, mem_iInter]
    refine ⟨fun h r hr' => ?_, fun h n => h _ (hr n)⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (ε / r)
    refine closure_mono (image_mono (inter_subset_inter_right _ (ball_subset_ball ?_))) (h n)
    rw [div_lt_iff₀ hr'.1] at hn
    rw [div_le_iff₀ (by positivity)]
    nlinarith [hr'.1]
  obtain ⟨v, hv⟩ := hKc.nonempty
  have huniq : ∀ ξ, MapClusterPt ξ (𝓝[H] 0) g → ξ = v := fun ξ hξ => by
    by_contra hne
    set C : Set ℂ := pt ⁻¹' ⋂ n, K n with hC
    have hCe : pt '' C = ⋂ n, K n := image_preimage_eq_of_subset fun ζ hζ => by
      obtain ⟨z, -, e⟩ := (hcl ζ ((hKe ζ).1 hζ)).1
      exact ⟨z, e⟩
    have hCp : IsPreconnected C := by
      have := hKc.isPreconnected
      rw [← hCe] at this
      exact (OnePoint.isOpenEmbedding_coe.isInducing.isPreconnected_image).1 this
    obtain ⟨⟨z, hz, rfl⟩, -⟩ := hcl ξ hξ
    obtain ⟨⟨z', hz', rfl⟩, -⟩ := hcl v ((hKe v).1 hv)
    obtain ⟨a, b, hab, h1⟩ := N45_1Fin.arc_of_conn hCp (fun w hw => by
      obtain ⟨⟨w', hw', e⟩, -⟩ := hcl _ ((hKe _).1 hw)
      rw [← OnePoint.coe_injective e]; exact mem_sphere_zero_iff_norm.1 hw') (show z ∈ C from (hKe _).2 hξ) (show z' ∈ C from hv)
      fun h => hne (congrArg pt h)
    exact ArcNonconstancy.not_const_on_arc hf hab x fun t ht => (hcl _ ((hKe _).1 (h1 t ht))).2
  obtain ⟨h1, h2⟩ := hcl v ((hKe v).1 hv)
  exact ⟨v, h1, h2, le_nhds_of_unique_clusterPt huniq⟩

end IGBlueprint.Lib.N56_2Fin
