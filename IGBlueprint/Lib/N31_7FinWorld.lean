import IGBlueprint.Lib.N31_7FinFork
import IGBlueprint.Lib.N31_7FinPair
import IGBlueprint.Lib.N31_1Fin
import IGBlueprint.Lib.N31_6Fin

/-!
# Node 31.7: the rays of one plane field from all dyadic points

`worldStep`: almost surely the rays of one angle and of the opposite angle from all dyadic points have the properties `Wld`, by the
nodes 28.2–28.4 (contacts and mergers), 29.2 (the sheets), 31.1 (the finite nets), the facts for 31.6 and `forkStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N31_7Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N29_11Fin
open IGBlueprint.Lib.N31_2Fin (dy)
open IGBlueprint.Lib.N31_6Fin (hub_of arm_of_nr noRun_of_nr apart_pi)
open IGBlueprint.Lib.N31_1Fin (Joined)

variable {k : ℝ} {F : WPField (sd k).r → PlaneRay}

theorem square_sub (o : ℂ) {s : ℝ} (hs : 0 < s) : compactSquare o s 0 ⊆ ball o (3 / 2 * s) := fun p hp => by
  change |((p - o) * cis 0).re| ≤ s ∧ |((p - o) * cis 0).im| ≤ s at hp
  rw [N31_2Fin.cis_zero', mul_one] at hp
  rw [mem_ball, dist_eq_norm]
  refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  nlinarith [sq_le_sq' (abs_le.1 hp.1).1 (abs_le.1 hp.1).2, sq_le_sq' (abs_le.1 hp.2).1 (abs_le.1 hp.2).2]

/-- The nets of node 31.1 for the canonical rays. -/
theorem ae_nets (hk : flowing k) (hF : PlaneVersion (sd k) F) (θ : ℝ) :
    ∀ᵐ g ∂plaw (sd k), ∀ o s, 0 < s → ∃ J : Set ℂ, J.Finite ∧ J ⊆ dy ∩ ball o (3 / 2 * s) ∧
      ∀ w ∈ dy ∩ ball o s, ∃ j ∈ J, Joined (ln F θ w g) (ln F θ j g) (ball o (3 / 2 * s)) := by
  have hG := (graph28_3 IGBlueprint.n27_5 IGBlueprint.n28_2 hk).1
  obtain ⟨z, hz⟩ := N31_2Fin.exists_enum
  choose S hSm hS hS' using fun i => exists_ray_sample hk hF θ (z i)
  have hfam : SameField (.plane (sd k).r) k (plaw (sd k)) z (fun _ => θ) id (fun h i => S i h) :=
    ⟨hk, fits_plane hk, isProb_plaw (good hk), ⟨aemeasurable_id, Measure.map_id⟩, fun i => hS i⟩
  have h1 := (N31_1Fin.n31_1 (plaw (sd k)) (.plane (sd k).r) k θ z id (fun h i => S i h) hfam hz).1 rfl
  have h2 : ∀ᵐ g ∂plaw (sd k), ∀ i j, z i ≠ z j → ∀ t, ln F θ (z i) g t ≠ z j := by
    refine ae_all_iff.2 fun i => ae_all_iff.2 fun j => ?_
    by_cases hij : z i = z j
    · exact .of_forall fun g hg => absurd hij hg
    · exact (ae_ne hk hF θ hij).mono fun g hg _ => hg
  have h3 : ∀ᵐ g ∂plaw (sd k), ∀ i j, Mrg (ln F θ (z i) g) (ln F θ (z j) g) :=
    ae_all_iff.2 fun i => ae_all_iff.2 fun j => ae_mrg IGBlueprint.n27_1 IGBlueprint.n27_5 IGBlueprint.n28_2 hk hG hF θ (z i) (z j)
  filter_upwards [h1, h2, h3, ae_all_iff.2 hS', ae_all_iff.2 fun i => ae_ray hk hF θ (z i)] with g a1 a2 a3 a4 a5
  intro o s hs
  have hγ : ∀ i, planeBranch (z i) (S i g) = crv (ln F θ (z i) g) (z i) := fun i => by
    obtain ⟨j, hj⟩ := a4 i
    show Ray.limitPath ⊤ (z i) (S i g) = _
    rw [hj]
    exact (a5 i).limitPath j (z i)
  obtain ⟨J, hJI, hJ, hnet⟩ := a1 o s 0 hs (s / 2) (by positivity)
  have hzd : ∀ i, z i ∈ dy := fun i => hz ▸ mem_range_self i
  refine ⟨z '' J, hJ.image z, ?_, ?_⟩
  · rintro _ ⟨j, hj, rfl⟩
    exact ⟨hzd j, square_sub o hs (hJI hj)⟩
  · rintro w ⟨hw, hwo⟩
    obtain ⟨i, rfl⟩ : w ∈ range z := hz ▸ hw
    obtain ⟨j, hj, hd⟩ := hnet i (N31_2Fin.ball_sub_square o s hwo)
    refine ⟨z j, mem_image_of_mem z hj, ?_⟩
    have hsub : ball (z i) (s / 2) ⊆ ball o (3 / 2 * s) := ball_subset_ball' (by
      have : dist (z i) o < s := hwo
      linarith)
    by_cases hij : z i = z j
    · rw [← hij]
      exact N31_2Fin.joined_self ((a5 i).ridge _) (mem_of_superset (ball_mem_nhds _ (by positivity)) hsub)
    · have hd' : branchDistance (planeBranch (z i) (S i g)) (planeBranch (z j) (S j g)) < s / 2 := hd
      rw [hγ i, hγ j] at hd'
      obtain ⟨a, b, hm, h4, h5⟩ := N31_2Fin.joined_of_branchDistance ((a5 i).ridge _) ((a5 j).ridge _) hij (a2 i j hij)
        (a2 j i (Ne.symm hij)) (a3 i j) hd'
      exact ⟨a, b, hm, fun r hr => hsub (h4 r hr), fun r hr => hsub (h5 r hr)⟩

/-- **Step 2: the rays from all dyadic points.** -/
theorem worldStep : WorldStep := by
  intro k hk F hF θ
  have h27 : N28_4Fin.Frozen27_5 := @IGBlueprint.n27_5
  have h28 : Frozen28_2 := @IGBlueprint.n28_2
  have h29 : Frozen29_2 := @IGBlueprint.n29_2
  have hG : PlaneGraph (sd k) := (graph28_3 h27 h28 hk).1
  have hc : dy.Countable := by
    obtain ⟨q, hq⟩ := N31_2Fin.exists_enum
    rw [← hq]; exact countable_range _
  have one : ∀ {p : ℂ → PlaneField → Prop}, (∀ u, ∀ᵐ g ∂plaw (sd k), p u g) → ∀ᵐ g ∂plaw (sd k), ∀ u ∈ dy, p u g :=
    fun h => (ae_ball_iff hc).2 fun u _ => h u
  have two : ∀ {p : ℂ → ℂ → PlaneField → Prop}, (∀ u v, ∀ᵐ g ∂plaw (sd k), p u v g) →
      ∀ᵐ g ∂plaw (sd k), ∀ u ∈ dy, ∀ v ∈ dy, p u v g := fun h => one fun u => one fun v => h u v
  have hne : ∀ φ : ℝ, ∀ᵐ g ∂plaw (sd k), ∀ u ∈ dy, ∀ v ∈ dy, u ≠ v → ∀ s, ln F φ u g s ≠ v := fun φ => two fun u v => by
    by_cases huv : u = v
    · exact .of_forall fun g hg => absurd huv hg
    · exact (ae_ne hk hF φ huv).mono fun g hg _ => hg
  have hmg : ∀ φ : ℝ, ∀ᵐ g ∂plaw (sd k), ∀ u ∈ dy, ∀ v ∈ dy, Mrg (ln F φ u g) (ln F φ v g) := fun φ =>
    two fun u v => ae_mrg IGBlueprint.n27_1 h27 h28 hk hG hF φ u v
  filter_upwards [one fun u => ae_ray hk hF θ u, one fun u => ae_ray hk hF (θ + π) u,
    one fun u => ae_alt h29 hk hF (apart_pi θ) u, two fun u v => ae_contact h27 h28 hk hG hF θ u v,
    two fun u v => ae_nr h27 h28 hk hF (apart_pi θ) u v, hne θ, hne (θ + π), hmg θ, hmg (θ + π), ae_nets hk hF θ,
    one fun u => forkStep hk hF θ u] with g g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11
  exact {
    hub := fun v hv => by
      obtain ⟨d, hd⟩ := g3 v hv
      exact hub_of (g1 v hv) hd fun s t hst => (g4 v hv v hv s t hst).1
    cr := fun u hu v hv s t hst => (g4 u hu v hv s t hst).1
    mrg := g8
    off := g6
    ridge := fun u hu => (g2 u hu).ridge u
    mrg' := g9
    off' := g7
    arm := fun u hu v hv huv => ⟨arm_of_nr hk (g1 v hv) ((g2 u hu).ridge u) (g7 u hu v hv huv) huv (g6 v hv u hu huv.symm)
      (g5 v hv u hu), noRun_of_nr (g1 v hv) ((g2 u hu).ridge u) (g5 v hv u hu)⟩
    nets := g10
    fork := g11 }

end IGBlueprint.Lib.N31_7Fin
