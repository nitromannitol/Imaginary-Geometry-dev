import IGBlueprint.Lib.N29_8PropLaw
import IGBlueprint.Lib.N28_4FinHist
import IGBlueprint.Lib.N29_7FinBanks
import IGBlueprint.Lib.N29_5Closed

/-!
# Node 29.8, proper domains: the pair of the plane

The two rays of the plane as measurable functions of the field (`Pl`), with all the almost sure properties which
are used (`exists_plane`). `read_same`: a proper field and a plane field with the same local field up to the period
have the same local fields seen with the angles of the rays.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N29_8Prop
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N25_1Fin

/-- The samples of the plane, with their properties. -/
structure Pl (p : Seed) (θ : Fin 2 → ℝ) (S : Fin 2 → PlaneField → Ray) (e : Fin 2 → PlaneField → PlaneRay) : Prop where
  meas : ∀ i, Measurable (S i)
  sample : ∀ i, RaySample (.plane p.r) p (plaw p) 0 (θ i) id (S i)
  law : ∀ i, HasLawOn (plaw p) (fun g => (e i g, reduceField p.r (moveField ⊤ 0 (θ i * p.σ) g))) (entrance p)
  ok : ∀ᵐ g ∂plaw p, ∃ n, PairOk p θ g (fun i => S i g) (fun i => e i g) n

theorem exists_plane (h27 : Frozen27_5) (h28 : Frozen28_2) (H : N29_8Fin.PlaneGraphs) {p : Seed} {θ : Fin 2 → ℝ}
    (hp : p.good) (hk : p.q < 4) (hd : θ 1 - θ 0 ∈ Ioo 0 (p.r / p.σ)) : ∃ S e, Pl p θ S e := by
  obtain ⟨F, hF⟩ := N29_2Closed.exists_planeVersion_of_good h27 h28 hp hk
  choose S hSm hSs _ using fun i => exists_sample hp hF 0 (θ i)
  have hP := isProb_plaw hp
  have hg : conicPair p (plaw p) θ id (fun g i => S i g) :=
    ⟨planeFits hp, hP, ⟨aemeasurable_id, Measure.map_id⟩, hSs,
      indep_graph measurable_id (γ := fun g i => S i g) (measurable_pi_iff.2 hSm)⟩
  choose e he hae using N29_7Fin.sample_ray hp hk hg
  have h5 := @N29_5Closed.n29_5_of @h27 h28
  have hb := N28_4Fin.Rk.ae_entrance_fst hp (N29_7Fin.ae_clean @h5 hp hk hg hd)
  rw [← (he 0).2] at hb
  refine ⟨S, e, hSm, hSs, he, ?_⟩
  filter_upwards [ae_all_iff.2 hae, ae_of_ae_map (he 0).1 hb, N29_7Fin.ae_partition_all @h5 hp hk hg hd,
    H p (plaw p) θ id _ hp hk hg hd] with g h1 h2 h3 h4
  choose hn hf n _ hr using h1
  exact ⟨n, hn, hf, hr, h2.below, h3, h4⟩

/-- The local fields seen with the angles. -/
theorem read_same {p : Seed} {U O : Window} {h : Fld U} {g : PlaneField} {N : ℤ} (hO : O ≤ U)
    (hN : restrictField O h = shift (restrictField O g) (N * p.r)) (c : ℝ) :
    reduceField p.r (restrictField O (moveField (around U 0) 0 c h)) =
      reduceField p.r (restrictField O (moveField ⊤ 0 c g)) := by
  have h0 : ∀ w ∈ points O, w + 0 ∈ points O := fun w hw => by rwa [add_zero]
  have hO' : O ≤ around U 0 := by rwa [N25_6Fin.around_zero]
  rw [← N29_11Fin.move_restrict hO hO' N28_2Fin.around_maps h0 h, ← N29_11Fin.move_restrict le_top le_top (maps_top 0) h0 g, hN,
    N29_12Fin.move_shift h0, reduce_shift_int]

end IGBlueprint.Lib.N29_8Prop
