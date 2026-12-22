import IGBlueprint.Lib.N43_2FinAsm

/-!
# Node 43.2: the end of a ray

The live times form an open interval; `Lands` is convergence at its end. A path which does not converge has two limit points.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N43_2Fin

open IGBlueprint
open IGBlueprint.Lib.N25_6Fin (Alive posAt late_mem tendsto_of_lands lands_of_tendsto endTime_alive ordConnected_alive)
open IGBlueprint.Lib.N43_1Fin (half_greenian)

variable {k θ : ℝ} {b : Steps} {z : ℂ} {h : HField} {I : Set ℝ} {x : ℝ → ℂ}

theorem mem_late (hI : I.Nonempty) {S : Set ℝ} : S ∈ late I ↔ ∃ a ∈ I, I ∩ Ioi a ⊆ S := by
  unfold late
  rw [mem_biInf_of_directed]
  · exact ⟨fun ⟨a, ha, h⟩ => ⟨a, ha, h⟩, fun ⟨a, ha, h⟩ => ⟨a, ha, h⟩⟩
  · rintro s hs t ht
    rcases le_total s t with hst | hst
    · exact ⟨t, ht, principal_mono.2 fun u hu => ⟨hu.1, hst.trans_lt hu.2⟩, le_rfl⟩
    · exact ⟨s, hs, le_rfl, principal_mono.2 fun u hu => ⟨hu.1, hst.trans_lt hu.2⟩⟩
  · exact hI

theorem neBot_late (hI : I.Nonempty) (hO : IsOpen I) : (late I).NeBot := by
  refine ⟨fun h => ?_⟩
  obtain ⟨a, ha, h1⟩ := (mem_late hI).1 (h ▸ mem_bot : (∅ : Set ℝ) ∈ late I)
  obtain ⟨ε, hε, h2⟩ := Metric.isOpen_iff.1 hO a ha
  exact h1 (show a + ε / 2 ∈ I ∩ Ioi a from
    ⟨h2 (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith), by show a < a + ε / 2; linarith⟩)

theorem clusters_iff (hI : I.Nonempty) {q : Sph} :
    Clusters x I q ↔ ClusterPt q (map (fun t => pt (x t)) (late I)) := by
  rw [clusterPt_iff_frequently]
  constructor
  · intro h O hO
    rw [frequently_map]
    intro h1
    obtain ⟨a, ha, h2⟩ := (mem_late hI).1 h1
    obtain ⟨t, ht, hat, h3⟩ := h a ha O hO
    exact h2 ⟨ht, hat⟩ h3
  · intro h a ha O hO
    have h1 := (frequently_map.1 (h O hO)).and_eventually (late_mem ha)
    obtain ⟨t, h2, h3⟩ := h1.exists
    exact ⟨t, h3.1, h3.2, h2⟩

/-- **A path without a limit has two limit points.** -/
theorem two_clusters (hI : I.Nonempty) (hO : IsOpen I)
    (h : ∀ q, ¬ Tendsto (fun t => pt (x t)) (late I) (𝓝 q)) :
    ∃ p q : Sph, p ≠ q ∧ Clusters x I p ∧ Clusters x I q := by
  have := neBot_late hI hO
  obtain ⟨p, -, hp⟩ := isCompact_univ (X := Sph) (f := map (fun t => pt (x t)) (late I)) (by simp)
  by_contra hcon
  push Not at hcon
  refine h p (isCompact_univ.le_nhds_of_unique_clusterPt (by simp) fun q _ hq => ?_)
  by_contra hne
  exact hcon p q (Ne.symm hne) ((clusters_iff hI).2 hp) ((clusters_iff hI).2 hq)

/-! ### The ray -/

theorem isOpen_alive {V : Window} {γ : Ray} (hf : N28_2Fin.Fine V γ) : IsOpen (Alive V γ) := by
  refine isOpen_iff_mem_nhds.2 fun t ht => ?_
  obtain ⟨n, hn⟩ := hf.walks.level ht
  filter_upwards [Iio_mem_nhds hn] with s hs
  exact ⟨n, le_of_lt hs⟩

/-- The facts on one ray which are used. -/
structure Path (z : ℂ) (x : ℝ → ℂ) (I : Set ℝ) : Prop where
  ne : I.Nonempty
  op : IsOpen I
  oc : I.OrdConnected
  cont : ContinuousOn x I
  maps : MapsTo x I H

theorem path_of_fine {γ : Ray} (hf : N28_2Fin.Fine (around hWin z) γ) :
    Path z (N43_1Fin.pos hWin z γ) (Alive (around hWin z) γ) :=
  ⟨⟨_, endTime_alive 0⟩, isOpen_alive hf, ordConnected_alive,
    fun _ ht => ((hf.walks.continuousAt_pos ht).add_const z).continuousWithinAt,
    fun _ ht => N25_6Fin.mem_around_hWin.1 (hf.walks.pos_mem ht)⟩

theorem lands_iff {q : Sph} : Lands k θ b z h q ↔
    Tendsto (fun t => pt (Xr k θ b z h t)) (late (Lv k θ b z h)) (𝓝 q) :=
  ⟨tendsto_of_lands, lands_of_tendsto⟩

/-- **Every compact set is left**, from 31.2. -/
theorem ae_escape (hE : Frozen31_2) (hk : flowing k) (hb : b.valid) (hz : z ∈ H) :
    ∀ᵐ h ∂b.law, ∀ K ⊆ H, IsCompact K → ∃ a ∈ Lv k θ b z h, ∀ t ∈ Lv k θ b z h, a < t → Xr k θ b z h t ∉ K := by
  obtain ⟨hHG, hHt, hHc, -⟩ := half_greenian
  have h1 := N43_1Fin.sample_proper (h := id) hHt (version (θ := θ) hk hb hz).2
  have h2 := hE.1 hWin b.mean k ⟨hHG, hHt, hHc, (N25_6Fin.mean_spec hb).1⟩ hk z hz θ
  change ∀ᵐ x ∂maximal (.flow k 0 0) (around hWin z) (fun w => b.mean (w + z) + θ * (Seed.flow k 0 0).σ), _ at h2
  rw [← h1.2] at h2
  filter_upwards [ae_of_ae_map h1.1 h2] with h h3 K hK hKc
  obtain ⟨i, hi⟩ := h3 K hK hKc
  exact ⟨_, endTime_alive i, fun t ht hlt => hi t ht hlt⟩

/-- A limit point of a path which leaves all compact sets is on the frontier. -/
theorem cluster_frontier (hP : Path z x I) (hE : ∀ K ⊆ H, IsCompact K → ∃ a ∈ I, ∀ t ∈ I, a < t → x t ∉ K) {q : Sph}
    (hq : Clusters x I q) : q ∈ frontier half := by
  rw [N17_2Far.isOpen_half.frontier_eq]
  constructor
  · rw [mem_closure_iff_nhds]
    intro O hO
    obtain ⟨a, ha⟩ := hP.ne
    obtain ⟨t, ht, -, h1⟩ := hq a ha O hO
    exact ⟨_, h1, x t, hP.maps ht, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    have hHo : IsOpen H := QuantumZipper.isOpen_H
    obtain ⟨ε, hε, h1⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hHo.mem_nhds hw)
    obtain ⟨a, ha, h2⟩ := hE _ h1 (isCompact_closedBall w ε)
    obtain ⟨t, ht, hat, v, hv, h3⟩ := hq a ha (pt '' Metric.closedBall w ε)
      ((OnePoint.isOpenEmbedding_coe (X := ℂ)).isOpenMap.image_mem_nhds (Metric.closedBall_mem_nhds w hε))
    exact h2 t ht hat (OnePoint.coe_injective h3 ▸ hv)

end IGBlueprint.Lib.N43_2Fin
