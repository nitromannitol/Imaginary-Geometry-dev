import IGBlueprint.Lib.N43_2FinLate
import IGBlueprint.Lib.N29_11FinRule

/-!
# Node 43.2: the landing from the steps

`landStep_of`: `LandStep` from the frozen 31.2, `ContactStep`, `ChordStep` and `BarrierStep`. If the ray does not converge, its
end has two limit points on the frontier, one of them real, say `m`. On both sides of `m`, nearer than the other limit point,
there are chords which the ray cannot cross.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N43_2Fin

open IGBlueprint
open IGBlueprint.Lib.N28_2Fin (Co Fol neg)
open IGBlueprint.Lib.N28_4Fin (pass Germ)

variable {k θ : ℝ} {b : Steps} {z : ℂ}

theorem Blocks.germ {β y x : ℝ → ℂ} {s s' t : ℝ} (hg : Germ β y s s') (h : Blocks y x s' t) : Blocks β x s t := by
  obtain ⟨h1, h2, e, f, h3, h4⟩ := h
  exact ⟨fun h5 => h1 (hg.co.symm.trans h5), fun h5 => h2 (hg.co.symm.trans h5), e, f,
    hg.straight h3, h4⟩

/-- A represented arc is not crossed. -/
theorem stays_of {β x : ℝ → ℂ} {I : Set ℝ} {Y : ℕ → ℝ → ℂ} {J : ℕ → Set ℝ} (hJ : ∀ i, (J i).OrdConnected)
    (hrep : ∀ s ∈ Ioo (0 : ℝ) 1, ∃ i σ, Fol β (Y i) s 1 σ ∧ σ s ∈ J i ∧ σ 1 ∈ J i)
    (hc : ∀ i, ∀ s ∈ J i, ∀ t ∈ I, Y i s = x t →
      Blocks (Y i) x s t ∨ ∀ s' ∈ J i, s ≤ s' → ∃ t' ∈ I, t ≤ t' ∧ x t' = Y i s') : Stays β x I := by
  intro s hs t ht hst
  obtain ⟨i, σ, hσ, h0, h1⟩ := hrep (s / 2) ⟨by linarith [hs.1], by linarith [hs.1, hs.2]⟩
  have hsm : ∀ {r : ℝ}, r ∈ Icc s 1 → r ∈ Icc (s / 2) 1 := fun hr => ⟨by linarith [hr.1, hs.1], hr.2⟩
  have hsI : s ∈ Icc (s / 2) 1 := hsm ⟨le_rfl, hs.2.le⟩
  have hmem : ∀ r ∈ Icc (s / 2) 1, σ r ∈ J i := fun r hr => (hJ i).out h0 h1 (hσ.maps hr)
  rcases hc i (σ s) (hmem s hsI) t ht ((hσ.pos s hsI).trans hst) with h2 | h2
  · left
    refine h2.germ ?_
    refine ⟨min (s / 2) (1 - s), lt_min (by linarith [hs.1]) (by linarith [hs.2]), σ, rfl, hσ.mono' ?_ ?_⟩
    · linarith [min_le_left (s / 2) (1 - s)]
    · linarith [min_le_right (s / 2) (1 - s)]
  · right
    intro s' hs'
    obtain ⟨t', ht', h3, h4⟩ := h2 (σ s') (hmem s' (hsm hs')) (hσ.mono.monotoneOn hsI (hsm hs') hs'.1)
    exact ⟨t', ht', h3, h4.trans (hσ.pos s' (hsm hs'))⟩

/-- A ray is simple near each time. -/
theorem locArc_of_fine {h : HField} (hf : N28_2Fin.Fine (around hWin z) (halfRay k θ b z h)) :
    ∀ t ∈ Lv k θ b z h, N28_2Fin.LocArc (Xr k θ b z h) t := by
  intro t ht
  obtain ⟨d, hd, hc, hi⟩ := N28_2Fin.locArc_of ((hf.isPath (p := Seed.flow k 0 0) (θ := θ) (j := 0)).arc t ht)
  obtain ⟨e, he, hI⟩ := Metric.isOpen_iff.1 (N28_2Fin.isOpen_alive hf.walks) t ht
  have h1 : Icc (t - min d (e / 2)) (t + min d (e / 2)) ⊆ Icc (t - d) (t + d) :=
    Icc_subset_Icc (by linarith [min_le_left d (e / 2)]) (by linarith [min_le_left d (e / 2)])
  have h2 : ∀ r ∈ Icc (t - min d (e / 2)) (t + min d (e / 2)),
      Xr k θ b z h r = (Passage.fromRay hWin z (halfRay k θ b z h) (Seed.flow k 0 0) θ 0).pos r := fun r hr => by
    refine (hf.pos_eq (hI ?_)).symm
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hr.1, hr.2, min_le_right d (e / 2)]
  exact ⟨_, lt_min hd (by linarith), (hc.mono h1).congr h2, (hi.mono h1).congr fun r hr => (h2 r hr).symm⟩

theorem frontier_cases {q : Sph} (hq : q ∈ frontier half) : q = pole ∨ ∃ r : ℝ, q = realPt r :=
  N17_2Far.frontier_half_cases hq

/-- A real point has rational intervals on both sides which miss a finite set and another point. -/
theorem exists_sides (S : Finset ℝ) (m : ℝ) {q : Sph} (hq : q ≠ realPt m) : ∃ p₁ q₁ p₂ q₂ : ℚ,
    (p₁ : ℝ) < q₁ ∧ (q₁ : ℝ) < m ∧ m < p₂ ∧ (p₂ : ℝ) < q₂ ∧ Disjoint (Ioo (p₁ : ℝ) q₁) (S : Set ℝ) ∧
      Disjoint (Ioo (p₂ : ℝ) q₂) (S : Set ℝ) ∧ q ∉ realPt '' Icc (p₁ : ℝ) q₂ := by
  have h1 : ∀ᶠ r in 𝓝 m, r ∉ ((S : Set ℝ) \ {m}) :=
    ((S.finite_toSet.subset sdiff_subset).isClosed.isOpen_compl).mem_nhds fun h => h.2 rfl
  have h2 : ∀ᶠ r in 𝓝 m, realPt r ≠ q := by
    have hc : Continuous realPt := OnePoint.continuous_coe.comp Complex.continuous_ofReal
    exact hc.continuousAt.eventually_ne (Ne.symm hq)
  obtain ⟨ε, hε, h3⟩ := Metric.eventually_nhds_iff.1 (h1.and h2)
  have h4 : ∀ r, m - ε < r → r < m + ε → r ∉ ((S : Set ℝ) \ {m}) ∧ realPt r ≠ q := fun r a b => h3 (by
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
  obtain ⟨p₁, a1, a2⟩ := exists_rat_btwn (show m - ε < m by linarith)
  obtain ⟨q₁, a3, a4⟩ := exists_rat_btwn a2
  obtain ⟨q₂, b1, b2⟩ := exists_rat_btwn (show m < m + ε by linarith)
  obtain ⟨p₂, b3, b4⟩ := exists_rat_btwn b1
  refine ⟨p₁, q₁, p₂, q₂, a3, a4, b3, b4, ?_, ?_, ?_⟩
  · refine disjoint_left.2 fun r hr hS => (h4 r (by linarith [hr.1]) (by linarith [hr.2])).1 ⟨hS, ?_⟩
    exact ne_of_lt (hr.2.trans a4)
  · refine disjoint_left.2 fun r hr hS => (h4 r (by linarith [hr.1]) (by linarith [hr.2])).1 ⟨hS, ?_⟩
    exact ne_of_gt (b3.trans hr.1)
  · rintro ⟨r, hr, he⟩
    exact (h4 r (by linarith [hr.1]) (by linarith [hr.2])).2 he

/-- **The ray lands**, from the steps. -/
theorem landStep_of (hE : Frozen31_2) (h1 : ContactStep) (h2 : ChordStep) (h3 : BarrierStep) : LandStep := by
  intro k θ b z hk hb hz
  obtain ⟨d, hd⟩ := N43_1Fin.exists_dense hWin N43_1Fin.half_greenian.1.1
  have hdH : ∀ i, d i ∈ H := fun i => hd.1 ⟨i, rfl⟩
  -- all rational intervals
  have hch : ∀ᵐ h ∂b.law, ∀ p q : ℚ, (p : ℝ) < q → Disjoint (Ioo (p : ℝ) q) (b.changes : Set ℝ) →
      ∃ (β : ℝ → ℂ) (x : ℝ), x ∈ Ioo (p : ℝ) q ∧ Foot β x ∧ Stays β (Xr k θ b z h) (Lv k θ b z h) := by
    refine ae_all_iff.2 fun p => ae_all_iff.2 fun q => ?_
    by_cases hpq : (p : ℝ) < q ∧ Disjoint (Ioo (p : ℝ) q) (b.changes : Set ℝ)
    · obtain ⟨n, hn⟩ := h2 k θ b p q hk hb hpq.1 hpq.2
      have h4 : ∀ᵐ h ∂b.law, ∀ i, _ := ae_all_iff.2 fun i => h1 k θ n b z (d i) hk hb hz (hdH i)
      filter_upwards [hn d hd, h4] with h ⟨β, x, h5, h6, h7⟩ h8 _ _
      exact ⟨β, x, h5, h6, stays_of (fun i => N25_6Fin.ordConnected_alive) h7 h8⟩
    · exact ae_of_all _ fun h a b => absurd ⟨a, b⟩ hpq
  filter_upwards [hch, ae_escape (θ := θ) hE hk hb hz, ae_fine_half (θ := θ) hk hb hz] with h h4 h5 h6
  have hP : Path z (Xr k θ b z h) (Lv k θ b z h) := path_of_fine h6
  by_cases hlim : ∃ q, Tendsto (fun t => pt (Xr k θ b z h t)) (late (Lv k θ b z h)) (𝓝 q)
  · obtain ⟨q, hq⟩ := hlim
    have := neBot_late hP.ne hP.op
    exact ⟨q, cluster_frontier hP h5 ((clusters_iff hP.ne).2 (ClusterPt.of_le_nhds hq)), lands_iff.2 hq⟩
  exfalso
  push Not at hlim
  have key : ∀ (m : ℝ) (q : Sph), q ≠ realPt m → Clusters (Xr k θ b z h) (Lv k θ b z h) (realPt m) →
      ¬ Clusters (Xr k θ b z h) (Lv k θ b z h) q := by
    intro m q hqm hm hq
    obtain ⟨p₁, q₁, p₂, q₂, a1, a2, a3, a4, a5, a6, a7⟩ := exists_sides b.changes m hqm
    obtain ⟨β₁, x₁, c1, c2, c3⟩ := h4 p₁ q₁ a1 a5
    obtain ⟨β₂, x₂, d1, d2, d3⟩ := h4 p₂ q₂ a4 a6
    refine h3 _ _ hP.oc hP.op hP.ne hP.cont hP.maps (locArc_of_fine h6) h5 β₁ β₂ x₁ x₂ (by linarith [c1.2, d1.1]) c2 d2 c3 d3 m
      ⟨c1.2.trans a2, a3.trans d1.1⟩ q (cluster_frontier hP h5 hq) (fun h7 => a7 ?_) hm hq
    exact image_mono (Icc_subset_Icc c1.1.le d1.2.le) h7
  obtain ⟨p, q, hne, hp, hq⟩ := two_clusters hP.ne hP.op hlim
  rcases frontier_cases (cluster_frontier hP h5 hp) with rfl | ⟨m, rfl⟩
  · rcases frontier_cases (cluster_frontier hP h5 hq) with rfl | ⟨m, rfl⟩
    · exact hne rfl
    · exact key m _ hne hq hp
  · exact key m _ (Ne.symm hne) hp hq

end IGBlueprint.Lib.N43_2Fin
