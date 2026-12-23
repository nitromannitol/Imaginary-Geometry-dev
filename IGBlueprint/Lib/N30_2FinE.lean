import IGBlueprint.Lib.N28_4FinTrace
import IGBlueprint.Lib.N25_1FinPos
import IGBlueprint.Lib.N27_5FinHR
import IGBlueprint.Lib.N30_2FinDefs

/-!
# Node 30.2, step E: the observed set is compact and thin

`observed_thin`: the observed set of a schedule without complete requests is a finite union of seeds and of traces of the rays
up to live times. Each trace is a compact connected set in the window, it contains its seed and a second point, and it lies in
the range of the ray, whose dimension is at most `1 + κ/8 < 3/2` (`N28_4Fin.traceDimension`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace IGBlueprint.Lib.N30_2FinE

open IGBlueprint N22_1Fin N25_1Fin N30_2Fin

variable {p : Seed} {U : Window} {w : ℂ} {g : Ray} {c : RayCut}

/-- A cut at a live time sees the trace of a level up to this time, and the level goes at least so far. -/
theorem cut_seen (h : Rg p (around U w) g) (hc : c.valid (around U w) g) (hs : c ≠ .seed) (hf : c ≠ .full) :
    ∃ k t, t ≤ Ray.endTime (around U w) g k ∧ c.pointsSeen U w g = (· + w) '' (g k).trace t := by
  rcases c with _ | t | _
  · exact absurd rfl hs
  · exact ⟨_, t, Rg.clock_le hc, N30_2Cpl.front_finiteTrace (h.adm _).continuous_η (h.adm _).tendsto⟩
  · exact absurd rfl hf

/-- What a request without a complete ray sees is compact. -/
theorem seen_compact (h : Rg p (around U w) g) (hc : c.valid (around U w) g) (hf : c ≠ .full) :
    IsCompact (c.pointsSeen U w g) := by
  by_cases hs : c = .seed
  · subst hs; exact isCompact_singleton
  · obtain ⟨k, t, -, e⟩ := cut_seen h hc hs hf
    rw [e]
    exact (isCompact_trace' (h.adm k).continuous_η (h.adm k).tendsto t).image (continuous_id.add continuous_const)

/-- What a request without a complete ray sees has at most the dimension of the range of the ray. -/
theorem seen_dim (h : Rg p (around U w) g) (hc : c.valid (around U w) g) (hf : c ≠ .full) {d : ℝ≥0∞}
    (hd : dimH (Ray.rangeAt U w g) ≤ d) : dimH (c.pointsSeen U w g) ≤ d := by
  by_cases hs : c = .seed
  · subst hs; exact (dimH_singleton w).trans_le zero_le
  · obtain ⟨k, t, ht, e⟩ := cut_seen h hc hs hf
    refine (dimH_mono ?_).trans hd
    rw [e]
    refine Subset.trans ?_ (subset_iUnion _ k)
    rw [h.geometry_trace]
    exact image_mono (insert_subset_insert (image_mono (Iic_subset_Iic.2 ht)))

/-- A positive request sees a connected set with the seed and a second point. -/
theorem seen_connected (h : Rg p (around U w) g) (hc : c.valid (around U w) g) (hs : c ≠ .seed) (hf : c ≠ .full) :
    IsConnected (c.pointsSeen U w g) ∧ w ∈ c.pointsSeen U w g ∧ ∃ v ∈ c.pointsSeen U w g, v ≠ w := by
  obtain ⟨k, t, ht, e⟩ := cut_seen h hc hs hf
  have hA := h.adm k
  rw [e]
  refine ⟨(trace_isConnected hA.tendsto hA.continuous_η.continuousOn).image _
    (continuous_id.add continuous_const).continuousOn, ⟨0, mem_insert _ _, zero_add _⟩, ?_⟩
  obtain ⟨v, hv, h0⟩ := (N24_3Fin.hull_trace hA.2.1.1 ht).nontriv.exists_ne 0
  exact ⟨_, ⟨v, hv, rfl⟩, fun hh => h0 (add_eq_right.1 hh)⟩

/-- **Step E of node 30.2: the observed set is compact and thin.** -/
theorem observed_thin {n : ℕ} (d : Survey n) : ObservedThin d := by
  intro Ω _ P h γ hs
  obtain ⟨hp, hq, -, hf⟩ := hs
  have hrg : ∀ᵐ x ∂P, ∀ i, Rg d.p (around d.b.U (d.z i)) (γ x i) := ae_all_iff.2 fun i =>
    N27_5FinHR.ae_rg1 hp hf.1 (hf.2.2.2.1 i)
  filter_upwards [hrg, (N28_4Fin.traceDimension d.b d.p hp hq P d.z d.θ h γ hf).1] with x h1 h2 m s hc hn K
  have hz : ∀ i, d.z i ∈ points d.b.U := fun i => (hf.2.2.2.1 i).1
  have hK : IsCompact K := isCompact_iUnion fun i => seen_compact (h1 _) (hc i) (hn i)
  have hKU : K ⊆ points d.b.U := iUnion_subset fun i => seen_sub (h1 _) (hz _) (hc i)
  refine ⟨hK, hKU, ?_, ?_, fun i hi => seen_connected (h1 _) (hc i) hi (hn i)⟩
  · show points d.b.U ∩ closure K = K
    rw [hK.isClosed.closure_eq]
    exact inter_eq_self_of_subset_right hKU
  · refine lt_of_le_of_lt (b := ENNReal.ofReal (1 + d.p.q / 8)) ?_ ?_
    · show dimH (⋃ i, _) ≤ _
      rw [dimH_iUnion]
      exact iSup_le fun i => seen_dim (h1 _) (hc i) (hn i) (h2 _)
    · exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by linarith)

end IGBlueprint.Lib.N30_2FinE
