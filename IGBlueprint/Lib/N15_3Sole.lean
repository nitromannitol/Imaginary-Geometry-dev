import IGBlueprint.Lib.N15_3Access
import IGBlueprint.Lib.N15_3G1Cut
import IGBlueprint.Lib.N2_9Base

/-!
# Node 15.3: one access at the first visit, for a curve stopped at a real point

For a curve from `pt 0` that visits the real point `z = realPt x ≠ pt 0` and avoids `pole` up to
its first visit, the trace `T` of the curve stopped at `z` is `c.run '' [0, τ]`. It is a compact,
connected, locally connected set away from `pole`, and `T \ {z} = c.run '' [0, τ)` is connected.
So `N15_3Acc.soleAt_of` applies (`soleAt_through`). The one remaining hypothesis is that `z`
lies in the closure of the component of `half \ T` at `pole`.
-/

noncomputable section

open MeasureTheory Set Filter Topology Metric

namespace IGBlueprint.Lib.N15_3Acc

open IGBlueprint

/-- The trace of a curve stopped at a set is the run up to the first time. -/
theorem trace_through_eq (c : Curve) (A : Set Sph) :
    (c.through A).trace = c.run '' Icc 0 (c.firstTime A) := by
  refine (N15_3G1Cut.trace_through_subset c A).antisymm ?_
  obtain ⟨hT0, hT1⟩ := N15_3G1Cut.firstTime_mem c A
  rw [N37_3.through_eq, N15_3G1Cut.trace_ofRaw]
  rintro _ ⟨t, ⟨ht0, htτ⟩, rfl⟩
  rcases eq_or_lt_of_le hT0 with h0 | hpos
  · have ht : t = 0 := le_antisymm (h0 ▸ htτ) ht0
    refine ⟨0, ?_⟩
    show c.rep (projIcc 0 1 zero_le_one (c.firstTime A * 0)) = c.run t
    rw [ht, mul_zero, N17_2Window.run_eq]
  · refine ⟨⟨t / c.firstTime A, div_nonneg ht0 hpos.le, (div_le_one hpos).2 htτ⟩, ?_⟩
    show c.rep (projIcc 0 1 zero_le_one (c.firstTime A * (t / c.firstTime A))) = c.run t
    rw [mul_div_cancel₀ t hpos.ne', N17_2Window.run_eq]

/-- **One access at the first visit of a real point.** -/
theorem soleAt_through {c : Curve} {x : ℝ} (hx0 : x ≠ 0) (hs : c.start = pt 0)
    (hvis : ∃ t ∈ unitInterval, c.run t = realPt x)
    (hpole : ∀ t ∈ Icc 0 (c.firstTime {realPt x}), c.run t ≠ pole)
    (hcl : ∀ U, IsComp (half \ (c.through {realPt x}).trace) U → pole ∈ closure U →
      realPt x ∈ closure U) :
    SoleAt (c.through {realPt x}).trace (realPt x) := by
  set z := realPt x with hzdef
  set τ := c.firstTime {z} with hτdef
  obtain ⟨hτ0, hτ1⟩ := N15_3G1Cut.firstTime_mem c {z}
  have hrun : Continuous c.run := N17_2Window.continuous_run c
  have hT : (c.through {z}).trace = c.run '' Icc 0 τ := trace_through_eq c {z}
  -- the first visit is attained
  obtain ⟨t0, ht0, hzt0⟩ := hvis
  obtain ⟨u, hu, huz⟩ := N2_9.exists_first isClosed_singleton c
    ⟨⟨t0, ht0⟩, by rw [← N61_1.run_of_mem ht0]; exact hzt0⟩
  have hτz : c.run τ = z := by
    show c.run (c.firstTime {z}) = z
    rw [← hu, N61_1.run_of_mem u.2]
    exact huz
  have hbefore : ∀ t ∈ Ico 0 τ, c.run t ≠ z := fun t ht he => by
    have htI : t ∈ unitInterval := ⟨ht.1, ht.2.le.trans hτ1⟩
    refine N2_9.rep_not_mem_of_lt c {z} (u := ⟨t, htI⟩) ht.2 ?_
    rw [← N61_1.run_of_mem htI]
    exact he
  have h0z : c.run 0 ≠ z := fun h => by
    have h1 : pt 0 = pt (x : ℂ) := by rw [← hs]; exact h
    have := OnePoint.coe_injective h1
    exact hx0 (by exact_mod_cast this.symm)
  have hτpos : 0 < τ := lt_of_le_of_ne hτ0 fun h => h0z (by rw [h]; exact hτz)
  -- the hypotheses of `soleAt_of`
  have hTc : IsCompact (c.run '' Icc 0 τ) := isCompact_Icc.image hrun
  have hTconn : IsConnected (c.run '' Icc 0 τ) :=
    (isConnected_Icc hτ0).image _ hrun.continuousOn
  have hpT : pole ∉ c.run '' Icc 0 τ := by
    rintro ⟨t, ht, he⟩
    exact hpole t ht he
  have hTl : SphereRiemann.LocConn (c.run '' Icc 0 τ) := by
    have : LocallyPathConnectedSpace (Icc (0 : ℝ) τ) :=
      (convex_Icc (0 : ℝ) τ).locallyPathConnectedSpace
    have : CompactSpace (Icc (0 : ℝ) τ) := isCompact_iff_compactSpace.1 isCompact_Icc
    have hpv : ∀ s : Icc (0 : ℝ) τ, pt (value (c.run s)) = c.run s := fun s => by
      have hne := hpole s s.2
      induction h : c.run s using OnePoint.rec with
      | infty => exact absurd h hne
      | coe w => rfl
    have hg : Continuous fun s : Icc (0 : ℝ) τ => value (c.run s) := by
      rw [OnePoint.isOpenEmbedding_coe.isInducing.continuous_iff]
      have e : ((↑) : ℂ → OnePoint ℂ) ∘ (fun s : Icc (0 : ℝ) τ => value (c.run s)) =
          fun s : Icc (0 : ℝ) τ => c.run s := funext hpv
      rw [e]
      exact hrun.comp continuous_subtype_val
    have h := InteractingSLE.locallyConnectedSpace_range hg
    have h2 := HydroTrack.locConn_pt_image
      (@SphereRiemann.locConn_of_locallyConnectedSpace _ _ _ h)
    have e : pt '' range (fun s : Icc (0 : ℝ) τ => value (c.run s)) = c.run '' Icc 0 τ := by
      rw [← range_comp, image_eq_range]
      exact congrArg range (funext hpv)
    rwa [e] at h2
  obtain ⟨R, -, hR⟩ := far_of_nhds_pole (hTc.isClosed.isOpen_compl.mem_nhds hpT)
  have hRsub : c.run '' Icc 0 τ ⊆ pt '' closedBall 0 R := by
    intro q hq
    induction q using OnePoint.rec with
    | infty => exact absurd hq hpT
    | coe w =>
      refine ⟨w, ?_, rfl⟩
      rw [mem_closedBall, dist_zero_right]
      by_contra hlt
      exact hR w (not_le.1 hlt) hq
  have hxT : z ∈ c.run '' Icc 0 τ := ⟨τ, ⟨hτ0, le_rfl⟩, hτz⟩
  have hdiff : c.run '' Icc 0 τ \ {z} = c.run '' Ico 0 τ := by
    ext q
    constructor
    · rintro ⟨⟨t, ht, rfl⟩, hne⟩
      refine ⟨t, ⟨ht.1, lt_of_le_of_ne ht.2 fun h => hne ?_⟩, rfl⟩
      rw [h]
      exact hτz
    · rintro ⟨t, ht, rfl⟩
      exact ⟨⟨t, ⟨ht.1, ht.2.le⟩, rfl⟩, hbefore t ht⟩
  have hTx : IsConnected (c.run '' Icc 0 τ \ {z}) := by
    rw [hdiff]
    exact (isConnected_Ico hτpos).image _ hrun.continuousOn
  have hp0 : c.run 0 ∈ c.run '' Icc 0 τ \ {z} := ⟨⟨0, ⟨le_rfl, hτ0⟩, rfl⟩, h0z⟩
  have hp0h : c.run 0 ∉ half := by
    have h : c.run 0 = pt 0 := hs
    rw [h, N1_1.pt_mem_half_iff]
    simp
  rw [hT] at hcl ⊢
  exact soleAt_of hTc hTconn hTl hRsub hxT hTx hp0 hp0h hcl

end IGBlueprint.Lib.N15_3Acc
