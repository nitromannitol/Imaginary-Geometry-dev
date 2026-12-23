import IGBlueprint.Lib.N39_4FinRay
import IGBlueprint.Lib.N30_5FinMovGeo

/-!
# Node 39.4: paths and capacities

`geoStep : GeoStep`, `pathStep : PathStep`. A ray leaves every compact set before one of its exit times (`Tr.esc`), so a bounded
capacity makes it low. The path of a low ray is its past at the times of bounded capacity, in a new clock on `[0, ∞)`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal Real Classical

namespace IGBlueprint.Lib.N39_4Fin

open IGBlueprint IGBlueprint.Lib N22_1Fin N25_1Fin N28_2Fin
open IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N25_6Fin (Alive posAt)

variable {θ : ℝ} {U : Window} {z : ℂ} {m : ℂ → ℝ} {γ : Ray} {h : Fld U}

theorem Tr.esc (H : Tr θ U z γ h) {L : Set ℂ} (hL : IsCompact L) (hLU : L ⊆ points U) :
    ∃ (n : ℕ) (T : ℚ), (T : ℝ) < Ray.endTime (around U z) γ n ∧ ¬ fr U z γ T ⊆ L := by
  have h1 : IsCompact ((· + z) ⁻¹' L) := (Homeomorph.addRight z).isCompact_preimage.2 hL
  have h2 : (· + z) ⁻¹' L ⊆ ⋃ k, points (exhauster (around U z) k) := by
    rw [H.rg.ex.2]; exact fun w hw => N25_1Fin.mem_around.2 (hLU hw)
  obtain ⟨n, hn⟩ := h1.elim_directed_cover (fun k => points (exhauster (around U z) k))
    (fun k => (exhauster (around U z) k).isOpen) h2 (directed_of_isDirected_le (exhausts_mono H.rg.ex))
  set e := Ray.endTime (around U z) γ n with he
  have h3 : posAt (around U z) γ e ∉ points (exhauster (around U z) n) := by
    rw [(H.fine.walks.read (n := n) le_rfl).2]; exact (H.rg.cons n).1.1
  have h4 : ∀ᶠ s in 𝓝 e, posAt (around U z) γ s ∈ ((· + z) ⁻¹' L)ᶜ :=
    (H.fine.walks.continuousAt_pos ⟨n, le_rfl⟩).eventually_mem (h1.isClosed.isOpen_compl.mem_nhds fun h => h3 (hn h))
  obtain ⟨δ, hδ, h5⟩ := Metric.eventually_nhds_iff.1 h4
  obtain ⟨T, hT1, hT2⟩ := exists_rat_btwn (show e - δ < e by linarith)
  refine ⟨n, T, hT2, fun h6 => h5 (y := T) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith) (h6 ?_)⟩
  rw [H.fr_eq ⟨n, hT2.le⟩]
  exact mem_insert_of_mem _ ⟨_, mem_Iic.2 le_rfl, rfl⟩

/-- **A ray of bounded capacity is low.** -/
theorem geoStep : GeoStep := by
  intro Ω _ P U m θ h _ hm z γ hs
  have hl : HasLawOn P h (gffLaw U m) := by
    have := hs.2.1
    rwa [show (Background.proper U m).law = gffLaw U m from ite_eq_right hm.2.1] at this
  filter_upwards [ae_tr hm hl hs.2.2] with x H hL
  have hz : z ∈ points U := hs.2.2.1
  have hc := fun k => N30_5FinMov.geo_cont H.rg hz k
  have hmono : Monotone fun i => capacity U (Ray.geometry U z (γ x) i).finiteTrace := fun i j hij =>
    capacity_mono (hc j).1 (hc j).2.2.2 (N30_5FinMov.geo_mono H.rg hij)
  refine tendsto_atTop_atTop_of_monotone hmono fun M => ?_
  by_contra hcon
  push Not at hcon
  refine hL ⟨M, fun L hLU hL => ?_⟩
  obtain ⟨n, T, h1, h2⟩ := H.esc hL hLU
  refine ⟨_, (H.seen_iff hz).2 ⟨T, ⟨n, h1.le⟩, rfl⟩, ?_, h2⟩
  refine (capacity_mono (hc n).1 (hc n).2.2.2 ?_).trans (hcon n).le
  rw [N30_5FinMov.geo_eq H.rg]
  exact (H.mono (T := Ray.endTime (around U z) (γ x) n) ⟨n, le_rfl⟩ h1.le).2

/-- A clock on `(0, ∞)` for a set of times without a last time. -/
theorem exists_clock {S : Set ℝ} (hne : S.Nonempty) (hd : ∀ T ∈ S, ∀ s ≤ T, s ∈ S) (hm : ∀ T ∈ S, ∃ T' ∈ S, T < T') :
    ∃ φ : ℝ → ℝ, ContinuousOn φ (Ioi 0) ∧ MonotoneOn φ (Ioi 0) ∧ Tendsto φ (𝓝[>] 0) atBot ∧ (∀ s > 0, φ s ∈ S) ∧
      ∀ T ∈ S, ∃ s > 0, φ s = T := by
  by_cases hb : BddAbove S
  · have hS : ∀ T, T ∈ S ↔ T < sSup S := fun T => by
      constructor
      · intro hT
        obtain ⟨T', h1, h2⟩ := hm T hT
        exact h2.trans_le (le_csSup hb h1)
      · intro hT
        obtain ⟨T', h1, h2⟩ := exists_lt_of_lt_csSup hne hT
        exact hd T' h1 T h2.le
    refine ⟨fun s => sSup S - s⁻¹, continuousOn_const.sub (continuousOn_inv₀.mono fun s hs => (ne_of_gt hs)), ?_, ?_, ?_, ?_⟩
    · intro a ha b hb hab
      have := inv_anti₀ (mem_Ioi.1 ha) hab
      show sSup S - a⁻¹ ≤ sSup S - b⁻¹
      linarith
    · exact tendsto_const_nhds.add_atBot (tendsto_neg_atTop_atBot.comp tendsto_inv_nhdsGT_zero)
    · intro s hs
      exact (hS _).2 (by have := inv_pos.2 hs; linarith)
    · intro T hT
      have h1 := (hS T).1 hT
      exact ⟨(sSup S - T)⁻¹, inv_pos.2 (by linarith), by simp⟩
  · have hS : ∀ T, T ∈ S := fun T => by
      by_contra hT
      exact hb ⟨T, fun s hs => not_lt.1 fun h => hT (hd s hs T h.le)⟩
    exact ⟨Real.log, Real.continuousOn_log.mono fun s hs => ne_of_gt hs, Real.strictMonoOn_log.monotoneOn, Real.tendsto_log_nhdsGT_zero,
      fun s _ => hS _, fun T _ => ⟨Real.exp T, Real.exp_pos T, Real.log_exp T⟩⟩

/-- A path which leaves all compact sets comes near the boundary. -/
theorem exists_cluster (hb : Bornology.IsBounded (points U)) {b : ℝ≥0 → ℂ} (hc : Continuous b) (hr : range b ⊆ points U)
    (hL : ∀ L ⊆ points U, IsCompact L → ¬ range b ⊆ L) : ∃ w ∈ frontier (points U), MapClusterPt w atTop b := by
  by_contra hcon
  push Not at hcon
  have h1 : ∀ w ∈ frontier (points U), ∃ N : Set ℂ, IsOpen N ∧ w ∈ N ∧ ∀ᶠ s in atTop, b s ∉ N := fun w hw => by
    have h2 := hcon w hw
    rw [mapClusterPt_iff_frequently] at h2
    push Not at h2
    obtain ⟨N, h3, h4⟩ := h2
    obtain ⟨N', h5, h6, h7⟩ := _root_.mem_nhds_iff.1 h3
    exact ⟨N', h6, h7, h4.mono fun s h8 h9 => h8 (h5 h9)⟩
  choose! N h2 h3 h4 using h1
  have hcF : IsCompact (closure (points U)) := hb.isCompact_closure
  have hF : IsCompact (frontier (points U)) := hcF.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨t, h5, h6⟩ := hF.elim_nhds_subcover N fun w hw => (h2 w hw).mem_nhds (h3 w hw)
  have ho : IsOpen (⋃ w ∈ t, N w) := isOpen_biUnion fun w hw => h2 w (h5 w hw)
  have h7 : ∀ᶠ s in atTop, ∀ w ∈ t, b s ∉ N w := (Finset.eventually_all t).2 fun w hw => h4 w (h5 w hw)
  obtain ⟨s₀, h8⟩ := eventually_atTop.1 h7
  refine hL ((closure (points U) \ ⋃ w ∈ t, N w) ∪ b '' Icc 0 s₀) (union_subset ?_ ((image_subset_range _ _).trans hr))
    ((hcF.diff ho).union (isCompact_Icc.image hc)) ?_
  · rintro w ⟨h9, h10⟩
    by_contra h11
    exact h10 (h6 ⟨h9, fun h12 => h11 (interior_subset h12)⟩)
  · rintro _ ⟨s, rfl⟩
    rcases le_total s s₀ with h9 | h9
    · exact Or.inr ⟨s, ⟨zero_le, h9⟩, rfl⟩
    · refine Or.inl ⟨subset_closure (hr ⟨s, rfl⟩), fun h10 => ?_⟩
      obtain ⟨w, hw, h11⟩ := mem_iUnion₂.1 h10
      exact h8 s h9 w hw h11

/-- **The path of a low ray.** -/
theorem pathStep : PathStep := by
  intro θ U hb hU z hz
  filter_upwards [exists_tr θ hU hz] with h ⟨γ, H⟩ ⟨M, hM⟩
  set V := around U z with hV
  let S : Set ℝ := {T | T ∈ Alive V γ ∧ capacity U (fr U z γ T) ≤ M}
  have hd : ∀ T ∈ S, ∀ s ≤ T, s ∈ S := fun T hT s hs =>
    ⟨(H.mono hT.1 hs).1, (capacity_mono (H.cpt T).1 (H.sub hz hT.1) (H.mono hT.1 hs).2).trans hT.2⟩
  have hlow : ∀ L ⊆ points U, IsCompact L → ∃ T : ℚ, (T : ℝ) ∈ S ∧ ¬ fr U z γ T ⊆ L := fun L h1 h2 => by
    obtain ⟨K, h3, h4, h5⟩ := hM L h1 h2
    obtain ⟨T, hT, rfl⟩ := (H.seen_iff hz).1 h3
    exact ⟨T, ⟨hT, h4⟩, h5⟩
  have hne : S.Nonempty := by
    obtain ⟨T, hT, -⟩ := hlow ∅ (empty_subset _) isCompact_empty
    exact ⟨_, hT⟩
  have hm : ∀ T ∈ S, ∃ T' : ℚ, (T' : ℝ) ∈ S ∧ T < T' := fun T hT => by
    obtain ⟨T', h1, h2⟩ := hlow _ (H.sub hz hT.1) (H.cpt T).1
    exact ⟨T', h1, not_le.1 fun h3 => h2 (H.mono hT.1 h3).2⟩
  obtain ⟨φ, p1, p2, p3, p4, p5⟩ := exists_clock hne hd fun T hT => by
    obtain ⟨T', h1, h2⟩ := hm T hT
    exact ⟨T', h1, h2⟩
  let b : ℝ≥0 → ℂ := fun s => if s = 0 then z else posAt V γ (φ s) + z
  have b0 : b 0 = z := ite_eq_left rfl
  have bp : ∀ s : ℝ≥0, 0 < s → b s = posAt V γ (φ s) + z := fun s hs => ite_eq_right hs.ne'
  have hzero : Tendsto (posAt V γ) atBot (𝓝 0) := by
    refine (H.rg.adm 0).tendsto.congr' ?_
    filter_upwards [eventually_le_atBot (Ray.endTime V γ 0)] with s hs
    exact (H.fine.walks.read hs).2.symm
  have hbc : Continuous b := by
    refine continuous_iff_continuousAt.2 fun s => ?_
    rcases eq_or_ne s 0 with rfl | hs
    · rw [← continuousWithinAt_compl_self]
      show Tendsto b _ (𝓝 (b 0))
      rw [b0]
      have h1 : Tendsto (fun s : ℝ≥0 => (s : ℝ)) (𝓝[{0}ᶜ] 0) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨(NNReal.continuous_coe.tendsto 0).mono_left nhdsWithin_le_nhds, ?_⟩
        filter_upwards [self_mem_nhdsWithin] with s hs
        exact NNReal.coe_pos.2 (pos_iff_ne_zero.2 hs)
      have h2 : Tendsto (fun s : ℝ≥0 => posAt V γ (φ s) + z) (𝓝[{0}ᶜ] 0) (𝓝 (0 + z)) :=
        ((hzero.comp p3).comp h1).add_const z
      rw [zero_add] at h2
      refine h2.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact (bp s (pos_iff_ne_zero.2 hs)).symm
    · have hs' : 0 < s := pos_iff_ne_zero.2 hs
      have h1 : ContinuousAt φ s := p1.continuousAt (Ioi_mem_nhds (NNReal.coe_pos.2 hs'))
      have h2 : ContinuousAt (fun s : ℝ≥0 => posAt V γ (φ s) + z) s :=
        (ContinuousAt.comp (f := fun s : ℝ≥0 => φ s) (H.fine.walks.continuousAt_pos (p4 s (NNReal.coe_pos.2 hs')).1)
          (ContinuousAt.comp (f := fun s : ℝ≥0 => (s : ℝ)) h1 NNReal.continuous_coe.continuousAt)).add continuousAt_const
      refine h2.congr ?_
      filter_upwards [Ioi_mem_nhds hs'] with u hu
      exact (bp u hu).symm
  have hin : ∀ s : ℝ≥0, ∃ T : ℚ, (T : ℝ) ∈ S ∧ b '' Icc 0 s ⊆ fr U z γ T := fun s => by
    have h1 : ∃ T : ℚ, (T : ℝ) ∈ S ∧ (0 < s → φ s ≤ T) := by
      rcases eq_or_ne s 0 with rfl | hs
      · obtain ⟨T, hT, -⟩ := hlow ∅ (empty_subset _) isCompact_empty
        exact ⟨T, hT, fun h => absurd h (lt_irrefl _)⟩
      · obtain ⟨T, h1, h2⟩ := hm _ (p4 s (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hs)))
        exact ⟨T, h1, fun _ => h2.le⟩
    obtain ⟨T, hT, h2⟩ := h1
    refine ⟨T, hT, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    rcases eq_or_ne u 0 with rfl | hu0
    · rw [b0]; exact H.mem hT.1
    · have hu' : 0 < u := pos_iff_ne_zero.2 hu0
      rw [bp u hu', H.fr_eq hT.1]
      refine mem_insert_of_mem _ ⟨_, mem_Iic.2 ?_, rfl⟩
      exact (p2 (NNReal.coe_pos.2 hu') (NNReal.coe_pos.2 (hu'.trans_le hu.2)) (NNReal.coe_le_coe.2 hu.2)).trans (h2 (hu'.trans_le hu.2))
  have hbr : range b ⊆ points U := by
    rintro _ ⟨s, rfl⟩
    obtain ⟨T, h1, h2⟩ := hin s
    exact H.sub hz h1.1 (h2 ⟨s, ⟨zero_le, le_rfl⟩, rfl⟩)
  refine ⟨b, hbc, b0, hbr, exists_cluster hb hbc hbr fun L h1 h2 h3 => ?_, ⌈M⌉₊, fun s => ?_⟩
  · obtain ⟨T, h4, h5⟩ := hlow L h1 h2
    refine h5 ?_
    rw [H.fr_eq h4.1]
    rintro _ (rfl | ⟨u, hu, rfl⟩)
    · exact h3 ⟨0, b0⟩
    · obtain ⟨s, hs, h6⟩ := p5 u (hd _ h4 u hu)
      refine h3 ⟨⟨s, hs.le⟩, ?_⟩
      rw [bp ⟨s, hs.le⟩ (show (⟨0, le_rfl⟩ : ℝ≥0) < ⟨s, hs.le⟩ from hs)]
      show posAt V γ (φ s) + z = _
      rw [h6]
  · obtain ⟨T, h1, h2⟩ := hin s
    have h3 : capacity U (fr U z γ T) ≤ (⌈M⌉₊ : ℕ) := h1.2.trans (Nat.le_ceil M)
    exact ⟨(capacity_mono (H.cpt T).1 (H.sub hz h1.1) h2).trans h3, _, (H.seen_iff hz).2 ⟨T, h1.1, rfl⟩, h3, h2⟩

end IGBlueprint.Lib.N39_4Fin
