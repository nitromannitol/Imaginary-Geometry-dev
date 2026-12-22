import IGBlueprint.Lib.N18_1FinChrMean

/-!
# Node 18.1: the conditional mean at the end of the critical path

`exists_compact_mean_limit` is the theorem of the same name of `N4_5CompactMeanLimit`, whose proof uses
of `ordinary k` only that `k` is positive; it is repeated here under that hypothesis, since the
critical parameter exceeds four. With the convergence of the means (`MeanConv`) it gives the
conditional mean at the end of every test supported in a fixed ball off the path (`mean_ball`), and,
after cutting a test by a partition of unity (`exists_ball_split`), of every test supported in a
finite union of balls off the path (`mean_union`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace IGBlueprint.Lib.N18_1Fin

open IGBlueprint IGBlueprint.Lib.N4_5L IGBlueprint.Lib.N4_5ZP IGBlueprint.Lib.N4_5MeanAtTime
open IGBlueprint.Lib.N4_5ClosingMean IGBlueprint.Lib.N4_5CompactMeanLimit
open IGBlueprint.Lib.N4_5MeanObserve IGBlueprint.Lib.N4_5ZR
open IGBlueprint.Lib.N4_5K (offTr gCF)

local notation "QH" => QuantumZipper.H

/-! ### Cutting a test into balls -/

open scoped Manifold ContDiff in
/-- A test on a finite union of balls is a sum of tests, each on a smaller closed ball inside one of
the balls. The cut does not depend on a path. -/
theorem exists_ball_split (Φ : HTest) {s : Finset (ℚ × ℚ × ℚ)} (hs : tsupport Φ ⊆ ob s) :
    ∃ (ι : Type) (_ : Fintype ι) (φ : ι → HTest) (c : ι → ℂ) (r : ι → ℝ),
      (∀ z, ∑ i, φ i z = Φ z) ∧ ∀ i, 0 < r i ∧ tsupport (φ i) ⊆ Metric.closedBall (c i) (r i) ∧
        Metric.closedBall (c i) (r i) ⊆ ob s := by
  classical
  let ι := {q // q ∈ s.filter fun q => 0 < (q.2.2 : ℝ)}
  let _ : Fintype ι := FinsetCoe.fintype _
  obtain ⟨p, hp⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, ℂ) (isClosed_tsupport Φ)
    (fun q : ι => Metric.ball (ctr q.1) (q.1.2.2 : ℝ)) (fun _ => Metric.isOpen_ball) (by
      intro z hz
      obtain ⟨q, hq, hzq⟩ := mem_iUnion₂.1 (hs hz)
      exact mem_iUnion.2 ⟨⟨q, Finset.mem_filter.2
        ⟨hq, dist_nonneg.trans_lt (Metric.mem_ball.1 hzq)⟩⟩, hzq⟩)
  have hsm : ∀ q, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (p q : ℂ → ℝ) := fun q =>
    contMDiff_iff_contDiff.1 (p q).contMDiff
  have hsub : ∀ q, tsupport (fun z => p q z * Φ z) ⊆ tsupport Φ := fun q =>
    tsupport_mul_subset_right (f := fun z => p q z) (g := Φ)
  let φ : ι → HTest := fun q => ⟨fun z => p q z * Φ z, (hsm q).mul Φ.contDiff,
    Φ.hasCompactSupport.mul_left, (hsub q).trans Φ.tsupport_subset⟩
  have hball (q : ι) : tsupport (φ q) ⊆ Metric.ball (ctr q.1) (q.1.2.2 : ℝ) :=
    (tsupport_mul_subset_left (f := fun z => p q z) (g := Φ)).trans (hp q)
  have hr (q : ι) : ∃ r : ℝ, r ∈ Ioo 0 (q.1.2.2 : ℝ) ∧
      tsupport (φ q) ⊆ Metric.ball (ctr q.1) r :=
    exists_pos_lt_subset_ball (Finset.mem_filter.1 q.2).2 (isClosed_tsupport _) (hball q)
  choose r hr hr' using hr
  refine ⟨ι, inferInstance, φ, fun q => ctr q.1, r, fun z => ?_, fun q => ⟨(hr q).1,
    (hr' q).trans Metric.ball_subset_closedBall, (Metric.closedBall_subset_ball (hr q).2).trans
      fun z hz => mem_iUnion₂.2 ⟨q.1, (Finset.mem_filter.1 q.2).1, hz⟩⟩⟩
  show ∑ q, p q z * Φ z = Φ z
  rw [← Finset.sum_mul]
  by_cases hz : z ∈ tsupport Φ
  · rw [show ∑ q, p q z = 1 by rw [← p.sum_eq_one hz, finsum_eq_sum_of_fintype], one_mul]
  · rw [image_eq_zero_of_notMem_tsupport hz, mul_zero]

/-! ### The conditional mean in balls off the path -/

section Coupling

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {w : Word} {P : Measure Ω}
  {F : Filtration ℝ≥0 mΩ} {X : Ω → Stage} {B : ℝ≥0 → Ω → ℝ} {h : Ω → HField}

/-- For a connected compact set avoiding the completed trace, the conditional mean at the end
is obtained along the swallowing announcement when it closes early, and along the lifetime
announcement otherwise. The assertion is on the trace-avoidance event for the compact set. -/
theorem exists_compact_mean_limit {k : ℝ} (hk : 0 < k) (hw : w.ready)
    (hC : SignedCoupling k w P F X B h)
    (hfg : ∀ᵐ ω ∂P, (X ω).toDrive.frozen w ∧ (X ω).generated) (r : RecordedDrive w X)
    {S : ℕ → Ω → ℝ≥0∞} (hS : ∀ n, IsStoppingTime (driveInfo P w X r) (S n))
    (hmono : ∀ n, S n ≤ S (n + 1)) (hSl : ∀ n, ∀ᵐ ω ∂P, S n ω < (X ω).life)
    (hSt : ∀ᵐ ω ∂P, Tendsto (fun n => S n ω) atTop (𝓝 (X ω).life))
    (Φ : HTest) {K : Set ℂ} (hK : IsCompact K) (hKp : IsPreconnected K) (hKH : K ⊆ QH)
    {z₀ : ℂ} (hz₀ : z₀ ∈ K) (hΦ : tsupport Φ ⊆ K) :
    ∃ τ : ℕ → Ω → ℝ≥0∞, (∀ j, IsStoppingTime (driveInfo P w X r) (τ j)) ∧
      (∀ᵐ ω ∂P, (∀ j, τ j ω < closing (X ω) z₀) ∧
        Tendsto (fun j => τ j ω) atTop (𝓝 (closing (X ω) z₀))) ∧
      ∀ᵐ ω ∂P, K ⊆ H \ (X ω).path.finiteTrace →
        Tendsto (fun n => pairAtTime k w Φ (X ω,
          (if closing (X ω) z₀ < (X ω).life then τ n ω else S n ω).toNNReal)) atTop
          (𝓝 (P[fun ω => h ω Φ | ⨆ n, (hS n).measurableSpace] ω)) := by
  have : IsProbabilityMeasure P := hC.1
  obtain ⟨τ, hτ, hτm, σ, hσ, hle, hlim, hσae⟩ :=
    exists_close_stop hC hfg r hS hmono hSl hSt (hKH hz₀)
  have hσm := fun m => hσ.min (hS m)
  have hσml : ∀ m, ∀ᵐ ω ∂P, min (σ ω) (S m ω) < (X ω).life := fun m => by
    filter_upwards [hSl m] with ω hm using (min_le_right _ _).trans_lt hm
  have hσS : ∀ m, (fun ω => min (σ ω) (S m ω)) ≤ S m := fun m ω => min_le_right _ _
  choose A hAm hAe using fun m => exists_avoid_event hC r (hσm m) (hσml m) hK hKH
  let E : ℕ → Set Ω := fun m => {ω | σ ω < S m ω} ∩ A m
  have hE : ∀ m, MeasurableSet[(hσm m).measurableSpace] (E m) := fun m => by
    refine MeasurableSet.inter ?_ (hAm m)
    have h0 : MeasurableSet[hσ.measurableSpace ⊓ (hS m).measurableSpace] {ω | S m ω ≤ σ ω} :=
      MeasurableSpace.measurableSet_inf.2 ⟨(hS m).measurableSet_stopping_time_le hσ,
        (hS m).measurableSet_le_stopping_time hσ⟩
    have h1 : MeasurableSet[(hσm m).measurableSpace] {ω | S m ω ≤ σ ω} := by
      rw [IsStoppingTime.measurableSpace_min hσ (hS m)]
      exact h0
    have e : {ω | σ ω < S m ω} = {ω | S m ω ≤ σ ω}ᶜ := by
      ext ω; simp only [mem_ofPred_eq, mem_compl_iff, not_le]
    rw [e]
    exact h1.compl
  have hW0 : ∀ᵐ ω ∂P, (X ω).W 0 = 0 := hC.2.1.1.2.2.2.2.mono fun _ h => h.1
  have htr := N2_1.ae_reciprocal_transports (X := Stage.toDrive ∘ X) (F := F) (B := B) ⟨hC.1, hC.2.1.1⟩
  have hgeo : ∀ m n, m ≤ n → ∀ᵐ ω ∂P, ω ∈ E m → ∃ C : Set ℂ, IsOpen C ∧
      C ⊆ offAt (X ω) (S n ω) ∧ closure C ∩ offAt (X ω) (min (σ ω) (S m ω)) ⊆ C ∧
      tsupport Φ ⊆ C := fun m n _ => by
    filter_upwards [hAe m, hσae, hfg, hW0, hSl m, hSl n] with ω hA hσω hf h0 hlm hln hω
    obtain ⟨hσS', hωA⟩ := hω
    have emin : min (σ ω) (S m ω) = σ ω := min_eq_left hσS'.le
    have hσl : σ ω < (X ω).life := hσS'.trans hlm
    have hdis : Disjoint K (H ∩ (X ω).track (min (σ ω) (S m ω)).toNNReal) := hA.1 hωA
    rw [emin] at hdis
    have hKs : K ⊆ offAt (X ω) (σ ω) := fun z hz =>
      ⟨hKH hz, fun h' => Set.disjoint_left.1 hdis hz h'⟩
    have hsw : σ ω = QuantumZipper.swallowTime (fun s : ℝ => (X ω).W s.toNNReal) z₀ := by
      rcases min_choice (X ω).life (QuantumZipper.swallowTime (fun s : ℝ => (X ω).W s.toNNReal) z₀) with e | e
      · rw [hσω.1, e] at hσl; exact absurd hσl (lt_irrefl _)
      · rw [hσω.1, e]
    have hzK : z₀ ∈ QuantumZipper.fwdHull (fun s : ℝ => (X ω).W s.toNNReal) ((σ ω).toNNReal : ℝ) := by
      refine ⟨hKH hz₀, ?_⟩
      rw [ENNReal.ofReal_coe_nnreal, ENNReal.coe_toNNReal (ne_top_of_lt hσl), ← hsw]
    obtain ⟨C, hCo, hCs, hCc, hKC⟩ := geo_comp hf.2 hf.1.1 h0 hσl hln hKp hKs hz₀ hzK
    exact ⟨C, hCo, hCs, by rw [emin]; exact hCc, hΦ.trans hKC⟩
  have hend : ∀ m, ∀ᵐ ω ∂P, ω ∈ E m → P[fun ω => h ω Φ | ⨆ n, (hS n).measurableSpace] ω =
      P[fun ω => h ω Φ | (hS m).measurableSpace] ω := fun m =>
    N4_5T.condExp_end_frozen hC hk hw.1 r hS hmono hSl Φ m
      ((hσm m).measurableSpace_mono (hS m) (hσS m) _ (hE m)) fun n hn => by
        filter_upwards [hgeo m n hn, hSl m] with ω hg hl hω
        obtain ⟨C, hCo, hCs, hCc, hΦ⟩ := hg hω
        refine ⟨C, hCo, hCs, fun z hz => hCc ⟨hz.1, N4_5ZO.offAt_anti (min_le_right _ _)
          (ne_top_of_lt hl) hz.2⟩, hΦ⟩
  have hfr : ∀ m, ∀ᵐ ω ∂P, ω ∈ E m → P[fun ω => h ω Φ | (hS m).measurableSpace] ω =
      P[fun ω => h ω Φ | (hσm m).measurableSpace] ω := fun m => by
    obtain ⟨M, hM, hc⟩ := N4_5T.master_green hC hk hw.1 r (hσm m) (hσml m)
    obtain ⟨M', hM', hc'⟩ := N4_5T.master_green hC hk hw.1 r (hS m) (hSl m)
    have h1 := N4_5T.freeze_stop hC r (hσm m) (hS m) (hσS m) (hσml m) (hSl m)
      hM hM' hc hc' Φ (hE m) (hgeo m m le_rfl)
    filter_upwards [h1, N4_5T.condExp_master hC (hσm m) (hσml m) hM hc Φ,
      N4_5T.condExp_master hC (hS m) (hSl m) hM' hc' Φ] with ω a b c hω
    rw [b, c, a hω]
  have hτS (m j : ℕ) := (hτ j).min (hS m)
  have hτSm (m j : ℕ) : (fun ω => min (τ j ω) (S m ω)) ≤ fun ω => min (τ (j + 1) ω) (S m ω) :=
    fun ω => min_le_min_right _ (hτm j ω)
  have hτSl : ∀ m j, ∀ᵐ ω ∂P, min (τ j ω) (S m ω) < (X ω).life := fun m j => by
    filter_upwards [hSl m] with ω hm using (min_le_right _ _).trans_lt hm
  have hτlim : ∀ m, ∀ᵐ ω ∂P, Tendsto
      (fun j => P[fun ω => h ω Φ | (hτS m j).measurableSpace] ω) atTop
      (𝓝 (P[fun ω => h ω Φ | (hσm m).measurableSpace] ω)) := fun m => by
    have hce := N4_5ZO.condExp_iSup_stop hC hk hw.1 (hfg.mono fun _ h => h.2) r
      (hτS m) (hτSm m) (hσm m) (fun j ω => min_le_min_right _ (hle j ω)) (hσml m)
      (Eventually.of_forall fun ω => (hlim ω).min tendsto_const_nhds) Φ
    have hL := tendsto_ae_condExp (μ := P) (ℱ := stopFilt (hτS m) (hτSm m)) (fun ω => h ω Φ)
    filter_upwards [hce, hL] with ω he hL
    exact he ▸ hL
  have hτmeans (m j : ℕ) := N4_5ZN.condExp_stop hC hk hw.1 r (hτS m j) (hτSl m j) Φ
  have hSmeans (j : ℕ) := N4_5ZN.condExp_stop hC hk hw.1 r (hS j) (hSl j) Φ
  have hSlim := tendsto_ae_condExp (μ := P) (ℱ := stopFilt hS hmono) (fun ω => h ω Φ)
  refine ⟨τ, hτ, ?_, ?_⟩
  · filter_upwards [hσae] with ω hω
    exact ⟨by simpa only [closing, ← hω.1] using hω.2, by simpa only [closing, ← hω.1] using hlim ω⟩
  filter_upwards [hσae, hSt, hfg, htr, ae_all_iff.2 hSl, ae_all_iff.2 hAe,
    ae_all_iff.2 hend, ae_all_iff.2 hfr, ae_all_iff.2 hτlim,
    ae_all_iff.2 fun m => ae_all_iff.2 (hτmeans m), ae_all_iff.2 hSmeans, hSlim]
    with ω hσw hStw hf htr hSlw hAw hendw hfrw hlimw hτw hSw hSlimit hKT
  have hσeq : σ ω = closing (X ω) z₀ := hσw.1
  by_cases hcl : closing (X ω) z₀ < (X ω).life
  · have hσl : σ ω < (X ω).life := hσeq.symm ▸ hcl
    obtain ⟨m, hm⟩ := (hStw.eventually (Ioi_mem_nhds hσl)).exists
    have hem : min (σ ω) (S m ω) = σ ω := min_eq_left hm.le
    have hEm : ω ∈ E m := by
      refine ⟨hm, (hAw m).2 ?_⟩
      change Disjoint K (H ∩ (X ω).track (min (σ ω) (S m ω)).toNNReal)
      rw [hem]
      exact Set.disjoint_left.2 fun z hz h' => (subset_offAt hf.2 hKT (σ ω) hz).2 h'
    have he := (hendw m hEm).trans (hfrw m hEm)
    have hlim' := hlimw m
    rw [← he] at hlim'
    refine hlim'.congr fun n => ?_
    have ht : τ n ω < closing (X ω) z₀ := hσeq ▸ hσw.2 n
    have htn : ((τ n ω).toNNReal : ℝ≥0∞) < closing (X ω) z₀ := by
      rwa [ENNReal.coe_toNNReal (ne_top_of_lt ht)]
    have hmin : min (τ n ω) (S m ω) = τ n ω := min_eq_left ((hσw.2 n).trans hm).le
    have hd := (disjoint_hull hf.2 hKp hKT hz₀ htn).mono_left hΦ
    have hd' : Disjoint (tsupport Φ) (QuantumZipper.fwdHull (fun s : ℝ => (X ω).W s.toNNReal)
        ((min (τ n ω) (S m ω)).toNNReal : ℝ)) := by rw [hmin]; exact hd
    have hc : P[fun ω => h ω Φ | (hτS m n).measurableSpace] ω =
        ∫ z, N4_5W.stageMean k w (X ω) (min (τ n ω) (S m ω)).toNNReal z * Φ z := hτw m n hd'
    rw [ite_eq_left hcl, pairAtTime_eq hf.1 htr.2 (htn.trans_le (min_le_left _ _)) Φ hd]
    rw [hmin] at hc
    exact hc
  · have hceq : closing (X ω) z₀ = (X ω).life :=
      le_antisymm (min_le_left _ _) (not_lt.1 hcl)
    refine hSlimit.congr fun n => ?_
    have ht : ((S n ω).toNNReal : ℝ≥0∞) < (X ω).life := by
      rw [ENNReal.coe_toNNReal (ne_top_of_lt (hSlw n))]
      exact hSlw n
    have hd := (disjoint_hull hf.2 hKp hKT hz₀ (hceq.symm ▸ ht)).mono_left hΦ
    rw [ite_eq_right hcl, pairAtTime_eq hf.1 htr.2 ht Φ hd]
    exact hSw n hd

/-- **The conditional mean at the end of a test on a fixed ball off the path.** -/
theorem mean_ball {k : ℝ} (hk : 0 < k) (hw : w.ready)
    (hC : SignedCoupling k w P F X B h) (hf : ∀ᵐ ω ∂P, Fine w (X ω))
    (hM : ∀ᵐ ω ∂P, MeanConv k w (X ω)) (r : RecordedDrive w X)
    {S : ℕ → Ω → ℝ≥0∞} (hS : ∀ n, IsStoppingTime (driveInfo P w X r) (S n))
    (hmono : ∀ n, S n ≤ S (n + 1)) (hSl : ∀ n, ∀ᵐ ω ∂P, S n ω < (X ω).life)
    (hSt : ∀ᵐ ω ∂P, Tendsto (fun n => S n ω) atTop (𝓝 (X ω).life))
    (Φ : HTest) {z₀ : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hK : Metric.closedBall z₀ ρ ⊆ QH)
    (hΦ : tsupport Φ ⊆ Metric.closedBall z₀ ρ) :
    ∀ᵐ ω ∂P, Metric.closedBall z₀ ρ ⊆ offTr (X ω).path →
      P[fun ω => h ω Φ | ⨆ n, (hS n).measurableSpace] ω =
        ∫ z, meanObs k w (z, X ω) * Φ z := by
  have hKc : IsCompact (Metric.closedBall z₀ ρ) := isCompact_closedBall _ _
  have hKp : IsPreconnected (Metric.closedBall z₀ ρ) := (convex_closedBall _ _).isPreconnected
  have hz₀ : z₀ ∈ Metric.closedBall z₀ ρ := Metric.mem_closedBall_self hρ.le
  obtain ⟨τ, -, hτ, hlim⟩ := exists_compact_mean_limit hk hw hC
    (hf.mono fun ω h => ⟨h.frozen, h.gen⟩) r hS hmono hSl hSt Φ hKc hKp hK hz₀ hΦ
  filter_upwards [hf, hM, hτ, hlim, ae_all_iff.2 hSl, hSt] with ω hf hM hτ hlim hSl hSt hKT
  let u : ℕ → ℝ≥0∞ := fun n => if closing (X ω) z₀ < (X ω).life then τ n ω else S n ω
  have hu : (∀ n, u n < closing (X ω) z₀) ∧ Tendsto u atTop (𝓝 (closing (X ω) z₀)) := by
    by_cases hc : closing (X ω) z₀ < (X ω).life
    · simp only [u, hc, ite_true]
      exact hτ
    · have he : closing (X ω) z₀ = (X ω).life := le_antisymm (min_le_left _ _) (not_lt.1 hc)
      simp only [u, hc, ite_false]
      rw [he]
      exact ⟨hSl, hSt⟩
  have hcoe (n : ℕ) : ((u n).toNNReal : ℝ≥0∞) = u n := ENNReal.coe_toNNReal (ne_top_of_lt (hu.1 n))
  have hut : Tendsto (fun n => (u n).toNNReal) atTop (toClose (X ω) z₀) := by
    refine tendsto_comap_iff.2 (tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩)
    · simpa only [Function.comp_def, hcoe] using hu.2
    · show ((u n).toNNReal : ℝ≥0∞) < _
      rw [hcoe]
      exact hu.1 n
  refine tendsto_nhds_unique (hlim hKT) (((hM.pair hf hKc hKp hKT hz₀ Φ hΦ).comp hut).congr
    fun n => ?_)
  have hn : ((u n).toNNReal : ℝ≥0∞) < closing (X ω) z₀ := by rw [hcoe]; exact hu.1 n
  exact (pairAtTime_eq hf.frozen hf.trans (hn.trans_le (min_le_left _ _)) Φ
    ((disjoint_hull hf.gen hKp hKT hz₀ hn).mono_left hΦ)).symm

/-- **The conditional mean at the end of a test on a finite union of balls off the path.** -/
theorem mean_union {k : ℝ} (hk : 0 < k) (hw : w.ready)
    (hC : SignedCoupling k w P F X B h) (hf : ∀ᵐ ω ∂P, Fine w (X ω))
    (hM : ∀ᵐ ω ∂P, MeanConv k w (X ω)) (r : RecordedDrive w X)
    {S : ℕ → Ω → ℝ≥0∞} (hS : ∀ n, IsStoppingTime (driveInfo P w X r) (S n))
    (hmono : ∀ n, S n ≤ S (n + 1)) (hSl : ∀ n, ∀ᵐ ω ∂P, S n ω < (X ω).life)
    (hSt : ∀ᵐ ω ∂P, Tendsto (fun n => S n ω) atTop (𝓝 (X ω).life))
    (Φ : HTest) {s : Finset (ℚ × ℚ × ℚ)} (hs : tsupport Φ ⊆ ob s) :
    ∀ᵐ ω ∂P, ob s ⊆ offTr (X ω).path →
      P[fun ω => h ω Φ | ⨆ n, (hS n).measurableSpace] ω =
        ∫ z, meanObs k w (z, X ω) * Φ z := by
  classical
  by_cases hsH : ob s ⊆ QH
  swap
  · exact ae_of_all _ fun ω hω => absurd (hω.trans (offTr_sub_H _)) hsH
  obtain ⟨ι, _, φ, c, ρ, hsum, hφ⟩ := exists_ball_split Φ hs
  have he : Φ = ∑ i, φ i := by
    ext z
    rw [← hsum z]
    have ev : ∀ d : Finset ι, (∑ i ∈ d, φ i) z = ∑ i ∈ d, φ i z := fun d => by
      refine Finset.induction_on d (by simp) fun i e hi ih => ?_
      simp [Finset.sum_insert hi, ih]
    exact (ev _).symm
  have hall : ∀ᵐ ω ∂P, ∀ i, Metric.closedBall (c i) (ρ i) ⊆ offTr (X ω).path →
      P[fun ω => h ω (φ i) | ⨆ n, (hS n).measurableSpace] ω =
        ∫ z, meanObs k w (z, X ω) * φ i z :=
    ae_all_iff.2 fun i => mean_ball hk hw hC hf hM r hS hmono hSl hSt (φ i) (hφ i).1
      ((hφ i).2.2.trans hsH) (hφ i).2.1
  have hadd : P[fun ω => h ω Φ | ⨆ n, (hS n).measurableSpace] =ᵐ[P]
      ∑ i, P[fun ω => h ω (φ i) | ⨆ n, (hS n).measurableSpace] := by
    have e : (fun ω => h ω Φ) = ∑ i, fun ω => h ω (φ i) := by
      funext ω
      rw [he]
      simp only [map_sum, Finset.sum_apply]
    rw [e]
    exact condExp_finsetSum (fun i _ => N4_5T.integrable_eval hC (φ i)) _
  filter_upwards [hall, hadd, hf, hM] with ω hall hadd hf hM hω
  rw [hadd, Finset.sum_apply, Finset.sum_congr rfl fun i _ => hall i ((hφ i).2.2.trans hω),
    ← integral_finsetSum _ fun i _ => ?_]
  · refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    show ∑ i, meanObs k w (z, X ω) * φ i z = meanObs k w (z, X ω) * Φ z
    rw [← Finset.mul_sum, hsum]
  · exact N4_5ZM.integrable_mul_of_cont (φ i) ((hM.continuousOn hf).mono
      ((hφ i).2.1.trans ((hφ i).2.2.trans hω)))

end Coupling

end IGBlueprint.Lib.N18_1Fin
