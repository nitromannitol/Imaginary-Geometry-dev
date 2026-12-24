import IGBlueprint.Lib.N78_MliEnd
import IGBlueprint.Lib.N78_Mct
import IGBlueprint.Lib.N78_Thn
import IGBlueprint.Lib.N78_MstStp

/-!
# Node 78.1, limit step: the changed texts, their proofs and the assembly

TEXT CHANGE. In `LimitStep` and `AreaStep` of `N78_MctPts` the hypothesis `LogArea` (an expectation) is replaced by the almost
sure bound `ThinIn` on the area of small neighbourhoods of the finite trace. Both changed statements are proved
(`limitStep'`, `areaStep'`), and `cutStep_of''` gives `CutStep` from the three remaining parts.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N78_Mli

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib.N78_Mct

/-- `LimitStep` with an almost sure bound in place of `LogArea`. -/
def LimitStep' : Prop :=
  ∀ (m : ℂ → ℝ), Harmonic H m →
    ∀ (K : Type) [MeasurableSpace K] (L : HField → K) (S : K → Set Sph) (Y : HField → Curve) (ρ : ℕ → K × Curve → Curve),
      Measurable L → SetRec S → Measurable Y → (∀ n, Measurable (ρ n)) → Loc m L S →
      (∀ n k, n ≤ k → ∀ h, ρ n (L h, ρ k (L h, Y h)) = ρ n (L h, Y h)) →
      (∀ᵐ h ∂gffLaw hWin m, ∃ s : ℕ → ℝ, (∀ n, s n ∈ unitInterval ∧ ρ n (L h, Y h) = (Y h).part 0 (s n)) ∧
        ∃ u ∈ unitInterval, Tendsto s atTop (𝓝 u) ∧ (Y h).part 0 u = Y h) →
      (∀ᵐ h ∂gffLaw hWin m, N78_Mco.ThinIn (Y h).finiteTrace) →
      (∀ n, Loc m (fun h => (L h, ρ n (L h, Y h))) (fun k : K × Curve => S k.1 ∪ k.2.trace)) →
        Loc m (fun h => (L h, Y h)) (fun k : K × Curve => S k.1 ∪ k.2.trace)

/-- `AreaStep` with the almost sure bound. -/
def AreaStep' : Prop := ∀ p : PairParameters, p.good → ∀ j : Bool,
  ∀ᵐ h ∂(movingWord p j).field p.q, N78_Mco.ThinIn (graphPath p.q (movingWord p j) h).finiteTrace

/-- **The limit step.** -/
theorem limitStep' : LimitStep' := fun _ hm _ _ _ _ _ _ hL hS hY hρ hLoc hc hp hT hn =>
  lim_loc hm hS ⟨hL, hY, hρ, hc, hp⟩ hLoc hT hn

theorem thin_sub {A B : Set ℂ} (hA : N78_Mco.ThinIn A) (h : B ⊆ A) : N78_Mco.ThinIn B := fun K hK hKH => by
  obtain ⟨α, C, hα, h1⟩ := hA K hK hKH
  exact ⟨α, C, hα, fun ε hε => (measure_mono (show N78_Mco.nearSet K B ε ⊆ N78_Mco.nearSet K A ε from
    fun z hz => ⟨hz.1, hz.2.imp fun y hy => ⟨h hy.1, hy.2⟩⟩)).trans (h1 ε hε)⟩

/-- Every compact set of the half-plane is in one of the sets `KK n`. -/
theorem in_KK {K : Set ℂ} (hK : IsCompact K) (hKH : K ⊆ H) : ∃ n, K ⊆ KK n := by
  obtain ⟨M, hM⟩ := hK.isBounded.exists_norm_le
  obtain ⟨δ, hδ, h1⟩ : ∃ δ > 0, ∀ z ∈ K, δ ≤ z.im := by
    rcases K.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, one_pos, fun z hz => absurd hz (notMem_empty z)⟩
    · obtain ⟨z, hz, h2⟩ := hK.exists_isMinOn hne Complex.continuous_im.continuousOn
      exact ⟨z.im, hKH hz, fun w hw => h2 hw⟩
  obtain ⟨n, hn⟩ := exists_nat_ge (max M (1 / δ))
  refine ⟨n, fun z hz => ⟨?_, ?_⟩⟩
  · rw [mem_closedBall_zero_iff]; linarith [le_max_left M (1 / δ), hM z hz]
  · refine le_trans ?_ (h1 z hz)
    have h4 := (div_le_iff₀ hδ).1 ((le_max_right M (1 / δ)).trans hn)
    show 1 / (2 * ((n : ℝ) + 1)) ≤ δ
    rw [div_le_iff₀ (by positivity)]
    nlinarith

/-- **The area step**, from the thin trace. -/
theorem areaStep' : AreaStep' := fun p hp j => by
  have hG := N78_Msp.graphStep p hp j
  have hw := N78_Msp.moving_ordered p j
  set w := movingWord p j with hwd
  have h1 := N78_Thn.thinTraceStep p.q hp.1.1 hp.1.2 w hw (N78_Mst.moving_ready p hp j)
  have h5 : (paired p.q w).map Prod.fst = (w.field p.q).map (graphPath p.q w) := by
    rw [← N37_3.paired_snd hp.1.1 hw, Measure.map_map hG.1 measurable_snd]
    exact Measure.map_congr (hG.2.mono fun x h => h.symm)
  rw [h5] at h1
  filter_upwards [ae_all_iff.2 fun n => ae_of_ae_map hG.1.aemeasurable (h1 (KK n) (KK n).isCompact (KK_sub n))] with h h2 K hK hKH
  obtain ⟨n, hn⟩ := in_KK hK hKH
  obtain ⟨α, C, hα, h3⟩ := h2 n
  exact ⟨α, C, hα, fun ε hε => (measure_mono (show N78_Mco.nearSet K (graphPath p.q w h).finiteTrace ε ⊆ nearTrace (KK n) (graphPath p.q w h) ε from
    fun z hz => ⟨hn hz.1, hz.2⟩)).trans (h3 ε hε)⟩

variable {K : Type} [MeasurableSpace K] {m : ℂ → ℝ} {L : HField → K} {S : K → Set Sph} {X : HField → Curve} {C : Set Sph}

/-- **The stopped curve beside a local record.** -/
theorem cut_loc' (hSep : SepStep) (hLim : LimitStep') (hm : Harmonic H m) (hP : IsProbabilityMeasure (gffLaw hWin m)) (hLm : Measurable L)
    (hXm : Measurable X) (hS : SetRec S) (hC : IsClosed C) (hX0 : ∀ᵐ h ∂gffLaw hWin m, (X h).start = pt 0)
    (hStop : ∀ F, IsClosed F → Loc m (fun h => (X h).through F) Curve.trace) (hA : ∀ᵐ h ∂gffLaw hWin m, N78_Mco.ThinIn (X h).finiteTrace) (hL : Loc m L S) :
    Loc m (fun h => (L h, (X h).through (C ∪ S (L h)))) (fun k : K × Curve => S k.1 ∪ k.2.trace) := by
  have hD : SetRec fun k => C ∪ S k := (setRec_const hC).union hS
  have hY : Measurable fun h => (X h).through (C ∪ S (L h)) := stop_meas (D := fun k => C ∪ S k) hD hLm hXm
  refine hLim m hm K L S (fun h => (X h).through (C ∪ S (L h))) (fun n k => k.2.through (nb (C ∪ S k.1) n)) hLm hS hY
    (fun n => measurable_cut hD n) hL (fun n k hnk h => ?_) (ae_of_all _ fun h => ?_) (hA.mono fun h hT => thin_sub hT (preimage_mono (N78_Mct.trace_through _ _))) fun n => ?_
  · exact N77_3Fin.Sup.through_through (nb_anti _ hnk)
  · refine ⟨fun n => ((X h).through (C ∪ S (L h))).firstTime (nb (C ∪ S (L h)) n), fun n => ⟨N15_3G1Cut.firstTime_mem _ _, rfl⟩,
      ((X h).through (C ∪ S (L h))).firstTime (C ∪ S (L h)), N15_3G1Cut.firstTime_mem _ _, time_lim _ (hD.1 _), ?_⟩
    exact N77_3Fin.Sup.through_through subset_rfl
  · have e : (fun h => (L h, ((X h).through (C ∪ S (L h))).through (nb (C ∪ S (L h)) n))) =
        fun h => (L h, (X h).through (nb (C ∪ S (L h)) n)) :=
      funext fun h => by rw [N77_3Fin.Sup.through_through (subset_nb _ n)]
    show Loc m (fun h => (L h, ((X h).through (C ∪ S (L h))).through (nb (C ∪ S (L h)) n))) _
    rw [e]
    exact stage_loc hSep hm hP hLm hXm hS hC hX0 hStop hL n

/-- **`CutStep` from its five parts**, with the changed texts of the limit and of the area. The proof is the one of `N78_Mct.cutStep_of`. -/
theorem cutStep_of' (hSep : SepStep) (hLim : LimitStep') (hWall : WallStep) (hStop : StopStep) (hArea : AreaStep') : CutStep := by
  intro p hp j σ zm zh hzm hzh Cn hCn C hC
  set w := movingWord p j with hw
  have hP : IsProbabilityMeasure (gffLaw hWin (w.mean p.q)) := N15_8Fin.isProb_field p.q w
  have hm : Harmonic H (w.mean p.q) := N78_Msp.mean_harmonic p.q w
  obtain ⟨-, -, g₀, ⟨hg₀, K', hK', hKe, hGG⟩, -⟩ := hCn
  set K₀ := fun h : HField => (seedLine p.q w zm 0 h, Cn h, seedLine p.q w zh (turn p j σ) h) with hK₀
  have hXm : Measurable (graphPath p.q w) := (N78_Msp.graphStep p hp j).1
  have hX0 : ∀ᵐ h ∂gffLaw hWin (w.mean p.q), (graphPath p.q w h).start = pt 0 :=
    (N5_4.ae_graph_geom hp.1.1 (N78_Msp.moving_ordered p j)).mono fun _ h => h.1
  have hm1 : ∀ᵐ h ∂gffLaw hWin (w.mean p.q), seedCurve p.q w zm 0 h = rayCurve zm (seedLine p.q w zm 0 h) :=
    seed_curve hp.1 hzm (N78_Msp.seedLine_all hp.1 w hzm 0)
  have hm2 : ∀ᵐ h ∂gffLaw hWin (w.mean p.q), seedCurve p.q w zh (turn p j σ) h = rayCurve zh (seedLine p.q w zh (turn p j σ) h) :=
    seed_curve hp.1 hzh (N78_Msp.seedLine_all hp.1 w hzh (turn p j σ))
  -- the set of the lines through the measurable curves
  have hset : ∀ᵐ h ∂gffLaw hWin (w.mean p.q), tri zm zh (K' h) =
      (seedCurve p.q w zm 0 h).trace ∪ (Cn h).trace ∪ (seedCurve p.q w zh (turn p j σ) h).trace := by
    filter_upwards [hKe, hm1, hm2] with h h1 h2 h3
    rw [h1, h2, h3]; rfl
  have hfin : ∀ᵐ h ∂gffLaw hWin (w.mean p.q), pt ⁻¹' tri zm zh (K' h) = lineSet zm zh (K₀ h) :=
    hset.mono fun h h1 => by rw [h1]; rfl
  have hL : Loc (w.mean p.q) K' (tri zm zh) := by
    refine ⟨g₀, ?_, K', hK', EventuallyEq.rfl, hGG.1, hGG.2.1, fun φ => ?_⟩
    · filter_upwards [hg₀, hKe, hfin] with h h1 h2 h3
      show Harmonic (H \ pt ⁻¹' tri zm zh (K' h)) (g₀ (K' h))
      rw [h3, h2]; exact h1
    · filter_upwards [hGG.2.2 φ, hKe, hfin] with h h1 h2 h3
      refine h1.trans ?_
      show charGaussian _ (greenCov (H \ lineSet zm zh (K' h)) φ φ) = charGaussian _ (greenCov (H \ pt ⁻¹' tri zm zh (K' h)) φ φ)
      rw [h3, h2]
  obtain ⟨g, hg⟩ := cut_loc' hSep hLim hm hP hK' hXm (setRec_tri zm zh) hC hX0 (hStop p hp j) (hArea p hp j) hL
  set R' := fun h => (K' h, (graphPath p.q w h).through (C ∪ tri zm zh (K' h))) with hR'
  have hRm : Measurable R' := hK'.prodMk (stop_meas (D := fun k => C ∪ tri zm zh k) ((setRec_const hC).union (setRec_tri zm zh)) hK' hXm)
  have hwall := hWall _ hm _ R' _ g hRm (((setRec_tri zm zh).comp measurable_fst).union (setRec_trace.comp measurable_snd)) hg
  obtain ⟨hg1, R, hR, hRe, hG⟩ := hg
  have hrec : ∀ᵐ h ∂gffLaw hWin (w.mean p.q), R' h = (K₀ h, (graphPath p.q w h).through
      (C ∪ (seedCurve p.q w zm 0 h).trace ∪ (Cn h).trace ∪ (seedCurve p.q w zh (turn p j σ) h).trace)) := by
    filter_upwards [hKe, hset] with h h1 h2
    show (K' h, (graphPath p.q w h).through (C ∪ tri zm zh (K' h))) = _
    rw [h2, h1, ← union_assoc, ← union_assoc]
  have hT : ∀ᵐ h ∂gffLaw hWin (w.mean p.q), pt ⁻¹' (tri zm zh (R' h).1 ∪ (R' h).2.trace) =
      lineSet zm zh (R' h).1 ∪ (R' h).2.finiteTrace := by
    filter_upwards [hKe, hfin] with h h1 h2
    show pt ⁻¹' tri zm zh (K' h) ∪ _ = lineSet zm zh (K' h) ∪ _
    rw [h2, h1]; rfl
  refine ⟨g, ⟨?_, R, hR, hRe.trans hrec, hG.1, hG.2.1, fun φ => ?_⟩, ?_⟩
  · filter_upwards [hg1, hrec, hT] with h h1 h2 h3
    have h4 : Harmonic (H \ pt ⁻¹' (tri zm zh (R' h).1 ∪ (R' h).2.trace)) (g (R' h)) := h1
    rw [h3, h2] at h4
    exact h4
  · filter_upwards [hG.2.2 φ, hRe, hT] with h h1 h2 h3
    refine h1.trans ?_
    show charGaussian _ (greenCov (H \ pt ⁻¹' (tri zm zh (R h).1 ∪ (R h).2.trace)) φ φ) =
      charGaussian _ (greenCov (H \ (lineSet zm zh (R h).1 ∪ (R h).2.finiteTrace)) φ φ)
    rw [h2, h3]
  · filter_upwards [hwall, hrec, hT] with h h1 h2 h3 t ht
    have h4 := h1 t
    rw [h3, h2] at h4
    exact h4 ht

/-- **`CutStep` from the three parts which remain.** -/
theorem cutStep_of'' (hSep : SepStep) (hWall : WallStep) (hStop : StopStep) : CutStep :=
  cutStep_of' hSep limitStep' hWall hStop areaStep'

end IGBlueprint.Lib.N78_Mli
