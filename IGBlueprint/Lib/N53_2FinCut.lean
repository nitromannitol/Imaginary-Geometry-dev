import IGBlueprint.Lib.N53_2FinChd
import IGBlueprint.Lib.N53_2FinOri
import IGBlueprint.Lib.N48_6FinCov

/-!
# Node 53.2: all facts on a cut of the chord

`CCut A W`: the cut `A` with the driver `W` at its capacity. `ccut_of`: a beginning of the chord. `ccut_ae`: for almost every signed field, at all times.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N53_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N48_2Fin (Cut vp Fc vp_track vp_edge)
open IGBlueprint.Lib.N29_4Fin (Bv)
open IGBlueprint.Lib.N50_2Fin (Fits)
open IGBlueprint (criticalStage)
open IGBlueprint.Lib.N48_4Fin (Chd)

/-- The facts on a cut `A` of a chord with the driver `W`. -/
structure CCut (A : Curve) (W : ℝ) : Prop where
  cut : Cut A
  lt : A.endImage .left < A.endImage .right
  drv : W ∈ Icc (A.endImage .left) (A.endImage .right)
  tip : A.hydroChart (realPt W) = A.finish
  pos : ∀ s, 0 < A.halfCut.extent s 1
  chart : ∀ z : ℂ, 0 ≤ z.im → A.hydroChart (pt z) = pt (Fc A z)
  edge : ∀ s, Fc A (A.endImage s) = ((s.sign * A.halfCut.extent s 1 : ℝ) : ℂ)
  ray : ∀ (s : Side) (x : ℝ), 0 < s.sign * x → (realPt x ∈ A.trace ↔ s.sign * x ≤ A.halfCut.extent s 1)
  ne : ∀ y : ℝ, Fc A y ≠ 0
  mid : ∀ y ∈ Icc (A.endImage .left) (A.endImage .right), pt (Fc A y) ∈ A.trace
  near : ∀ (s : Side) (ρ : ℝ), 0 < ρ → ∃ δ > 0, ∀ x : ℝ, A.halfCut.extent s 1 < s.sign * x → s.sign * x < A.halfCut.extent s 1 + δ →
    ∃ y : ℝ, |y - A.endImage s| < ρ ∧ Fc A y = x

theorem vp_extent (A : Curve) (s : Side) : (vp A).extent s 1 = A.halfCut.extent s 1 := (N44_2Fin.data_congr (vp_track A)).2.2.2.1 s

theorem ccut_of {b : Curve} {β : Stage} {t : ℝ} (hg : β ∈ StrongMarkov.GoodSt) (hb : β.path = b) (hr : RayStart b) (hc : Chd b)
    (ht : t ∈ Ioo (0 : ℝ) 1) : CCut (b.part 0 t) (β.W ((b.part 0 t).halfCut.cap 1)) := by
  obtain ⟨T, F, e⟩ := exists_fits hg hb ht
  set A := b.part 0 t with hA
  have hv := F.cut.valid
  have hcap := F.cap
  have hpos : ∀ s, 0 < (vp A).extent s 1 := fun s => N63_3Fin.edge_pos F (by rw [hb]; exact hr) s
  have hedge : ∀ s, Fc A (A.endImage s) = ((s.sign * A.halfCut.extent s 1 : ℝ) : ℂ) := fun s => by
    rw [N48_2Fin.Fc_eq, ← vp_edge, N29_8Fin.Fi_edge hv, vp_extent]
  have hrun : ∀ v ∈ Icc (0 : ℝ) 1, A.run v = b.run (t * v) := fun v hv => run_part ht hv
  have hz : ∀ v ∈ Ioc (0 : ℝ) 1, A.run v ≠ pt 0 := fun v hv => by
    rw [hrun v ⟨hv.1.le, hv.2⟩]
    exact hc.st' _ ⟨mul_pos ht.1 hv.1, (mul_le_of_le_one_right ht.1.le hv.2).trans ht.2.le⟩
  have hext : ∀ s : Side, realPt (s.sign * A.halfCut.extent s 1) ∈ A.trace := fun s => by
    have := F.cut.mem_track.1 (F.cut.ext_mem s)
    rwa [vp_extent] at this
  have htr : A.trace = N36_2Fin.Past b t := N15_1.trace_part b le_rfl ht.1.le ht.2.le
  refine ⟨F.cut, F.lt, ?_, ?_, fun s => vp_extent A s ▸ hpos s, fun z hz => N59_2Fin.hydroChart_pt F.cut.hydroAt hz, hedge, ?_, mid_ne F.cut hpos hz, ?_, ?_⟩
  · rw [hcap]; exact ⟨F.mem.1, F.mem.2⟩
  · rw [tip F, ← e]
    show _ = A.run 1
    rw [hrun 1 ⟨zero_le_one, le_rfl⟩, mul_one]
  · intro s x hx
    constructor
    · intro h
      rw [← vp_extent]
      refine le_csSup (N29_3M.bddAbove_S hv.1 (N29_4Fin.sign_or s) 1) ⟨hx.le, ?_⟩
      have h2 : s.sign * (s.sign * x) = x := by rw [← mul_assoc]; cases s <;> simp [Side.sign]
      rw [h2]
      exact F.cut.mem_track.2 h
    · intro h
      rcases h.eq_or_lt with h1 | h1
      · have h2 : x = s.sign * A.halfCut.extent s 1 := by rw [← h1, ← mul_assoc]; cases s <;> simp [Side.sign]
        rw [h2]; exact hext s
      · have h2 := hext s
        rw [htr] at h2 ⊢
        refine hc.order t ⟨ht.1.le, ht.2.le⟩ _ x ?_ h2
        cases s <;> simp only [Side.sign] at hx h1 ⊢
        · right; constructor <;> linarith
        · left; constructor <;> linarith
  · intro y hy
    rcases hy.1.eq_or_lt with h1 | h1
    · rw [← h1, hedge]; exact hext .left
    rcases hy.2.eq_or_lt with h2 | h2
    · rw [h2, hedge]; exact hext .right
    exact F.cut.mid ⟨h1, h2⟩
  · intro s ρ hρ
    have h1 := N29_4Fin.tendsto_edge hv (s := s) (t := 1)
    rw [vp_edge, vp_extent] at h1
    obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (h1 (ball_mem_nhds _ hρ))
    refine ⟨u - A.halfCut.extent s 1, sub_pos.2 hu, fun x hx hx' => ?_⟩
    have h2 : s.sign * (s.sign * x) = x := by rw [← mul_assoc]; cases s <;> simp [Side.sign]
    have h3 := hsub (show s.sign * x ∈ Ioo _ _ from ⟨hx, by linarith⟩)
    simp only [mem_preimage, h2, mem_ball, Real.dist_eq] at h3
    refine ⟨_, h3, ?_⟩
    rw [N48_2Fin.Fc_eq]
    exact N29_8Fin.Fi_Bv hv (by rw [vp_extent]; exact hx)

/-- **All cuts of the chord of almost every signed field.** -/
theorem ccut_ae {K : ℝ} (hK : narrow K) : ∀ᵐ g ∂(criticalPair K).field K, ∀ t ∈ Ioo (0 : ℝ) 1,
    CCut ((graphPath K (criticalPair K) g).part 0 t) ((criticalStage K g).W (((graphPath K (criticalPair K) g).part 0 t).halfCut.cap 1)) := by
  have hK0 : 0 < K := by linarith [hK.1]
  have hw : (criticalPair K).ordered := N3_2.ordered_adj _ _
  have h1 : ∀ᵐ g ∂(criticalPair K).field K, Chd (graphPath K (criticalPair K) g) := by
    have h2 := N38_4Fin.critical_facts hK
    have h3 : critical K = (paired K (criticalPair K)).map Prod.fst := (N15_6.paired_fst hK0 hw).symm
    rw [h3] at h2
    have hF := N15_6.fieldGraph_graphPath hK0 hw
    have h5 : (paired K (criticalPair K)).map Prod.fst = ((criticalPair K).field K).map (graphPath K (criticalPair K)) := by
      rw [← N4_1.paired_snd' hK0 hw, Measure.map_map hF.1 measurable_snd]
      exact Measure.map_congr (hF.2.mono fun x h => h.symm)
    rw [h5] at h2
    exact (ae_of_ae_map hF.1.aemeasurable h2).mono fun g hg => N48_4Fin.chd_of_facts hg
  filter_upwards [h1, N50_2Fin.stg_ae hK.1, N63_3Fin.ray_ae hK.1] with g a1 a2 a3 t ht
  exact ccut_of a2.good a2.path a3 a1 ht

end IGBlueprint.Lib.N53_2Fin
