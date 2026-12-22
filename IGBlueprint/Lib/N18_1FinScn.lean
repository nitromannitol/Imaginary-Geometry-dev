import IGBlueprint.Lib.N18_1FinNea
import IGBlueprint.Lib.N18_1FinSid
import IGBlueprint.Lib.N18_1FinMis
import IGBlueprint.Lib.N18_1FinPrbA
import IGBlueprint.Lib.N18_1FinBigApprox
import IGBlueprint.Lib.N18_1FinBigStage
import IGBlueprint.Lib.N18_1FinBigPath
import IGBlueprint.Lib.N15_2Fill
import IGBlueprint.Lib.N42_1FinStep

/-!
# Node 18.1: the scene of a point off the critical path

`Evt K a`: the facts of almost every critical stage which the limit of the means needs (`ae_evt`). Every point off
the path is swallowed at its closing time (`Evt.pkt`). Big chords approximate the path (`exists_approx`), and
their pockets at the point are on the winding side of the path (`ev_side`, `exists_coord`). `Evt.setup` puts
these together.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N18_1Fin

open IGBlueprint
open IGBlueprint.Lib.N4_5K (offTr)
open IGBlueprint.Lib.StrongMarkov (GoodSt)
open QuantumZipper (H fwdHull fwdMap logDerivFwd)

attribute [local instance] CurveBorel.sphMetric

/-- The facts of almost every critical stage. -/
structure Evt (K : ℝ) (a : Stage) : Prop where
  fine : Fine (cw K) a
  good : a ∈ GoodSt
  cover : ∀ x : ℝ, ∃ t, 0 ≤ t ∧ rtr a t = x
  miss : ∀ q : NNRat, ∀ᵐ x : ℝ, x ∈ Ioo (lEnd a.toDrive.realDriver q) (rEnd a.toDrive.realDriver q) →
    ∀ u, 0 ≤ u → tail a.toDrive.realDriver q u ≠ x

theorem ae_evt {K : ℝ} (hK : narrow K) : ∀ᵐ a ∂stageLaw K (cw K), Evt K a := by
  have hK0 : 0 < K := by linarith [hK.1]
  have hc : -2 < crit K := by unfold crit; linarith [hK.1]
  have hm : AEMeasurable Stage.path (stageLaw K (cw K)) := PathMeasurable.aemeasurable_path hK0 (ordered_cw K)
  have hr : ∀ s : Side, ∀ᵐ a ∂stageLaw K (cw K), s.physicalRay ⊆ a.path.trace := fun s =>
    ae_of_ae_map (f := Stage.path) hm
      ((N15_2Fill.n15_2 K (crit K) (crit K) hK hc hc s).1 (by cases s <;> exact le_rfl))
  filter_upwards [ae_fine hK0 (ordered_cw K) (sum_neg K hK) (sum_neg' K hK), hr .left, hr .right, freshMiss K hK]
    with a ⟨hf, hg, _⟩ hl hr hm
  refine ⟨hf, hg, fun x => ?_, fun q => ?_⟩
  · have key : realPt x ∈ a.path.trace → ∃ t, 0 ≤ t ∧ rtr a t = x := fun h => by
      rcases N42_1Fin.path_pt hg.1 hg.2.1 h with h | ⟨r, h⟩
      · exact absurd h (OnePoint.coe_ne_infty _)
      · refine ⟨r, r.2, ?_⟩
        show a.η (r : ℝ).toNNReal = x
        rw [Real.toNNReal_coe]
        exact (OnePoint.coe_injective h).symm
    rcases lt_trichotomy x 0 with h | h | h
    · exact key (hl ⟨x, by show 0 < (-1 : ℝ) * x; linarith, rfl⟩)
    · exact ⟨0, le_rfl, by rw [h, (rtr_trace hg).1, Complex.ofReal_zero]⟩
    · exact key (hr ⟨x, by show 0 < (1 : ℝ) * x; linarith, rfl⟩)
  · filter_upwards [hm q] with x hx hxI u hu
    have e : ((q : ℝ≥0) : ℝ) = (q : ℝ) := by norm_cast
    rw [← e, ← gap_left hf (q : ℝ≥0), ← gap_right hf (q : ℝ≥0)] at hxI
    have h := hx hxI u hu
    rwa [e] at h

/-- **A point off the path is swallowed at its closing time.** -/
theorem Evt.pkt {K : ℝ} {a : Stage} (hE : Evt K a) (hS : SwallowAll) {z : ℂ} (hz : z ∈ offTr a.path) :
    N4_5ClosingMean.closing a z = ENNReal.ofReal (N4_5ClosingMean.closing a z).toReal ∧
      Pkt a.toDrive.realDriver (rtr a) (N4_5ClosingMean.closing a z).toReal z := by
  have hg := hE.good
  have hW := StrongMarkov.continuous_realDriver hg
  have hzt : ∀ t, rtr a t ≠ z := fun t h => hz.2 (h ▸ N4_5Q.mem_finiteTrace hg.1 _)
  have hlim : Tendsto (fun t => ‖rtr a t‖) atTop atTop :=
    (N29_3.tendsto_norm_of_pole (hg.1.2.2.2 hg.2.1)).comp Real.tendsto_toNNReal_atTop
  obtain ⟨t, ht, htm⟩ := hS _ _ hW (StrongMarkov.realDriver_zero hg) (rtr_trace hg)
    (fun t _ => rtr_Hbar hg t) hE.cover hlim z hz.1 (by rintro ⟨t, -, h⟩; exact hzt t h)
  have he : N4_5ClosingMean.closing a z = QuantumZipper.swallowTime a.toDrive.realDriver z := by
    unfold N4_5ClosingMean.closing
    rw [hg.2.1]; exact min_eq_right le_top
  have hne : N4_5ClosingMean.closing a z ≠ ⊤ := by
    rw [he]; exact (htm.2.trans_lt ENNReal.ofReal_lt_top).ne
  have hpos := closing_pos hE.fine hz
  refine ⟨(ENNReal.ofReal_toReal hne).symm, hW, StrongMarkov.realDriver_zero hg, rtr_trace hg, hE.cover,
    ENNReal.toReal_pos hpos.ne' hne, ⟨hz.1, ?_⟩, fun q hq hqT hm => ?_, ?_⟩
  · rw [ENNReal.ofReal_toReal hne, he]
  · have h1 := hm.2
    rw [← he, ← ENNReal.ofReal_toReal hne] at h1
    exact absurd ((ENNReal.ofReal_le_ofReal_iff hq).1 h1) (not_le.2 hqT)
  · rintro ⟨t, -, h⟩
    exact hzt t h

/-- Big chords which converge to the path of a good stage. -/
theorem exists_approx {a : Stage} (ha : a ∈ GoodSt) : ∃ g : ℕ → ℝ≥0 → ℂ, (∀ n, Big (g n)) ∧
    Tendsto (fun n => (gPath (g n)).fd a.path) atTop (𝓝 0) := by
  choose g hg hd using fun n : ℕ => bigApprox a ha (1 / ((n : ℝ) + 1)) (by positivity)
  exact ⟨g, hg, squeeze_zero (fun n => fd_nonneg _ _) (fun n => (hd n).le)
    tendsto_one_div_add_atTop_nhds_zero_nat⟩

theorem half_path' {a : Stage} (ha : a ∈ GoodSt) : halfChord a.path :=
  ⟨N4_3Start.path_start ha.1, StrongMarkov.path_finish' ha.1 ha.2.1, N4_1.trace_path_subset ha.1⟩

theorem strip_mem {z : ℂ} (hz : z ∈ H) : fromH z ∈ points Vstrip := N9_5Fin.fromH_mem hz

/-- The approximating chords miss the point and have the winding side of the path. -/
theorem ev_side {a : Stage} (ha : a ∈ GoodSt) {g : ℕ → ℝ≥0 → ℂ} (hg : ∀ n, Big (g n))
    (hd : Tendsto (fun n => (gPath (g n)).fd a.path) atTop (𝓝 0)) {z : ℂ} (hz : z ∈ offTr a.path) :
    ∀ᶠ n in atTop, pt z ∉ (gPath (g n)).trace ∧ (onLeft (gPath (g n)) (fromH z) ↔ onLeft a.path (fromH z)) := by
  have hzs := strip_mem hz.1
  have e := N9_5Fin.toH_fromH (z := z) hz.1
  obtain ⟨r, hr, h⟩ := side_near (half_path' ha) hzs (by rw [e]; exact hz.2)
  filter_upwards [hd.eventually (gt_mem_nhds hr)] with n hn
  obtain ⟨-, h2, h3⟩ := h _ (bigFlip _ (hg n)).1.1 (show (gPath (g n)).fd a.path < r from hn) _
    (Metric.mem_ball_self hr)
  rw [e] at h2
  exact ⟨h2, h3.symm⟩

open Classical in
/-- The side of a point off a chord. -/
def sideOf (c : Curve) (z : ℂ) : Side := if onLeft c (fromH z) then .left else .right

/-- **The pocket of a middle chord at a point** is the incident pocket of the winding side. -/
theorem exists_coord {y : Curve} (hy : Middle y) {z : ℂ} (hz : z ∈ H) (hn : pt z ∉ y.trace) :
    ∃ ζ ∈ H, localCoord (incident y (sideOf y z).sign).chart ζ = z := by
  have e := N9_5Fin.toH_fromH (z := z) hz
  have hF := fine_middle hy
  have hI := sideIndex y hy _ (strip_mem hz) (by rw [e]; exact hn)
  have hm : z ∈ points (incident y (sideOf y z).sign).dom := by
    unfold sideOf
    split_ifs with h
    · have := (hI.1 h).2
      rwa [e] at this
    · obtain ⟨p, hp, w, hw, he⟩ := N5_3Fin.exists_pocket_at hF.1 ⟨N4_5.pt_mem_half hz, hn⟩
      obtain rfl : w = z := OnePoint.coe_injective he
      obtain ⟨s, hs⟩ := N9_5Fin.cover hF hp hw
      cases s with
      | right => exact hs
      | left => exact absurd (hI.2 ⟨strip_mem hz, by rw [e]; exact hs⟩) h
  rw [← (N4_5J.pocket_facts (hF.spec _).1).2.2.2.1] at hm
  exact hm

/-- **The scene.** -/
theorem Evt.setup {K : ℝ} {a : Stage} (hE : Evt K a) (hS : SwallowAll) {z : ℂ} (hz : z ∈ offTr a.path)
    {g : ℕ → ℝ≥0 → ℂ} (hg : ∀ n, Big (g n)) (hd : Tendsto (fun n => (gPath (g n)).fd a.path) atTop (𝓝 0))
    {p : ℕ → Pocket} {ζ : ℕ → ℂ} {s : Side} (hp : ∀ n, (p n).ofChord (gPath (g n))) (hs : ∀ n, (p n).side = s)
    (hm : ∀ n, ζ n ∈ H) (hc : ∀ n, localCoord (p n).chart (ζ n) = z) :
    ∃ b, Setup K a z (N4_5ClosingMean.closing a z).toReal b p ζ s := by
  choose b hb _ hinj hpos hpath using fun n => bigStage (g n) (hg n)
  exact ⟨b, hE.fine, hE.good, (hE.pkt hS hz).2, hE.miss, hb, hinj, hpos, by simpa only [hpath] using hd,
    fun n => by rw [hpath]; exact hp n, hs, hm, hc⟩

end IGBlueprint.Lib.N18_1Fin
