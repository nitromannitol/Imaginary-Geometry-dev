import IGBlueprint.Lib.N7_3
import IGBlueprint.Lib.N7_2Pocket
import IGBlueprint.Lib.N9_2
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N10_1Tail
import IGBlueprint.Lib.N9_3_HitSet
import IGBlueprint.Lib.N9_3_WallTransfer
import IGBlueprint.Lib.N9_3_FullPocket
import IGBlueprint.Lib.N9_3_SecondRadius

set_option autoImplicit false

/-! 9.3/49. The shield radius estimate. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N9_3
open IGBlueprint IGBlueprint.Lib InteractingSLE LQGMetric Complex
open IGBlueprint.Lib.N7_3Geometry IGBlueprint.Lib.N7_3Base IGBlueprint.Lib.N7_2Algebra
theorem ShieldRadius {k : ℝ} (hk : ordinary k) {n : ℕ} {B C a : ℝ}
    (hC : 0 < C) (ha : 0 < a)
    (hstrip : ∀ (w : Word) (s : Side), w.ready →
    (∀ t, 0 ≤ t → avoid k ≤ w.cum s t) →
    (∀ t, 0 ≤ t → w.cum s.opp t ≤ B) →
    ∀ (f : SphereMap) (U : Region), Extended f half U → U ⊆ half →
    ∀ (x : ℂ) (v r : ℝ), 0 < v → v < r/4 → pt x ∉ U →
    Disjoint (pt '' Metric.ball x r) (f '' closure s.opp.physicalRay) →
    (chordal k w).real {c | ((c.map f).finiteTrace ∩ Metric.ball x v).Nonempty} ≤ C * (v/r)^a)
    {q : ℝ} (hq : q ∈ Ioo (0:ℝ) (1/4)) {s : Side} {x : ℝ} (hx : x ∈ s.opp.ray) {u : Wall}
    (hu : u.valid) (hb : u.bounded n B) {M : Curve} (hm : Middle M) :
    bufferedWalks k s u M {w | shield w ∈ N9_2.approaches x (q^2)} ≤
      ENNReal.ofReal ((2*(n:ℝ)+3) * C * q^a) := by
  have hdisj : Disjoint M.trace s.physicalRay := by
    rw [Set.disjoint_left]
    rintro z hz ⟨y, hyr, rfl⟩
    have hy0 : y ≠ 0 := by rintro rfl; simp [Side.ray] at hyr
    obtain ⟨t, ht, htz⟩ := hz
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · have h1 : pt 0 = realPt y := hm.1.1.symm.trans htz
      exact hy0 (Complex.ofReal_injective (OnePoint.coe_injective h1)).symm
    · rcases eq_or_lt_of_le ht.2 with rfl | ht1
      · have h1 : pole = realPt y := hm.1.2.1.symm.trans htz
        exact OnePoint.coe_ne_infty _ h1.symm
      · have hhalf : realPt y ∈ half := htz ▸ hm.2.2 ⟨t, ⟨ht0, ht1⟩, rfl⟩
        have h1 := N6_6.mem_of_pt_mem_half hhalf
        simp [QuantumZipper.H] at h1
  have hfp := FullPocket (s := s) hm.1 hm.2.1 hdisj
  have hext := N7_3ActiveStep.full_ray_pocket_ext (s := s) hm.2.1 hm.1 hdisj
  dsimp only at hext
  have hof : (incident M s.sign).ofChord M := hext.2.1
  have hu' : (u.inSide (incident M s.sign)).valid := N7_3.valid_inSide_of_middle hu hm
  have hb' : (u.inSide (incident M s.sign)).bounded n B :=
    WallTransfer hu hu' (by simp [Wall.inSide]) rfl
      (fun i => by
      have h : ∀ (l : List (ℝ × ℝ)) (g : ℝ × ℝ → ℝ × ℝ), (∀ m, (g m).2 = m.2) →
          ∀ (j : ℕ) (h1 : j < (l.map g).length) (h2 : j < l.length),
          ((l.map g)[j]'h1).2 = (l[j]'h2).2 := by
        intro l g hg j h1 h2
        rw [List.getElem_map]
        exact hg _
      exact h u.steps (fun m => (|(incident M s.sign).realInv ((incident M s.sign).side.sign * m.1)|, m.2))
        (fun _ => rfl) i.val i.2 (by simpa [Wall.inSide] using i.2)) hb
  have h2 := SecondRadius hk hC ha hstrip hq hx hu' hb' (f := (incident M s.sign).chart)
    (U := onSphere (incident M s.sign).dom) hfp.1 hfp.2.1 hfp.2.2.1
  dsimp only at h2
  have hmeas := N7_3OnePass.aemeasurable_bothPasses_map (s := s) hk hu' hof
  have h73 := N7_3.n7_3_strict k s (u.inSide (incident M s.sign)) hk hu'
  dsimp only at h73
  obtain ⟨_, _, hgood, _⟩ := h73
  have hbuf : bufferedWalks k s u M =
      ((passWord k s (u.inSide (incident M s.sign))).field k).map
        (fun h => ((bothPasses k s (u.inSide (incident M s.sign)) h).1.map (incident M s.sign).chart,
          (bothPasses k s (u.inSide (incident M s.sign)) h).2.map (incident M s.sign).chart)) := by
    unfold bufferedWalks directWalkLaw
    rw [AEMeasurable.map_map_of_aemeasurable]
    · rfl
    · exact N7_3OnePass.aemeasurable_pair_map_chart hof (by
        refine N7_3OnePass.ae_map_of_ae (N7_3OnePass.aemeasurable_bothPasses hk hu')
          (hgood.mono fun h ⟨h1, h2, _⟩ => ⟨h1.2.1.2.2, N7_3OnePass.downArc_in h1 h2⟩))
    · exact N7_3OnePass.aemeasurable_bothPasses hk hu'
  have hS : MeasurableSet {w : WalkPair | shield w ∈ N9_2.approaches x (q^2)} :=
    (HitSet (x:ℂ) (q^2 * |x|)).preimage
      (N17_2Rev.continuous_rev.measurable.comp measurable_snd)
  rw [hbuf, Measure.map_apply_of_aemeasurable hmeas hS]
  refine le_trans (measure_mono fun h hh => ?_) h2
  have hh' : (pt ⁻¹' ((bothPasses k s (u.inSide (incident M s.sign)) h).2.map
      (incident M s.sign).chart).rev.trace ∩ Metric.ball (x:ℂ) (q^2*|x|)).Nonempty := hh
  rw [N7_3Base.curve_trace_rev] at hh'
  exact hh'

end IGBlueprint.Lib.N9_3
