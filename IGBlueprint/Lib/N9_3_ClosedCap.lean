import IGBlueprint.Updates
import IGBlueprint.Lib.N7_2Pocket
import IGBlueprint.Lib.N9_2Koebe
import IGBlueprint.Lib.N10_1Tail
import IGBlueprint.Lib.N9_3_OpenCap

/-! Card 9.3/02: preimages of the closed cap in the incident chart. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N9_3

open IGBlueprint IGBlueprint.Lib

theorem ClosedCap {c : Curve} {s : Side} (hc : halfChord c) (hs : c.Simple) (hd : Disjoint c.trace s.physicalRay) {x h : ℝ} (hx : x ∈ s.ray) (hh : h ∈ Ioo (0 : ℝ) 1) (hclear : c ∉ N9_2.approaches x h) :
    let q := incident c s.sign
    ∀ z ∈ QuantumZipper.Hbar ∩ Metric.ball (x : ℂ) (h * |x|), ∃ u ∈ closure half,
      q.chart u = pt z ∧ u ≠ pole ∧ u ≠ pt 0 ∧
      (0 < z.im → u ∈ half) ∧ (z.im = 0 → u ∈ s.physicalRay) := by
  intro q z hz
  obtain ⟨hq, hqside, hqbase⟩ := N7_2Pocket.full_ray_pocket hs hc hd
  have hofc : q.ofChord c := hq.1
  have h0half : (pt 0 : Sph) ∉ half := fun h0 => by
    have := N17_2Chart.mem_half.1 h0
    simp at this
  rcases (show 0 ≤ z.im from hz.1).lt_or_eq with hzpos | hzero
  · have hzdom : z ∈ points q.dom := OpenCap hc hs hd hx hh hclear ⟨hzpos, hz.2⟩
    have hbij := hofc.2.2.2.2.1.1.1.1.2.2.1
    obtain ⟨u, hu, hqu⟩ := hbij.surjOn (show pt z ∈ onSphere q.dom from ⟨z, hzdom, rfl⟩)
    refine ⟨u, subset_closure hu, hqu, ?_, ?_, fun _ => hu, fun h0 => absurd h0 hzpos.ne'⟩
    · obtain ⟨v, -, rfl⟩ := hu
      exact OnePoint.coe_ne_infty v
    · rintro rfl
      exact h0half hu
  · have hzre : (z.re : ℂ) = z := by
      apply Complex.ext
      · simp
      · simpa using hzero
    have hdist : |z.re - x| < h * |x| := by
      have h1 := hz.2
      rw [Metric.mem_ball, ← hzre, Complex.dist_of_im_eq (by simp), Real.dist_eq] at h1
      simpa using h1
    have hx0 : x ≠ 0 := by
      rintro rfl
      simp [Side.ray] at hx
    have hlt : |z.re - x| < |x| :=
      hdist.trans_le (mul_le_of_le_one_left (abs_nonneg x) hh.2.le)
    have hre : z.re ∈ s.ray := by
      have h1 := abs_lt.1 hlt
      cases s
      · simp only [Side.ray, Side.sign, mem_setOf_eq] at hx ⊢
        have : |x| = -x := abs_of_neg (by linarith)
        rw [this] at h1
        linarith [h1.2]
      · simp only [Side.ray, Side.sign, mem_setOf_eq] at hx ⊢
        have : |x| = x := abs_of_pos (by linarith)
        rw [this] at h1
        linarith [h1.1]
    have hbase : realPt z.re ∈ q.base := by
      rw [hqbase]; exact ⟨z.re, hre, rfl⟩
    obtain ⟨u, hu, hqu⟩ := hbase
    rw [show q.side = s from hqside] at hu
    obtain ⟨t, ht, rfl⟩ := hu
    have ht0 : t ≠ 0 := by
      rintro rfl
      simp [Side.ray] at ht
    refine ⟨realPt t, N9_8.realPt_mem_closure_half t, ?_, OnePoint.coe_ne_infty _, ?_,
      fun h0 => absurd hzero.symm h0.ne', fun _ => ⟨t, ht, rfl⟩⟩
    · rw [hqu]; unfold realPt; rw [hzre]
    · intro h0
      exact ht0 (Complex.ofReal_eq_zero.1 (OnePoint.coe_injective h0))

end IGBlueprint.Lib.N9_3
