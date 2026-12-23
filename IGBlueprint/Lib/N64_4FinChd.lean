import IGBlueprint.Lib.N64_4FinOrd
import IGBlueprint.Lib.N62_7FinChd
import IGBlueprint.Lib.N43_3FinChoHit
import IGBlueprint.Lib.N19_1RepMove
import IGBlueprint.Lib.N61_1After
import IGBlueprint.Lib.N5_1Full

/-!
# Node 64.4: the far ray of the last chord

`far_clear`: a legal chord does not meet a far ray `(-∞, -r]` with the cumulative at least `avoid k` (5.1). `far_hit`: with a cumulative below
`avoid k` the chord meets it, and the contact next to `0` is outside of a given null set (2.6 in the form `ae_meets`, and 61.1).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N64_4Fin

open IGBlueprint IGBlueprint.Lib

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

variable {k q r : ℝ} {w : Word}

/-- **The far ray is not met.** -/
theorem far_clear (hk : ordinary k) (hw : w.legal) (hr : 0 < r) (hq : avoid k ≤ q) (hc : ∀ v > r, w.cum .left v = q) :
    ∀ᵐ c ∂chordal k w, ∀ y ≤ -r, realPt y ∉ c.trace := by
  have hJ : OpenReading w .left (Iio (-r)) q := by
    refine ⟨isOpen_Iio, ⟨nonempty_Iio, isPreconnected_Iio⟩, fun x hx => ?_, fun x hx => ?_⟩
    · show 0 < (-1 : ℝ) * x
      linarith [show x < -r from hx]
    · have hx : x < -r := hx
      rw [abs_of_neg (by linarith)]; exact hc _ (by linarith)
  filter_upwards [N5_1Full.n5_1_full k w .left _ q hk (N5_2.ready_of_legal hw) hJ hq, N14_2.ordinary_polar hk hw (x := -r) (by linarith)] with c h1 h2 y hy hyc
  rcases hy.eq_or_lt with h | h
  · exact h2 (by rw [← h]; exact hyc)
  · exact Set.disjoint_left.1 h1 hyc h

/-- The chord meets the far ray. -/
theorem far_meets (hk : flowing k) (hw : w.legal) (hr : 0 < r) (hq : q < avoid k) (hc : ∀ v > r, w.cum .left v = q) :
    ∀ᵐ c ∂chordal k w, ∃ y ≤ -r, realPt y ∈ c.trace := by
  have hs : w.swap.legal := N19_1Cor.legal_swap hw
  have ht : w.swap.total .right < avoid k := by
    obtain ⟨v, h1, h2⟩ := ((N8_4Fin.cum_total w.swap .right).and (eventually_gt_atTop r)).exists
    rw [← h1, N43_3Fin.cum_swap]
    exact (hc v h2).trans_lt hq
  have h1 := N43_3Fin.Cho.ae_meets hk (N5_2.ready_of_legal hs) hr (fun v hv => hs.2 .left v hv) (fun v hv _ => hs.2 .right v hv) ht
  have h2 : ∀ᵐ c ∂chordal k w.swap, c ∈ {c : Curve | ∃ x ≥ r, realPt x ∈ c.trace} :=
    (ae_map_iff (PathMeasurable.aemeasurable_path hk.1 hs.1) (N43_3Fin.Cho.measurableSet_meets_ray r)).2 h1
  have hm : Measurable fun c : Curve => c.map mirror := by
    rw [N1_1.map_eq_cmap' N1_1.iso_mirror]; exact N1_1.measurable_cmap _
  rw [N19_1Rep.chord_swap hk.1 hw.1] at h2
  filter_upwards [ae_of_ae_map hm.aemeasurable h2] with c ⟨x, hx, t, ht, e⟩
  refine ⟨-x, by linarith, t, ht, ?_⟩
  rw [N1_1.map_eq_cmap N1_1.iso_mirror, N1_3.run_cmap] at e
  have e1 := congrArg mirror e
  rw [N1_1.mirror_mirror] at e1
  rw [e1]
  show pt (-(star (x:ℂ))) = pt ((-x : ℝ) : ℂ)
  simp

/-- **The first contact with the far ray.** -/
theorem far_hit (hk : flowing k) (hw : w.legal) (hr : 0 < r) (hq : q < avoid k) (hc : ∀ v > r, w.cum .left v = q) {N : Set ℝ} (hN : volume N = 0) :
    ∀ᵐ c ∂chordal k w, ∃ y < -r, realPt y ∈ c.trace ∧ (∀ y' ≤ -r, realPt y' ∈ c.trace → y' ≤ y) ∧ y ∉ N := by
  have hk' : ordinary k := ⟨hk.1, hk.2.le⟩
  have hmk : ∀ᵐ c ∂chordal k w, ∀ m ∈ w.marks, m ≠ 0 → m ∉ c.realTrace := by
    have hf : w.marks.Countable := (((finite_range w.xL).union (finite_range w.xR)).insert 0).countable
    refine (ae_ball_iff (μ := chordal k w) (p := fun c m _ => m ≠ 0 → m ∉ c.realTrace) hf).2 fun m _ => ?_
    by_cases h : m = 0
    · exact Eventually.of_forall fun c h' => absurd h h'
    · exact (N14_2.ordinary_polar hk' hw h).mono fun c hc _ => hc
  filter_upwards [far_meets hk hw hr hq hc, N14_2.ordinary_polar hk' hw (x := -r) (by linarith), N10_3Fin.ae_chord hk' hw, hmk,
    N61_1.ae_jump_null hk.1 hw N hN] with c ⟨y₀, hy₀, hyc⟩ h2 ⟨h3, h4⟩ h5 h6
  have hA : Arm c := ⟨h4, h3.1, h3.2.1, h3.2.2⟩
  set S : Set ℝ := {y | y ≤ -r ∧ realPt y ∈ c.trace}
  have hS : IsClosed S := by
    have h7 : IsClosed c.trace := N9_8.isClosed_trace c
    exact isClosed_Iic.inter (h7.preimage (OnePoint.continuous_coe.comp Complex.continuous_ofReal))
  have hSb : BddAbove S := ⟨-r, fun y hy => hy.1⟩
  have hSn : S.Nonempty := ⟨y₀, hy₀, hyc⟩
  obtain ⟨hy1, hy2⟩ := hS.csSup_mem hSn hSb
  set y := sSup S
  have hy3 : y < -r := lt_of_le_of_ne hy1 fun h => h2 (h ▸ hy2)
  have hmax : ∀ y' ≤ -r, realPt y' ∈ c.trace → y' ≤ y := fun y' a b => le_csSup hSb ⟨a, b⟩
  refine ⟨y, hy3, hy2, hmax, ?_⟩
  obtain ⟨t, ht, e⟩ := hy2
  have hy0 : y ≠ 0 := by linarith
  refine h6 .left t y ⟨⟨hA.pos ht e hy0, ht.2⟩, e, ?_, r, ?_, ?_⟩ fun h => h5 y h hy0 ⟨t, ht, e⟩
  · show 0 < (-1:ℝ) * y; linarith
  · show r < (-1:ℝ) * y; linarith
  · rintro z ⟨p, hp, ez⟩
    show (-1:ℝ) * z ≤ r
    by_contra hz
    have hzr : z < -r := by linarith
    have hpI : p ∈ Icc (0:ℝ) 1 := ⟨hp.1, hp.2.le.trans ht.2⟩
    have h8 := hA.order (σ := -1) (.inr rfl) hpI ht hp.2 ez e (by linarith) (by linarith)
    have h9 := hmax z hzr.le ⟨p, hpI, ez⟩
    linarith

end IGBlueprint.Lib.N64_4Fin
