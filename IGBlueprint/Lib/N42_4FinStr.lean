import IGBlueprint.Lib.N42_4FinCor
import IGBlueprint.Lib.N40_1Fin

/-!
# Node 42.4: a strand which follows an arc

`strand_core`: the current state has the past `Γ [S, s₀]` and the next strand stays in the simple arc `Γ [S, S']` up to the time
`T`. Then it runs along the arc in its order, and the past after a cut at the time `r` is `Γ [S, ρ r]`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N42_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N42_1Fin (Reg Geo)
open IGBlueprint.Lib.N40_1Fin (Inc)

variable {w : Word} {a : Stage} {c : SwitchState}

theorem strand_int (h : Reg w a) {r₁ r₂ : ℝ≥0} (h12 : r₁ < r₂) (h2 : (r₂ : ℝ≥0∞) ≤ a.life) :
    ∃ r ∈ Ioo r₁ r₂, a.η r ∈ H := by
  obtain ⟨s, hs⟩ := exists_between h12
  have h3 := N4_6LiftDense.mem_closure_interior_times h.gen h.fr.1 h.zero ((ENNReal.coe_lt_coe.2 hs.2).trans_le h2)
  obtain ⟨u, hu, hu'⟩ := mem_closure_iff_nhds.1 h3 _ (Ioo_mem_nhds hs.1 hs.2)
  exact ⟨u, hu, hu'.1⟩

theorem seg_trace (h : Reg w a) (t : ℝ≥0) : (a.segment t).trace = (fun r : ℝ≥0 => pt (a.η r)) '' Iic t := by
  refine subset_antisymm ?_ ?_
  · obtain ⟨R, hR, hRu⟩ := h.segment_eq t
    rw [hR, N19_2.trace_ofRaw]
    rintro _ ⟨u, rfl⟩
    exact ⟨_, Real.toNNReal_le_iff_le_coe.2 (mul_le_of_le_one_right t.coe_nonneg u.2.2), (hRu u).symm⟩
  · rintro _ ⟨r, hr, rfl⟩
    exact N42_1Fin.mem_segment h t hr

/-- The past after a cut. -/
theorem cut_past (hc : Inc c) (h : Reg w a) (hp : 0 < a.life) {t : ℝ≥0} (ht : (t : ℝ≥0∞) ≤ a.life) :
    (c.past.join ((a.segment t).map c.chart)).trace = c.past.trace ∪ (fun r : ℝ≥0 => c.chart (pt (a.η r))) '' Iic t := by
  rw [(N40_1Fin.inc_join hc (N40_1Fin.Pc.seg h hp ht)).1, seg_trace h, image_image]

theorem Geo.inc (h : Geo c.chart c.past) : Inc c := ⟨h.cont, h.tip.symm⟩

/-- The points of the strand off the real line are new points of the half-plane. -/
theorem point_new (hg : Geo c.chart c.past) {r : ℝ≥0} (hr : a.η r ∈ H) :
    c.chart (pt (a.η r)) ∈ half \ c.past.trace := hg.up ⟨_, hr, rfl⟩

theorem point_ne (hg : Geo c.chart c.past) (h : Reg w a) {r r' : ℝ≥0} (hr : a.η r ∈ H) (hr1 : (r : ℝ≥0∞) ≤ a.life)
    (hr2 : (r' : ℝ≥0∞) ≤ a.life) (hne : r' ≠ r) : c.chart (pt (a.η r')) ≠ c.chart (pt (a.η r)) := by
  intro he
  have h1 := point_new hg hr
  by_cases h2 : a.η r' ∈ H
  · have h3 := hg.inj ⟨_, h2, rfl⟩ ⟨_, hr, rfl⟩ he
    exact hne (h.inj hr2 hr1 (OnePoint.coe_injective h3))
  · have h3 : (a.η r').im = 0 := le_antisymm (not_lt.1 h2) (N4_1.im_nonneg h.gen r')
    have h4 : pt (a.η r') = realPt (a.η r').re := congrArg pt (Complex.ext (by simp) (by simpa using h3))
    rw [h4] at he
    have h5 : ∀ s : Side, (a.η r').re ∈ s.ray → False := fun s hs => by
      rcases hg.bd s _ hs with h6 | ⟨y, -, h6⟩
      · rw [he] at h6; exact h1.2 h6
      · rw [← he, h6] at h1
        obtain ⟨z, hz, hz'⟩ := h1.1
        have : z = (y : ℂ) := OnePoint.coe_injective hz'
        rw [this] at hz
        exact absurd (show (0 : ℝ) < ((y : ℂ)).im from hz) (by simp)
    rcases lt_trichotomy (a.η r').re 0 with h6 | h6 | h6
    · exact h5 .left (N29_7Fin.mem_ray.2.2 h6)
    · rw [h6] at he
      have h7 : c.chart (realPt 0) = c.past.finish := hg.tip
      rw [h7] at he
      rw [← he] at h1
      exact h1.2 ⟨1, unitInterval.one_mem, rfl⟩
    · exact h5 .right (N29_7Fin.mem_ray.1.2 h6)

/-- **The strand runs along the arc.** -/
theorem strand_core {Γ : ℝ → Sph} {S S' s₀ : ℝ} (hΓ : ContinuousOn Γ (Icc S S')) (hi : InjOn Γ (Icc S S')) (h0 : s₀ ∈ Icc S S')
    (hg : Geo c.chart c.past) (h : Reg w a) {T : ℝ≥0} (hT : (T : ℝ≥0∞) ≤ a.life) (hpast : c.past.trace = Γ '' Icc S s₀)
    (hm : ∀ r ≤ T, c.chart (pt (a.η r)) ∈ Γ '' Icc S S') :
    ∃ ρ : ℝ≥0 → ℝ, StrictMonoOn ρ (Iic T) ∧ ContinuousOn ρ (Iic T) ∧ (∀ r ≤ T, ρ r ∈ Icc S S' ∧ Γ (ρ r) = c.chart (pt (a.η r))) ∧
      ρ 0 ≤ s₀ ∧ ∀ r ≤ T, 0 < r → s₀ < ρ r ∧
        c.past.trace ∪ (fun r : ℝ≥0 => c.chart (pt (a.η r))) '' Iic r = Γ '' Icc S (ρ r) := by
  have hle : ∀ {r : ℝ}, r ∈ Icc (0 : ℝ) T → r.toNNReal ≤ T := fun hr => Real.toNNReal_le_iff_le_coe.2 hr.2
  have hlife : ∀ {r : ℝ≥0}, r ≤ T → (r : ℝ≥0∞) ≤ a.life := fun hr => (ENNReal.coe_le_coe.2 hr).trans hT
  have hX : ContinuousOn (fun r : ℝ => c.chart (pt (a.η r.toNNReal))) (Icc 0 T) :=
    hg.cont.comp (OnePoint.continuous_coe.comp (h.cont.comp continuous_real_toNNReal)).continuousOn fun r hr =>
      N40_1Fin.pt_half h (hlife (hle hr))
  obtain ⟨ρ, c1, c2, c3, c4, c5⟩ := core hΓ hi h0 T.coe_nonneg hX (fun r hr => hm _ (hle hr)) (G := {r | a.η r.toNNReal ∈ H})
    (fun r₁ r₂ h1 h12 h2 => by
      obtain ⟨u, hu, hu'⟩ := strand_int h ((Real.toNNReal_lt_toNNReal_iff (h1.trans_lt h12)).2 h12) (hlife (hle ⟨h1.trans h12.le, h2⟩))
      refine ⟨u, ⟨?_, ?_⟩, ?_⟩
      · have := NNReal.coe_lt_coe.2 hu.1; rwa [Real.coe_toNNReal _ h1] at this
      · have := NNReal.coe_lt_coe.2 hu.2; rwa [Real.coe_toNNReal _ (h1.trans h12.le)] at this
      · show a.η ((u : ℝ).toNNReal) ∈ H
        rwa [Real.toNNReal_coe])
    (fun r hr hrT r' hr' hne => point_ne hg h hr (hlife (hle hrT)) (hlife (hle hr')) fun he =>
      hne (by have := congrArg NNReal.toReal he; rwa [Real.coe_toNNReal _ hr'.1, Real.coe_toNNReal _ hrT.1] at this))
    (fun r hr _ => by rw [← hpast]; exact (point_new hg hr).2)
    (by
      show c.chart (pt (a.η (0 : ℝ).toNNReal)) ∈ _
      rw [Real.toNNReal_zero, N4_1.eta_zero h.gen, hg.tip, ← hpast]
      exact ⟨1, unitInterval.one_mem, rfl⟩)
  have hin : ∀ {r : ℝ≥0}, r ≤ T → (r : ℝ) ∈ Icc (0 : ℝ) T := fun {r} hr => ⟨r.coe_nonneg, NNReal.coe_le_coe.2 hr⟩
  refine ⟨fun r => ρ r, fun r h1 r' h2 hlt => c1 (hin h1) (hin h2) (NNReal.coe_lt_coe.2 hlt),
    c2.comp NNReal.continuous_coe.continuousOn fun r hr => hin hr, fun r hr => ?_, by simpa using c4, fun r hr h1 => ?_⟩
  · have := c3 r (hin hr); rwa [Real.toNNReal_coe] at this
  · obtain ⟨e1, e2⟩ := c5 r ⟨NNReal.coe_pos.2 h1, NNReal.coe_le_coe.2 hr⟩
    refine ⟨e1, ?_⟩
    rw [hpast, ← e2]
    congr 1
    ext z
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u, ⟨u.coe_nonneg, NNReal.coe_le_coe.2 hu⟩, by simp⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u.toNNReal, Real.toNNReal_le_iff_le_coe.2 hu.2, rfl⟩

end IGBlueprint.Lib.N42_4Fin
