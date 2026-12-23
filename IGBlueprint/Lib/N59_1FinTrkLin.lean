import IGBlueprint.Lib.N59_1FinTrkRst
import IGBlueprint.Lib.N43_3FinSliCrv
import IGBlueprint.Lib.N62_7FinGeo

/-!
# Node 59.1, Step 1: a stage of the walk along the line

`Lin`: the clock of such a stage. `exists_lin`: it exists. `real_line`: a piece of a simple curve on the real line is a line piece.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N59_1Fin

open IGBlueprint.Lib.N42_1Fin (turnW)

variable {A X : Curve} {G : SphereMap} {s σ : Side} {v : Word} {t₀ t₁ t : ℝ} {ξ : ℝ → ℝ} {y : ℝ}

/-- The clock of a stage along the line. -/
structure Lin (A : Curve) (G : SphereMap) (s : Side) (v : Word) (t₀ t₁ : ℝ) (ξ : ℝ → ℝ) : Prop where
  zero_le : 0 ≤ t₀
  lt_end : t₀ < t₁
  le_one : t₁ ≤ 1
  zero : ξ t₀ = 0
  mono : ∀ u ∈ Icc t₀ t₁, ∀ u' ∈ Icc t₀ t₁, u < u' → u' < 1 → s.sign * ξ u < s.sign * ξ u'
  run : ∀ u ∈ Icc t₀ t₁, u < 1 → A.run u = G (realPt (ξ u))
  le : ∀ u ∈ Icc t₀ t₁, u < 1 → ∀ z ∈ v.sites s, z ∈ s.ray → s.sign * ξ u ≤ s.sign * z

/-- The real part along a curve. -/
def realAt (A : Curve) (u : ℝ) : ℝ := (value (A.run u)).re

theorem realAt_of {u : ℝ} (h : A.run u = realPt y) : realAt A u = y := by unfold realAt; rw [h]; rfl

theorem realAt_cont {T : Set ℝ} (h : ∀ u ∈ T, ∃ y, A.run u = realPt y) : ContinuousOn (realAt A) T := fun u hu => by
  obtain ⟨y, hy⟩ := h u hu
  have := re_cont A hy
  rw [← realAt_of hy] at this
  exact (show ContinuousAt (realAt A) u from this).continuousWithinAt

/-- A curve on the real line which starts at 0 and stays on a side is monotone. -/
theorem realAt_mono (hX : X.Simple) (h0 : X.run 0 = realPt 0) {a : ℝ} (ha : a ∈ Ioc (0 : ℝ) 1)
    (h : ∀ u ∈ Icc 0 a, ∃ x, X.run u = realPt x ∧ 0 ≤ s.sign * x) : StrictMonoOn (fun u => s.sign * realAt X u) (Icc 0 a) := by
  have h1 : ∀ u ∈ Icc 0 a, X.run u = realPt (realAt X u) := fun u hu => by
    obtain ⟨x, hx, -⟩ := h u hu; rw [realAt_of hx, hx]
  refine ContinuousOn.strictMonoOn_of_injOn_Icc ha.1.le ?_ ((continuousOn_const).mul
    (realAt_cont fun u hu => (h u hu).imp fun x hx => hx.1)) fun u hu u' hu' he => ?_
  · obtain ⟨x, hx, hx'⟩ := h a ⟨ha.1.le, le_rfl⟩
    simp only [realAt_of h0, realAt_of hx, mul_zero]; exact hx'
  · have h2 : realAt X u = realAt X u' := mul_left_cancel₀ (N7_3Fin.sign_ne s) he
    refine hX ⟨hu.1, hu.2.trans ha.2⟩ ⟨hu'.1, hu'.2.trans ha.2⟩ ?_
    rw [h1 u hu, h1 u' hu', h2]

/-- **The clock of a stage along the line.** -/
theorem exists_lin (hA : A.Simple) (hf : A.finish = pole) (h0 : 0 ≤ t₀) (h01 : t₀ < t₁) (h1 : t₁ ≤ 1) (hX : X.Simple)
    (hst : X.start = realPt 0) (htr : ∀ p ∈ X.trace, p = pole ∨ ∃ x, p = realPt x ∧ 0 ≤ s.sign * x ∧
      ∀ z ∈ v.sites s, z ∈ s.ray → s.sign * x ≤ s.sign * z)
    (hc : ContinuousOn G X.trace) (hi : InjOn G X.trace) (hG : G pole = pole) (h : X.map G = A.part t₀ t₁) :
    ∃ ξ, Lin A G s v t₀ t₁ ξ := by
  obtain ⟨φ, hφ⟩ := map_param hA h0 h01 h1 hc hi hX h
  choose! ψ hψ hψ' using fun t (ht : t ∈ Icc t₀ t₁) => hφ.surj ht
  have hrun : ∀ u ∈ Icc t₀ t₁, A.run u = G (X.run (ψ u)) := fun u hu => by rw [← hφ.run _ (hψ u hu), hψ' u hu]
  have hmem : ∀ u ∈ Icc (0 : ℝ) 1, X.run u ∈ X.trace := fun u hu => mem_image_of_mem _ hu
  have hlt : ∀ u ∈ Icc t₀ t₁, ∀ u' ∈ Icc t₀ t₁, u < u' → ψ u < ψ u' := fun u hu u' hu' huu => by
    by_contra hc
    have := hφ.mono.monotoneOn (hψ u' hu') (hψ u hu) (not_lt.1 hc)
    rw [hψ' u hu, hψ' u' hu'] at this
    exact absurd huu (not_lt.2 this)
  have hnp : ∀ u ∈ Icc t₀ t₁, u < 1 → ∀ a ∈ Icc 0 (ψ u), ∃ x, X.run a = realPt x ∧ 0 ≤ s.sign * x ∧
      ∀ z ∈ v.sites s, z ∈ s.ray → s.sign * x ≤ s.sign * z := fun u hu hu1 a ha => by
    have ha' : a ∈ Icc (0 : ℝ) 1 := ⟨ha.1, ha.2.trans (hψ u hu).2⟩
    refine (htr _ (hmem a ha')).resolve_left fun hp => ?_
    have h2 := hφ.run a ha'
    simp only [hp, hG] at h2
    have h3 : φ a ≤ u := by rw [← hψ' u hu]; exact hφ.mono.monotoneOn ha' (hψ u hu) ha.2
    have h4 : t₀ ≤ φ a := by rw [← hφ.zero]; exact hφ.mono.monotoneOn ⟨le_rfl, zero_le_one⟩ ha' ha.1
    have h5 := hA ⟨h0.trans h4, (h3.trans_lt hu1).le⟩ (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Icc (0 : ℝ) 1) (h2.trans hf.symm)
    linarith
  have hX0 : X.run 0 = realPt 0 := hst
  have hz : ψ t₀ = 0 := hφ.mono.injOn (hψ t₀ ⟨le_rfl, h01.le⟩) ⟨le_rfl, zero_le_one⟩ (by rw [hψ' t₀ ⟨le_rfl, h01.le⟩, hφ.zero])
  refine ⟨fun u => realAt X (ψ u), h0, h01, h1, ?_, fun u hu u' hu' huu hu1 => ?_, fun u hu hu1 => ?_, fun u hu hu1 => ?_⟩
  · show realAt X (ψ t₀) = 0
    rw [hz]; exact realAt_of hX0
  · have h2 := hlt u hu u' hu' huu
    have h3 : 0 < ψ u' := (hψ u hu).1.trans_lt h2
    exact realAt_mono hX hX0 ⟨h3, (hψ u' hu').2⟩ (fun a ha => (hnp u' hu' hu1 a ha).imp fun x hx => ⟨hx.1, hx.2.1⟩)
      ⟨(hψ u hu).1, h2.le⟩ ⟨h3.le, le_rfl⟩ h2
  · obtain ⟨x, hx, -⟩ := hnp u hu hu1 (ψ u) ⟨(hψ u hu).1, le_rfl⟩
    rw [hrun u hu, realAt_of hx, hx]
  · obtain ⟨x, hx, -, h3⟩ := hnp u hu hu1 (ψ u) ⟨(hψ u hu).1, le_rfl⟩
    show ∀ z ∈ v.sites s, z ∈ s.ray → s.sign * realAt X (ψ u) ≤ _
    rw [realAt_of hx]; exact h3

theorem line_simple {x y : ℝ} (h : x ≠ y) : (linePiece x y).Simple ∧ (linePiece x y).start = realPt x := by
  obtain ⟨p, hp, hpu⟩ := N43_3Fin.line_eq x y
  have hd : y - x ≠ 0 := sub_ne_zero.2 (Ne.symm h)
  rw [hp]
  refine ⟨N4_5B.simple_ofRaw fun u v e => ?_, ?_⟩
  · rw [hpu, hpu] at e
    have h1 := N43_3Fin.realPt_injective e
    exact Subtype.ext (mul_right_cancel₀ hd (by linarith))
  · rw [N4_3Rep.start_ofRaw, hpu]; simp

/-- **A monotone piece on the real line is a line piece.** -/
theorem real_line (hA : A.Simple) (h0 : 0 ≤ t₀) (h01 : t₀ < t₁) (h1 : t₁ ≤ 1) (h : ∀ u ∈ Icc t₀ t₁, ∃ y, A.run u = realPt y)
    (hm : StrictMonoOn (fun u => s.sign * realAt A u) (Icc t₀ t₁)) : A.part t₀ t₁ = linePiece (realAt A t₀) (realAt A t₁) := by
  have hr : ∀ u ∈ Icc t₀ t₁, A.run u = realPt (realAt A u) := fun u hu => by obtain ⟨y, hy⟩ := h u hu; rw [realAt_of hy, hy]
  have ha : t₀ ∈ Icc t₀ t₁ := ⟨le_rfl, h01.le⟩
  have hb : t₁ ∈ Icc t₀ t₁ := ⟨h01.le, le_rfl⟩
  have hne : realAt A t₀ ≠ realAt A t₁ := fun e => (hm ha hb h01).ne (by simp only [e])
  obtain ⟨h2, h3⟩ := line_simple hne
  have h4 := arc_eq h2 hA le_rfl one_pos le_rfl h0 h01 h1 (h3.trans (hr t₀ ha).symm) ?_
  · rw [N1_1.part_zero_one] at h4; exact h4.symm
  show (linePiece _ _).trace = _
  rw [N62_7Fin.Slit.line_trace]
  have h5 : realAt A '' Icc t₀ t₁ = uIcc (realAt A t₀) (realAt A t₁) := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨u, hu, rfl⟩
      have h6 := hm.monotoneOn ha hu hu.1
      have h7 := hm.monotoneOn hu hb hu.2
      rw [mem_uIcc]
      cases s <;> simp only [Side.sign] at h6 h7
      · right; constructor <;> linarith
      · left; constructor <;> linarith
    · have := intermediate_value_uIcc (a := t₀) (b := t₁) (f := realAt A) (by rw [uIcc_of_le h01.le]; exact realAt_cont h)
      rwa [uIcc_of_le h01.le] at this
  rw [← h5, image_image]
  exact image_congr fun u hu => (hr u hu).symm

end IGBlueprint.Lib.N59_1Fin
