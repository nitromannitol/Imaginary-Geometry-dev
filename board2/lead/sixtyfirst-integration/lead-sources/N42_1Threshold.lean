import IGBlueprint.Lib.N2_8Transfer
import IGBlueprint.Lib.N61_1B
import InteractingSLE.Spec.Supplement.SB2VrRad
import InteractingSLE.Spec.Supplement.SB2VrVis

/-! The exact lifetime criterion at closed real contacts of arbitrary
labelled force words. A strictly alive positive-time contact has outward
weight above −2; a finite natural stop has outward weight at most −2. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N42_1Threshold

open InteractingSLE Theorem14.SB

/-- The left cumulative uses the original signed real coordinate. -/
theorem left_read {w : Word} (hw : w.ordered) {x : ℝ} (hx : x ≤ 0) :
    Vq.wL w.xL w.ρL x = w.cum .left |x| := by
  unfold Vq.wL
  rw [Finset.sum_filter]
  change (∑ i : Fin w.left.length, if x ≤ w.xL i then w.ρL i else 0) =
    ∑ i : Fin w.left.length, if |w.xL i| ≤ |x| then w.ρL i else 0
  simp_rw [abs_of_nonpos hx,abs_of_nonpos (hw.2.1 _),neg_le_neg_iff]

/-- The right cumulative uses the original positive coordinate. -/
theorem right_read {w : Word} (hw : w.ordered) {x : ℝ} (hx : 0 ≤ x) :
    Vq.wR w.xR w.ρR x = w.cum .right |x| := by
  unfold Vq.wR
  rw [Finset.sum_filter]
  change (∑ i : Fin w.right.length, if w.xR i ≤ x then w.ρR i else 0) =
    ∑ i : Fin w.right.length, if |w.xR i| ≤ |x| then w.ρR i else 0
  simp_rw [abs_of_nonneg hx,abs_of_nonneg (hw.2.2.2 _)]

/-- At any nonzero real point the upstream bad set reads exactly the
frozen word's cumulative on its side. -/
theorem bad_iff {w : Word} (hw : w.ordered) {s : Side} {x : ℝ} (hx : x ∈ s.ray) :
    Vq.IsBadPoint w.xL w.xR w.ρL w.ρR (x:ℂ) ↔ w.cum s |x| ≤ -2 := by
  cases s with
  | left =>
    have h : x < 0 := by simpa [Side.ray,Side.sign] using hx
    simp only [Vq.IsBadPoint,Complex.ofReal_im,Complex.ofReal_re,true_and]
    rw [left_read hw h.le]
    simp [not_le.2 h,h.le]
  | right =>
    have h : 0 < x := by simpa [Side.ray,Side.sign] using hx
    simp only [Vq.IsBadPoint,Complex.ofReal_im,Complex.ofReal_re,true_and]
    rw [right_read hw h.le]
    simp [not_le.2 h,h.le]

/-- The ready word yields a strictly positive lifetime on an actual run.
Every real visit is strictly above the threshold before that lifetime;
when the lifetime is finite, the terminal point lies on the real line
and its own outward cumulative is at most −2. -/
theorem ae_threshold_read {k : ℝ} (hk : flowing k) {w : Word} (hw : w.ready)
    {e : Experiment} {X : e.space → Stage} (hR : Runs k w e.law X) :
    ∀ᵐ ω ∂e.law, 0 < (X ω).life ∧
      (∀ t : ℝ≥0, (t:ℝ≥0∞) < (X ω).life → ∀ (s : Side) (x : ℝ), x ∈ s.ray →
        (X ω).η t = (x:ℂ) → -2 < w.cum s |x|) ∧
      ((X ω).life ≠ ⊤ → ∃ (s : Side) (x : ℝ), x ∈ s.ray ∧ (X ω).η (X ω).life.toNNReal = (x:ℂ) ∧
        w.cum s |x| ≤ -2) := by
  have hI := N2_8.ae_inj_of_runs hk.1 hk.2 hw.1 hR
  obtain ⟨-,⟨F,B,-,hE⟩,hae⟩ := hR
  filter_upwards [hI,hae,hE.2.2.2.2,hE.1.1.cont] with ω hi hg hp hb
  have hp0 : 0 < (X ω).life := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hzero, -⟩ := hp
    exact pos_iff_ne_zero.2 fun hz => hw.2 (hzero hz)
  refine ⟨hp0,?_,?_⟩
  · intro t ht s x hs he
    by_contra! hbad
    have hn : (x:ℂ) ≠ 0 := by
      intro hz
      have hz' : x=0 := by exact_mod_cast hz
      subst x
      cases s <;> simp [Side.ray,Side.sign] at hs
    exact (Vr.trace_ne_of_bad hp hg.2.1 ht ((bad_iff hw.1 hs).2 hbad) hn) he
  · intro hfin
    let T := (X ω).life.toNNReal
    have hTl : (T:ℝ≥0∞) = (X ω).life := ENNReal.coe_toNNReal hfin
    have hT : 0 < T := by
      change (0:ℝ≥0) < T
      exact ENNReal.coe_lt_coe.1 (by rw [hTl]; exact hp0)
    have hBad : Vq.IsBadPoint w.xL w.xR w.ρL w.ρR ((X ω).η T) := by
      apply Vr.tip_bad_of_isGeneratingTrace hT (β := fun t => B t ω)
      · rw [hTl]; exact hp
      · rw [hTl]; exact hg.2.1
      · exact hb.continuousAt
    have htipne : (X ω).η T ≠ 0 := by
      intro hz
      have he := hi (le_of_eq hTl) (show (0:ℝ≥0∞) ≤ (X ω).life from bot_le) (hz.trans hg.2.1.1.symm)
      exact hT.ne' he
    let x := ((X ω).η T).re
    have he : (X ω).η T = (x:ℂ) := Complex.ext (by simp [x]) (by simp [hBad.1])
    have hx : x ≠ 0 := fun h => htipne (by rw [he,h,Complex.ofReal_zero])
    rcases lt_or_gt_of_ne hx with h | h
    · have hs : x ∈ Side.left.ray := by simp [Side.ray,Side.sign]; linarith
      refine ⟨.left,x,hs,he,(bad_iff hw.1 hs).1 ?_⟩
      rwa [← he]
    · have hs : x ∈ Side.right.ray := by simpa [Side.ray,Side.sign] using h
      refine ⟨.right,x,hs,he,(bad_iff hw.1 hs).1 ?_⟩
      rwa [← he]

end IGBlueprint.Lib.N42_1Threshold

#print axioms IGBlueprint.Lib.N42_1Threshold.bad_iff
#print axioms IGBlueprint.Lib.N42_1Threshold.ae_threshold_read
