import IGBlueprint.Lib.N79_1FedSndPts
import IGBlueprint.Lib.N79_1FedFre
import IGBlueprint.Lib.N79_1ForceTip

/-!
# Node 79.1: the second line has no repeated contacts

`MarkFree` (open part): the lifted path of the word `forceWord w v α β` meets the circle only at angles strictly between `w - 2π` and `w`. At the tip mark `w` the weights add up to
`α + 2 > 0` on one side and to `β + 2 > 0` on the other one, more than `avoid q = q/2 - 2 < 0`, so the path never reaches the mark or a point beyond it.

`second_window`: the contacts of the second line are at heights between `I.driver` and `I.driver + 2π`. This is one open turn, so no two contacts are over the same point of the
annulus (`second_fresh`). So `followsEdgeAt_true`: `FollowsEdgeAt true` needs only the start, the fresh contacts and `MarkFree`. In particular the followed line in a disk
(`DiskFollowStep`) and all that is about repeated contacts are not needed for the second line.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1FedSnd

open IGBlueprint IGBlueprint.QLines IGBlueprint.Lib.N79_1F
open IGBlueprint.Lib.N79_1Fed (Fresh hgtA Rp edge_val base_re)
open IGBlueprint.Lib.N23_1 (radialCoverTip)
open IGBlueprint.Lib.N23_1Fin (AllGen)

/-- **Open part: the path of the second line stays off the tip mark.** -/
def MarkFree : Prop := ∀ q α β w v : ℝ, flowing q → -2 < α → -2 < β → w - v ∈ Ioo 0 (2 * π) →
  ∀ᵐ r ∂radial q 0 (forceWord w v α β), ∀ t : ℝ≥0, 0 < t → (radialCoverTip r.W t).im = 0 → (radialCoverTip r.W t).re ∈ Ioo (w - 2 * π) w

variable {p : PairParameters} {I : AnnularCut} {x : ℝ} {s : Bool} {r : Radial} {A : Curve}

theorem RefLineAt.path (h : RefLineAt I x r s A) : ∃ τ Pt, Rp I x r A τ Pt := by
  obtain ⟨-, -, -, -, -, -, -, τ, hτ, Pt, a1, a2, a3, a4, -, a6⟩ := h
  exact ⟨τ, Pt, hτ, a1, a2, fun u hu => (a3 u hu).1, fun u hu => (a3 u hu).2, a4, a6⟩

/-- **The heights of the contacts**, for one path. -/
theorem window_of (hI : I.marked) (hs : I.separated) (ht : TipRead I) (hA : AllGen r.W) (hc : Continuous (radialCoverTip r.W))
    (he : ∀ t : ℝ≥0, Complex.exp (Complex.I * radialCoverTip r.W t) = radialTip r.W t)
    (hm : ∀ t : ℝ≥0, 0 < t → (radialCoverTip r.W t).im = 0 → (radialCoverTip r.W t).re ∈ Ioo ((refRay I).w I.time - 2 * π) ((refRay I).w I.time))
    (hl : RefLineAt I x r true A) {t : ℝ} (htt : t ∈ Ico (0:ℝ) 1) (hb : A.run t ∈ I.base) : hgtA A t ∈ Ioo I.driver (I.driver + 2 * π) := by
  obtain ⟨α, -, hanti, hper, hd, -, -, ⟨-, -, -, -, hα⟩, -⟩ := ref_data hI ht
  have hst : A.run 0 = pt ((I.force : ℂ) * Complex.I) := hl.2.1
  rcases htt.1.eq_or_lt with h0 | h0
  · have h1 : I.force - I.driver ∈ Ioo 0 (2 * π) := hs
    have h2 : hgtA A t = I.force := by unfold hgtA; rw [← h0, hst]; simp [value]
    rw [h2]; exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  obtain ⟨τ, Pt, hP⟩ := hl.path
  obtain ⟨φ, hφ⟩ := hP.clock
  have hmt : t ∈ unitInterval := ⟨htt.1, htt.2.le⟩
  have h1 := hφ ⟨t, hmt⟩
  set u : ℝ≥0 := (φ ⟨t, hmt⟩ : ℝ).toNNReal * τ with hu
  have huτ : u ≤ τ := (hP.mul_le (φ ⟨t, hmt⟩).2).2
  have hre : (Pt u).re = 0 := base_re (I := I) (h1 ▸ hb)
  have h2 := edge_val hA hc he hα hP huτ hre
  have hu0 : 0 < u := by
    rw [pos_iff_ne_zero]; intro e
    have h3 := hφ ⟨0, ⟨le_rfl, zero_le_one⟩⟩
    rw [IGBlueprint.Lib.N46_1.iso_zero, Real.toNNReal_zero, zero_mul] at h3
    rw [e, ← h3] at h1
    exact h0.ne' (hl.1 hmt ⟨le_rfl, zero_le_one⟩ h1)
  have h3 := hm u hu0 (by rw [h2]; exact Complex.ofReal_im _)
  rw [h2, Complex.ofReal_re, ← hd, ← hper] at h3
  have h4 : hgtA A t = (Pt u).im := by unfold hgtA; rw [h1]; rfl
  rw [h4]
  exact ⟨hanti.lt_iff_gt.1 h3.2, hanti.lt_iff_gt.1 h3.1⟩

/-- **The contacts of the second line are in one open turn.** -/
theorem second_window (h : MarkFree) : InRefsAt true fun _ I _ _ A => ∀ t ∈ Ico (0:ℝ) 1, A.run t ∈ I.base → hgtA A t ∈ Ioo I.driver (I.driver + 2 * π) := by
  intro p I hp hI hs ht x hx L hL
  have h1 := (ref_force_mem hI ht).2 hs
  have hg : (refRay I).w I.time - refForce I ∈ Ioo 0 (2 * π) := ⟨by linarith [h1.2], by linarith [h1.1]⟩
  obtain ⟨hr, hl⟩ := weights_gt p hp
  have key : ∀ᵐ y ∂L (refWordAt p I true), (AllGen y.1.W ∧ Continuous (radialCoverTip y.1.W) ∧ Function.Injective (radialCoverTip y.1.W) ∧
      (∀ t : ℝ≥0, Complex.exp (Complex.I * radialCoverTip y.1.W t) = radialTip y.1.W t) ∧ Tendsto (radialTip y.1.W) atTop (𝓝 0) ∧ y.1.W 0 = refForce I) ∧
      ∀ t : ℝ≥0, 0 < t → (radialCoverTip y.1.W t).im = 0 → (radialCoverTip y.1.W t).re ∈ Ioo ((refRay I).w I.time - 2 * π) ((refRay I).w I.time) := by
    refine ae_of_ae_map (f := Prod.fst) measurable_fst.aemeasurable (p := fun r : Radial => (AllGen r.W ∧ Continuous (radialCoverTip r.W) ∧
      Function.Injective (radialCoverTip r.W) ∧ (∀ t : ℝ≥0, Complex.exp (Complex.I * radialCoverTip r.W t) = radialTip r.W t) ∧
      Tendsto (radialTip r.W) atTop (𝓝 0) ∧ r.W 0 = refForce I) ∧
      ∀ t : ℝ≥0, 0 < t → (radialCoverTip r.W t).im = 0 → (radialCoverTip r.W t).re ∈ Ioo ((refRay I).w I.time - 2 * π) ((refRay I).w I.time)) ?_
    rw [(hL.2 _ (refWordAt_ordered p I hp hI hs ht true)).1.1, zero_div]
    exact (ae_forceWord hp.1 hr hl ⟨hg.1.le, hg.2.le⟩).and (h _ _ _ _ _ hp.1 hr hl hg)
  filter_upwards [key] with y hy A hA _ _ t htt hb
  exact window_of hI hs ht hy.1.1 hy.1.2.1 hy.1.2.2.2.1 hy.2 hA htt hb

/-- **All contacts of a line with this property are fresh.** -/
theorem fresh_of_window (hl : RefLineAt I x r s A) (hw : ∀ t ∈ Ico (0:ℝ) 1, A.run t ∈ I.base → hgtA A t ∈ Ioo I.driver (I.driver + 2 * π))
    {t : ℝ} (ht : t ∈ Ico (0:ℝ) 1) (hb : A.run t ∈ I.base) : Fresh A t := by
  intro t' ht' k e
  have ht1 : t' ∈ Ico (0:ℝ) 1 := ⟨ht'.1, ht'.2.trans ht.2⟩
  have hbv : A.run t = pt (value (A.run t)) := by obtain ⟨w, -, e'⟩ := hb; rw [← e']; rfl
  have hb' : A.run t' ∈ I.base := by
    obtain ⟨w, hw', e'⟩ := hb
    rw [e]
    refine ⟨_, ?_, rfl⟩
    rw [← e']
    show (w + (k * (2 * π) : ℝ) * Complex.I).re = 0
    have : w.re = 0 := hw'
    simp [this]
  have h1 := hw t ht hb
  have h2 := hw t' ht1 hb'
  have h3 : hgtA A t' = hgtA A t + k * (2 * π) := by
    unfold hgtA; rw [e]
    show (value (A.run t) + (k * (2 * π) : ℝ) * Complex.I).im = _
    simp
  have hk : k = 0 := by
    have hpi := Real.two_pi_pos
    have a1 : (k : ℝ) < 1 := by by_contra hn; nlinarith [h1.1, h2.2]
    have a2 : (-1 : ℝ) < k := by by_contra hn; nlinarith [h1.2, h2.1]
    have a3 : k < 1 := by exact_mod_cast a1
    have a4 : -1 < k := by exact_mod_cast a2
    omega
  rw [hk] at e
  have h4 : A.run t' = A.run t := by rw [e, hbv]; simp [value]
  exact ht'.2.ne (hl.1 ⟨ht1.1, ht1.2.le⟩ ⟨ht.1, ht.2.le⟩ h4)

/-- **The contacts of the second line are fresh.** -/
theorem second_fresh (h : MarkFree) : InRefsAt true fun _ I _ _ A => ∀ t ∈ Ico (0:ℝ) 1, A.run t ∈ I.base → Fresh A t := by
  intro p I hp hI hs ht x hx L hL
  filter_upwards [second_window h p I hp hI hs ht x hx L hL] with y hy A hA h hh t htt hb
  exact fresh_of_window hA (hy A hA h hh) htt hb

/-- **`FollowsEdgeAt true`** from the start, the fresh contacts and `MarkFree`. -/
theorem followsEdgeAt_true (h0 : ZeroAt true) (h1 : FreshAt true) (h2 : MarkFree) : FollowsEdgeAt true := by
  intro p I hp hI hs ht x hx L hL
  filter_upwards [h0 1 one_pos p I hp hI hs ht x hx L hL, h1 1 one_pos p I hp hI hs ht x hx L hL, second_fresh h2 p I hp hI hs ht x hx L hL]
    with y z0 z1 z2 A hA h hh t htt hb
  have key : EdgeAtS true p I h A t 1 := by
    rcases htt.1.eq_or_lt with e | ht0
    · rw [← e] at hb ⊢; exact z0 A hA h hh hb
    · exact z1 A hA h hh t ⟨ht0, htt.2⟩ hb (z2 A hA h hh t htt hb)
  obtain ⟨c, ε, y', a, b, a1, a2, -, a4⟩ := key
  exact ⟨c, ε, y', a, b, a1, a2, a4⟩

end IGBlueprint.Lib.N79_1FedSnd
