import IGBlueprint.Lib.N72_11FinDefs

/-!
# Node 72.11: the interval, read from a pole next to the pole of the comparison

`reread_right`, `reread_left`: two charts `f`, `g` of the disk from the same opening, with the poles `e₀` and `e₁`. The pole `e₁` lies between
the far end of the interval and `e₀`. Then the interval is an interval on the same ray for `g`, and what lies behind its near end for `g`
lies behind its near end for `f`.
-/

set_option autoImplicit false
noncomputable section

open Set

namespace IGBlueprint.Lib.N72_11Fin

open IGBlueprint IGBlueprint.Lib

/-- The interval `(a,b)` of the chart `f` on the ray `s` of the chart `g`, behind `q`, where the sum of `w` is `c`. -/
def Reread (f g : SphereMap) (w : Word) (s : Side) (a b c : ℝ) : Prop :=
  ∃ q : ℝ, 0 ≤ q ∧ (∀ r, q < r → w.cum s r = c) ∧
    (∀ y ∈ Ioo a b, ∃ y' ∈ s.ray, q < |y'| ∧ f (realPt y) = g (realPt y')) ∧
    ∀ u v, a ≤ u → u < v → v ≤ b → ∃ u' v', u' < v' ∧ ∀ y' ∈ Ioo u' v', (y' ∈ s.ray ∧ q < |y'|) ∧ ∃ y ∈ Ioo u v, f (realPt y) = g (realPt y')

theorem mem_right {y : ℝ} : y ∈ Side.right.ray ↔ 0 < y := by simp [Side.ray, Side.sign]

theorem mem_left {y : ℝ} : y ∈ Side.left.ray ↔ y < 0 := by simp [Side.ray, Side.sign]

variable {f g : SphereMap} {e₀ e₁ : ℝ} {θ₀ θ₁ : ℝ → ℝ} {w : Word} {a b c : ℝ}

theorem reread_right (hf : Turn f e₀ θ₀) (hg : Turn g e₁ θ₁) (ha : 0 < a) (hab : a < b) (h : e₁ ∈ Ioo (θ₀ b) e₀)
    (hc : ∀ y > 0, ∀ y' > a, θ₁ y = θ₀ y' → w.cum .right |y| = c) : Reread f g w .right a b c := by
  have hb := ha.trans hab
  have hin : ∀ y > 0, y ≤ b → θ₀ y ∈ Ioo 0 e₁ := fun y hy hyb =>
    ⟨(hf.mem y hy.ne').1.1, ((hf.monoR.le_iff_le hy hb).2 hyb).trans_lt h.1⟩
  have hout : ∀ y > 0, ∃ y' > 0, θ₀ y' = θ₁ y := fun y hy => hf.surjR _ ⟨(hg.mem y hy.ne').1.1, (hg.right y hy).trans h.2⟩
  obtain ⟨q, hq, hqa⟩ := hg.surjR _ (hin a ha hab.le)
  refine ⟨q, hq.le, fun r hr => ?_, fun y hy => ?_, fun u v hu huv hv => ?_⟩
  · obtain ⟨y', h2, h3⟩ := hout r (hq.trans hr)
    have h4 : θ₀ a < θ₀ y' := by rw [h3, ← hqa]; exact hg.monoR hq (hq.trans hr) hr
    have h5 := hc r (hq.trans hr) y' ((hf.monoR.lt_iff_lt ha h2).1 h4) h3.symm
    rwa [abs_of_pos (hq.trans hr)] at h5
  · have hy0 := ha.trans hy.1
    obtain ⟨y', h2, h3⟩ := hg.surjR _ (hin y hy0 hy.2.le)
    refine ⟨y', mem_right.2 h2, ?_, by rw [(hf.mem y hy0.ne').2, (hg.mem y' h2.ne').2, h3]⟩
    rw [abs_of_pos h2]
    refine (hg.monoR.lt_iff_lt hq h2).1 ?_
    rw [hqa, h3]; exact hf.monoR ha hy0 hy.1
  · have hu0 := ha.trans_le hu
    have hv0 := hu0.trans huv
    obtain ⟨u', hu1, hu2⟩ := hg.surjR _ (hin u hu0 (huv.le.trans hv))
    obtain ⟨v', hv1, hv2⟩ := hg.surjR _ (hin v hv0 hv)
    refine ⟨u', v', (hg.monoR.lt_iff_lt hu1 hv1).1 (by rw [hu2, hv2]; exact hf.monoR hu0 hv0 huv), fun y' hy' => ?_⟩
    have hy0 : 0 < y' := hu1.trans hy'.1
    refine ⟨⟨mem_right.2 hy0, ?_⟩, ?_⟩
    · rw [abs_of_pos hy0]
      refine lt_of_le_of_lt ((hg.monoR.le_iff_le hq hu1).1 ?_) hy'.1
      rw [hqa, hu2]; exact (hf.monoR.le_iff_le ha hu0).2 hu
    · obtain ⟨y, h2, h3⟩ := hout y' hy0
      refine ⟨y, ⟨(hf.monoR.lt_iff_lt hu0 h2).1 ?_, (hf.monoR.lt_iff_lt h2 hv0).1 ?_⟩, by
        rw [(hf.mem y h2.ne').2, (hg.mem y' hy0.ne').2, h3]⟩
      · rw [h3, ← hu2]; exact hg.monoR hu1 hy0 hy'.1
      · rw [h3, ← hv2]; exact hg.monoR hy0 hv1 hy'.2

theorem reread_left (hf : Turn f e₀ θ₀) (hg : Turn g e₁ θ₁) (hb : b < 0) (hab : a < b) (h : e₁ ∈ Ioo e₀ (θ₀ a))
    (hc : ∀ y < 0, ∀ y' < b, θ₁ y = θ₀ y' → w.cum .left |y| = c) : Reread f g w .left a b c := by
  have ha := hab.trans hb
  have hin : ∀ y < 0, a ≤ y → θ₀ y ∈ Ioo e₁ fullTurn := fun y hy hya =>
    ⟨h.2.trans_le ((hf.monoL.le_iff_le ha hy).2 hya), (hf.mem y hy.ne).1.2⟩
  have hout : ∀ y < 0, ∃ y' < 0, θ₀ y' = θ₁ y := fun y hy => hf.surjL _ ⟨h.1.trans (hg.left y hy), (hg.mem y hy.ne).1.2⟩
  obtain ⟨q, hq, hqb⟩ := hg.surjL _ (hin b hb hab.le)
  refine ⟨-q, (neg_pos.2 hq).le, fun r hr => ?_, fun y hy => ?_, fun u v hu huv hv => ?_⟩
  · have hr0 : -r < 0 := by linarith
    obtain ⟨y', h2, h3⟩ := hout (-r) hr0
    have h4 : θ₀ y' < θ₀ b := by rw [h3, ← hqb]; exact hg.monoL hr0 hq (by linarith)
    have h5 := hc (-r) hr0 y' ((hf.monoL.lt_iff_lt h2 hb).1 h4) h3.symm
    rwa [abs_of_neg hr0, neg_neg] at h5
  · have hy0 := hy.2.trans hb
    obtain ⟨y', h2, h3⟩ := hg.surjL _ (hin y hy0 hy.1.le)
    refine ⟨y', mem_left.2 h2, ?_, by rw [(hf.mem y hy0.ne).2, (hg.mem y' h2.ne).2, h3]⟩
    rw [abs_of_neg h2]
    refine neg_lt_neg ((hg.monoL.lt_iff_lt h2 hq).1 ?_)
    rw [hqb, h3]; exact hf.monoL hy0 hb hy.2
  · have hv0 := hv.trans_lt hb
    have hu0 := huv.trans hv0
    obtain ⟨u', hu1, hu2⟩ := hg.surjL _ (hin u hu0 hu)
    obtain ⟨v', hv1, hv2⟩ := hg.surjL _ (hin v hv0 (hu.trans huv.le))
    refine ⟨u', v', (hg.monoL.lt_iff_lt hu1 hv1).1 (by rw [hu2, hv2]; exact hf.monoL hu0 hv0 huv), fun y' hy' => ?_⟩
    have hy0 : y' < 0 := hy'.2.trans hv1
    refine ⟨⟨mem_left.2 hy0, ?_⟩, ?_⟩
    · rw [abs_of_neg hy0]
      refine neg_lt_neg (hy'.2.trans_le ((hg.monoL.le_iff_le hv1 hq).1 ?_))
      rw [hqb, hv2]; exact (hf.monoL.le_iff_le hv0 hb).2 hv
    · obtain ⟨y, h2, h3⟩ := hout y' hy0
      refine ⟨y, ⟨(hf.monoL.lt_iff_lt hu0 h2).1 ?_, (hf.monoL.lt_iff_lt h2 hv0).1 ?_⟩, by
        rw [(hf.mem y h2.ne).2, (hg.mem y' hy0.ne).2, h3]⟩
      · rw [h3, ← hu2]; exact hg.monoL hu1 hy0 hy'.1
      · rw [h3, ← hv2]; exact hg.monoL hy0 hv1 hy'.2

end IGBlueprint.Lib.N72_11Fin
