import IGBlueprint.Lib.N6_3MergeGerm
import IGBlueprint.Lib.N5_2T
import IGBlueprint.Lib.N5_2W
import IGBlueprint.Lib.N5_2Y

/-!
# Node 6.3: equal-angle lines that meet share their terminal germ

IG.tex 2394-2396: "once `B` meets `A` it merges with it". Two boundary lines of one field at one
angle, from any roots, with any lifetimes. Almost surely, if both completed curves end at the
target and they meet at a finite point, their reversals lie in the same germ sets.

* `transient_all`: flow lines of an ordered flow-line word are transient (`N5_2.ae_transient`), so
  the transience input of `N5_2.ae_noMeeting_or_merge` always holds;
* `top_of_finish`: a regular completed curve that ends at the target has infinite lifetime;
* `ae_germ_of_meet`: the statement above, from IG I, Thm 1.5(ii) (`N5_2.ae_noMeeting_or_merge`)
  and `N6_3MergeGerm.germ_of_agree`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N6_3MergeLine
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N6_3

variable {Ω : Type} [MeasurableSpace Ω]

/-- **Flow lines are transient**: the transience hypothesis of `N5_2.ae_noMeeting_or_merge`
holds for every root, because flow-line words are ordered. -/
theorem transient_all {k : ℝ} (hk : 0 < k) (b : Steps) (θ : ℝ) (P : Measure Ω)
    [IsProbabilityMeasure P] (h : Ω → HField) : N5_2.Transient k b θ P h :=
  fun x _ _ hF => N5_2.ae_transient hk (N5_2.word_ordered b k x θ) hF

/-- A regular completed curve that ends at the target has infinite lifetime. -/
theorem top_of_finish {η : ℝ≥0 → ℂ} {ζ : ℝ≥0∞} (hr : N5_2.Regular η ζ)
    (hf : (completedTrace η ζ).finish = pole) : ζ = ⊤ := by
  by_contra hne
  have e1 : (completedTrace η ζ).finish = N5_2.ctFun η ζ 1 := by
    show (Curve.ofRaw (Classical.epsilon fun p : RawCurve =>
      ∀ u : unitInterval, p u = N5_2.ctFun η ζ u)).finish = _
    rw [N4_3Rep.finish_ofRaw]
    exact N1_2.ofFun_spec (N5_2.continuousOn_ctFun hr) 1
  rw [e1, ← ENNReal.coe_toNNReal hne, N5_2.ctFun_fin_one] at hf
  exact OnePoint.coe_ne_infty _ hf

/-- **Equal-angle lines that meet share their terminal germ.** Almost surely, if both completed
curves end at the target and meet at a finite point, their reversals lie in the same germ
sets. -/
theorem ae_germ_of_meet {P : Measure Ω} [IsProbabilityMeasure P] {k u v θ : ℝ}
    (hk : flowing k) {b : Steps} (hb : b.valid) {h : Ω → HField}
    (hh : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes)
    {A B : Ω → Curve} (hA : BoundaryLine k b u θ P h A) (hB : BoundaryLine k b v θ P h B) :
    ∀ᵐ ω ∂P, (A ω).finish = pole → (B ω).finish = pole → ¬ NoMeeting (A ω) (B ω) →
      ∀ G : Set Curve, Germ stubSeq G → ((A ω).rev ∈ G ↔ (B ω).rev ∈ G) := by
  obtain ⟨η₁, η₂, ζ₁, ζ₂, h₁, h₂, hae⟩ :=
    N5_2.ae_noMeeting_or_merge hk hb hh (transient_all hk.1 b θ P h) hA hB
  filter_upwards [hae, N5_2.ae_continuousOn h₁, N5_2.ae_continuousOn h₂,
    N5_2.ae_transient hk.1 (N5_2.word_ordered b k u θ) h₁,
    N5_2.ae_transient hk.1 (N5_2.word_ordered b k v θ) h₂] with
    ω hω c1 c2 t1 t2 hfA hfB hmeet G hG
  obtain ⟨eA, eB, hor⟩ := hω
  have hr₁ : N5_2.Regular (η₁ ω) (ζ₁ ω) := ⟨c1, t1⟩
  have hr₂ : N5_2.Regular (η₂ ω) (ζ₂ ω) := ⟨c2, t2⟩
  rw [eA] at hfA
  rw [eB] at hfB
  have hz₁ := top_of_finish hr₁ hfA
  have hz₂ := top_of_finish hr₂ hfB
  rcases hor with hno | ⟨s, t, -, -, -, hag⟩
  · exact absurd hno hmeet
  · rw [eA, eB, hz₁, hz₂]
    rw [hz₁, hz₂] at hag
    rw [hz₁] at hr₁
    rw [hz₂] at hr₂
    exact N6_3MergeGerm.germ_of_agree hr₁ hr₂ hag G hG

end IGBlueprint.Lib.N6_3MergeLine
