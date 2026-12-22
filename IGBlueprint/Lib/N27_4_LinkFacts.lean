import IGBlueprint.Lib.N29_3
import IGBlueprint.Lib.N2_5Stage
import IGBlueprint.Lib.N29_2ChartPullback
import IGBlueprint.Lib.N25_2FieldBasics
import IGBlueprint.Lib.N27_4CapBoundary
import IGBlueprint.Lib.N27_4RefData
import IGBlueprint.Lib.N27_4_CutData

/-! Small facts about tips, charts and visible fields used by the reference supply (Node 27.4). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

/-! ### Small facts for the links -/
theorem sel_left {α : Type} (a b : α) : Side.select .left a b = a := if_pos rfl

theorem sel_right {α : Type} (a b : α) : Side.select .right a b = b := if_neg (by decide)

theorem ordered_select {k : ℝ} {e : Side} {g : GatePair} (hg : g.ordered k e) :
    e.select g.y g.x < e.select g.x g.y := by
  have h := hg.2.1
  cases e
  · rw [sel_left, sel_left]
    simp only [Side.sign] at h
    linarith
  · rw [sel_right, sel_right]
    simp only [Side.sign] at h
    linarith

theorem link_tip {B : Set ℂ} {ψ : ℂ → ℂ} {l m : ℝ} {p : ℂ}
    (hc : ContinuousOn ψ QuantumZipper.Hbar) (hb : MapsTo ψ H (H \ B))
    (hi : ∀ w ∈ H, ConformalImage.mapOut B (ψ w) = w) (hl : ψ (l : ℂ) = p)
    (ht : Tendsto (ConformalImage.mapOut B) (𝓝[H \ B] p) (𝓝 (m : ℂ))) : l = m := by
  haveI : (𝓝[H] (l : ℂ)).NeBot :=
    N27_4CapBoundary.neBot_nhdsWithin_H (by rw [Complex.ofReal_im])
  have hlm : (l : ℂ) ∈ QuantumZipper.Hbar := by
    change 0 ≤ (l : ℂ).im
    rw [Complex.ofReal_im]
  have h1 : Tendsto ψ (𝓝[H] (l : ℂ)) (𝓝[H \ B] p) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun w hw => hb hw⟩
    rw [← hl]
    exact (hc _ hlm).tendsto.mono_left (nhdsWithin_mono _ QuantumZipper.H_subset_Hbar)
  have h2 : Tendsto (ConformalImage.mapOut B ∘ ψ) (𝓝[H] (l : ℂ)) (𝓝 (m : ℂ)) := ht.comp h1
  have h3 : Tendsto (ConformalImage.mapOut B ∘ ψ) (𝓝[H] (l : ℂ)) (𝓝 (l : ℂ)) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).congr'
      (eventually_mem_nhdsWithin.mono fun w hw => (hi w hw).symm)
  exact Complex.ofReal_injective (tendsto_nhds_unique h3 h2)

theorem link_chart {B : Set ℂ} {ψ F : ℂ → ℂ} {c d : ℝ} (hψ : BijOn ψ H (H \ B))
    (hi : ∀ w ∈ H, ConformalImage.mapOut B (ψ w) = w) (hF : MapsTo F H (H \ B))
    (h1 : ∀ z ∈ H, ConformalImage.mapOut B (F z) = (c : ℂ) * z + (d : ℂ)) :
    ∀ z ∈ H, F z = ψ ((c : ℂ) * z + (d : ℂ)) := by
  intro z hz
  obtain ⟨w, hw, hwf⟩ := hψ.surjOn (hF hz)
  have g2 : ConformalImage.mapOut B (F z) = w := by
    rw [← hwf]
    exact hi w hw
  rw [← h1 z hz, g2]
  exact hwf.symm

theorem link_tendsto {ψ F : ℂ → ℂ} {c d x l : ℝ} {p : ℂ} (hc : 0 < c)
    (hψ : ContinuousOn ψ QuantumZipper.Hbar)
    (h : ∀ z ∈ H, F z = ψ ((c : ℂ) * z + (d : ℂ))) (hl : c * x + d = l) (hp : ψ (l : ℂ) = p) :
    Tendsto F (𝓝[H] (x : ℂ)) (𝓝 p) := by
  have hlm : (l : ℂ) ∈ QuantumZipper.Hbar := by
    change 0 ≤ (l : ℂ).im
    rw [Complex.ofReal_im]
  have hcont : Continuous fun z : ℂ => (c : ℂ) * z + (d : ℂ) :=
    (continuous_const.mul continuous_id).add continuous_const
  have h2 : Tendsto (fun z : ℂ => (c : ℂ) * z + (d : ℂ)) (𝓝[H] (x : ℂ))
      (𝓝 ((c : ℂ) * (x : ℂ) + (d : ℂ))) := (hcont.tendsto (x : ℂ)).mono_left nhdsWithin_le_nhds
  have h3 : (c : ℂ) * (x : ℂ) + (d : ℂ) = (l : ℂ) := by
    rw [← hl, Complex.ofReal_add, Complex.ofReal_mul]
  rw [h3] at h2
  have h1 : Tendsto (fun z : ℂ => (c : ℂ) * z + (d : ℂ)) (𝓝[H] (x : ℂ))
      (𝓝[QuantumZipper.Hbar] (l : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨h2, eventually_mem_nhdsWithin.mono fun z hz => ?_⟩
    change 0 ≤ ((c : ℂ) * z + (d : ℂ)).im
    rw [Complex.add_im, Complex.im_ofReal_mul, Complex.ofReal_im, add_zero]
    exact (mul_pos hc hz).le
  have h4 : Tendsto (ψ ∘ fun z : ℂ => (c : ℂ) * z + (d : ℂ)) (𝓝[H] (x : ℂ)) (𝓝 (ψ (l : ℂ))) :=
    (hψ (l : ℂ) hlm).tendsto.comp h1
  rw [hp] at h4
  exact h4.congr' (eventually_mem_nhdsWithin.mono fun z hz => (h z hz).symm)

theorem link_hull {a : Stage} (ha : InnerStage a) (s : ℝ≥0) : IsHPHull (fillH (a.track s)) :=
  N29_3.isHPHull (N2_5.continuous_eta_of_generated ha.1) ha.1.1.1 s

theorem link_shift {x u t : ℝ} (h : t = u + x) :
    Tendsto (fun z : ℂ => z + (x : ℂ)) (𝓝[H] (u : ℂ)) (𝓝[H] (t : ℂ)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun z hz => ?_⟩
  · have hc : Continuous fun z : ℂ => z + (x : ℂ) := by fun_prop
    refine (hc.tendsto' (u : ℂ) (t : ℂ) ?_).mono_left nhdsWithin_le_nhds
    rw [h, Complex.ofReal_add]
  · change 0 < (z + (x : ℂ)).im
    rw [Complex.add_im, Complex.ofReal_im, add_zero]
    exact hz

theorem link_indicator {E : Type} [MeasurableSpace E] [Zero E] {G : Set HField}
    (hg : MeasurableSet G) (F : HField → E) (hF : Measurable fun w : G => F w.val) :
    Measurable (G.indicator F) := by
  refine measurable_of_restrict_of_restrict_compl hg ?_ ?_
  · have e : G.domRestrict (G.indicator F) = fun w : G => F w.val :=
      funext fun w => indicator_of_mem w.2 F
    rw [e]
    exact hF
  · have e : Gᶜ.domRestrict (G.indicator F) = fun _ => 0 :=
      funext fun w => indicator_of_notMem w.2 F
    rw [e]
    exact measurable_const

theorem link_visible {G : Set HField} {W : Window} (hW : points W ⊆ H) {f : HField → ℂ → ℂ}
    {α : HField → ℂ → ℝ} (h1 : ∀ w : G, DifferentiableOn ℂ (f w.val) H)
    (h2 : ∀ w : G, InjOn (f w.val) H) (h3 : ∀ w : G, MapsTo (f w.val) H H)
    (h4 : ∀ w : G, ContinuousOn (α w.val) H) (q1 : ∀ z ∈ H, Measurable fun w : G => f w.val z)
    (q2 : ∀ z ∈ H, Measurable fun w : G => α w.val z) (σ c : ℝ) :
    Measurable fun w : G => coordField W (f w.val) (α w.val) σ (shift w.val c) := by
  have h5 : Measurable fun q : Fld hWin × G =>
      pullAdd W (f q.2.val) (fun z => -σ * α q.2.val z) q.1 :=
    N29_2.measurable_pullAdd_chartFamily (U := hWin) (V := W) (fun w : G => f w.val)
      (fun w z => -σ * α w.val z) (fun w => (h1 w).mono hW) (fun w => (h2 w).mono hW)
      (fun w z hz => h3 w (hW hz)) (fun z hz => q1 z (hW hz))
      (fun w => continuousOn_const.mul ((h4 w).mono hW))
      (fun z hz => (q2 z (hW hz)).const_mul _)
  have h6 : Measurable fun h : HField => shift h c := N25_2.measurable_add_fld _
  exact h5.comp ((h6.comp measurable_subtype_coe).prodMk measurable_id)

end IGBlueprint.Lib.N27_4
