import IGBlueprint.Lib.N37_4FinLawInhB
import IGBlueprint.Lib.N48_2FinBnk
import IGBlueprint.Lib.N37_3CapPath

/-!
# Node 37.4, inherited data: the heights given the germ at the cuts

`view_bank`: the chart of a view is a chart of each part of its interval. `odd_all`: the difference of the mean given a richer record
and of the first mean is odd across the interval of the view. `valid_of_odd`: such a change keeps valid heights.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib.N22_1Fin LQGMetric
open IGBlueprint.Lib.N43_5Fin (shift_mem)

/-! ### Odd functions -/

theorem odd_add {r : ℝ} {g g' : ℂ → ℝ} (h : oddAcross r g) (h' : oddAcross r g') : oddAcross r fun w => g w + g' w := by
  obtain ⟨u, h1, h2, h3⟩ := h
  obtain ⟨u', h1', h2', h3'⟩ := h'
  refine ⟨fun w => u w + u' w, h1.add h1', fun w hw => ?_, fun w hw => ?_⟩
  · show u w + u' w = _
    rw [h2 hw, h2' hw]
  · show u _ + u' _ = -(u w + u' w)
    rw [h3 w hw, h3' w hw]; ring

theorem odd_congr {r : ℝ} {g g' : ℂ → ℝ} (h : oddAcross r g) (he : EqOn g g' (halfDisk r)) : oddAcross r g' := by
  obtain ⟨u, h1, h2, h3⟩ := h
  exact ⟨u, h1, h2.trans he, h3⟩

theorem odd_move {g : ℂ → ℝ} {q x u r : ℝ} (h : oddAcross u fun w => g (w + q)) (hq : |x - q| + r ≤ u) :
    oddAcross r fun w => g (w + x) := by
  obtain ⟨k, h1, h2, h3⟩ := h
  have hm : ∀ w ∈ ball (0 : ℂ) r, w + ((x - q : ℝ) : ℂ) ∈ ball (0 : ℂ) u := fun w hw => by
    rw [mem_ball_zero_iff] at hw ⊢
    have h4 := norm_add_le w ((x - q : ℝ) : ℂ)
    rw [Complex.norm_real, Real.norm_eq_abs] at h4
    linarith
  refine ⟨fun w => k (w + ((x - q : ℝ) : ℂ)), fun w hw => ?_, fun w hw => ?_, fun w hw => ?_⟩
  · exact N4_1.harmonicAt_comp (h1 _ (hm w hw)) (by fun_prop)
  · show k _ = g (w + x)
    rw [h2 ⟨shift_mem hw.1 _, hm w hw.2⟩]
    show g (w + ((x - q : ℝ) : ℂ) + q) = _
    congr 1; push_cast; ring
  · show k (star w + _) = -k (w + _)
    rw [← h3 _ (hm w hw)]
    congr 1
    show _ = (starRingEnd ℂ) _
    rw [map_add, Complex.conj_ofReal]; rfl

/-- **Valid heights are kept by an odd change.** -/
theorem valid_of_odd {d : RootData} {u u' : ℂ → ℝ} (h : d.valid u) (h' : Harmonic H u')
    (ho : ∀ x ∈ d.I, ∃ r : ℝ, 0 < r ∧ oddAcross r fun w => u' (w + x) - u (w + x)) : d.valid u' := by
  obtain ⟨a1, a2, a3, a4, a5, a6, -, a8⟩ := h
  refine ⟨a1, a2, a3, a4, a5, a6, h', fun x hx => ?_⟩
  obtain ⟨r, hr, h1⟩ := a8 x hx
  obtain ⟨r', hr', h2⟩ := ho x hx
  refine ⟨min r r', lt_min hr hr', odd_congr (odd_add (N25_5Fin.oddAcross_mono (min_le_left _ _) h1) (N25_5Fin.oddAcross_mono (min_le_right _ _) h2))
    fun w _ => ?_⟩
  show (u - d.word.mean d.k) (w + x) + (u' (w + x) - u (w + x)) = (u' - d.word.mean d.k) (w + x)
  rw [Pi.sub_apply, Pi.sub_apply]; ring

/-! ### The chart of a view -/

section Bank

variable {B : Window} {v : SlitView}

theorem view_pt (hv : v.valid B) {w : ℂ} (hw : w ∈ H) : v.f (pt w) = pt (localCoord v.f w) := by
  obtain ⟨y, -, he⟩ := hv.2.2.2.2.1.2.2.1.mapsTo ⟨w, hw, rfl⟩
  show _ = pt (value (v.f (pt w)))
  rw [← he]; rfl

/-- **The chart of a view is a chart at each part of its interval.** -/
theorem view_bank (hv : v.valid B) {q r : ℝ} (hr : 0 < r) (hI : Ioo (q - r) (q + r) ⊆ v.I) :
    bankChart (points B) r fun w => localCoord v.f (w + q) := by
  have hF := N43_5Fin.conf_shift (view_conf hv) q
  refine ⟨hr, hF.1.mono inter_subset_left, hF.2.injOn.mono inter_subset_left, fun w hw => hv.1 (hF.2.mapsTo hw.1), fun x hx L hL hLc => ?_⟩
  have hxI : x + q ∈ v.I := hI ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hK : IsClosed (pt '' L) := (hLc.image OnePoint.continuous_coe).isClosed
  have h1 : v.f (realPt (x + q)) ∉ pt '' L := fun h => by
    have h2 := hv.2.2.2.2.2.2 ⟨x + q, hxI, rfl⟩
    rw [(N37_3.isOpen_onSphere B).frontier_eq] at h2
    exact h2.2 (image_mono hL h)
  have h2 : ∀ᶠ s in 𝓝[half ∪ realPt '' v.I] realPt (x + q), v.f s ∉ pt '' L :=
    (hv.2.2.2.2.2.1 _ (Or.inr ⟨x + q, hxI, rfl⟩)).eventually (hK.isOpen_compl.mem_nhds h1)
  have h3 : Tendsto (fun w : ℂ => pt (w + q)) (𝓝[halfDisk r] (x : ℂ)) (𝓝[half ∪ realPt '' v.I] realPt (x + q)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h4 : Continuous fun w : ℂ => pt (w + q) := OnePoint.continuous_coe.comp (by fun_prop)
      have h5 := (h4.tendsto (x : ℂ)).mono_left (nhdsWithin_le_nhds (s := halfDisk r))
      have h6 : pt ((x : ℂ) + q) = realPt (x + q) := by unfold realPt; push_cast; rfl
      rwa [h6] at h5
    · filter_upwards [self_mem_nhdsWithin] with w hw
      exact Or.inl ⟨_, shift_mem hw.1 q, rfl⟩
  filter_upwards [h3.eventually h2, self_mem_nhdsWithin] with w h4 h5 h6
  exact h4 ⟨_, h6, (view_pt hv (shift_mem h5.1 q)).symm⟩

/-- **The mean given a richer record differs by an odd function.** -/
theorem odd_all {Ω : Type} (G : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (hG : G ≤ mΩ)
    {h M : Ω → Fld B} (hh : Measurable h) {M₀ : Fld B} (hM₀ : HarmonicDist M₀ (points B))
    (hg : GreenGiven P ⊥ h (fun _ => M₀) (fun _ => points B)) (hv : v.valid B)
    (hs : SplitMean (.proper B 0) P G h (fun _ => v.W) M) :
    ∀ᵐ x ∂P, ∀ y ∈ v.I, ∃ r : ℝ, 0 < r ∧ oddAcross r fun w => hvalue (M x - M₀) (localCoord v.f (w + y)) := by
  have hF := view_conf hv
  have hs₁ : SplitMean (.proper B 0) P ⊥ h (fun _ => B) (fun _ => M₀) := by
    refine N27_3K1.split_of_green bot_le hh.aemeasurable ⟨aemeasurable_const, fun S _ => known_prop ⊥ P (B ∈ S)⟩ (ae_of_all _ fun _ => hM₀) hg
  have hone : ∀ q ρ : ℚ, 0 < ρ → Ioo ((q : ℝ) - ρ) (q + ρ) ⊆ v.I → ∀ᵐ x ∂P, x ∈ (univ : Set Ω) →
      MapsTo (fun w : ℂ => localCoord v.f (w + (q : ℝ))) (halfDisk ρ) (points v.W) →
        ∀ u ∈ Ioo 0 (ρ : ℝ), oddAcross u (hvalue (M x - M₀) ∘ fun w : ℂ => localCoord v.f (w + (q : ℝ))) := by
    intro q ρ hρ hI
    exact N30_2Fin.one_chart (fun G₁ G _ P b h M₁ M A B f r => N25_5Fin.n25_5_of G₁ G P b h M₁ M A B f r) (G₁ := ⊥) bot_le hG
      (b := .proper B 0) hh.aemeasurable (ae_of_all _ fun x => ⟨hv.1, le_rfl⟩) hs₁ hs (f := fun _ w => localCoord v.f (w + (q : ℝ)))
      (fun w => @measurable_const _ _ _ ⊥ _) (@MeasurableSet.univ _ ⊥) (ae_of_all _ fun x _ => view_bank hv (by exact_mod_cast hρ) hI)
  have hall : ∀ᵐ x ∂P, ∀ q ρ : ℚ, 0 < ρ → Ioo ((q : ℝ) - ρ) (q + ρ) ⊆ v.I →
        ∀ u ∈ Ioo 0 (ρ : ℝ), oddAcross u fun w : ℂ => hvalue (M x - M₀) (localCoord v.f (w + (q : ℝ))) := by
    refine ae_all_iff.2 fun q => ae_all_iff.2 fun ρ => ?_
    by_cases hρ : 0 < ρ ∧ Ioo ((q : ℝ) - ρ) (q + ρ) ⊆ v.I
    · filter_upwards [hone q ρ hρ.1 hρ.2] with x hx _ _
      exact hx trivial fun w hw => hF.2.mapsTo (shift_mem hw.1 _)
    · exact ae_of_all _ fun x h1 h2 => absurd ⟨h1, h2⟩ hρ
  filter_upwards [hall] with x hx y hy
  obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 hv.2.1 y hy
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show y < y + δ / 8 by linarith)
  obtain ⟨ρ, hρ1, hρ2⟩ := exists_rat_btwn (show δ / 2 < 3 * δ / 4 by linarith)
  have h1 : (0 : ℝ) < ρ := by linarith
  have h2 : Ioo ((q : ℝ) - ρ) (q + ρ) ⊆ v.I := fun t ht => hb (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2])
  have h3 := hx q ρ (by exact_mod_cast h1) h2 (δ / 2) ⟨by linarith, hρ1⟩
  refine ⟨δ / 4, by linarith, odd_move (g := fun z => hvalue (M x - M₀) (localCoord v.f z)) h3 ?_⟩
  have h4 : |y - q| ≤ δ / 8 := by rw [abs_le]; constructor <;> linarith
  linarith

end Bank

end IGBlueprint.Lib.N37_4Fin
