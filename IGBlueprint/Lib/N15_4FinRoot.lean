import IGBlueprint.Lib.N15_4FinHold
import IGBlueprint.S15Shore

/-!
# Node 15.4: the change of the root

The boundary data of the word `w` are read from the point `x` (`moved`): the chord of `w` is the
chord of `moved k w x` from the root `-x` (`moved_chordal`), and the chord from `x` of the frozen
hypothesis is the image of a chord from `0` (`land_of_hit`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N15_4Fin

open IGBlueprint IGBlueprint.Lib.N5_2 IGBlueprint.Lib.N5_2Fin IGBlueprint.Lib.N5_4Fin

local notation "I" => unitInterval

/-- The boundary data of `w` read from the point `x`. -/
def moved (k : ℝ) (w : Word) (x : ℝ) : Steps where
  value y := w.heights k (y + x)
  changes := (N7_1H.marksF w).image fun m => m - x

theorem moved_valid (k : ℝ) (w : Word) (x : ℝ) : (moved k w x).valid := by
  intro y hy
  have h1 : y + x ∉ (N7_1H.stepsOf k w).changes := fun h =>
    hy (Finset.mem_image.2 ⟨y + x, h, by ring⟩)
  have h2 : Tendsto (fun z : ℝ => z + x) (𝓝 y) (𝓝 (y + x)) :=
    (continuous_id.add continuous_const).tendsto y
  exact h2.eventually (N7_1H.stepsOf_valid k w (y + x) h1)

theorem limL_move {b : Steps} (hb : b.valid) (x z : ℝ) :
    limL (fun y => b.value (y + x)) (z + -x) = limL b.value z := by
  refine limL_eq ?_
  have h : Tendsto (fun y : ℝ => y + x) (𝓝[<] (z + -x)) (𝓝[<] z) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h2 : Tendsto (fun y : ℝ => y + x) (𝓝 (z + -x)) (𝓝 (z + -x + x)) :=
        (continuous_id.add continuous_const).tendsto _
      rw [neg_add_cancel_right] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with y hy
      have hy' : y < z + -x := hy
      show y + x < z
      linarith
  exact (h.eventually (eventually_limL hb z)).mono fun y hy => hy.2

theorem limR_move {b : Steps} (hb : b.valid) (x z : ℝ) :
    limR (fun y => b.value (y + x)) (z + -x) = limR b.value z := by
  refine limR_eq ?_
  have h : Tendsto (fun y : ℝ => y + x) (𝓝[>] (z + -x)) (𝓝[>] z) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h2 : Tendsto (fun y : ℝ => y + x) (𝓝 (z + -x)) (𝓝 (z + -x + x)) :=
        (continuous_id.add continuous_const).tendsto _
      rw [neg_add_cancel_right] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with y hy
      have hy' : z + -x < y := hy
      show z < y + x
      linarith
  exact (h.eventually (eventually_limR hb z)).mono fun y hy => hy.2

section Moved

variable {k : ℝ} (hk : 0 < k) {w : Word} (x : ℝ)

include hk in
theorem moved_cum (hw : w.ordered) (s : Side) {r : ℝ} (hr : 0 ≤ r) :
    ((moved k w x).word k (-x) 0).cum s r = w.cum s r := by
  have hv := N7_1H.stepsOf_valid k w
  have h1 := cum_out hk (moved_valid k w x) (-x) 0 s hr
  have h2 := cum_out hk hv 0 0 s hr
  have e : outL (moved k w x).value s (s.sign * r + -x) =
      outL (N7_1H.stepsOf k w).value s (s.sign * r + 0) := by
    rw [add_zero]
    unfold outL
    rw [← limL_move hv x (s.sign * r), ← limR_move hv x (s.sign * r)]
    rfl
  rw [e, ← h2] at h1
  have h3 : ((N7_1H.stepsOf k w).word k 0 0).cum s r = w.cum s r :=
    (N7_1N.norm_word hk hw).2.1 s r
  rw [← h3]
  linarith [mul_left_cancel₀ (sign_lam_ne hk s) h1]

include hk in
theorem moved_legal (hw : w.legal) : ((moved k w x).word k (-x) 0).legal :=
  ⟨word_ordered _ _ _ _, fun s r hr => by rw [moved_cum hk x hw.1 s hr]; exact hw.2 s r hr⟩

include hk in
theorem moved_chordal (hw : w.ordered) :
    chordal k ((moved k w x).word k (-x) 0) = chordal k w :=
  N14_1.chordal_eq_of_cum hk (word_ordered _ _ _ _) hw fun s _ hr => moved_cum hk x hw s hr

end Moved

theorem translate_pt (a z : ℂ) : translate a (pt z) = pt (z + a) := rfl

theorem translate_back (a : ℂ) : translate (-a) ∘ translate a = id := by
  funext q
  induction q using OnePoint.rec with
  | infty => rfl
  | coe z =>
    show pt (z + a + -a) = pt z
    rw [add_neg_cancel_right]

/-- **The chord from `x` read from `0`.** -/
theorem land_of_hit {k l ρ x r : ℝ} {E : Set ℝ}
    (hit : 0 < inChart (translate (x : ℂ)) (adjLaw k l ρ)
      {c | hitsWithin E (Metric.closedBall (x : ℂ) r) c}) :
    0 < adjLaw k l ρ (Land ((fun e => e - x) '' E) (Metric.closedBall 0 r)) := by
  by_contra hn
  have h0 := nonpos_iff_eq_zero.1 (not_lt.1 hn)
  set μ := adjLaw k l ρ with hμ
  set L := Land ((fun e => e - x) '' E) (Metric.closedBall 0 r) with hL
  have hf := N5_2.continuous_translate (x : ℂ)
  have hg := N5_2.continuous_translate (-(x : ℂ))
  have hmf := N61_1.measurable_cmap hf
  have hmg := N61_1.measurable_cmap hg
  have hN := measurableSet_toMeasurable μ L
  refine hit.ne' (measure_mono_null (t := (fun c : Curve => c.map (translate (-(x : ℂ)))) ⁻¹'
    toMeasurable μ L) (fun c hc => subset_toMeasurable _ _ ?_) ?_)
  · obtain ⟨t, ht, ⟨e, he, hte⟩, hF⟩ := hc
    have hGc : ContinuousOn (translate (-(x : ℂ)) ∘ c.run) I :=
      hg.comp_continuousOn (continuousOn_run c)
    obtain ⟨s, hs, hse, hsu⟩ := (fol_run hGc).1 t ht
    refine mem_land_run.2 ⟨⟨s, hs⟩, ?_, fun u hu => ?_⟩
    · refine ⟨e - x, ⟨e, he, rfl⟩, ?_⟩
      show _ = (Curve.ofFun (translate (-(x : ℂ)) ∘ c.run)).run s
      rw [hse]
      show _ = translate (-(x : ℂ)) (c.run t)
      rw [← hte]
      show pt ((e - x : ℝ) : ℂ) = pt ((e : ℂ) + -(x : ℂ))
      congr 1
      push_cast
      ring
    · obtain ⟨u', hu', hue⟩ := hsu u ⟨u.2.1, hu⟩
      obtain ⟨z, hz, hze⟩ := hF (mem_image_of_mem _ hu')
      refine ⟨z + -(x : ℂ), ?_, ?_⟩
      · rw [mem_closedBall_zero_iff, ← sub_eq_add_neg, ← dist_eq_norm]
        exact hz
      · show _ = (Curve.ofFun (translate (-(x : ℂ)) ∘ c.run)).run u
        rw [hue]
        show _ = translate (-(x : ℂ)) (c.run u')
        rw [← hze]
        rfl
  · show (μ.map fun c => c.map (translate (x : ℂ))) _ = 0
    rw [Measure.map_apply hmf (hmg hN)]
    have e : (fun c : Curve => c.map (translate (x : ℂ))) ⁻¹'
        ((fun c : Curve => c.map (translate (-(x : ℂ)))) ⁻¹' toMeasurable μ L) =
        toMeasurable μ L := by
      ext c
      show (c.map (translate (x : ℂ))).map (translate (-(x : ℂ))) ∈
        toMeasurable μ L ↔ c ∈ toMeasurable μ L
      rw [N61_1.map_comp_curve hf hg, translate_back, N61_1.map_id_curve]
    rw [e, measure_toMeasurable, h0]

end IGBlueprint.Lib.N15_4Fin
