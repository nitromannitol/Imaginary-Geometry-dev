import IGBlueprint.Lib.ExtMillerWuGr
import IGBlueprint.Lib.N27_4FinSame
import IGBlueprint.Lib.ExtWangWuLevelEqui
import IGBlueprint.Lib.N5_4FinDil
import IGBlueprint.Lib.N74_1Sep

/-!
# Miller–Wu, intersection dimension: scaling for two-valued boundary data
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open InteractingSLE
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtMillerWu

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N5_2 IGBlueprint.Lib.N5_2Fin
open InteractingSLE.Sec7.Lemma725RefFull (dilField measurable_dilField dilField_apply)

variable {k θ : ℝ} {b : Steps}

/-- Two-valued boundary data, with an arbitrary value at the jump. -/
def two (v a c : ℝ) : Steps := ⟨fun y => if y < 0 then a else if 0 < y then c else v, {0}⟩

theorem two_valid (v a c : ℝ) : (two v a c).valid := by
  intro y hy
  have hy0 : y ≠ 0 := by simpa [two] using hy
  rcases lt_or_gt_of_ne hy0 with h | h
  · filter_upwards [gt_mem_nhds h] with z hz
    simp [two, h, show z < 0 from hz]
  · filter_upwards [lt_mem_nhds h] with z hz
    simp [two, h, h.not_gt, (show 0 < z from hz).not_gt, show 0 < z from hz]

theorem two_out (v a c : ℝ) (s : Side) {r : ℝ} (hr : 0 ≤ r) : outL (two v a c).value s (s.sign * r + 0) = s.select a c := by
  cases s
  · show limL _ _ = a
    refine limL_eq ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    have h1 : y < -1 * r + 0 := hy
    exact ite_eq_left (by linarith)
  · show limR _ _ = c
    refine limR_eq ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    have h1 : 1 * r + 0 < y := hy
    exact (ite_eq_right (by linarith)).trans (ite_eq_left (by linarith))

theorem two_cum (hk : 0 < k) (v a c θ : ℝ) (s : Side) {r r' : ℝ} (hr : 0 ≤ r) (hr' : 0 ≤ r') :
    ((two v a c).word k 0 θ).cum s r = ((two v a c).word k 0 θ).cum s r' := by
  have h1 := cum_out hk (two_valid v a c) 0 θ s hr
  have h2 := cum_out hk (two_valid v a c) 0 θ s hr'
  rw [two_out v a c s hr] at h1
  rw [two_out v a c s hr', ← h1] at h2
  have hl : 0 < lam k := Sec4.sleLambda_pos hk
  have hs : s.sign * lam k ≠ 0 := mul_ne_zero (by cases s <;> simp [Side.sign]) hl.ne'
  have := mul_left_cancel₀ hs h2
  linarith

theorem paired_two (hk : flowing k) {v a c : ℝ} (hl : ((two v a c).word k 0 θ).legal) {r : ℝ} (hr : 0 < r) :
    (paired k ((two v a c).word k 0 θ)).map (fun p => (p.1.map (dilation r), dilField hr p.2)) = paired k ((two v a c).word k 0 θ) := by
  rw [ExtWangWuLevel.paired_dil hk.1 hl.1 hr]
  have h1 : ∀ s x, 0 ≤ x → (N61_1.wdil r ((two v a c).word k 0 θ)).cum s x = ((two v a c).word k 0 θ).cum s x := fun s x hx => by
    rw [N5_4Fin.cum_dil hr]
    exact two_cum hk.1 v a c θ s (div_nonneg hx hr.le) hx
  exact N27_4Fin.paired_eq_of_cum ⟨hk.1, hk.2.le⟩ ⟨N61_1.ordered_wdil hr hl.1, fun s x hx => by rw [h1 s x hx]; exact hl.2 s x hx⟩ hl h1

/-- The line is the graph of the shifted field. -/
theorem line_shift (b : Steps) (θ : ℝ) (g : HField) : b.line k 0 θ g = graphPath k (b.word k 0 θ) (shift g (θ * chi k)) := by
  show (graphPath k (b.word k 0 θ) (pullAdd hWin (fun z => z + ((0 : ℝ) : ℂ)) (fun _ => θ * chi k) g)).map (translate (0 : ℝ)) = _
  rw [N27_4Fin.translate_eq (h' := shift g (θ * chi k)) fun φ φ' h => ?_]
  · have := N7_1L.map_translate_zero (graphPath k (b.word k 0 θ) (shift g (θ * chi k)))
    rwa [Complex.ofReal_zero, neg_zero] at this
  · have e : φ' = φ := DFunLike.ext _ _ fun z => by rw [h z]; simp
    rw [e, N25_2Pin.shift_apply]; rfl

theorem dil_shift {r : ℝ} (hr : 0 < r) (g : HField) (c : ℝ) : dilField hr (shift g c) = shift (dilField hr g) c := by
  refine DFunLike.ext _ _ fun φ => ?_
  rw [dilField_apply, N25_2Pin.shift_apply, N25_2Pin.shift_apply, dilField_apply]
  congr 2
  exact Chart.integral_pushTest _ φ

theorem shift_back (g : HField) (c : ℝ) : shift (shift g c) (-c) = g := by
  refine DFunLike.ext _ _ fun φ => ?_
  rw [N25_2Pin.shift_apply, N25_2Pin.shift_apply]; ring

theorem meas_shift (c : ℝ) : Measurable fun g : HField => shift g c := N25_2.measurable_add_fld _

/-- The law of the shifted field. -/
theorem law_shift (hk : flowing k) (hb : b.valid) (θ : ℝ) :
    b.law.map (fun g => shift g (θ * chi k)) = (b.word k 0 θ).field k := by
  have hp := N42_1Fin.prob_law hk hb
  obtain ⟨η, ζ, hF⟩ := N7_1L.exists_isFlowLine_pos hk.1 hb (x := 0) (θ := θ) (N27_4Fin.gff_law hb)
  obtain ⟨h', hT, -, hP⟩ := flow_path hk.1 hF (A := fun ω => completedTrace (η ω) (ζ ω)) (Eventually.of_forall fun _ => rfl)
  have e : h' = fun g => shift g (θ * chi k) := funext fun ω => DFunLike.ext _ _ fun φ => by
    rw [N25_2Pin.shift_apply]
    exact hT ω φ φ (fun z => by simp)
  rw [← N37_3.paired_snd hk.1 (word_ordered b k 0 θ), ← hP.2,
    AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hP.1, ← e]
  rfl

/-- **The two-valued field is invariant under dilations.** -/
theorem law_dil (hk : flowing k) {v a c : ℝ} (hl : ((two v a c).word k 0 θ).legal) {r : ℝ} (hr : 0 < r) :
    (two v a c).law.map (dilField hr) = (two v a c).law := by
  set b := two v a c with hb
  have hS := law_shift hk (two_valid v a c) θ
  have hD := measurable_dilField hr
  have hf : ((b.word k 0 θ).field k).map (dilField hr) = (b.word k 0 θ).field k := by
    rw [← N37_3.paired_snd hk.1 hl.1]
    conv_rhs => rw [← paired_two hk hl hr]
    rw [Measure.map_map hD measurable_snd, Measure.map_map measurable_snd]
    · rfl
    · exact ((N61_1.measurable_cmap (N61_1.continuous_dilation hr.ne')).comp measurable_fst).prodMk (hD.comp measurable_snd)
  have e : dilField hr = fun g => shift (dilField hr (shift g (θ * chi k))) (-(θ * chi k)) := funext fun g => by
    rw [dil_shift, shift_back]
  have e2 : b.law.map (dilField hr) = ((b.law.map fun g => shift g (θ * chi k)).map (dilField hr)).map fun g => shift g (-(θ * chi k)) := by
    rw [Measure.map_map hD (meas_shift _), Measure.map_map (meas_shift _) (hD.comp (meas_shift _))]
    exact congrArg (fun f => b.law.map f) e
  rw [e2, hS, hf, ← hS, Measure.map_map (meas_shift _) (meas_shift _)]
  have e3 : (fun g : HField => shift g (-(θ * chi k))) ∘ (fun g => shift g (θ * chi k)) = id := funext fun g => shift_back g _
  rw [e3, Measure.map_id]

/-- **The lines of the dilated field.** -/
theorem line_dil (hk : flowing k) {v a c : ℝ} (hl : ((two v a c).word k 0 θ).legal) {r : ℝ} (hr : 0 < r) :
    ∀ᵐ g ∂(two v a c).law, (two v a c).line k 0 θ (dilField hr g) = ((two v a c).line k 0 θ g).map (dilation r) := by
  have hG := N15_6.fieldGraph_graphPath hk.1 hl.1
  have h1 := ExtWangWuLevel.ae_dilRead_aux hG.2 r hr (paired_two hk hl hr)
  have h2 : ∀ᵐ p ∂paired k ((two v a c).word k 0 θ), graphPath k ((two v a c).word k 0 θ) (dilField hr p.2) =
      (graphPath k ((two v a c).word k 0 θ) p.2).map (dilation r) := by
    filter_upwards [h1, hG.2] with p h3 h4
    rw [h3, h4]
  have h3 := (ae_map_iff (p := fun g : HField => graphPath k ((two v a c).word k 0 θ) (dilField hr g) =
      (graphPath k ((two v a c).word k 0 θ) g).map (dilation r)) measurable_snd.aemeasurable (measurableSet_eq_fun
      (hG.1.comp (measurable_dilField hr)) ((N61_1.measurable_cmap (N61_1.continuous_dilation hr.ne')).comp hG.1))).2 h2
  have h4 := N37_3.paired_snd hk.1 hl.1
  rw [show (paired k ((two v a c).word k 0 θ)).map Prod.snd = _ from h4, ← law_shift hk (two_valid v a c) θ] at h3
  filter_upwards [ae_of_ae_map (meas_shift _).aemeasurable h3] with g h5
  rw [line_shift, line_shift, ← dil_shift]
  exact h5

end IGBlueprint.Lib.ExtMillerWu
