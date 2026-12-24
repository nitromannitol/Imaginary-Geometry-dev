import IGBlueprint.Lib.N11_4SglCut
import IGBlueprint.Lib.N11_4RokTip
import IGBlueprint.Lib.N7_3FinFit

/-! # Node 11.4, one pass at the gate: a stroke which stops in the open half-plane

`tip_in`: at a time at which the path is in the open half-plane the image of the base lies beyond the tip. `ready_in`: so the word there is ready, for every word.
`word_stage`: up to a time before its end a stage which fits is a good stage of any word. -/

set_option autoImplicit false
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Sgl
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.StrongMarkov IGBlueprint.Lib.N7_3Fin
open InteractingSLE.MartChar.RealFlow (rightImg)
open IGBlueprint.Lib.N6_4Fin (Fine)

variable {c a : Stage} {v : ℝ≥0} {w : Word}

/-- **At an inner point the image of the base is beyond the tip.** -/
theorem tip_in (hc : c ∈ GoodSt) (hv : 0 < v) (him : 0 < (c.η v).im) (s : Side) :
    0 < rightImg (fun r => s.sign * c.toDrive.realDriver r) 0 v - s.sign * c.toDrive.realDriver v := by
  by_contra hn
  rw [not_lt] at hn
  obtain ⟨U, hU, hch⟩ := segChart_chord hc hv
  obtain ⟨-, m2⟩ := N11_3Fin.zip_maps hc hv
  have cZ : ContinuousOn (segChart (c.segment v)) (closure half) := m2.congr (segChart_spec hc hv)
  have hf : (c.segment v).finish ∈ half := by
    rw [N6_4Fin.finish_segment hc hv]; exact ⟨_, him, rfl⟩
  have h0 : segChart (c.segment v) (realPt 0) ∈ half := by
    rw [realPt_zero, hch.2.1]; exact hf
  have hcont : Continuous fun r : ℝ => segChart (c.segment v) (realPt r) :=
    cZ.comp_continuous (OnePoint.continuous_coe.comp Complex.continuous_ofReal) fun r => realPt_mem r
  have ho : IsOpen half := OnePoint.isOpenMap_coe _ N11_4.isOpen_H'
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 (ho.preimage hcont) 0 h0
  have hs : s.sign * (s.sign * (ε / 2)) = ε / 2 := by rw [← mul_assoc, sign_sq, one_mul]
  obtain ⟨x, -, hx⟩ := N11_4Rok.beyond_open hc hv s (s.sign * (ε / 2)) (by rw [hs]; linarith)
  have h1 : segChart (c.segment v) (realPt (s.sign * (ε / 2))) ∈ half := hb (by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_mul, abs_of_pos (half_pos hε)]
    have : |s.sign| = 1 := by cases s <;> simp [Side.sign]
    rw [this, one_mul]; exact half_lt_self hε)
  rw [hx] at h1
  exact realPt_not_half x h1

/-- **The word at an inner point is ready.** -/
theorem ready_in (hF : Fine w c) (hw : w.ordered) (hv : 0 < v) (him : 0 < (c.η v).im) : (c.reword w v).ready := by
  have ho := N6_4Fin.reword_ordered hw hF v
  refine N11_4.ready_of_cum0 ho fun s => ?_
  have hb := tip_in hF.good hv him s
  set β := rightImg (fun r => s.sign * c.toDrive.realDriver r) 0 v - s.sign * c.toDrive.realDriver v with hβ
  obtain ⟨r, h1, h2⟩ := ((N11_4Rok.cum_right (c.reword w v) s 0).and (Ioo_mem_nhdsGT hb)).exists
  have hs : s.sign * (s.sign * r) = r := by rw [← mul_assoc, sign_sq, one_mul]
  have h3 := N11_4Rok.cum_below (t := v) hw hF.good (N11_3Fin.wordM_of_fine hF) s (u := s.sign * r) (show 0 < s.sign * (s.sign * r) by rw [hs]; exact h2.1)
    (by rw [hs]; exact not_le.2 h2.2)
  have h4 : |s.sign * r| = r := by
    rw [abs_mul, abs_of_pos h2.1]; cases s <;> simp [Side.sign]
  rw [h4, h1] at h3
  rw [h3]; norm_num

/-- A stage which goes on for ever is a good stage of any word. -/
theorem fine_top (w : Word) (hW : Continuous a.W) (h0 : a.W 0 = 0) (hg : a.generated) (hl : a.life = ⊤) : Fine w (longer w a a.η) := by
  obtain ⟨g1, g2, g3, g4⟩ := hg
  rw [hl] at g1
  exact ⟨⟨⟨g1, fun t _ => g2 t (by rw [hl]; exact le_top), fun t ht => absurd ht (not_le.2 ENNReal.coe_lt_top), fun _ => g4 hl⟩, rfl,
    ⟨hW, fun s i => continuous_points' w hW s i⟩, h0⟩, fun j _ => dite_eq_left j.2, fun i _ => dite_eq_left i.2⟩

/-- **Before its end a stage which fits is a good stage of any word.** -/
theorem word_stage {t : Side} (hF : Fit t w a) (w' : Word) (hv : (v : ℝ≥0∞) < a.life) :
    ∃ c, Fine w' c ∧ c.segment v = a.segment v ∧ c.η v = a.η v := by
  have key : ∀ η : ℝ≥0 → ℂ, (∀ u ≤ v, η u = a.η u) → (longer w' a η).segment v = a.segment v := fun η h =>
    N5_2.ofFun_congr fun u hu => by
      show pt (η _) = pt (a.η _)
      rw [h _ (Real.toNNReal_le_iff_le_coe.2 (mul_le_of_le_one_right v.coe_nonneg hu.2))]
  rcases eq_or_ne a.life ⊤ with hl | hl
  · exact ⟨_, fine_top w' hF.cont hF.zero hF.gen hl, key _ fun _ _ => rfl, rfl⟩
  · have hlT : a.life = a.life.toNNReal := (ENNReal.coe_toNNReal hl).symm
    obtain ⟨η, h1, h2⟩ := exists_ext w' hF.cont hF.zero hF.gen hlT (hF.dies (lt_top_iff_ne_top.2 hl)).frozen
    have hv' : v ≤ a.life.toNNReal := by rw [hlT] at hv; exact (ENNReal.coe_lt_coe.1 hv).le
    exact ⟨_, h2, key η fun u hu => h1 u (hu.trans hv'), h1 v hv'⟩

/-- **A first part of the path of a stage is a segment**, when it ends off the two ends. -/
theorem prefix_seg (hg : a.generated) {Q : Curve} (hQ : Q.Prefix a.path) (h0 : Q.finish ≠ pt 0) (h1 : Q.finish ≠ a.path.finish) :
    ∃ v : ℝ≥0, 0 < v ∧ (v : ℝ≥0∞) < a.life ∧ Q = a.segment v ∧ Q.finish = pt (a.η v) := by
  have hF := N4_3Start.fromTime_continuousOn hg
  obtain ⟨s, hs, e⟩ := (N11_1FinFin.prefix_iff hF).1 hQ
  have e' : Q = N11_3Fin.seg a.fromTime 0 s := e.trans (N11_3Fin.seg_upTo _ _).symm
  have I0 : (0:ℝ) ∈ unitInterval := ⟨le_rfl, zero_le_one⟩
  have I1 : (1:ℝ) ∈ unitInterval := ⟨zero_le_one, le_rfl⟩
  have hf : Q.finish = a.fromTime s := by rw [e']; exact (N11_3Fin.seg_ends hF I0 hs).2
  have hp : a.path.finish = a.endPoint := by
    show (Curve.ofFun a.fromTime).finish = _
    rw [← N11_3Fin.seg_all, (N11_3Fin.seg_ends hF I0 I1).2]
    simp [Stage.fromTime]
  have s1 : s < 1 := lt_of_le_of_ne hs.2 fun h => h1 (by rw [hf, hp, h]; simp [Stage.fromTime])
  have s2 : 0 < 1 - s := sub_pos.2 s1
  set v : ℝ≥0 := (s / (1 - s)).toNNReal with hv
  have hvc : (v : ℝ) = s / (1 - s) := Real.coe_toNNReal _ (div_nonneg hs.1 s2.le)
  have hfv : Q.finish = pt (a.η v) := by rw [hf]; unfold Stage.fromTime; rw [if_pos s1]
  have v0 : 0 < v := pos_iff_ne_zero.2 fun h => h0 (by rw [hfv, h, hg.1.1])
  refine ⟨v, v0, ?_, ?_, hfv⟩
  · by_contra hn
    rw [not_lt] at hn
    refine h1 ?_
    rw [hfv, hp, hg.2.2.1 v hn]
    unfold Stage.endPoint
    rw [if_neg (ne_top_of_le_ne_top ENNReal.coe_ne_top hn)]
  · rw [e]
    have hη : Continuous a.η := N2_5.continuous_eta_of_generated hg
    set F : ℝ → Sph := fun u => pt (a.η ((v : ℝ) * u).toNNReal) with hFd
    have hFc : Continuous F := OnePoint.continuous_coe.comp (hη.comp (continuous_real_toNNReal.comp (continuous_const.mul continuous_id)))
    set φ : ℝ → ℝ := fun x => x * (1 - s) / (1 - s * x) with hφ
    have den : ∀ x ∈ unitInterval, 0 < 1 - s * x := fun x hx => by nlinarith [mul_le_of_le_one_right hs.1 hx.2]
    have hφm : MapsTo φ unitInterval unitInterval := fun x hx => ⟨div_nonneg (mul_nonneg hx.1 s2.le) (den x hx).le, by
      show x * (1 - s) / (1 - s * x) ≤ 1
      rw [div_le_one (den x hx)]; nlinarith [hx.2]⟩
    have hφc : ContinuousOn φ unitInterval := ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx => (den x hx).ne'
    have hφo : MonotoneOn φ unitInterval := fun x hx y hy hxy => by
      show x * (1 - s) / (1 - s * x) ≤ y * (1 - s) / (1 - s * y)
      rw [div_le_div_iff₀ (den x hx) (den y hy)]
      nlinarith [mul_nonneg s2.le (sub_nonneg.2 hxy)]
    show N11_1FinFin.upTo a.fromTime s = Curve.ofFun F
    rw [← ofFun_comp' hFc.continuousOn hφm hφc hφo (by simp [hφ]) (by simp only [hφ]; field_simp)]
    refine N5_2.ofFun_congr fun x hx => ?_
    show a.fromTime (s * x) = F (φ x)
    unfold Stage.fromTime
    rw [if_pos (by linarith [den x hx])]
    show pt (a.η _) = pt (a.η _)
    congr 3
    rw [hvc]
    show s * x / (1 - s * x) = s / (1 - s) * (x * (1 - s) / (1 - s * x))
    have := (den x hx).ne'
    field_simp

end IGBlueprint.Lib.N11_4Sgl
