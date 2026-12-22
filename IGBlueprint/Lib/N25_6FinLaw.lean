import IGBlueprint.Lib.N25_6FinFib
import IGBlueprint.Lib.N24_1FinLaw

/-!
# Node 25.6, general openings: the law of the opened pair

`stage_law`: a disk pair which passes the survival tests has, up to an equivalent law, the chordal
reference as its opened pair, stopped at the general stopping set.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology Metric InteractingSLE
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N25_6Fin.Tube

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N24_1Fin
open InteractingSLE.Sec7.PocketTraversal (geomLW geomRW geomLW_zero geomRW_zero)
open IGBlueprint.Lib.CurveBorel IGBlueprint.Lib.PathMeasurable

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel

local notation "I" => unitInterval

variable {o : Tub} {r : Radial}

/-- The path until the stopping set. -/
def Tub.cut (o : Tub) (r : Radial) : Curve :=
  Curve.ofFun fun t => pt (o.inv (r.tip ((o.time r : ℝ) * t).toNNReal))

/-- The time of the opened path in the capacity clock. -/
theorem cut_eq_segment (h : Rg o r) (g : Ge o) {a : Stage} (ha : a ∈ good) {s : ℝ≥0}
    (hs : (s : ℝ) = eo o r) (hη : ∀ t : ℝ≥0, t ≤ s → a.η t = ηo o r t) : o.cut r = a.segment s := by
  have hw := h.win g
  have he := h.eo_pos g
  have hsub : ∀ v : I, (o.time r : ℝ) * v ∈ Icc 0 (o.time r : ℝ) := fun v =>
    ⟨mul_nonneg (o.time r).coe_nonneg v.2.1, mul_le_of_le_one_right (o.time r).coe_nonneg v.2.2⟩
  have hum : ∀ v : I, Uo o r.W ((o.time r : ℝ) * v) ∈ Icc 0 (eo o r) := fun v => h.u_mem g (hsub v)
  set ψ : I → I := fun v => ⟨Uo o r.W ((o.time r : ℝ) * v) / eo o r,
    div_nonneg (hum v).1 he.le, (div_le_one he).2 (hum v).2⟩ with hψ
  have hψc : Continuous ψ := by
    refine Continuous.subtype_mk (Continuous.div_const ?_ _) _
    exact hw.continuousOn_u.comp_continuous (continuous_const.mul continuous_subtype_val) hsub
  have hψm : Monotone ψ := fun v w hvw => by
    show Uo o r.W ((o.time r : ℝ) * v) / eo o r ≤ Uo o r.W ((o.time r : ℝ) * w) / eo o r
    refine div_le_div_of_nonneg_right ?_ he.le
    exact hw.strictMonoOn_u.monotoneOn (hsub v) (hsub w)
      (mul_le_mul_of_nonneg_left hvw (o.time r).coe_nonneg)
  have h0 : ψ 0 = 0 := Subtype.ext (by simp [hψ, hw.u_zero])
  have h1 : ψ 1 = 1 := Subtype.ext (by
    show Uo o r.W ((o.time r : ℝ) * (1 : ℝ)) / eo o r = 1
    rw [mul_one]; exact div_self he.ne')
  have hseg : a.segment s = Curve.ofRaw (N37_3Ed.segRaw a ha.1 s) := N1_2.ofFun_eq_ofRaw fun _ => rfl
  rw [hseg, ← N6_1.ofRaw_compRaw hψc hψm h0 h1]
  refine N1_2.ofFun_eq_ofRaw fun v => ?_
  show pt (a.η ((s : ℝ) * (ψ v : ℝ)).toNNReal) = pt (o.inv (r.tip ((o.time r : ℝ) * v).toNNReal))
  have e1 : (s : ℝ) * (ψ v : ℝ) = Uo o r.W ((o.time r : ℝ) * v) := by
    rw [hs]
    show eo o r * (_ / eo o r) = _
    field_simp
  rw [e1, hη _ (Real.toNNReal_le_iff_le_coe.2 (by rw [hs]; exact (hum v).2)),
    Real.coe_toNNReal _ (hum v).1]
  have h2 := h.ηo_u g (s := ((o.time r : ℝ) * v).toNNReal)
    (Real.toNNReal_le_iff_le_coe.2 (hsub v).2)
  rw [Real.coe_toNNReal _ (hsub v).1] at h2
  rw [h2]
  rfl

/-- **The stopped chordal path is the opened radial path.** -/
theorem through_eq_cut (h : Rg o r) (g : Ge o) {S : Set Sph} (hSE : o.E = pt ⁻¹' S) {a : Stage}
    (ha : a.generated) (hη : ∀ t : ℝ≥0, (t : ℝ) ≤ eo o r → a.η t = ηo o r t) :
    a.path.through S = o.cut r := by
  have hg := good_of_generated ha
  have he := h.eo_pos g
  set s : ℝ≥0 := (eo o r).toNNReal with hsd
  have hs : (s : ℝ) = eo o r := Real.coe_toNNReal _ he.le
  have hη' : ∀ t : ℝ≥0, t ≤ s → a.η t = ηo o r t := fun t ht => hη t (by
    rw [← hs]; exact NNReal.coe_le_coe.2 ht)
  have hexit : a.η s ∈ o.E := by rw [hη' s le_rfl, hs]; exact h.ηo_exit g
  rw [hSE] at hexit
  rw [cut_eq_segment h g hg hs hη']
  refine N37_3Ed.through_eq_segment hg hexit fun t ht hc => ?_
  have h1 : (t : ℝ) < eo o r := by rw [← hs]; exact NNReal.coe_lt_coe.2 ht
  refine (h.ηo_mem g ⟨t.coe_nonneg, h1.le⟩).2 h1 ?_
  rw [← hη' t ht.le, hSE]
  exact hc

theorem ready_of_solves {q μ : ℝ} (g : Ge o) (h : Rg o r) {B : Angle} (hs : r.solves q μ o.a B) :
    o.word.ready := by
  have hord := word_ordered o.toOpening g.z_pos g.marks g.ordered
  refine ⟨hord, ?_⟩
  have hw := h.win g
  have hWc : ∀ _ω : Unit, Continuous fun v : ℝ≥0 => Do o r v := fun _ =>
    (Do_cont h g).comp NNReal.continuous_coe
  have hW0 : ∀ _ω : Unit, Do o r ((0 : ℝ≥0) : ℝ) = 0 := fun _ => Do_zero h g
  have := h.not_threshold g (S := Unit) (W := fun v _ => Do o r v) (x := ()) (fun _ => rfl) hs
    (t := 0) zero_le
  rw [NNReal.coe_zero, hw.u_zero, Real.toNNReal_zero] at this
  have hR : (fun j => geomRW (fun v (_ : Unit) => Do o r (v : ℝ≥0)) (fun _ => o.word.xR) j 0 ()) =
      o.word.xR := funext fun j => geomRW_zero hWc hW0 (hord.2.2.2 j)
  have hL : (fun j => geomLW (fun v (_ : Unit) => Do o r (v : ℝ≥0)) (fun _ => o.word.xL) j 0 ()) =
      o.word.xL := funext fun j => geomLW_zero hWc hW0 (hord.2.1 j)
  rw [hR, hL, hW0 ()] at this
  exact this

/-- **The law of the opened pair.** Up to an equivalent law, the opened path and the field of the
chart are the stopped path and the field of the chordal reference. -/
theorem stage_law {q b C : ℝ} (hq : 0 < q) (hv : o.valid) (g : Ge o) {J : Measure DiskPair}
    (hS : Surv g.toGeo q b C J) {S : Set Sph} (hSE : o.E = pt ⁻¹' S) :
    o.word.ready ∧ (∀ᵐ x ∂J, o.inv (x.1.tip (o.time x.1)) ∈ o.E) ∧
    ∃ Q : Measure DiskPair, Q ≪ J ∧ J ≪ Q ∧
      ∀ (V : Window) (_ : V ≤ hWin) (G : Fld V → Curve), Measurable G →
        (∀ᵐ p ∂paired q o.word, G (restrictField V p.2) = p.1.through S) →
        (∀ᵐ x ∂J, G (restrictField V (XF g q b C x.2)) = o.cut x.1) ∧
        (paired q o.word).map (fun p => (G (restrictField V p.2), restrictField V p.2)) =
          Q.map fun x => (G (restrictField V (XF g q b C x.2)), restrictField V (XF g q b C x.2)) := by
  have hJ : IsProbabilityMeasure J := hS.prob
  obtain ⟨A⟩ := exists_gset (ae_gd hq hv g hS)
  obtain ⟨Q, Ω', mΩ', P', hP', π, X, hQJ, hJQ, hXm, hπ, hπQ, hnull, hcoup, hae⟩ :=
    exists_stage_disk hq g hS A
  have hready : o.word.ready := by
    obtain ⟨x, hx⟩ := A.ae.exists
    obtain ⟨B, hB⟩ := (A.good _ hx).sol
    exact ready_of_solves g (A.good _ hx).reg hB
  refine ⟨hready, ?_, Q, hQJ, hJQ, fun V hV G hGm hG => ?_⟩
  · filter_upwards [A.ae] with x hx
    exact ((A.good _ hx).reg.exit_spec g).2.2.1
  set XX : Ω' → Stage × HField := fun p => (X p, XF g q b C (π p).2) with hXX
  have hXXm : AEMeasurable XX P' :=
    (hXm.prodMk (((measurable_XF g q b C).comp measurable_snd).comp hπ)).aemeasurable
  have hrm : Measurable (restrictField V : HField → Fld V) := N2_3R.measurable_restrictField hV
  have hpm := N37_3.aemeasurable_pathPair hq hready.1
  rw [hcoup] at hpm
  have hpair : paired q o.word = P'.map fun p => ((X p).path, XF g q b C (π p).2) := by
    unfold paired
    rw [hcoup, AEMeasurable.map_map_of_aemeasurable hpm hXXm]
    rfl
  have hYm : AEMeasurable (fun p => ((X p).path, XF g q b C (π p).2)) P' :=
    hpm.comp_aemeasurable hXXm
  have hπA : ∀ᵐ p ∂P', (π p).1 ∈ A.G := by
    have h1 : ∀ᵐ x ∂Q, x.1 ∈ A.G := hQJ.ae_le A.ae
    rw [← hπQ] at h1
    exact ae_of_ae_map hπ.aemeasurable h1
  have hthr : ∀ᵐ p ∂P', (X p).path.through S = o.cut (π p).1 := by
    filter_upwards [hπA, hae] with p h1 h2
    refine through_eq_cut (A.good _ h1).reg g hSE h2.1 fun t ht => h2.2.2 t ?_
    rw [ed_of A _ h1, ENNReal.le_ofReal_iff_toReal_le ENNReal.coe_ne_top
      ((A.good _ h1).reg.eo_pos g).le, ENNReal.coe_toReal]
    exact ht
  set lf : DiskPair → Fld V := fun x => restrictField V (XF g q b C x.2) with hlf
  have hlfm : Measurable lf := hrm.comp ((measurable_XF g q b C).comp measurable_snd)
  have hGp : ∀ᵐ p ∂P', G (lf (π p)) = o.cut (π p).1 := by
    rw [hpair] at hG
    filter_upwards [ae_of_ae_map hYm hG, hthr] with p h1 h2
    rw [← h2]
    exact h1
  have hGQ : ∀ᵐ x ∂Q, G (lf x) = o.cut x.1 := hnull {x | G (lf x) = o.cut x.1} hGp
  refine ⟨hJQ.ae_le hGQ, ?_⟩
  have h1 : Measurable fun p : Curve × HField => (G (restrictField V p.2), restrictField V p.2) :=
    ((hGm.comp hrm).prodMk hrm).comp measurable_snd
  rw [hpair, AEMeasurable.map_map_of_aemeasurable h1.aemeasurable hYm, ← hπQ,
    Measure.map_map (show Measurable fun x : DiskPair => (G (restrictField V (XF g q b C x.2)),
      restrictField V (XF g q b C x.2)) from (hGm.comp hlfm).prodMk hlfm) hπ]
  rfl

end IGBlueprint.Lib.N25_6Fin.Tube
