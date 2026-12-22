import IGBlueprint.Lib.N24_1FinFib
import IGBlueprint.Lib.N37_3Edge
import IGBlueprint.Lib.N6_3Nest

/-!
# Node 24.1: the disk graph

`graph_of_surv`: a disk pair which passes the survival tests of a valid opening leaves the half
disk on its edge, its opened pair is equivalent to the chordal reference, and one Borel function of
the opened field recovers the opened path under both laws.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology Metric InteractingSLE
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N24_1Fin

open IGBlueprint IGBlueprint.Lib
open InteractingSLE.Sec7.PocketTraversal (geomLW geomRW geomLW_zero geomRW_zero)
open IGBlueprint.Lib.CurveBorel IGBlueprint.Lib.PathMeasurable

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel

local notation "I" => unitInterval

variable {o : Opening} {r : Radial}

theorem pt_mem_outer {R : ℝ} {w : ℂ} : pt w ∈ outerCircle R ↔ R ≤ ‖w‖ := by
  unfold outerCircle
  rw [mem_compl_iff, show pt w ∈ pt '' ball (0 : ℂ) R ↔ w ∈ ball (0 : ℂ) R from
    OnePoint.coe_injective.mem_set_image, mem_ball_zero_iff, not_lt]

theorem isClosed_outer (R : ℝ) : IsClosed (outerCircle R) :=
  (N6_3Nest.isOpen_pt_image isOpen_ball).isClosed_compl

/-- The time of the opened path in the capacity clock. -/
theorem cut_eq_segment (h : Reg o r) (g : Geo o) {a : Stage} (ha : a ∈ good) {s : ℝ≥0}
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

/-- **The two stopped chordal paths are the opened radial path.** -/
theorem through_eq_cut (h : Reg o r) (g : Geo o) {a : Stage} (ha : a.generated)
    (hη : ∀ t : ℝ≥0, (t : ℝ) ≤ eo o r → a.η t = ηo o r t) :
    a.path.through (outerCircle o.R) = o.cut r ∧
      a.path.through (N6_3Nest.semiCap o.R).edge.trace = o.cut r := by
  have hg := good_of_generated ha
  have he := h.eo_pos g
  set s : ℝ≥0 := (eo o r).toNNReal with hsd
  have hs : (s : ℝ) = eo o r := Real.coe_toNNReal _ he.le
  have hη' : ∀ t : ℝ≥0, t ≤ s → a.η t = ηo o r t := fun t ht => hη t (by
    rw [← hs]; exact NNReal.coe_le_coe.2 ht)
  have hexit : ‖a.η s‖ = o.R := by rw [hη' s le_rfl, hs]; exact h.ηo_exit g
  have hin : ∀ t < s, ‖a.η t‖ < o.R := fun t ht => by
    have h1 : (t : ℝ) < eo o r := by rw [← hs]; exact NNReal.coe_lt_coe.2 ht
    rw [hη' t ht.le]
    exact (h.ηo_norm g ⟨t.coe_nonneg, h1.le⟩).2 h1
  rw [cut_eq_segment h g hg hs hη']
  constructor
  · exact N37_3Ed.through_eq_segment hg (pt_mem_outer.2 hexit.ge)
      fun t ht hc => absurd (pt_mem_outer.1 hc) (not_le.2 (hin t ht))
  · refine N37_3Ed.through_eq_segment hg (N6_3Nest.pt_mem_arc_trace hexit (N37_3.im_nonneg ha s))
      fun t ht hc => ?_
    obtain ⟨u, hu, hue⟩ := N6_3Nest.mem_arc_trace hc
    have h1 : a.η t = N6_3Nest.arcF o.R u := OnePoint.coe_injective hue
    have h2 := hin t ht
    rw [h1, N6_3Nest.norm_arcF g.R_pos.le] at h2
    exact lt_irrefl _ h2

theorem ready_of_solves {q μ : ℝ} (g : Geo o) (h : Reg o r) {B : Angle} (hs : r.solves q μ o.a B) :
    o.word.ready := by
  have hord := word_ordered o g.z_pos g.marks g.ordered
  refine ⟨hord, ?_⟩
  have hw := h.win g
  have hWc : ∀ _ω : Unit, Continuous fun v : ℝ≥0 => Do o r v := fun _ =>
    (Do_cont h g.z_big g.R_pos).comp NNReal.continuous_coe
  have hW0 : ∀ _ω : Unit, Do o r ((0 : ℝ≥0) : ℝ) = 0 := fun _ => Do_zero h g.z_big g.R_pos
  have := h.not_threshold g (S := Unit) (W := fun v _ => Do o r v) (x := ()) (fun _ => rfl) hs
    (t := 0) zero_le
  rw [NNReal.coe_zero, hw.u_zero, Real.toNNReal_zero] at this
  have hR : (fun j => geomRW (fun v (_ : Unit) => Do o r (v : ℝ≥0)) (fun _ => o.word.xR) j 0 ()) =
      o.word.xR := funext fun j => geomRW_zero hWc hW0 (hord.2.2.2 j)
  have hL : (fun j => geomLW (fun v (_ : Unit) => Do o r (v : ℝ≥0)) (fun _ => o.word.xL) j 0 ()) =
      o.word.xL := funext fun j => geomLW_zero hWc hW0 (hord.2.1 j)
  rw [hR, hL, hW0 ()] at this
  exact this

theorem hCap_le_hWin (R : ℝ) : hCap R ≤ hWin := fun z hz => by
  have : z ∈ halfDisk R := by rw [← BankTest.points_hCap]; exact hz
  exact this.1

/-- **24.1, the disk clause: every surviving disk pair has the opening graph.** -/
theorem graph_of_surv {q b C : ℝ} (hq : 0 < q) (hv : o.valid) {J : Measure DiskPair}
    (hS : Surv (geo_of_valid hv) q b C J) : o.graph q b C J := by
  have hJ : IsProbabilityMeasure J := hS.prob
  set g := geo_of_valid hv with hg
  obtain ⟨A⟩ := exists_gset (ae_gd hq hv g hS)
  obtain ⟨Q, Ω', mΩ', P', hP', π, X, hQJ, hJQ, hXm, hπ, hπQ, hnull, hcoup, hae⟩ :=
    exists_stage_disk hq g hS A
  have hready : o.word.ready := by
    obtain ⟨x, hx⟩ := A.ae.exists
    obtain ⟨B, hB⟩ := (A.good _ hx).sol
    exact ready_of_solves g (A.good _ hx).reg hB
  refine ⟨?_, ?_⟩
  · filter_upwards [A.ae] with x hx
    exact ((A.good _ hx).reg.exit_spec g.z_big g.R_pos).2.2.1
  obtain ⟨G, hGm, hG⟩ := N37_3.exists_atOpening hq hready (N6_3Nest.semiNest_valid g.R_pos)
  change Fld (hCap (2 * o.R)) → Curve at G
  change ∀ᵐ p ∂paired q o.word, G (restrictField (hCap (2 * o.R)) p.2) =
    p.1.through (N6_3Nest.semiCap o.R).edge.trace at hG
  set XX : Ω' → Stage × HField := fun p => (X p, XF g q b C (π p).2) with hXX
  have hXXm : AEMeasurable XX P' :=
    (hXm.prodMk (((measurable_XF g q b C).comp measurable_snd).comp hπ)).aemeasurable
  have hrm : Measurable (restrictField (hCap (2 * o.R)) : HField → Fld (hCap (2 * o.R))) :=
    N2_3R.measurable_restrictField (hCap_le_hWin _)
  have hpm := N37_3.aemeasurable_pathPair hq hready.1
  rw [hcoup] at hpm
  have hpair : paired q o.word = P'.map fun p => ((X p).path, XF g q b C (π p).2) := by
    unfold paired
    rw [hcoup, AEMeasurable.map_map_of_aemeasurable hpm hXXm]
    rfl
  have hYm : AEMeasurable (fun p => ((X p).path, XF g q b C (π p).2)) P' :=
    hpm.comp_aemeasurable hXXm
  set lf : DiskPair → Fld (hCap (2 * o.R)) := fun x => o.localField q b C x.2 with hlf
  have hlfe : ∀ x : DiskPair, lf x = restrictField (hCap (2 * o.R)) (XF g q b C x.2) := fun x =>
    localField_eq hv q b C x.2
  have hlfm : Measurable lf := by
    rw [show lf = fun x => restrictField (hCap (2 * o.R)) (XF g q b C x.2) from funext hlfe]
    exact hrm.comp ((measurable_XF g q b C).comp measurable_snd)
  -- the stopped chordal path is the opened radial path
  have hπA : ∀ᵐ p ∂P', (π p).1 ∈ A.G := by
    have h1 : ∀ᵐ x ∂Q, x.1 ∈ A.G := hQJ.ae_le A.ae
    rw [← hπQ] at h1
    exact ae_of_ae_map hπ.aemeasurable h1
  have hthr : ∀ᵐ p ∂P', (X p).path.through (outerCircle o.R) = o.cut (π p).1 ∧
      (X p).path.through (N6_3Nest.semiCap o.R).edge.trace = o.cut (π p).1 := by
    filter_upwards [hπA, hae] with p h1 h2
    refine through_eq_cut (A.good _ h1).reg g h2.1 fun t ht => h2.2.2 t ?_
    rw [ed_of A _ h1, ENNReal.le_ofReal_iff_toReal_le ENNReal.coe_ne_top
      ((A.good _ h1).reg.eo_pos g).le, ENNReal.coe_toReal]
    exact ht
  have hGp : ∀ᵐ p ∂P', G (lf (π p)) = o.cut (π p).1 := by
    rw [hpair] at hG
    filter_upwards [ae_of_ae_map hYm hG, hthr] with p h1 h2
    rw [hlfe, ← h2.2]
    exact h1
  have hGQ : ∀ᵐ x ∂Q, G (lf x) = o.cut x.1 := hnull {x | G (lf x) = o.cut x.1} hGp
  have hGJ : ∀ᵐ x ∂J, G (lf x) = o.cut x.1 := hJQ.ae_le hGQ
  -- both laws are images of the measurable pair
  set Φ : DiskPair → Curve × Fld (hCap (2 * o.R)) := fun x => (G (lf x), lf x) with hΦ
  have hΦm : Measurable Φ := (hGm.comp hlfm).prodMk hlfm
  have e1 : (J.map fun x => (o.cut x.1, o.localField q b C x.2)) = J.map Φ :=
    Measure.map_congr (by filter_upwards [hGJ] with x hx; rw [hΦ, ← hx])
  have hTm : Measurable fun x : Curve × HField =>
      (x.1.through (outerCircle o.R), restrictField (hCap (2 * o.R)) x.2) :=
    ((N37_3.measurable_through (isClosed_outer o.R)).comp measurable_fst).prodMk
      (hrm.comp measurable_snd)
  have e2 : o.reference q = Q.map Φ := by
    unfold Opening.reference
    rw [hpair, AEMeasurable.map_map_of_aemeasurable hTm.aemeasurable hYm, ← hπQ,
      Measure.map_map hΦm hπ]
    refine Measure.map_congr ?_
    filter_upwards [hthr, hGp] with p h1 h2
    show ((X p).path.through (outerCircle o.R), restrictField (hCap (2 * o.R)) (XF g q b C (π p).2)) =
      (G (lf (π p)), lf (π p))
    rw [h1.1, h2, hlfe]
  have hdiag : MeasurableSet {x : Curve × Fld (hCap (2 * o.R)) | G x.2 = x.1} :=
    measurableSet_eq_fun (hGm.comp measurable_snd) measurable_fst
  have hall : ∀ M : Measure DiskPair, ∀ᵐ x ∂M.map Φ, G x.2 = x.1 := fun M =>
    (ae_map_iff hΦm.aemeasurable hdiag).2 (ae_of_all _ fun _ => rfl)
  unfold Opening.Law
  rw [e1, e2]
  exact ⟨⟨hJQ.map hΦm, hQJ.map hΦm⟩, G, hGm, hall J, hall Q⟩

theorem graph_of_survival {q b C : ℝ} (hq : 0 < q) (hv : o.valid) {J : Measure DiskPair}
    (hS : DiskSurvival q b C o.a J) : o.graph q b C J :=
  graph_of_surv hq hv (surv_of_diskSurvival _ hS)

end IGBlueprint.Lib.N24_1Fin
