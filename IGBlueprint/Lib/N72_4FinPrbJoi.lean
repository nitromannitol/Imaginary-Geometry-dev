import IGBlueprint.Lib.N72_4FinPrbClk
import IGBlueprint.Lib.N72_4FinPrbTop
import IGBlueprint.Lib.N72_4FinPrbVis
import IGBlueprint.Lib.N65_1FinArmAvo
import IGBlueprint.Lib.N30_2Trace

/-!
# Node 72.4, `ProbeStep`: what is used of one probe

`Good`: the almost sure properties of a sample of the flat word. `rad_low`: the radius of the probes is bounded below near a contact. `Jn`: a probe which joins
the wall, with its clock. `joined`: from `Probe` and `Joins` to `Jn`. `run_off`: the hypothesis of `not_run`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_4Fin.Prb

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N60_4Fin (run_cont)

/-- The almost sure properties of a sample `(C, G)` of `adjacent h (-2-h)`. -/
structure Good (k h : ℝ) (T : TestFamily) (c : ℝ) (C : Curve) (G : HField) : Prop where
  goes : N62_8Fin.Goes (.adjacent h (-2-h)) C
  rat : ∀ q : ℚ, q ≠ 0 → realPt q ∉ C.trace
  fine : Fine k h T c C G

theorem ae_good {k h c : ℝ} {T : TestFamily} (hk : flowing k) (hw : (Word.adjacent h (-2-h)).ready)
    (hf : ∀ᵐ u ∂paired k (.adjacent h (-2-h)), Fine k h T c u.1 u.2) : ∀ᵐ u ∂paired k (.adjacent h (-2-h)), Good k h T c u.1 u.2 := by
  obtain ⟨S, h1, h2⟩ := N62_8Fin.exists_path_carrier (k := k) ⟨hk.1, hk.2.le⟩
  have h3 : ∀ᵐ u ∂paired k (.adjacent h (-2-h)), ∀ q : ℚ, q ≠ 0 → realPt q ∉ u.1.trace := by
    refine ae_all_iff.2 fun q => ?_
    by_cases hq : q = 0
    · exact ae_of_all _ fun _ h => absurd hq h
    have h4 := N65_1Fin.ArmS.avoid_ae hk (Lnd.adj_legal hw) (x := (q:ℝ)) (by exact_mod_cast hq)
    rw [← N15_6.paired_fst hk.1 hw.1] at h4
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable h4] with u hu _ using hu
  filter_upwards [h1.2.2 _ hw, h3, hf] with u a b c using ⟨h2 _ a, b, c⟩

/-! ### Points and radii -/

theorem tr_half {z : ℝ} {w : Sph} (h : translate (z : ℂ) w ∈ half) : w ∈ half := by
  induction w using OnePoint.rec with
  | infty => obtain ⟨x, -, e⟩ := h; exact absurd e (OnePoint.coe_ne_infty x)
  | coe x =>
    obtain ⟨x', hx', e⟩ := h
    have e2 : x' = x + z := OnePoint.coe_injective e
    refine ⟨x, ?_, rfl⟩
    have h1 : 0 < x'.im := hx'
    rw [e2] at h1
    show 0 < x.im
    simpa using h1

theorem tr_real {z x : ℝ} {w : Sph} (h : translate (z : ℂ) w = realPt x) : w = realPt (x - z) :=
  N5_2L.translate_injective _ (h.trans (by rw [N5_2Fin.translate_realPt, sub_add_cancel]))

theorem tr_ball {z x ε : ℝ} (hz : |z - x| < ε) {w : Sph} (h : translate (z : ℂ) w ∈ pt '' Metric.ball (x : ℂ) ε) : w ∈ pt '' Metric.ball (0:ℂ) (2*ε) := by
  induction w using OnePoint.rec with
  | infty => obtain ⟨x, -, e⟩ := h; exact absurd e (OnePoint.coe_ne_infty x)
  | coe y =>
    obtain ⟨y', hy', e⟩ := h
    have e2 : y' = y + z := OnePoint.coe_injective e
    refine ⟨y, ?_, rfl⟩
    rw [Metric.mem_ball, dist_eq_norm, e2] at hy'
    rw [mem_ball_zero_iff]
    have h1 : ‖((x - z : ℝ) : ℂ)‖ < ε := by rw [Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]; exact hz
    calc ‖y‖ = ‖(y + z - x) + ((x - z : ℝ) : ℂ)‖ := by congr 1; push_cast; ring
      _ ≤ _ := norm_add_le _ _
      _ < 2*ε := by linarith

theorem rad_half (y : ℝ) : rad y ≤ 1/2 := by
  unfold rad
  have := min_le_left (Int.fract y) (1 - Int.fract y)
  have := Int.fract_lt_one y
  linarith

/-- The radius near a point of the cell. -/
theorem rad_low {j : ℕ} {x f y : ℝ} (hf : f < 0) (hx : x ∈ Ioo ((j:ℝ) - 1) (j + f)) (hy : y ∈ Ioo x (x + (j + f - x)/2)) :
    min (x - (j - 1)) ((j + f - x)/2) / 2 ≤ rad y := by
  have h1 : Int.fract y = y - (j - 1) := by
    refine Int.fract_eq_iff.2 ⟨by linarith [hx.1, hy.1], by linarith [hx.2, hy.2], (j:ℤ) - 1, by push_cast; ring⟩
  unfold rad
  rw [h1]
  refine div_le_div_of_nonneg_right (min_le_min ?_ ?_) (by norm_num)
  · linarith [hy.1]
  · linarith [hy.2]

/-! ### One probe -/

/-- **A probe which joins the wall `A`** between `v` and `b`, around the time `t`; `B` is the probe until its first contact. -/
structure Jn (k h : ℝ) (T : TestFamily) (c : ℝ) (A : Curve) (t z R : ℝ) (f : Fld (hb z R)) (C : Curve) (G : HField) (B : Curve) (v b c₁ c₂ : ℝ) (θ : ℝ → ℝ) : Prop where
  good : Good k h T c C G
  field : restrictField (N6_3Nest.semiCap R).inside G = coordField (N6_3Nest.semiCap R).inside (fun y => y + (z : ℂ)) (fun _ => 0) (chi k) f
  v0 : 0 < v
  vt : v < t
  tb : t < b
  b1 : b < 1
  mv : Mv A C (translate (z : ℂ)) v b c₁ c₂ θ
  lt : c₁ < c₂
  small : (C.part 0 c₂).trace ⊆ pt '' Metric.ball 0 (R/c)
  half : A.run v ∈ half
  start : B.start = realPt z
  finish : B.finish = A.run v
  sub : B.trace ⊆ closure IGBlueprint.half
  off : ∀ x ∈ B.trace, x ∈ A.trace → x = A.run v
  pole : pole ∉ B.trace
  whole : (C.part 0 c₂).map (translate (z : ℂ)) = B.join (A.part v b)

theorem joined {k h : ℝ} {T T' : TestFamily} {c : ℝ} (hT' : ∀ v : Curve × HField, (Word.adjacent h (-2-h), v) ∈ T' → Good k h T c v.1 v.2)
    {A : Curve} (hA : A.Simple) {t z R x ε : ℝ} (hzx : |z - x| < ε) (hε : 2*ε ≤ R/c) {f : Fld (hb z R)} {C : Curve} {G : HField}
    (hP : Probe k h T' z R f C G) (hJ : Joins (C.map (translate (z : ℂ))) A x ε t) : ∃ B v b c₁ c₂ θ, Jn k h T c A t z R f C G B v b c₁ c₂ θ := by
  have hG := hT' (C, G) hP.mem
  obtain ⟨σ, hσ, v, hv, σ', hσ', b, hb, h1, h2, h3, h4, h5⟩ := hJ
  have hFc : Continuous (translate (z : ℂ)) := N5_2.continuous_translate _
  have hFi : Function.Injective (translate (z : ℂ)) := N5_2L.translate_injective _
  obtain ⟨c₁, c₂, θ, hM, hlt, e1, e2⟩ := exists_mv hA hG.goes.simple hFc hFi hσ.1 hσ'.1 hσ'.2 hv.1.le (hv.2.trans hb.1) hb.2.le h4
  set D := C.map (translate (z : ℂ)) with hD
  have hDt : (D.part 0 σ).trace = D.run '' Icc 0 σ := N60_4Fin.part_tr D le_rfl hσ.1.le hσ.2.le
  have hsub : (D.part 0 σ).trace ⊆ (D.part 0 σ').trace := by
    rw [hDt, N60_4Fin.part_tr D le_rfl (hσ.1.trans hσ'.1).le hσ'.2.le]
    exact image_mono (Icc_subset_Icc le_rfl hσ'.1.le)
  refine ⟨D.part 0 σ, v, b, c₁, c₂, θ, hG, hP.field, hv.1, hv.2, hb.1, hb.2, hM, hlt, fun w hw => ?_, h1 ▸ h2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h6 : translate (z : ℂ) w ∈ (D.part 0 σ').trace := by
      rw [← e2, N30_2Trace.trace_map _ hFc]; exact ⟨w, hw, rfl⟩
    exact image_mono (Metric.ball_subset_ball hε) (tr_ball hzx (h5 h6))
  · rw [N60_4Fin.part_start]
    show D.start = _
    rw [hD, N62_6Fin.start_map' hFc.continuousOn, hG.goes.start]
    show translate (z:ℂ) (pt 0) = _
    have := N5_2Fin.translate_realPt z 0
    rw [zero_add] at this
    rw [← this]; unfold realPt; simp
  · rw [N60_4Fin.part_finish, h1]
  · rw [← e1, N30_2Trace.trace_map _ hFc]
    rintro _ ⟨w, hw, rfl⟩
    refine N5_2L.translate_closure (Complex.ofReal_im _) (hG.goes.upper ?_)
    rw [N60_4Fin.part_tr C le_rfl hM.pos.le (hlt.trans hM.lt).le] at hw
    obtain ⟨r, hr, rfl⟩ := hw
    exact ⟨r, ⟨hr.1, hr.2.trans (hlt.trans hM.lt).le⟩, rfl⟩
  · rw [hDt]
    rintro _ ⟨r, hr, rfl⟩ hm
    rcases hr.2.eq_or_lt with e | hlt'
    · rw [e, h1]
    · exact absurd hm (h3 r ⟨hr.1, hlt'⟩)
  · intro hp
    obtain ⟨y, -, e⟩ := h5 (hsub hp)
    exact OnePoint.coe_ne_infty y e
  · rw [e2, ← h4, N60_4Fin.join_adj D hσ.1.le hσ'.1.le]

/-- The first contact of the probe is on the arc above it. -/
theorem Jn.on {k h : ℝ} {T : TestFamily} {c : ℝ} {A : Curve} {t z R : ℝ} {f : Fld (hb z R)} {C : Curve} {G : HField} {B : Curve} {v b c₁ c₂ : ℝ} {θ : ℝ → ℝ}
    (hJ : Jn k h T c A t z R f C G B v b c₁ c₂ θ) (hs : A.start = IGBlueprint.pole) (hA : A.Simple) (hAh : A.trace ⊆ closure IGBlueprint.half) {q : ℝ}
    (hq : A.finish = realPt q) {a a' xa xb : ℝ} (ha : 0 < a) (hab : a < a') (hb : a' < 1) (hxa : A.run a = realPt xa) (hxb : A.run a' = realPt xb)
    (ho : ∀ r ∈ Ioo a a', A.run r ∈ IGBlueprint.half) (hqb : q < xb) (hby : xb < z) (hya : z < xa) : v ∈ Ioo a a' := by
  refine first_on hs hA hAh hq ha hab hb hxa hxb ho hqb hby hya (P := B.trace) (isPreconnected_Icc.image _ (run_cont B).continuousOn) hJ.sub hJ.pole
    ⟨0, ⟨le_rfl, zero_le_one⟩, hJ.start⟩ ⟨hJ.v0, (hJ.vt.trans hJ.tb).trans hJ.b1⟩ ⟨1, ⟨zero_le_one, le_rfl⟩, hJ.finish⟩ hJ.half hJ.off

/-- A wall which is followed by a probe from a rational has no other rational point after the time `t`. -/
theorem run_off {k h : ℝ} {T : TestFamily} {c : ℝ} {C : Curve} {G : HField} (hG : Good k h T c C G) {A : Curve} {y : ℚ} {x ε t : ℝ}
    (hJ : Joins (C.map (translate ((y : ℝ) : ℂ))) A x ε t) :
    ∃ (D : Set Sph) (b : ℝ), t < b ∧ (∀ r ∈ Icc t b, A.run r ∈ D) ∧ ∀ q : ℚ, q ≠ y → realPt q ∉ D := by
  obtain ⟨σ, hσ, v, hv, σ', hσ', b, hb, -, -, -, h4, -⟩ := hJ
  refine ⟨(C.map (translate ((y : ℝ) : ℂ))).trace, b, hb.1, fun r hr => ?_, fun q hq hm => ?_⟩
  · have h1 : A.run r ∈ (A.part v b).trace := by
      rw [N60_4Fin.part_tr A hv.1.le (hv.2.trans hb.1).le hb.2.le]
      exact ⟨r, ⟨hv.2.le.trans hr.1, hr.2⟩, rfl⟩
    rw [← h4, N60_4Fin.part_tr _ hσ.1.le hσ'.1.le hσ'.2.le] at h1
    obtain ⟨r', hr', e⟩ := h1
    exact ⟨r', ⟨hσ.1.le.trans hr'.1, hr'.2.trans hσ'.2.le⟩, e⟩
  · rw [N30_2Trace.trace_map _ (N5_2.continuous_translate _)] at hm
    obtain ⟨w, hw, e⟩ := hm
    refine hG.rat (q - y) (sub_ne_zero.2 hq) ?_
    have := tr_real e
    rw [this] at hw
    push_cast; exact hw

end IGBlueprint.Lib.N72_4Fin.Prb
