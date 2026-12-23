import IGBlueprint.Lib.N79_1ForSca
import IGBlueprint.Lib.N79_1FogTop
import IGBlueprint.Lib.N28_4FinRay
import IGBlueprint.Lib.N28_4FinAlign

/-!
# Node 79.1, second line: the good samples

The two plane lines of the sample are good and have indices aligned with their fields, the path of the disc has all restarts, and the plane line of the raised field follows
its rays. All of this holds for almost every sample.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1For

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1Fog IGBlueprint.Lib.N21_1Pair IGBlueprint.Lib.N22_1Fin
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N28_4Fin (Nice)
open IGBlueprint.Lib.N79_1ForP (rLine FollowsR)

variable {p : PairParameters}

theorem prob (hp : p.good) : IsProbabilityMeasure (wpField (ps p).r) := (Classical.epsilon_spec
    (N21_2.existsUnique_isWPField_seed (ps_good hp)).exists : IsWPField (wpField (ps p).r)).1

/-- A property of almost every pair of a ray and its field, for the first line. -/
theorem ae_one (hp : p.good) {Q : PlanePair (ps p) → Prop} (h : ∀ᵐ x ∂entrance (ps p), Q x) : ∀ᵐ k ∂wpField (ps p).r, Q (one p k, k) := by
  rw [N29_1.entrance_eq_map (ps_good hp) (one_version hp)] at h
  exact ae_of_ae_map ((one_version hp).1.prodMk measurable_id).aemeasurable h

/-- The same for the second line. -/
theorem ae_two (hp : p.good) {Q : PlanePair (ps p) → Prop} (h : ∀ᵐ x ∂entrance (ps p), Q x) :
    ∀ᵐ k ∂wpField (ps p).r, Q (two p k, k.raise p.d) := by
  have h1 := ae_one hp h
  rw [← N29_1.wpField_map_raise (ps_good hp) p.d] at h1
  exact ae_of_ae_map (N29_1.measurable_modField_raise (N21_2.seed_r_pos (ps_good hp)) p.d).aemeasurable h1

theorem tip_of_nice {e : PlaneRay} (h : Nice e) (s : ℝ) : e.atTip s := (((h.full.can.2 s).1).2.2.2 s le_rfl).2.1

theorem props_of_nice {e : PlaneRay} (h : Nice e) : N29_1.TipProps e := ⟨h.cont, ((h.full.can.2 0).1).1, h.top⟩

/-- **The path of the disc has all restarts.** -/
theorem ae_allGen (hp : p.good) {v : ℝ} {Y : Smp p → Radial} {φ : Smp p → DiskField} (hYm : Measurable Y) (hφm : Measurable φ)
    (hY : ∀ᵐ k ∂wpField (ps p).r, Carries p v k (Y k))
    (hJ : ∀ t : ℝ≥0, JointAt p.q (cst p) (fore p v) ((wpField (ps p).r).map (trip p Y φ)) t) : ∀ᵐ k ∂wpField (ps p).r, AllGen (Y k).W := by
  have i0 := prob hp
  have hT : Measurable (trip p Y φ) := (measurable_gap hp).prodMk (hYm.prodMk hφm)
  have hC : ∀ᵐ k ∂wpField (ps p).r, (trip p Y φ k).2.1 ∈ N21_3.Cset := hY.mono fun k hk => ⟨hk.marked.1.1, hk.marked.1.2.1⟩
  set μ : Measure (ℝ × DiskPair) := (wpField (ps p).r).map (trip p Y φ) with hμ
  have iμ : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).2 i0
  have a1 : ∀ᵐ z ∂μ, z.1 ∈ Ioo 0 (2 * π) ∧ Marked z.2.1 (fore p v z.1) :=
    ae_push hp hT hC (q := fun z => z.1 ∈ Ioo 0 (2 * π) ∧ Marked z.2.1 (fore p v z.1)) (hY.mono fun k hk => ⟨hk.mem, hk.marked⟩)
  obtain ⟨κ, hκ, hG⟩ := N24_2Fin.exists_givenL_code (P := μ) (S := RadialCode × DiskField) (F := Prod.fst) (G := Prod.snd) measurable_fst measurable_snd
    (c := fun y : DiskPair => (encodeRadial y.1, y.2)) (d := fun c => (decodeRadial c.1, c.2))
    ((measurable_encodeRadial.comp measurable_fst).prodMk measurable_snd)
    ((measurable_decodeRadial.comp measurable_fst).prodMk measurable_snd)
    (a1.mono fun z hz => Prod.ext (decodeRadial_encode ⟨hz.2.1.1, hz.2.1.2.1⟩) rfl)
  set ν : Measure ℝ := μ.map Prod.fst with hνd
  have iν : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 iμ
  have hμν : μ = ν ⊗ₘ κ := by
    have h := hG.map_eq
    rwa [show (fun z : ℝ × DiskPair => (z.1, z.2)) = id from rfl, Measure.map_id] at h
  have a1' := a1
  rw [hμν] at a1'
  have b0 : ∀ᵐ x ∂ν, x ∈ Ioo 0 (2 * π) := by
    filter_upwards [Measure.ae_ae_of_ae_compProd a1'] with x hx
    obtain ⟨y, hy⟩ := hx.exists
    exact hy.1
  have b1 : ∀ᵐ x ∂ν, κ x = diskK p.q 0 (cst p) (fore p v x) :=
    fibre_law hp.1.1 (b0.mono fun x hx => fore_legal hp v hx) (a1'.mono fun _ h => h.2) fun m n => hμν ▸ hJ _
  have hE : MeasurableSet {z : ℝ × DiskPair | radialValidityEvent 3 z.2.1} :=
    measurableSet_setOf.2 ((measurable_radialValidityEvent 3).comp measurable_snd.fst)
  have b2 : ∀ᵐ z ∂μ, radialValidityEvent 3 z.2.1 := by
    rw [hμν, Measure.ae_compProd_iff hE]
    filter_upwards [b0, b1] with x c0 c1
    have hl := (fore_legal hp v c0).1
    have hm : (diskK p.q 0 (cst p) (fore p v x)).map Prod.fst = radial p.q (0 / √p.q) (fore p v x) :=
      ((N35_2Fin.diskK_spec p.q 0 (cst p) hp.1.1).2 _ hl).1.1
    rw [c1]
    exact ae_of_ae_map (p := fun r => radialValidityEvent 3 r) measurable_fst.aemeasurable (hm ▸ ae_radialValidityEvent (μ := 0 / √p.q) hp.1.1 hl)
  filter_upwards [ae_of_ae_map hT.aemeasurable b2, hY] with k h1 h2
  exact N40_2Cor.allGen_of_event h2.marked.2.1 ⟨h2.marked.1.1, h2.marked.1.2.1⟩ h1

/-- The turns between a lift of the first line and its chart are whole. -/
theorem whole_int (k : Smp p) (i : ℤ) : ∃ N : ℤ, whole p k i = N := by
  have h : ((fracTurn ((one p k).U 1) : ℝ) : Real.Angle) = (((one p k).U 1 : ℝ) : Real.Angle) := ang_cis _
  obtain ⟨n, hn⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 h.symm
  refine ⟨i + n, ?_⟩
  unfold whole
  rw [hn, mul_div_cancel_left₀ _ (by positivity)]
  push_cast; ring

/-- A point with the argument of the cover, divided by the exponential of a logarithm. -/
theorem polar_of {c l u x : ℂ} (hc : Complex.exp (Complex.I * c) = u) (hl : Complex.exp l = u / x) :
    x = (‖x‖ : ℂ) * Complex.exp (((c.re - l.im : ℝ) : ℂ) * Complex.I) := by
  have h : x = Complex.exp (Complex.I * c - l) := by
    rw [Complex.exp_sub, hc, hl, div_div_cancel₀]
    intro h; rw [h, zero_div] at hl; exact Complex.exp_ne_zero _ hl
  have h1 : ‖x‖ = Real.exp (-c.im - l.re) := by
    rw [h, Complex.norm_exp]; congr 1; simp
  rw [h1, Complex.ofReal_exp, ← Complex.exp_add]
  conv_lhs => rw [h]
  congr 1
  apply Complex.ext <;> simp

end IGBlueprint.Lib.N79_1For
