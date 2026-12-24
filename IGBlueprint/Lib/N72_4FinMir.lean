import IGBlueprint.Lib.N72_4FinFbb
import IGBlueprint.Lib.N36_2FinRadKer
import IGBlueprint.Lib.N66_2FinMir
import IGBlueprint.Lib.N50_2FinYCov

/-!
# Node 72.4: the reflection of the disk law

`mirror_law`: the reflection of the path and of the field takes the law of the marked pair of `p` to the law of the pair of `reflected p`. (As
`N36_2Fin.Rad.kernel_image` for a turn.)
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical ComplexConjugate

namespace IGBlueprint.Lib.N72_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit rad T hK0 marked_ordered reflected mirN Rfl mark_rfl mir_rad measurable_mirN mirN_mirN)
open IGBlueprint.Lib.N21_1Parts (DiskTerminal TerminalRead radSum termCov termRead)
open IGBlueprint.Lib.N36_2Fin.Rad (points_dWin against_congr cis_add)

/-- The conjugated test. -/
def ct (φ : DiskTest) : DiskTest := N76_1Reflection.conjTest N76_1Reflection.disk_conj φ

theorem ct_apply (φ : DiskTest) (z : ℂ) : ct φ z = φ (conj z) := rfl

theorem ct_coe (φ : DiskTest) : (ct φ : ℂ → ℝ) = fun z => φ (Complex.conjLIE z) := rfl

theorem against_ct (f : ℂ → ℝ) (φ : DiskTest) : against f (ct φ) = against (fun z => f (conj z)) φ := by
  unfold against
  have hi := Complex.conjLIE.measurePreserving.integral_comp Complex.conjLIE.toHomeomorph.measurableEmbedding (fun z => f z * ct φ z)
  refine hi.symm.trans ?_
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  show f (conj z) * φ (conj (conj z)) = _
  rw [Complex.conj_conj]

theorem green_ct (φ : DiskTest) : greenCov D (ct φ) (ct φ) = greenCov D φ φ := by
  have h := N50_2Fin.LowY.cov_iso Complex.conjLIE D φ φ
  have e : Complex.conjLIE '' D = D := by
    ext z; constructor
    · rintro ⟨w, hw, rfl⟩; exact N66_2Fin.conj_mem_D hw
    · exact fun hz => ⟨conj z, N66_2Fin.conj_mem_D hz, Complex.conj_conj z⟩
  rw [e] at h
  rw [ct_coe]; exact h

/-- The conjugated test with the opposite sign. -/
def nt (φ : DiskTest) : DiskTest := ct (-φ)

theorem against_nt (f : ℂ → ℝ) (φ : DiskTest) : against f (nt φ) = -against f (ct φ) := by
  unfold against
  rw [← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  show f z * -(φ (conj z)) = -(f z * φ (conj z)); ring

theorem green_nt (φ : DiskTest) : greenCov D (nt φ) (nt φ) = greenCov D φ φ := by
  unfold nt
  rw [green_ct]
  have e : (-φ : DiskTest) = (-1 : ℝ) • φ := (neg_one_smul ℝ φ).symm
  have hD : IsOpen D := Metric.isOpen_ball
  rw [e, N21_1Pair.disk_greenCov_smul_left hD subset_rfl, N21_1Pair.disk_greenCov_smul_right hD subset_rfl]
  ring

theorem eval_nt (h : DiskField) (φ : DiskTest) : h (nt φ) = -h (ct φ) := by
  have e : nt φ = -ct φ := by ext z; rfl
  rw [e]; exact map_neg h _

/-- The reflected field. -/
def mf (c : ℝ) (h : DiskField) : DiskField :=
  (show DiskField from -(h.comp (N76_1Reflection.conjTest N76_1Reflection.disk_conj))) + regular dWin (fun _ => c)

theorem regular_const (c : ℝ) (φ : DiskTest) : regular dWin (fun _ => c) φ = c * ∫ z, φ z := by
  exact N21_2Fin.regular_const c φ

theorem mf_apply (c : ℝ) (h : DiskField) (φ : DiskTest) : mf c h φ = -h (ct φ) + c * ∫ z, φ z := by
  rw [← regular_const]; rfl

theorem meas_mf (c : ℝ) : Measurable (mf c) :=
  N25_2.measurable_fld_iff.2 fun φ => by
    simp only [mf_apply]
    exact (N25_2.measurable_eval _).neg.add_const _

/-- The reflected field is the one of the statement. -/
theorem mf_unique {p : ConeProfile} {x : DiskPair} {g : DiskField} (h : Reflects p x g) : g = mf (3 * period (dual p.K) / 2) x.2 := by
  refine ContinuousLinearMap.ext fun φ => (h φ).trans ?_
  refine Eq.trans ?_ (mf_apply _ _ φ).symm
  rw [← regular_const, N76_1Reflection.conj_asTest N76_1Reflection.disk_conj]; rfl

/-! ### The path -/

variable {a b : CircleWord} {q β C C' : ℝ} {r : Radial}

theorem dom_mir (n : ℕ) {t : ℝ≥0} {z : ℂ} : z ∈ (mirN n r).dom t ↔ conj z ∈ r.dom t := N66_2Fin.domain_neg

theorem poisson_mir (n : ℕ) (t : ℝ≥0) (z : ℂ) : (mirN n r).poisson t z = r.poisson t (conj z) := by
  unfold Radial.poisson
  by_cases h : z ∈ (mirN n r).dom t
  · rw [ite_eq_left h, ite_eq_left ((dom_mir n).1 h)]
    obtain ⟨y, hy⟩ := (dom_mir n).1 h
    have h3 := N20_2.diskSol_conj hy
    rw [Complex.conj_conj] at h3
    have e1 : (mirN n r).g t z = conj (r.g t (conj z)) := (radialMap_eq h3).trans (congrArg conj (radialMap_eq hy).symm)
    have e2 : cis (-(mirN n r).W t) = conj (cis (-r.W t)) := N20_2.cis_neg_eq_conj _
    rw [e1, e2, ← map_mul, N20_2.radQ_conj, Complex.conj_re]
  · rw [ite_eq_right h, ite_eq_right fun h' => h ((dom_mir n).2 h')]

theorem inn_mir (h : Rfl a b) (t : ℝ≥0) : (mirN a.data.length r).innovation b q (-β) t = -r.innovation a q β t := by
  unfold Radial.innovation
  have e : ∑ i, b.ρ i * cotInt ((mirN a.data.length r).gap b i) t = -∑ i, a.ρ i * cotInt (r.gap a i) t := by
    rw [← Equiv.sum_comp h.opE, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    show b.ρ (h.po i) * cotInt ((mirN a.data.length r).gap b (h.po i)) t = _
    rw [h.mgap, h.ρ_op, h.op_po, N20_2.cotInt_reflect]; ring
  rw [e, h.wa, h.wb]
  show (-r.W t - 0 + _) / _ - _ = _
  ring

theorem against_mir (n : ℕ) (t : ℝ≥0) (φ : DiskTest) : against ((mirN n r).poisson t) φ = against (r.poisson t) (ct φ) := by
  rw [against_ct]; congr 1; funext z; exact poisson_mir n t z

theorem cov_mirN (n : ℕ) (φ : DiskTest) : termCov (mirN n r) φ = termCov r (ct φ) := by
  unfold termCov
  simp only [against_mir, green_ct]
  rfl

theorem sum_mir (h : Rfl a b) (φ : DiskTest) (n : ℕ) : radSum q (-β) b Radial.life φ n (mirN a.data.length r) = -radSum q β a Radial.life (ct φ) n r := by
  unfold radSum predictableSum
  simp only [against_mir, inn_mir h]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  show _ * (-_ - -_) = _
  ring_nf
  rfl

theorem arg_conj' {z : ℂ} (hz : z ∈ D) (v : ℝ) : (1 - z * cis v).arg = -(1 - conj z * cis (-v)).arg := by
  have e : 1 - conj z * cis (-v) = conj (1 - z * cis v) := by
    rw [N20_2.cis_neg_eq_conj]; simp
  rw [e, Complex.arg_conj]
  have h1 : 0 < (1 - z * cis v).re := by
    have h2 : ‖z * cis v‖ < 1 := by rw [norm_mul, N36_2Fin.Rad.norm_cis, mul_one]; exact mem_ball_zero_iff.1 hz
    have h3 := (Complex.abs_re_le_norm (z * cis v)).trans_lt h2
    rw [Complex.sub_re, Complex.one_re]; linarith [(abs_lt.1 h3).2]
  rw [ite_eq_right, neg_neg]
  intro h4
  have := Complex.arg_eq_pi_iff.1 h4
  linarith [this.1]

theorem harmonic_mir (h : Rfl a b) {z : ℂ} (hz : z ∈ D) :
    b.harmonic q C' z = -a.harmonic q C (conj z) + (C + C' - a.total * π / Real.sqrt q) := by
  unfold CircleWord.harmonic
  have e1 : ∑ i, b.ρ i * b.v i = 2 * π * a.total - ∑ i, a.ρ i * a.v i := by
    unfold CircleWord.total
    rw [← Equiv.sum_comp h.opE, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    show b.ρ (h.po i) * b.v (h.po i) = _
    rw [h.ρ_op, h.v_op, h.op_po]; ring
  have e2 : ∑ i, b.ρ i / Real.sqrt q * (1 - z * cis (-b.v i)).arg = -∑ i, a.ρ i / Real.sqrt q * (1 - conj z * cis (-a.v i)).arg := by
    rw [← Equiv.sum_comp h.opE, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    show b.ρ (h.po i) / _ * (1 - z * cis (-b.v (h.po i))).arg = _
    rw [h.ρ_op, h.v_op, h.op_po]
    have : cis (-(2 * π - a.v i)) = cis (a.v i) := by
      have := N21_2.cis_int (-1)
      rw [show -(2 * π - a.v i) = a.v i + 2 * π * ((-1 : ℤ) : ℝ) by push_cast; ring, cis_add, this, mul_one]
    rw [this, arg_conj' hz]; ring
  rw [e1, e2, h.wa, h.wb, arg_conj' hz]
  ring_nf

/-! ### The kernel -/

theorem mirror_kernel (hq : 0 < q) (h : Rfl a b) (ha : a.ordered) (hk : ¬a.killed) (hk' : ¬b.killed)
    (hl : radial q (-β / Real.sqrt q) b = (radial q (β / Real.sqrt q) a).map (mirN a.data.length)) :
    diskK q (-β) C' b = (diskK q β C a).map fun x => (mirN a.data.length x.1, mf (C + C' - a.total * π / Real.sqrt q) x.2) := by
  have hb := h.ordered ha
  set d := C + C' - a.total * π / Real.sqrt q with hd
  set ψ := mirN a.data.length with hψ
  have hψm : Measurable ψ := measurable_mirN _
  obtain ⟨P, hP⟩ := N21_1Parts.exists_diskTerminal (b := β) (C := C) hq ha hk
  obtain ⟨Q, hQ⟩ := N21_1Parts.exists_diskTerminal (b := -β) (C := C') hq hb hk'
  rw [RepDisk.diskK_eq_terminal hq ha hk hP]
  have hΦ : Measurable fun x : DiskPair => (ψ x.1, mf d x.2) := (hψm.comp measurable_fst).prodMk ((meas_mf _).comp measurable_snd)
  refine RepDisk.diskK_eq_terminal hq hb hk' ⟨?_, fun φ => ?_⟩
  · rw [Measure.map_map measurable_fst hΦ, hl, ← hP.1, Measure.map_map hψm measurable_fst]; rfl
  obtain ⟨J, hJ, hJc⟩ := hP.2 (nt φ)
  obtain ⟨J₁, hJ₁, -⟩ := hP.2 (ct φ)
  obtain ⟨J', hJ', -⟩ := hQ.2 φ
  have hns : ∀ n r, radSum q β a Radial.life (nt φ) n r = -radSum q β a Radial.life (ct φ) n r := fun n r => by
    unfold radSum predictableSum
    simp only [against_nt, intervalIntegral.integral_neg]
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hJJ : ∀ᵐ r ∂radial q (β / Real.sqrt q) a, J' (ψ r) = J r := by
    have h3 : TendstoInMeasure (radial q (β / Real.sqrt q) a) (radSum q β a Radial.life (nt φ)) atTop fun r => J' (ψ r) := by
      intro e he
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hJ'.2 e he) (fun _ => zero_le) fun n => ?_
      rw [hl]
      refine (measure_mono_ae ?_).trans (Measure.le_map_apply hψm.aemeasurable _)
      refine Eventually.of_forall fun r hr => ?_
      show _ ≤ edist (radSum q (-β) b Radial.life φ n (ψ r)) _
      rw [sum_mir h, ← hns]; exact hr
    exact tendstoInMeasure_ae_unique h3 hJ.2
  have hm : against (b.harmonic q C') φ = against (a.harmonic q C) (nt φ) + d * ∫ z, φ z := by
    rw [against_nt, against_ct, against_congr fun w hw => harmonic_mir (C := C) h hw]
    have h1 : Integrable fun z => a.harmonic q C (conj z) * φ z := by
      refine N21_2Fin.integrable_mul_test ?_ φ
      exact (N40_2Rep.contOn_harmonic a q C).comp (Complex.continuous_conj.continuousOn) fun w hw => N76_1Reflection.disk_conj hw
    unfold against
    rw [← integral_neg, ← integral_const_mul]
    refine Eq.trans ?_ (integral_add h1.neg ((N21_2Fin.integrable_test φ).const_mul d))
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    show (-a.harmonic q C (conj z) + d) * φ z = -(a.harmonic q C (conj z) * φ z) + d * φ z; ring
  have hcov : ∀ r, termCov (ψ r) φ = termCov r (nt φ) := fun r => by
    rw [cov_mirN]
    unfold termCov
    simp only [against_nt, neg_mul_neg, green_nt, green_ct]
  refine ⟨J', hJ', fun A hA => ?_⟩
  rw [setIntegral_map (f := fun x : DiskPair => cis (x.2 φ)) (measurable_fst hA)
    ((N21_2Fin.measurable_cis_pair φ).comp measurable_snd).aestronglyMeasurable hΦ.aemeasurable]
  have e1 : ∀ x : DiskPair, cis ((mf d x.2) φ) = cis (x.2 (nt φ)) * cis (d * ∫ z, φ z) := fun x => by
    rw [mf_apply, cis_add, eval_nt]
  simp only [e1]
  rw [integral_mul_const]
  have h1 := hJc (ψ ⁻¹' A) (hψm hA)
  rw [show (fun x : DiskPair => (ψ x.1, mf d x.2)) ⁻¹' (Prod.fst ⁻¹' A) = Prod.fst ⁻¹' (ψ ⁻¹' A) from rfl, h1,
    ← integral_mul_const]
  have h2 := N21_1Parts.ae_termRead (μ := -β / Real.sqrt q) hq hb φ
  have hmr : Measurable fun r => charGaussian (against (b.harmonic q C') φ - J' r) (termRead φ r) := by
    have h4 := hJ'.1
    have h5 := N21_1Parts.measurable_termRead φ
    unfold charGaussian
    fun_prop
  rw [setIntegral_congr_ae (g := fun r => charGaussian (against (b.harmonic q C') φ - J' r) (termRead φ r)) hA
    (h2.mono fun r hr _ => by rw [hr.1])]
  rw [hl, setIntegral_map hA hmr.aestronglyMeasurable hψm.aemeasurable]
  refine setIntegral_congr_ae (hψm hA) ?_
  rw [hl] at h2
  filter_upwards [hJJ, ae_of_ae_map hψm.aemeasurable h2] with r hr hr2 _
  rw [hr2.1, hr, hcov, hm]
  unfold charGaussian cis
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

end IGBlueprint.Lib.N72_4Fin
