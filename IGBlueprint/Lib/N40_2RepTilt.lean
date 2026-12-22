import IGBlueprint.Lib.N40_2RepStep
import IGBlueprint.Lib.N22_1FinRs
import IGBlueprint.Lib.N24_2FinSurv
import IGBlueprint.Lib.N20_2Acc

/-!
# Node 40.2, repaired form: the past of the path does not see the field away from its trace

Let `θ` be smooth with compact support in the disk. On an event of the past at the time `t` where the support of `θ` avoids
the trace, the field `b + θ` is absolutely continuous with respect to the field `b`, and the path which is read from `b + θ`
has the same past at `t` (`tilt_null`, `tilt_past`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory ProbabilityTheory TopologicalSpace
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_2Rep
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N40_2Cor IGBlueprint.Lib.N22_1Fin
open LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm LQGMetric.MarkovExt

variable {p : Seed} {a : CircleWord}

/-- What is used about the path at the time `t`. -/
def Fine (d : Radial) : Prop := d.life = ⊤ ∧ d.valid

theorem residual_isOpen {d : Radial} (h : Fine d) (t : ℝ≥0) : IsOpen (d.residual t) :=
  (N21_1Pair.radial_residual_open h.2 (by rw [h.1]; exact ENNReal.coe_lt_top)).1

/-- `-Δθ/2π` as a test of the disk. -/
def psi (θ : zsSub (dWin : Set ℂ)) : DiskTest := cmTestOn θ

/-- A test of the disk as a test of the plane. -/
def tC (φ : DiskTest) : TestC := LQGMetric.MarkovGerm.extC dWin φ

theorem tC_coe (φ : DiskTest) : ⇑(tC φ) = φ := LQGMetric.MarkovGerm.coe_extC φ

theorem psi_apply (θ : zsSub (dWin : Set ℂ)) (z : ℂ) : psi θ z = lapT θ z := rfl

theorem add_smul_psi (φ : DiskTest) (u : ℝ) (θ : zsSub (dWin : Set ℂ)) :
    ((φ + u • psi θ : DiskTest) : ℂ → ℝ) = (tC φ + u • lapT θ : TestC) := by
  funext z
  show φ z + u * psi θ z = tC φ z + u * lapT θ z
  rw [tC_coe, psi_apply]

theorem mean_psi {M : DiskField} {A : Set ℂ} (hA : IsOpen A) (hM : HarmonicDist M A) (θ : zsSub (dWin : Set ℂ))
    (hθ : tsupport θ.1 ⊆ A) : M (psi θ) = 0 := by
  obtain ⟨g, hg, hr⟩ := hM
  rw [hr _ ((lapT_tsupport θ).trans hθ)]
  exact LQGMetric.HarmLoc.integral_mul_cmTest_of_harmonic hA hg (zsTest θ.2) hθ

theorem green_psi {d : Radial} (hd : Fine d) (t : ℝ≥0) (θ : zsSub (dWin : Set ℂ))
    (hθ : tsupport θ.1 ⊆ d.residual t) (hne : (d.residual t).Nonempty) (φ : DiskTest) (u : ℝ) :
    greenCov (d.residual t) (φ + u • psi θ : DiskTest) (φ + u • psi θ : DiskTest) =
      greenCov (d.residual t) φ φ + 2 * (u * ∫ z, φ z * θ.1 z) + u ^ 2 * gradEnergy θ.1 := by
  have hA := residual_isOpen hd t
  let A : Opens ℂ := ⟨d.residual t, hA⟩
  have hsub : A ≤ dWin := fun z hz => by
    show z ∈ (dWin : Set ℂ)
    have : (dWin : Set ℂ) = D := points_dWin
    rw [this]; exact hz.1
  have hanch : Anch A := anch_of_adm (InteractingSLE.GFF.zbAdmissible_mono hsub N21_1Pair.diskWin_admissible) hne
  let θ' : zsSub (A : Set ℂ) := ⟨(u • θ).1, (u • θ).2.1, (u • θ).2.2.1,
    (closure_mono (Function.support_const_smul_subset u θ.1)).trans hθ⟩
  have e2 : (u • lapT θ : TestC) = lapT θ' := by
    rw [← lapT_smul]; exact lapT_congr rfl
  have e0 : (φ : ℂ → ℝ) = tC φ := (tC_coe φ).symm
  rw [add_smul_psi, e2, e0]
  refine (gc_add_lap (A := A) hanch hne (tC φ) θ').trans ?_
  rw [en_eq_grad θ'.2, show θ'.1 = (u • θ).1 from rfl, gradEnergy_smul']
  congr 3
  rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun z => by
    show (u * θ.1 z) * tC φ z = _
    ring)

/-- The event that the past at `t` lies in `B`. -/
def pastEv (t : ℝ≥0) (B : Set PastR) : Set DiskPair := {x | x.1.past t ∈ B}

theorem measurableSet_pastEv (t : ℝ≥0) {B : Set PastR} (hB : MeasurableSet B) : MeasurableSet (pastEv t B) :=
  ((N20_1Z.measurable_past t).comp measurable_fst) hB

/-- **Characters on an event of the past change under the direction `θ` as Gaussian ones.** -/
theorem char_past (hq : 0 < p.q) (ho : a.ordered) (hf : ∀ᵐ d ∂rlaw p a, Fine d) (t : ℝ≥0) {B : Set PastR}
    (hB : MeasurableSet B) (θ : zsSub (dWin : Set ℂ))
    (hθ : ∀ᵐ d ∂rlaw p a, d.past t ∈ B → (d.residual t).Nonempty ∧ tsupport θ.1 ⊆ d.residual t) (φ : DiskTest) (u : ℝ) :
    ∫ x in pastEv t B, cis (x.2 (φ + u • psi θ)) ∂dlaw p a =
      (Real.exp (-(u ^ 2 * gradEnergy θ.1 / 2) - u * ∫ z, φ z * θ.1 z) : ℂ) *
        ∫ x in pastEv t B, cis (x.2 φ) ∂dlaw p a := by
  have := isProb_dlaw (p := p) hq ho
  have hE := measurableSet_pastEv t hB
  have hτ : RecordStop (rlaw p a) Radial.past fun _ => t := by
    refine ⟨aemeasurable_const, fun s => ?_⟩
    by_cases h : t ≤ s
    · exact ⟨univ, @MeasurableSet.univ _ (observed fun d : Radial => d.past s), ae_of_all _ fun d => by simp [h]⟩
    · exact ⟨∅, @MeasurableSet.empty _ (observed fun d : Radial => d.past s), ae_of_all _ fun d => by simp [h]⟩
  obtain ⟨-, -, M, hMs, hM⟩ := (RepDisk.diskKernels_diskK (b := p.b) (C := p.C) hq).2 a ho
  have hG := (hM _ hτ).1
  have hf' := ae_dlaw_fst hq ho hf
  have hu : (dlaw p a).restrict {x | ((t : ℝ≥0) : ℝ≥0∞) < x.1.life} = dlaw p a := by
    rw [Measure.restrict_congr_set (t := univ) (eventuallyEqSet_univ.2 ?_), Measure.restrict_univ]
    filter_upwards [hf'] with x hx
    show _ < x.1.life
    rw [hx.1]; exact ENNReal.coe_lt_top
  rw [hu] at hG
  obtain ⟨-, -, hG⟩ := hG
  have hle : readSigma (dlaw p a) (fun x : DiskPair => x.1.record a t) ≤ (inferInstance : MeasurableSpace DiskPair) := N21_3.readSigma_le _ _
  have hEr : MeasurableSet[readSigma (dlaw p a) fun x : DiskPair => x.1.record a t] (pastEv t B) :=
    MeasurableSpace.measurableSet_generateFrom ⟨hE, pastEv t B, ⟨Prod.snd ⁻¹' (Prod.fst ⁻¹' B),
      measurable_snd (measurable_fst hB), rfl⟩, ae_of_all _ fun _ => Iff.rfl⟩
  have key (φ : DiskTest) : ∫ x in pastEv t B, cis (x.2 φ) ∂dlaw p a =
      ∫ x in pastEv t B, charGaussian (M x.1 t φ) (greenCov (x.1.residual t) φ φ) ∂dlaw p a := by
    have hi : Integrable (fun x : DiskPair => cis (x.2 φ)) (dlaw p a) :=
      Integrable.of_bound ((N21_2Fin.measurable_cis_pair φ).comp measurable_snd).aestronglyMeasurable 1
        (ae_of_all _ fun x => (norm_cis' _).le)
    rw [← setIntegral_condExp hle hi hEr]
    exact integral_congr_ae (ae_restrict_of_ae (hG φ))
  rw [key, key, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem hE, ae_restrict_of_ae hf', ae_restrict_of_ae (ae_dlaw_fst hq ho hθ),
    ae_restrict_of_ae (ae_dlaw_fst hq ho hMs)] with x h1 h2 h3 h4
  obtain ⟨hne, hs⟩ := h3 h1
  have h5 := (h4 t (by rw [h2.1]; exact ENNReal.coe_lt_top)).2.1
  have e1 : M x.1 t (φ + u • psi θ) = M x.1 t φ := by
    rw [map_add, map_smul, mean_psi (residual_isOpen h2 t) h5 θ hs, smul_zero, add_zero]
  rw [e1, green_psi h2 t θ hs hne]
  unfold charGaussian
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast; ring

/-! ### Exponential moments and the shifted law -/

theorem integrable_exp_field (p : Seed) (a : CircleWord) (ψ : DiskTest) (c : ℝ) :
    Integrable (fun g : DiskField => Real.exp (c * g ψ)) (fieldLaw p a) := by
  have hc := contOn_harmonic a p.q p.C
  have hm : LocallyIntegrableOn (a.harmonic p.q p.C) (points dWin) := hc.locallyIntegrableOn dWin.isOpen.measurableSet
  have h := N25_2.gff_gffLaw N21_1Pair.diskWin_admissible hm
  have := h.1
  set m := ∫ z, a.harmonic p.q p.C z * ψ z
  have h1 : HasGaussianLaw (fun g : DiskField => g ψ - m) (fieldLaw p a) := h.2.2.gaussian.hasGaussianLaw_eval ψ
  have hY : Measurable fun g : DiskField => g ψ - m := (measurable_distOn_apply ψ).sub_const _
  have h2 := h1.isGaussian_map
  have h3 := integrable_exp_mul_gaussianReal (μ := ((fieldLaw p a).map fun g : DiskField => g ψ - m)[id])
    (v := Var[id; (fieldLaw p a).map fun g : DiskField => g ψ - m].toNNReal) c
  rw [← IsGaussian.eq_gaussianReal] at h3
  case h => exact h2
  have h4 := (h3.comp_measurable hY).mul_const (Real.exp (c * m))
  refine h4.congr (ae_of_all _ fun g => ?_)
  show Real.exp (c * (g ψ - m)) * Real.exp (c * m) = _
  rw [← Real.exp_add]; congr 1; ring

theorem integrable_exp_dlaw (hq : 0 < p.q) (ho : a.ordered) (ψ : DiskTest) (c : ℝ) :
    Integrable (fun x : DiskPair => Real.exp (c * x.2 ψ)) (dlaw p a) := by
  have h := integrable_exp_field p a ψ c
  rw [← (dlaw_coupling hq ho).2] at h
  exact h.comp_measurable measurable_snd

section Shifted

variable (hq : 0 < p.q) (ho : a.ordered) (hf : ∀ᵐ d ∂rlaw p a, Fine d) (t : ℝ≥0) {B : Set PastR}
  (hB : MeasurableSet B) (θ : zsSub (dWin : Set ℂ))
  (hθ : ∀ᵐ d ∂rlaw p a, d.past t ∈ B → (d.residual t).Nonempty ∧ tsupport θ.1 ⊆ d.residual t)
include hq ho hf hB hθ

/-- The density of the shift. -/
def dens (θ : zsSub (dWin : Set ℂ)) (x : DiskPair) : ℝ := Real.exp (x.2 (psi θ) - gradEnergy θ.1 / 2)

omit hq ho hf hB hθ in
theorem measurable_dens : Measurable (dens θ) :=
  Real.measurable_exp.comp (((measurable_distOn_apply _).comp measurable_snd).sub_const _)

theorem char_real (φ : DiskTest) : ∫ x in pastEv t B, cis (x.2 φ) * (dens θ x : ℂ) ∂dlaw p a =
    cis (∫ z, φ z * θ.1 z) * ∫ x in pastEv t B, cis (x.2 φ) ∂dlaw p a := by
  have := isProb_dlaw (p := p) hq ho
  have h1 := exp_of_imag (μ := (dlaw p a).restrict (pastEv t B)) (X := fun x => x.2 (psi θ))
    (f := fun x => cis (x.2 φ)) ((measurable_distOn_apply _).comp measurable_snd).aemeasurable
    (fun c => (integrable_exp_dlaw hq ho (psi θ) c).integrableOn)
    ((N21_2Fin.measurable_cis_pair φ).comp measurable_snd).aestronglyMeasurable (C := 1)
    (ae_of_all _ fun x => (norm_cis' _).le)
    (c := ∫ x in pastEv t B, cis (x.2 φ) ∂dlaw p a) (a := gradEnergy θ.1 / 2)
    (b := Complex.I * (∫ z, φ z * θ.1 z : ℝ)) (fun u => ?_) 1
  · have e : ∀ x : DiskPair, cis (x.2 φ) * (dens θ x : ℂ) =
        cis (x.2 φ) * Complex.exp (1 * (x.2 (psi θ) : ℝ)) * Complex.exp (-(gradEnergy θ.1 / 2 : ℝ)) := fun x => by
      unfold dens
      rw [Complex.ofReal_exp, mul_assoc, ← Complex.exp_add]
      congr 2; push_cast; ring
    simp only [e]
    rw [integral_mul_const, h1, mul_assoc, ← Complex.exp_add, mul_comm]
    congr 1
    unfold cis
    congr 1
    push_cast; ring
  · have h2 := char_past hq ho hf t hB θ hθ φ u
    rw [mul_comm] at h2
    refine Eq.trans (integral_congr_ae (ae_of_all _ fun x => ?_)) (h2.trans ?_)
    · show cis (x.2 φ) * Complex.exp (u * Complex.I * (x.2 (psi θ) : ℝ)) = cis (x.2 (φ + u • psi θ))
      rw [map_add, map_smul, N21_2.cis_add]
      congr 1
      unfold cis; congr 1; rw [smul_eq_mul]; push_cast; ring
    · congr 1
      rw [Complex.ofReal_exp]
      congr 1
      push_cast
      ring_nf
      rw [Complex.I_sq]; ring

/-- **Cameron--Martin on an event of the past.** -/
theorem map_past : ((dlaw p a).restrict (pastEv t B)).map (fun x => x.2 + regular dWin θ.1) =
    (((dlaw p a).restrict (pastEv t B)).withDensity fun x => ENNReal.ofReal (dens θ x)).map Prod.snd := by
  have := isProb_dlaw (p := p) hq ho
  have hd := measurable_dens θ
  have hsh : Measurable fun x : DiskPair => x.2 + regular dWin θ.1 := (N25_2.measurable_add_fld _).comp measurable_snd
  have hi : Integrable (dens θ) ((dlaw p a).restrict (pastEv t B)) := by
    have h1 := (integrable_exp_dlaw hq ho (psi θ) 1).mul_const (Real.exp (-(gradEnergy θ.1 / 2)))
    refine (h1.congr (ae_of_all _ fun x => ?_)).integrableOn
    show _ * _ = dens θ x
    unfold dens
    rw [← Real.exp_add]; congr 1; ring
  have hfin : IsFiniteMeasure (((dlaw p a).restrict (pastEv t B)).withDensity fun x => ENNReal.ofReal (dens θ x)) :=
    isFiniteMeasure_withDensity_ofReal hi.2
  refine N24_2Fin.fld_law_ext fun φ => ?_
  rw [integral_map hsh.aemeasurable (N21_2Fin.measurable_cis_pair φ).aestronglyMeasurable,
    integral_map measurable_snd.aemeasurable (N21_2Fin.measurable_cis_pair φ).aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hd.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have e1 : ∀ x : DiskPair, cis ((x.2 + regular dWin θ.1) φ) = cis (∫ z, φ z * θ.1 z) * cis (x.2 φ) := fun x => by
    show cis (x.2 φ + regular dWin θ.1 φ) = _
    rw [N21_2.cis_add, mul_comm, N25_2.regular_apply
      (θ.2.1.continuous.locallyIntegrable.locallyIntegrableOn _)]
    simp only [mul_comm]
  have e2 : ∀ x : DiskPair, (ENNReal.ofReal (dens θ x)).toReal • cis (x.2 φ) = cis (x.2 φ) * (dens θ x : ℂ) := fun x => by
    rw [ENNReal.toReal_ofReal (show 0 ≤ dens θ x from (Real.exp_pos _).le), Complex.real_smul, mul_comm]
  simp only [e1, e2]
  rw [integral_const_mul, char_real hq ho hf t hB θ hθ φ]

/-- **Null sets of the field stay null under the shift.** -/
theorem tilt_null {S : Set DiskField} (hS : MeasurableSet S)
    (h0 : ∀ᵐ x ∂dlaw p a, x.1.past t ∈ B → x.2 ∉ S) :
    ∀ᵐ x ∂dlaw p a, x.1.past t ∈ B → x.2 + regular dWin θ.1 ∉ S := by
  have hE := measurableSet_pastEv t hB
  have hsh : Measurable fun x : DiskPair => x.2 + regular dWin θ.1 := (N25_2.measurable_add_fld _).comp measurable_snd
  have h1 := congrArg (fun μ : Measure DiskField => μ S) (map_past hq ho hf t hB θ hθ)
  simp only [Measure.map_apply hsh hS, Measure.map_apply measurable_snd hS] at h1
  have h2 : ((dlaw p a).restrict (pastEv t B)) (Prod.snd ⁻¹' S) = 0 := by
    rw [Measure.restrict_apply (measurable_snd hS), measure_eq_zero_iff_ae_notMem]
    filter_upwards [h0] with x hx h
    exact hx h.2 h.1
  rw [withDensity_absolutelyContinuous _ _ h2, Measure.restrict_apply (hsh hS), measure_eq_zero_iff_ae_notMem] at h1
  filter_upwards [h1] with x hx h3 h4
  exact hx ⟨h4, h3⟩

end Shifted

/-- **The past of the path does not see the field away from its trace.** -/
theorem tilt_past {F : CircleWord → DiskField → Radial} (hF : Choice p F) (hq : 0 < p.q) (ho : a.ordered) (hl : a.legal)
    (hf : ∀ᵐ d ∂rlaw p a, Fine d) (t : ℝ≥0) {B : Set PastR} (hB : MeasurableSet B) (θ : zsSub (dWin : Set ℂ))
    (hθ : ∀ᵐ d ∂rlaw p a, d.past t ∈ B → (d.residual t).Nonempty ∧ tsupport θ.1 ⊆ d.residual t) :
    ∀ᵐ b ∂fieldLaw p a, (F a b).past t ∈ B → (F a (b + regular dWin θ.1)).past t ∈ B := by
  have hS : MeasurableSet {b : DiskField | (F a b).past t ∈ B} := ((N20_1Z.measurable_past t).comp (hF.ver a hl).1) hB
  have h1 := tilt_null hq ho hf t hB θ hθ hS.compl (by
    filter_upwards [(hF.ver a hl).2] with x hx h2 h3
    refine h3 ?_
    show (F a x.2).past t ∈ B
    rw [hx]; exact h2)
  have h2 := ae_read hF hq ho hl h1
  filter_upwards [h2] with b hb h3
  exact not_not.1 (hb h3)

theorem residual_nonempty {d : Radial} (h : Fine d) (t : ℝ≥0) : (d.residual t).Nonempty := by
  have h1 := h.2.2 t (by rw [h.1]; exact ENNReal.coe_lt_top)
  have h2 : radialInv d.W t 0 ∈ radialDomain d.W t := h1.2.2.1.mapsTo (by simp [D])
  rw [h1.2.2.2.2.2] at h2
  exact ⟨_, connectedComponentIn_subset _ _ h2⟩

theorem residual_zero {d : Radial} (h : Fine d) : d.residual 0 = D := by
  have h1 := h.2.2 0 (by rw [h.1]; exact ENNReal.coe_lt_top)
  refine subset_antisymm sdiff_subset fun z hz => ⟨hz, ?_⟩
  rintro ⟨s, hs, rfl⟩
  have hs0 : s = 0 := le_antisymm hs.2 hs.1
  subst hs0
  have h2 : ‖radialTip d.W 0‖ < 1 := by
    have : d.tip 0 ∈ Metric.ball (0 : ℂ) 1 := hz
    rwa [mem_ball_zero_iff] at this
  rw [N20_2.radialTip_time_zero h1, norm_cis'] at h2
  exact lt_irrefl _ h2

/-- **The law of the shifted field is absolutely continuous.** -/
theorem quasi (hq : 0 < p.q) (ho : a.ordered) (hf : ∀ᵐ d ∂rlaw p a, Fine d) (θ : zsSub (dWin : Set ℂ))
    {S : Set DiskField} (hS : MeasurableSet S) (h0 : ∀ᵐ b ∂fieldLaw p a, b ∉ S) :
    ∀ᵐ b ∂fieldLaw p a, b + regular dWin θ.1 ∉ S := by
  have hsh : Measurable fun b : DiskField => b + regular dWin θ.1 := N25_2.measurable_add_fld _
  rw [← (dlaw_coupling hq ho).2] at h0 ⊢
  have h1 := tilt_null (S := S) hq ho hf 0 MeasurableSet.univ θ (by
    filter_upwards [hf] with d hd _
    refine ⟨residual_nonempty hd 0, ?_⟩
    rw [residual_zero hd, ← points_dWin]; exact θ.2.2.2) hS
    ((ae_of_ae_map measurable_snd.aemeasurable h0).mono fun x hx _ => hx)
  refine (ae_map_iff measurable_snd.aemeasurable (hsh hS.compl)).2 ?_
  filter_upwards [h1] with x hx
  exact hx trivial

end IGBlueprint.Lib.N40_2Rep
