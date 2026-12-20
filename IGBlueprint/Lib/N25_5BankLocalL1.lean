import IGBlueprint.Lib.N25_5BankFubini
import IGBlueprint.Lib.N25_5BankMoments
import IGBlueprint.Lib.N26_2Base

/-! On the event where the actual difference distribution has a harmonic
representative, its square-integrable normalized probes give ordinary
local integrability all the way down to the real bank. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric
open scoped ENNReal
open IGBlueprint QuantumZipper LQGMetric
open LQGMetric.GM

namespace IGBlueprint.Lib.N25_5BankLocalL1

open N25_5BankMoments N25_5BankProbeRead N25_5BankProbe N25_5BankFubini

/-- Almost-sure integrability of the harmonic representative on a fixed
compact bank strip with clearance in the upper half-disk. The harmonic
representative is only required on the eventual event of interest. -/
theorem ae_integrable_bankStrip {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {r C u ρ η s : ℝ} (hC : 0 ≤ C) (hu : 0 ≤ u)
    (hρ : u+η < ρ) (hη : 0 < η) (hs : ρ+2*η < s) (hsr : s < r)
    {D : Ω → Fld (hCap r)} (hD : AEMeasurable D P) (hMom : CollarMoment P D C)
    (g : Ω → ℂ → ℝ) :
    ∀ᵐ ω ∂P, Harmonic (halfDisk r) (g ω) →
      (∀ ψ : Test (hCap r), D ω ψ = ∫ z, g ω z*ψ z) → IntegrableOn (g ω) (bankStrip u η) := by
  let V := hCap r
  let Q := bankStrip u η
  let δ (z : ℂ) := z.im/2
  have hQ : MeasurableSet Q := measurableSet_bankStrip u η
  have geo (z : ℂ) (hz : z ∈ Q) := bank_probe_geometry hu hρ hη hs hsr hz
  have hδ (z : ℂ) (hz : z ∈ Q) : 0 < δ z := (geo z hz).1
  have hB (z : ℂ) (hz : z ∈ Q) : closedBall z (δ z) ⊆ points V := (geo z hz).2.1.trans (geo z hz).2.2.1
  let p := localProbe Q δ hδ hB
  let R := hD.mk D
  have hR : Measurable R := hD.measurable_mk
  let F (x : Ω × ℂ) := R x.1 (p x.2)
  have hδm : Measurable δ := Complex.measurable_im.div_const _
  have hF : Measurable F :=
    (measurable_localProbe_read hQ hδm hδ hB).comp (measurable_snd.prodMk (hR.comp measurable_fst))
  let ν := volume.restrict Q
  have hQb : Q ⊆ ball (0 : ℂ) r := by
    intro z hz
    have h := (geo z hz).2.2.1 ((geo z hz).2.1 (mem_closedBall_self (hδ z hz).le))
    change z ∈ interior (halfDisk r) at h
    rw [(N26_2.isOpen_halfDisk r).interior_eq] at h
    exact h.2
  letI : IsFiniteMeasure ν := ⟨by rw [Measure.restrict_apply_univ]; exact (measure_mono hQb).trans_lt measure_ball_lt_top⟩
  let M : ℝ := 16*C*(expNegInvGlue 1 / (∫ y, radProf 1 y))
  have hM0 : 0 ≤ M := by
    have hb : 0 ≤ expNegInvGlue 1 := expNegInvGlue.nonneg _
    dsimp [M]
    exact mul_nonneg (mul_nonneg (by norm_num) hC) (div_nonneg hb (integral_radProf_pos one_pos).le)
  have hMomF (z : ℂ) : (∫⁻ ω, ENNReal.ofReal ((F (ω,z))^2) ∂P) ≤ ENNReal.ofReal M := by
    by_cases hz : z ∈ Q
    · have hP : p z = meanTest z (hδ z hz) (hB z hz) := dif_pos hz
      have hpS : tsupport (meanTest z (hδ z hz) (hB z hz)) ⊆ probeRect ρ z :=
        (tsupport_meanTest z (hδ z hz) (hB z hz)).trans (geo z hz).2.1
      have hb : -ρ ≤ ρ := by linarith
      have hme := hMom hb (mul_nonneg (by norm_num) hz.2.1.le) hsr (geo z hz).2.2.2
        (isOpen_probeRect ρ z) (geo z hz).2.2.1 (probeRect_subset_bankRect ρ z) _ hpS
      have heq : (∫⁻ ω, ENNReal.ofReal ((F (ω,z))^2) ∂P) =
          ∫⁻ ω, ENNReal.ofReal ((D ω (meanTest z (hδ z hz) (hB z hz)))^2) ∂P := by
        apply lintegral_congr_ae
        filter_upwards [hD.ae_eq_mk] with ω hw
        change ENNReal.ofReal ((R ω (p z))^2) = _
        have hw' : D ω = R ω := hw
        rw [← hw',hP]
      rw [heq]
      refine hme.trans (ENNReal.ofReal_le_ofReal ?_)
      have hsq := meanTest_sq_le z (hδ z hz) (hB z hz)
      refine (mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ C*(2*z.im)^2)).trans_eq ?_
      dsimp [δ,M]
      field_simp [hz.2.1.ne',(integral_radProf_pos one_pos).ne']
      <;> ring
    · have hP : p z = 0 := dif_neg hz
      have hzero : ∀ ω, F (ω,z) = 0 := fun ω => by change R ω (p z) = 0; rw [hP,map_zero]
      simp_rw [hzero,zero_pow (by decide : 2 ≠ 0),ENNReal.ofReal_zero,lintegral_zero]
      exact zero_le
  have hFin := ae_integrable_of_uniform_sq (ν := ν) hF ENNReal.ofReal_ne_top hMomF
  filter_upwards [hFin,hD.ae_eq_mk] with ω hω hRω hg hrep
  have hEq : EqOn (fun z => F (ω,z)) (g ω) Q := by
    intro z hz
    change R ω (p z) = g ω z
    have hRω' : D ω = R ω := hRω
    rw [← hRω',show p z = meanTest z (hδ z hz) (hB z hz) from dif_pos hz,hrep]
    have hgV : Harmonic (points V) (g ω) := by
      change Harmonic (interior (halfDisk r)) (g ω)
      rw [(N26_2.isOpen_halfDisk r).interior_eq]
      exact hg
    exact integral_meanTest hgV z (hδ z hz) (hB z hz)
  have hi : IntegrableOn (fun z => F (ω,z)) Q := hω
  exact hi.congr_fun hEq hQ

/-- The strip bound and continuity away from the real bank imply
integrability on every smaller upper half-disk. -/
theorem ae_integrable_halfDisk {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {r C u : ℝ} (hC : 0 ≤ C) (hu : u ∈ Ioo 0 r)
    {D : Ω → Fld (hCap r)} (hD : AEMeasurable D P) (hMom : CollarMoment P D C)
    (g : Ω → ℂ → ℝ) :
    ∀ᵐ ω ∂P, Harmonic (halfDisk r) (g ω) →
      (∀ ψ : Test (hCap r), D ω ψ = ∫ z, g ω z*ψ z) → IntegrableOn (g ω) (halfDisk u) := by
  let ρ := (u+r)/2
  let η := (r-u)/8
  let s := (ρ+2*η+r)/2
  have hρ : u+η < ρ := by dsimp [η,ρ]; linarith [hu.2]
  have hη : 0 < η := by dsimp [η]; linarith [hu.2]
  have hs : ρ+2*η < s := by dsimp [s,ρ,η]; linarith [hu.2]
  have hsr : s < r := by dsimp [s,ρ,η]; linarith [hu.2]
  filter_upwards [ae_integrable_bankStrip hC hu.1.le hρ hη hs hsr hD hMom g] with ω hω hg hrep
  let K := closedBall (0 : ℂ) u ∩ {z : ℂ | η ≤ z.im}
  have hK : IsCompact K := (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const Complex.continuous_im)
  have hKr : K ⊆ halfDisk r := fun z hz =>
    ⟨hη.trans_le hz.2,closedBall_subset_ball hu.2 hz.1⟩
  have hiK : IntegrableOn (g ω) K := (hg.continuousOn.mono hKr).integrableOn_compact hK
  have hsub : halfDisk u ⊆ bankStrip u η ∪ K := by
    intro z hz
    by_cases hzη : z.im ≤ η
    · exact Or.inl ⟨(Complex.abs_re_le_norm z).trans (le_of_lt (by simpa only [mem_ball,dist_zero_right] using hz.2)),hz.1,hzη⟩
    · exact Or.inr ⟨ball_subset_closedBall hz.2,(not_le.1 hzη).le⟩
  exact ((hω hg hrep).union hiK).mono_set hsub

/-- Ordinary upper-half integrability on smaller disks gives local
integrability of the existing odd extension, by reflection of the
zero-extended integrable upper function. -/
theorem locallyIntegrable_oddExt_of_upper {r : ℝ} {g : ℂ → ℝ}
    (h : ∀ q : ℚ, (q : ℝ) ∈ Ioo 0 r → IntegrableOn g (halfDisk q)) :
    LocallyIntegrableOn (N26_2.oddExt g) (ball (0 : ℂ) r) := by
  intro z hz
  have hz' : ‖z‖ < r := mem_ball_zero_iff.1 hz
  obtain ⟨q,hzq,hqr⟩ := exists_rat_btwn hz'
  have hq : (0 : ℝ) < (q : ℝ) := (norm_nonneg z).trans_lt hzq
  let K := halfDisk (q : ℝ)
  have hK : MeasurableSet K := (N26_2.isOpen_halfDisk _).measurableSet
  have hU : Integrable (K.indicator g) := (h q ⟨hq,hqr⟩).integrable_indicator hK
  have hL : Integrable (fun z : ℂ => K.indicator g (star z)) :=
    (Complex.conjLIE.measurePreserving.integrable_comp hU.aestronglyMeasurable).2 hU
  have hi := hU.sub hL
  refine ⟨ball 0 (q : ℝ),mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hzq)),?_⟩
  refine hi.integrableOn.congr_fun ?_ isOpen_ball.measurableSet
  intro w hw
  have hsw : star w ∈ ball (0 : ℂ) (q : ℝ) := N26_2.star_mem_ball hw
  rcases lt_trichotomy w.im 0 with hneg | hzero | hpos
  · have h1 : w ∉ K := fun h => (not_lt_of_ge hneg.le) h.1
    have h2 : star w ∈ K := ⟨by change 0 < (star w).im; rw [N26_2.im_star]; exact neg_pos.2 hneg,hsw⟩
    change K.indicator g w - K.indicator g (star w) = _
    rw [indicator_of_notMem h1,indicator_of_mem h2,zero_sub,N26_2.oddExt_of_neg hneg]
  · have h1 : w ∉ K := fun h => by have hp := h.1; change 0 < w.im at hp; linarith
    have h2 : star w ∉ K := fun h => by have hp := h.1; change 0 < (star w).im at hp; rw [N26_2.im_star,hzero] at hp; linarith
    change K.indicator g w - K.indicator g (star w) = _
    rw [indicator_of_notMem h1,indicator_of_notMem h2,sub_zero]
    simp [N26_2.oddExt,hzero]
  · have h1 : w ∈ K := ⟨hpos,hw⟩
    have h2 : star w ∉ K := fun h => by have hp := h.1; change 0 < (star w).im at hp; rw [N26_2.im_star] at hp; linarith
    change K.indicator g w - K.indicator g (star w) = _
    rw [indicator_of_mem h1,indicator_of_notMem h2,sub_zero,N26_2.oddExt_of_pos hpos]

/-- A countable rational exhaustion discharges the local integrability
hypothesis of the weak reflection theorem on one full-measure set. -/
theorem ae_locallyIntegrable_oddExt {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {r C : ℝ} (hC : 0 ≤ C)
    {D : Ω → Fld (hCap r)} (hD : AEMeasurable D P) (hMom : CollarMoment P D C)
    (g : Ω → ℂ → ℝ) :
    ∀ᵐ ω ∂P, Harmonic (halfDisk r) (g ω) →
      (∀ ψ : Test (hCap r), D ω ψ = ∫ z, g ω z*ψ z) →
      LocallyIntegrableOn (N26_2.oddExt (g ω)) (ball (0 : ℂ) r) := by
  have hq (q : ℚ) : ∀ᵐ ω ∂P, (q : ℝ) ∈ Ioo 0 r → Harmonic (halfDisk r) (g ω) →
      (∀ ψ : Test (hCap r), D ω ψ = ∫ z, g ω z*ψ z) → IntegrableOn (g ω) (halfDisk q) := by
    by_cases hq : (q : ℝ) ∈ Ioo 0 r
    · exact (ae_integrable_halfDisk hC hq hD hMom g).mono (fun _ h _ => h)
    · exact ae_of_all _ (fun _ h => (hq h).elim)
  filter_upwards [ae_all_iff.2 hq] with ω hω hg hrep
  exact locallyIntegrable_oddExt_of_upper (fun q hq => hω q hq hg hrep)

end IGBlueprint.Lib.N25_5BankLocalL1
