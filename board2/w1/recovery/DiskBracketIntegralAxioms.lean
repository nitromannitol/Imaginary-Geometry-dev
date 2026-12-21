import IGBlueprint.Lib.N2_2Act3
import IGBlueprint.Lib.N2_2Act
import IGBlueprint.Lib.N2_2Act6

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N21_1Pair

open IGBlueprint.Lib.N2_2Ito
open IGBlueprint.Lib.N2_2Integrand (Martingale.integral_eq_of_le)

/-- A bounded martingale stopped at a bounded clock, whose square and
Brownian cross compensators have the stated stochastic-integrand density,
is the limit in probability of the predictable sums against that driver. -/
theorem boundedMartingale_predSum_limit {Ω : Type} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} {τ : Ω → ℝ≥0∞}
    (hτ : Measurable τ) {N : ℝ≥0} (hN : ∀ ω,τ ω≤(N:ℝ≥0∞))
    {Y M : ℝ≥0 → Ω → ℝ} (hY : IsSqMart F P Y (clockA τ))
    {g : Ω → ℝ → ℝ} {K : ℝ} (hg : IsIntegrand F g K)
    (hM : Martingale M F P) {C : ℝ} (hMC : ∀ r ω,|M r ω|≤C)
    (hM0 : ∀ ω,M 0 ω=0) (hMN : ∀ t,N≤t → M t=ᵐ[P] M N)
    (hM2 : Martingale (fun t ω => M t ω^2-driftT (fun ω u => g ω u^2) τ t ω) F P)
    (hCross : Martingale (fun t ω => M t ω*Y t ω-driftT g τ t ω) F P) :
    TendstoInMeasure P (predSum Y g) atTop (M N) := by
  obtain ⟨I,hI,hIL,hConv⟩ := hY.exists_limit_predSum hτ hg
  have hZM : MemLp (M N) 2 P := MemLp.of_bound (hM.integrable N).aestronglyMeasurable C
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hMC N ω)
  have hcross : HasCross F P (M N) Y g τ := by
    intro s t hst c hc Cc hcC
    exact integral_mul_cross hY hM (fun r => ae_of_all _ (hMC r)) hMN hCross
      (fun r => ae_of_all _ fun ω => rfl) hst hc hcC
  have hθ (ω : Ω) (b : ℝ) : IntegrableOn (g ω) (Ioc 0 b) := by
    have hsub : Ioc (0:ℝ) b⊆Ioi 0 := fun _ hu => hu.1
    have hp := (hg.memLp ω).mono_measure (Measure.restrict_mono hsub le_rfl)
    letI : IsFiniteMeasure (volume.restrict (Ioc (0:ℝ) b)) := ⟨by rw [Measure.restrict_apply MeasurableSet.univ,univ_inter]; exact measure_Ioc_lt_top⟩
    exact hp.integrable one_le_two
  have hD (t : ℝ≥0) : Integrable (driftT g τ t) P := by
    have hi := integrable_bdd_mul_ae ((hY.memLp t).integrable one_le_two) (hM.integrable t).aestronglyMeasurable
      (ae_of_all _ (hMC t))
    refine (hi.sub (hCross.integrable t)).congr (ae_of_all _ fun ω => ?_)
    change Y t ω*M t ω-(M t ω*Y t ω-driftT g τ t ω)=_
    ring
  have hθ2 (ω : Ω) : MemLp (g ω) 2 (volume.restrict (below τ ω∩Ioi 0)) :=
    (hg.memLp ω).mono_measure (Measure.restrict_mono inter_subset_right le_rfl)
  have hθK (ω : Ω) : ∫ u in below τ ω∩Ioi 0,g ω u^2≤K := by
    exact (setIntegral_mono_set (hg.memLp ω).integrable_sq (ae_of_all _ fun _ => sq_nonneg _) (ae_of_all _ fun _ hu => hu.2)).trans (hg.bound ω)
  have hA := integral_mul_ilim hY hg hIL hI hZM hcross hθ hD hθ2 hθK
  simp only [← pow_two] at hA
  have hB := integral_sq_ilim hY hτ hg hIL hI
  have hrel (ω : Ω) : driftT (fun ω u => g ω u^2) τ N ω=∫ u in below τ ω∩Ioi 0,g ω u^2 := by
    unfold driftT
    have he : Ioc (0:ℝ) (N:ℝ)∩below τ ω=below τ ω∩Ioi 0 := by
      ext u
      constructor
      · rintro ⟨hu,hτu⟩
        exact ⟨hτu,hu.1⟩
      · rintro ⟨huτ,hu⟩
        have hh : ENNReal.ofReal u<(N:ℝ≥0∞) := huτ.trans_le (hN ω)
        exact ⟨⟨hu,(ENNReal.ofReal_lt_iff_lt_toReal hu.le ENNReal.coe_ne_top).1 hh |>.le⟩,huτ⟩
    rw [he]
  have hE := Martingale.integral_eq_of_le hM2 (s := 0) (t := N) zero_le
  have hE' : ∫ ω,M N ω^2-(∫ u in below τ ω∩Ioi 0,g ω u^2) ∂P=0 := by
    have h0 : (∫ ω,M 0 ω^2-driftT (fun ω u => g ω u^2) τ 0 ω ∂P)=0 := by simp [hM0,driftT]
    rw [h0] at hE
    simpa only [hrel] using hE
  have hIntQ : Integrable (fun ω => ∫ u in below τ ω∩Ioi 0,g ω u^2) P := by
    refine (hZM.integrable_sq.sub (hM2.integrable N)).congr (ae_of_all _ fun ω => ?_)
    change M N ω^2-(M N ω^2-driftT (fun ω u => g ω u^2) τ N ω)=_
    rw [hrel]
    ring
  rw [integral_sub hZM.integrable_sq hIntQ,← hB,sub_eq_zero] at hE'
  have hD2 : ∫ ω,(M N ω-I ω)^2 ∂P=0 := by
    have he : (fun ω => (M N ω-I ω)^2)=fun ω => M N ω^2-2*(M N ω*I ω)+I ω^2 := by funext ω;ring
    have hprod : Integrable (fun ω => M N ω*I ω) P := hZM.integrable_mul hI
    have hAdd : (∫ ω,M N ω^2-2*(M N ω*I ω)+I ω^2 ∂P)=
        (∫ ω,M N ω^2-2*(M N ω*I ω) ∂P)+(∫ ω,I ω^2 ∂P) :=
      integral_add (hZM.integrable_sq.sub (hprod.const_mul 2)) hI.integrable_sq
    have hSub : (∫ ω,M N ω^2-2*(M N ω*I ω) ∂P)=
        (∫ ω,M N ω^2 ∂P)-(∫ ω,2*(M N ω*I ω) ∂P) := integral_sub hZM.integrable_sq (hprod.const_mul 2)
    rw [he,hAdd,hSub,integral_const_mul,hA,← hB,hE']
    ring
  have ha := (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg _) ((hZM.sub hI).integrable_sq)).1 hD2
  apply hConv.congr_right
  filter_upwards [ha] with ω hw
  have h : M N ω-I ω=0 := sq_eq_zero_iff.1 hw
  linarith

end IGBlueprint.Lib.N21_1Pair

#print axioms IGBlueprint.Lib.N21_1Pair.boundedMartingale_predSum_limit
