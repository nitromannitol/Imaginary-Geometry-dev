import IGBlueprint.Lib.N21_1DiskCoordRead
import IGBlueprint.Lib.N21_1DiskIlimBound
import IGBlueprint.Lib.N2_2Act5

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Complex InteractingSLE
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

open IGBlueprint.Lib.N2_2Ito
open IGBlueprint.Lib.N2_2Avg

/-- Pointwise Brownian coefficient, frozen at the finite protection clock. -/
def diskPointIntegrand {Ω : Type} (X : Ω → Radial) (σ : Ω → ℝ≥0) (z : ℂ) (ω : Ω) (u : ℝ) : ℝ :=
  if 0<u ∧ u<(σ ω:ℝ) then -(radQ (diskImageRead z (encodeRadial (X ω),u.toNNReal))).re else 0

/-- Compact point image bounds imply deterministic bounds on the
Brownian coefficient. -/
theorem abs_radQ_re_le {x : ℂ} {ρ : ℝ} (hρ : ρ<1) (hx : ‖x‖≤ρ) : |(radQ x).re|≤(1+ρ)/(1-ρ) := by
  apply (abs_re_le_norm _).trans
  unfold radQ
  rw [norm_div]
  apply div_le_div₀ (by linarith [norm_nonneg x]) ((norm_add_le _ _).trans (by simpa only [norm_one] using add_le_add_right hx 1)) (sub_pos.2 hρ)
  calc 1-ρ≤1-‖x‖ := by linarith
    _≤‖1-x‖ := by simpa only [norm_one] using norm_sub_norm_le (1:ℂ) x

theorem diskPointIntegrand_eq {Ω : Type} {X : Ω → Radial} {σ : Ω → ℝ≥0} (z : ℂ)
    (hc : ∀ ω,Continuous (X ω).W ∧ ∀ i,Continuous ((X ω).V i)) {ω : Ω} {u : ℝ}
    (hu : 0<u ∧ u<(σ ω:ℝ)) (hz : z∈(X ω).dom u.toNNReal) :
    diskPointIntegrand X σ z ω u= -((X ω).poisson u.toNNReal z) := by
  unfold diskPointIntegrand Radial.poisson
  rw [if_pos hu,if_pos hz,diskImageRead_encode (hc ω) z _ hz]

/-- The localized point coefficient is an actual predictable-integral
input in the observing filtration, with a uniform square-integral bound. -/
theorem isIntegrand_diskPoint {Ω : Type} [mΩ : MeasurableSpace Ω] {F : Filtration ℝ≥0 mΩ}
    {X : Ω → Radial} {σ : Ω → ℝ≥0} (hX : Measurable X) (had : Adapted F (fun t ω => (X ω).past t))
    (hc : ∀ ω,Continuous (X ω).W ∧ ∀ i,Continuous ((X ω).V i))
    (hσ : IsStoppingTime F fun ω => (σ ω:WithTop ℝ≥0))
    {T : ℝ≥0} (hT : ∀ ω,σ ω≤T) {ρ : ℝ} (hρ : ρ<1) (hρ0 : 0≤ρ) (z : ℂ)
    (hSafe : ∀ ω t,t≤σ ω → z∈(X ω).dom t ∧ ‖(X ω).g t z‖≤ρ) :
    IsIntegrand F (diskPointIntegrand X σ z) (((1+ρ)/(1-ρ))^2*(T:ℝ)) := by
  let g := diskPointIntegrand X σ z
  let C := (1+ρ)/(1-ρ)
  have hC : 0≤C := div_nonneg (by linarith) (by linarith)
  have hg (ω : Ω) : Measurable (g ω) := by
    have hm : Measurable (fun u : ℝ => diskImageRead z (encodeRadial (X ω),u.toNNReal)) :=
      (measurable_diskImageRead z).comp (measurable_const.prodMk continuous_real_toNNReal.measurable)
    have hQ : Measurable radQ := by unfold radQ;exact (measurable_const.add measurable_id).div (measurable_const.sub measurable_id)
    exact Measurable.ite (measurableSet_lt measurable_const measurable_id |>.inter (measurableSet_lt measurable_id measurable_const))
      (Complex.measurable_re.comp (hQ.comp hm)).neg measurable_const
  have hb (ω : Ω) (u : ℝ) : |g ω u|≤C := by
    by_cases hu : 0<u ∧ u<(σ ω:ℝ)
    · have hT' := Real.toNNReal_le_iff_le_coe.2 hu.2.le
      have hsafe := hSafe ω _ hT'
      rw [show g ω u= -((X ω).poisson u.toNNReal z) from diskPointIntegrand_eq z hc hu hsafe.1,abs_neg]
      rw [Radial.poisson,if_pos hsafe.1]
      apply abs_radQ_re_le hρ
      simpa only [norm_mul,norm_cis,mul_one] using hsafe.2
    · simp [g,diskPointIntegrand,hu,hC]
  have he (ω : Ω) : g ω=(Icc 0 (T:ℝ)).indicator (g ω) := by
    funext u
    by_cases hu : u∈Icc 0 (T:ℝ)
    · rw [Set.indicator_of_mem hu]
    · rw [Set.indicator_of_notMem hu]
      have hnot : ¬(0<u ∧ u<(σ ω:ℝ)) := fun hh => hu ⟨hh.1.le,hh.2.le.trans (by exact_mod_cast hT ω)⟩
      simp [g,diskPointIntegrand,hnot]
  refine ⟨fun ω => ?_,fun ω => ?_,?_⟩
  · have hi := IGBlueprint.Lib.N2_2Integrand.memLp_two_of_abs_le (hg ω) (measure_Icc_lt_top.ne : volume (Icc 0 (T:ℝ))≠∞) (hb ω)
    have hGlobal := (memLp_indicator_iff_restrict measurableSet_Icc).2 hi
    rw [← he ω] at hGlobal
    exact hGlobal.mono_measure Measure.restrict_le_self
  · have hI : (∫ u in Ioi (0:ℝ),g ω u^2)=∫ u in Ioc 0 (T:ℝ),g ω u^2 := by
      rw [← integral_indicator measurableSet_Ioi,← integral_indicator measurableSet_Ioc]
      apply integral_congr_ae
      exact ae_of_all _ fun u => by
        by_cases hu : 0<u
        · by_cases ht : u≤(T:ℝ)
          · simp [Set.indicator_apply,hu,ht]
          · have hnot : ¬u<(σ ω:ℝ) := fun hh => ht (hh.le.trans (by exact_mod_cast hT ω))
            simp [Set.indicator_apply,hu,ht,g,diskPointIntegrand,hnot]
        · simp [Set.indicator_apply,hu]
    rw [hI]
    have hi : IntegrableOn (fun u => g ω u^2) (Ioc 0 (T:ℝ)) :=
      (IGBlueprint.Lib.N2_2Integrand.memLp_two_of_abs_le (hg ω) (measure_Ioc_lt_top.ne : volume (Ioc 0 (T:ℝ))≠∞) (hb ω)).integrable_sq
    calc _ ≤ ∫ u in Ioc 0 (T:ℝ),C^2 := setIntegral_mono_on hi (integrableOn_const measure_Ioc_lt_top.ne) measurableSet_Ioc fun u _ => by
          exact sq_le_sq' (abs_le.1 (hb ω u)).1 (abs_le.1 (hb ω u)).2
      _ = C^2*(T:ℝ) := by rw [setIntegral_const,Real.volume_real_Ioc,sub_zero,max_eq_left (show (0:ℝ)≤(T:ℝ) from T.2),smul_eq_mul,mul_comm]
  · intro n i
    let t := gridT n i
    have htσ : Measurable[F t] (fun ω => min t (σ ω)) := by
      refine measurable_of_Iic (mδ := F t) fun x => ?_
      by_cases hx : t≤x
      · have he : (fun ω => min t (σ ω)) ⁻¹' Iic x=univ := by
          ext ω; simp only [mem_preimage,mem_Iic,mem_univ,iff_true]; exact (min_le_left _ _).trans hx
        rw [he]
        exact @MeasurableSet.univ _ (F t)
      · have he : (fun ω => min t (σ ω)) ⁻¹' Iic x={ω | (σ ω:WithTop ℝ≥0)≤x} := by
          ext ω
          simp only [mem_preimage,mem_Iic,min_le_iff,mem_setOf_eq,WithTop.coe_le_coe]
          exact ⟨fun h => h.resolve_left hx,Or.inr⟩
        rw [he]
        exact F.mono (le_of_not_ge hx) _ (hσ x)
    have hp := adapted_encodePast had t
    letI : MeasurableSpace Ω := F t
    let L (p : Ω × ℝ) : ℝ := if 0<p.2 ∧ p.2<(min t (σ p.1):ℝ) then
      -(radQ (diskImageRead z (encodePast (X p.1) t,p.2.toNNReal))).re else 0
    have hm : Measurable (fun p : Ω × ℝ => diskImageRead z (encodePast (X p.1) t,p.2.toNNReal)) :=
      (measurable_diskImageRead z).comp ((hp.comp measurable_fst).prodMk (continuous_real_toNNReal.measurable.comp measurable_snd))
    have hQ : Measurable radQ := by unfold radQ;exact (measurable_const.add measurable_id).div (measurable_const.sub measurable_id)
    have hLm : Measurable L := Measurable.ite ((measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd (NNReal.continuous_coe.measurable.comp (htσ.comp measurable_fst))))
      (Complex.measurable_re.comp (hQ.comp hm)).neg measurable_const
    let J := Ioo (grid n (i-1)) (grid n i)
    have hEq (ω : Ω) (u : ℝ) (hu : u∈J) : g ω u=L (ω,u) := by
      have hut : u<(t:ℝ) := hu.2
      have hmin : u<(min t (σ ω):ℝ) ↔ u<(σ ω:ℝ) := by change u < min (t:ℝ) (σ ω:ℝ) ↔ _; rw [lt_min_iff];exact ⟨And.right,fun h => ⟨hut,h⟩⟩
      by_cases h : 0<u ∧ u<(σ ω:ℝ)
      · have huσ := Real.toNNReal_le_iff_le_coe.2 h.2.le
        have hst := Real.toNNReal_le_iff_le_coe.2 hut.le
        have hsafe := (hSafe ω _ huσ).1
        simp only [g,diskPointIntegrand,L,Prod.fst,Prod.snd,hmin,if_pos h,diskImageRead_encode (hc ω) z _ hsafe,
          diskImageRead_past (hc ω) hst hsafe]
      · simp only [g,diskPointIntegrand,L,Prod.fst,Prod.snd,hmin,if_neg h]
    have hInt : Measurable (fun ω => ∫ u in J,L (ω,u)) := by
      have he' : (fun ω => ∫ u in J,L (ω,u))=fun ω =>∫ u,(univ ×ˢ J).indicator L (ω,u) := by
        funext ω
        rw [← integral_indicator measurableSet_Ioo]
        apply integral_congr_ae
        exact ae_of_all _ fun u => by simp [Set.indicator_apply,J]
      rw [he']
      exact ((hLm.indicator (MeasurableSet.univ.prod measurableSet_Ioo)).stronglyMeasurable.integral_prod_right').measurable
    have hEq' : (fun ω => avgB n (g ω) i)=fun ω => (∫ u in J,L (ω,u))/mesh n := by
      funext ω
      unfold avgB
      rw [intervalIntegral.integral_of_le (grid_mono n (Nat.sub_le i 1)),integral_Ioc_eq_integral_Ioo]
      congr 1
      exact setIntegral_congr_fun measurableSet_Ioo (hEq ω)
    rw [hEq']
    exact (hInt.div_const _).stronglyMeasurable

end IGBlueprint.Lib.N21_1Pair

#print axioms IGBlueprint.Lib.N21_1Pair.abs_radQ_re_le
#print axioms IGBlueprint.Lib.N21_1Pair.diskPointIntegrand_eq
#print axioms IGBlueprint.Lib.N21_1Pair.isIntegrand_diskPoint
