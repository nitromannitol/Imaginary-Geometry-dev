import IGBlueprint.Lib.MathlibAll
import Mathlib.Probability.Kernel.CondDistrib

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace IGBlueprint.Lib.N21_1Pair

variable {Ω A D C : Type*} [mΩ : MeasurableSpace Ω] [mA : MeasurableSpace A] [mD : MeasurableSpace D] [mC : MeasurableSpace C]
  [StandardBorelSpace C] [Nonempty C] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Conditioning a retained observation on past noise and on independent
future noise gives the same conditional law as conditioning on past noise
alone. This holds also on an arbitrary original experiment space. -/
theorem condDistrib_past_future {U : Ω → A} {V : Ω → D} {Y : Ω → C}
    (hU : Measurable U) (hV : Measurable V) (hY : Measurable Y)
    (hi : IndepFun (fun ω => (U ω,Y ω)) V P) :
    condDistrib Y (fun ω => (U ω,V ω)) P =ᵐ[P.map (fun ω => (U ω,V ω))]
      @Kernel.comap A C mA mC (A × D) (@Prod.instMeasurableSpace A D mA mD) (condDistrib Y U P) Prod.fst (@measurable_fst A D mA mD) := by
  have hiU : IndepFun U V P := hi.comp measurable_fst measurable_id
  have hprod : P.map (fun ω => (U ω,V ω)) = (P.map U).prod (P.map V) :=
    (indepFun_iff_map_prod_eq_prod_map_map hU.aemeasurable hV.aemeasurable).1 hiU
  let κ := condDistrib Y U P
  refine condDistrib_ae_eq_of_measure_eq_compProd_of_measurable (hU.prodMk hV) hY ?_
  rw [Measure.ext_prod₃_iff']
  intro S T R hS hT hR
  rw [Measure.map_apply ((hU.prodMk hV).prodMk hY) ((hS.prod hT).prod hR),
    hprod,Measure.compProd_apply_prod (hS.prod hT) hR]
  have he : (fun ω => ((U ω,V ω),Y ω)) ⁻¹' ((S ×ˢ T) ×ˢ R) =
      (fun ω => (U ω,Y ω)) ⁻¹' (S ×ˢ R) ∩ V ⁻¹' T := by ext ω; simp [and_assoc,and_left_comm,and_comm]
  rw [he,hi.measure_inter_preimage_eq_mul (S ×ˢ R) T (hS.prod hR) hT]
  have hc : P ((fun ω => (U ω,Y ω)) ⁻¹' (S ×ˢ R)) = ∫⁻ a in S, κ a R ∂P.map U := by
    rw [← Measure.map_apply (hU.prodMk hY) (hS.prod hR),← compProd_map_condDistrib hU.aemeasurable hY.aemeasurable,
      Measure.compProd_apply_prod hS hR]
  rw [hc]
  have hVT : P (V ⁻¹' T) = P.map V T := (Measure.map_apply hV hT).symm
  rw [hVT]
  have hk : Measurable (fun a => κ a R) := κ.measurable_coe hR
  have heq : (fun p : A × D => (S ×ˢ T).indicator (fun p => (@Kernel.comap A C mA mC (A × D) (@Prod.instMeasurableSpace A D mA mD) κ Prod.fst (@measurable_fst A D mA mD)) p R) p) =
      fun p => S.indicator (fun a => κ a R) p.1 * T.indicator (fun _ => (1:ℝ≥0∞)) p.2 := by
    funext p
    by_cases h1 : p.1 ∈ S <;> by_cases h2 : p.2 ∈ T <;> simp [h1,h2,Kernel.comap_apply]
  rw [← lintegral_indicator (hS.prod hT),heq,lintegral_prod_mul (hk.indicator hS).aemeasurable
    (measurable_const.indicator hT).aemeasurable,lintegral_indicator hS,lintegral_indicator hT,
    lintegral_const,Measure.restrict_apply_univ,one_mul]

/-- If another observation is measurably equivalent to the combined
past and future, the same kernel is read directly from its past. -/
theorem condDistrib_equivalent_past {E : Type*} [MeasurableSpace E]
    {U : Ω → A} {V : Ω → D} {Y : Ω → C} {Z : Ω → E}
    (hU : Measurable U) (hV : Measurable V) (hY : Measurable Y) (hZ : Measurable Z)
    (hi : IndepFun (fun ω => (U ω,Y ω)) V P)
    {read : E → A} (hr : Measurable read) {join : A × D → E} (hj : Measurable join)
    (hread : ∀ ω, U ω=read (Z ω)) (hjoin : ∀ ω, Z ω=join (U ω,V ω)) :
    condDistrib Y Z P =ᵐ[P.map Z] (condDistrib Y U P).comap read hr := by
  let κ := condDistrib Y U P
  let Z' (ω : Ω) := (U ω,V ω)
  have hZ' : Measurable Z' := hU.prodMk hV
  refine condDistrib_ae_eq_of_measure_eq_compProd_of_measurable hZ hY ?_
  apply Measure.ext_prod
  intro S R hS hR
  rw [Measure.map_apply (hZ.prodMk hY) (hS.prod hR),Measure.compProd_apply_prod hS hR,
    setLIntegral_map hS ((κ.comap read hr).measurable_coe hR) hZ]
  have hh := setLIntegral_preimage_condDistrib (μ := P) hZ' hY.aemeasurable hR (hj hS)
  have hpre : Z ⁻¹' S=Z' ⁻¹' (join ⁻¹' S) := by ext ω; simp only [Set.mem_preimage,Z',hjoin ω]
  rw [Set.mk_preimage_prod,hpre]
  have hκ : ∀ᵐ ω ∂P, condDistrib Y Z' P (Z' ω) R=κ (U ω) R := by
    have hh := (condDistrib_past_future (P := P) hU hV hY hi).mono fun z hz => congrArg (fun k : Measure C => k R) hz
    have hm : MeasurableSet {z : A × D | condDistrib Y Z' P z R=κ z.1 R} :=
      measurableSet_eq_fun ((condDistrib Y Z' P).measurable_coe hR) ((κ.measurable_coe hR).comp measurable_fst)
    exact (ae_map_iff hZ'.aemeasurable hm).1 hh
  have he : (fun ω => ((κ.comap read hr) (Z ω)) R) =ᵐ[P] (fun ω => condDistrib Y Z' P (Z' ω) R) :=
    hκ.mono fun ω hω => by
      change ((κ.comap read hr) (Z ω)) R=condDistrib Y Z' P (Z' ω) R
      rw [hω,Kernel.comap_apply,← hread]
  rw [lintegral_congr_ae (ae_mono (Measure.restrict_le_self) he)]
  exact hh.symm

end IGBlueprint.Lib.N21_1Pair
