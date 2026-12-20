import IGBlueprint.Lib.N29_4GlobalLoewner
import IGBlueprint.Lib.N29_4CapacityDriver

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Complex Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N29_4
open IGBlueprint InteractingSLE InteractingSLE.Ito
open InteractingSLE.Ito.GenCont MathFin.ItoIntegralL2
open InteractingSLE.Sec6.Prop65

/-- Complex-valued version of continuous-clock substitution. -/
theorem integral_comp_clock_complex {a : ℝ≥0 → ℝ≥0} (ha : Monotone a) (hc : Continuous a)
    {g : ℝ≥0 → ℂ} (hg : Continuous g) {s t : ℝ≥0} (hst : s ≤ t) :
    (∫ u in Ioc s t, g (a u) ∂(clockPath a ha hc).measure) =
      ∫ v in Ioc (a s) (a t), g v ∂timeMeasure := by
  have h1 : IntegrableOn (g ∘ a) (Ioc s t) (clockPath a ha hc).measure :=
    ((hg.comp hc).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have h2 : IntegrableOn g (Ioc (a s) (a t)) timeMeasure := by
    haveI : IsFiniteMeasure (timeMeasure.restrict (Ioc (a s) (a t))) := ⟨by
      rw [Measure.restrict_apply_univ,timeMeasure_Ioc]; exact ENNReal.ofReal_lt_top⟩
    have h : IntegrableOn g (Icc (a s) (a t)) timeMeasure := hg.integrableOn_Icc
    exact h.mono_set Ioc_subset_Icc_self
  apply Complex.ext
  · exact (integral_re h1).symm.trans ((integral_comp_clock ha hc (continuous_re.comp hg) hst).trans (integral_re h2))
  · exact (integral_im h1).symm.trans ((integral_comp_clock ha hc (continuous_im.comp hg) hst).trans (integral_im h2))

/-- A continuous function constant on the flats of a bounded scalar clock
factors through that clock by an everywhere continuous function. -/
theorem bounded_clock_factor {a : ℝ≥0 → ℝ≥0} (ha : Monotone a) (hc : Continuous a)
    (h0 : a 0 = 0) {T : ℝ≥0} (hT : ∀ t ≥ T, a t = a T)
    {f : ℝ≥0 → ℂ} (hf : Continuous f) (hflat : ∀ s t, s ≤ t → a s = a t → f s = f t) :
    ∃ g : ℝ≥0 → ℂ, Continuous g ∧ (∀ t, f t = g (a t)) ∧ ∀ v ≥ a T, g v = g (a T) := by
  let A := fun t (_ : Unit) => (a t : ℝ)
  let ρ := fun _ : Unit => T
  have hA : IsClockAt A ρ () := ⟨NNReal.continuous_coe.comp hc,
    fun s t hst => by exact_mod_cast ha hst,by simp [A,h0],
    fun t ht => by simp [A,ρ,hT t ht]⟩
  let l := fun u : ℝ≥0 => lvl A ρ (fun _ => (u : ℝ)) ()
  let g := fun u => f (l u)
  have hre := continuous_comp_lvl hA (continuous_re.comp hf)
    (Y := fun t (_ : Unit) => (f t).re) (fun s t hst h => congrArg re (hflat s t hst (NNReal.coe_injective (show (a s : ℝ) = (a t : ℝ) from h))))
  have him := continuous_comp_lvl hA (continuous_im.comp hf)
    (Y := fun t (_ : Unit) => (f t).im) (fun s t hst h => congrArg im (hflat s t hst (NNReal.coe_injective (show (a s : ℝ) = (a t : ℝ) from h))))
  have hlevel (u : ℝ≥0) : a (l u) = min u (a T) := by
    apply NNReal.coe_injective
    simpa [A,ρ,l,NNReal.coe_min] using hA.clock_lvl (L := fun _ => (u : ℝ)) u.2
  have hb (t : ℝ≥0) : a t ≤ a T := by
    by_cases ht : t ≤ T
    · exact ha ht
    · exact (hT t (le_of_not_ge ht)).le
  have he (t : ℝ≥0) : a (l (a t)) = a t := by rw [hlevel,min_eq_left (hb t)]
  have hf' (s t : ℝ≥0) (h : a s = a t) : f s = f t := by
    rcases le_total s t with hh|hh
    · exact hflat s t hh h
    · exact (hflat t s hh h.symm).symm
  have hg : Continuous g := ((continuous_ofReal.comp hre).add ((continuous_ofReal.comp him).mul continuous_const)).congr
    (fun u => Complex.re_add_im (g u))
  refine ⟨g,hg,fun t => hf' t _ (he t).symm,fun v hv => ?_⟩
  exact hf' _ _ (by rw [hlevel,hlevel,min_eq_right hv,min_self])

theorem timeMeasure_Ioc_eq_interval_complex {g : ℝ≥0 → ℂ} (T : ℝ≥0) :
    ∫ s in Set.Ioc 0 T, g s ∂timeMeasure = ∫ x in (0)..(T : ℝ), g (Real.toNNReal x) := by
  have himg : ((↑) : ℝ≥0 → ℝ) '' Set.Ioc 0 T = Set.Ioc 0 (T : ℝ) := by
    ext x
    simp only [Set.mem_image, Set.mem_Ioc]
    constructor
    · rintro ⟨y, ⟨hy1, hy2⟩, rfl⟩
      exact ⟨mod_cast hy1, mod_cast hy2⟩
    · rintro ⟨hx1, hx2⟩
      have hy : (Real.toNNReal x : ℝ) = x := Real.coe_toNNReal x hx1.le
      exact ⟨Real.toNNReal x, ⟨Real.toNNReal_pos.2 hx1, NNReal.coe_le_coe.1 (hy.trans_le hx2)⟩, hy⟩
  have hmap : Measure.map ((↑) : ℝ≥0 → ℝ) (timeMeasure.restrict (Set.Ioc 0 T))
      = volume.restrict (((↑) : ℝ≥0 → ℝ) '' Set.Ioc 0 T) := by
    rw [timeMeasure, MeasurableEmbedding.restrict_comap measurableEmbedding_nnrealCoe,
      MeasurableEmbedding.map_comap measurableEmbedding_nnrealCoe,
      Measure.restrict_restrict measurableEmbedding_nnrealCoe.measurableSet_range,
      Set.inter_eq_right.2 (Set.image_subset_range _ _)]
  calc ∫ s in Set.Ioc 0 T, g s ∂timeMeasure
      = ∫ x, g (Real.toNNReal x) ∂(timeMeasure.restrict (Set.Ioc 0 T)) :=
        integral_congr_ae (.of_forall fun x ↦ by simp only [Real.toNNReal_coe])
    _ = ∫ y, g (Real.toNNReal y) ∂(Measure.map ((↑) : ℝ≥0 → ℝ)
          (timeMeasure.restrict (Set.Ioc 0 T))) :=
        (measurableEmbedding_nnrealCoe.integral_map fun y : ℝ ↦ g (Real.toNNReal y)).symm
    _ = ∫ x in Set.Ioc 0 (T : ℝ), g (Real.toNNReal x) := by rw [hmap, himg]
    _ = ∫ x in (0)..(T : ℝ), g (Real.toNNReal x) :=
        (intervalIntegral.integral_of_le (NNReal.coe_nonneg T)).symm


end IGBlueprint.Lib.N29_4
