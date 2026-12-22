import IGBlueprint.Lib.N38_6FinAsm
import IGBlueprint.Lib.N38_6FinOccB
import IGBlueprint.Lib.N28_1FinClose
import IGBlueprint.Lib.N21_2FinFiber
import IGBlueprint.Lib.N24_5Scale
import IGBlueprint.Lib.N20_1T
import IGBlueprint.Lib.SectorSeparation

/-!
# Node 38.6: at a fixed cut the tip is a first visit with one access

If `η u = η s` with `u < s`, then for every `τ ≤ s - u` the tip of the reciprocal path at the cut `s - τ` is on the circle at
time `τ`. The law of the reciprocal path does not depend on the cut, so by `OccStep` and Fubini this has probability `0` for
almost every `τ`, hence for a sequence of `τ` which tends to `0`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N38_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N23_1Fin (AllGen)

variable {q ρ μ : ℝ}

/-- The event that the reciprocal path at the cut `s` is on the circle at time `τ`. -/
def Rim (s : ℝ) (τ : ℝ≥0) (e : PlaneRay) : Prop := radialTip (e.inward s).W τ ∈ circle

theorem measurable_inwardWall (s : ℝ) : Measurable fun e : PlaneRay => (e.inward s).W :=
  Measurable.of_eval fun u => N21_2Fin.measurable_inwardW s u

/-- **For almost every time the reciprocal path at the cut `0` is off the circle.** -/
theorem ae_rim (hq : 0 < q) (hρ : -2 < ρ) :
    ∀ᵐ τ ∂volume.restrict (Ici (0 : ℝ)), ∀ᵐ e ∂wpLaw q ρ μ, ¬ Rim 0 τ.toNNReal e := by
  have hP := wp_law' μ hq hρ
  have := hP.1
  let P := wpLaw q ρ μ
  have hgen : ∀ᵐ e ∂P, e.generated := hP.2.1.mono fun _ h => h.1
  let G : Set PlaneRay := (toMeasurable P {e | ¬ e.generated})ᶜ
  have hGm : MeasurableSet G := (measurableSet_toMeasurable _ _).compl
  have hGg : ∀ e ∈ G, e.generated := fun e he => by
    by_contra h
    exact he (subset_toMeasurable _ _ h)
  have hG1 : ∀ᵐ e ∂P, e ∈ G := by
    rw [ae_iff]
    show P {e | ¬ e ∈ G} = 0
    have : {e | ¬ e ∈ G} = toMeasurable P {e | ¬ e.generated} := by ext e; simp [G]
    rw [this, measure_toMeasurable]
    exact hgen
  let f : ℝ → PlaneRay → ℂ := fun τ => G.indicator fun e => N20_1T.tipM τ.toNNReal (e.inward 0).W
  have hf1 : ∀ τ, Measurable (f τ) := fun τ =>
    ((N20_1T.measurable_tipM _).comp (measurable_inwardWall 0)).indicator hGm
  have hfe : ∀ e ∈ G, ∀ τ, f τ e = radialTip (e.inward 0).W τ.toNNReal := fun e he τ => by
    have hA := N28_1Fin.inward_allGen (hGg e he) 0
    rw [show f τ e = _ from indicator_of_mem he _, N20_1T.tipM_eq hA.cont (hA.gen0 _)]
  have hfc : ∀ e, Continuous fun τ => f τ e := fun e => by
    by_cases he : e ∈ G
    · have hA := N28_1Fin.inward_allGen (hGg e he) 0
      simp only [hfe e he]
      exact hA.tip0.comp continuous_real_toNNReal
    · have : (fun τ => f τ e) = fun _ => 0 := funext fun τ => indicator_of_notMem he _
      rw [this]; exact continuous_const
  have hfm : Measurable fun x : PlaneRay × ℝ => f x.2 x.1 :=
    (measurable_uncurry_of_continuous_of_measurable hfc hf1).comp measurable_swap
  have hS : MeasurableSet {x : PlaneRay × ℝ | f x.2 x.1 ∈ circle} := hfm isClosed_sphere.measurableSet
  have h1 : ∀ᵐ x ∂P.prod (volume.restrict (Ici (0 : ℝ))), f x.2 x.1 ∉ circle := by
    refine (Measure.ae_prod_iff_ae_ae (p := fun x : PlaneRay × ℝ => f x.2 x.1 ∉ circle) hS.compl).2 ?_
    filter_upwards [hG1] with e he
    have hA := N28_1Fin.inward_allGen (hGg e he) 0
    have h2 := occStep _ hA
    rw [ae_restrict_iff' measurableSet_Ici, ae_iff]
    refine measure_mono_null (fun τ hτ => ?_) h2
    simp only [mem_setOf_eq, Classical.not_imp, not_not] at hτ ⊢
    exact ⟨hτ.1, by rw [← hfe e he]; exact hτ.2⟩
  have h3 := (Measure.ae_ae_comm (p := fun e τ => f τ e ∉ circle) hS.compl).1 (Measure.ae_ae_of_ae_prod h1)
  filter_upwards [h3] with τ hτ
  filter_upwards [hτ, hG1] with e he heG hr
  exact he (by rw [hfe e heG]; exact hr)

/-- The same for every cut. -/
theorem rim_cut (hq : 0 < q) (hρ : -2 < ρ) {τ : ℝ≥0} (h : ∀ᵐ e ∂wpLaw q ρ μ, ¬ Rim 0 τ e) (s : ℝ) :
    ∀ᵐ e ∂wpLaw q ρ μ, ¬ Rim s τ e := by
  have hv := ((wp_law' μ hq hρ).2.2 s).1
  rw [← hv] at h
  refine (ae_of_ae_map (N24_5.measurable_viewedAt s).aemeasurable h).mono fun e he hr => he ?_
  unfold Rim at hr ⊢
  rwa [N24_5Scale.inward_viewedAt, zero_add]

/-- **`FreshStep` holds.** -/
theorem freshStep : FreshStep := by
  intro q ρ μ hq hρ s
  have hrim := ae_rim (μ := μ) hq hρ
  have hex : ∀ n : ℕ, ∃ τ : ℝ, 0 < τ ∧ τ < 1 / ((n : ℝ) + 1) ∧ ∀ᵐ e ∂wpLaw q ρ μ, ¬ Rim 0 τ.toNNReal e := by
    intro n
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hsub : Ioo (0 : ℝ) (1 / ((n : ℝ) + 1)) ⊆ Ici 0 := fun x hx => hx.1.le
    have h1 := ae_mono (Measure.restrict_mono hsub le_rfl) hrim
    have hne : (volume.restrict (Ioo (0 : ℝ) (1 / ((n : ℝ) + 1)))) ≠ 0 := by
      rw [Ne, Measure.restrict_eq_zero, Real.volume_Ioo, sub_zero, ENNReal.ofReal_eq_zero, not_le]
      exact hpos
    have : (ae (volume.restrict (Ioo (0 : ℝ) (1 / ((n : ℝ) + 1))))).NeBot := ae_neBot.2 hne
    have h2 : ∀ᵐ τ ∂volume.restrict (Ioo (0 : ℝ) (1 / ((n : ℝ) + 1))), ∀ᵐ e ∂wpLaw q ρ μ, ¬ Rim 0 τ.toNNReal e := h1
    obtain ⟨τ, hτ, hτm⟩ := (h2.and (ae_restrict_mem measurableSet_Ioo)).exists
    exact ⟨τ, hτm.1, hτm.2, hτ⟩
  choose τ hτ0 hτ1 hτ using hex
  have hall : ∀ᵐ e ∂wpLaw q ρ μ, ∀ n, ¬ Rim (s - τ n) (τ n).toNNReal e :=
    ae_all_iff.2 fun n => rim_cut hq hρ (hτ n) (s - τ n)
  filter_upwards [hall, wp_reg μ hq hρ] with e he hr
  refine ⟨hr.2.2 s, ?_⟩
  rintro ⟨u, hu, hue⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 (mem_Iio.1 hu))
  refine he n (N28_1Fin.tip_circle_of_trace hr.1 ?_)
  have hs : s - τ n + ((τ n).toNNReal : ℝ) = s := by rw [Real.coe_toNNReal _ (hτ0 n).le]; ring
  rw [hs, ← hue]
  exact mem_insert_of_mem _ (mem_image_of_mem _ (show u ≤ s - τ n by linarith [hτ1 n]))

/-- **`AccessStep` holds.** -/
theorem accessStep : AccessStep := by
  intro e hg s h0 hf
  have hat := N24_5Ray.atTip_of_generated hg s
  have hF := N28_1Fin.isClosed_pt_trace hg s
  have heq : (pt '' e.trace s) \ {pt (e.η s)} = pt '' insert 0 (e.η '' Iio s) := by
    ext x
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, hx⟩
      refine ⟨z, ?_, rfl⟩
      rcases hz with rfl | ⟨u, hu, rfl⟩
      · exact Or.inl rfl
      · rcases (mem_Iic.1 hu).lt_or_eq with h | h
        · exact Or.inr ⟨u, h, rfl⟩
        · exact absurd (by rw [h]; rfl) hx
    · rintro ⟨z, hz, rfl⟩
      rcases hz with rfl | ⟨u, hu, rfl⟩
      · exact ⟨mem_image_of_mem _ (mem_insert _ _), fun h => h0 (OnePoint.coe_injective h).symm⟩
      · exact ⟨mem_image_of_mem _ (mem_insert_of_mem _ (mem_image_of_mem _ (mem_Iio.1 hu).le)), fun h =>
          hf ⟨u, hu, OnePoint.coe_injective h⟩⟩
  have hpre : IsPreconnected ((pt '' e.trace s) \ {pt (e.η s)}) := by
    rw [heq]
    refine IsPreconnected.image ?_ _ OnePoint.continuous_coe.continuousOn
    have h1 : IsPreconnected (e.η '' Iio s) :=
      isPreconnected_Iio.image _ (N24_5.continuous_η_of_generated hg).continuousOn
    refine h1.subset_closure (subset_insert _ _) (insert_subset ?_ subset_closure)
    exact mem_closure_of_tendsto (hg s).1 ((eventually_lt_atBot s).mono fun u hu => mem_image_of_mem _ hu)
  have hcomp : (componentsOf ((pt '' e.trace s) \ {pt (e.η s)})).Subsingleton := by
    rintro U ⟨x, hx, rfl⟩ V ⟨y, hy, rfl⟩
    rw [hpre.connectedComponentIn hx, hpre.connectedComponentIn hy]
  have hU : IsComp (pt '' e.trace s)ᶜ (unboundedComp (e.trace s)) := ⟨pole, by simp [pole, pt], rfl⟩
  have hle := SectorSeparation.accesses_le hF hU hat.1.1 (pt (e.η s)) hcomp.finite
  have h1 := hle.trans (encard_le_one_iff_subsingleton.2 hcomp)
  have hm : cpt (e.w s) ∈ accesses (e.inv s) (pt (e.η s)) :=
    ⟨mem_image_of_mem _ (mem_sphere_zero_iff_norm.2 (norm_cis _)), hat.2⟩
  exact (encard_le_one_iff_subsingleton.1 h1).eq_singleton_of_mem hm

end IGBlueprint.Lib.N38_6Fin
