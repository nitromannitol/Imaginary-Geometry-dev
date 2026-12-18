import IGBlueprint.Lib.N23_1ObservedHarmonic
import IGBlueprint.Lib.N23_1HarmonicMonotone
import IGBlueprint.Lib.N23_1MultipleTimes

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N23_1
open IGBlueprint IGBlueprint.Lib.SphereTopology

/-- A countable dense set of finite observers in the sphere. -/
def rationalObserver (o : ℚ × ℚ) : ℂ := Complex.equivRealProdCLM.symm (o.1,o.2)

theorem denseRange_rationalObserver : DenseRange (pt ∘ rationalObserver) := by
  have h : DenseRange (fun o : ℚ × ℚ => ((o.1 : ℝ),(o.2 : ℝ))) :=
    Rat.denseRange_cast.prodMap Rat.denseRange_cast
  have h' : DenseRange rationalObserver :=
    Complex.equivRealProdCLM.symm.surjective.denseRange.comp h
      Complex.equivRealProdCLM.symm.continuous
  exact OnePoint.denseRange_coe.comp h' OnePoint.continuous_coe

/-- Compact set of points in the past trace that are visited again
during a bounded future window. -/
def repeatedWindow (e : PlaneRay) (s : ℝ) (m : ℕ) : Region :=
  (pt '' e.trace s) ∩ (pt ∘ e.η) '' Icc s (s+(m : ℝ))

theorem isCompact_repeatedWindow {e : PlaneRay} (hg : e.generated) (s : ℝ) (hn : e.η s ≠ 0)
    (m : ℕ) : IsCompact (repeatedWindow e s m) := by
  have hC := (prefix_continuum hg s hn).1
  have hη : Continuous (pt ∘ e.η) := OnePoint.continuous_coe.comp (N24_5.continuous_η_of_generated hg)
  exact hC.inter_right (isCompact_Icc.image hη).isClosed

/-- The conditional angular avoidance event makes every bounded future
repeat set angular-null in the old observer chart. -/
theorem volume_repeatedWindow {e : PlaneRay} {s : ℝ} {f : SphereMap}
    (h : ∀ᵐ θ ∂volume.restrict (Icc (0 : ℝ) fullTurn),
      ∀ t : ℝ≥0, pt (e.η (s+t)) ≠ f (cpt θ)) (m : ℕ) :
    volume {θ ∈ Icc (0 : ℝ) fullTurn | f (cpt θ) ∈ repeatedWindow e s m} = 0 := by
  let A := {θ | f (cpt θ) ∈ repeatedWindow e s m}
  have hae : ∀ᵐ θ ∂volume.restrict (Icc (0 : ℝ) fullTurn), θ ∉ A := by
    filter_upwards [h] with θ hθ
    rintro ⟨_,u,hu,he⟩
    have ht : s+(u-s).toNNReal = u := by
      rw [Real.coe_toNNReal _ (sub_nonneg.2 hu.1)]
      ring
    exact hθ (u-s).toNNReal (by rw [ht]; exact he)
  have hz := measure_eq_zero_iff_ae_notMem.2 hae
  rw [Measure.restrict_apply' measurableSet_Icc] at hz
  refine le_antisymm ?_ bot_le
  rw [← hz]
  exact measure_mono fun θ hθ => ⟨hθ.2,hθ.1⟩

/-- The deterministic compact-window argument on a single whole-plane
sample with simultaneous angular avoidance at rational cuts and
rational observers. Every final component is contained in the
appropriate earlier observer component. -/
theorem invisible_multiple_of_observers {e : PlaneRay} (hg : e.generated)
    (hn : ∀ t, e.η t ≠ 0)
    (hav : ∀ (s : ℚ) (o : ℚ × ℚ), rationalObserver o ∉ e.trace (s : ℝ) →
      ∃ f : SphereMap, Extended f disc
        (connectedComponentIn (pt '' e.trace (s : ℝ))ᶜ (pt (rationalObserver o))) ∧
        ∀ᵐ θ ∂volume.restrict (Icc (0 : ℝ) fullTurn),
          ∀ t : ℝ≥0, pt (e.η ((s : ℝ)+t)) ≠ f (cpt θ)) :
    ∀ T V, IsComp (e.prefixTo T).traceᶜ V →
      (∃ f, Extended f disc V) ∧
      ∀ f, Extended f disc V →
        volume {θ ∈ Icc (0 : ℝ) fullTurn | 1 < (e.prefixTo T).visits (f (cpt θ))} = 0 := by
  intro T V hV
  rw [prefix_trace_eq hg T] at hV
  refine ⟨exists_prefix_chart hg T (hn T) hV,fun g hchart => ?_⟩
  have hVC : IsRegion V := isRegion_of_isComp_compl (prefix_continuum hg T (hn T)).1 hV
  have hVsubset : V ⊆ (pt '' e.trace T)ᶜ := by
    obtain ⟨x,hx,rfl⟩ := hV
    exact connectedComponentIn_subset _ _
  obtain ⟨o,ho⟩ := denseRange_rationalObserver.exists_mem_open hVC.1 hVC.2.nonempty
  change pt (rationalObserver o) ∈ V at ho
  have hnull (s : ℚ) (hs : (s : ℝ) ≤ T) (m : ℕ) :
      volume {θ ∈ Icc (0 : ℝ) fullTurn | g (cpt θ) ∈ repeatedWindow e s m} = 0 := by
    have htrace : e.trace (s : ℝ) ⊆ e.trace T := by
      exact insert_subset_insert (image_mono (Iic_subset_Iic.2 hs))
    have hsub : V ⊆ (pt '' e.trace (s : ℝ))ᶜ :=
      hVsubset.trans (compl_subset_compl.2 (image_mono htrace))
    have hoOff : rationalObserver o ∉ e.trace (s : ℝ) := fun he =>
      hsub ho (mem_image_of_mem pt he)
    let U := connectedComponentIn (pt '' e.trace (s : ℝ))ᶜ (pt (rationalObserver o))
    have hUV : V ⊆ U := hVC.2.isPreconnected.subset_connectedComponentIn ho hsub
    obtain ⟨f,hf,hfuture⟩ := hav s o hoOff
    have hh : U ⊆ (pt '' e.trace (s : ℝ))ᶜ := connectedComponentIn_subset _ _
    have hA : repeatedWindow e s m ⊆ Uᶜ := fun p hp h => hh h hp.1
    have h0 : pt 0 ∉ U := fun h => hh h (mem_image_of_mem pt (mem_insert _ _))
    exact volume_null_nested hf hchart hUV (isCompact_repeatedWindow hg s (hn s) m)
      hA h0 (volume_repeatedWindow hfuture m)
  let B := ⋃ s : ℚ, ⋃ (_ : (s : ℝ) ≤ T), ⋃ m : ℕ,
    {θ ∈ Icc (0 : ℝ) fullTurn | g (cpt θ) ∈ repeatedWindow e s m}
  have hB : volume B = 0 := measure_iUnion_null fun s =>
    measure_iUnion_null fun hs => measure_iUnion_null fun m => hnull s hs m
  refine le_antisymm ?_ bot_le
  rw [← hB]
  apply measure_mono
  intro θ hθ
  obtain ⟨u,v,huv,hvT,hu,hv⟩ := exists_ordered_repeat hg hn hθ.2
  obtain ⟨s,hus,hsv⟩ := exists_rat_btwn huv
  obtain ⟨m,hm⟩ := exists_nat_ge (v-(s : ℝ))
  refine mem_iUnion.2 ⟨s,mem_iUnion.2 ⟨hsv.le.trans hvT,mem_iUnion.2 ⟨m,hθ.1,?_⟩⟩⟩
  refine ⟨?_,?_⟩
  · rw [← hu]
    exact mem_image_of_mem pt (mem_insert_of_mem _ ⟨u,mem_Iic.2 hus.le,rfl⟩)
  · exact ⟨v,⟨hsv.le,by linarith⟩,hv⟩

/-- Harmonic invisibility of multiple visits, simultaneously on all
prefixes of every stationary whole-plane law with no seed visits. -/
theorem ae_invisible_multiple {q ρ μ : ℝ} (hq : flowing q) (hρ : -2 < ρ)
    {P : Measure PlaneRay} (hP : PlaneLaw q ρ μ P)
    (hn : ∀ᵐ e ∂P, ∀ t, e.η t ≠ 0) :
    ∀ᵐ e ∂P, ∀ T V, IsComp (e.prefixTo T).traceᶜ V →
      (∃ f, Extended f disc V) ∧
      ∀ f, Extended f disc V →
        volume {θ ∈ Icc (0 : ℝ) fullTurn | 1 < (e.prefixTo T).visits (f (cpt θ))} = 0 := by
  have hall := ae_all_iff.2 fun s : ℚ => ae_all_iff.2 fun o : ℚ × ℚ =>
    ae_observer_harmonicAvoid hq hρ hP hn (rationalObserver o) (s : ℝ)
  filter_upwards [hall,hP.2.1,hn] with e he hg hne
  exact invisible_multiple_of_observers hg.1 hne he

end IGBlueprint.Lib.N23_1
