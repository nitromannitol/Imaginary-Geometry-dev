import IGBlueprint.Lib.N4_1CorrH
import IGBlueprint.Lib.N27_5ExitPullAC
import IGBlueprint.Lib.N27_5SignalsDefs
import Mathlib.Probability.Kernel.CondDistrib

/-! # Node 27.5, exit light: travel read on a dominated law of fields

The almost sure property of travel is a statement over all curves, so it is carried to the image
law of the trimming by disintegration on the standard Borel field space, with no measurability of
the property. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal

namespace IGBlueprint.Lib.N27_5

open IGBlueprint IGBlueprint.Lib LQGMetric InteractingSLE.GFF IGBlueprint.Lib.N25_2
open SupercriticalConformalCovariance SupercriticalConformalCovariance.ZBConformal

/-- An almost sure property of the values of a measurable map on a standard Borel space holds
almost surely for the image law, whatever the property. -/
theorem ae_map_of_ae_comp {Ω β : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace β] [StandardBorelSpace β] {P : Measure Ω} [IsFiniteMeasure P] {f : Ω → β}
    (hf : Measurable f) {Q : β → Prop} (h : ∀ᵐ ω ∂P, Q (f ω)) : ∀ᵐ b ∂P.map f, Q b := by
  rcases isEmpty_or_nonempty Ω with hΩ | hΩ
  · simp [Measure.eq_zero_of_isEmpty P]
  have hdiag : MeasurableSet {p : β × β | p.1 = p.2} := by
    letI := upgradeStandardBorel β
    exact (isClosed_eq continuous_fst continuous_snd).measurableSet
  set N := toMeasurable P {ω | ¬Q (f ω)} with hN
  have hN0 : P N = 0 := by rw [hN, measure_toMeasurable]; exact ae_iff.1 h
  have hc : (P.map f) ⊗ₘ condDistrib id f P = P.map (fun ω => (f ω, ω)) :=
    compProd_map_condDistrib hf.aemeasurable aemeasurable_id
  have : ∀ᵐ p ∂(P.map f) ⊗ₘ condDistrib id f P, p.1 = f p.2 ∧ p.2 ∉ N := by
    rw [hc]
    refine (ae_map_iff (hf.prodMk measurable_id).aemeasurable ?_).2 ?_
    · exact ((measurable_fst.prodMk (hf.comp measurable_snd)) hdiag).inter
        ((measurableSet_toMeasurable _ _).compl.preimage measurable_snd)
    · filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN0] with ω hω
      exact ⟨rfl, hω⟩
  filter_upwards [Measure.ae_ae_of_ae_compProd this] with b hb
  obtain ⟨ω, h1, h2⟩ := hb.exists
  by_contra hQ
  exact h2 (subset_toMeasurable _ _ (show ¬Q (f ω) by rwa [← h1]))

theorem exit_pull_measurable {N D D'' D' : Window} {β : ℂ → ℝ} {g : ℂ → ℂ}
    (h1 : insideCompactly D D'') (h2 : insideCompactly D'' D')
    (hd : DifferentiableOn ℂ g (points D')) (hi : InjOn g (points D'))
    (hmaps : MapsTo g (points D') (points N)) (hβ : Harmonic (points D') β) :
    Measurable (pullAdd (U := N) D g β) := by
  have hDD'' : D ≤ D'' := fun z hz => h1.2 (subset_closure hz)
  have hD''D' : D'' ≤ D' := fun z hz => h2.2 (subset_closure hz)
  have hd'' : DifferentiableOn ℂ g (points D'') := hd.mono hD''D'
  have hi'' : InjOn g (points D'') := hi.mono hD''D'
  have hd0 : ∀ z ∈ points D', deriv g z ≠ 0 := fun z hz =>
    QuantumZipper.CA.deriv_ne_zero_of_injOn D'.isOpen hd hi hz
  set V : Window := N4_1.imgWin D'' g hd'' hi'' with hVdef
  have hVN : V ≤ N := ((image_mono (f := g) hD''D').trans hmaps.image_subset)
  have hβD : LocallyIntegrableOn β (points D) :=
    ((N25_2.continuousOn_of_harmonic hβ).mono (hDD''.trans hD''D')).locallyIntegrableOn
      D.isOpen.measurableSet
  have he : pullAdd (U := N) D g β = fun T =>
      restrictField D (distPullback (N4_1.bij_imgWin hd'' hi'') (restrictField V T)) +
        regular D β := by
    funext T
    rw [N4_1.pullAdd_eq_pull hd'' hi'' hVN hDD'' (fun z hz => hd0 z (hD''D' hz)) hβD T,
      N25_2.restrictField_eq hVN]
  rw [he]
  have hA : Measurable (restrictField (U := D'') D) := by
    rw [funext (N25_2.restrictField_eq hDD'')]; exact measurable_restrictDist D
  have hB : Measurable (restrictField (U := N) V) := by
    rw [funext (N25_2.restrictField_eq hVN)]; exact measurable_restrictDist V
  exact (measurable_add_fld (regular D β)).comp
    (hA.comp ((measurable_distPullback (N4_1.bij_imgWin hd'' hi'')).comp hB))

/-- Travel read on any law of fields on the middle disk dominated by the trimmed free field:
success for the pulled field on a curve inside the small disk gives success for the field on all
the image arcs. -/
theorem exit_ac_travel {k : ℝ} {R : Test} (ht : Travel k R) {A D D' B : Window}
    (hA : Disk A) (hD : Disk D) (hD' : Disk D') (hDD' : insideCompactly D D')
    (hZ : ZBAdmissible D') (hAB : insideCompactly A B) {f : ℂ → ℂ} {α : ℂ → ℝ}
    (hd : DifferentiableOn ℂ f (points B)) (hi : InjOn f (points B))
    (hm : MapsTo f (points B) (points D)) (hl : Lift (points B) f α)
    {lam : Measure (Fld D)} (hac : lam ≪ (gffLaw D' fun _ => 0).map (restrictField (U := D') D)) :
    ∀ᵐ H ∂lam, ∀ K : Curve, K.Simple → K.Nontrivial → K.trace ⊆ onSphere A →
      AreaHit R (coordField A f α (chi k) H) K →
      ∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 → AreaHit R H ((K.part u v).map (atInfinity f)) := by
  have hDle : D ≤ D' := fun z hz => hDD'.2 (subset_closure hz)
  have htr := ht A D D' hA hD hD' hDD' B f α hAB hd hi hm hl
  have hr : Measurable (restrictField (U := D') D) := by
    rw [funext (N25_2.restrictField_eq hDle)]; exact measurable_restrictDist D
  haveI : IsProbabilityMeasure (gffLaw D' fun _ => (0 : ℝ)) :=
    N25_2.isProbabilityMeasure_gffLaw hZ locallyIntegrableOn_zero
  exact hac.ae_le (ae_map_of_ae_comp hr htr)

end IGBlueprint.Lib.N27_5
