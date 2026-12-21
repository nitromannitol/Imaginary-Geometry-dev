import IGBlueprint.Lib.N25_6Clock
import IGBlueprint.Lib.N22_1ExitWitnessComplete
import IGBlueprint.Lib.N22_1AeMapContinuousSigma
import IGBlueprint.Lib.N22_1LiftGeometry
import IGBlueprint.Lib.N24_5H
import IGBlueprint.Lib.N25_6MaxOrdinary

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib N20_0 N22_1

/-- Each proper compact exit is the actual stopped record of a
full generated absolutely marked ray. This is a proposition on the
entire exit record, so use continuous-code descent. -/
theorem proper_exit_generated_source (p : Seed) (hp : p.good)
    {U V : Window} {m : ℂ→ℝ} (hU : properData U m) (hV : exitWindow V U) :
    ∀ᵐ y∂exitJoint p m V U,∃ e : PlaneRay,e.generated∧y.1=e.exitRay V := by
  obtain ⟨Ω,mΩ,hΩ,hne,ν,hν,hν0,Φ,g,hΦ,hg,hProb,hLaw,hAC,hRead⟩ :=
    exitFullWitness p hp U V m hU hV
  letI := mΩ
  letI := hΩ
  letI := hne
  letI := hProb
  letI : IsProbabilityMeasure (ν.map Φ) := (Measure.isProbabilityMeasure_map_iff hΦ.aemeasurable).2 inferInstance
  have hgGen : ∀ᵐ ω∂ν,(g ω).generated :=
    ae_of_ae_map hg.aemeasurable
      (hAC.ae_le ((N24_5.planeLaw_rayLaw hp).2.1.mono fun _ he=>he.1))
  have hSource : ∀ᵐ ω∂ν,∃ e : PlaneRay,e.generated∧(Φ ω).1=e.exitRay V := by
    filter_upwards [hRead,hgGen] with ω h hg'
    obtain ⟨i,hi⟩ := h.2
    exact ⟨liftRay (g ω) i,fun T=>liftRay_geometric (hg' T) i,hi⟩
  rw [←hLaw]
  exact ae_map_continuous_pair_sigmaFinite hΦ.aemeasurable (hRead.mono fun _ h=>h.1) hSource

/-- A common maximal sample has such an extension at every recorded
level. No choice of extension measurable in that sample is needed. -/
theorem maximal_generated_sources (p : Seed) (hp : p.good)
    {U : Window} {m : ℂ→ℝ} (hU : properData U m)
    (hEx : Exhausts U (exhauster U)) {P : Measure (MaxPair U)}
    (hMax : Maximal p U m (exhauster U) P) :
    ∀ᵐ y∂P,∀ n,∃ e : PlaneRay,e.generated∧y.1 n=e.exitRay (exhauster U n) := by
  apply ae_all_iff.2
  intro n
  have h := proper_exit_generated_source p hp hU (hEx.1 n).1
  have hLevel := hMax.2.2 n
  rw [←hLevel.2] at h
  exact ae_of_ae_map hLevel.1 h

end IGBlueprint.Lib.N25_6

namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib N20_0 N22_1

/-- The selected full extension at a level beyond the two cuts has
exactly the absolute clock records throughout the intervening time. -/
theorem generated_source_atClock {U : Window} {γ : Ray}
    (hEx : Exhausts U (exhauster U)) (hC : Ray.consistent (exhauster U) γ)
    (hAd : ∀ n,(γ n).admissibleTo (Ray.endTime U γ n))
    {n : ℕ} {e : PlaneRay} (he : e.generated)
    (hRead : γ n=e.exitRay (exhauster U n)) {t : ℝ}
    (ht : t≤Ray.endTime U γ n) :
    ∀ u≤t,Ray.atClock U γ u=e.absolute u := by
  let V := exhauster U n
  have hV := (hEx.1 n).1
  have hHit := generated_has_exit he hV.1 (hV.2.2.1.isBounded.subset subset_closure)
  have hTime := (exitRay_stopped_of_hit hV.1 (N20_0.continuous_of_generated he).2
    (he 0).1 hHit).1
  have hτ : Ray.endTime U γ n=e.exitTime V := by
    change (γ n).exitTime V=e.exitTime V
    rw [hRead,hTime]
  intro u hu
  let i := sInf {j | u≤Ray.endTime U γ j}
  have hi : u≤Ray.endTime U γ i := Nat.sInf_mem (s:={j | u≤Ray.endTime U γ j}) ⟨n,hu.trans ht⟩
  have hin : i≤n := Nat.sInf_le (s:={j | u≤Ray.endTime U γ j}) (hu.trans ht)
  change (γ i).absolute u=e.absolute u
  rw [(ordered_absolute_record hEx hC hAd hin).2 u hi,hRead,PlaneRay.exitRay,
    absolute_absolute,min_eq_right (hτ ▸ hu.trans ht)]

end IGBlueprint.Lib.N25_6
