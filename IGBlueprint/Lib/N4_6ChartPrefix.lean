import IGBlueprint.Lib.N4_6ChartMeas
import IGBlueprint.Lib.N4_6ComponentSC

/-! A normalized receiving chart can be selected measurably on all stopped
prefix observations. The admissibility event only asks for a finite rooted
curve and a probe in its physical complement. -/

set_option autoImplicit false
noncomputable section

open Set Topology MeasureTheory Metric
open scoped Classical ComplexOrder

namespace IGBlueprint.Lib.N4_6ChartPrefix

open IGBlueprint IGBlueprint.Lib.N4_6Component IGBlueprint.Lib.N4_6ComponentSC
open IGBlueprint.Lib.N4_6ChartMeas IGBlueprint.Lib.N4_1
open SupercriticalConformalCovariance

/-- A total Borel family of disk charts, with a zero default off the Borel
admissibility event. It is the uniquely normalized Riemann coordinate on
each finite rooted prefix with the prescribed probe. -/
theorem exists_prefix_chart {C : Cap} (hC : C.valid) {A : BankView} {v : ℝ} {s : Side}
    (hA : A.good C v s) {V : Set ℂ} (hV : IsOpen V) (hVsc : IsSimplyConnected V)
    (hsub : V ⊆ points C.inside) (hproper : V ≠ univ) (a : ℂ) :
    ∃ Φ : Curve → ℂ → ℂ, Measurable (fun p : Curve × ℂ => Φ p.1 p.2) ∧
      ∀ c, c.start = pt 0 → pole ∉ c.trace → a ∈ localOff V A c →
        IsConformalBijection (Φ c) (connectedComponentIn (localOff V A c) a) (ball 0 1) ∧
        Φ c a = 0 ∧ 0 < deriv (Φ c) a ∧
        ∀ z ∉ connectedComponentIn (localOff V A c) a, Φ c z = 0 := by
  let E : Set Curve := {c | c.start = pt 0 ∧ pole ∉ c.trace ∧ a ∈ localOff V A c}
  have hfin : MeasurableSet {c : Curve | pole ∉ c.trace} := by
    simpa only [disjoint_singleton_right] using (measurableSet_disjoint_trace (isCompact_singleton (x := pole)))
  have hm : MeasurableSet {c : Curve | a ∈ localOff V A c} := by
    simpa only [singleton_subset_iff] using (measurable_localOff hA hsub (isCompact_singleton (x := a)))
  have hE : MeasurableSet E := (N4_3Start.measurableSet_start (pt 0)).inter (hfin.inter hm)
  have hsc (c : E) : IsSimplyConnected (connectedComponentIn (localOff V A c.1) a) := by
    apply simplyConnected_localOff hC hA hV hVsc hsub c.2.1 ?_ c.2.2.2
    intro t ht he
    exact c.2.2.1 ⟨t,⟨ht.1,ht.2.le⟩,he⟩
  obtain ⟨Ψ,hΨ,hΨz,hΨm⟩ := exists_normalized_local_chart_joint hA hV hsub
    (c := fun c : E => c.1) measurable_subtype_coe a (fun c => c.2.2.2) hsc hproper
  let Φ (c : Curve) (z : ℂ) := if hc : c ∈ E then Ψ ⟨c,hc⟩ z else 0
  refine ⟨Φ,?_,?_⟩
  · let D : Set (Curve × ℂ) := E ×ˢ univ
    have hD : MeasurableSet D := hE.prod MeasurableSet.univ
    let f : D → E × ℂ := fun p => (⟨p.1.1,p.2.1⟩,p.1.2)
    have hfm : Measurable f := ((measurable_fst.comp measurable_subtype_coe).subtype_mk).prodMk
      (measurable_snd.comp measurable_subtype_coe)
    have h := Measurable.dite (hΨm.comp hfm) (measurable_const (a := (0 : ℂ))) hD
    convert h using 1
    funext p
    by_cases hp : p.1 ∈ E <;> simp [Φ,D,f,hp]
  · intro c hc hfin ha
    have h : c ∈ E := ⟨hc,hfin,ha⟩
    have he : Φ c = Ψ ⟨c,h⟩ := by funext z; simp [Φ,h]
    rw [he]
    have hspec := hΨ (⟨c,h⟩ : E)
    have hzspec := hΨz (⟨c,h⟩ : E)
    exact ⟨hspec.1,hspec.2.1,hspec.2.2,hzspec⟩

end IGBlueprint.Lib.N4_6ChartPrefix
