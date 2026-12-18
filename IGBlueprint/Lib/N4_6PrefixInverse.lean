import IGBlueprint.Lib.N4_6ChartPrefix
import IGBlueprint.Lib.N4_6ChartInverse

/-! The normalized component chart selected from a finite rooted prefix
has a jointly Borel inverse on its disk whenever that component is valid. -/

set_option autoImplicit false
noncomputable section

open Set Topology MeasureTheory Metric
open scoped Classical ComplexOrder

namespace IGBlueprint.Lib.N4_6PrefixInverse

open IGBlueprint IGBlueprint.Lib.N4_6Component IGBlueprint.Lib.N4_6ChartPrefix
open IGBlueprint.Lib.N4_6ChartInverse IGBlueprint.Lib.N4_1
open SupercriticalConformalCovariance InteractingSLE

/-- The normalized component's disk chart and its inverse can be chosen
together as total Borel functions of the prefix. -/
theorem exists_prefix_inverse {C : Cap} (hC : C.valid) {A : BankView} {v : ℝ} {s : Side}
    (hA : A.good C v s) {V : Set ℂ} (hV : IsOpen V) (hVsc : IsSimplyConnected V)
    (hsub : V ⊆ points C.inside) (hproper : V ≠ univ) (a : ℂ) :
    ∃ Φ Ψ : Curve → ℂ → ℂ,
      Measurable (fun p : Curve × ℂ => Φ p.1 p.2) ∧
      Measurable (fun p : Curve × ℂ => Ψ p.1 p.2) ∧
      ∀ c, c.start = pt 0 → pole ∉ c.trace → a ∈ localOff V A c →
        let U := connectedComponentIn (localOff V A c) a
        IsConformalBijection (Φ c) U (ball 0 1) ∧ Φ c a = 0 ∧ 0 < deriv (Φ c) a ∧
          (∀ z ∉ U, Φ c z = 0) ∧ IsConformalBijection (Ψ c) (ball 0 1) U ∧
          (∀ z ∈ U, Ψ c (Φ c z) = z) ∧ (∀ z ∈ ball (0 : ℂ) 1, Φ c (Ψ c z) = z) := by
  obtain ⟨Φ,hΦm,hΦ⟩ := exists_prefix_chart hC hA hV hVsc hsub hproper a
  let E : Set Curve := {c | c.start = pt 0 ∧ pole ∉ c.trace ∧ a ∈ localOff V A c}
  have hfin : MeasurableSet {c : Curve | pole ∉ c.trace} := by
    simpa only [disjoint_singleton_right] using (measurableSet_disjoint_trace (isCompact_singleton (x := pole)))
  have hm : MeasurableSet {c : Curve | a ∈ localOff V A c} := by
    simpa only [singleton_subset_iff] using (measurable_localOff hA hsub (isCompact_singleton (x := a)))
  have hE : MeasurableSet E := (N4_3Start.measurableSet_start (pt 0)).inter (hfin.inter hm)
  let U (c : Curve) := if c ∈ E then connectedComponentIn (localOff V A c) a else ∅
  have hU : MeasurableSet {p : Curve × ℂ | p.2 ∈ U p.1} := by
    have he : {p : Curve × ℂ | p.2 ∈ U p.1} = (E ×ˢ univ) ∩
        ({p | Φ p.1 p.2 ≠ 0} ∪ {p : Curve × ℂ | p.2 = a}) := by
      ext p
      by_cases hp : p.1 ∈ E
      · obtain ⟨hΦC,hΦ0,-,hΦz⟩ := hΦ p.1 hp.1 hp.2.1 hp.2.2
        have ha : a ∈ connectedComponentIn (localOff V A p.1) a := mem_connectedComponentIn hp.2.2
        change p.2 ∈ U p.1 ↔ (p.1 ∈ E ∧ p.2 ∈ (univ : Set ℂ)) ∧ (Φ p.1 p.2 ≠ 0 ∨ p.2 = a)
        rw [show U p.1 = connectedComponentIn (localOff V A p.1) a from if_pos hp]
        constructor
        · intro hz
          refine ⟨⟨hp,mem_univ _⟩,?_⟩
          by_cases he : Φ p.1 p.2 = 0
          · exact Or.inr (hΦC.2.injOn hz ha (he.trans hΦ0.symm))
          · exact Or.inl he
        · rintro ⟨-,hz | he⟩
          · exact not_not.1 fun h => hz (hΦz p.2 h)
          · rw [he]; exact ha
      · simp [U,hp]
    rw [he]
    exact (hE.prod MeasurableSet.univ).inter ((hΦm (measurableSet_singleton 0).compl).union
      (measurableSet_eq_fun measurable_snd measurable_const))
  have hi (c : Curve) : InjOn (Φ c) (U c) := by
    by_cases hc : c ∈ E
    · rw [show U c = connectedComponentIn (localOff V A c) a from if_pos hc]
      exact (hΦ c hc.1 hc.2.1 hc.2.2).1.2.injOn
    · simp [U,hc]
  obtain ⟨Ψ,hΨm,hΨ⟩ := exists_measurable_chart_inverse hU hΦm hi
  refine ⟨Φ,Ψ,hΦm,hΨm,?_⟩
  intro c h0 hfinite ha
  dsimp only
  obtain ⟨hf,hf0,hfd,hfz⟩ := hΦ c h0 hfinite ha
  have hc : c ∈ E := ⟨h0,hfinite,ha⟩
  have he (z : ℂ) (hz : z ∈ connectedComponentIn (localOff V A c) a) : Ψ c (Φ c z) = z :=
    hΨ c z (by simpa [U,hc] using hz)
  have hUo : IsOpen (connectedComponentIn (localOff V A c) a) := (localOff_open hA hV hsub c).connectedComponentIn
  have hΨC := isConformalBijection_invFunOn hUo hf
  have heq : EqOn (Function.invFunOn (Φ c) (connectedComponentIn (localOff V A c) a)) (Ψ c) (ball (0 : ℂ) 1) := by
    intro z hz
    obtain ⟨w,hw,rfl⟩ := hf.2.surjOn hz
    rw [he w hw,hf.2.injOn.leftInvOn_invFunOn hw]
  have hΨC' : IsConformalBijection (Ψ c) (ball 0 1) (connectedComponentIn (localOff V A c) a) :=
    ⟨hΨC.1.congr heq.symm,hΨC.2.congr heq⟩
  refine ⟨hf,hf0,hfd,hfz,hΨC',he,?_⟩
  intro z hz
  obtain ⟨w,hw,rfl⟩ := hf.2.surjOn hz
  rw [he w hw]

end IGBlueprint.Lib.N4_6PrefixInverse
