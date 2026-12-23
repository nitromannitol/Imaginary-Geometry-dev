import IGBlueprint.RealReadings
import IGBlueprint.Lib.N6_3FinNull
import IGBlueprint.Lib.N17_2Raw
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N17_2Rev
import IGBlueprint.Lib.N19_2Geo
import IGBlueprint.Lib.N3_2
import IGBlueprint.Lib.N5_2L
import IGBlueprint.Lib.N4_3Rep
import IGBlueprint.Lib.N4_5B

/-!
# Node 59.2: elementary facts about the cover, its deck and images of curves

Local copies of lemmas of `DefectA05Lift`, `DefectA04Banks` and `N9_3FinBetween`: those modules import
`S61Compare`, hence the frozen file of this node, and so must not be used here.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N59_2Fin

theorem exchange_zero : exchange (pt 0) = pole := by
  simp [exchange, dilation, invert, atInfinity, pt, pole]

theorem exchange_pole : exchange pole = pt 0 := by
  simp [exchange, dilation, invert, atInfinity, pt, pole]

theorem exchange_of_ne {z : ℂ} (h : z ≠ 0) : exchange (pt z) = pt (-z⁻¹) := by
  simp [exchange, dilation, invert, atInfinity, pt, h]

theorem translate_pole (a : ℂ) : translate a pole = pole := rfl
theorem translate_pt (a z : ℂ) : translate a (pt z) = pt (z+a) := rfl

theorem coverShift_zero (n : ℤ) : coverShift n (pt 0) = pt 0 := by
  show exchange (translate _ (exchange (pt 0))) = pt 0
  rw [exchange_zero, translate_pole, exchange_pole]

theorem continuous_coverShift (n : ℤ) : Continuous (coverShift n) :=
  N17_2Rev.continuous_exchange.comp ((N5_2.continuous_translate _).comp N17_2Rev.continuous_exchange)

/-- The coordinate `-1/v` of the cover. -/
theorem coverDisk_exchange (u w : ℂ) :
    coverDisk u (exchange (pt w)) = pt (cis (2*u.arg)*Complex.exp (Complex.I*w)) := by
  by_cases h : w = 0
  · subst h
    rw [exchange_zero]
    unfold coverDisk
    rw [ite_eq_right (show pole ≠ pt 0 from OnePoint.infty_ne_coe _)]
    simp [coverTurn, value, pole]
  · rw [exchange_of_ne h]
    have h1 : -w⁻¹ ≠ 0 := neg_ne_zero.2 (inv_ne_zero h)
    unfold coverDisk
    rw [ite_eq_right (show ¬ pt (-w⁻¹) = pt 0 from fun e => h1 (OnePoint.coe_injective e))]
    congr 3
    show -Complex.I / (-w⁻¹) = _
    field_simp

theorem coverShift_add (m n : ℤ) (x : Sph) :
    coverShift m (coverShift n x) = coverShift (n+m) x := by
  show exchange (translate _ (exchange (exchange (translate _ (exchange x))))) = _
  rw [N3_2.exchange_exchange]
  show _ = exchange (translate _ (exchange x))
  congr 1
  induction exchange x using OnePoint.rec with
  | infty => rfl
  | coe z =>
    show pt (z + fullTurn*n + fullTurn*m) = pt (z + fullTurn*((n+m : ℤ) : ℂ))
    congr 1
    push_cast
    ring

theorem coverShift_neg (n : ℤ) (x : Sph) : coverShift (-n) (coverShift n x) = x := by
  rw [coverShift_add, add_neg_cancel]
  show exchange (translate _ (exchange x)) = x
  have h : ∀ y : Sph, translate (fullTurn*((0 : ℤ) : ℂ)) y = y := by
    intro y
    induction y using OnePoint.rec with
    | infty => rfl
    | coe z =>
      show pt (z + fullTurn*((0 : ℤ) : ℂ)) = pt z
      simp
  rw [h, N3_2.exchange_exchange]

theorem continuous_atInfinity {f : ℂ → ℂ} (hf : Continuous f)
    (ht : Tendsto f (cocompact ℂ) (cocompact ℂ)) : Continuous (atInfinity f) :=
  OnePoint.continuous_map hf (by rwa [Filter.coclosedCompact_eq_cocompact])

theorem diskToHalf_eq (u : ℂ) : diskToHalf u =
    atInfinity (fun z => z + star u) ∘ atInfinity (fun z => (u - star u) * z) ∘ invert ∘
      atInfinity (fun z => 1 - z) := by
  funext x
  induction x using OnePoint.rec with
  | infty => simp [diskToHalf, atInfinity, invert, pt]
  | coe z =>
    by_cases h : z = 1
    · subst h
      simp [diskToHalf, atInfinity, invert, pt, pole]
    · have h' : 1 - z ≠ 0 := fun e => h (by linear_combination -e)
      simp only [diskToHalf, atInfinity, invert, pt, Function.comp_apply, OnePoint.elim_some,
        OnePoint.map_some, h, h', ite_false]
      congr 1
      field_simp
      ring

theorem continuous_diskToHalf (u : ℂ) (hu : u ∈ H) : Continuous (diskToHalf u) := by
  have hp : (0 : ℝ) < u.im := hu
  have hne : u - star u ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp at this; linarith
  rw [diskToHalf_eq u]
  refine (continuous_atInfinity (by fun_prop) ?_).comp
    ((continuous_atInfinity (by fun_prop) ?_).comp
      (SphereTopology.continuous_invert.comp (continuous_atInfinity (by fun_prop) ?_)))
  · exact (Homeomorph.addRight (star u)).isClosedEmbedding.tendsto_cocompact
  · exact (Homeomorph.mulLeft₀ _ hne).isClosedEmbedding.tendsto_cocompact
  · exact (Homeomorph.subLeft (1 : ℂ)).isClosedEmbedding.tendsto_cocompact

theorem map_facts' {K : Set Sph} (hK : IsCompact K) {c : Curve} {f : SphereMap} (hc : c.trace ⊆ K)
    (hf : ContinuousOn f K) : (c.map f).start = f c.start ∧ (c.map f).finish = f c.finish ∧
      (c.map f).trace = f '' c.trace := by
  rw [N17_2Chart.map_eq hK hc hf]
  refine ⟨?_, ?_, ?_⟩
  · rw [N4_3Rep.start_ofRaw, N17_2Chart.comp_apply, ← N17_2Chart.run_coe]
    rfl
  · rw [N4_3Rep.finish_ofRaw, N17_2Chart.comp_apply, ← N17_2Chart.run_coe]
    rfl
  · rw [N19_2.trace_ofRaw, N19_2.trace_eq_range]
    ext p
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨c.rep u, ⟨u, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
      exact ⟨u, rfl⟩

theorem simple_map' {K : Set Sph} (hK : IsCompact K) {c : Curve} {f : SphereMap} (hs : c.Simple)
    (hc : c.trace ⊆ K) (hf : ContinuousOn f K) (hi : InjOn f K) : (c.map f).Simple := by
  rw [N17_2Chart.map_eq hK hc hf]
  refine N4_5B.simple_ofRaw fun u v huv => ?_
  rw [N17_2Chart.comp_apply, N17_2Chart.comp_apply] at huv
  have h := hi (hc (N17_2Chart.rep_mem_trace c u)) (hc (N17_2Chart.rep_mem_trace c v)) huv
  rw [← N17_2Chart.run_coe, ← N17_2Chart.run_coe] at h
  exact Subtype.ext (hs u.2 v.2 h)

end IGBlueprint.Lib.N59_2Fin
