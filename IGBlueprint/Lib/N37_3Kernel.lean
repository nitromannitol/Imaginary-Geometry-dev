import IGBlueprint.Lib.N37_3G1

/-!
# Node 37.3, Core part 2: standard facts for the kernel at record stops

The kernel clause of `RootData.graph` asks that the active field at a record stop have the
conditional law `gffLaw hWin (M a)` given the stopped stage (IG.tex 16975-16990). This file proves
two of the standard facts that the conversion of IG I's Markov property (physical coordinates,
fixed tests) to this form uses.

* `gffLaw_eq_map_add`: `gffLaw hWin m` is the law of the zero-boundary field shifted by `m`.
* `measurable_gffLaw_comp`: the kernel `a ↦ gffLaw hWin (M a)` is measurable (Giry σ-algebra)
  when each `M a` is locally integrable and `a ↦ ∫ M a φ` is measurable for every test `φ`.
* `condExp_comp_of_countable`: a conditional identity proved for every fixed index `t` (for
  instance a fixed test) extends to a random index `Φ` with countably many values whose level sets
  are in the conditioning σ-algebra (a test that depends on the past).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N37_3

open LQGMetric

/-- **The proper field is the shifted zero-boundary field.** -/
theorem gffLaw_eq_map_add {m : ℂ → ℝ} (hm : LocallyIntegrableOn m (points hWin)) :
    gffLaw hWin m = (gffLaw hWin fun _ => 0).map (fun T => T + regular hWin m) := by
  haveI : IsProbabilityMeasure (gffLaw hWin fun _ => (0 : ℝ)) :=
    N25_2.isProbabilityMeasure_gffLaw hWin_adm locallyIntegrableOn_zero
  have hG : GFF (gffLaw hWin fun _ => (0 : ℝ)) (fun T => T + regular hWin m) m := by
    refine (N25_2.gff_iff hm).2 ⟨inferInstance, N25_2.measurable_add_fld _, ?_⟩
    simp only [add_sub_cancel_right]
    exact N25_2.isZeroBoundaryGFF_gffLaw_zero hWin_adm
  exact (map_eq_gffLaw hm hG).symm

/-- **The kernel `a ↦ gffLaw hWin (M a)` is measurable.** -/
theorem measurable_gffLaw_comp {X : Type*} [MeasurableSpace X] {M : X → ℂ → ℝ}
    (hloc : ∀ a, LocallyIntegrableOn (M a) (points hWin))
    (hmeas : ∀ φ : HTest, Measurable fun a => ∫ z, M a z * φ z) :
    Measurable fun a => gffLaw hWin (M a) := by
  set ν := gffLaw hWin fun _ => (0 : ℝ) with hν
  haveI : IsProbabilityMeasure ν :=
    N25_2.isProbabilityMeasure_gffLaw hWin_adm locallyIntegrableOn_zero
  have hr : Measurable fun a => regular hWin (M a) := by
    refine measurable_distOn_iff.2 fun φ => ?_
    have e : (fun a => regular hWin (M a) φ) = fun a => ∫ z, M a z * φ z :=
      funext fun a => N25_2.regular_apply (hloc a) φ
    rw [e]
    exact hmeas φ
  have hjoint : Measurable fun p : X × HField => p.2 + regular hWin (M p.1) := by
    refine measurable_distOn_iff.2 fun φ => ?_
    exact ((measurable_distOn_apply φ).comp measurable_snd).add
      ((measurable_distOn_apply φ).comp (hr.comp measurable_fst))
  have e : (fun a => gffLaw hWin (M a)) = fun a => ν.map (fun T => T + regular hWin (M a)) :=
    funext fun a => gffLaw_eq_map_add (hloc a)
  rw [e]
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  have e2 : (fun a => (ν.map (fun T => T + regular hWin (M a))) s) =
      fun a => ν (Prod.mk a ⁻¹' ((fun p : X × HField => p.2 + regular hWin (M p.1)) ⁻¹' s)) :=
    funext fun a => by
      rw [Measure.map_apply (N25_2.measurable_add_fld _) hs]
      rfl
  rw [e2]
  exact measurable_measure_prodMk_left (hjoint hs)

/-- **From fixed indices to a past-dependent index with countably many values.** If for every
fixed `t`, `E[X t | m] = Y t`, and `Φ` takes countably many values with level sets in `m`, then
`E[X Φ | m] = Y Φ`. -/
theorem condExp_comp_of_countable {Ω T E : Type*} {m mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {X Y : T → Ω → E} {Φ : Ω → T} {S : Set T} (hS : S.Countable) (hΦS : ∀ ω, Φ ω ∈ S)
    (hΦm : ∀ t, MeasurableSet[m] {ω | Φ ω = t}) (hXi : ∀ t, Integrable (X t) P)
    (hFi : Integrable (fun ω => X (Φ ω) ω) P) (hX : ∀ t, P[X t | m] =ᵐ[P] Y t) :
    P[fun ω => X (Φ ω) ω | m] =ᵐ[P] fun ω => Y (Φ ω) ω := by
  have hpiece : ∀ t, ∀ᵐ ω ∂P, Φ ω = t → P[fun ω => X (Φ ω) ω | m] ω = Y t ω := by
    intro t
    have e : {ω | Φ ω = t}.indicator (fun ω => X (Φ ω) ω) = {ω | Φ ω = t}.indicator (X t) := by
      funext ω
      by_cases hω : Φ ω = t
      · simp [Set.indicator_of_mem (show ω ∈ {ω | Φ ω = t} from hω), hω]
      · simp [Set.indicator_of_notMem (show ω ∉ {ω | Φ ω = t} from hω)]
    have h1 := condExp_indicator hFi (hΦm t)
    have h2 := condExp_indicator (hXi t) (hΦm t)
    rw [e] at h1
    filter_upwards [h1, h2, hX t] with ω e1 e2 e3 hω
    have hmem : ω ∈ {ω | Φ ω = t} := hω
    rw [Set.indicator_of_mem hmem] at e1 e2
    rw [← e1, e2, e3]
  haveI : Countable S := hS.to_subtype
  have hall : ∀ᵐ ω ∂P, ∀ t : S, Φ ω = t → P[fun ω => X (Φ ω) ω | m] ω = Y t ω :=
    ae_all_iff.2 fun t => hpiece t
  filter_upwards [hall] with ω hω
  exact hω ⟨Φ ω, hΦS ω⟩ rfl

end IGBlueprint.Lib.N37_3
