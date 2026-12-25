import MoT.S13S2A
import MoT.S13S2C
import MoT.S13FD
import MoT.S13FE
import MoT.S13FG

/-!
# 13.S2, part D: one bead

Let `c` be the ray at `y` and `u` the ray at `x`, on the side `s` of `c`. The pieces of `u` in the listed components on the side `s`, read in their
charts, with the empty places of the list filled by independent chords, are an i.i.d. sequence of chords, independent of `c` (`bead_law`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped ENNReal Classical

namespace MoT.S13S2

open MoT.S13F

variable {γ T x y : ℝ} {s : Side}

/-- The law of the pieces. -/
abbrev subLaw (γ T y x : ℝ) (s : Side) : Measure Curve := adjLaw (γ ^ 2) (subPos s y x - 2) (width s T y - subPos s y x - 2)

theorem prob_adj (hγ : γ ∈ Ioo 0 2) (hx : x ∈ Ioo 0 T) : IsProbabilityMeasure (adjLaw (γ ^ 2) (x - 2) (T - x - 2)) := by
  have := prob_fan hγ T
  rw [← (ray_law hγ hx).2]
  exact (Measure.isProbabilityMeasure_map_iff (measurable_ray hγ hx).aemeasurable).2 inferInstance

/-- Different components, in any charts: independent chords of the law `subLaw`. -/
theorem pieces_iid [IsProbabilityMeasure (fanData γ T).law] (hγ : γ ∈ Ioo 0 2) (hx : x ∈ Ioo 0 T) (hs : Beyond s y x) {c : Curve} {μ : Measure HField}
    (h : FieldGiven γ T y (fun _ : Unit => x) c μ) {J : Type} [Countable J] (q : J → Pocket) (hq : ∀ j, (q j).ofChord c)
    (hqs : ∀ j, (q j).side = s) (hi : Function.Injective (Pocket.dom ∘ q)) :
    HasLawOn μ (fun u j => (q j).branch (ray γ T x u)) (Measure.infinitePi fun _ : J => subLaw γ T y x s) := by
  let i0 : {i : Unit // Beyond s y ((fun _ : Unit => x) i)} := ⟨(), hs⟩
  have h1 := (curves_of_field hγ (fun _ => hx) h s).law_family q hq hqs hi
  have h2 := law_map (measurable_sideRays (y := y) hγ (fun _ : Unit => hx) s) h1
  have hs' : ∀ i : {i : Unit // Beyond s y ((fun _ : Unit => x) i)}, subPos s y x ∈ Ioo 0 (width s T y) := fun i => sub_mem hx hs
  have hν := prob_raysLaw hγ (width s T y) (fun _ : {i : Unit // Beyond s y ((fun _ : Unit => x) i)} => subPos s y x) hs'
  have hev : ∀ _ : J, Measurable fun r : {i : Unit // Beyond s y ((fun _ : Unit => x) i)} → Curve => r i0 := fun _ => measurable_pi_apply i0
  have h3 := law_comp h2 (measurable_pi_iff.2 fun j => (hev j).comp (measurable_pi_apply j))
  have e : (raysLaw γ (width s T y) (fun _ : {i : Unit // Beyond s y ((fun _ : Unit => x) i)} => subPos s y x)).map (fun r => r i0) =
      subLaw γ T y x s := by
    unfold raysLaw
    rw [Measure.map_map (measurable_pi_apply i0) (measurable_pi_iff.2 fun i => measurable_ray hγ (hs' i))]
    exact (ray_law hγ (sub_mem hx hs)).2
  have e2 := Measure.infinitePi_map_pi (fun _ : J => raysLaw γ (width s T y) (fun _ : {i : Unit // Beyond s y ((fun _ : Unit => x) i)} => subPos s y x)) hev
  rw [e] at e2
  rw [← e2]
  exact h3

/-- **One bead.** -/
theorem bead_law (hγ : γ ∈ Ioo 0 2) (hy : y ∈ Ioo 0 T) (hx : x ∈ Ioo 0 T) (hs : Beyond s y x) {q : ℕ → Curve → Pocket}
    (hq : ∀ k, Measurable (q k)) :
    ∃ G : Curve → Curve → (ℕ → Curve) → ℕ → Curve, Measurable (fun p : Curve × Curve × (ℕ → Curve) => G p.1 p.2.1 p.2.2) ∧
      (∀ c u, (∀ p : Pocket, p.ofChord c → p.side = s → p.follows u) → ∀ η k, c ∈ slot s q k → G c u η k = (q k c).branch u) ∧
      ((fanData γ T).law.prod (Measure.infinitePi fun _ : ℕ => subLaw γ T y x s)).map
          (fun p => (ray γ T y p.1, G (ray γ T y p.1) (ray γ T x p.1) p.2)) =
        (adjLaw (γ ^ 2) (y - 2) (T - y - 2)).prod (Measure.infinitePi fun _ : ℕ => subLaw γ T y x s) := by
  have := prob_fan hγ T
  have hpr : IsProbabilityMeasure (subLaw γ T y x s) := prob_adj hγ (sub_mem hx hs)
  choose Φ hΦ hΦe using fun k => branch_reader (hq k) measurable_id
  let G : Curve → Curve → (ℕ → Curve) → ℕ → Curve := fun c u η k => if c ∈ slot s q k then Φ k (c, u) else η k
  have hG : Measurable fun p : Curve × Curve × (ℕ → Curve) => G p.1 p.2.1 p.2.2 := by
    refine measurable_pi_iff.2 fun k => Measurable.ite (measurable_fst (measurableSet_slot hq k)) ?_ ?_
    · exact (hΦ k).comp (measurable_fst.prodMk measurable_snd.fst)
    · exact (measurable_pi_apply k).comp measurable_snd.snd
  have hmx := measurable_ray hγ hx
  have hmy := measurable_ray hγ hy
  refine ⟨G, hG, ?_, ?_⟩
  · intro c u hp η k hk
    show (if c ∈ slot s q k then Φ k (c, u) else η k) = _
    rw [ite_eq_left hk]
    exact hΦe k _ _ hk.1 (hp _ hk.1 hk.2.1)
  · have hb : (fanData γ T).law.map (fun h => (ray γ T y h, h)) = ((fanData γ T).law.map (ray γ T y)) ⊗ₘ base γ T y :=
      (compProd_map_condDistrib hmy.aemeasurable aemeasurable_id).symm
    have : IsMarkovKernel (base γ T y) := by unfold base; infer_instance
    have hΨ : Measurable fun p : Curve × HField × (ℕ → Curve) => G p.1 (ray γ T x p.2.1) p.2.2 :=
      hG.comp (measurable_fst.prodMk ((hmx.comp measurable_snd.fst).prodMk measurable_snd.snd))
    have h1 := law_pad hmy measurable_id hb (ξ := Measure.infinitePi fun _ : ℕ => subLaw γ T y x s) hΨ
      (ν := Measure.infinitePi fun _ : ℕ => subLaw γ T y x s) ?_
    · rw [(ray_law hγ hy).2] at h1
      exact h1
    · filter_upwards [base_given (x := fun _ : Unit => x) hγ hy fun _ => hx] with c hc
      have h2 := pieces_iid hγ hx hs hc (fun k : {k | c ∈ slot s q k} => q k c) (fun k => k.2.1) (fun k => k.2.2.1)
        fun i k h => Subtype.ext (slot_inj i.2 k.2 h)
      have h3 : (base γ T y c).map (fun u (k : {k | c ∈ slot s q k}) => Φ k (c, ray γ T x u)) =
          Measure.infinitePi fun _ : {k | c ∈ slot s q k} => subLaw γ T y x s := by
        rw [← h2.2]
        refine Measure.map_congr ?_
        filter_upwards [hc.pasted] with u hu
        exact funext fun k => hΦe k _ _ k.2.1 ((hu s () hs).2.2.2.1 _ k.2.1 k.2.2.1)
      exact merge_law {k | c ∈ slot s q k} (fun k => (hΦ k).comp (measurable_const.prodMk hmx)) h3

end MoT.S13S2
