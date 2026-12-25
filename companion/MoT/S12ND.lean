import MoT.S12NC
import MoT.Anc13Def
import MoT.S15O1C

/-!
# 12.N, part D: all beads of a chain with independent chords

The event is measurable (`meas_Ok`), so that the law `decorate` can be read on the product space, and Fubini applies there.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S12N

open MoT.Anc

variable {k l r : ℝ}

/-- The entries of a chain whose curve is null. -/
def Entry (γ : ℝ) : Set (ℝ × Dec hWin 1) := {x | (x.2.1, x.2.2 0) ∈ Null γ}

theorem meas_Entry (γ : ℝ) : MeasurableSet (Entry γ) := by
  have m1 : Measurable fun x : ℝ × Dec hWin 1 => (x.2.1, x.2.2 0) :=
    (measurable_fst.comp measurable_snd).prodMk ((measurable_pi_apply 0).comp (measurable_snd.comp measurable_snd))
  exact m1 (meas_Null γ)

/-- The chains in which the entry `i`, if there is one, is null. -/
def Ok (γ : ℝ) (i : ℕ) : Set (RawChain (Dec hWin 1)) := {q | ∀ x, q i = some x → x ∈ Entry γ}

theorem meas_Ok (γ : ℝ) (i : ℕ) : MeasurableSet (Ok γ i) :=
  measurable_pi_apply (X := fun _ : ℕ => Option (ℝ × Dec hWin 1)) i (S15O1.measurableSet_all (meas_Entry γ))

/-- One entry, for a fixed chain of fields. -/
theorem one_entry (γ : ℝ) (i : ℕ) (p : RawChain HField) {ν : Measure (ℕ → Fin 1 → Curve)}
    (h2 : ∀ h : HField, ∀ᵐ c ∂ν, (h, c i 0) ∈ Null γ) : ∀ᵐ c ∂ν, attach (p, c) ∈ Ok γ i := by
  cases hpi : p i with
  | none =>
    refine Eventually.of_forall fun c x hx => ?_
    simp [attach, hpi] at hx
  | some q =>
    filter_upwards [h2 q.2] with c hc x hx
    have e : some (q.1, q.2, c i) = some x := by rw [← hx]; simp [attach, hpi]
    rw [← Option.some.inj e]; exact hc

theorem all_curves (γ : ℝ) (hk : flowing k) (hl : -2 < l) (hr : -2 < r) (i : ℕ) (h : HField) :
    ∀ᵐ c ∂Measure.infinitePi fun _ : ℕ => asProb (oneCurve (adjLaw k l r)), (h, c i 0) ∈ Null γ := by
  have := prob_adj hk hl hr
  have hp : IsProbabilityMeasure (oneCurve (adjLaw k l r)) := prob_one
  have h3 : ∀ᵐ c ∂asProb (oneCurve (adjLaw k l r)), (h, c 0) ∈ Null γ := by
    rw [asProb_eq]
    exact S15O1.ae_oneCurve (G := {c | (h, c) ∈ Null γ}) (measurable_prodMk_left (meas_Null γ)) (one_bead γ hk hl hr h)
  exact (measurePreserving_eval_infinitePi (fun _ : ℕ => asProb (oneCurve (adjLaw k l r))) i).quasiMeasurePreserving.ae h3

/-- One entry, for a random chain of fields and independent curves. -/
theorem chain_one (γ : ℝ) (i : ℕ) (ρ : Measure (RawChain HField)) {μ : Measure (Fin 1 → Curve)}
    (h2 : ∀ h : HField, ∀ᵐ c ∂Measure.infinitePi fun _ : ℕ => asProb μ, (h, c i 0) ∈ Null γ) : ∀ᵐ q ∂decorate ρ μ, q ∈ Ok γ i := by
  have hS : MeasurableSet {x : RawChain HField × (ℕ → Fin 1 → Curve) | attach x ∈ Ok γ i} := S15O1.measurable_attach (meas_Ok γ i)
  have h3 : ∀ᵐ x ∂ρ.prod (Measure.infinitePi fun _ : ℕ => asProb μ), attach x ∈ Ok γ i := by
    refine (Measure.ae_prod_iff_ae_ae hS).2 (Eventually.of_forall fun p => ?_)
    exact one_entry γ i p h2
  unfold decorate
  exact (ae_map_iff S15O1.measurable_attach.aemeasurable (meas_Ok γ i)).2 h3

/-- **Clause 2.** All beads of a chain with any law. -/
theorem chain_null (γ : ℝ) (hk : flowing k) (hl : -2 < l) (hr : -2 < r) (ρ : Measure (RawChain HField)) [IsProbabilityMeasure ρ] :
    ∀ᵐ q ∂decorate ρ (oneCurve (adjLaw k l r)), ∀ i l' h c, q i = some (l', h, c) →
      qArea γ h (c 0).finiteTrace = 0 ∧ qLen γ h (c 0).realTrace = 0 := by
  have h1 : ∀ᵐ q ∂decorate ρ (oneCurve (adjLaw k l r)), ∀ i, q ∈ Ok γ i :=
    ae_all_iff.2 fun i => chain_one γ i ρ (all_curves γ hk hl hr i)
  filter_upwards [h1] with q hq i l' h c hx
  have h4 : (l', h, c) ∈ Entry γ := hq i (l', h, c) hx
  exact h4

end MoT.S12N
