import MoT.S04B3AB

/-!
# 4.B3a, part E: the zero set is regenerative

`isRegen`: all hypotheses of Lemma 2.1 for the zero set, observed with `X`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open InteractingSLE InteractingSLE.Bessel
open scoped NNReal ENNReal

namespace MoT.S04B3A

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ} {a : ℝ} {B X : ℝ≥0 → Ω → ℝ}

omit mΩ in
theorem next_path {x : ℝ≥0 → ℝ} (hx : Continuous x) (hu : ¬ BddAbove {t | x t = 0}) : Lev.next {t | x t = 0} = nx (Lev.toC x) := by
  rw [← Z_toC hx] at hu ⊢
  exact funext fun t => next_eq hu t

/-- The pair of Lemma 2.1 as a Borel function of the path. -/
def pr (f : C(ℝ≥0, ℝ)) : (ℝ≥0 → ℝ≥0) × (ℝ≥0 → ℝ) := (nx f, fun t => f t)

theorem measurable_pr : Measurable pr := measurable_nx.prodMk (measurable_pi_iff.2 S08I.measurable_eval')

theorem isRegen (h : Bes 𝓕 a B X P) : Lev.IsRegen 𝓕 (fun ω => {t | X t ω = 0}) X P where
  null := h.null
  closed := h.aeC.mono fun ω hc => isClosed_eq hc continuous_const
  zero_mem := h.start
  unbdd := h.unb
  dilation c hc := by
    have hk : c⁻¹ ≠ 0 := inv_ne_zero hc.ne'
    have hs : (√((c⁻¹ : ℝ≥0) : ℝ))⁻¹ ≠ 0 := (inv_pos.2 (Real.sqrt_pos.2 (NNReal.coe_pos.2 (inv_pos.2 hc)))).ne'
    have e := (h.scale hk).comp measurable_nx
    refine ((IdentDistrib.of_ae_eq e.aemeasurable_fst ?_).symm.trans e).trans (IdentDistrib.of_ae_eq e.aemeasurable_snd ?_)
    · filter_upwards [h.aeC, h.unb] with ω h1 h2
      have hset : (fun t => c * t) '' {t | X t ω = 0} = {t | (√((c⁻¹ : ℝ≥0) : ℝ))⁻¹ * X (c⁻¹ * t) ω = 0} := by
        ext t
        simp only [mem_image, mem_ofPred_eq, mul_eq_zero, hs, false_or]
        exact ⟨fun ⟨s, hs, e⟩ => by rw [← e, inv_mul_cancel_left₀ hc.ne']; exact hs, fun h => ⟨_, h, mul_inv_cancel_left₀ hc.ne' t⟩⟩
      rw [hset]
      refine (next_path (x := fun t => (√((c⁻¹ : ℝ≥0) : ℝ))⁻¹ * X (c⁻¹ * t) ω)
        (continuous_const.mul (h1.comp (continuous_const.mul continuous_id))) ?_).symm
      rw [← hset]
      refine not_bddAbove_iff.2 fun x => ?_
      obtain ⟨y, hy, hxy⟩ := not_bddAbove_iff.1 h2 (c⁻¹ * x)
      exact ⟨c * y, ⟨y, hy, rfl⟩, (inv_mul_lt_iff₀ hc).1 hxy⟩
    · filter_upwards [h.aeC, h.unb] with ω h1 h2
      exact (next_path h1 h2).symm
  observed s t hst := ⟨Zev X hst, measurableSet_Zev h.adapted hst, by
    filter_upwards [h.aeC] with ω h1
    refine propext (Iff.trans ?_ (zero_iff h1 hst))
    exact ⟨fun ⟨u, hu, hs⟩ => ⟨u, hs, hu⟩, fun ⟨u, hs, hu⟩ => ⟨u, hu, hs⟩⟩⟩
  adapted := h.adapted
  cadlag := h.aeC.mono fun ω hc => Continuous.isCadlag hc
  zero := h.start
  restart S hS h0 := by
    obtain ⟨r1, r2⟩ := h.restart hS h0
    have e : ∀ᵐ ω ∂P, pr (Lev.toC fun t => X (S ω + t) ω) =
        (Lev.next (Lev.shiftSet {t | X t ω = 0} (S ω)), fun t => X (S ω + t) ω - X (S ω) ω) := by
      filter_upwards [h.aeC, h.unb, h0] with ω h1 h2 h3
      have hc : Continuous fun t => X (S ω + t) ω := h1.comp (continuous_const.add continuous_id)
      refine Prod.ext (next_path hc (unbdd_shift h2 (S ω))).symm (funext fun t => ?_)
      show Lev.toC _ t = X (S ω + t) ω - X (S ω) ω
      rw [toC_apply hc, show X (S ω) ω = 0 from h3, sub_zero]
    have e' : ∀ᵐ ω ∂P, pr (Lev.toC (X · ω)) = (Lev.next {t | X t ω = 0}, Lev.path X ω) := by
      filter_upwards [h.aeC, h.unb] with ω h1 h2
      exact Prod.ext (next_path h1 h2).symm (funext fun t => toC_apply h1 t)
    have i := r1.comp measurable_pr
    refine ⟨((IdentDistrib.of_ae_eq i.aemeasurable_fst e).symm.trans i).trans (IdentDistrib.of_ae_eq i.aemeasurable_snd e'), fun G hG A hA => ?_⟩
    have c1 : P {ω | (Lev.next (Lev.shiftSet {t | X t ω = 0} (S ω)), fun t => X (S ω + t) ω - X (S ω) ω) ∈ A} =
        P {ω | (Lev.toC fun t => X (S ω + t) ω) ∈ pr ⁻¹' A} := measure_congr <| by
      filter_upwards [e] with ω he
      exact propext (by show _ ∈ A ↔ pr _ ∈ A; rw [he])
    have c2 : P (G ∩ {ω | (Lev.next (Lev.shiftSet {t | X t ω = 0} (S ω)), fun t => X (S ω + t) ω - X (S ω) ω) ∈ A}) =
        P (G ∩ {ω | (Lev.toC fun t => X (S ω + t) ω) ∈ pr ⁻¹' A}) := measure_congr <| by
      filter_upwards [e] with ω he
      exact propext (by show (ω ∈ G ∧ _ ∈ A) ↔ (ω ∈ G ∧ pr _ ∈ A); rw [he])
    rw [c1, c2]
    exact r2 G hG _ (measurable_pr hA)

end MoT.S04B3A
