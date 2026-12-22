import IGBlueprint.Lib.N28_2P2Geo
import IGBlueprint.Lib.N28_2P7Real

/-!
# Node 28.2, piece P9c: the two lines of a gate with a small gap on the real line

`ae_away`: a flow line does not visit real points at which the weight is at least `κ/2 - 2`. `ae_between`: for a height
gap in `(-πχ, 0]` the two lines of `gateOf k 0 e.sign α β` touch the real line only strictly between the two roots.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal
open IGBlueprint IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N28_2FinPer IGBlueprint.Lib.N28_2P7
open IGBlueprint.Lib.N27_4Fin IGBlueprint.Lib.N28_2P2
open InteractingSLE

namespace IGBlueprint.Lib.N28_2P9Low

/-- **No visit to the real points of large weight.** -/
theorem ae_away {k : ℝ} (hk : flowing k) {b : Steps} (hb : b.valid) {x θ : ℝ} [IsProbabilityMeasure b.law]
    {Γ : HField → ℝ≥0 → ℂ} {ζ : HField → ℝ≥0∞} (hF : IsFlowLine k b.value b.changes x θ b.law id Γ ζ) :
    ∀ᵐ h ∂b.law, ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ ζ h → ∀ u : ℝ, u ∉ b.changes → u ≠ x →
      (u < x → b.value u + θ * chi k ≤ -lam k + π * chi k) →
      (x < u → lam k - π * chi k ≤ b.value u + θ * chi k) → Γ h t ≠ u := by
  filter_upwards [Supp8.GB7aFlowStatement.ae_forall Supp8.gb7aFlowStatement hk.1 hk.2 hb (gff_law hb) hF]
    with h h1 t ht u hu hux hl hr
  rcases lt_or_gt_of_ne hux with h2 | h2
  · refine (h1 t ht u hu).2 h2 ?_
    rw [Sec4.le_cumWeightLeft_iff hk.1]
    have h3 : b.value u + θ * QuantumZipper.chiC k ≤ -sleLambda k + π * QuantumZipper.chiC k := hl h2
    linarith
  · refine (h1 t ht u hu).1 h2 ?_
    rw [Sec4.le_cumWeightRight_iff hk.1]
    have h3 : sleLambda k - π * QuantumZipper.chiC k ≤ b.value u + θ * QuantumZipper.chiC k := hr h2
    linarith

/-- The points of one line at positive available times are between the two roots, if they are real. -/
theorem ae_btw {k : ℝ} (hk : flowing k) {b : Steps} (hb : b.valid) {x θ : ℝ} [IsProbabilityMeasure b.law]
    {Γ : HField → ℝ≥0 → ℂ} {ζ : HField → ℝ≥0∞} (hw : (b.word k x θ).ready)
    (hF : IsFlowLine k b.value b.changes x θ b.law id Γ ζ) {e : Side} {xa xb : ℝ} (hxa : xa ∈ b.changes)
    (hxb : xb ∈ b.changes) (hv : ∀ u, u ≠ xa → u ≠ xb →
      ¬(0 < e.sign * (u - xa) ∧ 0 < e.sign * (xb - u)) → (u < x → b.value u + θ * chi k ≤ -lam k + π * chi k) ∧
      (x < u → lam k - π * chi k ≤ b.value u + θ * chi k)) :
    ∀ᵐ h ∂b.law, ∀ t : ℝ≥0, 0 < t → (t : ℝ≥0∞) < ζ h → Btw e xa xb (Γ h t) := by
  filter_upwards [ae_away hk hb hF, RLC.jumpVisitStatement k hk.1 hk.2 _ _ hb _ _ _ _ (gff_law hb) _ _ hF,
    ae_path hk hb hw hF] with h h1 h3 ⟨ρ, h4⟩ t h0 ht
  refine ⟨h4.up t ht.le, fun him => ?_⟩
  set u := (Γ h t).re with hu
  have hΔ : Γ h t = u := Complex.ext rfl (by simpa using him)
  have hy : u ≠ x := by
    intro hc
    have h6 := h4.good.1 (show ((t : ℝ≥0) : ℝ≥0∞) ≤ ζ h from ht.le) (show ((0 : ℝ≥0) : ℝ≥0∞) ≤ ζ h by simp)
      (by rw [hΔ, h4.start, hc])
    exact h0.ne' h6
  have hn : u ∉ b.changes := fun hc => h3 t h0 ht u hc hy hΔ
  by_contra hc
  obtain ⟨h5, h6⟩ := hv u (fun h => hn (h ▸ hxa)) (fun h => hn (h ▸ hxb)) hc
  exact h1 t ht.le u hn hy h5 h6 hΔ

/-- The data of the gate outside the segment between the roots. -/
theorem value_far (k α β : ℝ) (e : Side) {u : ℝ} (hu0 : u ≠ 0) (hu1 : u ≠ e.sign)
    (hn : ¬(0 < e.sign * (u - 0) ∧ 0 < e.sign * (e.sign - u))) :
    (1 < e.sign * u ∧ (gateOf k 0 e.sign α β).steps.value u = e.sign * lam k - β * chi k) ∨
      (e.sign * u < 0 ∧ (gateOf k 0 e.sign α β).steps.value u = -(e.sign * lam k) - α * chi k) := by
  have g1 : 0 < (u - (0 + e.sign) / 2) * (e.sign - 0) → (gateOf k 0 e.sign α β).steps.value u =
      (if u < e.sign then -lam k else lam k) - β * chi k := fun h => ite_eq_left h
  have g2 : ¬ 0 < (u - (0 + e.sign) / 2) * (e.sign - 0) → (gateOf k 0 e.sign α β).steps.value u =
      (if u < 0 then -lam k else lam k) - α * chi k := fun h => ite_eq_right h
  cases e
  · rw [show Side.left.sign = -1 from rfl] at *
    rcases lt_or_ge u (-1) with h3 | h3
    · refine Or.inl ⟨by linarith, ?_⟩
      rw [g1 (by linarith), ite_eq_left h3]; ring
    · have h5 : 0 < u := by
        by_contra! h6
        exact hn ⟨by linarith [lt_of_le_of_ne h6 hu0], by linarith [lt_of_le_of_ne h3 (Ne.symm hu1)]⟩
      refine Or.inr ⟨by linarith, ?_⟩
      rw [g2 (by linarith), ite_eq_right h5.not_gt]; ring
  · rw [show Side.right.sign = 1 from rfl] at *
    rcases lt_or_ge 1 u with h3 | h3
    · refine Or.inl ⟨by linarith, ?_⟩
      rw [g1 (by linarith), ite_eq_right h3.not_gt]; ring
    · have h5 : u < 0 := by
        by_contra! h6
        exact hn ⟨by linarith [lt_of_le_of_ne h6 (Ne.symm hu0)], by linarith [lt_of_le_of_ne h3 hu1]⟩
      refine Or.inr ⟨by linarith, ?_⟩
      rw [g2 (by linarith), ite_eq_left h5]; ring

/-- **The two lines touch the real line only between the roots.** -/
theorem ae_between {k : ℝ} (hk : flowing k) {α β : ℝ} {e : Side}
    (h1 : -(π * chi k) < e.sign * (gateOf k 0 e.sign α β).height k)
    (h2 : e.sign * (gateOf k 0 e.sign α β).height k ≤ 0)
    {Γ Δ : HField → ℝ≥0 → ℂ} {ζ ξ : HField → ℝ≥0∞} [IsProbabilityMeasure (gateOf k 0 e.sign α β).steps.law]
    (hF : IsFlowLine k (gateOf k 0 e.sign α β).steps.value (gateOf k 0 e.sign α β).steps.changes 0 α
      (gateOf k 0 e.sign α β).steps.law id Γ ζ)
    (hG : IsFlowLine k (gateOf k 0 e.sign α β).steps.value (gateOf k 0 e.sign α β).steps.changes e.sign β
      (gateOf k 0 e.sign α β).steps.law id Δ ξ) :
    ∀ᵐ h ∂(gateOf k 0 e.sign α β).steps.law,
      (∀ t : ℝ≥0, 0 < t → (t : ℝ≥0∞) < ζ h → Btw e 0 e.sign (Γ h t)) ∧
      ∀ t : ℝ≥0, 0 < t → (t : ℝ≥0∞) < ξ h → Btw e 0 e.sign (Δ h t) := by
  have hs : (0 : ℝ) ≠ e.sign := (side_ne e).symm
  obtain ⟨hv, -, hfa, hfb⟩ := gateOf_valid (k := k) (α := α) (β := β) hs
  have hχ : 0 < chi k := Sec4.chiC_pos hk.1 hk.2
  have hp : 0 < π * chi k := mul_pos Real.pi_pos hχ
  have m0 : (0 : ℝ) ∈ (gateOf k 0 e.sign α β).steps.changes := by simp [gateOf]
  have m1 : e.sign ∈ (gateOf k 0 e.sign α β).steps.changes := by simp [gateOf]
  have hh : (gateOf k 0 e.sign α β).height k = (α - β) * chi k := rfl
  rw [hh] at h1 h2
  have a1 := ae_btw (x := 0) (θ := α) hk hv (ready_of_free hk.1 hv hfa) hF (e := e) m0 m1 ?_
  · have a2 := ae_btw (x := e.sign) (θ := β) hk hv (ready_of_free hk.1 hv hfb) hG (e := e) m0 m1 ?_
    · filter_upwards [a1, a2] with h b1 b2 using ⟨b1, b2⟩
    · intro u hu0 hu1 hn
      rcases value_far k α β e hu0 hu1 hn with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rw [h4] <;> cases e <;>
        simp only [show Side.left.sign = -1 from rfl, show Side.right.sign = 1 from rfl] at h1 h2 h3 ⊢ <;>
        exact ⟨fun _ => by linarith, fun _ => by linarith⟩
  · intro u hu0 hu1 hn
    rcases value_far k α β e hu0 hu1 hn with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rw [h4] <;> cases e <;>
      simp only [show Side.left.sign = -1 from rfl, show Side.right.sign = 1 from rfl] at h1 h2 h3 ⊢ <;>
      exact ⟨fun _ => by linarith, fun _ => by linarith⟩

end IGBlueprint.Lib.N28_2P9Low
