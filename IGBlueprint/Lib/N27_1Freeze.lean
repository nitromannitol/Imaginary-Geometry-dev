import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! Node 27.1 (board draft, igc-c2): the freezing step of the per-cap estimate (L1′_H0).

For independent `X` (the zero-boundary field inside cap `m`) and `W` (everything outside: the
harmonic part, the finitely many energy coordinates, the receiver data), assume a lower bound `c`
on the `X`-probability of every section `{x | (x, w) ∈ E}` with `w ∈ B`. Then the joint event has
probability at least `c` times `P(W ∈ B)`. In the application:
- the independence is `InteractingSLE.GFF.indepFun_zbExt_sub` (domain Markov) in the fibre of the
  receiver;
- the section bound is Part A positivity, moved to cap `m` by the local kernel and the TV cost
  of the harmonic shift (`N25_2.tv_shift_zb`). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace IGBlueprint.Lib.N27_1

/-- **Freezing identity.** For independent `X` and `W`, the joint event is the integral over
`W ∈ B` of the `X`-probability of the section. -/
theorem measure_eq_setLIntegral_section {Ω α β : Type} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → α} {W : Ω → β}
    (hX : AEMeasurable X P) (hW : AEMeasurable W P) (hind : IndepFun X W P)
    {E : Set (α × β)} (hE : MeasurableSet E) {B : Set β} (hB : MeasurableSet B) :
    P (W ⁻¹' B ∩ {ω | (X ω, W ω) ∈ E}) = ∫⁻ w in B, (P.map X) {x | (x, w) ∈ E} ∂(P.map W) := by
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map hX hW).1 hind
  have hEB : MeasurableSet (E ∩ (univ ×ˢ B)) := hE.inter (MeasurableSet.univ.prod hB)
  have h1 : P (W ⁻¹' B ∩ {ω | (X ω, W ω) ∈ E}) =
      (P.map fun ω => (X ω, W ω)) (E ∩ (univ ×ˢ B)) := by
    rw [Measure.map_apply_of_aemeasurable (hX.prodMk hW) hEB]
    congr 1
    ext ω
    simp only [mem_inter_iff, mem_preimage, mem_setOf_eq, mem_prod, mem_univ, true_and]
    tauto
  have hsec : ∀ w, (P.map X) ((fun x => (x, w)) ⁻¹' (E ∩ (univ ×ˢ B))) =
      B.indicator (fun w => (P.map X) {x | (x, w) ∈ E}) w := by
    intro w
    by_cases hw : w ∈ B
    · rw [indicator_of_mem hw]
      congr 1
      ext x
      simp only [mem_preimage, mem_inter_iff, mem_prod, mem_univ, true_and, mem_setOf_eq,
        and_iff_left hw, and_true]
    · rw [indicator_of_notMem hw]
      convert (measure_empty : (P.map X) (∅ : Set α) = 0)
      ext x
      simp only [mem_preimage, mem_inter_iff, mem_prod, mem_univ, true_and, mem_empty_iff_false,
        iff_false, not_and]
      exact fun _ => hw
  rw [h1, hmap, Measure.prod_apply_symm hEB]
  simp_rw [hsec]
  exact lintegral_indicator hB _

/-- Uniform form of the freezing step: a section bound `c` on `W ∈ B` gives `c · P(W ∈ B)`. -/
theorem mul_le_measure_of_indepFun {Ω α β : Type} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → α} {W : Ω → β}
    (hX : AEMeasurable X P) (hW : AEMeasurable W P) (hind : IndepFun X W P)
    {E : Set (α × β)} (hE : MeasurableSet E) {B : Set β} (hB : MeasurableSet B) {c : ℝ≥0∞}
    (hc : ∀ w ∈ B, c ≤ (P.map X) {x | (x, w) ∈ E}) :
    c * P (W ⁻¹' B) ≤ P (W ⁻¹' B ∩ {ω | (X ω, W ω) ∈ E}) := by
  rw [measure_eq_setLIntegral_section hX hW hind hE hB,
    ← Measure.map_apply_of_aemeasurable hW hB, ← setLIntegral_const]
  exact setLIntegral_mono' hB hc

/-- **Fatou step of (L1′_H0).** The per-cap estimate holds fibrewise (for each receiver `r`) only
for `m ≥ m(r)`. Integrated over the receivers it still holds eventually, with constant halved. -/
theorem eventually_half_le_lintegral {R : Type} [MeasurableSpace R] {ν : Measure R}
    {f : ℕ → R → ℝ≥0∞} (hf : ∀ m, Measurable (f m)) {g : R → ℝ≥0∞} (hg : Measurable g)
    {c : ℝ≥0∞} (hfin : c * ∫⁻ r, g r ∂ν ≠ ∞) (h : ∀ᵐ r ∂ν, ∀ᶠ m in atTop, c * g r ≤ f m r) :
    ∀ᶠ m in atTop, c * (∫⁻ r, g r ∂ν) / 2 ≤ ∫⁻ r, f m r ∂ν := by
  by_cases h0 : c * ∫⁻ r, g r ∂ν = 0
  · rw [h0, ENNReal.zero_div]
    exact Eventually.of_forall fun _ => zero_le
  have hlim : c * ∫⁻ r, g r ∂ν ≤ liminf (fun m => ∫⁻ r, f m r ∂ν) atTop :=
    calc c * ∫⁻ r, g r ∂ν = ∫⁻ r, c * g r ∂ν := (lintegral_const_mul c hg).symm
      _ ≤ ∫⁻ r, liminf (fun m => f m r) atTop ∂ν :=
          lintegral_mono_ae (h.mono fun r hr => le_liminf_of_le (by isBoundedDefault) hr)
      _ ≤ liminf (fun m => ∫⁻ r, f m r ∂ν) atTop := lintegral_liminf_le hf
  have hlt : c * (∫⁻ r, g r ∂ν) / 2 < liminf (fun m => ∫⁻ r, f m r ∂ν) atTop :=
    (ENNReal.half_lt_self h0 hfin).trans_le hlim
  exact (eventually_lt_of_lt_liminf hlt).mono fun m hm => hm.le

/-- **Per-cap estimate, abstract form.** Cap fields `X m`, eventually independent of the outside
data `W` (late caps miss the supports of the finite coordinates). If for
every outside configuration `w ∈ B` the section success probability is eventually at least `c`
(the threshold may depend on `w`, as the TV cost of the harmonic shift does), then eventually
`P(W ∈ B, success_m) ≥ (c/2) P(W ∈ B)`. -/
theorem eventually_half_mul_le_measure {Ω α β : Type} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → α} {W : Ω → β}
    (hX : ∀ᶠ m in atTop, AEMeasurable (X m) P) (hW : AEMeasurable W P)
    (hind : ∀ᶠ m in atTop, IndepFun (X m) W P)
    {E : ℕ → Set (α × β)} (hE : ∀ m, MeasurableSet (E m)) {B : Set β} (hB : MeasurableSet B)
    {c : ℝ≥0∞} (hct : c ≠ ∞)
    (hc : ∀ w ∈ B, ∀ᶠ m in atTop, c ≤ (P.map (X m)) {x | (x, w) ∈ E m}) :
    ∀ᶠ m in atTop, c * P (W ⁻¹' B) / 2 ≤ P (W ⁻¹' B ∩ {ω | (X m ω, W ω) ∈ E m}) := by
  have hone : ∫⁻ _, (1 : ℝ≥0∞) ∂((P.map W).restrict B) = P (W ⁻¹' B) := by
    rw [lintegral_one, Measure.restrict_apply_univ, Measure.map_apply_of_aemeasurable hW hB]
  have hfin : c * ∫⁻ _, (1 : ℝ≥0∞) ∂((P.map W).restrict B) ≠ ∞ := by
    rw [hone]
    exact ENNReal.mul_ne_top hct (measure_ne_top P _)
  have hae : ∀ᵐ w ∂((P.map W).restrict B), ∀ᶠ m in atTop,
      c * (1 : ℝ≥0∞) ≤ (P.map (X m)) {x | (x, w) ∈ E m} :=
    (ae_restrict_iff' hB).2 (Eventually.of_forall fun w hw =>
      (hc w hw).mono fun m hm => by rwa [mul_one])
  have h := eventually_half_le_lintegral (ν := (P.map W).restrict B)
    (f := fun m w => (P.map (X m)) {x | (x, w) ∈ E m})
    (fun m => measurable_measure_prodMk_right (hE m)) measurable_const hfin hae
  filter_upwards [h, hX, hind] with m hm hXm hindm
  rw [hone] at hm
  rw [measure_eq_setLIntegral_section hXm hW hindm (hE m) hB]
  exact hm

/-- **H0 resolution.** The set where a sequence of measurable section probabilities is eventually at
least `c` is measurable. Choosing `H0 := {r | ∀ᶠ m, c ≤ q m r}` (with `q m r` the unconditioned cap
success probability at receiver `r`) makes (L1′_H0) hold on `H0` by construction. The remaining
requirement, that receivers with the trial geometry lie in `H0`, is then a pointwise implication (the
cap bound), so no measurability of the geometric conditions (analytic sets) is needed. -/
theorem measurableSet_eventually_le {R : Type} [MeasurableSpace R] {q : ℕ → R → ℝ≥0∞}
    (hq : ∀ m, Measurable (q m)) (c : ℝ≥0∞) : MeasurableSet {r | ∀ᶠ m in atTop, c ≤ q m r} := by
  have e : {r | ∀ᶠ m in atTop, c ≤ q m r} = ⋃ N : ℕ, ⋂ m : ℕ, ⋂ (_ : N ≤ m), {r | c ≤ q m r} := by
    ext r
    simp only [mem_setOf_eq, mem_iUnion, mem_iInter, Filter.eventually_atTop, ge_iff_le]
  rw [e]
  exact MeasurableSet.iUnion fun N => MeasurableSet.iInter fun m => MeasurableSet.iInter fun _ =>
    measurableSet_le measurable_const (hq m)

/-- The unconditioned section probability `r ↦ (P.map X) {x | (x, r) ∈ E}` is measurable. -/
theorem measurable_sectionProb {Ω α β : Type} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → α} {E : Set (α × β)}
    (hE : MeasurableSet E) : Measurable fun r => (P.map X) {x | (x, r) ∈ E} :=
  measurable_measure_prodMk_right hE

/-- **(L1′_H0) on the H0 of the resolution.** If the section probabilities at the full finite
information `w` agree, from some index on, with the unconditioned ones at the receiver `ρ w` (the
paper's late caps miss the supports of the finite coordinates), then the section bound holds on
`W ⁻¹' (B ∩ ρ ⁻¹' H0)` for every finite-information set `B`, and Freeze gives the event inequality. -/
theorem eventually_half_mul_le_measure_H0 {Ω α β R : Type} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace R] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → α} {W : Ω → β} (hX : ∀ᶠ m in atTop, AEMeasurable (X m) P)
    (hW : AEMeasurable W P) (hind : ∀ᶠ m in atTop, IndepFun (X m) W P)
    {E : ℕ → Set (α × β)} (hE : ∀ m, MeasurableSet (E m)) {ρ : β → R} (hρ : Measurable ρ)
    {q : ℕ → R → ℝ≥0∞} (hq : ∀ m, Measurable (q m))
    (hlate : ∀ w, ∀ᶠ m in atTop, (P.map (X m)) {x | (x, w) ∈ E m} = q m (ρ w))
    {c : ℝ≥0∞} (hct : c ≠ ∞) {B : Set β} (hB : MeasurableSet B) :
    ∀ᶠ m in atTop, c * P (W ⁻¹' (B ∩ ρ ⁻¹' {r | ∀ᶠ m in atTop, c ≤ q m r})) / 2 ≤
      P (W ⁻¹' (B ∩ ρ ⁻¹' {r | ∀ᶠ m in atTop, c ≤ q m r}) ∩ {ω | (X m ω, W ω) ∈ E m}) := by
  have hH : MeasurableSet (ρ ⁻¹' {r | ∀ᶠ m in atTop, c ≤ q m r}) :=
    hρ (measurableSet_eventually_le hq c)
  refine eventually_half_mul_le_measure hX hW hind hE (hB.inter hH) hct fun w hw => ?_
  have hw2 : ∀ᶠ m in atTop, c ≤ q m (ρ w) := hw.2
  filter_upwards [hlate w, hw2] with m h1 h2
  rw [h1]
  exact h2

/-- **`hL` of `EventLower` from the H0 resolution.** Finite information at stage `n` is generated by
`W`, and the receiver is read from it: `Γ0 = ρ ∘ W`. Then every `S ∈ σ(W)` satisfies the (L1′_H0)
event inequality with constant `c / 2` and `H0 = {r | ∀ᶠ m, c ≤ q m r}`. -/
theorem eventually_le_of_H0 {Ω α β R : Type} {m0 : MeasurableSpace Ω} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace R] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → α} {W : Ω → β} (hX : ∀ᶠ m in atTop, AEMeasurable (X m) P)
    (hW : AEMeasurable W P) (hind : ∀ᶠ m in atTop, IndepFun (X m) W P) {E : ℕ → Set (α × β)}
    (hE : ∀ m, MeasurableSet (E m))
    {ρ : β → R} (hρ : Measurable ρ) {Γ0 : Ω → R} (hΓ : ∀ ω, Γ0 ω = ρ (W ω))
    {q : ℕ → R → ℝ≥0∞} (hq : ∀ m, Measurable (q m))
    (hlate : ∀ w, ∀ᶠ m in atTop, (P.map (X m)) {x | (x, w) ∈ E m} = q m (ρ w))
    {c : ℝ≥0∞} (hct : c ≠ ∞) {S : Set Ω}
    (hS : MeasurableSet[MeasurableSpace.comap W inferInstance] S) :
    ∀ᶠ m in atTop, c / 2 * P (S ∩ {ω | Γ0 ω ∈ {r | ∀ᶠ m in atTop, c ≤ q m r}}) ≤
      P (S ∩ {ω | Γ0 ω ∈ {r | ∀ᶠ m in atTop, c ≤ q m r}} ∩ {ω | (X m ω, W ω) ∈ E m}) := by
  obtain ⟨B, hB, rfl⟩ := MeasurableSpace.measurableSet_comap.1 hS
  have e : W ⁻¹' B ∩ {ω | Γ0 ω ∈ {r | ∀ᶠ m in atTop, c ≤ q m r}} =
      W ⁻¹' (B ∩ ρ ⁻¹' {r | ∀ᶠ m in atTop, c ≤ q m r}) := by
    ext ω
    simp only [mem_inter_iff, mem_preimage, mem_setOf_eq, hΓ]
  rw [e]
  filter_upwards [eventually_half_mul_le_measure_H0 hX hW hind hE hρ hq hlate hct hB] with m hm
  calc c / 2 * P (W ⁻¹' (B ∩ ρ ⁻¹' {r | ∀ᶠ m in atTop, c ≤ q m r}))
      = c * P (W ⁻¹' (B ∩ ρ ⁻¹' {r | ∀ᶠ m in atTop, c ≤ q m r})) / 2 := by
        rw [div_eq_mul_inv, div_eq_mul_inv, mul_right_comm]
    _ ≤ _ := hm

end IGBlueprint.Lib.N27_1
