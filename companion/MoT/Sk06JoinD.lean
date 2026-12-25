import MoT.S06P8R
import MoT.S06P9

/-!
# The join of Theorem 6.3 from the pieces `S06P8.realization`, `S06P9.initial`, `S06P9.clock`.

The last clause (the chain of the components has the law of the thin wedge) is proved here: the chain is a function on the original space which is, on the product with the auxiliary space,
the chain of the sample; so it is measurable by Fubini.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Sk06

open Anc6

variable {γ : ℝ} {ι : Type} {before : ι → ι → Prop} {mark : ι → Bead γ}

/-- Two lists of the same members are the same chain. -/
theorem lists_same {c c' : RawChain (Bead γ)} (h : Lists before mark c) (h' : Lists before mark c') : Chain.mk c = Chain.mk c' := by
  obtain ⟨e, h1, h2⟩ := h
  obtain ⟨e', h1', h2'⟩ := h'
  refine Quotient.sound ⟨e.trans e'.symm, fun n => ?_, fun n m => ?_⟩
  · rw [h1, h1']; simp
  · rw [h2, h2']; simp

/-- If the members are all entries of the sample then the sample lists them. -/
theorem lists_of_sitsIn {r : RawChain HField} {e : ι → ℕ} (h : SitsIn before mark r e) (hr : range e = {n | (r n).isSome}) :
    Lists before mark (r.map (Bead.of γ)) := by
  have hs : ∀ n, ((r.map (Bead.of γ)) n).isSome ↔ n ∈ range e := fun n => by rw [hr]; simp [RawChain.map]
  have hg : ∀ (n : ℕ) (hn : ((r.map (Bead.of γ)) n).isSome), ((r.map (Bead.of γ)) n).get hn = (lab r n, Bead.of γ (fieldAt r n)) := fun n hn => by
    have hn' : (r n).isSome := by simpa [RawChain.map] using hn
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hn'
    simp [RawChain.map, lab, fieldAt, hx]
  let f : ι ≃ {n // ((r.map (Bead.of γ)) n).isSome} :=
    Equiv.ofBijective (fun i => ⟨e i, (hs _).2 ⟨i, rfl⟩⟩)
      ⟨fun i j hij => h.inj (congrArg Subtype.val hij), fun n => by
        obtain ⟨i, hi⟩ := (hs _).1 n.2
        exact ⟨i, Subtype.ext hi⟩⟩
  have hf : ∀ n, e (f.symm n) = n.1 := fun n => congrArg Subtype.val (f.apply_symm_apply n)
  refine ⟨f.symm, fun n => ?_, fun n m => ?_⟩
  · rw [hg, h.mark_eq, hf]
  · rw [hg, hg, h.order, hf, hf]

/-- The chain of the members, if they can be listed. -/
def chainOf (before : ι → ι → Prop) (mark : ι → Bead γ) : Chain (Bead γ) :=
  if h : ∃ c, Lists before mark c then Chain.mk h.choose else default

theorem chainOf_eq {c : RawChain (Bead γ)} (h : Lists before mark c) : chainOf before mark = Chain.mk c := by
  have hh : ∃ c, Lists before mark c := ⟨c, h⟩
  unfold chainOf; rw [dite_eq_left hh]; exact lists_same hh.choose_spec h

theorem isChainOf_chainOf {c : RawChain (Bead γ)} (h : Lists before mark c) : IsChainOf before mark (chainOf before mark) :=
  ⟨⟨c, h⟩, fun _ h' => chainOf_eq h'⟩

/-- A function on `Ω` which is, on the product with an auxiliary space, a measurable function up to a null set. -/
theorem hasLaw_of_extension {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure X} [IsProbabilityMeasure μ] {C : Ω → Y} {ν : Measure Y} {g : Ω × X → Y} (hg : HasLawOn (P.prod μ) g ν)
    (h : ∀ᵐ p ∂P.prod μ, C p.1 = g p) : HasLawOn P C ν := by
  have h1 : ∀ᵐ p ∂P.prod μ, C p.1 = hg.1.mk g p := by
    filter_upwards [h, hg.1.ae_eq_mk] with p h1 h2; rw [h1, h2]
  have h2 : ∀ᵐ q ∂μ.prod P, C q.2 = hg.1.mk g (q.2, q.1) := Measure.measurePreserving_swap.quasiMeasurePreserving.ae h1
  obtain ⟨x, hx⟩ := (Measure.ae_ae_of_ae_prod h2).exists
  have hC : AEMeasurable C P := ⟨fun ω => hg.1.mk g (ω, x), hg.1.measurable_mk.comp (measurable_id.prodMk measurable_const), hx⟩
  refine ⟨hC, ?_⟩
  have hf : MeasurePreserving Prod.fst (P.prod μ) P := measurePreserving_fst
  have hC' : AEMeasurable C ((P.prod μ).map Prod.fst) := by rwa [hf.map_eq]
  calc P.map C = ((P.prod μ).map Prod.fst).map C := by rw [hf.map_eq]
    _ = (P.prod μ).map (C ∘ Prod.fst) := AEMeasurable.map_map_of_aemeasurable hC' measurable_fst.aemeasurable
    _ = (P.prod μ).map g := Measure.map_congr h
    _ = ν := hg.2

/-- **Theorem 6.3.** -/
theorem theorem_6_3 : ∀ {γ w : ℝ} (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2)
    {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {𝒢 : Filtration ℝ≥0 mΩ} {D : ℝ≥0 → Ω → ℝ} {S : ℕ → Ω → ℝ≥0} {H : ℝ≥0 → Ω → Fld quantumStrip}
    {pos : ℝ≥0 → Ω → ℝ} (E : Exploration γ w P 𝒢 D S H pos),
    ∃ ℓ : Ω → ℝ≥0 → ℝ≥0, (∀ t, AEMeasurable (fun ω => ℓ ω t) P) ∧
      (∀ᵐ ω ∂P, Continuous (ℓ ω) ∧ Monotone (ℓ ω) ∧ ℓ ω (S 0 ω) = 0 ∧
        (∀ g : Gap D S ω, ∀ t ∈ Icc g.1.1 g.1.2, ℓ ω t = ℓ ω g.1.2) ∧
        ∀ m, CountClock D S ω γ w H m (ℓ ω)) ∧
      (∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (q : Ω' → Ω) (r : Ω' → RawChain HField)
        (Λ : Ω' → ℝ≥0∞) (e : ∀ ω', Gap D S (q ω') → ℕ),
        MeasurePreserving q P' P ∧ HasLawOn P' r (thinRaw γ w) ∧
        Indep ((E.stop 0).measurableSpace.comap q) (MeasurableSpace.comap r inferInstance) P' ∧
        ∀ᵐ ω' ∂P', SitsIn Gap.before (Gap.bead γ H) (r ω') (e ω') ∧
          Initial (r ω') (Λ ω') (range (e ω')) ∧
          (∀ j, ∃ Λj : ℝ≥0, Initial (r ω') Λj (e ω' '' {g | g.1.2 ≤ S j (q ω')})) ∧
          (∀ g : Gap D S (q ω'), (ℓ (q ω') g.1.2 : ℝ) = lab (r ω') (e ω' g)) ∧
          (∑' g : Gap D S (q ω'), g.area γ H = ⊤ → range (e ω') = {n | (r ω' n).isSome})) ∧
      ((∀ᵐ ω ∂P, ∑' g : Gap D S ω, g.area γ H = ⊤) →
        ∃ C : Ω → Chain (Bead γ), HasLawOn P C (wedge γ w) ∧
          ∀ᵐ ω ∂P, IsChainOf (Gap.before (D := D) (S := S) (ω := ω)) (Gap.bead γ H) (C ω)) := by
  intro γ w hγ hw hw' Ω mΩ P _ 𝒢 D S H pos E
  obtain ⟨X, mX, μ, r, hr⟩ := MoT.S06P8.realization hγ hw hw' E
  have := hr.prob
  let good : (p : Ω × X) → ℝ≥0∞ → (Gap D S p.1 → ℕ) → Prop := fun p Λ e =>
    SitsIn Gap.before (Gap.bead γ H) (r p) e ∧ Initial (r p) Λ (range e) ∧ (∀ j, ∃ Λj : ℝ≥0, Initial (r p) Λj (e '' {g | g.1.2 ≤ S j p.1})) ∧
      (∑' g : Gap D S p.1, g.area γ H = ⊤ → range e = {n | (r p n).isSome})
  have h1 : ∀ᵐ p ∂P.prod μ, ∃ Λ e, good p Λ e := MoT.S06P9.initial hγ hw hw' E hr
  let Λ : Ω × X → ℝ≥0∞ := fun p => if h : ∃ Λ e, good p Λ e then h.choose else 0
  let e : ∀ p : Ω × X, Gap D S p.1 → ℕ := fun p => if h : ∃ Λ e, good p Λ e then h.choose_spec.choose else fun _ => 0
  have h2 : ∀ᵐ p ∂P.prod μ, good p (Λ p) (e p) := h1.mono fun p h => by
    simp only [Λ, e, dite_eq_left h]; exact h.choose_spec.choose_spec
  obtain ⟨ℓ, hm, hp, hl⟩ := MoT.S06P9.clock hγ hw hw' E hr (e := e) (h2.mono fun p h => ⟨h.1, ⟨_, h.2.1⟩, h.2.2.1⟩)
  refine ⟨ℓ, hm, hp, ⟨Ω × X, inferInstance, P.prod μ, Prod.fst, r, Λ, e, measurePreserving_fst, hr.law, hr.indep, ?_⟩, fun htop => ?_⟩
  · filter_upwards [h2, hl] with p h3 h4
    exact ⟨h3.1, h3.2.1, h3.2.2.1, h4, h3.2.2.2⟩
  · have h3 : ∀ᵐ p ∂P.prod μ, Lists (Gap.before (D := D) (S := S) (ω := p.1)) (Gap.bead γ H) ((r p).map (Bead.of γ)) := by
      filter_upwards [h2, Measure.quasiMeasurePreserving_fst.ae htop] with p h3 h4
      exact lists_of_sitsIn h3.1 (h3.2.2.2 h4)
    refine ⟨fun ω => chainOf (Gap.before (D := D) (S := S) (ω := ω)) (Gap.bead γ H), ?_, ?_⟩
    · have hlaw : HasLawOn (P.prod μ) (fun p => plainBeads γ (r p)) (wedge γ w) := by
        refine ⟨(measurable_plainBeads γ).comp_aemeasurable hr.law.1, ?_⟩
        have hq : ((P.prod μ).map r).map (plainBeads γ) = (P.prod μ).map fun p => plainBeads γ (r p) :=
          AEMeasurable.map_map_of_aemeasurable (measurable_plainBeads γ).aemeasurable hr.law.1
        rw [← hq, hr.law.2]
        unfold wedge rawWedge
        rw [ite_eq_right (not_le.2 hw')]
      exact hasLaw_of_extension hlaw (h3.mono fun p h => chainOf_eq h)
    · filter_upwards [Measure.ae_ae_of_ae_prod h3] with ω h4
      obtain ⟨x, hx⟩ := h4.exists
      exact isChainOf_chainOf hx

end MoT.Sk06
