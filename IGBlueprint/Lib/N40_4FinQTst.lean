import IGBlueprint.Lib.N27_1FinRdC
import IGBlueprint.Lib.N6_5FinSame

/-!
# Node 40.4: own tests from determined times

`exists_test`: let `c` be a code of the data `X` and `tr t` the cut of a code at the time `t`. A random time `τ` on the event `S` which is
determined by the cut of the random code at `τ` is a Borel function of the code with the property of a stopping time. This function is
`⊤` at the codes which do not agree with such a cut.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N40_4Fin

open IGBlueprint IGBlueprint.Lib

variable {Ω X P : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace X] [MeasurableSpace P] [StandardBorelSpace P]

/-- The first time at which the cut of the code is in `Q`. -/
def hitOf (tr : ℝ≥0 → P → P) (Q : Set (ℝ≥0 × P)) (x : P) : ℝ≥0∞ :=
  if h : ∃ t : ℝ≥0, (t, tr t x) ∈ Q then (h.choose : ℝ≥0∞) else ⊤

/-- The times in `Q` are determined. -/
def Uni (tr : ℝ≥0 → P → P) (Q : Set (ℝ≥0 × P)) : Prop := ∀ x (t t' : ℝ≥0), (t, tr t x) ∈ Q → (t', tr t' x) ∈ Q → t = t'

omit [MeasurableSpace P] [StandardBorelSpace P] in
theorem hitOf_le {tr : ℝ≥0 → P → P} {Q : Set (ℝ≥0 × P)} (hu : Uni tr Q) (x : P) (s : ℝ≥0) :
    hitOf tr Q x ≤ s ↔ ∃ t ≤ s, (t, tr t x) ∈ Q := by
  unfold hitOf
  split_ifs with h
  · rw [ENNReal.coe_le_coe]
    exact ⟨fun h1 => ⟨_, h1, h.choose_spec⟩, fun ⟨t, h1, h2⟩ => (hu x _ _ h.choose_spec h2) ▸ h1⟩
  · exact ⟨fun h1 => absurd h1 (by simp), fun ⟨t, _, h2⟩ => absurd ⟨t, h2⟩ h⟩

omit [MeasurableSpace P] [StandardBorelSpace P] in
theorem hitOf_eq {tr : ℝ≥0 → P → P} {Q : Set (ℝ≥0 × P)} (hu : Uni tr Q) {x : P} {t : ℝ≥0} (h : (t, tr t x) ∈ Q) :
    hitOf tr Q x = t := by
  have h' : ∃ t : ℝ≥0, (t, tr t x) ∈ Q := ⟨t, h⟩
  unfold hitOf
  rw [dite_eq_left h', hu x _ _ h'.choose_spec h]

theorem measurable_hitOf {tr : ℝ≥0 → P → P} {Q : Set (ℝ≥0 × P)} (htr : Measurable (Function.uncurry tr)) (hu : Uni tr Q)
    (hQ : MeasurableSet Q) : Measurable (hitOf tr Q) := by
  have key : ∀ s : ℝ≥0, MeasurableSet {x | hitOf tr Q x ≤ s} := fun s => by
    have hG : MeasurableSet {z : P × ℝ≥0 | z.2 ≤ s ∧ (z.2, tr z.2 z.1) ∈ Q} :=
      (measurableSet_le measurable_snd measurable_const).inter
        ((measurable_snd.prodMk (htr.comp (measurable_snd.prodMk measurable_fst))) hQ)
    have h1 := hG.image_of_measurable_injOn measurable_fst (by
      rintro ⟨x, t⟩ ⟨-, h1⟩ ⟨x', t'⟩ ⟨-, h2⟩ he
      obtain rfl : x = x' := he
      exact Prod.ext rfl (hu x _ _ h1 h2))
    convert h1 using 1
    ext x
    rw [mem_ofPred_eq, hitOf_le hu]
    exact ⟨fun ⟨t, h2, h3⟩ => ⟨(x, t), ⟨h2, h3⟩, rfl⟩, fun ⟨⟨_, t⟩, ⟨h2, h3⟩, h4⟩ => by cases h4; exact ⟨t, h2, h3⟩⟩
  refine measurable_of_Iic fun a => ?_
  rcases eq_or_ne a ⊤ with rfl | ha
  · rw [Iic_top]; exact MeasurableSet.univ
  · rw [← ENNReal.coe_toNNReal ha]
    exact key a.toNNReal

/-- **A determined time is a test.** -/
theorem exists_test {μ : Measure Ω} [IsFiniteMeasure μ] {c : X → P} (hc : Measurable c) {tr : ℝ≥0 → P → P}
    (htr : Measurable (Function.uncurry tr)) (ht2 : ∀ s t x, s ≤ t → tr s (tr t x) = tr s x) {f : Ω → P} {τ : Ω → ℝ≥0} {S : Set Ω}
    (hf : AEMeasurable f (μ.restrict S)) (hτ : AEMeasurable τ (μ.restrict S)) (hS : NullMeasurableSet S μ) {q : Ω → Prop} (hq : ∀ᵐ ω ∂μ, q ω)
    (hdet : ∀ ω ω', ω ∈ S → ω' ∈ S → q ω → q ω' → tr (τ ω) (f ω) = tr (τ ω) (f ω') → τ ω = τ ω') :
    ∃ T : X → ℝ≥0∞, Measurable T ∧ (∀ x y (t : ℝ≥0), tr t (c x) = tr t (c y) → (T x ≤ t ↔ T y ≤ t)) ∧
      ∀ᵐ ω ∂μ, ∀ x, c x = f ω → (ω ∈ S → T x = τ ω) ∧
        ((∀ ω' ∈ S, q ω' → tr (τ ω') (f ω') ≠ tr (τ ω') (f ω)) → T x = ⊤) := by
  set g : Ω → ℝ≥0 × P := fun ω => (τ ω, tr (τ ω) (f ω)) with hg
  have hgm : AEMeasurable g (μ.restrict S) := hτ.prodMk (htr.comp_aemeasurable (hτ.prodMk hf))
  set ν := μ.restrict S with hν
  -- a Borel set of good points
  have h1 : ∀ᵐ ω ∂ν, ω ∈ S ∧ q ω ∧ g ω = hgm.mk g ω :=
    (ae_restrict_mem₀ hS).and ((ae_restrict_of_ae hq).and hgm.ae_eq_mk)
  set N : Set Ω := (toMeasurable ν {ω | ¬ (ω ∈ S ∧ q ω ∧ g ω = hgm.mk g ω)})ᶜ with hNd
  have hNm : MeasurableSet N := (measurableSet_toMeasurable _ _).compl
  have hN0 : ν Nᶜ = 0 := by rw [hNd, compl_compl, measure_toMeasurable]; exact ae_iff.1 h1
  have hN : ∀ ω ∈ N, ω ∈ S ∧ q ω ∧ g ω = hgm.mk g ω := fun ω hω => by
    by_contra h; exact hω (subset_toMeasurable _ _ h)
  let _ := upgradeStandardBorel P
  set A : Set (ℝ≥0 × P) := hgm.mk g '' N with hA
  have hAa : AnalyticSet A := hNm.analyticSet_image hgm.measurable_mk
  obtain ⟨Q, hQA, hQ, hQe⟩ :=
    (QuantumZipper.Thm18Asm.G4Core.analyticSet_nullMeasurableSet hAa (ν.map (hgm.mk g))).exists_measurable_subset_ae_eq
  have hQN : ∀ z ∈ Q, ∃ ω ∈ N, ω ∈ S ∧ q ω ∧ (τ ω, tr (τ ω) (f ω)) = z := fun z hz => by
    obtain ⟨ω, h2, rfl⟩ := hQA hz
    exact ⟨ω, h2, (hN ω h2).1, (hN ω h2).2.1, (hN ω h2).2.2⟩
  have hu : Uni tr Q := by
    have key : ∀ x (t t' : ℝ≥0), t ≤ t' → (t, tr t x) ∈ Q → (t', tr t' x) ∈ Q → t = t' := fun x t t' hle h2 h3 => by
      obtain ⟨ω, -, a1, a2, a3⟩ := hQN _ h2
      obtain ⟨ω', -, b1, b2, b3⟩ := hQN _ h3
      have c1 : τ ω = t := congrArg Prod.fst a3
      have c2 : τ ω' = t' := congrArg Prod.fst b3
      have c3 : tr (τ ω) (f ω) = tr t x := congrArg Prod.snd a3
      have c4 : tr (τ ω') (f ω') = tr t' x := congrArg Prod.snd b3
      rw [← c1, ← c2]
      refine hdet ω ω' a1 b1 a2 b2 ?_
      rw [c3, c1, ← ht2 t t' (f ω') hle, show tr t' (f ω') = tr t' x by rw [← c4, c2], ht2 t t' x hle]
    intro x t t' h2 h3
    rcases le_total t t' with h | h
    · exact key x t t' h h2 h3
    · exact (key x t' t h h3 h2).symm
  have h2 : ∀ᵐ ω ∂μ, ω ∈ S → (τ ω, tr (τ ω) (f ω)) ∈ Q := by
    have e1 : (ν.map (hgm.mk g)) (A \ Q) = 0 := ae_le_set.1 hQe.symm.le
    have e2 : ν (hgm.mk g ⁻¹' (A \ Q)) = 0 := Measure.preimage_null_of_map_null hgm.measurable_mk.aemeasurable e1
    have e3 : ∀ᵐ ω ∂ν, (τ ω, tr (τ ω) (f ω)) ∈ Q := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 e2, measure_eq_zero_iff_ae_notMem.1 hN0] with ω b1 b2
      have b3 : ω ∈ N := not_not.1 b2
      by_contra h
      refine b1 ⟨⟨ω, b3, rfl⟩, fun h' => h ?_⟩
      have := (hN ω b3).2.2
      rw [← this] at h'; exact h'
    exact (ae_restrict_iff'₀ hS).1 e3
  refine ⟨fun x => hitOf tr Q (c x), (measurable_hitOf htr hu hQ).comp hc, fun x y t hxy => ?_, ?_⟩
  · rw [hitOf_le hu, hitOf_le hu]
    have e : ∀ s ≤ t, tr s (c x) = tr s (c y) := fun s hs => by rw [← ht2 s t _ hs, hxy, ht2 s t _ hs]
    exact exists_congr fun s => and_congr_right fun hs => by rw [e s hs]
  · filter_upwards [h2] with ω h3 x hx
    refine ⟨fun hω => hitOf_eq hu (by rw [hx]; exact h3 hω), fun hno => ?_⟩
    show hitOf tr Q (c x) = ⊤
    unfold hitOf
    refine dite_eq_right fun ⟨t, ht⟩ => ?_
    obtain ⟨ω', -, a1, a2, a3⟩ := hQN _ ht
    have c1 : τ ω' = t := congrArg Prod.fst a3
    have c3 : tr (τ ω') (f ω') = tr t (c x) := congrArg Prod.snd a3
    exact hno ω' a1 a2 (by rw [c3, hx, c1])

end IGBlueprint.Lib.N40_4Fin
