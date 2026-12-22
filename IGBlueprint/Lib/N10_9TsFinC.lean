import IGBlueprint.Lib.N10_9TsFinA
import IGBlueprint.Lib.N10_9CpFin

/-!
# Node 10.9: the arc of a chord without patterns

`Ar A ρ F`: the arcs between the levels `-A` and `A` in the closed set `F` with the loop modulus `ρ`, a compact family
(`ar_compact`). `exists_arc`: from the last visit below the band before the first visit above it. `sub_arc`: this arc
of a chord without the patterns is in the family, and the chord does not come back to the inner band outside the arc.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real ENNReal Classical

namespace IGBlueprint.Lib.N10_9Fin.Ts

open IGBlueprint IGBlueprint.Lib.N10_7Fin
open IGBlueprint.Lib.N10_8Fin (high_mono low_mono high_not_low not_high_low)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel
attribute [-instance] curveTopology

local notation "I" => unitInterval

/-! ### The family -/

/-- The arcs with the loop modulus `ρ` in `F`. -/
def Ar (A : ℝ) (ρ : ℕ → ℝ) (F : Set Sph) : Set Curve :=
  {c : Curve | c.trace ⊆ closure half ∩ band 0 A ∧ c.start ∈ atLevel (-A) ∧ c.finish ∈ atLevel A ∧ c ∈ Lps ρ} ∩
    {c | c.trace ⊆ F}

/-- **The family is compact and consists of simple arcs.** -/
theorem ar_compact {A : ℝ} (hA : 0 < A) {ρ : ℕ → ℝ} (hρ : ∀ n, 0 < ρ n) {F : Set Sph} (hF : IsClosed F) :
    compactCurves (Ar A ρ F) ∧ ∀ c ∈ Ar A ρ F, c.Simple ∧ c.trace ⊆ closure half ∩ band 0 A := by
  have hcl : IsClosed (Ar A ρ F) := ((N17_2Chart.isClosed_traceIn (isClosed_closure.inter (isClosed_band 0 A))).inter
    (((isClosed_atLevel (-A)).preimage N4_3Start.continuous_start).inter
      (((isClosed_atLevel A).preimage N17_2Ends.continuous_finish).inter (isClosed_lps ρ)))).inter
    (N17_2Chart.isClosed_traceIn hF)
  refine ⟨compact_curves (lps_compact hρ hcl fun c hc => hc.1.2.2.2), fun c hc => ⟨?_, hc.1.1⟩⟩
  exact lps_simple hρ hc.1.2.2.2 fun e => levels_ne hA hc.1.2.1 (e ▸ hc.1.2.2.1)

/-! ### The arc -/

theorem not_low_high {ℓ ℓ' : ℝ} (h : ℓ < ℓ') {p : Sph} (hp : ¬ low ℓ' p) : high ℓ p :=
  by_contra fun hn => hp (not_high_low h hn)

/-- **From the last visit below the band before the first visit above it.** -/
theorem exists_arc {f : ℝ → Sph} (hf : Continuous f) {A : ℝ} (hA : 0 < A) (h0 : f 0 = pt 0) (h1 : f 1 = pole) :
    ∃ u t : ℝ, 0 ≤ u ∧ u < t ∧ t ≤ 1 ∧ f u ∈ atLevel (-A) ∧ f t ∈ atLevel A ∧ ∀ i ∈ Icc u t, f i ∈ band 0 A := by
  have hS : IsCompact (Icc (0 : ℝ) 1 ∩ f ⁻¹' {p | ¬ low A p}) := isCompact_Icc.inter_right ((isClosed_not_low A).preimage hf)
  obtain ⟨t, ⟨ht, ht'⟩, htm⟩ := hS.exists_isLeast ⟨1, ⟨zero_le_one, le_rfl⟩, by
    show ¬ low A (f 1); rw [h1]; exact high_not_low (Or.inl rfl)⟩
  have ht' : ¬ low A (f t) := ht'
  have ht0 : (0 : ℝ) ≠ t := fun e => ht' (by rw [← e, h0]; exact Or.inl rfl)
  have a1 : ∀ i ∈ Ico 0 t, low A (f i) := fun i hi => by_contra fun hn =>
    absurd (htm ⟨⟨hi.1, hi.2.le.trans ht.2⟩, hn⟩) (not_le.2 hi.2)
  have a2 : ∀ i ∈ Icc 0 t, ¬ high A (f i) := by
    have h2 : Ico 0 t ⊆ f ⁻¹' {p | ¬ high A p} := fun i hi h => high_not_low h (a1 i hi)
    have h3 := closure_minimal h2 ((isClosed_not_high A).preimage hf)
    rw [closure_Ico ht0] at h3
    exact h3
  have hT : IsCompact (Icc (0 : ℝ) t ∩ f ⁻¹' {p | ¬ high (-A) p}) :=
    isCompact_Icc.inter_right ((isClosed_not_high (-A)).preimage hf)
  obtain ⟨u, ⟨hu, hu'⟩, hum⟩ := hT.exists_isGreatest ⟨0, ⟨le_rfl, ht.1⟩, by
    show ¬ high (-A) (f 0); rw [h0]; exact fun h => high_not_low h (Or.inl rfl)⟩
  have hu' : ¬ high (-A) (f u) := hu'
  have hut : u < t := lt_of_le_of_ne hu.2 fun e => hu' (by rw [e]; exact not_low_high (by linarith) ht')
  have b1 : ∀ i ∈ Ioc u t, high (-A) (f i) := fun i hi => by_contra fun hn =>
    absurd (hum ⟨⟨hu.1.trans hi.1.le, hi.2⟩, hn⟩) (not_le.2 hi.1)
  have b2 : ∀ i ∈ Icc u t, ¬ low (-A) (f i) := by
    have h2 : Ioc u t ⊆ f ⁻¹' {p | ¬ low (-A) p} := fun i hi h => high_not_low (b1 i hi) h
    have h3 := closure_minimal h2 ((isClosed_not_low (-A)).preimage hf)
    rw [closure_Ioc hut.ne] at h3
    exact h3
  refine ⟨u, t, hu.1, hut, ht.2, ⟨hu', b2 u ⟨le_rfl, hut.le⟩⟩, ⟨a2 t ⟨ht.1, le_rfl⟩, ht'⟩, fun i hi => ?_⟩
  show ¬ high (0 + A) (f i) ∧ ¬ low (0 - A) (f i)
  rw [zero_add, zero_sub]
  exact ⟨a2 i ⟨hu.1.trans hi.1, hi.2⟩, b2 i hi⟩

/-- A pattern of a part is a pattern of the curve. -/
theorem occ_part {c : Curve} {u t : ℝ} (hu : 0 ≤ u) (hut : u ≤ t) (ht : t ≤ 1) {O : Set Tr}
    (h : Occ (c.part u t).rep O) : Occ c.rep O := by
  rw [N17_2Glue.part_eq, occ_raw] at h
  obtain ⟨x, y, w, hxy, hyw, h⟩ := h
  have hm : ∀ s : I, u + (t - u) * s ∈ I := fun s => by
    have h1 := s.2.1
    have h2 := s.2.2
    exact ⟨by nlinarith, by nlinarith⟩
  have he : ∀ s : I, N17_2Glue.partRaw c u t s = c.rep ⟨_, hm s⟩ := fun s => by
    rw [N17_2Glue.partRaw_apply, ← N17_2Chart.run_coe]
  have hmo : ∀ s s' : I, s ≤ s' → (⟨_, hm s⟩ : I) ≤ ⟨_, hm s'⟩ := fun s s' hs => by
    have h1 : (s : ℝ) ≤ s' := hs
    show u + (t - u) * (s : ℝ) ≤ u + (t - u) * s'
    nlinarith
  rw [he, he, he] at h
  exact ⟨_, _, _, hmo _ _ hxy, hmo _ _ hyw, h⟩

theorem occ_mono {f : I → Sph} {O O' : Set Tr} (h : O ⊆ O') : Occ f O → Occ f O' :=
  fun ⟨s, u, t, h1, h2, h3⟩ => ⟨s, u, t, h1, h2, h h3⟩

/-- **The arc of a chord without the patterns.** -/
theorem sub_arc {A₀ A A' g m B : ℝ} {ρ : ℕ → ℝ} {Λ : Finset ℝ} {N F : Set Sph} {c : Curve} (hA₀ : 0 < A₀) (hA : A₀ < A)
    (hA' : A ≤ A') (hm : m + g < A₀) (h1 : m ∈ Λ) (h2 : -m ∈ Λ) (hc : halfChord c)
    (h : ¬ Occ c.rep (LpP A A' ρ ∪ RtP Λ g ∪ OnP N)) (hF : ∀ p ∈ Wd A, p ∉ N → p ∈ F) {μ : ℝ} (hμ : B + μ < m - g) :
    subarcIn (Ar A₀ ρ F) B μ c := by
  obtain ⟨u, t, hu, hut, ht, l1, l2, l3⟩ := exists_arc (N17_2Window.continuous_run c) hA₀ hc.1 hc.2.1
  have ht0 : 0 ≤ t := hu.trans hut.le
  have hu1 : u ≤ 1 := hut.le.trans ht
  have tr := N15_1.trace_part c hu hut.le ht
  have wd : ∀ i ∈ Icc u t, c.run i ∈ Wd A := fun i hi => by
    have h3 := l3 i hi
    simp only [band, mem_ofPred_eq, zero_add, zero_sub] at h3
    exact ⟨not_low_high (by linarith) h3.2, not_high_low hA h3.1⟩
  have rt : ∀ i j : ℝ, 0 ≤ i → i ≤ j → j ≤ 1 → ∀ ℓ ∈ Λ, high (ℓ + g) (c.run i) → ¬ low (ℓ - g) (c.run j) :=
    fun i j hi hij hj ℓ hℓ a1 a2 => h ⟨⟨i, hi, hij.trans hj⟩, ⟨i, hi, hij.trans hj⟩, ⟨j, hi.trans hij, hj⟩, le_rfl, hij,
      Or.inl (Or.inr ⟨ℓ, hℓ, by
        rw [← N17_2Chart.run_coe, ← N17_2Chart.run_coe]; exact ⟨a1, a2⟩⟩)⟩
  refine ⟨u, t, hu, hut, ht, ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩, fun i hi => ?_, fun i hi => ?_⟩
  · rw [tr]
    rintro _ ⟨i, hi, rfl⟩
    exact ⟨hc.2.2 ⟨i, ⟨hu.trans hi.1, hi.2.trans ht⟩, rfl⟩, l3 i hi⟩
  · rw [N1_1J.part_start]; exact l1
  · rw [N1_1J.part_finish]; exact l2
  · intro n s w r hsw hwr hd
    by_contra hn
    have hw : ∀ x : I, (c.part u t).rep x ∈ Wd A := fun x => by
      have h3 := N17_2Chart.rep_mem_trace (c.part u t) x
      rw [tr] at h3
      obtain ⟨i, hi, e⟩ := h3
      rw [← e]; exact wd i hi
    have hO : Occ (c.part u t).rep (LpP A A' ρ) :=
      ⟨s, w, r, hsw, hwr, hw s, hw r, wd_mono hA' (hw w), n, hd, Or.inl (not_le.1 hn)⟩
    exact h (occ_mono (fun x hx => Or.inl (Or.inl hx)) (occ_part hu hut.le ht hO))
  · show (c.part u t).trace ⊆ F
    rw [tr]
    rintro _ ⟨i, hi, rfl⟩
    refine hF _ (wd i hi) fun hN => ?_
    have hN' : c.rep ⟨i, hu.trans hi.1, hi.2.trans ht⟩ ∈ N := by rw [← N17_2Chart.run_coe]; exact hN
    exact h ⟨_, _, _, le_rfl, le_rfl, Or.inr ⟨hN', hN', hN'⟩⟩
  · have h3 : low (-m - g) (c.run u) := not_high_low (by linarith) l1.1
    have h4 : ¬ high (-m + g) (c.run i) := fun h5 => rt i u hi.1 hi.2 hu1 _ h2 h5 h3
    exact not_high_low (by linarith) h4
  · have h3 : high (m + g) (c.run t) := not_low_high hm l2.2
    exact not_low_high hμ (rt t i ht0 hi.1 hi.2 _ h1 h3)

/-- **No pattern of a return, no return.** -/
theorem no_ret {Λ : Finset ℝ} {g ℓ : ℝ} {c : Curve} (hℓ : ℓ ∈ Λ) (h : ¬ Occ c.rep (RtP Λ g)) : noReturn ℓ g c := by
  intro i j hi hij hj a1 a2
  refine h ⟨⟨i, hi, hij.le.trans hj⟩, ⟨i, hi, hij.le.trans hj⟩, ⟨j, hi.trans hij.le, hj⟩, le_rfl, hij.le, ℓ, hℓ, ?_⟩
  rw [← N17_2Chart.run_coe, ← N17_2Chart.run_coe]; exact ⟨a1, a2⟩

end IGBlueprint.Lib.N10_9Fin.Ts
