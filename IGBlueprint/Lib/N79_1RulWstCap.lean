import IGBlueprint.Lib.N79_1RulWstLaw
import IGBlueprint.Lib.N79_1RulWstEnd

/-!
# Step 1b of 79.1: `CapStep` and `StopRun`

`exists_pack`: in the situation `Alive` the driving functions of the paths up to the stop give a `Pack`. With `N79_1RulWstLab`, `N79_1RulWstQad` and
`N79_1RulWstLaw` this is `CapStep`, and so `StopRun` is proved.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N79_1RulWst
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_4Fin N79_1RulWll
open IGBlueprint.Lib.N44_2Fin (labF)
open IGBlueprint.Lib.N29_8Fin (cap_strict)

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝒢 : ℕ → MeasurableSpace Ω} {B : ℕ → Set Ω} {τ : ℕ → Ω → ℝ≥0} {X : Ω → HalfPath}
  {c : Ω → ℝ≥0} {q : ℝ} {w : Word} {f : Ω → HField} {W : ℕ → Ω → ℝ} {F : Set ℂ}

/-- Values which are between the edges at a dense set of times are always between them. -/
theorem mem_dense {a : HalfPath} (ha : a.valid) {c : ℝ≥0} (hc : 0 < c) {v : ℝ≥0 → ℝ} (hv : Continuous v)
    (h : ∀ s t : ℝ≥0, s < t → t ≤ c → ∃ x, s < x ∧ x < t ∧ v (a.cap x) ∈ Icc (a.edge .left x) (a.edge .right x)) :
    ∀ t ≤ c, v (a.cap t) ∈ Icc (a.edge .left t) (a.edge .right t) := by
  set S : Set ℝ≥0 := {t | v (a.cap t) ∈ Icc (a.edge .left t) (a.edge .right t)} with hS
  have hcl : IsClosed S := (isClosed_le (edge_cont ha .left) (hv.comp (cap_cont ha))).inter (isClosed_le (hv.comp (cap_cont ha)) (edge_cont ha .right))
  have h1 : ∀ t, 0 < t → t ≤ c → t ∈ S := fun t h0 ht => by
    by_contra h2
    obtain ⟨l, hl, h3⟩ := exists_Ioc_subset_of_mem_nhds (hcl.isOpen_compl.mem_nhds h2) ⟨0, h0⟩
    obtain ⟨x, h4, h5, h6⟩ := h l t hl ht
    exact h3 ⟨h4, h5.le⟩ h6
  intro t ht
  rcases eq_or_lt_of_le (zero_le (a := t)) with h0 | h0
  · subst h0
    have h2 : closure (Ioc 0 c) ⊆ S := hcl.closure_subset_iff.2 fun x hx => h1 x hx.1 hx.2
    rw [closure_Ioc hc.ne] at h2
    exact h2 ⟨le_rfl, zero_le⟩
  · exact h1 t h0 ht

theorem exists_pack (h : Alive P 𝒢 B τ X c q w f W F) : ∃ N V Q, Pack P 𝒢 B τ X c q w f W N V Q := by
  classical
  have hp := h.past
  have hae : ∀ᵐ ω ∂P, 0 < c ω ∧ (∀ i, ω ∈ B i → τ i ω < c ω) ∧ (∀ i j, ω ∈ B i → ω ∈ B j → τ i ω = τ j ω → i = j) ∧
      (∀ s t : ℝ≥0, s < t → t ≤ c ω → ∃ i, ω ∈ B i ∧ s < τ i ω ∧ τ i ω < t) ∧
      (∀ i, ω ∈ B i → W i ω ∈ Icc ((X ω).edge .left (τ i ω)) ((X ω).edge .right (τ i ω))) ∧
      ∀ i, ω ∈ B i → ∀ d : ℝ≥0 → ℝ, (X ω).driven d → W i ω = d (τ i ω) := by
    filter_upwards [h.pos, hp.early, hp.inj, hp.dense, hp.mem, h.tip] with ω a1 a2 a3 a4 a5 a6
    exact ⟨a1, fun i hi => ENNReal.coe_lt_coe.1 (a2 i hi), a3, fun s t hst ht => a4 s t hst (ENNReal.coe_le_coe.2 ht), a5, a6⟩
  obtain ⟨N, hN1, hN2, hN3⟩ := exists_measurable_superset_of_null (ae_iff.1 hae)
  have hg := fun ω (hω : ω ∉ N) => not_not.1 fun h1 => hω (hN1 h1)
  choose d v e1 e2 e3 e4 e5 e6 using fun ω => exists_v (h.val ω) (h.inj ω) (c ω)
  refine ⟨N, fun ω => if ω ∈ N then 0 else (X ω).cap (c ω), fun u ω => if ω ∈ N then 0 else v ω u,
    { past := hp, meas := hN2, zero := hN3, val := h.val, mono := fun ω => cap_strict (h.val ω) (h.inj ω), cap := fun ω hω => ite_eq_right hω,
      fv := fun ω hω => ?_, pos := fun ω hω => (hg ω hω).1, early := fun ω hω => (hg ω hω).2.1, inj := fun ω hω => (hg ω hω).2.2.1,
      dense := fun ω hω => (hg ω hω).2.2.2.1, drive := fun ω hω i hi => ?_, onN := fun ω hω => ite_eq_left hω, cont := fun ω => ?_,
      start := fun ω => ?_, stay := fun ω u hu => ?_ }⟩
  · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hg ω hω
    simp only [hω, ite_false]
    refine ⟨h.val ω, h.inj ω, e2 ω, e3 ω, e4 ω, mem_dense (h.val ω) a1 (e2 ω) fun s t hst ht => ?_⟩
    obtain ⟨i, b1, b2, b3⟩ := a4 s t hst ht
    refine ⟨τ i ω, b2, b3, ?_⟩
    rw [e5 ω _ (a2 i b1).le, ← a6 i b1 _ (e1 ω)]
    exact a5 i b1
  · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hg ω hω
    simp only [hω, ite_false]
    rw [e5 ω _ (a2 i hi).le]
    exact a6 i hi _ (e1 ω)
  · by_cases hω : ω ∈ N
    · simp only [hω, ite_true]; exact continuous_const
    · simp only [hω, ite_false]; exact e2 ω
  · by_cases hω : ω ∈ N
    · simp only [hω, ite_true]
    · simp only [hω, ite_false]; exact e3 ω
  · by_cases hω : ω ∈ N
    · simp only [hω, ite_true]
    · simp only [hω, ite_false] at hu ⊢; exact e6 ω u hu

/-- **Part B.** -/
theorem capStep : CapStep := by
  intro Ω _ _ P _ 𝒢 B τ X c q w f W F h
  obtain ⟨N, V, Q, hp⟩ := exists_pack h
  obtain ⟨r, h1, h3⟩ := exists_rr
  have hN : ∀ᵐ ω ∂P, ω ∉ N := measure_eq_zero_iff_ae_notMem.1 hp.zero
  exact ⟨labF (hp.lab h1 h3), Q, V,
    { zero := hp.start
      cont := hp.cont
      adapted := hp.adapted h1 h3
      stop := hp.seenV h1 h3
      ends := hN.mono hp.cap
      hull := hN.mono fun ω hω t ht => (hp.fv ω hω).hull t ht
      law := hp.law h1 h3 h.ready.1 h.int
      members := hp.members h1 h3 h.int }⟩

/-- **A stopped path is a piece of the graph.** -/
theorem stopRun : StopRun := stopRun_of_cap capStep

end IGBlueprint.Lib.N79_1RulWst
