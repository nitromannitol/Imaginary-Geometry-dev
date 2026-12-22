import IGBlueprint.RadialMarkov

/-! Node 27.1 (board draft, igc-c2), Part B, interface S-d: a record stop factors through the receiver.
If `T` is a `RecordStop` for the past `fun x => past (X x)` of a receiver `X`, and each `past · t` is
Borel, then `T = τ ∘ X` almost surely for a Borel `τ`. With `Recovers`, this makes the trial labels a
Borel function of the receiver alone, which is what the fibre Borel–Cantelli lemma needs. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

/-- The infimum of the rationals above a real number is that number. -/
theorem iInf_rat_ite_eq (t : ℝ) :
    (⨅ q : ℚ, if t ≤ (q : ℝ) then (((q : ℝ) : EReal)) else ⊤) = ((t : ℝ) : EReal) := by
  refine le_antisymm ?_ (le_iInf fun q => ?_)
  · refine le_of_forall_gt_imp_ge_of_dense fun b hb => ?_
    obtain ⟨q, hq1, hq2⟩ := EReal.lt_iff_exists_rat_btwn.1 hb
    refine (iInf_le _ q).trans ?_
    rw [if_pos (EReal.coe_lt_coe_iff.1 hq1).le]
    exact hq2.le
  · split_ifs with h
    · exact EReal.coe_le_coe_iff.2 h
    · exact le_top

/-- **S-d: a record stop is a Borel function of the receiver.** The past only needs a Borel version
`p'` on a set `S` that contains the receiver almost surely. Ray histories are Borel only on continuous
rays (Lib `measurable_absolute_cont`, through `planeContinuous`). -/
theorem exists_factor_of_recordStop {Ω R H : Type} [MeasurableSpace Ω] [MeasurableSpace R]
    [MeasurableSpace H] {P : Measure Ω} {X : Ω → R} {past : R → ℝ → H} {S : Set R}
    (hS : ∀ᵐ x ∂P, X x ∈ S) {p' : R → ℝ → H} (hp'm : ∀ t, Measurable fun r => p' r t)
    (hp' : ∀ r ∈ S, ∀ t, past r t = p' r t) {T : Ω → ℝ}
    (hT : RecordStop P (fun x => past (X x)) T) :
    ∃ τ : R → ℝ, Measurable τ ∧ ∀ᵐ x ∂P, T x = τ (X x) := by
  choose B hB hBe using fun q : ℚ => hT.2 (q : ℝ)
  choose D hD hDB using fun q : ℚ => MeasurableSpace.measurableSet_comap.1 (hB q)
  let C : ℚ → Set R := fun q => (fun r => p' r (q : ℝ)) ⁻¹' D q
  have hC : ∀ q, MeasurableSet (C q) := fun q => (hp'm (q : ℝ)) (hD q)
  have hae : ∀ᵐ x ∂P, ∀ q : ℚ, (T x ≤ (q : ℝ) ↔ X x ∈ C q) := by
    rw [ae_all_iff]
    intro q
    filter_upwards [hBe q, hS] with x hx hxS
    rw [← hDB q] at hx
    have e : past (X x) (q : ℝ) = p' (X x) (q : ℝ) := hp' (X x) hxS (q : ℝ)
    have hx' : T x ≤ (q : ℝ) ↔ past (X x) (q : ℝ) ∈ D q := hx
    rw [e] at hx'
    exact hx'
  let τE : R → EReal := fun r => ⨅ q : ℚ, if r ∈ C q then (((q : ℝ) : EReal)) else ⊤
  have hτE : Measurable τE :=
    Measurable.iInf fun q => Measurable.ite (hC q) measurable_const measurable_const
  refine ⟨fun r => (τE r).toReal, measurable_ereal_toReal.comp hτE, ?_⟩
  filter_upwards [hae] with x hx
  have e : τE (X x) = ((T x : ℝ) : EReal) := by
    rw [← iInf_rat_ite_eq (T x)]
    refine iInf_congr fun q => ?_
    by_cases h : T x ≤ (q : ℝ)
    · rw [if_pos h, if_pos ((hx q).1 h)]
    · rw [if_neg h, if_neg fun h' => h ((hx q).2 h')]
  show T x = (τE (X x)).toReal
  rw [e, EReal.toReal_coe]

/-- **S-d, the labels factor through the receiver.** Suppose the data `Yv` are recovered from the
marked record `(T, hist (X, T))`, the stop is a measurable function of the receiver
(`exists_factor_of_recordStop`), and the history agrees with a jointly measurable reading on a set
that holds the receiver a.s. Then `Yv` is a measurable function of the receiver, almost surely. -/
theorem exists_factor_of_recovers {Ω R Hs Y : Type} [MeasurableSpace Ω] [MeasurableSpace R]
    [MeasurableSpace Hs] [MeasurableSpace Y] {P : Measure Ω} {X : Ω → R} {T : Ω → ℝ}
    {hist : R → ℝ → Hs} {Yv : Ω → Y} (hrec : Recovers P (fun x => (T x, hist (X x) (T x))) Yv)
    {τ : R → ℝ} (hτ : Measurable τ) (hT : ∀ᵐ x ∂P, T x = τ (X x))
    {S : Set R} (hS : ∀ᵐ x ∂P, X x ∈ S) {h' : R × ℝ → Hs} (hh' : Measurable h')
    (hh : ∀ r ∈ S, ∀ t, hist r t = h' (r, t)) :
    ∃ g : R → Y, Measurable g ∧ ∀ᵐ x ∂P, Yv x = g (X x) := by
  obtain ⟨-, f, hf, hfY⟩ := hrec
  refine ⟨fun r => f (τ r, h' (r, τ r)),
    hf.comp (hτ.prodMk (hh'.comp (measurable_id.prodMk hτ))), ?_⟩
  filter_upwards [hfY, hT, hS] with x h1 h2 h3
  rw [← h1, h2, hh _ h3]

/-- Receivers whose recovered labels are nonzero and injective. -/
def labelGood {R : Type} (g : R → ℕ → ℕ) : Set R :=
  {r | (∀ n, g r n ≠ 0) ∧ Function.Injective (g r)}

/-- **S-d labels.** The recovered labels on `labelGood`, and `n ↦ n + 1` elsewhere. These are the
`jf` of `EventLower`: measurable, nonzero, injective. -/
def safeLabels {R : Type} (g : R → ℕ → ℕ) (r : R) (n : ℕ) : ℕ :=
  if r ∈ labelGood g then g r n else n + 1

theorem measurableSet_labelGood {R : Type} [MeasurableSpace R] {g : R → ℕ → ℕ}
    (hg : ∀ n, Measurable fun r => g r n) : MeasurableSet (labelGood g) := by
  have heq : ∀ a b, MeasurableSet {r | g r a = g r b} := fun a b => by
    have e : {r | g r a = g r b} = ⋃ k : ℕ, ({r | g r a = k} ∩ {r | g r b = k}) := by
      ext r
      simp only [mem_setOf_eq, mem_iUnion, mem_inter_iff]
      exact ⟨fun h => ⟨_, rfl, h.symm⟩, fun ⟨k, h1, h2⟩ => h1.trans h2.symm⟩
    rw [e]
    exact MeasurableSet.iUnion fun k =>
      ((hg a) (measurableSet_singleton k)).inter ((hg b) (measurableSet_singleton k))
  have e : labelGood g = (⋂ n, {r | g r n = 0}ᶜ) ∩ ⋂ a, ⋂ b, ({r | g r a = g r b}ᶜ ∪
      {r | a = b}) := by
    ext r
    simp only [labelGood, Function.Injective, mem_setOf_eq, mem_inter_iff, mem_iInter, mem_compl_iff,
      mem_union]
    constructor
    · rintro ⟨h0, hi⟩
      exact ⟨h0, fun a b => (em (g r a = g r b)).elim (fun h => Or.inr (hi h)) Or.inl⟩
    · rintro ⟨h0, hi⟩
      exact ⟨h0, fun a b hab => (hi a b).resolve_left (not_not.2 hab)⟩
  rw [e]
  exact (MeasurableSet.iInter fun n => ((hg n) (measurableSet_singleton 0)).compl).inter
    (MeasurableSet.iInter fun a => MeasurableSet.iInter fun b =>
      (heq a b).compl.union (MeasurableSet.const (a = b)))

theorem measurable_safeLabels {R : Type} [MeasurableSpace R] {g : R → ℕ → ℕ}
    (hg : ∀ n, Measurable fun r => g r n) (n : ℕ) : Measurable fun r => safeLabels g r n := by
  unfold safeLabels
  exact Measurable.ite (p := fun r => r ∈ labelGood g) (measurableSet_labelGood hg) (hg n)
    measurable_const

theorem safeLabels_ne_zero {R : Type} (g : R → ℕ → ℕ) (r : R) (n : ℕ) : safeLabels g r n ≠ 0 := by
  unfold safeLabels
  split_ifs with h
  · exact h.1 n
  · exact Nat.succ_ne_zero n

theorem safeLabels_injective {R : Type} (g : R → ℕ → ℕ) (r : R) :
    Function.Injective (safeLabels g r) := by
  by_cases h : r ∈ labelGood g
  · intro a b hab
    simp only [safeLabels, if_pos h] at hab
    exact h.2 hab
  · intro a b hab
    simp only [safeLabels, if_neg h] at hab
    omega

/-- Under the trial hypotheses (nonzero labels, `z ∘ i` injective), the safe labels are the
recovered ones. -/
theorem safeLabels_eq {R : Type} {g : R → ℕ → ℕ} {r : R} {i : ℕ → ℕ} (hi : g r = i)
    (h0 : ∀ n, i n ≠ 0) {z : ℕ → ℂ} (hz : Function.Injective (z ∘ i)) : safeLabels g r = i := by
  have hgood : r ∈ labelGood g := ⟨fun n => hi ▸ h0 n, hi ▸ hz.of_comp⟩
  funext n
  simp only [safeLabels, if_pos hgood, hi]

end IGBlueprint.Lib.N27_1
