import IGBlueprint.Lib.N78_MhsBnk
import IGBlueprint.Lib.N15_3Up

/-!
# Node 78.1: the assembly over the corrected `flowPart_misses_bank'`

`misses_at` and the end of `held_locallyIntegrable` of `MeansFlowRoot.lean` with the corrected words. `Meets I A second ζ` is the new conclusion.
`misses_at'`: the moving line passes through a fixed point only under `Meets`. `measurable_bad`: the exceptional set is Borel. `no_lift`: two lines of an
ordered pair which pass through lifts of one point only under `Meets` pass through no lift of it: above `force` one gets the next lift for ever, below
`force - 2π` the lift before for ever, and between these two heights the first line keeps off the bank.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3

/-- Where the moving line may pass through a fixed point `ζ`. -/
def Meets (I : AnnularCut) (A : Curve) (second : Bool) (ζ : ℂ) : Prop :=
  (pt ζ ∈ A.trace ∧ pt (ζ - (if second then 1 else -1) * (fullTurn * Complex.I)) ∈ A.trace) ∨
    (ζ.re = 0 ∧ second = true ∧ ζ.im ∈ Ioo I.driver (I.driver + fullTurn) ∧
      (pt ζ ∈ A.trace ∨ pt (ζ - (if second then 1 else -1) * (fullTurn * Complex.I)) ∈ A.trace))

/-- `misses_at` with the corrected words. -/
theorem misses_at' (p : PairParameters) (hp : p.good) (I : AnnularCut) (hI : I.marked) (second : Bool) (A : Curve)
    (hA : HeldPath I A second) (ν : Measure Curve) [IsProbabilityMeasure ν] (h : FlowPart I p A second ν)
    (ζ : ℂ) (h0 : ζ.re ∈ Ico 0 I.modulus) (hs : pt ζ ≠ I.start second) :
    ∀ᵐ B ∂ν, pt ζ ∈ B.trace → Meets I A second ζ := by
  rcases h0.1.lt_or_eq with h1 | h1
  · exact ((flowPart_misses p hp I hI second A hA ν h).1 ζ ⟨h1, h0.2⟩).mono fun B h2 h3 => Or.inl (h2 h3)
  · refine (flowPart_misses_bank' p hp I hI second A hA ν h ζ h1.symm hs).mono fun B h2 h3 => ?_
    exact (h2 h3).imp id fun h4 => ⟨h1.symm, h4⟩

/-- The exceptional set of the assembly is Borel. -/
theorem measurable_bad (second : Bool) {s : AnnularCut × Curve → ℂ} (hs : Measurable s) :
    MeasurableSet {q : (AnnularCut × Curve) × Curve | ∃ n : ℤ, pt (deck n (s q.1)) ∈ q.2.trace ∧
      ¬ Meets q.1.1 q.1.2 second (deck n (s q.1))} := by
  have hdeck : ∀ n : ℤ, Measurable fun w => deck n (s w) := fun n => hs.add_const _
  have htup : Measurable fun I : AnnularCut => (I.outer, I.stub, I.time, I.modulus, I.driver, I.force) := comap_measurable _
  have hdr : Measurable fun w : AnnularCut × Curve => w.1.driver := htup.snd.snd.snd.snd.fst.comp measurable_fst
  have h1 : ∀ n : ℤ, MeasurableSet {q : (AnnularCut × Curve) × Curve | pt (deck n (s q.1)) ∈ q.2.trace} :=
    fun n => (measurable_id.prodMk measurable_snd) (IGBlueprint.Lib.N15_3.measurableSet_mem_trace
      (X := (AnnularCut × Curve) × Curve) (g := fun q => pt (deck n (s q.1)))
      (OnePoint.continuous_coe.measurable.comp ((hdeck n).comp measurable_fst)))
  have h2 : ∀ t : AnnularCut × Curve → ℂ, Measurable t → MeasurableSet {w : AnnularCut × Curve | pt (t w) ∈ w.2.trace} :=
    fun t ht => (measurable_id.prodMk measurable_snd)
      (IGBlueprint.Lib.N15_3.measurableSet_mem_trace (X := AnnularCut × Curve) (g := fun w => pt (t w)) (OnePoint.continuous_coe.measurable.comp ht))
  have h3 : ∀ n : ℤ, MeasurableSet {w : AnnularCut × Curve | Meets w.1 w.2 second (deck n (s w))} := fun n => by
    have a := h2 _ (hdeck n)
    have b := h2 _ ((hdeck n).sub_const ((if second then 1 else -1) * (fullTurn * Complex.I)))
    have c : MeasurableSet {w : AnnularCut × Curve | (deck n (s w)).re = 0} :=
      measurableSet_eq_fun (Complex.measurable_re.comp (hdeck n)) measurable_const
    have d : MeasurableSet {w : AnnularCut × Curve | (deck n (s w)).im ∈ Ioo w.1.driver (w.1.driver + fullTurn)} :=
      (measurableSet_lt hdr (Complex.measurable_im.comp (hdeck n))).inter
        (measurableSet_lt (Complex.measurable_im.comp (hdeck n)) (hdr.add_const _))
    exact (a.inter b).union (c.inter ((MeasurableSet.const _).inter (d.inter (a.union b))))
  have e : {q : (AnnularCut × Curve) × Curve | ∃ n : ℤ, pt (deck n (s q.1)) ∈ q.2.trace ∧ ¬ Meets q.1.1 q.1.2 second (deck n (s q.1))} =
      ⋃ n : ℤ, {q | pt (deck n (s q.1)) ∈ q.2.trace} ∩ Prod.fst ⁻¹' {w : AnnularCut × Curve | Meets w.1 w.2 second (deck n (s w))}ᶜ := by
    ext q; simp
  rw [e]
  exact MeasurableSet.iUnion fun n => (h1 n).inter (measurable_fst (h3 n).compl)

/-- **No lift for ever.** The end of `held_locallyIntegrable`: a point whose lifts the two lines visit only under `Meets` has no lift on the first line. -/
theorem no_lift (I : AnnularCut) (hI : I.marked) (X : DirectedPair) (o : I.ordered X) (w : ℂ)
    (hw : ∀ n : ℤ, pt (deck n w) ≠ I.start false)
    (h1 : ∀ n : ℤ, pt (deck n w) ∈ X.1.trace → Meets I X.2 false (deck n w))
    (h2 : ∀ n : ℤ, pt (deck n w) ∈ X.2.trace → Meets I X.1 true (deck n w)) (k : ℤ) : pt (deck k w) ∉ X.1.trace := by
  intro hk
  obtain ⟨P, -⟩ := Lib.N78_Mhd.arms_of (X := X.1) (A := X.2) hI.2.2.2.1 o
  obtain ⟨s1, s2⟩ := Lib.N78_Mhd.separated_of (X := X.1) (A := X.2) hI o
  have tp := Lib.N78_Mhd.turn_pos
  have up : ∀ n : ℤ, deck n w - (if false = true then 1 else -1) * (fullTurn * Complex.I) = deck (n + 1) w := fun n => by
    simp only [deck, Bool.false_eq_true, ite_false]; push_cast; ring
  have dn : ∀ n : ℤ, deck n w - (if true = true then 1 else -1) * (fullTurn * Complex.I) = deck (n - 1) w := fun n => by
    simp only [deck, ite_true]; push_cast; ring
  have im : ∀ n : ℤ, (deck n w).im = w.im + fullTurn * n := fun n => by simp [deck]
  have re : ∀ n : ℤ, (deck n w).re = w.re := fun n => by simp [deck]
  have a1 : ∀ n : ℤ, pt (deck n w) ∈ X.1.trace → pt (deck n w) ∈ X.2.trace ∧ pt (deck (n + 1) w) ∈ X.2.trace := fun n h => by
    rcases h1 n h with h | h
    · rwa [up] at h
    · exact absurd h.2.1 (by simp)
  have a2 : ∀ n : ℤ, pt (deck n w) ∈ X.2.trace → ¬ (w.re = 0 ∧ (deck n w).im ∈ Ioo I.driver (I.driver + fullTurn)) →
      pt (deck n w) ∈ X.1.trace ∧ pt (deck (n - 1) w) ∈ X.1.trace := fun n h h' => by
    rcases h2 n h with h | h
    · rwa [dn] at h
    · exact absurd ⟨(re n).symm.trans h.1, h.2.2.1⟩ h'
  -- the heights of the first line are bounded
  obtain ⟨R, hR⟩ : ∃ R : ℝ, ∀ n : ℤ, pt (deck n w) ∈ X.1.trace → |w.im + fullTurn * n| ≤ R := by
    obtain ⟨R, hR⟩ := (isCompact_Icc.image (P.proper.cont)).isBounded.exists_norm_le (s := Lib.N79_1Cross.ext X.1 '' Icc 0 1)
    refine ⟨R, fun n ⟨t, ht, he⟩ => ?_⟩
    have h3 : Lib.N79_1Cross.ext X.1 t = deck n w := by
      rw [Lib.N79_1RulHld.Arm.ext_mid ht]; exact Lib.N79_1RulHld.pt_emb.injective ((P.run_pt ht).symm.trans he)
    have h4 := hR _ ⟨t, ht, h3⟩
    rw [← im]; exact (Complex.abs_im_le_norm _).trans h4
  have far : ∀ c : ℝ, ∃ m : ℕ, R < fullTurn * m + c := fun c => by
    obtain ⟨m, hm⟩ := exists_nat_gt ((R - c) / fullTurn)
    refine ⟨m, ?_⟩
    rw [div_lt_iff₀ tp] at hm; linarith
  by_cases hc : w.re = 0 ∧ (deck k w).im < I.force
  · -- downwards
    have h0 : (deck k w).im < I.force - fullTurn := by
      by_contra h3
      have h4 : deck k w = ((deck k w).im : ℂ) * Complex.I := Complex.ext (by simp [re, hc.1]) (by simp)
      refine Set.disjoint_left.1 o.2.1 ⟨hk, fun h' => hw k ?_⟩ ⟨_, ⟨(deck k w).im, ⟨not_lt.1 h3, hc.2.le⟩, rfl⟩, congrArg pt h4.symm⟩
      exact (mem_singleton_iff.1 h').trans (o.1 false).2.1
    have all : ∀ m : ℕ, pt (deck (k - m) w) ∈ X.1.trace := by
      intro m
      induction m with
      | zero => simpa using hk
      | succ m ih =>
        have h3 := (a2 _ (a1 _ ih).1 fun h => by
          have h4 := h.2.1
          rw [im] at h4 h0
          push_cast at h4
          have : 0 ≤ fullTurn * (m : ℝ) := by positivity
          linarith).2
        rwa [show k - ((m + 1 : ℕ) : ℤ) = k - m - 1 by push_cast; ring]
    obtain ⟨m, hm⟩ := far (-(w.im + fullTurn * k))
    have h3 := hR _ (all m)
    have h4 := neg_abs_le (w.im + fullTurn * ((k - m : ℤ) : ℝ))
    push_cast at h3 h4
    linarith
  · -- upwards
    have all : ∀ m : ℕ, pt (deck (k + m) w) ∈ X.1.trace := by
      intro m
      induction m with
      | zero => simpa using hk
      | succ m ih =>
        have h3 := (a2 _ (a1 _ ih).2 fun h => by
          refine hc ⟨h.1, ?_⟩
          have h4 := h.2.2
          rw [im] at h4 ⊢
          push_cast at h4
          have : 0 ≤ fullTurn * (m : ℝ) := by positivity
          linarith).1
        rwa [show k + ((m + 1 : ℕ) : ℤ) = k + m + 1 by push_cast; ring]
    obtain ⟨m, hm⟩ := far (w.im + fullTurn * k)
    have h3 := hR _ (all m)
    have h4 := le_abs_self (w.im + fullTurn * ((k + m : ℤ) : ℝ))
    push_cast at h3 h4
    linarith

end IGBlueprint.E3
