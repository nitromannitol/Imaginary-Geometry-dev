import IGBlueprint.Lib.N30_4FinCurKno

/-!
# Node 30.4: the first rational time at which an event of the two stops holds

`tq`: the infimum of the rational times between the two stops at which a given event holds, or the second stop. `rd_tq`: with a
far field which is a function of the ray up to the first stop, this is an own optional time of the ray.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N30_4FinCur
open IGBlueprint N22_1Fin N25_1Fin N30_2Rec N30_2Meas N30_3Fin N30_3FinAdv N30_3FinTd N30_4Fin N30_4FinJoi N30_2FinA1

variable {n : ℕ} [NeZero n] {Y : Type} [MeasurableSpace Y]

/-- The two times of a record. -/
def tc (j : ℕ) (L : Reports n) : ℝ := tcv (entry L j).2.1

theorem measurable_tc (j : ℕ) : Measurable (tc (n := n) j) :=
  measurable_tcv.comp (measurable_fst.comp (measurable_snd.comp (measurable_entry j)))

/-- The first rational time between the two stops at which the event holds. -/
def tq (U : Window) (i : Fin n) (A : ℚ → Set (Reports n × Y)) (p : Reports n × Y) : ℝ :=
  ⨅ q : ℚ, if tc 0 p.1 < q ∧ (q : ℝ) < tc 1 p.1 ∧ (Ph U i q p.1, p.2) ∈ A q then (q : ℝ) else tc 1 p.1

variable {U : Window} {i : Fin n} {A : ℚ → Set (Reports n × Y)}

theorem measurable_tq (hA : ∀ q, MeasurableSet (A q)) : Measurable (tq U i A) := by
  refine Measurable.iInf fun q => Measurable.ite ?_ measurable_const ((measurable_tc 1).comp measurable_fst)
  exact (measurableSet_lt ((measurable_tc 0).comp measurable_fst) measurable_const).inter
    ((measurableSet_lt measurable_const ((measurable_tc 1).comp measurable_fst)).inter
      ((((measurable_Ph U i q).comp measurable_fst).prodMk measurable_snd) (hA q)))

omit [MeasurableSpace Y] in
theorem tq_lt {L : Reports n} {y : Y} (h : tc 0 L ≤ tc 1 L) (t : ℝ) : tq U i A (L, y) < t ↔
    tc 1 L < t ∨ ∃ q : ℚ, (q : ℝ) < t ∧ tc 0 L < q ∧ (q : ℝ) < tc 1 L ∧ (Ph U i q L, y) ∈ A q := by
  have hb : BddBelow (range fun q : ℚ => if tc 0 L < q ∧ (q : ℝ) < tc 1 L ∧ (Ph U i q L, y) ∈ A q then (q : ℝ) else tc 1 L) := by
    refine ⟨tc 0 L, ?_⟩
    rintro _ ⟨q, rfl⟩
    dsimp only
    split_ifs with h1
    · exact h1.1.le
    · exact h
  refine (ciInf_lt_iff hb).trans ?_
  constructor
  · rintro ⟨q, hq⟩
    split_ifs at hq with h1
    · exact Or.inr ⟨q, hq, h1⟩
    · exact Or.inl hq
  · rintro (h1 | ⟨q, h1, h2⟩)
    · refine ⟨0, ?_⟩
      split_ifs with h2
      · exact h2.2.1.trans h1
      · exact h1
    · exact ⟨q, by rw [ite_eq_left h2]; exact h1⟩

omit [MeasurableSpace Y] in
theorem tq_eq {L : Reports n} {y : Y} {T : ℝ} (h1 : tc 0 L < T) (h2 : T < tc 1 L)
    (h : ∀ q : ℚ, tc 0 L < q → (q : ℝ) < tc 1 L → ((Ph U i q L, y) ∈ A q ↔ T < q)) : tq U i A (L, y) = T := by
  refine eq_of_forall_gt_iff fun t => ?_
  rw [tq_lt (h1.trans h2).le]
  constructor
  · rintro (h3 | ⟨q, h3, h4, h5, h6⟩)
    · exact h2.trans h3
    · exact ((h q h4 h5).1 h6).trans h3
  · intro h3
    obtain ⟨q, h4, h5⟩ := exists_rat_btwn (lt_min h2 h3)
    have h6 := h5.trans_le (min_le_left _ _)
    exact Or.inr ⟨q, h5.trans_le (min_le_right _ _), h1.trans h4, h6, (h q (h1.trans h4) h6).2 h4⟩

variable {Ω : Type} [MeasurableSpace Ω] {d : Survey n} {P : Measure Ω} {h : Ω → Fld d.b.U} {γ : Ω → Fin n → Ray}
  {k : ℕ} {s₀ ρ : ℝ} {c : ℂ}

theorem Rd.union' {H : Type} [MeasurableSpace H] {Z : Ω → H} {A B : Set Ω} (h : Rd P Z A) (h' : Rd P Z B) : Rd P Z (A ∪ B) := by
  have := (h.compl.inter h'.compl).compl
  rwa [compl_inter, compl_compl, compl_compl] at this

omit [MeasurableSpace Ω] in
theorem tc0 (x : Ω) : tc 0 ((run2 h γ i k s₀ ρ c).R x) = sg d γ i k s₀ x := by unfold tc; rw [R2_eq]; rfl

omit [MeasurableSpace Ω] in
theorem tc1 (x : Ω) : tc 1 ((run2 h γ i k s₀ ρ c).R x) = tT d γ i k s₀ ρ c x := by unfold tc; rw [R2_eq]; rfl

omit [MeasurableSpace Ω] [NeZero n] in
theorem sg_tT {p : Seed} {x : Ω} (hx : Rg p (around d.b.U (d.z i)) (γ x i)) : sg d γ i k s₀ x ≤ tT d γ i k s₀ ρ c x :=
  (tx_mem (hx.adm k).good.2.1 (sg_le x)).1

/-- **An own optional time.** -/
theorem rd_tq (hs : d.samples P h γ) (hA : ∀ q, MeasurableSet (A q)) {g : Reports n → Y} (hg : Measurable g)
    (t : ℝ) : Rd P (Pst d γ i t)
      {x | tq d.b.U i A ((run2 h γ i k s₀ ρ c).R x, g ((run1 h γ i k s₀).R x)) < t} := by
  have h1 : Rd P (Pst d γ i t) (⋃ q : {q : ℚ // (q : ℝ) < t}, ({x | tT d γ i k s₀ ρ c x ≤ (q : ℚ)} ∪
      {x | sg d γ i k s₀ x < (q : ℚ) ∧ ((q : ℚ) : ℝ) < tT d γ i k s₀ ρ c x ∧
        (Ph d.b.U i (q : ℚ) ((run2 h γ i k s₀ ρ c).R x), g ((run1 h γ i k s₀).R x)) ∈ A q})) :=
    Rd.iUnion fun q => Rd.union' (rd_past hs q.2.le (rd_tT hs _)) (rd_mix hs q.2.le (hA q) hg)
  refine h1.congr ?_
  filter_upwards [ae_rays' hs] with x hx
  show _ ↔ tq _ _ _ _ < t
  rw [tq_lt (by rw [tc0, tc1]; exact sg_tT (hx i)), tc0, tc1]
  simp only [mem_iUnion, mem_union, mem_ofPred_eq, Subtype.exists, exists_prop]
  constructor
  · rintro ⟨q, hq, h2 | h2⟩
    · exact Or.inl (h2.trans_lt hq)
    · exact Or.inr ⟨q, hq, h2⟩
  · rintro (h2 | ⟨q, hq, h2⟩)
    · obtain ⟨q, h3, h4⟩ := exists_rat_btwn h2
      exact ⟨q, h4, Or.inl h3.le⟩
    · exact ⟨q, hq, Or.inr h2⟩

end IGBlueprint.Lib.N30_4FinCur
