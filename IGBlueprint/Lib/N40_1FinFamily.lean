import IGBlueprint.Lib.N40_1FinLimit

/-!
# Node 40.1: replacing the first time by a family of times

If a countable family `E m` of own tests is dense to the right of `T`, then the tip of
`u ++ (θ,T) :: l`, `l` a list of constant times, is a limit of tips of `u ++ (θ,E m) :: l`. The first
`n` tests give the own test `mn T E n`, the least of their values from `T` on.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N40_1Fin

open IGBlueprint IGBlueprint.Lib.N42_1Fin

/-! ### The least later value of finitely many tests -/

theorem readAt_mono {a b : Stage} {s t : ℝ≥0} (hs : s ≤ t) (h : a.readAt t = b.readAt t) :
    a.readAt s = b.readAt s := by
  have hm : ∀ v : ℝ≥0, min t (min s v) = min s v := fun v => min_eq_right ((min_le_left _ _).trans hs)
  have h1 : ∀ v, a.W (min t v) = b.W (min t v) := fun v => congrFun (congrArg Prod.fst h) v
  have h2 : ∀ e j v, a.V e j (min t v) = b.V e j (min t v) := fun e j v =>
    congrFun (congrFun (congrFun (congrArg (fun p => p.2.1) h) e) j) v
  have h3 : ∀ v, a.η (min t v) = b.η (min t v) := fun v => congrFun (congrArg (fun p => p.2.2.1) h) v
  have h4 : (if a.life ≤ (t : ℝ≥0∞) then a.life else ⊤) = if b.life ≤ (t : ℝ≥0∞) then b.life else ⊤ :=
    congrArg (fun p => p.2.2.2) h
  have hst : (s : ℝ≥0∞) ≤ t := ENNReal.coe_le_coe.2 hs
  unfold Stage.readAt
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · funext v
    have h5 := h1 (min s v)
    rw [hm] at h5
    exact h5
  · funext e j v
    have h5 := h2 e j (min s v)
    rw [hm] at h5
    exact h5
  · funext v
    have h5 := h3 (min s v)
    rw [hm] at h5
    exact h5
  · show (if a.life ≤ (s : ℝ≥0∞) then a.life else ⊤) = if b.life ≤ (s : ℝ≥0∞) then b.life else ⊤
    by_cases ha : a.life ≤ (s : ℝ≥0∞)
    · rw [ite_eq_left (ha.trans hst)] at h4
      by_cases hb : b.life ≤ (t : ℝ≥0∞)
      · rw [ite_eq_left hb] at h4
        rw [h4]
      · rw [ite_eq_right hb] at h4
        rw [h4] at ha
        exact absurd (top_le_iff.1 ha) ENNReal.coe_ne_top
    · by_cases hb : b.life ≤ (s : ℝ≥0∞)
      · rw [ite_eq_left (hb.trans hst)] at h4
        by_cases ha' : a.life ≤ (t : ℝ≥0∞)
        · rw [ite_eq_left ha'] at h4
          rw [h4]
        · rw [ite_eq_right ha'] at h4
          rw [← h4] at hb
          exact absurd (top_le_iff.1 hb) ENNReal.coe_ne_top
      · rw [ite_eq_right ha, ite_eq_right hb]

open scoped Classical in
/-- The value of `E`, if it is at least that of `T`. -/
def lw (T E : OwnTest) : OwnTest := fun r a => if T r a ≤ E r a then E r a else ⊤

theorem lw_le {T E : OwnTest} {r : SwitchRecord} {a : Stage} {t : ℝ≥0} :
    lw T E r a ≤ t ↔ T r a ≤ E r a ∧ E r a ≤ t := by
  unfold lw
  by_cases h : T r a ≤ E r a
  · rw [ite_eq_left h]; exact (and_iff_right h).symm
  · rw [ite_eq_right h]
    exact ⟨fun h1 => absurd (top_le_iff.1 h1) ENNReal.coe_ne_top, fun h1 => absurd h1.1 h⟩

/-- A value read at time `t` is the same for stages with the same reading. -/
theorem test_eq {E : OwnTest} (hE : E.valid) {r : SwitchRecord} {a b : Stage} {t : ℝ≥0}
    (h : a.readAt t = b.readAt t) (ha : E r a ≤ t) : E r b = E r a := by
  have key : ∀ {a b : Stage}, a.readAt t = b.readAt t → E r a ≤ t → E r b ≤ E r a := fun {a b} h ha => by
    have h1 : ((E r a).toNNReal : ℝ≥0∞) = E r a :=
      ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.coe_ne_top ha)
    have h2 : (E r a).toNNReal ≤ t := by rw [← ENNReal.coe_le_coe, h1]; exact ha
    have h3 := (hE.2 r a b _ (readAt_mono h2 h)).1 (by rw [h1])
    rwa [h1] at h3
  have h1 := key h ha
  exact le_antisymm h1 (key h.symm (h1.trans ha))

theorem lw_valid {T E : OwnTest} (hT : T.valid) (hE : E.valid) : (lw T E).valid := by
  refine ⟨Measurable.ite (measurableSet_le hT.1 hE.1) hE.1 measurable_const, ?_⟩
  have key : ∀ (r : SwitchRecord) (a b : Stage) (t : ℝ≥0), a.readAt t = b.readAt t → lw T E r a ≤ t →
      lw T E r b ≤ t := fun r a b t h ha => by
    obtain ⟨h1, h2⟩ := lw_le.1 ha
    refine lw_le.2 ?_
    rw [test_eq hE h h2, test_eq hT h (h1.trans h2)]
    exact ⟨h1, h2⟩
  exact fun r a b t h => ⟨key r a b t h, key r b a t h.symm⟩

/-- The least later value of the first tests. -/
def mn (T : OwnTest) (E : ℕ → OwnTest) : ℕ → OwnTest
  | 0 => lw T (E 0)
  | n + 1 => fun r a => min (mn T E n r a) (lw T (E (n + 1)) r a)

variable {T : OwnTest} {E : ℕ → OwnTest}

theorem mn_valid (hT : T.valid) (hE : ∀ m, (E m).valid) : ∀ n, (mn T E n).valid := by
  intro n
  induction n with
  | zero => exact lw_valid hT (hE 0)
  | succ n ih =>
    have h1 := lw_valid hT (hE (n + 1))
    refine ⟨Measurable.min ih.1 h1.1, fun r a b t h => ?_⟩
    exact min_le_iff.trans ((or_congr (ih.2 r a b t h) (h1.2 r a b t h)).trans min_le_iff.symm)

theorem le_lw (r : SwitchRecord) (a : Stage) (E : OwnTest) : T r a ≤ lw T E r a := by
  unfold lw
  by_cases h : T r a ≤ E r a
  · rw [ite_eq_left h]; exact h
  · rw [ite_eq_right h]; exact le_top

theorem le_mn (n : ℕ) (r : SwitchRecord) (a : Stage) : T r a ≤ mn T E n r a := by
  induction n with
  | zero => exact le_lw r a _
  | succ n ih => exact le_min ih (le_lw r a _)

theorem lw_spec {F : OwnTest} {r : SwitchRecord} {a : Stage} (h : lw T F r a < ⊤) :
    lw T F r a = F r a := by
  unfold lw at h ⊢
  by_cases h1 : T r a ≤ F r a
  · rw [ite_eq_left h1]
  · rw [ite_eq_right h1] at h; exact absurd h (lt_irrefl _)

theorem mn_spec {n : ℕ} {r : SwitchRecord} {a : Stage} (h : mn T E n r a < ⊤) :
    ∃ m, mn T E n r a = E m r a := by
  induction n with
  | zero => exact ⟨0, lw_spec h⟩
  | succ n ih =>
    show ∃ m, min _ _ = _
    rcases le_total (mn T E n r a) (lw T (E (n + 1)) r a) with h1 | h1
    · have h2 : mn T E (n + 1) r a = mn T E n r a := min_eq_left h1
      rw [h2] at h
      obtain ⟨m, hm⟩ := ih h
      exact ⟨m, (min_eq_left h1).trans hm⟩
    · have h2 : mn T E (n + 1) r a = lw T (E (n + 1)) r a := min_eq_right h1
      rw [h2] at h
      exact ⟨n + 1, (min_eq_right h1).trans (lw_spec h)⟩

theorem mn_le {m : ℕ} {r : SwitchRecord} {a : Stage} (h : T r a ≤ E m r a) :
    ∀ n, m ≤ n → mn T E n r a ≤ E m r a := by
  have h1 : lw T (E m) r a = E m r a := by unfold lw; rw [ite_eq_left h]
  intro n hn
  induction n with
  | zero =>
    obtain rfl : m = 0 := Nat.le_zero.1 hn
    exact h1.le
  | succ n ih =>
    rcases Nat.lt_or_ge n m with h2 | h2
    · obtain rfl : m = n + 1 := le_antisymm hn h2
      exact (min_le_right _ _).trans h1.le
    · exact (min_le_left _ _).trans (ih h2)

theorem mn_tendsto {r : SwitchRecord} {a : Stage} (hl : T r a < a.life)
    (hd : ∀ v, T r a < v → v ≤ a.life → ∃ m, E m r a ∈ Ioo (T r a) v) :
    Tendsto (fun n => mn T E n r a) atTop (𝓝 (T r a)) := by
  refine tendsto_order.2 ⟨fun l h1 => Eventually.of_forall fun n => h1.trans_le (le_mn n r a),
    fun v h1 => ?_⟩
  obtain ⟨m, hm⟩ := hd (min v a.life) (lt_min h1 hl) (min_le_right _ _)
  filter_upwards [eventually_ge_atTop m] with n hn
  exact (mn_le hm.1.le n hn).trans_lt (hm.2.trans_le (min_le_left _ _))

/-! ### Families -/

variable {k : ℝ} {b : Steps} {x₀ : ℝ} {u : List Switch} {θ : ℝ}

/-- Tests with the same value give the same cut. -/
theorem same_cut {c : SwitchState} {T T' : OwnTest}
    (h : T c.record (c.strand k θ) = T' c.record (c.strand k θ)) :
    (c.available k (θ, T) ↔ c.available k (θ, T')) ∧ cut c k (θ, T) = cut c k (θ, T') := by
  constructor
  · show (_ ∧ 0 < T c.record (c.strand k θ) ∧ T c.record (c.strand k θ) < _ ∧
      (c.strand k θ).η (T c.record (c.strand k θ)).toNNReal ∈ _) ↔ _
    rw [h]
    exact Iff.rfl
  · have h1 : tm c k (θ, T) = tm c k (θ, T') := congrArg ENNReal.toNNReal h
    unfold cut
    rw [h1]

/-- **Replacing the first time by a family of times.** -/
theorem limit_family (hk : flowing k) (hb : b.valid) (hu : ∀ i ∈ u, OwnTest.valid i.2) (hT : T.valid)
    (hE : ∀ m, (E m).valid)
    (hd : ∀ᵐ ω ∂b.law, ω ∈ AV k b x₀ u → (ct k b x₀ u ω).available k (θ, T) →
      ∀ v, T (ct k b x₀ u ω).record ((ct k b x₀ u ω).strand k θ) < v →
        v ≤ ((ct k b x₀ u ω).strand k θ).life →
        ∃ m, E m (ct k b x₀ u ω).record ((ct k b x₀ u ω).strand k θ) ∈
          Ioo (T (ct k b x₀ u ω).record ((ct k b x₀ u ω).strand k θ)) v)
    (l : List (ℝ × ℝ≥0)) (hs : sm k θ l) :
    ∀ᵐ ω ∂b.law, ω ∈ AV k b x₀ (u ++ (θ, T) :: cs l) →
      tip (ct k b x₀ (u ++ (θ, T) :: cs l) ω) ∈
        closure {z | ∃ m, ω ∈ AV k b x₀ (u ++ (θ, E m) :: cs l) ∧
          z = tip (ct k b x₀ (u ++ (θ, E m) :: cs l) ω)} := by
  have h1 := limit_first (Tn := mn T E) hk hb hu hT (mn_valid hT hE) (fun n r a => le_mn n r a)
    (hd.mono fun ω h1 h2 h3 => mn_tendsto h3.2.2.1 (h1 h2 h3)) l hs
  filter_upwards [h1] with ω h2 hω
  refine closure_mono ?_ (h2 hω)
  rintro _ ⟨n, h3, rfl⟩
  obtain ⟨h4, h5⟩ := mem_mid.1 h3
  obtain ⟨h6, h7⟩ := mem_snoc.1 h4
  obtain ⟨m, hm⟩ := mn_spec (T := T) (E := E) (n := n) (lt_of_lt_of_le h7.2.2.1 le_top)
  obtain ⟨e1, e2⟩ := same_cut (k := k) (θ := θ) (T' := E m) hm
  have h8 := e1.1 h7
  refine ⟨m, mem_mid.2 ⟨mem_snoc.2 ⟨h6, h8⟩, ?_⟩, ?_⟩
  · rw [← e2]; exact h5
  · rw [ct_mid h7, ct_mid h8, e2]

end IGBlueprint.Lib.N40_1Fin
