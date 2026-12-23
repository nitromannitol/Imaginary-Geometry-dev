import IGBlueprint.Lib.N9_4FinBal
import IGBlueprint.Lib.N9_4FinDcn
import IGBlueprint.Lib.N8_4Fin

/-!
# Node 9.4: balance of the signed law

`bal_lim`: balance passes to the limit when the changes of one wall escape. `ok_all`: the signed law of every
two-wall profile is finite, balanced and stationary, by induction on the number of negative ends.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal BoundedContinuousFunction

namespace IGBlueprint.Lib.N9_4Fin

open IGBlueprint IGBlueprint.Lib.N7_2Fin

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

theorem int_le {X : Type} [MeasurableSpace X] {ν : Measure X} [IsProbabilityMeasure ν] {f : X → ℝ} {C : ℝ}
    (h : ∀ᵐ x ∂ν, |f x| ≤ C) : |∫ x, f x ∂ν| ≤ C := by
  have := norm_integral_le_of_norm_le_const (μ := ν) (f := f) h
  simpa using this

variable {k : ℝ} {p : Profile}

/-- The limit of node 8.2, on both sides. -/
abbrev HTop (k : ℝ) : Prop := ∀ (s : Side) (M : Curve), Middle M → ∀ (u : Wall), u.valid → u.top < 0 →
  ∀ b : ℕ → ℝ, (∀ n, 0 < b n ∧ ∀ i, u.pos i < b n) → Tendsto b atTop atTop →
    u.shieldLimit (fun n => u.changeTop (b n)) k s M

/-- Finite, balanced and stationary. -/
structure Ok (k : ℝ) (p : Profile) : Prop where
  fin : p.weighted k univ < ⊤
  bal : Bal k p (p.Q k)
  stat : p.stationary k (p.Q k)

theorem Q_mid (hk : ordinary k) (hp : p.valid) (h1 : p.one = none) (hf : p.weighted k univ < ⊤) :
    ∀ᵐ M ∂p.Q k, Middle M :=
  (Q_facts hk hp hf).2.1.ae_le ((ref_good hk hp h1).mono fun _ hc => hc.1)

theorem Ok.mk' (hk : ordinary k) (hp : p.valid) (h1 : p.one = none) (hf : p.weighted k univ < ⊤)
    (hb : Bal k p (p.Q k)) : Ok k p := by
  have := (Q_facts hk hp hf).1
  exact ⟨hf, hb, stat_of_bal hk hp h1 (Q_mid hk hp h1 hf) hb⟩

/-- **Balance passes to the limit** when the changes of one wall escape. -/
theorem bal_lim (h74 : H74) (hk : ordinary k) (hp : p.valid) (h1 : p.one = none) {a b : ℕ → Side → ℝ}
    (hs : p.shrinking a b) {fb ft : Side → Bool} (hO : ∀ n, Ok k (pmend p fb ft (a n) (b n))) {s₀ : Side}
    (ho : fb s₀.opp = false ∧ ft s₀.opp = false)
    (hsl : ∀ M, Middle M → (p.wall s₀).shieldLimit (fun n => (pmend p fb ft (a n) (b n)).wall s₀) k s₀ M) :
    Ok k p := by
  obtain ⟨hf, hset⟩ := change_lim h74 hk hp h1 hs fb ft (fun n => (hO n).fin) fun n => (hO n).stat
  refine Ok.mk' hk hp h1 hf fun F h => ?_
  have hv : ∀ n, (pmend p fb ft (a n) (b n)).valid := fun n => pmend_valid hp (hs.1 n)
  have hr : ∀ n, (pmend p fb ft (a n) (b n)).reference k = p.reference k := fun n => ref_pmend hk.1 hp h1 (hs.1 n)
  have hw : ∀ n, (pmend p fb ft (a n) (b n)).wall s₀.opp = p.wall s₀.opp := fun n => by
    simp [pmend, mend, ho.1, ho.2]
  have hP := ref_prob hk.1 hp
  have hM : ∀ᵐ M ∂p.reference k, Middle M := (ref_good hk hp h1).mono fun _ hc => hc.1
  have q0 := Q_facts hk hp hf
  have qn := fun n => Q_facts hk (hv n) (hO n).fin
  have := q0.1
  have := fun n => (qn n).1
  have hac : ∀ n, (pmend p fb ft (a n) (b n)).Q k ≪ p.reference k := fun n => by rw [← hr n]; exact (qn n).2.1
  -- measurability of the two inner means under the reference law
  have hms : ∀ {q : Profile}, q.valid →
      AEMeasurable (fun M => ∫ W, F M * h (shields W) ∂wk k q M) (p.reference k) ∧
      AEMeasurable (fun M => ∫ W, ρI k F (shields W) * h (shields W) ∂wk k q M) (p.reference k) := fun {q} hq => by
    obtain ⟨L, hL, l1, l2, hG⟩ := exists_first hk (fam hk) hq hM
    obtain ⟨⟨a1, -⟩, a2, -⟩ := bal_sides hk l1 l2 hG F h
    exact ⟨a1, a2⟩
  -- bounds of the two inner means
  have hbd : ∀ {q : Profile}, q.valid → ∀ᵐ M ∂p.reference k,
      |∫ W, F M * h (shields W) ∂wk k q M| ≤ ‖F‖ * ‖h‖ ∧
      |∫ W, ρI k F (shields W) * h (shields W) ∂wk k q M| ≤ ‖F‖ * ‖h‖ := fun {q} hq => by
    filter_upwards [hM] with M hM
    have := wk_prob (fam hk) hq hM
    constructor
    · refine int_le (.of_forall fun W => ?_)
      rw [abs_mul]
      exact mul_le_mul (bcf_abs F _) (bcf_abs h _) (abs_nonneg _) (norm_nonneg _)
    · refine int_le ((wk_safe (fam hk) hq hM).mono fun W hW => ?_)
      rw [abs_mul]
      exact mul_le_mul (ρI_abs hk F (z := (M, shields W)) hW) (bcf_abs h _) (abs_nonneg _) (norm_nonneg _)
  have t1 := var_lim hac q0.2.1 hset (fun n => (hms (hv n)).1) (hms hp).1 (C := ‖F‖ * ‖h‖)
    (fun n => (hbd (hv n)).mono fun M hM => hM.1) (hM.mono fun M hM =>
      shK_lim hk hp hv hw hM (hsl M hM) (H := fun S => F M * h S)
        (continuous_const.mul h.continuous).continuousOn (C := ‖F‖ * ‖h‖) fun S _ => by
          rw [abs_mul]; exact mul_le_mul (bcf_abs F _) (bcf_abs h _) (abs_nonneg _) (norm_nonneg _))
  have t2 := var_lim hac q0.2.1 hset (fun n => (hms (hv n)).2) (hms hp).2 (C := ‖F‖ * ‖h‖)
    (fun n => (hbd (hv n)).mono fun M hM => hM.2) (hM.mono fun M hM =>
      shK_lim hk hp hv hw hM (hsl M hM) (H := fun S => ρI k F S * h S)
        ((ρI_cont hk F M).mul h.continuous.continuousOn) (C := ‖F‖ * ‖h‖) fun S hS => by
          rw [abs_mul]
          exact mul_le_mul (ρI_abs hk F (z := (M, S)) hS) (bcf_abs h _) (abs_nonneg _) (norm_nonneg _))
  exact tendsto_nhds_unique t1 (t2.congr fun n => ((hO n).bal F h).symm)

/-! ### Cuts -/

theorem exists_cut {u : Wall} (hu : u.valid) : ∃ a b : ℕ → ℝ, (∀ n, u.endCuts (a n) (b n)) ∧
    Tendsto a atTop (𝓝 0) ∧ Tendsto b atTop atTop := by
  obtain ⟨c, hc, h1⟩ : ∃ c : ℝ, 0 < c ∧ ∀ i, c ≤ u.pos i := by
    rcases isEmpty_or_nonempty u.Idx with h | h
    · exact ⟨1, one_pos, fun i => h.elim i⟩
    · obtain ⟨i, hi⟩ := Finite.exists_min u.pos
      exact ⟨u.pos i, hu.2 i, hi⟩
  obtain ⟨d, hd⟩ : ∃ d : ℝ, ∀ i, u.pos i ≤ d := by
    obtain ⟨d, hd⟩ := (finite_range u.pos).bddAbove
    exact ⟨d, fun i => hd (mem_range_self i)⟩
  have hn : ∀ n : ℕ, (0 : ℝ) < (n : ℝ) + 2 := fun n => by positivity
  refine ⟨fun n => c / (n + 2), fun n => max d c + (n + 1), fun n => ⟨div_pos hc (hn n), ?_, fun i => ⟨?_, ?_⟩⟩,
    ?_, ?_⟩
  · have h2 : c / (n + 2) ≤ c := div_le_self hc.le (by have : (0 : ℝ) ≤ n := n.cast_nonneg; linarith)
    have h3 := le_max_right d c
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    show c / (n + 2) < max d c + (n + 1)
    linarith
  · exact (div_lt_self hc (by have : (0 : ℝ) ≤ n := n.cast_nonneg; linarith)).trans_le (h1 i)
  · have h3 := le_max_left d c
    have h4 := hd i
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    show u.pos i < max d c + (n + 1)
    linarith
  · exact tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  · exact tendsto_const_nhds.add_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

theorem exists_shrink (hp : p.valid) : ∃ a b, p.shrinking a b := by
  choose a b h1 h2 h3 using fun s => exists_cut (hp.1 s)
  exact ⟨fun n s => a s n, fun n s => b s n, fun n s => h1 s n, fun s => ⟨h2 s, h3 s⟩⟩

/-! ### Normalizing proportional measures -/

theorem norm_prop {μ ν : Measure Curve} (h : proportional μ ν) : normalize μ = normalize ν := by
  obtain ⟨a, ha, rfl⟩ := h
  have ha0 : (a : ℝ≥0∞) ≠ 0 := by simpa using ha.ne'
  have ha1 : (a : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
  show ((a : ℝ≥0∞) • ν univ)⁻¹ • ((a : ℝ≥0∞) • ν) = _
  unfold normalize
  rw [smul_smul, smul_eq_mul, ENNReal.mul_inv (.inl ha0) (.inl ha1), mul_right_comm, ENNReal.inv_mul_cancel ha0 ha1,
    one_mul]

/-- **Profiles without negative ends.** -/
theorem ok_ends (h74 : H74) (hk : ordinary k) (hp : p.valid) (h1 : p.one = none) (he : p.endsOK) :
    Ok k p ∧ p.ordinaryLaw k = p.Q k ∧ 0 < p.mass k := by
  obtain ⟨e1, e2, e3⟩ := part_ends hk hp he
  have e4 : p.ordinaryLaw k = p.Q k := (norm_prop e3).symm
  obtain ⟨-, h2, -⟩ := h74 k p hk hp he
  rw [e4] at h2
  exact ⟨Ok.mk' hk hp h1 e1 (bal_of hk hp h1 (Q_mid hk hp h1 e1) h2), e4, e2⟩

/-- The number of negative ends of a wall. -/
def negW (u : Wall) : ℕ := (if u.bottom < 0 then 1 else 0) + if u.top < 0 then 1 else 0

theorem changeTop_top (u : Wall) (b : ℝ) : (u.changeTop b).top = -u.top := by
  rw [top_eq, top_eq]
  simp only [Wall.changeTop, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, top_eq]
  ring

/-- **The signed law of a two-wall profile is finite, balanced and stationary.** -/
theorem ok_all (h74 : H74) (hk : ordinary k) (hT : HTop k) : ∀ (n : ℕ) (p : Profile), p.valid → p.one = none →
    negW (p.wall .left) + negW (p.wall .right) = n → Ok k p := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro p hp h1 hn
  by_cases he : p.endsOK
  · exact (ok_ends h74 hk hp h1 he).1
  obtain ⟨s, hs⟩ : ∃ s, (p.wall s).bottom < 0 ∨ (p.wall s).top < 0 := by
    by_contra hcon
    push Not at hcon
    exact he fun s _ => hcon s
  obtain ⟨a, b, hab⟩ := exists_shrink hp
  have hv : ∀ fb ft n, (pmend p fb ft (a n) (b n)).valid := fun fb ft n => pmend_valid hp (hab.1 n)
  have key : ∀ q : Profile, q.valid → q.one = none → q.wall s.opp = p.wall s.opp →
      negW (q.wall s) < negW (p.wall s) → Ok k q := fun q hq hq1 h2 h3 => by
    refine ih _ ?_ q hq hq1 rfl
    rw [← hn]
    cases s
    · have : q.wall .right = p.wall .right := h2
      rw [this]; omega
    · have : q.wall .left = p.wall .left := h2
      rw [this]; omega
  have so : s.opp ≠ s := by cases s <;> simp [Side.opp]
  by_cases hb : (p.wall s).bottom < 0
  · have hw : ∀ n, (pmend p (fun t => decide (t = s)) (fun _ => false) (a n) (b n)).wall s =
        (p.wall s).changeBottom (a n s) := fun n => by simp [pmend, mend]
    refine bal_lim h74 hk hp h1 hab (fb := fun t => decide (t = s)) (ft := fun _ => false) (fun n => ?_) (s₀ := s)
      ⟨by simp [so], rfl⟩ fun M hM => ?_
    · refine key _ (hv _ _ n) h1 (by simp [pmend, mend, so]) ?_
      rw [hw]
      unfold negW
      rw [changeBottom_top, show ((p.wall s).changeBottom (a n s)).bottom = -(p.wall s).bottom from rfl,
        ite_eq_right (show ¬ -(p.wall s).bottom < 0 by linarith), ite_eq_left hb]
      omega
    · simp only [hw]
      exact N8_4Fin.shield_bottom ((fam hk).base s) hk hM (hp.1 s) hb
        (fun n => ⟨(hab.1 n s).1, (steps_cut (hab.1 n s)).1⟩) (hab.2 s).1
  · have ht := hs.resolve_left hb
    have hw : ∀ n, (pmend p (fun _ => false) (fun t => decide (t = s)) (a n) (b n)).wall s =
        (p.wall s).changeTop (b n s) := fun n => by simp [pmend, mend]
    refine bal_lim h74 hk hp h1 hab (fb := fun _ => false) (ft := fun t => decide (t = s)) (fun n => ?_) (s₀ := s)
      ⟨rfl, by simp [so]⟩ fun M hM => ?_
    · refine key _ (hv _ _ n) h1 (by simp [pmend, mend, so]) ?_
      rw [hw]
      unfold negW
      rw [changeTop_top, show ((p.wall s).changeTop (b n s)).bottom = (p.wall s).bottom from rfl,
        ite_eq_right (show ¬ -(p.wall s).top < 0 by linarith), ite_eq_left ht]
      omega
    · simp only [hw]
      exact hT s M hM _ (hp.1 s) ht _ (fun n => ⟨(hab.1 n s).1.trans (hab.1 n s).2.1, fun i =>
        ((hab.1 n s).2.2 i).2⟩) (hab.2 s).2

/-- **The signed law is finite, balanced and stationary.** -/
theorem ok (h74 : H74) (hk : ordinary k) (hT : HTop k) (hp : p.valid) (h1 : p.one = none) : Ok k p :=
  ok_all h74 hk hT _ p hp h1 rfl

end IGBlueprint.Lib.N9_4Fin
