import IGBlueprint.Lib.N51_2FinLdr
import IGBlueprint.Lib.N51_2FinLvm

/-!
# Node 51.2: high levels are rare, uniformly in the number of targets

`decay`: a finite family of random curves with the estimate for one more level.  The probability that one of them reaches level `m + n` with a
cut at level `m` which meets both sides of its target is at most `2 ^ (m + 1) / 2 ^ n`, for any number of targets.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal Classical

namespace IGBlueprint.Lib.N51_2Fin

open IGBlueprint IGBlueprint.Lib

variable {ι : Type}

/-- The curves which meet both sides of `p` in the arc from `l` to `u`. -/
def Bo (χ : SphereMap) (l u p : ℝ) : Set Curve := {q | ¬ Disjoint q.trace (arc χ l p) ∧ ¬ Disjoint q.trace (arc χ p u)}

theorem measurable_Bo {χ : SphereMap} (h : Continuous χ) (l u p : ℝ) : MeasurableSet (Bo χ l u p) :=
  (measurable_disj (isClosed_arc h l p)).compl.inter (measurable_disj (isClosed_arc h p u)).compl

theorem measurable_AR [Finite ι] {χ : SphereMap} (h : Continuous χ) (x : ι → ℝ) (i : ι) : MeasurableSet (AR χ x i) := by
  have e : AR χ x i = ⋂ j, {q | x i < x j → ¬ Disjoint q.trace (Ar χ x (i, j))} := by ext q; simp only [mem_iInter]; rfl
  rw [e]
  refine MeasurableSet.iInter fun j => ?_
  by_cases hj : x i < x j
  · convert (measurable_disj (isClosed_arc h (min (x i) (x j)) (max (x i) (x j)))).compl using 1
    ext q; exact ⟨fun h1 => h1 hj, fun h1 _ => h1⟩
  · convert MeasurableSet.univ
    exact eq_univ_of_forall fun q h1 => absurd h1 hj

theorem measurable_AL [Finite ι] {χ : SphereMap} (h : Continuous χ) (x : ι → ℝ) (i : ι) : MeasurableSet (AL χ x i) := by
  have e : AL χ x i = ⋂ j, {q | x j < x i → ¬ Disjoint q.trace (Ar χ x (i, j))} := by ext q; simp only [mem_iInter]; rfl
  rw [e]
  refine MeasurableSet.iInter fun j => ?_
  by_cases hj : x j < x i
  · convert (measurable_disj (isClosed_arc h (min (x i) (x j)) (max (x i) (x j)))).compl using 1
    ext q; exact ⟨fun h1 => h1 hj, fun h1 _ => h1⟩
  · convert MeasurableSet.univ
    exact eq_univ_of_forall fun q h1 => absurd h1 hj

/-- The number of indices with a property. -/
def cnt [Fintype ι] (P : ι → Prop) : ℕ := (Finset.univ.filter P).card

theorem cnt_eq [Fintype ι] (P : ι → Prop) [DecidablePred P] : (Finset.univ.filter P).card = cnt P := by
  unfold cnt
  congr

theorem cnt_ind [Fintype ι] {Ω : Type*} (S : Ω → ι → Prop) (g : Ω) :
    (cnt (S g) : ℝ≥0∞) = ∑ i, ({g | S g i} : Set Ω).indicator 1 g := by
  unfold cnt
  rw [Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : S g i
  · rw [ite_eq_left h, indicator_of_mem (show g ∈ {g | S g i} from h)]; rfl
  · rw [ite_eq_right h, indicator_of_notMem (show g ∉ {g | S g i} from h)]

theorem measurable_cnt [Fintype ι] {Ω : Type*} [MeasurableSpace Ω] {S : Ω → ι → Prop} (hS : ∀ i, MeasurableSet {g | S g i}) :
    Measurable fun g => (cnt (S g) : ℝ≥0∞) := by
  simp only [cnt_ind S]
  exact Finset.measurable_fun_sum _ fun i _ => measurable_one.indicator (hS i)

theorem count_int [Fintype ι] {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {S : Ω → ι → Prop} (hS : ∀ i, MeasurableSet {g | S g i}) :
    ∑ i, μ {g | S g i} = ∫⁻ g, (cnt (S g) : ℝ≥0∞) ∂μ := by
  simp only [cnt_ind S]
  rw [lintegral_finsetSum _ fun i _ => measurable_one.indicator (hS i)]
  exact Finset.sum_congr rfl fun i _ => (lintegral_indicator_one (hS i)).symm

/-- The property to meet both sides passes to the other targets of a group. -/
theorem Fam.both [Finite ι] {χ : SphereMap} {F : Set Sph} {x : ι → ℝ} {T : ι → Curve} (H : Fam χ F x T) {l u : ℝ} {m k : ℕ}
    (hmk : m ≤ k) {i j : ι} (h : same χ F x T k i j) (hb : cut F (Ar χ x) m (T i) ∈ Bo χ l u (x i)) :
    cut F (Ar χ x) m (T j) ∈ Bo χ l u (x j) := by
  have h1 := H.down hmk h
  rw [(H.cut_eq h1).2]
  have hd := h1.2
  have key : ∀ {y z : ℝ}, (∀ s ∈ Icc y z, s ∈ uIcc (x i) (x j) ∨ s ∈ Icc l (x j)) → ¬ Disjoint (cut F (Ar χ x) m (T i)).trace (arc χ y z) →
      ¬ Disjoint (cut F (Ar χ x) m (T i)).trace (arc χ l (x j)) := by
    intro y z hs h2
    obtain ⟨q, hq, s, h3, h4⟩ := not_disjoint_iff.1 h2
    rcases hs s h3 with h5 | h5
    · exact absurd ⟨s, h5, h4⟩ (disjoint_left.1 hd hq)
    · exact not_disjoint_iff.2 ⟨q, hq, s, h5, h4⟩
  have key' : ∀ {y z : ℝ}, (∀ s ∈ Icc y z, s ∈ uIcc (x i) (x j) ∨ s ∈ Icc (x j) u) → ¬ Disjoint (cut F (Ar χ x) m (T i)).trace (arc χ y z) →
      ¬ Disjoint (cut F (Ar χ x) m (T i)).trace (arc χ (x j) u) := by
    intro y z hs h2
    obtain ⟨q, hq, s, h3, h4⟩ := not_disjoint_iff.1 h2
    rcases hs s h3 with h5 | h5
    · exact absurd ⟨s, h5, h4⟩ (disjoint_left.1 hd hq)
    · exact not_disjoint_iff.2 ⟨q, hq, s, h5, h4⟩
  refine ⟨key (fun s hs => ?_) hb.1, key' (fun s hs => ?_) hb.2⟩
  · by_cases h2 : s ≤ x j
    · exact Or.inr ⟨hs.1, h2⟩
    · exact Or.inl (mem_uIcc.2 (Or.inr ⟨(not_le.1 h2).le, hs.2⟩))
  · by_cases h2 : x j ≤ s
    · exact Or.inr ⟨h2, hs.2⟩
    · exact Or.inl (mem_uIcc.2 (Or.inl ⟨hs.1, (not_le.1 h2).le⟩))

section Decay
variable [Fintype ι] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {χ : SphereMap} {F : Set Sph} {x : ι → ℝ}
  {T : ι → Ω → Curve} {l u : ℝ}

/-- The leaders on the right, and on the left, with a cut at level `m` which meets both sides. -/
def SR (χ : SphereMap) (F : Set Sph) (x : ι → ℝ) (T : ι → Ω → Curve) (l u : ℝ) (m k : ℕ) (i : ι) : Set Ω :=
  {g | RL χ F x (fun i => T i g) k i ∧ cut F (Ar χ x) m (T i g) ∈ Bo χ l u (x i)}

def SL (χ : SphereMap) (F : Set Sph) (x : ι → ℝ) (T : ι → Ω → Curve) (l u : ℝ) (m k : ℕ) (i : ι) : Set Ω :=
  {g | LL χ F x (fun i => T i g) k i ∧ cut F (Ar χ x) m (T i g) ∈ Bo χ l u (x i)}

theorem decay (hTm : ∀ i, Measurable (T i)) (hχ : Continuous χ) (hF : IsClosed F) (hd : ∀ a, Disjoint (Ar χ x a) F)
    (hfam : ∀ᵐ g ∂μ, Fam χ F x fun i => T i g)
    (hstep : ∀ (i : ι) (k : ℕ) (A : Set Curve), MeasurableSet A → A ⊆ Bo χ l u (x i) →
      μ {g | reach F (Ar χ x) (k + 1) (T i g) ∧ cut F (Ar χ x) k (T i g) ∈ A} ≤
        ENNReal.ofReal (1 / 4) * μ {g | reach F (Ar χ x) k (T i g) ∧ cut F (Ar χ x) k (T i g) ∈ A}) (m n : ℕ) :
    μ {g | ∃ i, reach F (Ar χ x) (m + n) (T i g) ∧ cut F (Ar χ x) m (T i g) ∈ Bo χ l u (x i)} ≤ 2 ^ (m + 1) * ENNReal.ofReal (1 / 2) ^ n := by
  have hQ : ∀ a, IsClosed (Ar χ x a) := fun a => isClosed_arc hχ _ _
  have hcut : ∀ (k : ℕ) (i : ι), Measurable fun g => cut F (Ar χ x) k (T i g) := fun k i => (measurable_cut hF hQ k).comp (hTm i)
  have hBo : ∀ i, MeasurableSet {g | cut F (Ar χ x) m (T i g) ∈ Bo χ l u (x i)} := fun i => hcut m i (measurable_Bo hχ l u (x i))
  have mR : ∀ k i, MeasurableSet (SR χ F x T l u m k i) := fun k i => (hTm i (measurable_lvl hF hQ k (measurable_AR hχ x i))).inter (hBo i)
  have mL : ∀ k i, MeasurableSet (SL χ F x T l u m k i) := fun k i => (hTm i (measurable_lvl hF hQ k (measurable_AL hχ x i))).inter (hBo i)
  have mr : ∀ k i, MeasurableSet {g | reach F (Ar χ x) k (T i g)} := fun k i => hTm i (measurable_reach hF hQ k)
  -- the estimate for the leaders
  have hAs : ∀ (k : ℕ), m ≤ k → ∀ (i : ι) (A : Set Curve), MeasurableSet A →
      μ {g | reach F (Ar χ x) (k + 1) (T i g) ∧ (reach F (Ar χ x) k (T i g) ∧ cut F (Ar χ x) k (T i g) ∈ A) ∧ cut F (Ar χ x) m (T i g) ∈ Bo χ l u (x i)} ≤
        ENNReal.ofReal (1 / 4) * μ {g | (reach F (Ar χ x) k (T i g) ∧ cut F (Ar χ x) k (T i g) ∈ A) ∧ cut F (Ar χ x) m (T i g) ∈ Bo χ l u (x i)} := by
    intro k hk i A hA
    have hA' : MeasurableSet (A ∩ {q | cut F (Ar χ x) m q ∈ Bo χ l u (x i)}) := hA.inter (measurable_cut hF hQ m (measurable_Bo hχ l u (x i)))
    have h1 := hstep i k _ hA' (by
      rintro q ⟨_, h2⟩
      have h3 : (cut F (Ar χ x) m q).trace ⊆ q.trace := N49_3Fin.trace_prefix ⟨_, lev_mem m q, rfl⟩
      exact ⟨fun h => h2.1 (h.mono_left h3), fun h => h2.2 (h.mono_left h3)⟩)
    have e : ∀ g, reach F (Ar χ x) k (T i g) → cut F (Ar χ x) m (cut F (Ar χ x) k (T i g)) = cut F (Ar χ x) m (T i g) := fun g hg =>
      ((lev_prefix hF hQ hd ⟨_, lev_mem k (T i g), rfl⟩ (cut_cut hF hQ hk hg).1).2).symm
    refine (measure_mono ?_).trans (h1.trans (mul_le_mul_right (measure_mono ?_) _))
    · rintro g ⟨h2, ⟨h3, h4⟩, h5⟩
      refine ⟨h2, h4, ?_⟩
      show cut F (Ar χ x) m (cut F (Ar χ x) k (T i g)) ∈ Bo χ l u (x i)
      rw [e g h3]; exact h5
    · rintro g ⟨h2, h3, h4⟩
      refine ⟨⟨h2, h3⟩, ?_⟩
      have h4 : cut F (Ar χ x) m (cut F (Ar χ x) k (T i g)) ∈ Bo χ l u (x i) := h4
      rw [e g h2] at h4; exact h4
  -- the sums
  set a : ℕ → ℝ≥0∞ := fun k => ∑ i, μ (SR χ F x T l u m k i) + ∑ i, μ (SL χ F x T l u m k i) with ha
  have hq : ENNReal.ofReal (1 / 4) + ENNReal.ofReal (1 / 4) = ENNReal.ofReal (1 / 2) := by
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  have h0 : a m ≤ 2 ^ (m + 1) := by
    have h1 : ∀ᵐ g ∂μ, (cnt (fun i => g ∈ SR χ F x T l u m m i) : ℝ≥0∞) + cnt (fun i => g ∈ SL χ F x T l u m m i) ≤ 2 ^ (m + 1) := by
      filter_upwards [hfam] with g hg
      have h2 := hg.count_le m
      rw [cnt_eq, cnt_eq] at h2
      have h3 : cnt (fun i => g ∈ SR χ F x T l u m m i) ≤ cnt (fun i => RL χ F x (fun i => T i g) m i) :=
        Finset.card_le_card (Finset.monotone_filter_right _ fun i _ h => h.1)
      have h4 : cnt (fun i => g ∈ SL χ F x T l u m m i) ≤ cnt (fun i => LL χ F x (fun i => T i g) m i) :=
        Finset.card_le_card (Finset.monotone_filter_right _ fun i _ h => h.1)
      exact_mod_cast (add_le_add h3 h4).trans h2
    have e3 : a m = ∫⁻ g, (cnt (fun i => g ∈ SR χ F x T l u m m i) : ℝ≥0∞) ∂μ + ∫⁻ g, (cnt (fun i => g ∈ SL χ F x T l u m m i) : ℝ≥0∞) ∂μ := by
      rw [← count_int μ (S := fun g i => g ∈ SR χ F x T l u m m i) (mR m), ← count_int μ (S := fun g i => g ∈ SL χ F x T l u m m i) (mL m)]
      rfl
    rw [e3]
    refine (le_lintegral_add _ _).trans ((lintegral_mono_ae h1).trans ?_)
    rw [lintegral_const, measure_univ, mul_one]
  have hs : ∀ k, m ≤ k → a (k + 1) ≤ ENNReal.ofReal (1 / 2) * a k := by
    intro k hk
    -- one kind of leaders of the next level
    have one : ∀ (P : Ω → ι → Prop), (∀ i, MeasurableSet {g | P g i ∧ cut F (Ar χ x) m (T i g) ∈ Bo χ l u (x i)}) →
        (∀ᵐ g ∂μ, (∀ i, P g i → reach F (Ar χ x) (k + 1) (T i g)) ∧
          ∀ i j, P g i → P g j → same χ F x (fun i => T i g) (k + 1) i j → i = j) →
        ∑ i, μ {g | P g i ∧ cut F (Ar χ x) m (T i g) ∈ Bo χ l u (x i)} ≤ ENNReal.ofReal (1 / 4) * a k := by
      intro P hPm hP
      have m1 : ∀ i, MeasurableSet {g | reach F (Ar χ x) (k + 1) (T i g) ∧ g ∈ SR χ F x T l u m k i} := fun i => (mr (k + 1) i).inter (mR k i)
      have m2 : ∀ i, MeasurableSet {g | reach F (Ar χ x) (k + 1) (T i g) ∧ g ∈ SL χ F x T l u m k i} := fun i => (mr (k + 1) i).inter (mL k i)
      have h1 : ∑ i, μ {g | P g i ∧ cut F (Ar χ x) m (T i g) ∈ Bo χ l u (x i)} ≤
          ∑ i, μ {g | reach F (Ar χ x) (k + 1) (T i g) ∧ g ∈ SR χ F x T l u m k i} +
          ∑ i, μ {g | reach F (Ar χ x) (k + 1) (T i g) ∧ g ∈ SL χ F x T l u m k i} := by
        have q1 := count_int μ (S := fun g i => P g i ∧ cut F (Ar χ x) m (T i g) ∈ Bo χ l u (x i)) hPm
        have q2 := count_int μ (S := fun g i => reach F (Ar χ x) (k + 1) (T i g) ∧ g ∈ SR χ F x T l u m k i) m1
        have q3 := count_int μ (S := fun g i => reach F (Ar χ x) (k + 1) (T i g) ∧ g ∈ SL χ F x T l u m k i) m2
        rw [q1, q2, q3, ← lintegral_add_left (measurable_cnt m1)]
        refine lintegral_mono_ae ?_
        filter_upwards [hfam, hP] with g hg hPg
        have h2 := hg.count_step (k := k) (B := fun i => cut F (Ar χ x) m (T i g) ∈ Bo χ l u (x i))
          (fun i j h hb => hg.both (hk.trans (Nat.le_succ k)) h hb) (P := P g) hPg.1 hPg.2
        rw [cnt_eq, cnt_eq, cnt_eq] at h2
        have e1 : cnt (fun i => reach F (Ar χ x) (k + 1) (T i g) ∧ g ∈ SR χ F x T l u m k i) =
            cnt fun i => (reach F (Ar χ x) (k + 1) (T i g) ∧ RL χ F x (fun i => T i g) k i) ∧ cut F (Ar χ x) m (T i g) ∈ Bo χ l u (x i) :=
          congrArg cnt (funext fun i => propext and_assoc.symm)
        have e2 : cnt (fun i => reach F (Ar χ x) (k + 1) (T i g) ∧ g ∈ SL χ F x T l u m k i) =
            cnt fun i => (reach F (Ar χ x) (k + 1) (T i g) ∧ LL χ F x (fun i => T i g) k i) ∧ cut F (Ar χ x) m (T i g) ∈ Bo χ l u (x i) :=
          congrArg cnt (funext fun i => propext and_assoc.symm)
        rw [e1, e2]
        exact_mod_cast h2
      refine h1.trans ?_
      show _ ≤ ENNReal.ofReal (1 / 4) * (∑ i, μ (SR χ F x T l u m k i) + ∑ i, μ (SL χ F x T l u m k i))
      rw [mul_add, Finset.mul_sum, Finset.mul_sum]
      exact add_le_add (Finset.sum_le_sum fun i _ => hAs k hk i _ (measurable_AR hχ x i))
        (Finset.sum_le_sum fun i _ => hAs k hk i _ (measurable_AL hχ x i))
    show ∑ i, μ (SR χ F x T l u m (k + 1) i) + ∑ i, μ (SL χ F x T l u m (k + 1) i) ≤ _
    rw [← hq, add_mul]
    refine add_le_add (one (fun g i => RL χ F x (fun i => T i g) (k + 1) i) (mR (k + 1)) ?_)
      (one (fun g i => LL χ F x (fun i => T i g) (k + 1) i) (mL (k + 1)) ?_)
    · filter_upwards [hfam] with g hg
      exact ⟨fun i h => h.1, fun i j hi hj h => hg.right_uniq hi hj h⟩
    · filter_upwards [hfam] with g hg
      exact ⟨fun i h => h.1, fun i j hi hj h => hg.left_uniq hi hj h⟩
  have hn : a (m + n) ≤ 2 ^ (m + 1) * ENNReal.ofReal (1 / 2) ^ n := by
    induction n with
    | zero => simpa using h0
    | succ n ih =>
      refine (hs (m + n) (Nat.le_add_right _ _)).trans ?_
      calc _ ≤ ENNReal.ofReal (1 / 2) * (2 ^ (m + 1) * ENNReal.ofReal (1 / 2) ^ n) := mul_le_mul_right ih _
        _ = _ := by rw [pow_succ]; ring
  refine le_trans ?_ hn
  -- a curve of level `m + n` gives a leader
  calc μ {g | ∃ i, reach F (Ar χ x) (m + n) (T i g) ∧ cut F (Ar χ x) m (T i g) ∈ Bo χ l u (x i)} ≤ μ (⋃ i, SR χ F x T l u m (m + n) i) := by
        refine measure_mono_ae ?_
        filter_upwards [hfam] with g hg h
        obtain ⟨i, h1, h2⟩ := h
        obtain ⟨j, h3, _, h4⟩ := hg.exists_right h1
        exact mem_iUnion.2 ⟨j, h4, hg.both (Nat.le_add_right _ _) h3 h2⟩
    _ ≤ ∑ i, μ (SR χ F x T l u m (m + n) i) := by
        exact measure_iUnion_fintype_le _ _
    _ ≤ a (m + n) := le_self_add

end Decay

end IGBlueprint.Lib.N51_2Fin
