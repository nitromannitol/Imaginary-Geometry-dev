import Mathlib

/-!
# Crossings of a path in continuous time

The number of crossings of `[a, b]` before the time `t`, read at rational times. It is
nondecreasing in `t`, measurable from the values before `t`, finite for a continuous path, and if
it stays bounded for all rational `a < b`, a bounded path has a limit.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.PrintedIV

def ratTime (i : ℕ) : ℝ≥0 := Real.toNNReal (((Denumerable.eqv ℚ).symm i : ℚ) : ℝ)

theorem exists_ratTime {s u : ℝ≥0} (h : s < u) : ∃ i, s < ratTime i ∧ ratTime i < u := by
  have h' : (s : ℝ≥0∞) < (u : ℝ≥0∞) := ENNReal.coe_lt_coe.2 h
  obtain ⟨r, _, h1, h2⟩ := ENNReal.lt_iff_exists_rat_btwn.1 h'
  refine ⟨Denumerable.eqv ℚ r, ?_⟩
  have e : ratTime (Denumerable.eqv ℚ r) = Real.toNNReal (r : ℝ) := by
    simp only [ratTime, Equiv.symm_apply_apply]
  rw [e]
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

/-- `n` crossings from below `a` to above `b` at rational times before `t`. -/
def HasCrossings (w : ℝ≥0 → ℝ) (a b : ℝ) (t : ℝ≥0) (n : ℕ) : Prop :=
  ∃ s : Fin (2 * n) → ℕ, (StrictMono fun k => ratTime (s k)) ∧ (∀ k, ratTime (s k) < t) ∧
    ∀ k : Fin (2 * n), if Even (k : ℕ) then w (ratTime (s k)) < a else b < w (ratTime (s k))

def crossCount (w : ℝ≥0 → ℝ) (a b : ℝ) (t : ℝ≥0) : ℝ≥0∞ :=
  ⨆ n, ⨆ _ : HasCrossings w a b t n, (n : ℝ≥0∞)

theorem crossCount_mono (w : ℝ≥0 → ℝ) (a b : ℝ) : Monotone (crossCount w a b) := by
  intro t u htu
  refine iSup_mono fun n => iSup_le fun h => ?_
  obtain ⟨s, h1, h2, h3⟩ := h
  exact le_iSup_of_le ⟨s, h1, fun k => lt_of_lt_of_le (h2 k) htu, h3⟩ le_rfl

theorem measurable_crossCount {Ω : Type*} [MeasurableSpace Ω] {w : ℝ≥0 → Ω → ℝ} (a b : ℝ)
    (t : ℝ≥0) (hw : ∀ s, s < t → Measurable (w s)) :
    Measurable fun ω => crossCount (fun s => w s ω) a b t := by
  classical
  refine Measurable.iSup fun n => ?_
  have hS : MeasurableSet {ω | HasCrossings (fun s => w s ω) a b t n} := by
    have e : {ω | HasCrossings (fun s => w s ω) a b t n} =
        ⋃ s : Fin (2 * n) → ℕ,
          ⋃ _ : (StrictMono fun k => ratTime (s k)) ∧ ∀ k, ratTime (s k) < t,
            ⋂ k : Fin (2 * n),
              {ω | if Even (k : ℕ) then w (ratTime (s k)) ω < a else b < w (ratTime (s k)) ω} := by
      ext ω
      simp only [HasCrossings, mem_setOf_eq, mem_iUnion, mem_iInter, exists_prop, and_assoc]
    rw [e]
    refine MeasurableSet.iUnion fun s => MeasurableSet.iUnion fun h =>
      MeasurableSet.iInter fun k => ?_
    by_cases hk : Even (k : ℕ)
    · simp only [if_pos hk]
      exact measurableSet_lt (hw _ (h.2 k)) measurable_const
    · simp only [if_neg hk]
      exact measurableSet_lt measurable_const (hw _ (h.2 k))
  have e : (fun ω => ⨆ _ : HasCrossings (fun s => w s ω) a b t n, (n : ℝ≥0∞)) =
      {ω | HasCrossings (fun s => w s ω) a b t n}.indicator fun _ => (n : ℝ≥0∞) := by
    funext ω
    by_cases h : HasCrossings (fun s => w s ω) a b t n
    · rw [indicator_of_mem (by exact h), iSup_pos h]
    · rw [indicator_of_notMem (by exact h), iSup_neg h, bot_eq_zero]
  rw [e]
  exact measurable_const.indicator hS

theorem crossCount_ne_top {w : ℝ≥0 → ℝ} {a b : ℝ} (hab : a < b) {t : ℝ≥0}
    (hw : ContinuousOn w (Iic t)) : crossCount w a b t ≠ ∞ := by
  have hu : UniformContinuousOn w (Icc 0 t) := by
    refine isCompact_Icc.uniformContinuousOn_of_continuous (hw.mono fun x hx => hx.2)
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.1 hu (b - a) (sub_pos.2 hab)
  obtain ⟨N, hN⟩ := exists_nat_gt ((t : ℝ) / δ + 1)
  refine ne_top_of_le_ne_top (ENNReal.natCast_ne_top N) (iSup_le fun n => iSup_le fun hn => ?_)
  obtain ⟨s, h1, h2, h3⟩ := hn
  have step : ∀ k (hk : k < 2 * n), (k : ℝ) * δ ≤ (ratTime (s ⟨k, hk⟩) : ℝ) := by
    intro k
    induction k with
    | zero => intro hk; simp
    | succ k ih =>
      intro hk
      have hk' : k < 2 * n := by omega
      have hlt : ratTime (s ⟨k, hk'⟩) < ratTime (s ⟨k + 1, hk⟩) := h1 (Nat.lt_succ_self k)
      have hgap : δ ≤ (ratTime (s ⟨k + 1, hk⟩) : ℝ) - (ratTime (s ⟨k, hk'⟩) : ℝ) := by
        refine not_lt.1 fun hc => ?_
        have hd : dist (ratTime (s ⟨k, hk'⟩)) (ratTime (s ⟨k + 1, hk⟩)) < δ := by
          rw [NNReal.dist_eq, abs_sub_comm, abs_of_nonneg
            (sub_nonneg.2 (NNReal.coe_le_coe.2 hlt.le))]
          exact hc
        have := h _ ⟨zero_le, (h2 ⟨k, hk'⟩).le⟩ _ ⟨zero_le, (h2 ⟨k + 1, hk⟩).le⟩ hd
        rw [Real.dist_eq, abs_lt] at this
        have ha := h3 ⟨k, hk'⟩
        have hb := h3 ⟨k + 1, hk⟩
        by_cases he : Even k
        · rw [if_pos he] at ha
          rw [if_neg (by simpa [Nat.even_add_one] using he)] at hb
          linarith [this.1]
        · rw [if_neg he] at ha
          rw [if_pos (by simpa [Nat.even_add_one] using he)] at hb
          linarith [this.2]
      have := ih hk'
      push_cast
      linarith
  have : n ≤ N := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · omega
    have hk : 2 * n - 1 < 2 * n := by omega
    have h4 := step _ hk
    have h5 : (ratTime (s ⟨2 * n - 1, hk⟩) : ℝ) ≤ t := by exact_mod_cast (h2 _).le
    have h6 : ((2 * n - 1 : ℕ) : ℝ) ≤ (t : ℝ) / δ := (le_div_iff₀ hδ).2 (h4.trans h5)
    have h7 : ((2 * n - 1 : ℕ) : ℝ) < N := by linarith
    have h8 : 2 * n - 1 < N := by exact_mod_cast h7
    omega
  exact_mod_cast this

theorem hasCrossings_of_frequently {w : ℝ≥0 → ℝ} {a b : ℝ} {T : ℝ≥0} (hT : 0 < T)
    (hw : ContinuousOn w (Iio T)) (ha : ∃ᶠ p in 𝓝[<] T, w p < a)
    (hb : ∃ᶠ p in 𝓝[<] T, b < w p) (n : ℕ) : ∃ t, t < T ∧ HasCrossings w a b t n := by
  classical
  have next : ∀ U : Set ℝ, IsOpen U → (∃ᶠ p in 𝓝[<] T, w p ∈ U) → ∀ s, s < T →
      ∃ i, s < ratTime i ∧ ratTime i < T ∧ w (ratTime i) ∈ U := by
    intro U hU hf s hs
    obtain ⟨p, hp, hpU⟩ := (nhdsLT_basis_of_exists_lt ⟨0, hT⟩).frequently_iff.1 hf s hs
    have hc : ContinuousAt w p := hw.continuousAt (Iio_mem_nhds hp.2)
    have h1 : ∀ᶠ x in 𝓝 p, x ∈ Ioo s T ∧ w x ∈ U :=
      Filter.Eventually.and (Ioo_mem_nhds hp.1 hp.2) (hc (hU.mem_nhds hpU))
    obtain ⟨l, u, hlu, hsub⟩ := mem_nhds_iff_exists_Ioo_subset' ⟨s, hp.1⟩ ⟨T, hp.2⟩ |>.1 h1
    obtain ⟨i, hi1, hi2⟩ := exists_ratTime (hlu.1.trans hlu.2)
    have := hsub ⟨hi1, hi2⟩
    exact ⟨i, this.1.1, this.1.2, this.2⟩
  have step : ∀ (k : ℕ) (s : {s : ℝ≥0 // s < T}), ∃ i, (s : ℝ≥0) < ratTime i ∧ ratTime i < T ∧
      (if Even k then w (ratTime i) < a else b < w (ratTime i)) := by
    intro k s
    split_ifs
    · exact next (Iio a) isOpen_Iio ha _ s.2
    · exact next (Ioi b) isOpen_Ioi hb _ s.2
  choose g hg1 hg2 hg3 using step
  set r : ℕ → {s : ℝ≥0 // s < T} :=
    fun k => Nat.rec ⟨ratTime (g 0 ⟨0, hT⟩), hg2 0 ⟨0, hT⟩⟩
      (fun k prev => ⟨ratTime (g (k + 1) prev), hg2 (k + 1) prev⟩) k with hr
  set idx : ℕ → ℕ := fun k => Nat.casesOn k (g 0 ⟨0, hT⟩) (fun k => g (k + 1) (r k)) with hidx
  have hri : ∀ k, (r k : ℝ≥0) = ratTime (idx k) := by
    intro k; cases k <;> rfl
  have hmono : StrictMono fun k => ratTime (idx k) := by
    refine strictMono_nat_of_lt_succ fun k => ?_
    rw [← hri k]
    exact hg1 (k + 1) (r k)
  have hval : ∀ k, if Even k then w (ratTime (idx k)) < a else b < w (ratTime (idx k)) := by
    intro k
    cases k with
    | zero => exact hg3 0 ⟨0, hT⟩
    | succ k => exact hg3 (k + 1) (r k)
  refine ⟨(r (2 * n) : ℝ≥0), (r (2 * n)).2, fun k => idx k, fun x y h => hmono h, fun k => ?_,
    fun k => hval k⟩
  rw [hri]
  exact hmono k.2

theorem exists_tendsto_of_crossCount {w : ℝ≥0 → ℝ} {T : ℝ≥0} (hT : 0 < T)
    (hw : ContinuousOn w (Iio T)) {C : ℝ} (hC : ∀ t, t < T → |w t| ≤ C)
    (hcr : ∀ a b : ℚ, a < b → ∃ D : ℝ≥0, ∀ t, t < T → crossCount w a b t ≤ D) :
    ∃ c, Tendsto w (𝓝[<] T) (𝓝 c) := by
  have hev : ∀ᶠ t in 𝓝[<] T, |w t| ≤ C := eventually_nhdsWithin_of_forall fun t ht => hC t ht
  refine tendsto_of_no_upcrossings (s := range ((↑) : ℚ → ℝ)) Rat.denseRange_cast ?_
    (isBoundedUnder_of_eventually_le (a := C) (hev.mono fun t h => (abs_le.1 h).2))
    (isBoundedUnder_of_eventually_ge (a := -C) (hev.mono fun t h => (abs_le.1 h).1))
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hab ⟨ha, hb⟩
  obtain ⟨D, hD⟩ := hcr a b (by exact_mod_cast hab)
  obtain ⟨n, hn⟩ := exists_nat_gt D
  obtain ⟨t, ht, h⟩ := hasCrossings_of_frequently hT hw ha hb n
  have h1 : (n : ℝ≥0∞) ≤ crossCount w a b t := le_iSup_of_le n (le_iSup_of_le h le_rfl)
  have h2 := h1.trans (hD t ht)
  exact absurd (by exact_mod_cast h2 : (n : ℝ≥0) ≤ D) (not_le.2 hn)

end IGBlueprint.PrintedIV

