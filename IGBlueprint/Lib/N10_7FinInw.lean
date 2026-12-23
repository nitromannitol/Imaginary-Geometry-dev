import IGBlueprint.Lib.N10_7FinLad

/-!
# Node 10.7: a pass toward the tested end

`next_state`: one good piece moves the ladder by four rungs. `ip_le`: outside an event of exponentially small
probability, everything drawn before the last piece of the pass stays high.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N10_7Fin

open IGBlueprint
open IGBlueprint.Lib.N7_3Fin
open IGBlueprint.Lib.N3_2 (BankDomain BankMap fillChart)
open IGBlueprint.Lib.N9_3Fin (Cht pieceOf step_past piece_facts OnPiece Rim rim_cases rim_real count_le)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

/-- The bad event of one piece toward the tested end. -/
def BadIn (p : Pass) (Φ : SphereMap) (R r L : ℝ) (m : ℕ) : Prop :=
  Act p m ∧ ∃ n, First p.side R r (Φ ∘ (p.cursor m).chart) (p.cursor m).w n ∧
    (pth p m ∈ Far (R * bs n) ∨ ((pth p m).trace ⊆ lowC (R * bs n) ∧
      ∃ q ∈ (pth p m).trace, Φ ((p.cursor m).chart q) ∈ lowC (Real.exp (-L) * r)))

/-- Everything drawn before the cursor `n` is off the disk of radius `r`. -/
def PastHigh (p : Pass) (Φ : SphereMap) (r : ℝ) (n : ℕ) : Prop :=
  ∀ q ∈ (p.cursor n).past.trace, Φ q ∉ lowC r

variable {p : Pass} {Φ : SphereMap} {ρ L : ℝ} {N : ℕ} {y : ℕ → ℝ}

/-- **One good piece.** -/
theorem next_state (hk : ordinary p.k) (hu : p.data.valid) (hR : Regular p) (hΦ : Cht Φ)
    (hρ : 0 < ρ) (hL : Real.pi * eA < L) (hy : Lad p.side Φ ρ L N y) {n : ℕ} {t : ℝ}
    (h1 : (p.cursor (n + 1)).done = false) (hp : Pos p n t) {j : ℕ} (hj : j + 4 ≤ N) (ht : t ≤ y j)
    (hm : ∀ i ∈ p.data.steps, i.1 ≤ y j) (hpast : PastHigh p Φ (lev ρ L (8 * j + 4)) n) {R : ℝ}
    (hR0 : 0 < R) (hRL : 2 * Real.exp 2 * R ≤ Real.exp (Real.pi * L / eA - 2))
    (hgood : ¬ BadIn p Φ R (lev ρ L (8 * j + 28)) L n) :
    ∃ t', Pos p (n + 1) t' ∧ t' ≤ y (j + 4) ∧
      PastHigh p Φ (lev ρ L (8 * ((j + 4 : ℕ) : ℝ) + 4)) (n + 1) := by
  have hL0 : 0 < L := lt_trans (mul_pos Real.pi_pos eA_pos) hL
  have h0 := not_done_of_succ h1
  have hT := (st_all hk hu hR n h0).1.trav
  obtain ⟨ζ, x, hs⟩ := exists_step hk hu hR h1
  obtain ⟨t', hp', htt, hx, hcov⟩ := pos_succ hk hu hR hp hs h0
  have hx0 : 0 < p.side.sign * x := hs.pos
  -- the piece and the landing point
  have key : t' ≤ y (j + 4) ∧ ∀ q, OnPiece p n q → Φ q ∉ lowC (lev ρ L (8 * ((j + 4 : ℕ) : ℝ) + 4)) := by
    by_cases hr : (p.cursor n).w.ready
    · have hpc : pieceOf p.k p.side (p.cursor n) = pth p n := by
        unfold pieceOf pth; simp only [hr, ite_true]
      have hfin : (pth p n).finish = realPt x := by rw [← hpc]; exact hs.fin
      obtain ⟨hF, -⟩ := first_find (gate_next hk hu hR hΦ hρ hL hy h0 hp (by omega) ht hm hpast hR0 hRL)
      set i := Nat.find (gate_next hk hu hR hΦ hρ hL hy h0 hp (by omega) ht hm hpast hR0 hRL)
      have hb := bs_pos i
      have h2 : ¬ (pth p n ∈ Far (R * bs i) ∨ ((pth p n).trace ⊆ lowC (R * bs i) ∧
          ∃ q ∈ (pth p n).trace, Φ ((p.cursor n).chart q) ∈
            lowC (Real.exp (-L) * lev ρ L (8 * j + 28)))) := fun h => hgood ⟨⟨h0, hr⟩, i, hF, h⟩
      push Not at h2
      have h3 : (pth p n).trace ⊆ lowC (R * bs i) := by
        by_contra hc
        exact h2.1 ⟨by rw [hfin]; exact OnePoint.coe_ne_infty _, hc⟩
      have h4 := h2.2 h3
      constructor
      · have h5 : realPt x ∈ lowC (R * bs i) := h3 (hfin ▸ finish_mem _)
        have h6 : |x| ≤ R * bs i := by
          have := mem_lowC.1 h5
          rwa [Complex.norm_real, Real.norm_eq_abs] at this
        have h7 : p.side.sign * x ≤ R * bs i := by
          refine le_trans (le_abs_self _) ?_
          rwa [abs_sgn]
        have h8 := hF.1.bank (p.side.sign * x) ⟨hx0.le, h7.trans
          (le_mul_of_one_le_left (by positivity) (Real.one_le_exp zero_le_one))⟩
        rw [sgn] at h8
        change Φ ((p.cursor n).chart (realPt x)) ∉ _ at h8
        rw [hx] at h8
        by_contra hc
        refine h8 (lowC_mono (lev_mono hρ.le hL0.le ?_) (hy.lo (j + 4) hj t' (not_le.1 hc).le))
        push_cast; linarith
      · rintro q ⟨-, -, z, hz, rfl⟩
        have h5 := h4 z hz
        rw [show -L = -((1 : ℝ) * L) by ring, lev_add] at h5
        exact lev_sub hρ.le hL0.le (by push_cast; linarith) h5
    · refine ⟨?_, fun q hq => absurd hq.2.1 hr⟩
      obtain ⟨i, hi, -, e⟩ := hp.fwd x (hs.stop hr) hx0
      rw [hx] at e
      rw [mul_left_cancel₀ (sign_ne _) (realPt_inj e)]
      exact (hm i hi).trans (hy.mono hρ.le hL0.le (by omega) hj)
  refine ⟨t', hp', key.1, fun q hq => ?_⟩
  rcases hcov q hq with h2 | h2 | ⟨z, hz0, hz, rfl⟩
  · exact lev_sub hρ.le hL0.le (by push_cast; linarith) (hpast q h2)
  · exact key.2 q h2
  · exact hy.hi (j + 4) hj z hz0 (hz.trans key.1)

/-- **All good pieces.** -/
theorem all_states (hk : ordinary p.k) (hu : p.data.valid) (hR : Regular p) (hΦ : Cht Φ)
    (hρ : 0 < ρ) (hL : Real.pi * eA < L) {N₀ : ℕ} (hy : Lad p.side Φ ρ L (4 * N₀ + 4) y)
    (hm : ∀ i ∈ p.data.steps, i.1 ≤ y 0) {R : ℝ}
    (hR0 : 0 < R) (hRL : 2 * Real.exp 2 * R ≤ Real.exp (Real.pi * L / eA - 2))
    (hgood : ∀ n < N₀, ¬ BadIn p Φ R (lev ρ L (32 * n + 28)) L n) :
    ∀ n ≤ N₀, (p.cursor n).done = false → ∃ t, Pos p n t ∧ t ≤ y (4 * n) ∧
      PastHigh p Φ (lev ρ L (32 * n + 4)) n := by
  have hL0 : 0 < L := lt_trans (mul_pos Real.pi_pos eA_pos) hL
  intro n
  induction n with
  | zero =>
    intro _ _
    refine ⟨0, pos_zero hu, hy.nn 0 (by omega), fun q hq => ?_⟩
    have h1 : (p.cursor 0).past.trace = {pt 0} := DefectA06.trace_const _
    rw [h1] at hq
    have h2 := hy.hi 0 (by omega) 0 le_rfl (hy.nn 0 (by omega))
    rw [mul_zero, realPt_zero] at h2
    rw [mem_singleton_iff.1 hq]
    simpa using h2
  | succ n ih =>
    intro hn h1
    obtain ⟨t, hp, ht, hpast⟩ := ih (by omega) (not_done_of_succ h1)
    have e : ((4 * n : ℕ) : ℝ) = 4 * n := by push_cast; ring
    obtain ⟨t', h2, h3, h4⟩ := next_state hk hu hR hΦ hρ hL hy h1 hp (j := 4 * n) (by omega) ht
      (fun i hi => (hm i hi).trans (hy.mono hρ.le hL0.le (Nat.zero_le _) (by omega)))
      (by rw [e, ← mul_assoc]; norm_num; exact hpast) hR0 hRL
      (by rw [e, ← mul_assoc]; norm_num; exact hgood n (by omega))
    refine ⟨t', h2, h3, ?_⟩
    rwa [show 8 * ((4 * n + 4 : ℕ) : ℝ) + 4 = 32 * ((n + 1 : ℕ) : ℝ) + 4 by push_cast; ring] at h4

/-- A bound by a constant for small `L`. -/
theorem const_exp {c L₁ L : ℝ} (hc : 0 < c) (h : L ≤ L₁) : (1 : ℝ) ≤ Real.exp (c * L₁) * Real.exp (-c * L) := by
  rw [← Real.exp_add]
  exact Real.one_le_exp (by nlinarith)

/-- **A pass toward the tested end.** -/
theorem ip_le {k : ℝ} (hk : ordinary k) {B : ℝ} (hB : 0 ≤ B) {G : Set (List ℝ)} (hG : G.Finite) (N₀ : ℕ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ {Ω X₀ Z : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace X₀]
      [MeasurableSpace Z] [StandardBorelSpace Z] {P : Measure Ω} [IsProbabilityMeasure P] {s : Side}
      {prior : Ω → X₀} {F : Ω → Pass}, Pass.fresh P k prior F → (∀ ω, (F ω).k = k) →
      (∀ ω, (F ω).side = s) → ∀ {e : X₀ → Z}, Measurable e → ∀ {φ : Z → BankMap}, Measurable φ →
      ∀ {ρ L : ℝ}, 0 < ρ → 0 ≤ L →
      (∀ᵐ ω ∂P, Regular (F ω) ∧ (F ω).data.valid ∧ (∀ t, 0 ≤ t → (F ω).data.val t ≤ B) ∧
        Cht (fillChart (φ (e (prior ω)))) ∧
        ∀ m ≤ N₀, Act (F ω) m → ∀ σ, wts ((F ω).cursor m).w σ ∈ G) →
      P {ω | (∃ y, Lad s (fillChart (φ (e (prior ω)))) ρ L (4 * N₀ + 4) y ∧
          ∀ i ∈ (F ω).data.steps, i.1 ≤ y 0) ∧
          ¬ ∀ n ≤ N₀, ((F ω).cursor n).done = false →
            PastHigh (F ω) (fillChart (φ (e (prior ω)))) (lev ρ L (32 * N₀ + 4)) n} ≤
        ENNReal.ofReal (C * Real.exp (-c * L)) := by
  obtain ⟨C₁, K₁, c₁, hC₁, hK₁, hc₁, h⟩ := in_le hk hB hG
  have hA := eA_pos
  set a : ℝ := Real.pi / eA with ha
  have ha0 : 0 < a := div_pos Real.pi_pos hA
  set L₁ : ℝ := max (Real.pi * eA + 1) ((4 + Real.log 4) / a) with hL₁
  set c : ℝ := min c₁ (a * c₁) with hc
  have hc0 : 0 < c := lt_min hc₁ (mul_pos ha0 hc₁)
  set D : ℝ := C₁ * Real.exp (c₁ * (4 + Real.log 2)) + K₁ with hD
  have hD0 : 0 < D := by positivity
  refine ⟨Real.exp (c * L₁) + N₀ * D, c, by positivity, hc0, ?_⟩
  intro Ω X₀ Z _ _ _ _ _ P _ s prior F hF hFk hFs e he φ hφ ρ L hρ hL0 hae
  by_cases hL : L ≤ L₁
  · refine prob_le_one.trans ?_
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ((const_exp hc0 hL).trans ?_)
    rw [add_mul]
    exact le_add_of_nonneg_right (by positivity)
  have hL' := not_le.1 hL
  have hLA : Real.pi * eA < L := lt_of_lt_of_le (by linarith) ((le_max_left _ _).trans hL'.le)
  have haL : 4 + Real.log 4 ≤ a * L := by
    have := ((le_max_right _ _).trans hL'.le : (4 + Real.log 4) / a ≤ L)
    rwa [div_le_iff₀ ha0, mul_comm] at this
  set R : ℝ := Real.exp (a * L - 4 - Real.log 2) with hRd
  have hR0 : 0 < R := Real.exp_pos _
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
  have hR2 : 2 ≤ R := by
    rw [← Real.exp_log (show (0 : ℝ) < 2 by norm_num)]
    exact Real.exp_le_exp.2 (by linarith)
  have hRL : 2 * Real.exp 2 * R ≤ Real.exp (Real.pi * L / eA - 2) := by
    rw [hRd]
    nth_rewrite 1 [← Real.exp_log (show (0 : ℝ) < 2 by norm_num)]
    rw [← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 (le_of_eq ?_)
    rw [ha]; ring
  have hstep : ∀ m ∈ Finset.range N₀, P {ω | BadIn (F ω) (fillChart (φ (e (prior ω)))) R
      (lev ρ L (32 * m + 28)) L m} ≤ ENNReal.ofReal (D * Real.exp (-c * L)) := by
    intro m hm
    have h1 := h hF hFk hFs he hφ (R := R) (r := lev ρ L (32 * m + 28)) (L := L) hR2 (lev_pos hρ _ _)
      hL0 m (by
        filter_upwards [hae] with ω hω
        exact ⟨hω.1, hω.2.1, hω.2.2.1, hω.2.2.2.1, hω.2.2.2.2 m (Finset.mem_range.1 hm).le⟩)
    refine le_trans (measure_mono fun ω hω => ?_) (h1.trans (ENNReal.ofReal_le_ofReal ?_))
    · obtain ⟨h2, n, h3, h4⟩ := hω
      rw [hFs ω] at h3
      exact ⟨h2, n, h3, h4⟩
    · have h2 : R ^ (-c₁) = Real.exp (c₁ * (4 + Real.log 2)) * Real.exp (-(a * c₁) * L) := by
        rw [hRd, ← Real.exp_mul, ← Real.exp_add]; congr 1; ring
      have h3 : Real.exp (-(a * c₁) * L) ≤ Real.exp (-c * L) := Real.exp_le_exp.2
        (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) hL0)
      have h4 : Real.exp (-c₁ * L) ≤ Real.exp (-c * L) := Real.exp_le_exp.2
        (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) hL0)
      rw [h2, hD, add_mul, mul_assoc C₁]
      gcongr
  calc _ ≤ P (⋃ m ∈ Finset.range N₀, {ω | BadIn (F ω) (fillChart (φ (e (prior ω)))) R
      (lev ρ L (32 * m + 28)) L m}) := by
        refine measure_mono_ae ?_
        filter_upwards [hae] with ω hω hbad
        obtain ⟨⟨y, hy, hm⟩, hn⟩ := hbad
        by_contra hc
        refine hn fun n hn hd => ?_
        have hgood : ∀ n < N₀, ¬ BadIn (F ω) (fillChart (φ (e (prior ω)))) R
            (lev ρ L (32 * n + 28)) L n := fun n hn hb =>
          hc (mem_iUnion₂.2 ⟨n, Finset.mem_range.2 hn, hb⟩)
        obtain ⟨t, -, -, h2⟩ := all_states (p := F ω) (by rw [hFk]; exact hk) hω.2.1 hω.1 hω.2.2.2.1 hρ hLA
          (by rw [hFs]; exact hy) hm hR0 hRL hgood n hn hd
        intro q hq
        refine lev_sub hρ.le hL0 ?_ (h2 q hq)
        have : (n : ℝ) ≤ N₀ := by exact_mod_cast hn
        linarith
    _ ≤ ∑ m ∈ Finset.range N₀, ENNReal.ofReal (D * Real.exp (-c * L)) :=
        (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum hstep)
    _ = ENNReal.ofReal (N₀ * (D * Real.exp (-c * L))) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg N₀),
          ENNReal.ofReal_natCast]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by
        have h5 : 0 ≤ Real.exp (c * L₁) * Real.exp (-c * L) := by positivity
        rw [add_mul (Real.exp (c * L₁)), mul_assoc (N₀ : ℝ)]
        linarith)

end IGBlueprint.Lib.N10_7Fin
