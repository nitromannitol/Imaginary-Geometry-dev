import IGBlueprint.Lib.N57_2FinTai
import IGBlueprint.Lib.N1_1LiftCut
import IGBlueprint.Lib.N62_7FinCrv

/-!
# Node 57.2: the union of growing simple curves

`union_curve`: simple curves `B k`, each a proper beginning of the next one, whose new parts tend to a point, are beginnings of one simple curve which
ends at this point. The clock of the union is the clock `Lc`, which is bounded by one.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N57_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N1_1 (Lc Lc_part Lc_pos_of_ne part_run)
open IGBlueprint.Lib.N47_2Fin (run_mem)

local notation "I" => unitInterval

theorem var_nonneg (p : RawCurve) (t : I) (δ : ℝ) : 0 ≤ Curve.truncatedVariation p t δ := by
  refine Real.sSup_nonneg ?_
  rintro _ ⟨n, u, -, -, -, rfl⟩
  exact Finset.sum_nonneg fun i _ => le_max_right _ _

theorem clock_le_one (p : RawCurve) (t : I) : Curve.clock p t ≤ 1 := by
  unfold Curve.clock
  have h1 : Summable fun n : ℕ => (1/2 : ℝ) ^ (n+1) := by
    simpa [pow_succ] using (summable_geometric_two.mul_right (1/2 : ℝ))
  have h2 : ∑' n : ℕ, (1/2 : ℝ) ^ (n+1) = 1 := by
    have : ∀ n : ℕ, (1/2 : ℝ) ^ (n+1) = (1/2) ^ n * (1/2) := fun n => pow_succ _ _
    simp only [this]; rw [tsum_mul_right, tsum_geometric_two]; norm_num
  have hb : ∀ n : ℕ, 0 ≤ (1/2 : ℝ) ^ (n+1) * Curve.truncatedVariation p t ((1/2 : ℝ) ^ (n+1)) / (1 + Curve.truncatedVariation p t ((1/2 : ℝ) ^ (n+1))) ∧
      (1/2 : ℝ) ^ (n+1) * Curve.truncatedVariation p t ((1/2 : ℝ) ^ (n+1)) / (1 + Curve.truncatedVariation p t ((1/2 : ℝ) ^ (n+1))) ≤ (1/2 : ℝ) ^ (n+1) := fun n => by
    have h3 := var_nonneg p t ((1/2 : ℝ) ^ (n+1))
    have h4 : (0:ℝ) < (1/2) ^ (n+1) := by positivity
    exact ⟨by positivity, by rw [div_le_iff₀ (by linarith)]; nlinarith⟩
  exact ((Summable.of_nonneg_of_le (fun n => (hb n).1) (fun n => (hb n).2) h1).tsum_le_tsum (fun n => (hb n).2) h1).trans h2.le

theorem Lc_le_one (c : Curve) : Lc c ≤ 1 := clock_le_one _ _

theorem simple_Lc {c : Curve} (hc : c.Simple) : 0 < Lc c := Lc_pos_of_ne fun h =>
  zero_ne_one (hc ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ h)

variable {B : ℕ → Curve} {b : ℕ → ℝ} {p : Sph}

section

variable (hs : ∀ k, (B k).Simple) (hb : ∀ k, b k ∈ Ioo (0:ℝ) 1) (hB : ∀ k, B k = (B (k+1)).part 0 (b k))
include hs hb hB

theorem L_step (k : ℕ) : Lc (B k) = b k * Lc (B (k+1)) := by
  conv_lhs => rw [hB k]
  exact Lc_part _ ⟨(hb k).1.le, (hb k).2.le⟩

theorem L_mono : StrictMono fun k => Lc (B k) := strictMono_nat_of_lt_succ fun k => by
  show Lc (B k) < Lc (B (k+1))
  rw [L_step hs hb hB]
  have := simple_Lc (hs (k+1)); nlinarith [(hb k).2]

/-- The curves agree in the common clock. -/
theorem agree {j k : ℕ} (hjk : j ≤ k) {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ Lc (B j)) : (B j).run (x / Lc (B j)) = (B k).run (x / Lc (B k)) := by
  induction k, hjk using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    rw [ih]
    have h1 := simple_Lc (hs k)
    have h2 := simple_Lc (hs (k+1))
    have h3 := L_step hs hb hB k
    have hle : x ≤ Lc (B k) := hx'.trans ((L_mono hs hb hB).monotone hk)
    have h4 : x / Lc (B k) ∈ I := ⟨div_nonneg hx h1.le, (div_le_one h1).2 hle⟩
    conv_lhs => rw [show (B k).run = ((B (k+1)).part 0 (b k)).run by rw [← hB k]]
    rw [part_run _ ⟨(hb k).1.le, (hb k).2.le⟩ h4]
    congr 1
    rw [h3]
    have := (hb k).1.ne'
    field_simp

/-- **The union of growing simple curves.** -/
theorem union_curve (hn : ∀ k, p ∉ (B k).trace)
    (hp : ∀ O ∈ 𝓝 p, ∃ K, ∀ k, K ≤ k → ∀ w ∈ (B k).trace, w ∉ (B K).trace → w ∈ O) :
    ∃ Z : Curve, Z.Simple ∧ Z.start = (B 0).start ∧ Z.finish = p ∧ ∀ k, ∃ τ ∈ Ioo (0:ℝ) 1, Z.part 0 τ = B k ∧ Z.run τ = (B k).finish := by
  set L : ℕ → ℝ := fun k => Lc (B k) with hL
  have hLm := L_mono hs hb hB
  have hL0 : ∀ k, 0 < L k := fun k => simple_Lc (hs k)
  have hbd : BddAbove (range L) := ⟨1, by rintro _ ⟨k, rfl⟩; exact Lc_le_one _⟩
  set M := sSup (range L) with hM
  have hlt : ∀ k, L k < M := fun k => (hLm (Nat.lt_succ_self k)).trans_le (le_csSup hbd ⟨k+1, rfl⟩)
  have hM0 : 0 < M := (hL0 0).trans (hlt 0)
  have hex : ∀ x < M, ∃ k, x < L k := fun x hx => by
    obtain ⟨_, ⟨k, rfl⟩, h⟩ := exists_lt_of_lt_csSup (range_nonempty L) hx
    exact ⟨k, h⟩
  let γ : ℝ → Sph := fun x => if h : ∃ k, x < L k then (B h.choose).run (x / L h.choose) else p
  have hγ : ∀ k x, 0 ≤ x → x ≤ L k → γ x = (B k).run (x / L k) := fun k x hx hk => by
    have h : ∃ j, x < L j := ⟨k+1, hk.trans_lt (hLm (Nat.lt_succ_self k))⟩
    show (if h : ∃ k, x < L k then (B h.choose).run (x / L h.choose) else p) = _
    rw [dite_eq_left h]
    rcases le_total h.choose k with h1 | h1
    · exact agree hs hb hB h1 hx h.choose_spec.le
    · exact (agree hs hb hB h1 hx hk).symm
  let g : ℝ → Sph := fun t => if t < 1 then γ (M * t) else p
  have hg1 : ∀ {t : ℝ}, t < 1 → g t = γ (M * t) := fun h => ite_eq_left h
  have hMt : ∀ {t : ℝ}, t < 1 → M * t < M := fun {t} ht => by nlinarith
  have memB : ∀ {t : ℝ} {k}, 0 ≤ t → M * t ≤ L k → M * t / L k ∈ I := fun {t k} ht h =>
    ⟨div_nonneg (mul_nonneg hM0.le ht) (hL0 k).le, (div_le_one (hL0 k)).2 h⟩
  have hgk : ∀ k {t : ℝ}, 0 ≤ t → M * t ≤ L k → g t = (B k).run (M * t / L k) := fun k {t} ht h => by
    have h1 : t < 1 := by by_contra hn; push Not at hn; nlinarith [hlt k]
    rw [hg1 h1]; exact hγ k _ (mul_nonneg hM0.le ht) h
  have hgc : ContinuousOn g I := by
    intro t ht
    rcases ht.2.lt_or_eq with h1 | rfl
    · obtain ⟨k, hk⟩ := hex _ (hMt h1)
      have h2 : ContinuousWithinAt (fun u => (B k).run (M * u / L k)) I t :=
        ((N17_2Window.continuous_run (B k)).comp (by fun_prop : Continuous fun u : ℝ => M * u / L k)).continuousWithinAt
      refine h2.congr_of_eventuallyEq ?_ (hgk k ht.1 hk.le)
      have h3 : ∀ᶠ u in 𝓝 t, M * u < L k := (by fun_prop : Continuous fun u : ℝ => M * u).continuousAt.eventually_lt_const hk
      filter_upwards [nhdsWithin_le_nhds h3, self_mem_nhdsWithin] with u hu hu'
      exact hgk k hu'.1 hu.le
    · show Tendsto g _ (𝓝 (g 1))
      rw [show g 1 = p from ite_eq_right (lt_irrefl _)]
      intro O hO
      obtain ⟨K, hK⟩ := hp O hO
      have h3 : ∀ᶠ u in 𝓝 (1:ℝ), L K < M * u := (by fun_prop : Continuous fun u : ℝ => M * u).continuousAt.eventually_const_lt (show L K < M * 1 by rw [mul_one]; exact hlt K)
      show ∀ᶠ u in 𝓝[I] (1:ℝ), g u ∈ O
      filter_upwards [nhdsWithin_le_nhds h3, self_mem_nhdsWithin] with u hu hu'
      rcases hu'.2.lt_or_eq with h1 | rfl
      · obtain ⟨k, hk⟩ := hex _ (hMt h1)
        have hKk : K < k := hLm.lt_iff_lt.1 (hu.trans hk)
        rw [hgk k hu'.1 hk.le]
        refine hK k hKk.le _ (run_mem _ (memB hu'.1 hk.le)) fun h4 => ?_
        obtain ⟨y, hy, e⟩ := h4
        have h5 : (B K).run y = (B k).run (L K * y / L k) := by
          have := agree hs hb hB hKk.le (x := L K * y) (mul_nonneg (hL0 K).le hy.1) (mul_le_of_le_one_right (hL0 K).le hy.2)
          rwa [show Lc (B K) = L K from rfl, mul_div_cancel_left₀ _ (hL0 K).ne'] at this
        rw [h5] at e
        have h6 : L K * y ≤ L K := mul_le_of_le_one_right (hL0 K).le hy.2
        have h7 := hs k ⟨div_nonneg (mul_nonneg (hL0 K).le hy.1) (hL0 k).le, (div_le_one (hL0 k)).2 (h6.trans (hLm hKk).le)⟩ (memB hu'.1 hk.le) e
        have h8 : L K * y = M * u := by
          have := (hL0 k).ne'
          field_simp at h7; linarith
        linarith
      · rw [show g 1 = p from ite_eq_right (lt_irrefl _)]; exact mem_of_mem_nhds hO
  have hgi : InjOn g I := by
    have key : ∀ {t : ℝ}, t ∈ I → t < 1 → g t ≠ p := fun {t} ht h1 => by
      obtain ⟨k, hk⟩ := hex _ (hMt h1)
      rw [hgk k ht.1 hk.le]
      exact fun e => hn k (e ▸ run_mem _ (memB ht.1 hk.le))
    have g1 : g 1 = p := ite_eq_right (lt_irrefl _)
    intro t ht u hu e
    rcases ht.2.lt_or_eq with h1 | rfl <;> rcases hu.2.lt_or_eq with h2 | rfl
    · obtain ⟨k, hk⟩ := hex _ (hMt (max_lt h1 h2))
      have h3 : M * t ≤ L k := (mul_le_mul_of_nonneg_left (le_max_left _ _) hM0.le).trans hk.le
      have h4 : M * u ≤ L k := (mul_le_mul_of_nonneg_left (le_max_right _ _) hM0.le).trans hk.le
      rw [hgk k ht.1 h3, hgk k hu.1 h4] at e
      have h5 := hs k (memB ht.1 h3) (memB hu.1 h4) e
      have := (hL0 k).ne'
      field_simp at h5; exact h5
    · exact absurd (e.trans g1) (key ht h1)
    · exact absurd (e.symm.trans g1) (key hu h2)
    · rfl
  obtain ⟨φ, hφ⟩ := N62_7Fin.exists_clocked hgc
  have hsm : StrictMonoOn φ I := hφ.strict fun a c ha hac hc => ⟨c, ⟨hac.le, le_rfl⟩, fun e =>
    hac.ne' (hgi ⟨ha.trans hac.le, hc⟩ ⟨ha, hac.le.trans hc⟩ e)⟩
  refine ⟨Curve.ofFun g, hφ.simple hgi, ?_, ?_, fun k => ?_⟩
  · rw [hφ.start, hgk 0 le_rfl (by rw [mul_zero]; exact (hL0 0).le), mul_zero, zero_div]; rfl
  · rw [hφ.finish]; exact ite_eq_right (lt_irrefl _)
  · have hq : L k / M ∈ Ioo (0:ℝ) 1 := ⟨div_pos (hL0 k) hM0, (div_lt_one hM0).2 (hlt k)⟩
    have hq' : L k / M ∈ I := ⟨hq.1.le, hq.2.le⟩
    have hMq : M * (L k / M) = L k := mul_div_cancel₀ _ hM0.ne'
    have hsub : Icc 0 (L k / M) ⊆ I := Icc_subset_Icc_right hq.2.le
    have h1 := N47_2Fin.part_of (d := Curve.ofFun g) (G := g) (σ := φ) (a := 0) (b := L k / M) hq.1.le (hφ.cont.mono hsub)
      (hφ.mono.mono hsub) fun t ht => hφ.run t (hsub ht)
    have hr : ∀ s ∈ I, g (0 + (L k / M - 0) * s) = (B k).run s := fun s hs' => by
      rw [zero_add, sub_zero]
      have e : M * (L k / M * s) = L k * s := by rw [← mul_assoc, hMq]
      rw [hgk k (mul_nonneg hq.1.le hs'.1) (by rw [e]; exact mul_le_of_le_one_right (hL0 k).le hs'.2), e, mul_div_cancel_left₀ _ (hL0 k).ne']
    refine ⟨φ (L k / M), ⟨?_, ?_⟩, ?_, ?_⟩
    · rw [← hφ.zero]; exact hsm ⟨le_rfl, zero_le_one⟩ hq' hq.1
    · rw [← hφ.one]; exact hsm hq' ⟨zero_le_one, le_rfl⟩ hq.2
    · rw [hφ.zero] at h1
      rw [h1]
      conv_rhs => rw [← N62_7Fin.ofFun_run (B k)]
      exact N62_7Fin.ofFun_congr (N17_2Window.continuous_run _).continuousOn fun s hs' => (hr s hs').symm
    · rw [hφ.run _ hq']
      have := hr 1 ⟨zero_le_one, le_rfl⟩
      rw [zero_add, sub_zero, mul_one] at this; exact this

end

end IGBlueprint.Lib.N57_2Fin
