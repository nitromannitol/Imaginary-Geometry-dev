import MoT.S06P5AA
import MoT.S06P5AB
import MoT.S06P1
import MoT.S06P2C

/-!
# P5a, part C: what is known at a stopping time; the trials and the times one and two units after them, on one path
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S06P5A

open Anc6 Sk06 S06P2

variable {γ w : ℝ} {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {𝒢 : Filtration ℝ≥0 mΩ} {D : ℝ≥0 → Ω → ℝ} {S : ℕ → Ω → ℝ≥0} {H : ℝ≥0 → Ω → Fld quantumStrip} {pos : ℝ≥0 → Ω → ℝ}

/-! ## What is known at a stopping time -/

/-- The left area at a stopping time is known there. -/
theorem exists_area (E : Exploration γ w P 𝒢 D S H pos) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime (plus P 𝒢) τ) :
    ∃ a : Ω → ℝ≥0∞, Measurable[hτ.measurableSpace] a ∧ ∀ᵐ ω ∂P, ω ∈ Legal D S τ → a ω = leftArea H γ (tm τ ω) ω := by
  obtain ⟨A, hA, hA'⟩ := exists_leftMass γ
  refine ⟨fun ω => (S06P1.pastAt D S H τ ω).elim 0 A, (S06P1.measurable_elim 0 hA).comp (S06P1.measurable_pastAt E hτ), ?_⟩
  filter_upwards [E.area] with ω h hω
  simp only [S06P1.pastAt, ite_eq_left hω, Option.elim_some]
  exact hA' _ (h _ hω.2.1 hω.2.2).1

/-- What is known at `τ` is known at `ρ` on the event `τ ≤ ρ`. -/
theorem known {ℱ : Filtration ℝ≥0 mΩ} {τ ρ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) (hρ : IsStoppingTime ℱ ρ) {a : Ω → ℝ≥0∞}
    (ha : Measurable[hτ.measurableSpace] a) : Measurable[hρ.measurableSpace] ({ω | τ ω ≤ ρ ω}.indicator a) := by
  have h0 : MeasurableSet[hρ.measurableSpace] {ω | τ ω ≤ ρ ω} := IsStoppingTime.measurableSet_stopping_time_le hτ hρ
  intro B hB
  have h1 := ((IsStoppingTime.measurableSet_min_iff hτ hρ _).1 (hτ.measurableSet_inter_le hρ _ (ha hB))).2
  have e : {ω | τ ω ≤ ρ ω}.indicator a ⁻¹' B = (a ⁻¹' B ∩ {ω | τ ω ≤ ρ ω}) ∪ ({ω | τ ω ≤ ρ ω}ᶜ ∩ {_ω | (0 : ℝ≥0∞) ∈ B}) := by
    ext ω
    by_cases h : τ ω ≤ ρ ω <;> simp [indicator, h]
  rw [e]
  exact MeasurableSet.union h1 (MeasurableSet.inter h0.compl (MeasurableSet.const _))

/-! ## One path -/

omit mΩ in
theorem coe_tm {τ : Ω → WithTop ℝ≥0} {ω : Ω} (h : τ ω ≠ ⊤) : ((tm τ ω : ℝ≥0) : WithTop ℝ≥0) = τ ω := by
  obtain ⟨x, hx⟩ := WithTop.ne_top_iff_exists.1 h
  unfold tm; rw [← hx]; rfl

omit mΩ in
theorem legal_congr {τ τ' : Ω → WithTop ℝ≥0} {ω : Ω} (h : τ ω = τ' ω) : ω ∈ Legal D S τ ↔ ω ∈ Legal D S τ' := by
  simp only [Legal, tm, mem_ofPred_eq, h]

omit mΩ in
/-- The times one and two units after the trials, on one path. -/
theorem path_facts {ω : Ω} (p : Path γ D S H pos ω) {σ u v : ℕ → Ω → WithTop ℝ≥0}
    (hw : ∀ l : ℝ, 0 ≤ l → ∀ m, ω ∈ Legal D S (σ m) → ω ∈ Legal D S (wait D S pos l (σ m)) ∧ σ m ω ≤ wait D S pos l (σ m) ω ∧
        Together D S ω (tm (σ m) ω) (tm (wait D S pos l (σ m)) ω) ∧ pos (tm (wait D S pos l (σ m)) ω) ω - pos (tm (σ m) ω) ω = l)
    (hu : ∀ m, wait D S pos 1 (σ m) ω = u m ω) (hv : ∀ m, wait D S pos 2 (σ m) ω = v m ω)
    (hl : ∀ m, σ m ω ≠ ⊤ → ω ∈ Legal D S (σ m))
    (hs : ∀ m, σ (m + 1) ω ≠ ⊤ → σ m ω < σ (m + 1) ω ∧
      (Together D S ω (tm (σ m) ω) (tm (σ (m + 1)) ω) → pos (tm (σ m) ω) ω + 3 ≤ pos (tm (σ (m + 1)) ω) ω)) :
    (∀ m, σ m ω ≠ ⊤ → ω ∈ Legal D S (u m) ∧ ω ∈ Legal D S (v m) ∧
      leftArea H γ (tm (u m) ω) ω + qArea γ (cutField H (σ m) ω) packBand = leftArea H γ (tm (v m) ω) ω) ∧
    ∀ m k, m < k → σ k ω ≠ ⊤ → σ m ω ≠ ⊤ ∧ u m ω ≤ σ k ω ∧ v m ω ≤ σ k ω ∧
      (Together D S ω (tm (σ m) ω) (tm (σ k) ω) → pos (tm (σ m) ω) ω + 2 < pos (tm (σ k) ω) ω) := by
  have tu : ∀ m, tm (wait D S pos 1 (σ m)) ω = tm (u m) ω := fun m => by unfold tm; rw [hu m]
  have tv : ∀ m, tm (wait D S pos 2 (σ m)) ω = tm (v m) ω := fun m => by unfold tm; rw [hv m]
  have co : ∀ {τ : Ω → WithTop ℝ≥0}, τ ω ≠ ⊤ → ((tm τ ω : ℝ≥0) : WithTop ℝ≥0) = τ ω := fun h => coe_tm h
  have U : ∀ m, σ m ω ≠ ⊤ → ω ∈ Legal D S (u m) ∧ Together D S ω (tm (σ m) ω) (tm (u m) ω) ∧ pos (tm (u m) ω) ω - pos (tm (σ m) ω) ω = 1 :=
    fun m hm => by
      obtain ⟨h1, -, h3, h4⟩ := hw 1 zero_le_one m (hl m hm)
      rw [tu] at h3 h4; exact ⟨(legal_congr (hu m)).1 h1, h3, h4⟩
  have V : ∀ m, σ m ω ≠ ⊤ → ω ∈ Legal D S (v m) ∧ Together D S ω (tm (σ m) ω) (tm (v m) ω) ∧ pos (tm (v m) ω) ω - pos (tm (σ m) ω) ω = 2 :=
    fun m hm => by
      obtain ⟨h1, -, h3, h4⟩ := hw 2 zero_le_two m (hl m hm)
      rw [tv] at h3 h4; exact ⟨(legal_congr (hv m)).1 h1, h3, h4⟩
  have mono : ∀ m d, σ (m + d) ω ≠ ⊤ → σ m ω ≠ ⊤ ∧ σ m ω ≤ σ (m + d) ω := fun m d => by
    induction d with
    | zero => exact fun h => ⟨h, le_rfl⟩
    | succ d ih =>
        intro h
        have h1 := (hs (m + d) h).1
        have h2 := ih h1.ne_top
        exact ⟨h2.1, h2.2.trans h1.le⟩
  refine ⟨fun m hm => ⟨(U m hm).1, (V m hm).1, band_eq p (U m hm).2.1 (U m hm).2.2 (V m hm).2.1 (V m hm).2.2⟩, fun m k hmk hk => ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hmk
  rw [show m + d + 1 = (m + 1) + d by ring] at hk ⊢
  obtain ⟨h1, h2⟩ := mono _ _ hk
  have h3 := hs m h1
  have hm := h3.1.ne_top
  have h4 : tm (v m) ω < tm (σ (m + 1)) ω := by
    refine lt_next p (V m hm).2.1 (V m hm).2.2 ?_ h3.2
    rw [← WithTop.coe_lt_coe, co hm, co h1]; exact h3.1
  have h5 : tm (v m) ω < tm (σ (m + 1 + d)) ω := h4.trans_le (by rw [← WithTop.coe_le_coe, co h1, co hk]; exact h2)
  have lv : v m ω ≤ σ (m + 1 + d) ω := by rw [← co (V m hm).1.1, ← co hk]; exact WithTop.coe_le_coe.2 h5.le
  have g := p.exists_gap (tg_left (U m hm).2.1).1 (tg_left (U m hm).2.1).2
  obtain ⟨g, hg⟩ := g
  have gu := mem_gap g hg (U m hm).2.1
  have gv := mem_gap g hg (V m hm).2.1
  have h6 : tm (u m) ω ≤ tm (v m) ω := by
    refine ((p.cut g).2.1.le_iff_le gu gv).1 ?_
    change pos _ ω ≤ pos _ ω
    linarith [(U m hm).2.2, (V m hm).2.2]
  refine ⟨hm, le_trans ?_ lv, lv, fun ht => ?_⟩
  · rw [← co (U m hm).1.1, ← co (V m hm).1.1]; exact WithTop.coe_le_coe.2 h6
  · have h7 := (p.cut g).2.1 gv (mem_gap g hg ht) h5
    change pos _ ω < pos _ ω at h7
    linarith [(V m hm).2.2]

omit mΩ in
/-- `n` weights `2^{-I}`, if the number of large bands times their area is at most `M`. -/
theorem weight_ge {n : ℕ} {I : ℕ → Set Ω} {ω : Ω} {f : ℕ → ℝ≥0∞} {c M : ℝ} (hc : 0 < c) (hM : 0 ≤ M)
    (hI : ∀ m < n, ω ∈ I m → ENNReal.ofReal c ≤ f m) (hf : ∑ m ∈ Finset.range n, f m ≤ ENNReal.ofReal M) :
    ENNReal.ofReal (2 ^ (-(M / c))) ≤ ∏ m ∈ Finset.range n, wt (I m) ω := by
  let s := (Finset.range n).filter fun m => ω ∈ I m
  have h1 : (s.card : ℝ) ≤ M / c := by
    rw [le_div_iff₀ hc, ← ENNReal.ofReal_le_ofReal_iff hM, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ← nsmul_eq_mul]
    refine (Finset.card_nsmul_le_sum s f _ fun m hm => ?_).trans ((Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans hf)
    have h := Finset.mem_filter.1 hm
    exact hI m (Finset.mem_range.1 h.1) h.2
  have h2 : ∏ m ∈ Finset.range n, wt (I m) ω = 2⁻¹ ^ s.card := by
    unfold wt; rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  have h3 : (2⁻¹ : ℝ≥0∞) ^ s.card = ENNReal.ofReal (2 ^ (-(s.card : ℝ))) := by
    rw [Real.rpow_neg zero_le_two, Real.rpow_natCast, ← inv_pow, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos two_pos]
    norm_num
  rw [h2, h3]
  exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg h1))

end MoT.S06P5A
