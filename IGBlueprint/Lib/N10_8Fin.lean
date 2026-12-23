import IGBlueprint.Lib.N10_8FinCfg
import IGBlueprint.Lib.N5_4FinLand

/-!
# Node 10.8: repeated crossings

`n10_8` is the frozen statement `IGBlueprint.n10_8`, without hypotheses. A failed test is a late low visit
after the crosscut, for the curve or for the curve read backwards (`bad_late`); at least half of the prescribed
cuts fail in one of the two directions, and `late_law` bounds the number of such cuts for both laws.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real NNReal ENNReal Classical

namespace IGBlueprint.Lib.N10_8Fin

open IGBlueprint IGBlueprint.Lib.N10_7Fin

variable {k l r x y : ℝ}

theorem route_mono {Φ : SphereMap} {c : Curve} {R R' : Region} (h : R ⊆ R') (hr : FreeRoute Φ c R) :
    FreeRoute Φ c R' := by
  obtain ⟨U, g, d, h1, h2, h3, h4, h5⟩ := hr
  exact ⟨U, g, d, h1, h2, h3, h4, h5.trans h⟩

theorem not_low_high {ℓ ℓ' : ℝ} (h : ℓ < ℓ') {p : Sph} (hp : ¬ low ℓ' p) : high ℓ p := by
  by_cases h0 : p = pole
  · exact Or.inl h0
  · exact Or.inr ⟨fun e => hp (Or.inl e), h.trans_le (not_lt.1 fun h1 => hp (Or.inr ⟨h0, h1⟩))⟩

theorem sign_abs (s : Side) : |s.sign| = 1 := by cases s <;> simp [Side.sign]

/-- **A failed test is a late visit in one of the two directions.** -/
theorem bad_late {C : LevelCut} {f : SphereMap} (hv : C.valid f) {b D : ℝ} {c : Curve} (hc : N4_5I.Good c)
    (hn : ¬ C.test f b D c) : LateC f C.arc.run (C.h - b - D + 1/2) c ∨
      LateC (rv f) (rc C.arc.run) (-C.h - b - D + 1/2) (changeEnds c) := by
  have hW := wc_of hv
  have hcl : IsClosed C.arc.trace := (N37_3.isCompact_trace _).isClosed
  obtain ⟨hs, h0, h1, htr, -⟩ := hc
  set t := c.firstTime C.arc.trace with ht
  obtain ⟨htI, hte⟩ := N5_4Fin.firstTime_hit hcl c
  have hit : c.run t ∈ tr C.arc.run := by
    rcases hte with h | h
    · exact h
    · obtain ⟨t', ht', hm⟩ := hW.hits (N1_2.continuousOn_run c) h0 h1 fun t ht => htr ⟨t, ht, rfl⟩
      have h2 : t ≤ t' := csInf_le ⟨0, by
        rintro u (rfl | hu)
        · exact zero_le_one
        · exact hu.1.1⟩ (Or.inr ⟨ht', hm⟩)
      have h3 : t' = t := le_antisymm (ht'.2.trans h.ge) h2
      rwa [h3] at hm
  by_cases hA : ∀ u ∈ Ico 0 t, low (C.h + b + D) (f (c.run u))
  · left
    have hB : ¬ ∀ u ∈ Ioc t 1, high (C.h - b - D) (f (c.run u)) := fun hB => hn ⟨hA, hB⟩
    push Not at hB
    obtain ⟨u, hu, hl⟩ := hB
    exact ⟨t, htI, u, ⟨htI.1.trans hu.1.le, hu.2⟩, hu.1, hit, not_high_low (by linarith) hl⟩
  · right
    push Not at hA
    obtain ⟨u, hu, hl⟩ := hA
    refine late_of_early hs ⟨hu.1, hu.2.le.trans htI.2⟩ htI hu.2 hit ?_
    rw [rv_exch, low_exch]
    exact not_low_high (by linarith) hl

/-- The count of late cuts of the reversed configuration. -/
theorem late_reflect {Φ : SphereMap} {γ : ℕ → ℝ → Sph} {h : ℕ → ℝ} {b D : ℝ} {m : ℕ} {c : Curve} :
    ((Finset.range m).filter fun i => LateC (rv Φ) (rc (γ i)) (-h i - b - D + 1/2) c).card ≤
      late (rv Φ) (fun i => rc (γ (m - 1 - i))) (fun i => -h (m - 1 - i)) b D m c := by
  refine Finset.card_le_card_of_injOn (fun i => m - 1 - i) (fun i hi => ?_) (fun i hi j hj e => ?_)
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hi
    have h3 := Finset.mem_range.1 h1
    have e : m - 1 - (m - 1 - i) = i := by omega
    refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_range.2 (show m - 1 - i < m by omega), ?_⟩)
    simp only [e]
    exact h2
  · have h1 := Finset.mem_range.1 (Finset.mem_filter.1 hi).1
    have h2 := Finset.mem_range.1 (Finset.mem_filter.1 hj).1
    have e' : m - 1 - i = m - 1 - j := e
    omega

/-- **Free routes at horizontal cuts.** -/
theorem routes_of_horizontal (hk : ordinary k) (hl : -2 < l) (hr : -2 < r) (hx : 0 ≤ x) (hy : 0 ≤ y)
    {μ : Measure Curve} (hμ : Two k l r x y μ) {f : SphereMap} {n : ℕ} {V : Fin n → LevelCut} {b D : ℝ}
    (hb : 0 ≤ b) (hD : 0 ≤ D) (hS : CrossingSetup f V b D) (hh : ∀ i, (V i).horizontal f b) :
    ∀ᵐ c ∂μ, ∀ i, (V i).routes f b c := by
  rw [ae_all_iff]
  intro i
  obtain ⟨hZ, hends⟩ := clear_ends hS.1
  obtain ⟨he0, he1⟩ := hends (V i).h (b + D) (add_nonneg hb hD)
    (subset_iUnion (fun i => band (V i).h (b + D)) i)
  have hv := hS.2.1 i
  have hW := wc_of hv
  obtain ⟨s, hs⟩ : ∃ s, (V i).controlled f s b := by
    rcases hh i with ⟨s, h⟩ | h
    · exact ⟨s, h.1⟩
    · exact ⟨.left, h .left⟩
  have key : ∀ ε : ℝ, 0 < ε → ∀ᵐ c ∂μ,
      FreeRoute f (c.through (V i).arc.trace) {z | high ((V i).h - b - ε) z} ∧
      FreeRoute (f ∘ exchange) ((changeEnds c).through (exchange '' (V i).arc.trace))
        {z | low ((V i).h + b + ε) z} := by
    intro ε hε
    have h1 := route_law hk hl hr hx hy hμ hZ hW (ℓ := (V i).h - b - ε)
      (fun p hp => not_low_high (by linarith) (hv.2.2.2 ⟨p, hp, rfl⟩).2) (high_mono (by linarith) he1)
      (s := s) (fun y hy => by
        have hy0 := (hW.pos s).trans_le hy
        refine (hs (s.sign * y) ?_ ε hε).2 ?_
        · show 0 < s.sign * (s.sign * y); rw [← mul_assoc, N7_3Fin.sign_sq, one_mul]; exact hy0
        · rw [abs_mul, sign_abs, one_mul, abs_of_pos hy0]; exact hy)
    have h2 := route_law hk hl hr hx hy hμ.rev (zp_rv hZ) hW.rev (ℓ := -((V i).h + b + ε))
      (fun p hp => by
        rw [tr_rc] at hp
        obtain ⟨q, hq, rfl⟩ := hp
        rw [rv_exch, high_exch, neg_neg]
        exact not_high_low (by linarith) (hv.2.2.2 ⟨q, hq, rfl⟩).1)
      (by rw [rv_pole, high_exch, neg_neg]; exact low_mono (by linarith) he0)
      (s := s.opp) (fun y hy => by
        rw [show s.opp.opp = s by cases s <;> rfl] at hy
        have hy0 : 0 < y := (inv_pos.2 (hW.pos s)).trans_le hy
        have hne : s.sign * y⁻¹ ≠ 0 := by
          have := hy0.ne'
          cases s <;> simp [Side.sign, this]
        have e : realPt (s.opp.sign * y) = exchange (realPt (s.sign * y⁻¹)) := by
          rw [N9_4Fin.exch_real hne]
          congr 1
          cases s <;> simp [Side.sign, Side.opp]
        rw [e, rv_exch, high_exch, neg_neg]
        refine (hs (s.sign * y⁻¹) ?_ ε hε).1 ?_
        · show 0 < s.sign * (s.sign * y⁻¹)
          rw [← mul_assoc, N7_3Fin.sign_sq, one_mul]; exact inv_pos.2 hy0
        · rw [abs_mul, sign_abs, one_mul, abs_of_pos (inv_pos.2 hy0)]
          exact inv_le_of_inv_le₀ (hW.pos s) hy)
    have h3 := ae_of_ae_map N17_2Rev.measurable_changeEnds.aemeasurable h2
    filter_upwards [h1, h3] with c hc1 hc2
    refine ⟨hc1, route_rev.2 ?_⟩
    rw [tr_rc] at hc2
    exact hc2
  have h4 : ∀ᵐ c ∂μ, ∀ m : ℕ,
      FreeRoute f (c.through (V i).arc.trace) {z | high ((V i).h - b - 1 / ((m : ℝ) + 1)) z} ∧
      FreeRoute (f ∘ exchange) ((changeEnds c).through (exchange '' (V i).arc.trace))
        {z | low ((V i).h + b + 1 / ((m : ℝ) + 1)) z} :=
    ae_all_iff.2 fun m => key _ (by positivity)
  filter_upwards [h4] with c hc ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  exact ⟨route_mono (fun z hz => high_mono (by linarith) hz) (hc m).1,
    route_mono (fun z hz => low_mono (by linarith) hz) (hc m).2⟩

/-- The final arithmetic. -/
theorem final_arith {C δ p θ : ℝ} (hC : 1 ≤ C) (hδ : 0 < δ) (hθ0 : 0 ≤ θ)
    (hθ1 : 2 * θ ≤ 1) (hθ : 2 * C * (2 * √(2 * θ)) ^ δ ≤ p) {m q : ℕ} (hm : 1 ≤ m) (hq : m ≤ 2 * q) :
    2 * (C * (2 ^ m * (2 * θ) ^ q) ^ δ) ≤ p ^ m := by
  set s := √(2 * θ) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs1 : s ≤ 1 := Real.sqrt_le_one.2 hθ1
  have h1 : (2 * θ) ^ q ≤ s ^ m := by
    have e : 2 * θ = s ^ 2 := (Real.sq_sqrt (by positivity)).symm
    rw [e, ← pow_mul]
    exact pow_le_pow_of_le_one hs0 hs1 hq
  have h2 : (2 ^ m * (2 * θ) ^ q) ^ δ ≤ ((2 * s) ^ δ) ^ m := by
    calc (2 ^ m * (2 * θ) ^ q) ^ δ ≤ ((2 * s) ^ m) ^ δ := by
          refine Real.rpow_le_rpow (by positivity) ?_ hδ.le
          rw [mul_pow 2 s]; exact mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = ((2 * s) ^ δ) ^ m := by
          rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
            ← Real.rpow_mul (by positivity), mul_comm δ]
  have h3 : 2 * C ≤ (2 * C) ^ m := le_self_pow₀ (by linarith) (by omega)
  have h4 : 0 ≤ ((2 * s) ^ δ) ^ m := pow_nonneg (Real.rpow_nonneg (by positivity) _) _
  calc 2 * (C * (2 ^ m * (2 * θ) ^ q) ^ δ) = 2 * C * (2 ^ m * (2 * θ) ^ q) ^ δ := by ring
    _ ≤ (2 * C) ^ m * ((2 * s) ^ δ) ^ m :=
        mul_le_mul h3 h2 (Real.rpow_nonneg (by positivity) _) (by positivity)
    _ = (2 * C * (2 * s) ^ δ) ^ m := (mul_pow _ _ _).symm
    _ ≤ p ^ m := pow_le_pow_left₀ (by have := Real.rpow_nonneg (show 0 ≤ 2 * s by positivity) δ; positivity) hθ m

/-- The spacing makes the failure probability of one cut small. -/
theorem exists_spacing {K c C δ p : ℝ} (hc : 0 < c) (hδ : 0 < δ) (hp : 0 < p) :
    ∃ D₁ : ℝ, 2 ≤ D₁ ∧ ∀ D, D₁ ≤ D → 2 * (K * Real.exp (-c * D)) ≤ 1 ∧
      2 * C * (2 * √(2 * (K * Real.exp (-c * D)))) ^ δ ≤ p := by
  have h1 : Tendsto (fun D : ℝ => 2 * (K * Real.exp (-c * D))) atTop (𝓝 0) := by
    have h2 : Tendsto (fun D : ℝ => Real.exp (-c * D)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hc))
    simpa using (h2.const_mul K).const_mul 2
  have h3 : Tendsto (fun D : ℝ => 2 * C * (2 * √(2 * (K * Real.exp (-c * D)))) ^ δ) atTop (𝓝 0) := by
    have h4 := ((Real.continuous_sqrt.tendsto 0).comp h1).const_mul 2
    rw [Real.sqrt_zero, mul_zero] at h4
    have h5 := (h4.rpow_const (p := δ) (Or.inr hδ.le)).const_mul (2 * C)
    rw [Real.zero_rpow hδ.ne', mul_zero] at h5
    exact h5
  obtain ⟨D₁, h6⟩ := eventually_atTop.1 ((h1.eventually_le_const zero_lt_one).and
    (h3.eventually_le_const hp))
  exact ⟨max 2 D₁, le_max_left _ _, fun D hD => h6 D ((le_max_right _ _).trans hD)⟩

/-- **10.8. Repeated crossings.** -/
theorem n10_8 (k l r ε : ℝ) (hk : ordinary k) (hl : -2 < l) (hr : -2 < r)
    (_he : 0 < ε) (p : ℝ) (hp : 0 < p) :
    ∃ D₁ : ℝ, 0 < D₁ ∧ ∀ D D₀ : ℝ, D₁ ≤ D → 0 ≤ D₀ →
    ∀ (x y : ℝ) (rev : Bool), (x = 0 ∧ y = 0) ∨ comparableGaps ε x y →
    ∀ (f : SphereMap) {n : ℕ} (V : Fin n → LevelCut), CrossingSetup f V D₀ D →
      let μ := singleLaw k l r x y rev
      ((∀ i, (V i).horizontal f D₀) → ∀ᵐ c ∂μ, ∀ i, (V i).routes f D₀ c) ∧
      ((∀ᵐ c ∂μ, ∀ i, (V i).routes f D₀ c) →
        Sparse μ p (fun i c => ¬ (V i).test f D₀ D c)) := by
  obtain ⟨K, c₀, C, δ, hK, hc₀, hC, hδ, H⟩ := late_law hk hl hr
  obtain ⟨D₁, hD₁, hsp⟩ := exists_spacing (K := K) (C := C) hc₀ hδ hp
  refine ⟨D₁, by linarith, fun D b hD hb x y rev hxy f n V hS => ?_⟩
  intro μ
  have hpos : Pos ε x y := hxy
  have hD2 : 2 ≤ D := hD₁.trans hD
  have hμ : Two k l r x y μ := by
    cases rev
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hP := hμ.prob hk hl hr hpos.nonneg.1 hpos.nonneg.2
  refine ⟨routes_of_horizontal hk hl hr hpos.nonneg.1 hpos.nonneg.2 hμ hb (by linarith) hS,
    fun hrt m j hj => ?_⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [pow_zero]; exact measureReal_le_one
  -- the prescribed indices in increasing order
  set S : Finset (Fin n) := Finset.univ.image j with hSd
  have hcard : S.card = m := by rw [hSd, Finset.card_image_of_injective _ hj]; simp
  set e : Fin m → Fin n := fun i => S.orderEmbOfFin hcard i with hed
  have he : StrictMono e := (S.orderEmbOfFin hcard).strictMono
  have hCf := cfg_of hb (by linarith) hS he
  obtain ⟨hθ1, hθ⟩ := hsp D hD
  set q : ℕ := (m + 1) / 2 with hq
  set γ : ℕ → ℝ → Sph := fun i => (seq V e i).arc.run with hγ
  set h : ℕ → ℝ := fun i => (seq V e i).h with hh
  have hr1 := H hpos hμ hCf hb hD2 (fun i hi => by
    filter_upwards [hrt] with c hc
    have h1 := (hc (e ⟨i, hi⟩) (1/2) (by norm_num)).1
    rw [← seq_eq V e ⟨i, hi⟩] at h1
    exact h1) q
  have hr2 := H hpos hμ.rev hCf.rev hb hD2 (fun i hi => by
    refine N6_5Fin.changeEnds_ae ?_
    filter_upwards [hrt] with c hc
    have hi' : m - 1 - i < m := by omega
    have h1 := route_rev.1 (hc (e ⟨m - 1 - i, hi'⟩) (1/2) (by norm_num)).2
    rw [← seq_eq V e ⟨m - 1 - i, hi'⟩] at h1
    rw [tr_rc, show -(seq V e (m - 1 - i)).h - b - 1 / 2 = -((seq V e (m - 1 - i)).h + b + 1 / 2) by ring]
    exact h1) q
  have hcov : ∀ᵐ c ∂μ, c ∈ {c | ∀ i, ¬ (V (j i)).test f b D c} →
      c ∈ {c | q ≤ late f γ h b D m c} ∪ changeEnds ⁻¹' {c | q ≤ late (rv f)
        (fun i => rc (γ (m - 1 - i))) (fun i => -h (m - 1 - i)) b D m c} := by
    filter_upwards [hμ.good hk hl hr hpos.nonneg.1 hpos.nonneg.2] with c hg hc
    have h1 : ∀ i ∈ Finset.range m, LateC f (γ i) (h i - b - D + 1/2) c ∨
        LateC (rv f) (rc (γ i)) (-h i - b - D + 1/2) (changeEnds c) := fun i hi => by
      have hi' := Finset.mem_range.1 hi
      obtain ⟨i', -, h2⟩ := Finset.mem_image.1 (S.orderEmbOfFin_mem hcard ⟨i, hi'⟩)
      have h3 := bad_late (hS.2.1 (j i')) (b := b) (D := D) hg (hc i')
      have h4 : V (j i') = seq V e i := by
        rw [h2]; exact (seq_eq V e ⟨i, hi'⟩).symm
      rw [h4] at h3
      exact h3
    have h2 : m ≤ late f γ h b D m c +
        ((Finset.range m).filter fun i => LateC (rv f) (rc (γ i)) (-h i - b - D + 1/2) (changeEnds c)).card := by
      calc m = (Finset.range m).card := (Finset.card_range m).symm
        _ ≤ (((Finset.range m).filter fun i => LateC f (γ i) (h i - b - D + 1/2) c) ∪
            ((Finset.range m).filter fun i =>
              LateC (rv f) (rc (γ i)) (-h i - b - D + 1/2) (changeEnds c))).card := by
            refine Finset.card_le_card fun i hi => ?_
            rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
            exact (h1 i hi).imp (fun h => ⟨hi, h⟩) fun h => ⟨hi, h⟩
        _ ≤ _ := Finset.card_union_le _ _
    have h3 := h2.trans (Nat.add_le_add_left late_reflect _)
    by_cases h4 : q ≤ late f γ h b D m c
    · exact Or.inl h4
    · refine Or.inr ?_
      show q ≤ _
      omega
  have hP' := hμ.rev.prob hk hl hr hpos.nonneg.1 hpos.nonneg.2
  have hmap : μ.real (changeEnds ⁻¹' {c | q ≤ late (rv f)
      (fun i => rc (γ (m - 1 - i))) (fun i => -h (m - 1 - i)) b D m c}) ≤
      (μ.map changeEnds).real {c | q ≤ late (rv f)
        (fun i => rc (γ (m - 1 - i))) (fun i => -h (m - 1 - i)) b D m c} :=
    ENNReal.toReal_mono (measure_ne_top _ _)
      (Measure.le_map_apply N17_2Rev.measurable_changeEnds.aemeasurable _)
  calc μ.real {c | ∀ i, ¬ (V (j i)).test f b D c}
      ≤ μ.real ({c | q ≤ late f γ h b D m c} ∪ changeEnds ⁻¹' {c | q ≤ late (rv f)
        (fun i => rc (γ (m - 1 - i))) (fun i => -h (m - 1 - i)) b D m c}) :=
        ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hcov)
    _ ≤ C * (2 ^ m * (2 * (K * Real.exp (-c₀ * D))) ^ q) ^ δ +
        C * (2 ^ m * (2 * (K * Real.exp (-c₀ * D))) ^ q) ^ δ :=
        (measureReal_union_le _ _).trans (add_le_add hr1 (hmap.trans hr2))
    _ = 2 * (C * (2 ^ m * (2 * (K * Real.exp (-c₀ * D))) ^ q) ^ δ) := by ring
    _ ≤ p ^ m := final_arith hC hδ (by positivity) hθ1 hθ hm (by omega)

end IGBlueprint.Lib.N10_8Fin
