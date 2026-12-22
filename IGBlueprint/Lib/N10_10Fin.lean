import IGBlueprint.Lib.N10_10FinView
import IGBlueprint.Lib.N10_10FinPrb

/-!
# Node 10.10: moving the two cuts

The frozen statement is false as typed: nothing says that the visible test is a Borel set. `n10_10_fix` has the
frozen conclusion and, besides the frozen hypotheses, `p.valid`, `p.one = none`, `ordinary k` and `MeasurableSet T.accept`. `n10_10_of`: the frozen
hypotheses and the measurability of the mask of the visible tests give the frozen conclusion.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N10_10Fin

open IGBlueprint IGBlueprint.Lib.N10_9Fin

section Rare

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {B : Ω → BadMask} {C c : ℝ}

theorem real_le {A : Set Ω} {x : ℝ} (hx : 0 ≤ x) (h : P A ≤ ENNReal.ofReal x) : P.real A ≤ x :=
  ENNReal.toReal_le_of_le_ofReal hx h

/-- **Rare long paths make the cuts reliable.** -/
theorem reliable_of (hC : 0 < C) (hc : 0 < c) (hB : AEMeasurable B P)
    (h : ∀ (j : ℤ) (m : ℕ), P {ω | Long (B ω) j m} ≤ ENNReal.ofReal (C * Real.exp (-c * m))) :
    BadMask.reliable P B C c := by
  refine ⟨hB, ?_, fun j r => ⟨?_, ?_⟩⟩
  · have h1 : ∀ j : ℤ, ∀ᵐ ω ∂P, Fin' (B ω) j := fun j => by
      refine nonpos_iff_eq_zero.1 (ge_of_tendsto' (x := atTop) (f := fun m : ℕ => ENNReal.ofReal (C * Real.exp (-c * m))) ?_
        fun m => (measure_mono fun ω (hω : ¬ Fin' (B ω) j) => by_contra fun hn => hω (fin_of_long hn)).trans (h j m))
      rw [← ENNReal.ofReal_zero]
      refine ENNReal.tendsto_ofReal ?_
      have h2 : Tendsto (fun m : ℕ => -c * (m : ℝ)) atTop atBot :=
        tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (by linarith)
      simpa using (Real.tendsto_exp_atBot.comp h2).const_mul C
    filter_upwards [ae_all_iff.2 h1] with ω hω
    exact safe_of_fin hω
  · exact real_le (by positivity) ((measure_mono fun ω hω => cut_long hω).trans (h j r))
  · exact real_le (by positivity) ((measure_mono fun ω hω => limit_long hω).trans (h j r))

end Rare

/-- Without long paths, different cuts come from different masks in the window. -/
theorem cut_diff {b b' : BadMask} (hb : ∀ s, b' s = true → b s = true) {j : ℤ} {r : ℕ} (hl : ¬ Long b j r) (h : b.cut j ≠ b'.cut j) :
    ∃ z : Site, |z.1 - j| ≤ r ∧ z.2 ≤ r ∧ b z = true ∧ b' z = false := by
  by_contra hn
  push Not at hn
  have h1 : (b.limitTo j r).cut j = b.cut j := by_contra fun h => hl (limit_long h)
  have h2 : (b'.limitTo j r).cut j = b'.cut j := by_contra fun h => hl ((limit_long h).mono hb)
  have h3 : b.limitTo j r = b'.limitTo j r := funext fun z => by
    unfold BadMask.limitTo
    split_ifs with hz
    · have h4 := hn z hz.1 hz.2
      have h5 := hb z
      cases hx : b z <;> cases hy : b' z <;> simp_all
    · rfl
  exact h (by rw [← h1, ← h2, h3])

/-- **The frozen conclusion** from the frozen hypotheses and the measurability of the mask of the visible tests. -/
theorem n10_10_of (T : BandTests) (p : Profile) (k : ℝ) (e : End) (L q : ℝ)
    (hs : ∀ v, v ∈ T.accept ↔ v.swap ∈ T.accept) (ht : T.works p k e L q)
    (hL : 0 < L) (hq : 0 < q) (hsmall : 2 * Real.sqrt q < 1/16)
    (hA : ∀ (D : ℝ) (P : Measure Chain), StripChain p k P → AEMeasurable (T.mask p k e L D false) P) :
    Measurable BadMask.cut ∧
    (∀ (b : BadMask) i j, (b.shift i).cut j = b.cut (j+i) ∧ b.reflect.cut j = b.cut (-j)) ∧
    (∀ D v, T.visibleMask e L D (BandTests.reverse v) = (T.visibleMask e L D v).reflect) ∧
    (∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ D : ℝ in atTop, ∀ P, StripChain p k P →
      ∀ full, BadMask.reliable P (T.mask p k e L D full) C c) ∧
    ∀ P, StripChain p k P → ∀ J : Finset ℤ,
      Tendsto (fun D => P.real {X | ∃ j ∈ J,
        (T.mask p k e L D true X).cut j ≠ (T.mask p k e L D false X).cut j}) atTop (𝓝 0) := by
  obtain ⟨C₀, c₀, D₀, hC₀, hc₀, -, H⟩ := ht
  obtain ⟨C, c, hC, hc, HL⟩ := long_bound (θ := 2 * √q) (by positivity) hsmall
  have hmono : ∀ (D : ℝ) (X : Chain) (s : Site), T.mask p k e L D false X s = true → T.mask p k e L D true X s = true :=
    fun D X s h => by
      obtain ⟨j, hj, h1⟩ := visible_true.1 h
      exact mask_true.2 ⟨j, hj, Or.inl h1⟩
  have key : ∀ D : ℝ, D₀ ≤ D → ∀ P, StripChain p k P → ∀ (j : ℤ) (m : ℕ),
      P {X | Long (T.mask p k e L D true X) j m} ≤ ENNReal.ofReal (C * Real.exp (-c * m)) := fun D hD P hP => by
    have := hP.1
    refine HL ((sp_vertex hq hsmall (H D hD P hP).1).mono (by positivity) le_rfl (.of_forall fun X z => ?_))
    exact mask_true.1
  refine ⟨measurable_cut, fun b i j => ⟨cut_shift b i j, cut_reflect b j⟩, fun D v => visible_reverse hs e L D v,
    ⟨C, c, hC, hc, ?_⟩, fun P hP J => ?_⟩
  · filter_upwards [eventually_ge_atTop D₀] with D hD P hP full
    have := hP.1
    cases full
    · exact reliable_of hC hc (hA D P hP) fun j m =>
        (measure_mono fun X hX => Long.mono (hmono D X) hX).trans (key D hD P hP j m)
    · exact reliable_of hC hc (aem_steps (fun _ _ => mask_true) fun z => ((H D hD P hP).2 z).1) (key D hD P hP)
  · have := hP.1
    -- one column
    have one : ∀ j : ℤ, Tendsto (fun D => P.real {X | (T.mask p k e L D true X).cut j ≠ (T.mask p k e L D false X).cut j})
        atTop (𝓝 0) := fun j => by
      refine Metric.tendsto_nhds.2 fun ε hε => ?_
      have t1 : Tendsto (fun r : ℕ => C * Real.exp (-c * (r : ℝ))) atTop (𝓝 0) := by
        have h2 : Tendsto (fun m : ℕ => -c * (m : ℝ)) atTop atBot :=
          tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (by linarith)
        simpa using (Real.tendsto_exp_atBot.comp h2).const_mul C
      obtain ⟨r, hr⟩ := (t1.eventually (gt_mem_nhds (half_pos hε))).exists
      set W : Finset Site := Finset.Icc (j - r - 1) (j + r) ×ˢ Finset.range (r + 1) with hW
      have t2 : Tendsto (fun D : ℝ => (W.card : ℝ) * (C₀ * Real.exp (-c₀ * D))) atTop (𝓝 0) := by
        have h2 : Tendsto (fun D : ℝ => -c₀ * D) atTop atBot := tendsto_id.const_mul_atTop_of_neg (by linarith)
        simpa using ((Real.tendsto_exp_atBot.comp h2).const_mul C₀).const_mul (W.card : ℝ)
      filter_upwards [eventually_ge_atTop D₀, t2.eventually (gt_mem_nhds (half_pos hε))] with D hD hD2
      rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
      have hsub : {X | (T.mask p k e L D true X).cut j ≠ (T.mask p k e L D false X).cut j} ⊆
          {X | Long (T.mask p k e L D true X) j r} ∪ ⋃ u ∈ W, {X | BandTests.missing p k e L D u X} := by
        intro X hX
        by_cases hl : Long (T.mask p k e L D true X) j r
        · exact Or.inl hl
        · obtain ⟨z, hz1, hz2, hz3, hz4⟩ := cut_diff (hmono D X) hl hX
          obtain ⟨i, hi, h1 | h1⟩ := mask_true.1 hz3
          · rw [visible_true.2 ⟨i, hi, h1⟩] at hz4
            exact absurd hz4 (by decide)
          · refine Or.inr (mem_iUnion₂.2 ⟨(i, z.2), Finset.mem_product.2 ⟨Finset.mem_Icc.2 ?_, Finset.mem_range.2 ?_⟩, h1⟩)
            · rw [abs_le] at hz1
              rcases hi with rfl | rfl <;> constructor <;> dsimp only <;> omega
            · exact Nat.lt_succ_of_le hz2
      have b1 : P.real {X | Long (T.mask p k e L D true X) j r} ≤ C * Real.exp (-c * r) :=
        real_le (by positivity) (key D hD P hP j r)
      have b2 : P.real (⋃ u ∈ W, {X | BandTests.missing p k e L D u X}) ≤ W.card * (C₀ * Real.exp (-c₀ * D)) := by
        refine (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun u _ => ((H D hD P hP).2 u).2.trans
          (?_ : _ ≤ C₀ * Real.exp (-c₀ * D))).trans (le_of_eq (by rw [Finset.sum_const, nsmul_eq_mul])))
        have : 0 ≤ c₀ * (u.2 * L) := by positivity
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) hC₀.le
      calc _ ≤ _ := measureReal_mono hsub
        _ ≤ _ := measureReal_union_le _ _
        _ < ε := by linarith
    refine squeeze_zero (fun D => measureReal_nonneg) (fun D => ?_) (by simpa using tendsto_finsetSum J fun j _ => one j)
    refine (measureReal_mono ?_ (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le J _)
    rintro X ⟨j, hj, h⟩
    exact mem_iUnion₂.2 ⟨j, hj, h⟩

/-- **Node 10.10, corrected.** The frozen statement with four more hypotheses: the standing ones of 10.9 and a Borel test. -/
theorem n10_10_fix (T : BandTests) (p : Profile) (k : ℝ) (e : End) (L q : ℝ)
    (hp : p.valid) (hw : p.one = none) (hk : ordinary k) (hm : MeasurableSet T.accept)
    (hs : ∀ v, v ∈ T.accept ↔ v.swap ∈ T.accept) (ht : T.works p k e L q)
    (hL : 0 < L) (hq : 0 < q) (hsmall : 2 * Real.sqrt q < 1/16) :
    Measurable BadMask.cut ∧
    (∀ (b : BadMask) i j, (b.shift i).cut j = b.cut (j+i) ∧ b.reflect.cut j = b.cut (-j)) ∧
    (∀ D v, T.visibleMask e L D (BandTests.reverse v) = (T.visibleMask e L D v).reflect) ∧
    (∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ D : ℝ in atTop, ∀ P, StripChain p k P →
      ∀ full, BadMask.reliable P (T.mask p k e L D full) C c) ∧
    ∀ P, StripChain p k P → ∀ J : Finset ℤ,
      Tendsto (fun D => P.real {X | ∃ j ∈ J,
        (T.mask p k e L D true X).cut j ≠ (T.mask p k e L D false X).cut j}) atTop (𝓝 0) :=
  n10_10_of T p k e L q hs ht hL hq hsmall fun D _ hP => aem_visible hm hp hw hk e L D hP

end IGBlueprint.Lib.N10_10Fin
