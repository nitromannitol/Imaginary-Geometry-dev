import MoT.Pf.S02_B3a
import MoT.Pf.S02_B6a

/-!
# 2.B6, helper c: the model. Gaps of the range of the stable subordinator

For a Poisson process with intensity `dv x^{-1-β} dx β/Γ(1-β)` no two points have the same label, so that the labels
with a jump larger than `δ` are counted by `N([0,v] × (δ,∞))`. The law of large numbers gives that almost surely the
number of gaps longer than `δ_k` before `t`, divided by `k + 1`, tends to the local time at `t`.
-/

set_option autoImplicit false
noncomputable section

namespace MoT.Pf.S02_B6

open MeasureTheory ProbabilityTheory Set Filter Topology MoT.Lev MoT.Pf.S02_B3 MoT.Pf.S02_B3b
open scoped NNReal ENNReal Classical

/-! ## Dyadic cells -/

lemma floor_half (v : ℝ≥0) (k : ℕ) : ⌊v * 2 ^ (k + 1)⌋₊ / 2 = ⌊v * 2 ^ k⌋₊ := by
  have h := Nat.floor_div_natCast (v * 2 ^ (k + 1)) 2
  have e : v * 2 ^ (k + 1) / ((2 : ℕ) : ℝ≥0) = v * 2 ^ k := by
    rw [Nat.cast_ofNat, pow_succ, ← mul_assoc, mul_div_assoc, div_self (two_ne_zero' ℝ≥0), mul_one]
  rw [e] at h
  exact h.symm

/-- The dyadic cell of level `k` around `v`. -/
def cl (v : ℝ≥0) (k : ℕ) : Set ℝ≥0 := cell k ⌊v * 2 ^ k⌋₊

lemma antitone_cl (v : ℝ≥0) : Antitone (cl v) := by
  refine antitone_nat_of_succ_le fun k u hu => ?_
  have h : ⌊u * 2 ^ (k + 1)⌋₊ = ⌊v * 2 ^ (k + 1)⌋₊ := hu
  show ⌊u * 2 ^ k⌋₊ = ⌊v * 2 ^ k⌋₊
  rw [← floor_half u k, ← floor_half v k, h]

lemma mem_cl {u v : ℝ≥0} {k : ℕ} (h : u ∈ cl v k) : (v : ℝ) < u + (1 / 2) ^ k ∧ (u : ℝ) < v + (1 / 2) ^ k := by
  have h' : ⌊u * 2 ^ k⌋₊ = ⌊v * 2 ^ k⌋₊ := h
  have key : ∀ a b : ℝ≥0, ⌊a * 2 ^ k⌋₊ = ⌊b * 2 ^ k⌋₊ → (b : ℝ) < a + (1 / 2) ^ k := by
    intro a b e
    have h1 := Nat.lt_floor_add_one (b * 2 ^ k)
    have h2 := Nat.floor_le (show (0 : ℝ≥0) ≤ a * 2 ^ k from zero_le)
    rw [← e] at h1
    have h3 : b * 2 ^ k < a * 2 ^ k + 1 := h1.trans_le (add_le_add h2 le_rfl)
    have h4 : (b : ℝ) * 2 ^ k < a * 2 ^ k + 1 := by exact_mod_cast h3
    have h5 : ((1 : ℝ) / 2) ^ k * 2 ^ k = 1 := by
      rw [← mul_pow]
      norm_num
    refine lt_of_mul_lt_mul_right ?_ (show (0 : ℝ) ≤ 2 ^ k by positivity)
    rw [add_mul, h5]
    exact h4
  exact ⟨key u v h', key v u h'.symm⟩

lemma tendsto_half : Tendsto (fun k : ℕ => ((1 : ℝ) / 2) ^ k) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

lemma iInter_cl (v : ℝ≥0) : ⋂ k, cl v k = {v} := by
  refine Set.ext fun u => ⟨fun h => ?_, fun h => mem_iInter.2 fun k => by rw [mem_singleton_iff.1 h]; exact mem_cell k _⟩
  rw [mem_iInter] at h
  have h1 : (v : ℝ) ≤ u := by
    refine le_of_tendsto_of_tendsto' (tendsto_const_nhds (x := (v : ℝ)) (f := (atTop : Filter ℕ))) ?_ fun k => (mem_cl (h k)).1.le
    simpa using (tendsto_const_nhds (x := (u : ℝ))).add tendsto_half
  have h2 : (u : ℝ) ≤ v := by
    refine le_of_tendsto_of_tendsto' (tendsto_const_nhds (x := (u : ℝ)) (f := (atTop : Filter ℕ))) ?_ fun k => (mem_cl (h k)).2.le
    simpa using (tendsto_const_nhds (x := (v : ℝ))).add tendsto_half
  exact NNReal.coe_injective (le_antisymm h2 h1)

lemma cl_subset_Ioi {ε v : ℝ≥0} (h : ε < v) : ∀ᶠ k in atTop, cl v k ⊆ Ioi ε := by
  have h1 : ∀ᶠ k : ℕ in atTop, ((1 : ℝ) / 2) ^ k < v - ε :=
    tendsto_half.eventually_lt_const (sub_pos.2 (NNReal.coe_lt_coe.2 h))
  filter_upwards [h1] with k hk u hu
  have := (mem_cl hu).1
  exact NNReal.coe_lt_coe.1 (by linarith)

/-! ## The points of a counting measure on a box -/

/-- The points of `m` in `[0,V] × (ε,∞)` are finitely many, of mass one, with different labels. -/
def Atoms (m : Measure (ℝ≥0 × ℝ≥0)) : Prop :=
  ∀ V ε : ℝ≥0, 0 < ε → ∃ S : Finset (ℝ≥0 × ℝ≥0), (∀ x ∈ S, x.1 ≤ V ∧ ε < x.2 ∧ m {x} = 1) ∧
    m (Iic V ×ˢ Ioi ε \ (S : Set (ℝ≥0 × ℝ≥0))) = 0 ∧ Set.InjOn Prod.fst (S : Set (ℝ≥0 × ℝ≥0))

lemma atoms_of {m : Measure (ℝ≥0 × ℝ≥0)}
    (hbox : ∀ k j i : ℕ, 1 ≤ i → ∃ n : ℕ, m (cell k j ×ˢ cell k i) = n)
    (hfin : ∀ V ε : ℝ≥0, 0 < ε → m (Iic V ×ˢ Ioi ε) ≠ ⊤)
    (hsep : ∀ V ε : ℝ≥0, 0 < ε → ∃ n : ℕ, ∀ j : ℕ, (j : ℝ≥0) ≤ V * 2 ^ n → m (cell n j ×ˢ Ioi ε) < 2) :
    Atoms m := by
  intro V ε hε
  set A := Iic V ×ˢ Ioi ε with hA
  set G : Set (ℝ≥0 × ℝ≥0) := {x | ∀ k j i : ℕ, m (cell k j ×ˢ cell k i) = 0 → x ∉ cell k j ×ˢ cell k i} with hG
  have hGc : m Gᶜ = 0 := by
    have e : Gᶜ ⊆ ⋃ k, ⋃ j, ⋃ i, ⋃ (_ : m (cell k j ×ˢ cell k i) = 0), cell k j ×ˢ cell k i := by
      intro x hx
      simp only [hG, mem_compl_iff, mem_ofPred_eq, not_forall, not_not, exists_prop] at hx
      obtain ⟨k, j, i, h1, h2⟩ := hx
      simp only [mem_iUnion, exists_prop]
      exact ⟨k, j, i, h1, h2⟩
    exact measure_mono_null e (measure_iUnion_null fun k => measure_iUnion_null fun j =>
      measure_iUnion_null fun i => measure_iUnion_null fun h => h)
  have h1le : ∀ x ∈ A ∩ G, 1 ≤ m {x} := fun x hx =>
    one_le_singleton hbox hx.2 (lt_trans hε hx.1.2)
  have hSfin : (A ∩ G).Finite := by
    by_contra hinf
    obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt (hfin V ε hε)
    obtain ⟨T, hT, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf n
    refine not_le.2 hn ?_
    calc (n : ℝ≥0∞) = ∑ _x ∈ T, 1 := by simp [hcard]
      _ ≤ ∑ x ∈ T, m {x} := Finset.sum_le_sum fun x hx => h1le x (hT hx)
      _ = m T := sum_measure_singleton
      _ ≤ m A := measure_mono (hT.trans inter_subset_left)
  obtain ⟨n, hn⟩ := hsep V ε hε
  have hbig : ∀ x ∈ A ∩ G, m (cell n ⌊x.1 * 2 ^ n⌋₊ ×ˢ Ioi ε) < 2 := fun x hx =>
    hn _ ((Nat.floor_le zero_le).trans (mul_le_mul' hx.1.1 le_rfl))
  have hone : ∀ x ∈ A ∩ G, m {x} = 1 := by
    intro x hx
    have hx2 : 0 < x.2 := lt_trans hε hx.1.2
    have h2 : ∀ᶠ k in atTop, m (cl x.1 k ×ˢ cl x.2 k) = 1 := by
      have h3 : ∀ᶠ k : ℕ in atTop, ((1 : ℝ) / 2) ^ k < x.2 :=
        tendsto_half.eventually_lt_const (NNReal.coe_pos.2 hx2)
      filter_upwards [eventually_ge_atTop n, cl_subset_Ioi hx.1.2, h3] with k hk1 hk2 hk3
      have hi : 1 ≤ ⌊x.2 * 2 ^ k⌋₊ := by
        rw [Nat.one_le_floor_iff]
        have h4 : ((1 : ℝ) / 2) ^ k * 2 ^ k = 1 := by
          rw [← mul_pow]
          norm_num
        have h5 : (1 : ℝ) ≤ x.2 * 2 ^ k := h4 ▸ mul_le_mul_of_nonneg_right hk3.le (by positivity)
        exact_mod_cast h5
      obtain ⟨c, hc⟩ := hbox k ⌊x.1 * 2 ^ k⌋₊ _ hi
      have hlow : (1 : ℝ≥0∞) ≤ m (cl x.1 k ×ˢ cl x.2 k) :=
        (h1le x hx).trans (measure_mono (singleton_subset_iff.2 ⟨mem_cell k x.1, mem_cell k x.2⟩))
      have hup : m (cl x.1 k ×ˢ cl x.2 k) < 2 :=
        lt_of_le_of_lt (measure_mono (prod_mono (antitone_cl x.1 hk1) hk2)) (hbig x hx)
      change m (cl x.1 k ×ˢ cl x.2 k) = c at hc
      rw [hc] at hlow hup ⊢
      have h6 : 1 ≤ c := by exact_mod_cast hlow
      have h7 : c < 2 := by exact_mod_cast hup
      have h8 : c = 1 := by omega
      rw [h8, Nat.cast_one]
    have hmeas : ∀ k, MeasurableSet (cl x.1 k ×ˢ cl x.2 k) := fun k =>
      (measurableSet_cell _ _).prod (measurableSet_cell _ _)
    have hanti : Antitone fun k => cl x.1 k ×ˢ cl x.2 k := fun a b h =>
      prod_mono (antitone_cl x.1 h) (antitone_cl x.2 h)
    have hfink : ∃ k, m (cl x.1 k ×ˢ cl x.2 k) ≠ ⊤ := by
      obtain ⟨k, hk⟩ := h2.exists
      exact ⟨k, hk ▸ ENNReal.one_ne_top⟩
    have ht := tendsto_measure_iInter_atTop (μ := m) (fun k => (hmeas k).nullMeasurableSet) hanti hfink
    have hI : ⋂ k, cl x.1 k ×ˢ cl x.2 k = {x} := by
      have e : ⋂ k, cl x.1 k ×ˢ cl x.2 k = (⋂ k, cl x.1 k) ×ˢ ⋂ k, cl x.2 k := by
        ext p
        simp only [mem_iInter, mem_prod]
        exact forall_and
      rw [e, iInter_cl, iInter_cl, singleton_prod_singleton]
    rw [hI] at ht
    exact tendsto_nhds_unique ht (tendsto_const_nhds.congr' (h2.mono fun k hk => hk.symm))
  refine ⟨hSfin.toFinset, fun x hx => ?_, ?_, ?_⟩
  · rw [hSfin.mem_toFinset] at hx
    exact ⟨hx.1.1, hx.1.2, hone x hx⟩
  · rw [hSfin.coe_toFinset]
    refine measure_mono_null (fun x hx => ?_) hGc
    exact fun h => hx.2 ⟨hx.1, h⟩
  · rw [hSfin.coe_toFinset]
    intro x hx y hy e
    by_contra hne
    have h1 : ({x, y} : Set (ℝ≥0 × ℝ≥0)) ⊆ cell n ⌊x.1 * 2 ^ n⌋₊ ×ˢ Ioi ε := by
      rintro z (rfl | rfl)
      · exact ⟨mem_cell _ _, hx.1.2⟩
      · exact ⟨by rw [e]; exact mem_cell _ _, hy.1.2⟩
    have h2 : m {x, y} = 2 := by
      rw [insert_eq, measure_union (disjoint_singleton.2 hne) (measurableSet_singleton _), hone x hx, hone y hy,
        one_add_one_eq_two]
    exact not_le.2 (hbig x hx) (h2 ▸ measure_mono h1)

lemma lab_atoms {m : Measure (ℝ≥0 × ℝ≥0)} (h : Atoms m) (V ε : ℝ≥0) (hε : 0 < ε) :
    {v | v ≤ V ∧ (ε : ℝ≥0∞) < lab m {v}}.Finite ∧
      ({v | v ≤ V ∧ (ε : ℝ≥0∞) < lab m {v}}.ncard : ℝ≥0∞) = m (Iic V ×ˢ Ioi ε) := by
  obtain ⟨S, hS, hS0, hinj⟩ := h V ε hε
  set A := Iic V ×ˢ Ioi ε with hA
  -- at a label with a point, the label measure is the size of that point
  have hlab : ∀ x : ℝ≥0 × ℝ≥0, x.1 ≤ V → 0 < x.2 → m {x} = 1 → lab m {x.1} = x.2 := by
    intro x hx1 hx2 hx
    have hnull : m ({x.1} ×ˢ Ioi 0 \ {x}) = 0 := by
      obtain ⟨u, -, hu0, hu⟩ := exists_seq_strictAnti_tendsto' (lt_min hε hx2)
      have hsub : {x.1} ×ˢ Ioi (0 : ℝ≥0) \ {x} ⊆ ⋃ k, ({x.1} ×ˢ Ioi (u k) \ {x}) := by
        rintro p ⟨⟨hp1, hp2⟩, hp3⟩
        obtain ⟨k, hk⟩ := (hu.eventually_lt_const hp2).exists
        exact mem_iUnion.2 ⟨k, ⟨hp1, hk⟩, hp3⟩
      refine measure_mono_null hsub (measure_iUnion_null fun k => ?_)
      obtain ⟨S', hS', hS'0, hinj'⟩ := h V (u k) (hu0 k).1
      have hxS : x ∈ (S' : Set (ℝ≥0 × ℝ≥0)) := by
        by_contra hc
        have h1 : ({x} : Set (ℝ≥0 × ℝ≥0)) ⊆ Iic V ×ˢ Ioi (u k) \ S' :=
          singleton_subset_iff.2 ⟨⟨hx1, (hu0 k).2.trans_le (min_le_right _ _)⟩, hc⟩
        have h2 := measure_mono_null h1 hS'0
        rw [hx] at h2
        exact one_ne_zero h2
      refine measure_mono_null (fun p hp => ?_) hS'0
      obtain ⟨⟨hp1, hp2⟩, hp3⟩ := hp
      refine ⟨⟨(show p.1 = x.1 from hp1).trans_le hx1, hp2⟩, fun hc => hp3 ?_⟩
      exact hinj' hc hxS hp1
    rw [lab_apply m (measurableSet_singleton _)]
    have e : ∫⁻ p in {x.1} ×ˢ univ, (p.2 : ℝ≥0∞) ∂m = ∫⁻ p in {x}, (p.2 : ℝ≥0∞) ∂m := by
      rw [← lintegral_indicator ((measurableSet_singleton _).prod .univ),
        ← lintegral_indicator (measurableSet_singleton x)]
      refine lintegral_congr_ae ?_
      have h1 : ∀ᵐ p ∂m, p ∉ ({x.1} ×ˢ Ioi (0 : ℝ≥0) \ {x}) := measure_eq_zero_iff_ae_notMem.1 hnull
      filter_upwards [h1] with p hp
      by_cases hpx : p = x
      · subst hpx
        rw [indicator_of_mem (show p ∈ {p.1} ×ˢ (univ : Set ℝ≥0) from ⟨rfl, mem_univ _⟩),
          indicator_of_mem (mem_singleton p)]
      rw [indicator_of_notMem (show p ∉ ({x} : Set (ℝ≥0 × ℝ≥0)) from hpx)]
      by_cases hp1 : p ∈ {x.1} ×ˢ (univ : Set ℝ≥0)
      · rw [indicator_of_mem hp1]
        have h2 : ¬ 0 < p.2 := fun h3 => hp ⟨⟨hp1.1, h3⟩, hpx⟩
        rw [nonpos_iff_eq_zero.1 (not_lt.1 h2), ENNReal.coe_zero]
      · rw [indicator_of_notMem hp1]
    rw [e, lintegral_singleton, hx, mul_one]
  have e : {v | v ≤ V ∧ (ε : ℝ≥0∞) < lab m {v}} = (S.image Prod.fst : Set ℝ≥0) := by
    rw [Finset.coe_image]
    refine Set.ext fun v => ⟨fun ⟨hv, hlt⟩ => ?_, ?_⟩
    · by_contra hc
      have h1 : lab m {v} ≤ ε := by
        by_cases hex : ∃ y : ℝ≥0 × ℝ≥0, y.1 = v ∧ 0 < y.2 ∧ m {y} = 1
        · obtain ⟨y, rfl, hy2, hy⟩ := hex
          rw [hlab y hv hy2 hy, ENNReal.coe_le_coe]
          by_contra hlt'
          have hyS : y ∈ (S : Set (ℝ≥0 × ℝ≥0)) := by
            by_contra hc'
            have h1 : ({y} : Set (ℝ≥0 × ℝ≥0)) ⊆ A \ S := singleton_subset_iff.2 ⟨⟨hv, not_le.1 hlt'⟩, hc'⟩
            have h2 := measure_mono_null h1 hS0
            rw [hy] at h2
            exact one_ne_zero h2
          exact hc ⟨y, hyS, rfl⟩
        · have h0 : m ({v} ×ˢ Ioi 0) = 0 := by
            obtain ⟨u, -, hu0, hu⟩ := exists_seq_strictAnti_tendsto' hε
            have hsub : {v} ×ˢ Ioi (0 : ℝ≥0) ⊆ ⋃ k, {v} ×ˢ Ioi (u k) := by
              rintro p ⟨hp1, hp2⟩
              obtain ⟨k, hk⟩ := (hu.eventually_lt_const hp2).exists
              exact mem_iUnion.2 ⟨k, hp1, hk⟩
            refine measure_mono_null hsub (measure_iUnion_null fun k => ?_)
            obtain ⟨S', hS', hS'0, -⟩ := h V (u k) (hu0 k).1
            refine measure_mono_null (fun p hp => ?_) hS'0
            obtain ⟨hp1, hp2⟩ := hp
            refine ⟨⟨(show p.1 = v from hp1).trans_le hv, hp2⟩, fun hc' => hex ?_⟩
            exact ⟨p, hp1, lt_trans (hu0 k).1 hp2, (hS' p hc').2.2⟩
          have h1 : ∫⁻ p in {v} ×ˢ univ, (p.2 : ℝ≥0∞) ∂m = 0 := by
            rw [← lintegral_indicator ((measurableSet_singleton _).prod .univ), ← lintegral_zero (μ := m)]
            refine lintegral_congr_ae ?_
            filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with p hp
            by_cases hp1 : p ∈ {v} ×ˢ (univ : Set ℝ≥0)
            · rw [indicator_of_mem hp1]
              have h2 : ¬ 0 < p.2 := fun h3 => hp ⟨hp1.1, h3⟩
              rw [nonpos_iff_eq_zero.1 (not_lt.1 h2), ENNReal.coe_zero]
            · rw [indicator_of_notMem hp1]
          rw [lab_apply m (measurableSet_singleton _), h1]
          exact zero_le
      exact not_le.2 hlt h1
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨h1, h2, h3⟩ := hS x hx
      refine ⟨h1, ?_⟩
      rw [hlab x h1 (lt_trans hε h2) h3]
      exact_mod_cast h2
  have hcard : m A = (S.card : ℝ≥0∞) := by
    have h1 : m A = m (S : Set (ℝ≥0 × ℝ≥0)) := by
      have hsub : (S : Set (ℝ≥0 × ℝ≥0)) ⊆ A := fun x hx => ⟨(hS x hx).1, (hS x hx).2.1⟩
      refine le_antisymm ?_ (measure_mono hsub)
      refine (measure_le_inter_add_diff m A S).trans ?_
      rw [hS0, add_zero]
      exact measure_mono inter_subset_right
    rw [h1, ← sum_measure_singleton, Finset.sum_congr rfl fun x hx => (hS x hx).2.2]
    simp
  refine ⟨e ▸ Finset.finite_toSet _, ?_⟩
  rw [e, ncard_coe_finset, Finset.card_image_of_injOn hinj, hcard]

/-! ## Gaps of the closed range -/

lemma path_subT {m : Measure (ℝ≥0 × ℝ≥0)} (hm : Good m) : MoT.Pf.S02_B3b.Path (subT m) :=
  ⟨strictMono_subT hm, tendsto_atTop_subT hm,
    fun v => continuousWithinAt_Ioi_iff_Ici.1 (continuousWithinAt_subT hm v), subT_zero hm⟩

lemma gapCount_subRange {m : Measure (ℝ≥0 × ℝ≥0)} (hm : Good m) (h : Atoms m) {δ : ℝ} (hδ : 0 < δ) (r : ℝ≥0) :
    let L := invR (subT m) r
    (gapCount (subRange m) δ r : ℝ≥0∞) ≤ m (Iic L ×ˢ Ioi δ.toNNReal) ∧
      m (Iic L ×ˢ Ioi δ.toNNReal) ≤ (gapCount (subRange m) δ r : ℝ≥0∞) + 1 := by
  intro L
  have hx := path_subT hm
  have hε : 0 < δ.toNNReal := Real.toNNReal_pos.2 hδ
  obtain ⟨hfin, hcard⟩ := lab_atoms h L δ.toNNReal hε
  set K := {v | v ≤ L ∧ (δ.toNNReal : ℝ≥0∞) < lab m {v}} with hK
  set J := {v | 0 < v ∧ (δ.toNNReal : ℝ≥0∞) < lab m {v} ∧ subT m v ≤ r} with hJ
  have hlabfin : ∀ v, lab m {v} ≠ ⊤ := fun v =>
    ne_top_of_le_ne_top (hm.fin v) (measure_mono (singleton_subset_iff.2 self_mem_Iic))
  have hjump : ∀ v, 0 < v → ((subT m v : ℝ) - Function.leftLim (subT m) v) = (lab m {v}).toReal := by
    intro v hv
    have h1 := subT_jump hm hv
    have h2 := congrArg (fun a : ℝ≥0 => (a : ℝ)) h1
    simp only [NNReal.coe_add, ENNReal.coe_toNNReal_eq_toReal] at h2
    linarith
  have hsize : ∀ v, δ < (lab m {v}).toReal ↔ (δ.toNNReal : ℝ≥0∞) < lab m {v} := by
    intro v
    rw [show (δ.toNNReal : ℝ≥0∞) = ENNReal.ofReal δ from rfl, ENNReal.ofReal_lt_iff_lt_toReal hδ.le (hlabfin v)]
  have hGJ : gapCount (subRange m) δ r = J.ncard := by
    have hbij : BijOn (fun v => (Function.leftLim (subT m) v, subT m v)) J
        {g : ℝ≥0 × ℝ≥0 | IsGap (subRange m) g.1 g.2 ∧ g.2 ≤ r ∧ δ < (g.2 : ℝ) - g.1} := by
      refine ⟨fun v hv => ?_, fun v _ w _ e => ?_, fun g hg => ?_⟩
      · obtain ⟨hv0, hvl, hvr⟩ := hv
        have h1 : δ < (subT m v : ℝ) - Function.leftLim (subT m) v := by
          rw [hjump v hv0]
          exact (hsize v).2 hvl
        refine ⟨(isGap_subRange_iff hm _ _).2 ⟨v, rfl, rfl, ?_⟩, hvr, h1⟩
        exact NNReal.coe_lt_coe.1 (sub_pos.1 (hδ.trans h1))
      · exact (strictMono_subT hm).injective (congrArg Prod.snd e)
      · obtain ⟨a, b⟩ := g
        obtain ⟨h1, h2, h3⟩ := hg
        obtain ⟨v, e1, e2, hab⟩ := (isGap_subRange_iff hm _ _).1 h1
        have hv0 : 0 < v := by
          refine pos_iff_ne_zero.2 fun hv => ?_
          have h4 : b = 0 := e2.symm.trans (by rw [hv, subT_zero hm])
          exact not_lt_zero (h4 ▸ hab)
        refine ⟨v, ⟨hv0, (hsize v).1 ?_, e2.trans_le h2⟩, Prod.ext e1 e2⟩
        rw [← hjump v hv0, e1, e2]
        exact h3
    unfold gapCount
    rw [← hbij.image_eq, hbij.injOn.ncard_image]
  have hJK : J ⊆ K := by
    rintro v ⟨-, h1, h2⟩
    refine ⟨?_, h1⟩
    have h3 := invR_mono hx h2
    rwa [invR_x hx] at h3
  have hKJ : K ⊆ insert L J := by
    rintro v ⟨h1, h2⟩
    rcases h1.lt_or_eq with h3 | h3
    · refine mem_insert_of_mem _ ⟨?_, h2, le_of_lt_invR h3⟩
      refine pos_iff_ne_zero.2 fun hv => ?_
      rw [hv, hm.zero] at h2
      exact not_lt_zero h2
    · rw [h3]
      exact mem_insert _ _
  have hJfin : J.Finite := hfin.subset hJK
  rw [← hcard, hGJ]
  refine ⟨by exact_mod_cast ncard_le_ncard hJK hfin, ?_⟩
  exact_mod_cast (ncard_le_ncard hKJ (hJfin.insert L)).trans (ncard_insert_le L J)

/-! ## The Poisson process -/

lemma stableJumps_Ioi {β : ℝ} (hβ : β ∈ Ioo (0 : ℝ) 1) {s : ℝ≥0} (hs : 0 < s) :
    stableJumps β (Ioi s) = ENNReal.ofReal ((s : ℝ) ^ (-β) / Real.Gamma (1 - β)) := by
  rw [← lintegral_indicator_one measurableSet_Ioi,
    lintegral_stableJumps β (show Measurable ((Ioi s).indicator (1 : ℝ≥0 → ℝ≥0∞)) from
      measurable_const.indicator measurableSet_Ioi),
    ← lintegral_tail hβ (NNReal.coe_pos.2 hs), ← lintegral_indicator measurableSet_Ioi,
    ← lintegral_indicator measurableSet_Ioi]
  refine lintegral_congr fun x => ?_
  by_cases h : (s : ℝ) < x
  · have h0 : 0 < x := lt_of_le_of_lt s.coe_nonneg h
    have h1 : s < x.toNNReal := Real.lt_toNNReal_iff_coe_lt.2 h
    rw [indicator_of_mem (show x ∈ Ioi (0 : ℝ) from h0), indicator_of_mem (show x ∈ Ioi (s : ℝ) from h),
      indicator_of_mem (show x.toNNReal ∈ Ioi s from h1), Pi.one_apply, mul_one]
  · have h1 : ¬ s < x.toNNReal := fun h' => h (Real.lt_toNNReal_iff_coe_lt.1 h')
    rw [indicator_of_notMem (show x ∉ Ioi (s : ℝ) from h)]
    by_cases h0 : x ∈ Ioi (0 : ℝ)
    · rw [indicator_of_mem h0, indicator_of_notMem (show x.toNNReal ∉ Ioi s from h1), mul_zero]
    · rw [indicator_of_notMem h0]

lemma stableInt_box (β : ℝ) (B J : Set ℝ≥0) : stableInt β (B ×ˢ J) = leb B * stableJumps β J := by
  unfold stableInt stableJumps
  exact Measure.prod_prod _ _

lemma leb_cell_le (n j : ℕ) : leb (cell n j) ≤ ((1 / 2) ^ n : ℝ≥0) := by
  have hsub : cell n j ⊆ {(j : ℝ≥0) / 2 ^ n} ∪ Ioc ((j : ℝ≥0) / 2 ^ n) (((j : ℝ≥0) + 1) / 2 ^ n) := by
    intro v hv
    have h1 : ⌊v * 2 ^ n⌋₊ = j := hv
    have h2 : (j : ℝ≥0) / 2 ^ n ≤ v := by
      rw [div_le_iff₀ (by positivity), ← h1]
      exact Nat.floor_le zero_le
    rcases h2.eq_or_lt with h | h
    · exact Or.inl h.symm
    refine Or.inr ⟨h, ?_⟩
    rw [le_div_iff₀ (by positivity), ← h1]
    exact (Nat.lt_floor_add_one _).le
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans_eq ?_)
  have e : ((j : ℝ≥0) + 1) / 2 ^ n - (j : ℝ≥0) / 2 ^ n = (1 / 2) ^ n := by
    rw [add_div, add_tsub_cancel_left, div_pow, one_pow]
  rw [leb_singleton, leb_Ioc, zero_add, e]

lemma poisson_two (lm : ℝ≥0) : poissonMeasure lm {k | 2 ≤ k} ≤ (lm : ℝ≥0∞) ^ 2 := by
  have e : {k : ℕ | 2 ≤ k} = ({0} ∪ {1})ᶜ := by
    ext k
    simp only [mem_ofPred_eq, mem_compl_iff, mem_union, mem_singleton_iff]
    omega
  rw [e, prob_compl_eq_one_sub ((measurableSet_singleton 0).union (measurableSet_singleton 1)),
    measure_union (by simp) (measurableSet_singleton 1), poissonMeasure_singleton, poissonMeasure_singleton,
    tsub_le_iff_right]
  simp only [pow_zero, pow_one, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, mul_one, div_one]
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_pow lm.coe_nonneg, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 := Real.add_one_le_exp (-(lm : ℝ))
  have h2 := Real.exp_pos (-(lm : ℝ))
  have h3 : (0 : ℝ) ≤ lm := lm.coe_nonneg
  nlinarith [mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ 1 + lm by positivity)]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : Ω → Measure (ℝ≥0 × ℝ≥0)} {β : ℝ}

lemma count_two (hN : IsPoisson N (stableInt β) P) {A : Set (ℝ≥0 × ℝ≥0)} (hA : MeasurableSet A)
    (hfin : stableInt β A ≠ ⊤) : P {ω | 2 ≤ N ω A} ≤ (stableInt β A) ^ 2 := by
  have hl := hN.law A hA hfin
  have h1 : P {ω | 2 ≤ N ω A} = ((poissonMeasure (stableInt β A).toNNReal).map fun k : ℕ => (k : ℝ≥0∞)) (Ici 2) := by
    rw [← hl.map_eq, Measure.map_apply_of_aemeasurable hl.aemeasurable measurableSet_Ici]
    rfl
  have e : (fun k : ℕ => (k : ℝ≥0∞)) ⁻¹' Ici 2 = {k | 2 ≤ k} := by
    ext k
    simp
  rw [h1, Measure.map_apply .of_discrete measurableSet_Ici, e]
  refine (poisson_two _).trans_eq ?_
  rw [ENNReal.coe_toNNReal hfin]

lemma count_nat (hN : IsPoisson N (stableInt β) P) {A : Set (ℝ≥0 × ℝ≥0)} (hA : MeasurableSet A)
    (hfin : stableInt β A ≠ ⊤) : ∀ᵐ ω ∂P, N ω A ≠ ⊤ := by
  have hl := hN.law A hA hfin
  have h1 : ∀ᵐ x ∂(P.map fun ω => N ω A), x ≠ ⊤ := by
    rw [hl.map_eq, ae_map_iff (p := fun x : ℝ≥0∞ => x ≠ ⊤) .of_discrete (measurableSet_singleton ⊤).compl]
    exact .of_forall fun k => ENNReal.natCast_ne_top k
  exact ae_of_ae_map hl.aemeasurable h1

lemma sep_stable (hβ : β ∈ Ioo (0 : ℝ) 1) (hN : IsPoisson N (stableInt β) P) (V : ℕ) {ε : ℝ≥0} (hε : 0 < ε) :
    ∀ᵐ ω ∂P, ∃ n : ℕ, ∀ j : ℕ, (j : ℝ≥0) ≤ V * 2 ^ n → N ω (cell n j ×ˢ Ioi ε) < 2 := by
  have hJ : stableJumps β (Ioi ε) ≠ ⊤ :=
    ne_top_of_le_ne_top (stableJumps_Ici hβ hε) (measure_mono Ioi_subset_Ici_self)
  set c := stableJumps β (Ioi ε) with hc
  set bad : ℕ → Set Ω := fun n => ⋃ j ∈ Finset.range (V * 2 ^ n + 1), {ω | 2 ≤ N ω (cell n j ×ˢ Ioi ε)} with hbad
  have hle : ∀ n, P (bad n) ≤ (V + 1 : ℝ≥0∞) * c ^ 2 * ((1 / 2 : ℝ≥0) ^ n : ℝ≥0) := by
    intro n
    set a : ℝ≥0∞ := (((1 / 2 : ℝ≥0) ^ n : ℝ≥0) : ℝ≥0∞) with ha
    have h1 : ∀ j, P {ω | 2 ≤ N ω (cell n j ×ˢ Ioi ε)} ≤ (a * c) ^ 2 := by
      intro j
      have hle' : stableInt β (cell n j ×ˢ Ioi ε) ≤ a * c := by
        rw [stableInt_box]
        exact mul_le_mul' (leb_cell_le n j) le_rfl
      refine (count_two hN ((measurableSet_cell n j).prod measurableSet_Ioi) ?_).trans (pow_le_pow_left' hle' 2)
      exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hJ) hle'
    have h2 : (V * 2 ^ n + 1 : ℕ) * a ≤ (V + 1 : ℝ≥0∞) := by
      have h3 : ((V * 2 ^ n + 1 : ℕ) : ℝ≥0) * (1 / 2 : ℝ≥0) ^ n ≤ V + 1 := by
        have h4 : (2 : ℝ≥0) ^ n * (1 / 2) ^ n = 1 := by
          rw [← mul_pow, mul_one_div, div_self (two_ne_zero' ℝ≥0), one_pow]
        push_cast
        rw [add_mul, mul_assoc, h4, mul_one, one_mul]
        refine add_le_add le_rfl (pow_le_one₀ zero_le ?_)
        exact div_le_one_of_le₀ one_le_two zero_le
      rw [ha]
      exact_mod_cast h3
    calc P (bad n) ≤ ∑ j ∈ Finset.range (V * 2 ^ n + 1), P {ω | 2 ≤ N ω (cell n j ×ˢ Ioi ε)} :=
          measure_biUnion_finset_le _ _
      _ ≤ ∑ _j ∈ Finset.range (V * 2 ^ n + 1), (a * c) ^ 2 := Finset.sum_le_sum fun j _ => h1 j
      _ = (V * 2 ^ n + 1 : ℕ) * a * c ^ 2 * a := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          ring
      _ ≤ (V + 1 : ℝ≥0∞) * c ^ 2 * a := by gcongr
  have ht : Tendsto (fun n => (V + 1 : ℝ≥0∞) * c ^ 2 * ((1 / 2 : ℝ≥0) ^ n : ℝ≥0)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => (((1 / 2 : ℝ≥0) ^ n : ℝ≥0) : ℝ≥0∞)) atTop (𝓝 0) := by
      rw [← ENNReal.coe_zero, ENNReal.tendsto_coe]
      exact NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by
        rw [div_lt_one two_pos]
        exact one_lt_two)
    have h2 := ENNReal.Tendsto.const_mul (a := (V + 1 : ℝ≥0∞) * c ^ 2) h1 (Or.inr (ENNReal.mul_ne_top
      (ENNReal.add_ne_top.2 ⟨ENNReal.natCast_ne_top V, ENNReal.one_ne_top⟩) (ENNReal.pow_ne_top hJ)))
    rwa [mul_zero] at h2
  have h0 : P (⋂ n, bad n) = 0 :=
    nonpos_iff_eq_zero.1 (ge_of_tendsto' ht fun n => (measure_mono (iInter_subset _ n)).trans (hle n))
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with ω hω
  rw [mem_iInter, not_forall] at hω
  obtain ⟨n, hn⟩ := hω
  refine ⟨n, fun j hj => not_le.1 fun h => hn ?_⟩
  refine mem_iUnion₂.2 ⟨j, Finset.mem_range.2 (Nat.lt_succ_of_le ?_), h⟩
  exact_mod_cast hj

lemma ae_atoms (hβ : β ∈ Ioo (0 : ℝ) 1) (hN : IsPoisson N (stableInt β) P) : ∀ᵐ ω ∂P, Atoms (N ω) := by
  obtain ⟨u, -, hu0, hu⟩ := exists_seq_strictAnti_tendsto' (show (0 : ℝ≥0) < 1 from one_pos)
  have hfin : ∀ᵐ ω ∂P, ∀ V k : ℕ, N ω (Iic (V : ℝ≥0) ×ˢ Ioi (u k)) ≠ ⊤ := by
    refine ae_all_iff.2 fun V => ae_all_iff.2 fun k => count_nat hN (measurableSet_Iic.prod measurableSet_Ioi) ?_
    rw [stableInt_box, leb_Iic]
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top
      (ne_top_of_le_ne_top (stableJumps_Ici hβ (hu0 k).1) (measure_mono Ioi_subset_Ici_self))
  have hsep : ∀ᵐ ω ∂P, ∀ V k : ℕ, ∃ n : ℕ, ∀ j : ℕ, (j : ℝ≥0) ≤ V * 2 ^ n → N ω (cell n j ×ˢ Ioi (u k)) < 2 :=
    ae_all_iff.2 fun V => ae_all_iff.2 fun k => sep_stable hβ hN V (hu0 k).1
  filter_upwards [ae_boxes hβ hN, hfin, hsep] with ω h1 h2 h3
  refine atoms_of h1 (fun V ε hε => ?_) (fun V ε hε => ?_)
  · obtain ⟨W, hW⟩ := exists_nat_ge V
    obtain ⟨k, hk⟩ := (hu.eventually_lt_const hε).exists
    exact ne_top_of_le_ne_top (h2 W k) (measure_mono (prod_mono (Iic_subset_Iic.2 hW) (Ioi_subset_Ioi hk.le)))
  · obtain ⟨W, hW⟩ := exists_nat_ge V
    obtain ⟨k, hk⟩ := (hu.eventually_lt_const hε).exists
    obtain ⟨n, hn⟩ := h3 W k
    refine ⟨n, fun j hj => lt_of_le_of_lt (measure_mono (prod_mono_right (Ioi_subset_Ioi hk.le))) (hn j ?_)⟩
    exact hj.trans (mul_le_mul' hW le_rfl)

end MoT.Pf.S02_B6
