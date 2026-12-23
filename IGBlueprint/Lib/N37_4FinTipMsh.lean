import IGBlueprint.Lib.N30_5FinMkMesh2
import IGBlueprint.Lib.N30_5FinMkMesh
import IGBlueprint.Lib.N30_5FinMkCut
import IGBlueprint.Lib.N30_5FinMkNor
import IGBlueprint.Lib.N26_1FinShift

/-!
# Node 37.4: conditional normality at a random time, from the rational times

`nor_at`: records `R t` which increase with the rational time `t`, a variable `Y` which is conditionally normal given each of them with the
variance `v t`, continuous and nonincreasing in `t`, and a random time `T` on an event `E` with a record `F`. If on `{s ≤ T < t}` the record
`F` is a function of `R t` and `R s` is a function of `F`, then `Y` is conditionally normal given `F` on `E`, with the variance `v T`.
There is no filtration, so that the time `T` may be chosen after the exceptional sets of the rational times.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N22_1Fin

variable {Ω X Z : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Z] {J : Measure Ω}

/-- A rational cell of a random time. -/
def cell (E : Set Ω) (T : Ω → ℝ) (s t : ℚ) : Set Ω := {y | y ∈ E ∧ (s : ℝ) ≤ T y ∧ T y < t}

/-- The mesh point as a rational number. -/
def loq (M q k : ℕ) : ℚ := -(M : ℚ) + k / 2 ^ q

theorem loq_eq (M q k : ℕ) : ((loq M q k : ℚ) : ℝ) = N30_5FinMk.lo M q k := by unfold loq N30_5FinMk.lo; push_cast; ring

theorem loq_lt (M q k : ℕ) : loq M q k < loq M q (k + 1) := by
  unfold loq
  have : (0 : ℚ) < 2 ^ q := by positivity
  have h : (k : ℚ) / 2 ^ q < ((k + 1 : ℕ) : ℚ) / 2 ^ q := by
    rw [div_lt_div_iff_of_pos_right this]; exact_mod_cast Nat.lt_succ_self k
  linarith

/-- The data at a random time. -/
structure AtTime (J : Measure Ω) (R : ℚ → Ω → X) (E : Set Ω) (T : Ω → ℝ) (F : Ω → Z) : Prop where
  setE : MeasurableSet E
  measT : Measurable T
  up : ∀ s t : ℚ, s < t → Known J (observed (R t)) (cell E T s t) ∧
    ∃ f : X → Z, Measurable f ∧ ∀ᵐ y ∂J, y ∈ cell E T s t → F y = f (R t y)
  dn : ∀ s t : ℚ, s < t → Known J (observed F) (cell E T s t) ∧ ∃ f : Z → X, Measurable f ∧ ∀ᵐ y ∂J, y ∈ cell E T s t → R s y = f (F y)

variable {R : ℚ → Ω → X} {E : Set Ω} {T : Ω → ℝ} {F : Ω → Z}

theorem AtTime.meas (h : AtTime J R E T F) (s t : ℚ) : MeasurableSet (cell E T s t) :=
  h.setE.inter ((measurableSet_le measurable_const h.measT).inter (measurableSet_lt h.measT measurable_const))

theorem AtTime.gUp (h : AtTime J R E T F) {s t : ℚ} (hst : s < t) {A : Set Ω} (hA : MeasurableSet[readSigma J F] A) :
    MeasurableSet[readSigma J (R t)] (A ∩ cell E T s t) := by
  obtain ⟨hAm, C, hC, hAC⟩ := mem_readSigma.1 hA
  obtain ⟨h1, f, hf, hfe⟩ := h.up s t hst
  obtain ⟨D, hD, hBD⟩ := known_iff.1 h1
  refine mem_readSigma.2 ⟨hAm.inter (h.meas s t), f ⁻¹' C ∩ D, (hf hC).inter hD, ?_⟩
  filter_upwards [hAC, hBD, hfe] with y h2 h3 h4
  constructor
  · rintro ⟨h5, h6⟩
    exact ⟨by rw [mem_preimage, ← h4 h6]; exact h2.1 h5, h3.1 h6⟩
  · rintro ⟨h5, h6⟩
    have h7 := h3.2 h6
    exact ⟨h2.2 (by rw [h4 h7]; exact h5), h7⟩

theorem AtTime.gDn (h : AtTime J R E T F) {s t : ℚ} (hst : s < t) {A : Set Ω} (hA : MeasurableSet[readSigma J (R s)] A) :
    MeasurableSet[readSigma J F] (A ∩ cell E T s t) := by
  obtain ⟨hAm, C, hC, hAC⟩ := mem_readSigma.1 hA
  obtain ⟨h1, f, hf, hfe⟩ := h.dn s t hst
  obtain ⟨D, hD, hBD⟩ := known_iff.1 h1
  refine mem_readSigma.2 ⟨hAm.inter (h.meas s t), f ⁻¹' C ∩ D, (hf hC).inter hD, ?_⟩
  filter_upwards [hAC, hBD, hfe] with y h2 h3 h4
  constructor
  · rintro ⟨h5, h6⟩
    exact ⟨by rw [mem_preimage, ← h4 h6]; exact h2.1 h5, h3.1 h6⟩
  · rintro ⟨h5, h6⟩
    have h7 := h3.2 h6
    exact ⟨h2.2 (by rw [h4 h7]; exact h5), h7⟩

/-- A function known at the lower end of a cell, on this cell. -/
theorem meas_ind (G L : MeasurableSpace Ω) {B : Set Ω} (hB : MeasurableSet[G] B) (h : ∀ A, MeasurableSet[L] A → MeasurableSet[G] (A ∩ B))
    {g : Ω → ℝ} (hg : Measurable[L] g) : Measurable[G] (B.indicator g) := by
  intro A hA
  have e : B.indicator g ⁻¹' A = (g ⁻¹' A ∩ B) ∪ (Bᶜ ∩ {_y | (0 : ℝ) ∈ A}) := by
    ext y
    by_cases hy : y ∈ B
    · simp [hy]
    · simp [hy]
  rw [e]
  refine @MeasurableSet.union Ω G _ _ (h _ (hg hA)) (@MeasurableSet.inter Ω G _ _ (@MeasurableSet.compl Ω _ G hB) ?_)
  by_cases h0 : (0 : ℝ) ∈ A
  · simp [h0]
  · simp [h0]

/-- A bounded part of the random time. -/
theorem AtTime.trunc (h : AtTime J R E T F) (hR : ∀ s t : ℚ, s ≤ t → ∃ f : X → X, Measurable f ∧ ∀ᵐ y ∂J, f (R t y) = R s y) (M : ℚ) :
    AtTime J R (E ∩ {y | T y < M}) T F := by
  have hs : ∀ s t : ℚ, s < min t M → cell (E ∩ {y | T y < M}) T s t = cell E T s (min t M) := fun s t _ => by
    ext y
    simp only [cell, mem_inter_iff, mem_ofPred_eq, Rat.cast_min, lt_min_iff]
    tauto
  have he : ∀ s t : ℚ, ¬ s < min t M → cell (E ∩ {y | T y < M}) T s t = ∅ := fun s t hst => by
    refine eq_empty_of_forall_notMem fun y ⟨⟨_, h1⟩, h2, h3⟩ => hst (lt_min ?_ ?_)
    · exact_mod_cast h2.trans_lt h3
    · exact_mod_cast h2.trans_lt h1
  have hk : ∀ {Y : Type} [MeasurableSpace Y] (G : Ω → Y), Known J (observed G) ∅ := fun G => known_iff.2 ⟨∅, .empty, ae_of_all _ fun _ => by simp⟩
  refine ⟨h.setE.inter (measurableSet_lt h.measT measurable_const), h.measT, fun s t hst => ?_, fun s t hst => ?_⟩
  · by_cases h0 : s < min t M
    · rw [hs s t h0]
      obtain ⟨h1, f, hf, hfe⟩ := h.up _ _ h0
      obtain ⟨f', hf', hfe'⟩ := hR _ _ (min_le_left t M)
      obtain ⟨C, hC, hCe⟩ := known_iff.1 h1
      refine ⟨known_iff.2 ⟨f' ⁻¹' C, hf' hC, ?_⟩, f ∘ f', hf.comp hf', ?_⟩
      · filter_upwards [hCe, hfe'] with y h2 h3
        rw [h2, mem_preimage, h3]
      · filter_upwards [hfe, hfe'] with y h2 h3 h4
        rw [h2 h4, ← h3]; rfl
    · rw [he s t h0]
      obtain ⟨-, f, hf, -⟩ := h.up s t hst
      exact ⟨hk _, f, hf, ae_of_all _ fun y hy => absurd hy (notMem_empty y)⟩
  · by_cases h0 : s < min t M
    · rw [hs s t h0]; exact h.dn _ _ h0
    · rw [he s t h0]
      obtain ⟨-, f, hf, -⟩ := h.dn s t hst
      exact ⟨hk _, f, hf, ae_of_all _ fun y hy => absurd hy (notMem_empty y)⟩

/-- **Conditional normality at a random time.** -/
theorem nor_at [IsProbabilityMeasure J] (h : AtTime J R E T F) {Y : Ω → ℝ} (hY : AEMeasurable Y J) {v : ℝ → Ω → ℝ} {Λ : ℝ}
    (hR : ∀ s t : ℚ, s ≤ t → ∃ f : X → X, Measurable f ∧ ∀ᵐ y ∂J, f (R t y) = R s y)
    (hv : ∀ t : ℚ, ∃ g : Ω → ℝ, Measurable[readSigma J (R t)] g ∧ v t =ᵐ[J] g)
    (hN : ∀ t : ℚ, N30_5Fin.Nor J (readSigma J (R t)) univ Y (v t))
    (hc : ∀ᵐ y ∂J, (Continuous fun t => v t y) ∧ Antitone (fun t => v t y) ∧ ∀ t, 0 ≤ v t y ∧ v t y ≤ Λ) :
    N30_5Fin.Nor J (readSigma J F) E Y fun y => v (T y) y := by
  choose g hgm hg using hv
  have hgA : ∀ᵐ y ∂J, ∀ t : ℚ, v t y = g t y := ae_all_iff.2 hg
  -- one bounded part
  have key : ∀ M : ℕ, N30_5Fin.Nor J (readSigma J F) (cell E T (-(M : ℚ)) M) Y fun y => v (T y) y := by
    intro M
    have hEc : cell E T (-(M : ℚ)) M = cell (E ∩ {y | T y < (M : ℚ)}) T (-(M : ℚ)) M := by
      ext y; simp only [cell, mem_inter_iff, mem_ofPred_eq]; tauto
    rw [hEc]
    replace h := h.trunc hR M
    set E := E ∩ {y | T y < (M : ℚ)} with hEdef
    set N : ℕ → ℕ := fun q => 2 * M * 2 ^ q with hN'
    set B : ℕ → ℕ → Set Ω := fun q k => cell E T (loq M q k) (loq M q (k + 1)) with hB
    set L : ℕ → ℕ → MeasurableSpace Ω := fun q k => readSigma J (R (loq M q k)) with hL
    set H : ℕ → ℕ → MeasurableSpace Ω := fun q k => readSigma J (R (loq M q (k + 1))) with hH
    have hLH : ∀ q k, L q k ≤ H q k := fun q k => by
      obtain ⟨f, hf, hfe⟩ := hR _ _ (loq_lt M q k).le
      exact N26_1Fin.readSigma_mono hf hfe
    have hEU : ∀ q, cell E T (-(M : ℚ)) M = ⋃ k ∈ Finset.range (N q), B q k := fun q => by
      ext y
      have h1 := N30_5FinMk.mesh_cover M q (T y)
      simp only [mem_iUnion, exists_prop, hB, cell, mem_ofPred_eq]
      constructor
      · rintro ⟨h2, h3, h4⟩
        push_cast at h3 h4
        obtain ⟨k, hk, h5⟩ := h1.1 ⟨h3, h4⟩
        exact ⟨k, hk, h2, by rw [loq_eq]; exact h5.1, by rw [loq_eq]; exact h5.2⟩
      · rintro ⟨k, hk, h2, h3, h4⟩
        rw [loq_eq] at h3 h4
        have h5 := h1.2 ⟨k, hk, h3, h4⟩
        exact ⟨h2, by push_cast; exact h5.1, by push_cast; exact h5.2⟩
    have hBG : ∀ q k, MeasurableSet[readSigma J F] (B q k) := fun q k => by
      have := h.gDn (loq_lt M q k) (A := univ) MeasurableSet.univ
      rwa [univ_inter] at this
    -- the variance
    let W : ℕ → Ω → ℝ := fun q y => ∑ k ∈ Finset.range (N q), (B q k).indicator (g (loq M q k)) y
    have hWm : ∀ q, Measurable[readSigma J F] (W q) := fun q => by
      have h1 : ∀ k, Measurable[readSigma J F] ((B q k).indicator (g (loq M q k))) := fun k =>
        meas_ind (readSigma J F) (L q k) (hBG q k) (fun A hA => h.gDn (loq_lt M q k) hA) (hgm _)
      let := readSigma J F
      exact Finset.measurable_fun_sum _ fun k _ => h1 k
    let V : Ω → ℝ := fun y => limsup (fun q => W q y) atTop
    have hVm : Measurable[readSigma J F] V := by
      let := readSigma J F
      exact Measurable.limsup hWm
    have hdisj : ∀ q k k', k ≠ k' → Disjoint (B q k) (B q k') := fun q k k' hkk => by
      refine disjoint_left.2 ?_
      rintro y ⟨-, h2, h3⟩ ⟨-, h4, h5⟩
      rw [loq_eq] at h2 h3 h4 h5
      rcases lt_or_gt_of_ne hkk with h6 | h6
      · exact absurd (h3.trans_le (N30_5FinMk.lo_mono M q (Nat.succ_le_of_lt h6))) (not_lt.2 h4)
      · exact absurd (h5.trans_le (N30_5FinMk.lo_mono M q (Nat.succ_le_of_lt h6))) (not_lt.2 h2)
    have hWB : ∀ q k y, k ∈ Finset.range (N q) → y ∈ B q k → W q y = g (loq M q k) y := fun q k y hk hy => by
      show ∑ k' ∈ Finset.range (N q), (B q k').indicator (g (loq M q k')) y = _
      rw [Finset.sum_eq_single_of_mem k hk fun k' _ hkk => indicator_of_notMem
        (fun h' => disjoint_left.1 (hdisj q k' k hkk) h' hy) _, indicator_of_mem hy]
    have hVe : ∀ᵐ y ∂J, y ∈ cell E T (-(M : ℚ)) M → V y = v (T y) y := by
      filter_upwards [hc, hgA] with y h1 h2 hy
      refine Tendsto.limsup_eq ?_
      have h3 : ∀ q, ∃ s : ℝ, |s - T y| ≤ 1 / 2 ^ q ∧ W q y = v s y := fun q => by
        have h4 := hy
        rw [hEU q] at h4
        obtain ⟨k, hk, h5⟩ := mem_iUnion₂.1 h4
        refine ⟨loq M q k, ?_, (hWB q k y hk h5).trans (h2 _).symm⟩
        obtain ⟨-, h6, h7⟩ := h5
        rw [loq_eq] at h6 h7 ⊢
        have h8 : N30_5FinMk.lo M q (k + 1) = N30_5FinMk.lo M q k + 1 / 2 ^ q := by unfold N30_5FinMk.lo; push_cast; ring
        rw [h8] at h7
        rw [abs_sub_comm, abs_of_nonneg (by linarith)]; exact (sub_lt_iff_lt_add'.2 h7).le
      choose s hs1 hs2 using h3
      have h4 : Tendsto s atTop (𝓝 (T y)) := by
        rw [tendsto_iff_dist_tendsto_zero]
        have h5 := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
        refine squeeze_zero (g := fun q => (1 / 2 : ℝ) ^ q) (fun _ => dist_nonneg) (fun q => ?_) h5
        rw [Real.dist_eq, one_div_pow]; exact hs1 q
      exact ((h1.1.tendsto _).comp h4).congr fun q => (hs2 q).symm
    have hfin : N30_5Fin.Nor J (readSigma J F) (cell E T (-(M : ℚ)) M) Y V := by
      refine N30_5Fin.meshNor (readSigma J F) J N L H (cell E T (-(M : ℚ)) M) univ B Y V (fun _ _ => Y) (fun q k => g (loq M q k))
        (fun q k => g (loq M q (k + 1))) (max Λ 0) (N21_3.readSigma_le J F) hLH (fun q k => N21_3.readSigma_le J _) ?_ (fun q k => MeasurableSet.univ)
        hBG hEU hdisj (fun q k => subset_univ _) (fun q k A hA => h.gUp (loq_lt M q k) hA) (fun q k A hA => h.gDn (loq_lt M q k) hA)
        hY (fun _ _ => hY) (fun q k => ⟨fun _ => 0, measurable_const, ae_of_all _ fun y _ => (add_zero _).symm⟩)
        (fun q k => N30_5FinMk.nor_mono (hN _) (hgA.mono fun y hy _ => ⟨trivial, hy _⟩))
        (fun q k => N30_5FinMk.nor_mono (hN _) (hgA.mono fun y hy _ => ⟨trivial, hy _⟩)) hVm (fun q k => hgm _) (fun q k => hgm _)
        (fun q k => ?_) (fun q k => ?_) (fun q => ?_) ?_
      · rw [hEU 0]
        exact @Finset.measurableSet_biUnion Ω ℕ (readSigma J F) _ _ fun k _ => hBG 0 k
      · filter_upwards [hc, hgA] with y h1 h2 _
        rw [← h2, ← h2]
        exact ⟨(h1.2.2 _).1, h1.2.1 (Rat.cast_le.2 (loq_lt M q k).le), (h1.2.2 _).2.trans (le_max_left _ _)⟩
      · by_cases hk : k ∈ Finset.range (N q)
        · filter_upwards [hc, hgA, hVe] with y h1 h2 h3 hy
          have h4 : y ∈ cell E T (-(M : ℚ)) M := by rw [hEU q]; exact mem_biUnion hk hy
          rw [← h2, ← h2, h3 h4]
          exact ⟨h1.2.1 hy.2.2.le, h1.2.1 hy.2.1⟩
        · refine ae_of_all _ fun y hy => absurd ?_ hk
          have h5 : T y < (M : ℚ) := hy.1.2
          have h6 := hy.2.1
          rw [loq_eq] at h6
          rw [Finset.mem_range]
          by_contra h7
          have h8 := N30_5FinMk.lo_mono M q (not_lt.1 h7)
          rw [hN', N30_5FinMk.lo_end] at h8
          push_cast at h5
          linarith
      · filter_upwards [hc, hgA] with y h1 h2 _
        have h3 := N30_5FinMk.mesh_bound h1.2.1 M q
        have h4 : ∀ k, g (loq M q k) y = v (N30_5FinMk.lo M q k) y := fun k => by rw [← h2, loq_eq]
        simp_rw [h4]
        refine h3.trans (sq_le_sq' ?_ ?_)
        · have := h1.2.1 (show (-(M : ℝ)) ≤ M by linarith [(Nat.cast_nonneg M : (0 : ℝ) ≤ M)])
          simp only at this
          linarith [le_max_right Λ 0]
        · linarith [(h1.2.2 (-(M : ℝ))).2, (h1.2.2 (M : ℝ)).1, le_max_left Λ 0]
      · filter_upwards [hc, hgA] with y h1 h2 _
        have h4 : ∀ q k, g (loq M q k) y = v (N30_5FinMk.lo M q k) y := fun q k => by rw [← h2, loq_eq]
        simp_rw [h4]
        exact N30_5FinMk.mesh_tendsto h1.1 h1.2.1 M
    exact N30_5FinMk.nor_mono hfin (hVe.mono fun y h1 h2 => ⟨h2, h1 h2⟩)
  refine N30_5FinMk.nor_glue (A := fun M : ℕ => cell E T (-(M : ℚ)) M) (fun M => ?_) (fun M => ?_) (ae_of_all _ fun y hy => ?_)
  · by_cases h0 : (-(M : ℚ)) < M
    · have := h.gDn h0 (A := univ) MeasurableSet.univ
      rwa [univ_inter] at this
    · have : cell E T (-(M : ℚ)) M = ∅ := eq_empty_of_forall_notMem fun y ⟨_, h2, h3⟩ => h0 (by exact_mod_cast h2.trans_lt h3)
      rw [this]; exact @MeasurableSet.empty Ω (readSigma J F)
  · exact N30_5FinMk.nor_mono (key M) (ae_of_all _ fun y hy => ⟨hy.1, rfl⟩)
  · obtain ⟨M, hM⟩ := exists_nat_gt |T y|
    have := abs_lt.1 hM
    exact ⟨M, hy, by push_cast; exact this.1.le, by push_cast; exact this.2⟩

end IGBlueprint.Lib.N37_4Fin
