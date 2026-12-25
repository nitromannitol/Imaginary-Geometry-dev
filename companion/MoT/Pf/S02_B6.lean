import MoT.Pf.S02_B5
import MoT.Pf.S02_B6d
import MoT.Pf.S02_B6e

/-!
# 2.B6, Lemma 2.1: regeneration with the observed process

The index is that of the regenerative set. For `β = 1` the set is the half line and the local time is the time. For `β < 1`
the set has the law of the closed range of the stable subordinator; the local time is the limit of the normalized count of
gaps, computed from the events "`F` meets `[s,t]`", and so is adapted. The pair of the inverse local time and the observed
process is a Lévy process by regeneration at the inverse.
-/

set_option autoImplicit false
noncomputable section

namespace MoT.Pf.S02_B6

open MeasureTheory ProbabilityTheory Set Filter Topology MoT.Lev MoT.Pf.S02_B3 MoT.Pf.S02_B3b
open scoped NNReal ENNReal Classical

section

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ}
  {F : Ω → Set ℝ≥0} {X : ℝ≥0 → Ω → E}

/-- The conclusion from a clock which is a measurable function of the next-point process. -/
theorem assemble (h : IsRegen 𝓕 F X P) {β : ℝ} {ℓ : ℝ≥0 → Ω → ℝ≥0} (had : ∀ t, Measurable[𝓕 t] (ℓ t))
    (hℓ : ∀ ω, Clk (path ℓ ω)) (hF : ∀ᵐ ω ∂P, IsClock (F ω) (path ℓ ω)) {Λ : (ℝ≥0 → ℝ≥0) → ℝ≥0 → ℝ≥0}
    (hΛm : ∀ t, Measurable fun D => Λ D t) (hΛ : ∀ᵐ ω ∂P, Λ (next (F ω)) = path ℓ ω)
    (hR : ∀ᵐ ω ∂P, ∀ s ∈ F ω, Λ (next (shiftSet (F ω) s)) = fun t => path ℓ ω (s + t) - path ℓ ω s)
    (hsub : IsStableSub β 1 (fun v ω => (invR (path ℓ ω) v : ℝ)) P)
    (hgaps : β < 1 → ∀ᵐ ω ∂P, GapClock β (F ω) (path ℓ ω)) : IsLocalTime 𝓕 F X β ℓ P where
  adapted := had
  clock := hF
  sub := hsub
  range := by
    filter_upwards [hF, h.closed] with ω h1 h2
    exact ((hℓ ω).closure_range_invR h1 h2).symm
  levy := by
    refine levy_of h had hℓ hF hΛm hΛ hR ?_
    filter_upwards [hsub.zero] with ω hω
    exact NNReal.coe_eq_zero.1 hω
  gaps := hgaps

/-! ## The case of the half line -/

lemma stable_one {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'} [IsProbabilityMeasure Q] :
    IsStableSub 1 1 (fun (v : ℝ≥0) (_ : Ω') => (v : ℝ)) Q := by
  refine
    { meas := fun _ => aemeasurable_const
      zero := .of_forall fun _ => NNReal.coe_zero
      indep := fun n t _ => ?_
      stat := fun s t hst => ?_
      cadlag := .of_forall fun _ => ?_
      mono := .of_forall fun _ a b hab => NNReal.coe_le_coe.2 hab
      laplace := fun v q _ => ?_ }
  · refine (iIndepFun_iff_measure_inter_preimage_eq_mul).2 fun s A _ => ?_
    by_cases hA : ∀ i ∈ s, ((t i.succ : ℝ) - (t i.castSucc : ℝ)) ∈ A i
    · have h1 : ∀ i ∈ s, (fun _ : Ω' => (t i.succ : ℝ) - (t i.castSucc : ℝ)) ⁻¹' A i = univ :=
        fun i hi => eq_univ_of_forall fun _ => hA i hi
      rw [iInter₂_congr h1, Finset.prod_congr rfl fun i hi => by rw [h1 i hi]]
      simp
    · push Not at hA
      obtain ⟨i, hi, hn⟩ := hA
      have h1 : (fun _ : Ω' => (t i.succ : ℝ) - (t i.castSucc : ℝ)) ⁻¹' A i = ∅ :=
        eq_empty_of_forall_notMem fun _ h => hn h
      have h2 : (⋂ j ∈ s, (fun _ : Ω' => (t j.succ : ℝ) - (t j.castSucc : ℝ)) ⁻¹' A j) = ∅ :=
        eq_empty_of_forall_notMem fun ω h => by
          have := mem_iInter₂.1 h i hi
          rw [h1] at this
          exact this
      rw [h2, measure_empty, Finset.prod_eq_zero hi (by rw [h1, measure_empty])]
  · have e : (fun _ : Ω' => (t : ℝ) - s) = fun _ => ((t - s : ℝ≥0) : ℝ) := by
      funext
      rw [NNReal.coe_sub hst]
    rw [e]
    exact IdentDistrib.refl aemeasurable_const
  · exact ⟨fun _ => NNReal.continuous_coe.continuousWithinAt,
      fun x => ⟨_, NNReal.continuous_coe.continuousWithinAt⟩⟩
  · simp [mul_comm]

lemma full_case (h : IsRegen 𝓕 F X P) (hF : ∀ᵐ ω ∂P, F ω = univ) :
    ∃ ℓ : ℝ≥0 → Ω → ℝ≥0, IsLocalTime 𝓕 F X 1 ℓ P := by
  have hc : Clk (fun t : ℝ≥0 => t) := ⟨continuous_id, monotone_id, rfl, tendsto_id⟩
  have hinv : ∀ v : ℝ≥0, invR (fun t : ℝ≥0 => t) v = v := fun v => csInf_Ioi
  refine ⟨fun t _ => t, assemble h (Λ := fun _ t => t) (fun t => measurable_const) (fun _ => hc) ?_
    (fun _ => measurable_const) (.of_forall fun _ => rfl) (.of_forall fun _ s _ => ?_) ?_
    fun h1 => absurd h1 (lt_irrefl _)⟩
  · filter_upwards [hF] with ω hω
    refine ⟨hc.cont, hc.mono, hc.zero, hc.top, fun t => ?_⟩
    rw [hω]
    refine iff_of_true (mem_univ _) fun ε hε => ?_
    exact lt_of_le_of_lt tsub_le_self (lt_add_of_pos_right _ hε)
  · funext t
    exact (add_tsub_cancel_left s t).symm
  · have e : (fun (v : ℝ≥0) (ω : Ω) => (invR (path (fun t (_ : Ω) => t) ω) v : ℝ))
        = fun (v : ℝ≥0) (_ : Ω) => (v : ℝ) := by
      funext v ω
      exact congrArg _ (hinv v)
    rw [e]
    exact stable_one

/-! ## The case `β < 1` -/

/-- The gaps of `F - s` are the gaps of `F` after `s`. -/
lemma isGap_shiftSet {F : Set ℝ≥0} {s a b : ℝ≥0} : IsGap (shiftSet F s) a b ↔ IsGap F (s + a) (s + b) := by
  constructor
  · intro h
    refine ⟨add_lt_add_of_le_of_lt le_rfl h.lt, h.left, h.right, fun t ht hF => ?_⟩
    have hs : s ≤ t := le_self_add.trans ht.1.le
    refine h.empty (t - s) ⟨lt_tsub_iff_left.2 ht.1, (tsub_lt_iff_left hs).2 ht.2⟩ ?_
    show s + (t - s) ∈ F
    rwa [add_tsub_cancel_of_le hs]
  · intro h
    exact ⟨lt_of_add_lt_add_left h.lt, h.left, h.right, fun t ht hF =>
      h.empty (s + t) ⟨add_lt_add_of_le_of_lt le_rfl ht.1, add_lt_add_of_le_of_lt le_rfl ht.2⟩ hF⟩

lemma gapCount_shift {F : Set ℝ≥0} {s : ℝ≥0} (hs : s ∈ F) {δ : ℝ} (hδ : 0 < δ) (t : ℝ≥0) :
    gapCount F δ s + gapCount (shiftSet F s) δ t = gapCount F δ (s + t) := by
  set G : ℝ≥0 → Set (ℝ≥0 × ℝ≥0) := fun u => {g | IsGap F g.1 g.2 ∧ g.2 ≤ u ∧ δ < (g.2 : ℝ) - g.1} with hG
  set G' : Set (ℝ≥0 × ℝ≥0) := {g | IsGap (shiftSet F s) g.1 g.2 ∧ g.2 ≤ t ∧ δ < (g.2 : ℝ) - g.1} with hG'
  set f : ℝ≥0 × ℝ≥0 → ℝ≥0 × ℝ≥0 := fun g => (s + g.1, s + g.2) with hf
  have hfi : Function.Injective f := fun a b e => by
    simp only [hf, Prod.mk.injEq, add_right_inj] at e
    exact Prod.ext e.1 e.2
  have hsub : ∀ g : ℝ≥0 × ℝ≥0, ((s + g.2 : ℝ≥0) : ℝ) - ((s + g.1 : ℝ≥0) : ℝ) = (g.2 : ℝ) - g.1 := fun g => by
    push_cast
    ring
  have e : G (s + t) = G s ∪ f '' G' := by
    ext g
    constructor
    · rintro ⟨h1, h2, h3⟩
      by_cases h4 : g.2 ≤ s
      · exact Or.inl ⟨h1, h4, h3⟩
      have h5 : s ≤ g.1 := not_lt.1 fun h6 => h1.empty s ⟨h6, not_le.1 h4⟩ hs
      have h7 : s ≤ g.2 := h5.trans h1.lt.le
      have e1 : s + (g.1 - s) = g.1 := add_tsub_cancel_of_le h5
      have e2 : s + (g.2 - s) = g.2 := add_tsub_cancel_of_le h7
      refine Or.inr ⟨(g.1 - s, g.2 - s), ⟨?_, tsub_le_iff_left.2 h2, ?_⟩, Prod.ext e1 e2⟩
      · rw [isGap_shiftSet, e1, e2]
        exact h1
      · rw [← hsub (g.1 - s, g.2 - s), e1, e2]
        exact h3
    · rintro (⟨h1, h2, h3⟩ | ⟨g', ⟨h1, h2, h3⟩, rfl⟩)
      · exact ⟨h1, h2.trans le_self_add, h3⟩
      · refine ⟨isGap_shiftSet.1 h1, add_le_add le_rfl h2, ?_⟩
        simp only [hf]
        rw [hsub]
        exact h3
  have hd : Disjoint (G s) (f '' G') := by
    refine disjoint_left.2 fun g h1 => ?_
    rintro ⟨g', ⟨h2, -, -⟩, rfl⟩
    refine not_lt.2 h1.2.1 (add_lt_of_le_of_pos' (isGap_shiftSet.1 h2))
  change (G s).ncard + G'.ncard = (G (s + t)).ncard
  have h1 : (G s).Finite := gaps_finite hδ s
  have h2 : (f '' G').Finite := (gaps_finite hδ t).image f
  rw [e, ncard_union_eq hd h1 h2, ncard_image_of_injective _ hfi]
  where
    add_lt_of_le_of_pos' {a b : ℝ≥0} (h : IsGap F (s + a) (s + b)) : s < s + b :=
      lt_of_le_of_lt le_self_add h.lt

lemma tendsto_dl {β : ℝ} (hβ : β ∈ Ioo (0 : ℝ) 1) : Tendsto (dl β) atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun k => dl_pos hβ k⟩
  have h1 : Tendsto (fun k : ℕ => Real.Gamma (1 - β) * (k + 1)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))).const_mul_atTop (Gam_pos hβ)
  have h2 := (tendsto_rpow_neg_atTop (one_div_pos.2 hβ.1)).comp h1
  refine h2.congr fun k => ?_
  simp only [Function.comp_apply, dl, neg_div]

/-- A clock which counts the gaps counts them at each time. -/
lemma tendsto_count {β : ℝ} (hβ : β ∈ Ioo (0 : ℝ) 1) {F : Set ℝ≥0} {ℓ : ℝ≥0 → ℝ≥0} (h : GapClock β F ℓ) (u : ℝ≥0) :
    Tendsto (fun k : ℕ => (gapCount F (dl β k) u : ℝ) / (k + 1)) atTop (𝓝 (ℓ u : ℝ)) := by
  have h1 := ((tendstoLocallyUniformlyOn_univ.2 h).tendsto_at (mem_univ u)).comp (tendsto_dl hβ)
  refine h1.congr fun k => ?_
  have hG := (Gam_pos hβ).ne'
  simp only [Function.comp_apply, dl_rpow hβ]
  field_simp

/-- The clock of `F - s`. -/
lemma Lam_shift {β : ℝ} (hβ : β ∈ Ioo (0 : ℝ) 1) {F : Set ℝ≥0} (hc : IsClosed F) (hu : ¬ BddAbove F)
    {ℓ : ℝ≥0 → ℝ≥0} (hℓ : Clk ℓ) (hg : GapClock β F ℓ) {s : ℝ≥0} (hs : s ∈ F) :
    Lam β (next (shiftSet F s)) = fun t => ℓ (s + t) - ℓ s := by
  have hc' : IsClosed (shiftSet F s) := hc.preimage (continuous_const.add continuous_id)
  have h0' : (0 : ℝ≥0) ∈ shiftSet F s := by
    show s + 0 ∈ F
    rwa [add_zero]
  have hu' : ¬ BddAbove (shiftSet F s) := by
    refine not_bddAbove_iff.2 fun M => ?_
    obtain ⟨u, hu1, hu2⟩ := not_bddAbove_iff.1 hu (s + M)
    have h1 : s ≤ u := le_self_add.trans hu2.le
    refine ⟨u - s, ?_, lt_tsub_iff_left.2 hu2⟩
    show s + (u - s) ∈ F
    rwa [add_tsub_cancel_of_le h1]
  set g : ℝ≥0 → ℝ≥0 := fun t => ℓ (s + t) - ℓ s with hgdef
  have hgc : Continuous g := (hℓ.cont.comp (continuous_const.add continuous_id)).sub continuous_const
  have hgm : Monotone g := fun a b hab => tsub_le_tsub_right (hℓ.mono (add_le_add le_rfl hab)) _
  have hg0 : g 0 = 0 := by simp [hgdef]
  have hlam : ∀ m, lam β (next (shiftSet F s)) m = (g (d m) : ℝ≥0∞) := by
    intro m
    have h1 : Tendsto (fun k : ℕ => (gapCount (shiftSet F s) (dl β k) (d m) : ℝ) / (k + 1)) atTop
        (𝓝 (g (d m) : ℝ)) := by
      have h2 := (tendsto_count hβ hg (s + d m)).sub (tendsto_count hβ hg s)
      have e : (g (d m) : ℝ) = (ℓ (s + d m) : ℝ) - ℓ s := NNReal.coe_sub (hℓ.mono le_self_add)
      rw [e]
      refine h2.congr fun k => ?_
      rw [← gapCount_shift hs (dl_pos hβ k) (d m), Nat.cast_add]
      ring
    have h3 := ENNReal.tendsto_ofReal h1
    rw [ENNReal.ofReal_coe_nnreal] at h3
    refine (h3.congr fun k => ?_).limsup_eq
    rw [apx, Cnt_eq hc' h0' hu' (dl_pos hβ k), ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast]
    norm_cast
  funext t
  unfold Lam
  simp only [hlam]
  rw [sup_d hgc hgm hg0, ENNReal.toNNReal_coe]

/-- The next points before `t`, from the events "`F` meets `[d j, d i]`". -/
def Gr {Ω : Type*} (A : ℕ → ℕ → Set Ω) (t : ℝ≥0) (ω : Ω) (j : ℕ) : ℝ≥0 :=
  (⨅ i, if d i < t ∧ ω ∈ A j i then (d i : ℝ≥0∞) else (t : ℝ≥0∞)).toNNReal

lemma Gr_eq {Ω : Type*} {A : ℕ → ℕ → Set Ω} {ω : Ω} {F : Set ℝ≥0} (hc : IsClosed F) (hu : ¬ BddAbove F)
    (hA : ∀ j i, ω ∈ A j i ↔ (F ∩ Icc (d j) (d i)).Nonempty) (t : ℝ≥0) (j : ℕ) :
    Gr A t ω j = min (next F (d j)) t := by
  have h1 : (⨅ i, if d i < t ∧ ω ∈ A j i then (d i : ℝ≥0∞) else (t : ℝ≥0∞))
      = ((min (next F (d j)) t : ℝ≥0) : ℝ≥0∞) := by
    refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun c hc' => ?_) (le_iInf fun i => ?_)
    · rcases le_or_gt t (next F (d j)) with h2 | h2
      · rw [min_eq_right h2] at hc'
        refine iInf_le_of_le 0 (le_trans ?_ hc'.le)
        split_ifs with h3
        exacts [ENNReal.coe_le_coe.2 h3.1.le, le_rfl]
      · rw [min_eq_left h2.le] at hc'
        obtain ⟨y, hy1, hy2⟩ := exists_between (lt_min hc' (ENNReal.coe_lt_coe.2 h2))
        have hy : y ≠ ⊤ := (hy2.trans_le le_top).ne
        rw [← ENNReal.coe_toNNReal hy, ENNReal.coe_lt_coe] at hy1
        obtain ⟨i, hi1, hi2⟩ := exists_d hy1
        have hiy : (d i : ℝ≥0∞) ≤ y := by
          rw [← ENNReal.coe_toNNReal hy]
          exact ENNReal.coe_le_coe.2 hi2.le
        have hit : d i < t := ENNReal.coe_lt_coe.1 (hiy.trans_lt (hy2.trans_le (min_le_right _ _)))
        refine iInf_le_of_le i ?_
        rw [if_pos ⟨hit, (hA j i).2 ⟨_, (next_spec hc hu (d j)).1, (next_spec hc hu (d j)).2, hi1.le⟩⟩]
        exact hiy.trans (hy2.le.trans (min_le_left _ _))
    · split_ifs with h2
      · obtain ⟨u, hu1, hu2⟩ := (hA j i).1 h2.2
        exact ENNReal.coe_le_coe.2 ((min_le_left _ _).trans ((next_le hu1 hu2.1).trans hu2.2))
      · exact ENNReal.coe_le_coe.2 (min_le_right _ _)
  unfold Gr
  rw [h1, ENNReal.toNNReal_coe]

lemma measurable_Gr {Ω : Type*} [MeasurableSpace Ω] {A : ℕ → ℕ → Set Ω} {t : ℝ≥0}
    (hA : ∀ j i, d i < t → MeasurableSet (A j i)) : Measurable (Gr A t) := by
  refine Measurable.of_eval fun j => Measurable.ennreal_toNNReal (Measurable.iInf fun i => ?_)
  by_cases h : d i < t
  · refine Measurable.ite ?_ measurable_const measurable_const
    have e : {ω | d i < t ∧ ω ∈ A j i} = A j i := by
      ext ω
      simp [h]
    rw [e]
    exact hA j i h
  · simp only [h, false_and, if_false]
    exact measurable_const

/-- The local time on the sample space: the identity on the exceptional set `N`. -/
def ell {Ω : Type*} (β : ℝ) (N : Set Ω) (A : ℕ → ℕ → Set Ω) (t : ℝ≥0) (ω : Ω) : ℝ≥0 :=
  if ω ∈ N then t else
    (⨆ m, if d m < t then limsup (fun k : ℕ => Cnt (dl β k) (d m) (Gr A t ω) / (k + 1)) atTop else 0).toNNReal

lemma measurable_ell {Ω : Type*} [MeasurableSpace Ω] {β : ℝ} {N : Set Ω} {A : ℕ → ℕ → Set Ω} {t : ℝ≥0}
    (hN : MeasurableSet N) (hA : ∀ j i, d i < t → MeasurableSet (A j i)) : Measurable (ell β N A t) := by
  refine Measurable.ite hN measurable_const (Measurable.ennreal_toNNReal (Measurable.iSup fun m => ?_))
  by_cases h : d m < t
  · simp only [if_pos h]
    exact Measurable.limsup fun k => ((measurable_Cnt _ _).comp (measurable_Gr hA)).div_const _
  · simp only [if_neg h]
    exact measurable_const

lemma ell_eq {Ω : Type*} {β : ℝ} {N : Set Ω} {A : ℕ → ℕ → Set Ω} {ω : Ω} {F : Set ℝ≥0} (hω : ω ∉ N)
    (hc : IsClosed F) (hu : ¬ BddAbove F) (hA : ∀ j i, ω ∈ A j i ↔ (F ∩ Icc (d j) (d i)).Nonempty) (t : ℝ≥0) :
    ell β N A t ω = Lam β (next F) t := by
  unfold ell Lam
  rw [if_neg hω]
  congr 1
  refine iSup_congr fun m => ?_
  by_cases h : d m < t
  · rw [if_pos h, if_pos h]
    unfold lam apx
    have e : ∀ k : ℕ, Cnt (dl β k) (d m) (Gr A t ω) = Cnt (dl β k) (d m) (fun n => next F (d n)) := by
      intro k
      refine Cnt_congr fun n hn => ?_
      rw [Gr_eq hc hu hA] at hn ⊢
      have h1 : next F (d n) ≤ d m := by
        rcases hn with h2 | h2
        · exact (min_le_iff.1 h2).resolve_right (not_le.2 h)
        · exact h2
      exact min_eq_left (h1.trans h.le)
    simp only [e]
  · rw [if_neg h, if_neg h]

/-- Equality in law of whole processes carries a stable subordinator over. -/
lemma transfer {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {β : ℝ} {T : ℝ≥0 → Ω₁ → ℝ} {T' : ℝ≥0 → Ω₂ → ℝ}
    (h : IdentDistrib (fun ω v => T v ω) (fun ω v => T' v ω) P₁ P₂) (h' : IsStableSub β 1 T' P₂)
    (hm : ∀ ω, Monotone (path T ω)) (hcad : ∀ ω, IsCadlag (path T ω)) : IsStableSub β 1 T P₁ := by
  have hz : ∀ᵐ ω ∂P₁, T 0 ω = 0 :=
    (h.comp (measurable_pi_apply 0)).symm.ae_snd (p := fun x : ℝ => x = 0) (measurableSet_eq) h'.zero
  refine
    { meas := fun v => (h.comp (measurable_pi_apply v)).aemeasurable_fst
      zero := hz
      indep := fun n t ht => ?_
      stat := fun s t hst => ?_
      cadlag := .of_forall hcad
      mono := .of_forall hm
      laplace := fun v q hq => ?_ }
  · refine (iIndepFun_iff_measure_inter_preimage_eq_mul).2 fun s A hA => ?_
    have hmi : ∀ i : Fin n, Measurable fun x : ℝ≥0 → ℝ => x (t i.succ) - x (t i.castSucc) :=
      fun i => (measurable_pi_apply _).sub (measurable_pi_apply _)
    have h1 := (iIndepFun_iff_measure_inter_preimage_eq_mul.1 (h'.indep n t ht)) s hA
    have h2 : P₁ (⋂ i ∈ s, (fun ω => T (t i.succ) ω - T (t i.castSucc) ω) ⁻¹' A i)
        = P₂ (⋂ i ∈ s, (fun ω => T' (t i.succ) ω - T' (t i.castSucc) ω) ⁻¹' A i) := by
      have h3 := h.measure_mem_eq (s := ⋂ i ∈ s, (fun x : ℝ≥0 → ℝ => x (t i.succ) - x (t i.castSucc)) ⁻¹' A i)
        (MeasurableSet.biInter s.countable_toSet fun i hi => hmi i (hA i hi))
      simpa only [preimage_iInter, preimage_preimage] using h3
    rw [h2, h1]
    refine Finset.prod_congr rfl fun i hi => ?_
    exact ((h.comp (hmi i)).measure_mem_eq (hA i hi)).symm
  · have h1 : Measurable fun x : ℝ≥0 → ℝ => x t - x s := (measurable_pi_apply _).sub (measurable_pi_apply _)
    exact (h.comp h1).trans ((h'.stat s t hst).trans (h.comp (measurable_pi_apply (t - s))).symm)
  · have h1 : Measurable fun x : ℝ≥0 → ℝ => Real.exp (-q * x v) :=
      Real.measurable_exp.comp ((measurable_pi_apply v).const_mul _)
    exact ((h.comp h1).integral_eq).trans (h'.laplace v q hq)

lemma small_case (h : IsRegen 𝓕 F X P) {β : ℝ} (hβ : β ∈ Ioo (0 : ℝ) 1)
    (hidx : ∀ s lam : ℝ, 0 < s → 0 < lam →
      ∫ t, (∫ ω, Real.exp (-s * next (F ω) t.toNNReal) ∂P) ∂expMeasure lam = 1 - (s / (s + lam)) ^ β) :
    ∃ ℓ : ℝ≥0 → Ω → ℝ≥0, IsLocalTime 𝓕 F X β ℓ P := by
  obtain ⟨Ω', _, P', N, hP', -, hN⟩ := exists_subordinator β
  have hlaw := MoT.Pf.S02_B5.regen_law h hβ hidx hN
  have hmod := ae_model hβ hN
  have hnice : ∀ᵐ ω ∂P, Nice β (next (F ω)) :=
    hlaw.symm.ae_snd (p := Nice β) (measurableSet_Nice β) (hmod.mono fun _ h => h.1)
  have hobs : ∀ j i, ∃ A, MeasurableSet[𝓕 (d i)] A ∧ {ω | (F ω ∩ Icc (d j) (d i)).Nonempty} =ᵐ[P] A := by
    intro j i
    rcases le_or_gt (d j) (d i) with h1 | h1
    · exact h.observed _ _ h1
    · refine ⟨∅, @MeasurableSet.empty Ω (𝓕 (d i)), .of_eq ?_⟩
      refine eq_empty_of_forall_notMem fun ω hω => ?_
      rw [mem_ofPred_eq, Icc_eq_empty (not_le.2 h1), inter_empty] at hω
      exact Set.not_nonempty_empty hω
  choose A hAm hAe using hobs
  set good : Ω → Prop := fun ω => IsClosed (F ω) ∧ (0 : ℝ≥0) ∈ F ω ∧ ¬ BddAbove (F ω) ∧ Nice β (next (F ω)) ∧
    ∀ j i, ω ∈ A j i ↔ (F ω ∩ Icc (d j) (d i)).Nonempty with hgood
  have hae : ∀ᵐ ω ∂P, good ω := by
    have h1 : ∀ᵐ ω ∂P, ∀ j i, ω ∈ A j i ↔ (F ω ∩ Icc (d j) (d i)).Nonempty := by
      refine ae_all_iff.2 fun j => ae_all_iff.2 fun i => ?_
      filter_upwards [eventuallyEq_set.1 (hAe j i)] with ω hω
      exact hω.symm
    filter_upwards [h.closed, h.zero_mem, h.unbdd, hnice, h1] with ω a b c e f
    exact ⟨a, b, c, e, f⟩
  set N0 := toMeasurable P {ω | ¬ good ω} with hN0
  have hN00 : P N0 = 0 := by
    rw [hN0, measure_toMeasurable]
    exact ae_iff.1 hae
  have hN0m : MeasurableSet[𝓕 0] N0 := h.null N0 (measurableSet_toMeasurable _ _) hN00
  have hoff : ∀ ω ∉ N0, good ω := fun ω hω => by
    by_contra hc
    exact hω (subset_toMeasurable P _ hc)
  have haeoff : ∀ᵐ ω ∂P, ω ∉ N0 := measure_eq_zero_iff_ae_notMem.1 hN00
  set ℓ : ℝ≥0 → Ω → ℝ≥0 := ell β N0 A with hℓdef
  have hpath : ∀ ω ∉ N0, path ℓ ω = Lam β (next (F ω)) := by
    intro ω hω
    obtain ⟨h1, -, h3, -, h5⟩ := hoff ω hω
    funext t
    exact ell_eq hω h1 h3 h5 t
  have hnext : ∀ ω ∉ N0, IsClock (F ω) (path ℓ ω) ∧ GapClock β (F ω) (path ℓ ω) := by
    intro ω hω
    obtain ⟨h1, h2, h3, h4, -⟩ := hoff ω hω
    rw [hpath ω hω]
    exact (Nice_next hβ h1 h2 h3 h4).2
  have hclk : ∀ ω, Clk (path ℓ ω) := by
    intro ω
    by_cases hω : ω ∈ N0
    · have e : path ℓ ω = fun t => t := by
        funext t
        exact if_pos hω
      rw [e]
      exact ⟨continuous_id, monotone_id, rfl, tendsto_id⟩
    · exact .of_isClock (hnext ω hω).1
  have had : ∀ t, Measurable[𝓕 t] (ℓ t) := fun t =>
    @measurable_ell Ω (𝓕 t) β N0 A t (𝓕.mono zero_le _ hN0m) fun j i hi => 𝓕.mono hi.le _ (hAm j i)
  refine ⟨ℓ, assemble h had hclk (haeoff.mono fun ω hω => (hnext ω hω).1) (measurable_Lam β)
    (haeoff.mono fun ω hω => (hpath ω hω).symm) ?_ ?_ fun _ => haeoff.mono fun ω hω => (hnext ω hω).2⟩
  · filter_upwards [haeoff] with ω hω s hs
    obtain ⟨h1, -, h3, -⟩ := hoff ω hω
    exact Lam_shift hβ h1 h3 (hclk ω) (hnext ω hω).2 hs
  · have hTm : Measurable fun (D : ℝ≥0 → ℝ≥0) (v : ℝ≥0) => (Th β D v : ℝ) :=
      Measurable.of_eval fun v => (measurable_Th β v).coe_nnreal_real
    have h1 := hlaw.comp hTm
    have e1 : (fun ω (v : ℝ≥0) => (Th β (next (F ω)) v : ℝ)) =ᵐ[P] fun ω v => (invR (path ℓ ω) v : ℝ) := by
      filter_upwards [haeoff] with ω hω
      funext v
      obtain ⟨-, -, -, h4, -⟩ := hoff ω hω
      rw [hpath ω hω, Nice_invR h4]
    have e2 : (fun ω (v : ℝ≥0) => (Th β (next (subRange (N ω))) v : ℝ)) =ᵐ[P'] fun ω v => (subT (N ω) v : ℝ) := by
      filter_upwards [hmod] with ω hω
      rw [hω.2.1]
    have hm : AEMeasurable (fun ω (v : ℝ≥0) => (invR (path ℓ ω) v : ℝ)) P := h1.aemeasurable_fst.congr e1
    have hm' : AEMeasurable (fun ω (v : ℝ≥0) => (subT (N ω) v : ℝ)) P' := h1.aemeasurable_snd.congr e2
    have h2 : IdentDistrib (fun ω (v : ℝ≥0) => (invR (path ℓ ω) v : ℝ)) (fun ω v => (subT (N ω) v : ℝ)) P P' :=
      (IdentDistrib.of_ae_eq h1.aemeasurable_fst e1).symm.trans
        (h1.trans (IdentDistrib.of_ae_eq h1.aemeasurable_snd e2))
    refine transfer h2 (sub_stable hβ hN) (fun ω a b hab => ?_) fun ω => ?_
    · exact NNReal.coe_le_coe.2 ((hclk ω).strictMono_invR.monotone hab)
    · refine ⟨fun a => ?_, fun a => ?_⟩
      · exact (NNReal.continuous_coe.tendsto _).comp
          (continuousWithinAt_Ioi_iff_Ici.2 ((hclk ω).continuousWithinAt_invR a)).tendsto
      · exact ⟨_, (NNReal.continuous_coe.tendsto _).comp ((hclk ω).strictMono_invR.monotone.tendsto_nhdsLT a)⟩

end

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]

/-- **Lemma 2.1 (Regeneration with the observed process).** -/
theorem lemma_2_1 {P : Measure Ω} [IsProbabilityMeasure P] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    {𝓕 : Filtration ℝ≥0 mΩ} {F : Ω → Set ℝ≥0} {X : ℝ≥0 → Ω → E} (h : IsRegen 𝓕 F X P) :
    ∃ β : ℝ, 0 < β ∧ β ≤ 1 ∧ ∃ ℓ : ℝ≥0 → Ω → ℝ≥0, IsLocalTime 𝓕 F X β ℓ P := by
  obtain ⟨β, ⟨hβ, hidx⟩, -⟩ := MoT.Pf.S02_B4.regen_index h
  refine ⟨β, hβ.1, hβ.2, ?_⟩
  rcases hβ.2.lt_or_eq with h1 | rfl
  · exact small_case h ⟨hβ.1, h1⟩ hidx
  · refine full_case h (MoT.Pf.S02_B5.regen_one h fun s lam hs hl => ?_)
    rw [hidx s lam hs hl, Real.rpow_one]

end MoT.Pf.S02_B6
