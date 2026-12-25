import MoT.Pf.S02_B6c
import MoT.POIHA

/-!
# 2.B6, helper d: the law of large numbers, the gap count as a clock, and the model

`Nice β` holds almost surely for the next-point function of the closed range of the stable subordinator, and on
`Nice β` the set is the closed range of `Th`, `Lam` is its clock, and `Lam` is given by the count of gaps.
-/

set_option autoImplicit false
noncomputable section

namespace MoT.Pf.S02_B6

open MeasureTheory ProbabilityTheory Set Filter Topology MoT.Lev MoT.Pf.S02_B3 MoT.Pf.S02_B3b
open scoped NNReal ENNReal Classical

variable {β : ℝ}

/-! ## The sizes `dl` -/

lemma Gam_pos (hβ : β ∈ Ioo (0 : ℝ) 1) : 0 < Real.Gamma (1 - β) :=
  Real.Gamma_pos_of_pos (by linarith [hβ.2])

lemma dl_pos (hβ : β ∈ Ioo (0 : ℝ) 1) (k : ℕ) : 0 < dl β k :=
  Real.rpow_pos_of_pos (mul_pos (Gam_pos hβ) (by positivity)) _

lemma dl_rpow (hβ : β ∈ Ioo (0 : ℝ) 1) (k : ℕ) : dl β k ^ β = (Real.Gamma (1 - β) * (k + 1))⁻¹ := by
  have h : 0 ≤ Real.Gamma (1 - β) * (k + 1) := (mul_pos (Gam_pos hβ) (by positivity)).le
  unfold dl
  rw [← Real.rpow_mul h, div_mul_cancel₀ _ hβ.1.ne', Real.rpow_neg_one]

/-! ## The count of gaps as a clock -/

lemma gapCount_mono_t {F : Set ℝ≥0} {δ : ℝ} (hδ : 0 < δ) {s t : ℝ≥0} (h : s ≤ t) :
    gapCount F δ s ≤ gapCount F δ t :=
  ncard_le_ncard (fun _ hg => ⟨hg.1, hg.2.1.trans h, hg.2.2⟩) (gaps_finite hδ t)

lemma gapCount_anti {F : Set ℝ≥0} {δ δ' : ℝ} (hδ : 0 < δ) (h : δ ≤ δ') (t : ℝ≥0) :
    gapCount F δ' t ≤ gapCount F δ t :=
  ncard_le_ncard (fun _ hg => ⟨hg.1, hg.2.1, h.trans_lt hg.2.2⟩) (gaps_finite hδ t)

lemma gapClock_of (hβ : β ∈ Ioo (0 : ℝ) 1) {F : Set ℝ≥0} {ℓ : ℝ≥0 → ℝ≥0} (hc : Continuous ℓ) (hm : Monotone ℓ)
    (h0 : ℓ 0 = 0) (h : ∀ m, Tendsto (fun k : ℕ => (gapCount F (dl β k) (d m) : ℝ) / (k + 1)) atTop
      (𝓝 (ℓ (d m) : ℝ))) : GapClock β F ℓ := by
  have hG := Gam_pos hβ
  set f : ℝ → ℝ≥0 → ℝ := fun δ t => Real.Gamma (1 - β) * δ ^ β * gapCount F δ t with hf
  set κ : ℝ → ℕ := fun δ => ⌊(Real.Gamma (1 - β) * δ ^ β)⁻¹⌋₊ - 1 with hκ
  have hinv : Tendsto (fun δ : ℝ => (Real.Gamma (1 - β) * δ ^ β)⁻¹) (𝓝[>] 0) atTop := by
    refine Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · have h1 : Tendsto (fun δ : ℝ => Real.Gamma (1 - β) * δ ^ β) (𝓝 0) (𝓝 0) := by
        have h2 := ((Real.continuousAt_rpow_const 0 β (Or.inr hβ.1.le)).tendsto).const_mul (Real.Gamma (1 - β))
        rwa [Real.zero_rpow hβ.1.ne', mul_zero] at h2
      exact h1.mono_left nhdsWithin_le_nhds
    · exact eventually_nhdsWithin_of_forall fun δ hδ => mul_pos hG (Real.rpow_pos_of_pos hδ _)
  have hκt : Tendsto κ (𝓝[>] 0) atTop :=
    (tendsto_sub_atTop_nat 1).comp (tendsto_nat_floor_atTop.comp hinv)
  have hkey : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ t, (gapCount F (dl β (κ δ)) t : ℝ) / (κ δ + 2) ≤ f δ t ∧
      f δ t ≤ (gapCount F (dl β (κ δ + 1)) t : ℝ) / (κ δ + 1) := by
    filter_upwards [hinv.eventually_ge_atTop 1, self_mem_nhdsWithin] with δ h1 hδ t
    replace hδ : 0 < δ := hδ
    set a := Real.Gamma (1 - β) * δ ^ β with ha
    have ha0 : 0 < a := mul_pos hG (Real.rpow_pos_of_pos hδ _)
    have hn : 1 ≤ ⌊a⁻¹⌋₊ := Nat.one_le_floor_iff _ |>.2 h1
    have hk : (κ δ : ℝ) + 1 = ⌊a⁻¹⌋₊ := by
      have : κ δ + 1 = ⌊a⁻¹⌋₊ := Nat.sub_add_cancel hn
      exact_mod_cast this
    have hk1 : (κ δ : ℝ) + 1 ≤ a⁻¹ := hk ▸ Nat.floor_le (inv_nonneg.2 ha0.le)
    have hk2 : a⁻¹ < κ δ + 2 := by
      have := Nat.lt_floor_add_one a⁻¹
      rw [← hk] at this
      linarith
    have hu : a * (κ δ + 1) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hk1 ha0.le
      rwa [mul_inv_cancel₀ ha0.ne'] at this
    have hl : 1 < a * (κ δ + 2) := by
      have := mul_lt_mul_of_pos_left hk2 ha0
      rwa [mul_inv_cancel₀ ha0.ne'] at this
    have hd1 : δ ≤ dl β (κ δ) := by
      refine (Real.rpow_le_rpow_iff hδ.le (dl_pos hβ _).le hβ.1).1 ?_
      rw [dl_rpow hβ, le_inv_comm₀ (Real.rpow_pos_of_pos hδ _) (mul_pos hG (by positivity)), ← one_div,
        le_div_iff₀ (Real.rpow_pos_of_pos hδ _)]
      calc Real.Gamma (1 - β) * (κ δ + 1) * δ ^ β = a * (κ δ + 1) := by rw [ha]; ring
        _ ≤ 1 := hu
    have hd2 : dl β (κ δ + 1) ≤ δ := by
      refine (Real.rpow_le_rpow_iff (dl_pos hβ _).le hδ.le hβ.1).1 ?_
      rw [dl_rpow hβ, inv_le_iff_one_le_mul₀ (mul_pos hG (by positivity))]
      have e : δ ^ β * (Real.Gamma (1 - β) * ((κ δ + 1 : ℕ) + 1)) = a * (κ δ + 2) := by
        rw [ha]
        push_cast
        ring
      rw [e]
      exact hl.le
    have hc1 : (gapCount F (dl β (κ δ)) t : ℝ) ≤ gapCount F δ t := by
      exact_mod_cast gapCount_anti hδ hd1 t
    have hc2 : (gapCount F δ t : ℝ) ≤ gapCount F (dl β (κ δ + 1)) t := by
      exact_mod_cast gapCount_anti (dl_pos hβ _) hd2 t
    have hfa : f δ t = a * gapCount F δ t := rfl
    constructor
    · rw [hfa, div_le_iff₀ (by positivity)]
      calc (gapCount F (dl β (κ δ)) t : ℝ) ≤ 1 * gapCount F δ t := by rw [one_mul]; exact hc1
        _ ≤ (a * (κ δ + 2)) * gapCount F δ t := mul_le_mul_of_nonneg_right hl.le (Nat.cast_nonneg _)
        _ = a * gapCount F δ t * (κ δ + 2) := by ring
    · rw [hfa, le_div_iff₀ (by positivity)]
      calc a * gapCount F δ t * (κ δ + 1) = (a * (κ δ + 1)) * gapCount F δ t := by ring
        _ ≤ 1 * gapCount F δ t := mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg _)
        _ ≤ gapCount F (dl β (κ δ + 1)) t := by rw [one_mul]; exact hc2
  have hr : Tendsto (fun k : ℕ => ((k : ℝ) + 2) / (k + 1)) atTop (𝓝 1) := by
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [add_zero] at h1
    refine h1.congr fun k => ?_
    have : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring
  have hup : ∀ m, Tendsto (fun k : ℕ => (gapCount F (dl β (k + 1)) (d m) : ℝ) / (k + 1)) atTop
      (𝓝 (ℓ (d m) : ℝ)) := by
    intro m
    have h1 := ((tendsto_add_atTop_iff_nat 1).2 (h m)).mul hr
    rw [mul_one] at h1
    refine h1.congr fun k => ?_
    have h2 : (k : ℝ) + 1 ≠ 0 := by positivity
    have h3 : (k : ℝ) + 1 + 1 ≠ 0 := by positivity
    push_cast
    field_simp
    ring
  have hlo : ∀ m, Tendsto (fun k : ℕ => (gapCount F (dl β k) (d m) : ℝ) / (k + 2)) atTop
      (𝓝 (ℓ (d m) : ℝ)) := by
    intro m
    have h1 := (h m).div hr one_ne_zero
    rw [div_one] at h1
    refine h1.congr fun k => ?_
    have h2 : (k : ℝ) + 1 ≠ 0 := by positivity
    have h3 : (k : ℝ) + 2 ≠ 0 := by positivity
    simp only [Pi.div_apply]
    field_simp
  change TendstoLocallyUniformly f (fun t => (ℓ t : ℝ)) (𝓝[>] 0)
  rw [Metric.tendstoLocallyUniformly_iff]
  intro ε hε x
  have hℓ : Continuous fun t => (ℓ t : ℝ) := NNReal.continuous_coe.comp hc
  have hnear : ∀ᶠ t in 𝓝 x, dist (ℓ t : ℝ) (ℓ x) < ε / 4 :=
    Metric.tendsto_nhds.1 (hℓ.tendsto x) _ (by positivity)
  -- upper bound
  obtain ⟨m1, hm1x, hm1⟩ : ∃ m, x < d m ∧ (ℓ (d m) : ℝ) < ℓ x + ε / 4 := by
    obtain ⟨c, hxc, hc'⟩ := exists_Ico_subset_of_mem_nhds hnear ⟨x + 1, lt_add_one x⟩
    obtain ⟨m, h1, h2⟩ := exists_d hxc
    refine ⟨m, h1, ?_⟩
    have h3 : dist (ℓ (d m) : ℝ) (ℓ x) < ε / 4 := hc' ⟨h1.le, h2⟩
    rw [Real.dist_eq, abs_lt] at h3
    linarith
  -- lower bound
  have hlow : ∀ᶠ t in 𝓝 x, ∀ᶠ δ in 𝓝[>] (0 : ℝ), (ℓ x : ℝ) - ε / 2 < f δ t := by
    by_cases hsmall : (ℓ x : ℝ) < ε / 2
    · refine .of_forall fun t => eventually_nhdsWithin_of_forall fun δ hδ => ?_
      have : 0 ≤ f δ t :=
        mul_nonneg (mul_nonneg hG.le (Real.rpow_nonneg (le_of_lt hδ) _)) (Nat.cast_nonneg _)
      linarith
    have hx0 : 0 < x := by
      refine pos_iff_ne_zero.2 fun e => hsmall ?_
      rw [e, h0, NNReal.coe_zero]
      positivity
    obtain ⟨m0, hm0x, hm0⟩ : ∃ m, d m < x ∧ (ℓ x : ℝ) - ε / 4 < ℓ (d m) := by
      obtain ⟨c, hcx, hc'⟩ := exists_Ioc_subset_of_mem_nhds hnear ⟨0, hx0⟩
      obtain ⟨m, h1, h2⟩ := exists_d (show c < x from hcx)
      refine ⟨m, h2, ?_⟩
      have h3 : dist (ℓ (d m) : ℝ) (ℓ x) < ε / 4 := hc' ⟨h1, h2.le⟩
      rw [Real.dist_eq, abs_lt] at h3
      linarith
    filter_upwards [Ioi_mem_nhds hm0x] with t ht
    have h1 : ∀ᶠ k in atTop, (ℓ x : ℝ) - ε / 2 < (gapCount F (dl β k) (d m0) : ℝ) / (k + 2) :=
      (hlo m0).eventually_const_lt (by linarith)
    filter_upwards [hkey, hκt.eventually h1, self_mem_nhdsWithin] with δ h2 h3 hδ
    replace hδ : 0 < δ := hδ
    refine h3.trans_le (le_trans ?_ (h2 t).1)
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact_mod_cast gapCount_mono_t (dl_pos hβ _) (le_of_lt ht)
  have hhigh : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ t < d m1, f δ t < ℓ x + ε / 2 := by
    have h1 : ∀ᶠ k in atTop, (gapCount F (dl β (k + 1)) (d m1) : ℝ) / (k + 1) < ℓ x + ε / 2 :=
      (hup m1).eventually_lt_const (by linarith)
    filter_upwards [hkey, hκt.eventually h1] with δ h2 h3 t ht
    refine lt_of_le_of_lt ((h2 t).2.trans ?_) h3
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact_mod_cast gapCount_mono_t (dl_pos hβ _) ht.le
  -- the lower bound at one point gives it on a neighbourhood, by monotonicity
  have hlow' : ∃ U ∈ 𝓝 x, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ t ∈ U, (ℓ x : ℝ) - ε / 2 < f δ t := by
    by_cases hsmall : (ℓ x : ℝ) < ε / 2
    · refine ⟨univ, univ_mem, eventually_nhdsWithin_of_forall fun δ hδ t _ => ?_⟩
      have : 0 ≤ f δ t :=
        mul_nonneg (mul_nonneg hG.le (Real.rpow_nonneg (le_of_lt hδ) _)) (Nat.cast_nonneg _)
      linarith
    have hx0 : 0 < x := by
      refine pos_iff_ne_zero.2 fun e => hsmall ?_
      rw [e, h0, NNReal.coe_zero]
      positivity
    obtain ⟨c, hcx, hc'⟩ := exists_Ioc_subset_of_mem_nhds hlow ⟨0, hx0⟩
    obtain ⟨m, h1, h2⟩ := exists_d (show c < x from hcx)
    have h3 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), (ℓ x : ℝ) - ε / 2 < f δ (d m) := hc' ⟨h1, h2.le⟩
    refine ⟨Ioi (d m), Ioi_mem_nhds h2, ?_⟩
    filter_upwards [h3, self_mem_nhdsWithin] with δ h4 hδ t ht
    replace hδ : 0 < δ := hδ
    refine h4.trans_le (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hG.le (Real.rpow_nonneg hδ.le _)))
    exact_mod_cast gapCount_mono_t hδ (le_of_lt ht)
  obtain ⟨U, hU, hU'⟩ := hlow'
  refine ⟨U ∩ Iio (d m1) ∩ {t | dist (ℓ t : ℝ) (ℓ x) < ε / 4},
    inter_mem (inter_mem hU (Iio_mem_nhds hm1x)) hnear, ?_⟩
  filter_upwards [hU', hhigh] with δ h1 h2 t ht
  have h3 := h1 t ht.1.1
  have h4 := h2 t ht.1.2
  have h5 : dist (ℓ t : ℝ) (ℓ x) < ε / 4 := ht.2
  rw [Real.dist_eq, abs_lt] at h5 ⊢
  constructor <;> linarith

/-! ## `Nice` next-point functions -/

lemma Nice_next (hβ : β ∈ Ioo (0 : ℝ) 1) {F : Set ℝ≥0} (hc : IsClosed F) (h0 : (0 : ℝ≥0) ∈ F)
    (hu : ¬ BddAbove F) (h : Nice β (next F)) :
    closure (range (Th β (next F))) = F ∧ IsClock F (Lam β (next F)) ∧ GapClock β F (Lam β (next F)) := by
  have hx := Th_path h
  have hF : closure (range (Th β (next F))) = F := by
    set B := range fun p => Th β (next F) (dd p) with hB
    set A := insert 0 (range fun n => next F (d n)) with hA
    have key : ∀ U ∈ TopologicalSpace.countableBasis ℝ≥0, (U ∩ A).Nonempty ↔ (U ∩ B).Nonempty := by
      intro U hU
      have e1 : (U ∩ A).Nonempty ↔ (0 ∈ U ∨ ∃ n, next F (d n) ∈ U) := by
        constructor
        · rintro ⟨y, hyU, rfl | ⟨n, rfl⟩⟩
          exacts [Or.inl hyU, Or.inr ⟨n, hyU⟩]
        · rintro (h1 | ⟨n, h1⟩)
          exacts [⟨0, h1, mem_insert _ _⟩, ⟨_, h1, mem_insert_of_mem _ ⟨n, rfl⟩⟩]
      have e2 : (U ∩ B).Nonempty ↔ ∃ p, Th β (next F) (dd p) ∈ U := by
        constructor
        · rintro ⟨y, hyU, ⟨p, rfl⟩⟩
          exact ⟨p, hyU⟩
        · rintro ⟨p, h1⟩
          exact ⟨_, h1, p, rfl⟩
      rw [e1, e2]
      exact h.range U hU
    have hb := TopologicalSpace.isBasis_countableBasis ℝ≥0
    have e : closure B = closure A := by
      refine Set.ext fun y => ?_
      rw [hb.mem_closure_iff, hb.mem_closure_iff]
      exact forall_congr' fun U => forall_congr' fun hU => forall_congr' fun _ => (key U hU).symm
    rw [closure_dd hx, ← hB, e, closure_next hc h0 hu]
  have hk := Nice_clock h
  rw [hF] at hk
  refine ⟨hF, hk, gapClock_of hβ hk.cont hk.mono hk.zero fun m => ?_⟩
  have h1 := (h.lim m).2
  rw [Nice_lam h m] at h1
  have h2 := (ENNReal.tendsto_toReal ENNReal.coe_ne_top).comp h1
  rw [ENNReal.coe_toReal] at h2
  refine h2.congr fun k => ?_
  simp only [Function.comp_apply, apx]
  rw [Cnt_eq hc h0 hu (dl_pos hβ k), ENNReal.toReal_div, ENNReal.toReal_natCast,
    ENNReal.toReal_add (ENNReal.natCast_ne_top k) ENNReal.one_ne_top, ENNReal.toReal_natCast, ENNReal.toReal_one]

/-- The next-point function of the closed range of a path, when the gap counts give its clock. -/
lemma nice_of (hβ : β ∈ Ioo (0 : ℝ) 1) {x : ℝ≥0 → ℝ≥0} (hx : MoT.Pf.S02_B3b.Path x)
    (h : ∀ m, Tendsto (fun k : ℕ => (gapCount (closure (range x)) (dl β k) (d m) : ℝ) / (k + 1)) atTop
      (𝓝 (invR x (d m) : ℝ))) :
    Nice β (next (closure (range x))) ∧ Th β (next (closure (range x))) = x := by
  set F := closure (range x) with hF
  have hc : IsClosed F := isClosed_closure
  have h0 : (0 : ℝ≥0) ∈ F := subset_closure ⟨0, hx.zero⟩
  have hu : ¬ BddAbove F := by
    refine not_bddAbove_iff.2 fun t => ?_
    obtain ⟨v, hv⟩ := exists_gt_x hx t
    exact ⟨x v, subset_closure ⟨v, rfl⟩, hv⟩
  set D := next F with hD
  have hlim : ∀ m, Tendsto (apx β D m) atTop (𝓝 (invR x (d m) : ℝ≥0∞)) := by
    intro m
    have h1 := ENNReal.tendsto_ofReal (h m)
    rw [ENNReal.ofReal_coe_nnreal] at h1
    refine h1.congr fun k => ?_
    unfold apx
    rw [hD, Cnt_eq hc h0 hu (dl_pos hβ k), ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast,
      ENNReal.ofReal_add (Nat.cast_nonneg _) zero_le_one, ENNReal.ofReal_natCast, ENNReal.ofReal_one]
  have hlam : ∀ m, lam β D m = (invR x (d m) : ℝ≥0∞) := fun m => (hlim m).limsup_eq
  have hTh : Th β D = x := by
    funext v
    have e : (⨅ m, if (v : ℝ≥0∞) < lam β D m then (d m : ℝ≥0∞) else ⊤) = (x v : ℝ≥0∞) := by
      refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun c hcv => ?_) (le_iInf fun m => ?_)
      · have h1 : ∀ᶠ w in 𝓝[>] v, (x w : ℝ≥0∞) < c := by
          have h2 : Tendsto x (𝓝[>] v) (𝓝 (x v)) := (hx.rc v).mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
          exact ((ENNReal.continuous_coe.tendsto _).comp h2).eventually_lt_const hcv
        obtain ⟨w, hw, hwv⟩ := (h1.and self_mem_nhdsWithin).exists
        obtain ⟨y, hy1, hy2⟩ := exists_between hw
        have hy : y ≠ ⊤ := (hy2.trans_le le_top).ne
        rw [← ENNReal.coe_toNNReal hy, ENNReal.coe_lt_coe] at hy1
        obtain ⟨m, hm1, hm2⟩ := exists_d (lt_add_of_pos_right (x w) (tsub_pos_of_lt hy1))
        rw [add_tsub_cancel_of_le hy1.le] at hm2
        have h3 : w ≤ invR x (d m) := by
          have := invR_mono hx hm1.le
          rwa [invR_x hx] at this
        have h4 : (v : ℝ≥0∞) < lam β D m := by
          rw [hlam]
          exact_mod_cast lt_of_lt_of_le hwv h3
        refine iInf_le_of_le m ?_
        rw [if_pos h4]
        have h5 : (d m : ℝ≥0∞) ≤ y := by
          rw [← ENNReal.coe_toNNReal hy]
          exact_mod_cast hm2.le
        exact h5.trans hy2.le
      · split_ifs with h1
        · rw [hlam, ENNReal.coe_lt_coe] at h1
          exact_mod_cast le_of_lt_invR h1
        · exact le_top
    unfold Th
    rw [e, ENNReal.toNNReal_coe]
  refine ⟨⟨fun m => ?_, fun M => ?_, fun p q hpq => ?_, fun M => ?_, ?_, fun m => ?_, fun U hU => ?_⟩, hTh⟩
  · rw [hlam]
    exact ⟨ENNReal.coe_ne_top, hlim m⟩
  · obtain ⟨t, ht⟩ := ((invR_tendsto hx).eventually_gt_atTop (M : ℝ≥0)).exists
    obtain ⟨m, hm, -⟩ := exists_d (lt_add_one t)
    refine ⟨m, ?_⟩
    rw [hlam]
    exact_mod_cast ht.trans_le (invR_mono hx hm.le)
  · rw [hTh]
    exact hx.mono hpq
  · obtain ⟨v, hv⟩ := (hx.unbdd.eventually_ge_atTop (M : ℝ≥0)).exists
    obtain ⟨n, hn⟩ := exists_nat_ge v
    refine ⟨(n, 0), ?_⟩
    have e : dd (n, 0) = (n : ℝ≥0) := by simp [dd]
    rw [hTh, e]
    exact hv.trans (hx.mono.monotone hn)
  · rw [hTh, hx.zero]
  · have hp : MoT.Pf.S02_B3b.Path fun v => Th β D v := by
      have e : (fun v => Th β D v) = x := hTh
      rw [e]
      exact hx
    rw [hlam, Lm_eq (T := fun v D => Th β D v) hp]
    have e : (fun v => Th β D v) = x := hTh
    rw [e]
  · have hopen : IsOpen U := TopologicalSpace.isOpen_of_mem_countableBasis hU
    have key : ∀ A : Set ℝ≥0, (U ∩ closure A).Nonempty ↔ (U ∩ A).Nonempty := fun A => by
      constructor
      · rintro ⟨y, hyU, hy⟩
        exact mem_closure_iff.1 hy U hopen hyU
      · exact fun h => h.mono (inter_subset_inter_right _ subset_closure)
    have e1 : (0 ∈ U ∨ ∃ n, D (d n) ∈ U) ↔ (U ∩ F).Nonempty := by
      rw [← closure_next hc h0 hu, key]
      constructor
      · rintro (h1 | ⟨n, h1⟩)
        exacts [⟨0, h1, mem_insert _ _⟩, ⟨_, h1, mem_insert_of_mem _ ⟨n, rfl⟩⟩]
      · rintro ⟨y, hyU, rfl | ⟨n, rfl⟩⟩
        exacts [Or.inl hyU, Or.inr ⟨n, hyU⟩]
    have e2 : (U ∩ F).Nonempty ↔ ∃ p, Th β D (dd p) ∈ U := by
      rw [hF, closure_dd hx, key, hTh]
      constructor
      · rintro ⟨y, hyU, ⟨p, rfl⟩⟩
        exact ⟨p, hyU⟩
      · rintro ⟨p, h1⟩
        exact ⟨_, h1, p, rfl⟩
    exact e1.trans e2

/-! ## The law of large numbers -/

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : Ω → Measure (ℝ≥0 × ℝ≥0)}

def dls (β : ℝ) (k : ℕ) : ℝ≥0 := (dl β k).toNNReal

lemma dls_pos (hβ : β ∈ Ioo (0 : ℝ) 1) (k : ℕ) : 0 < dls β k := Real.toNNReal_pos.2 (dl_pos hβ k)

lemma antitone_dls (hβ : β ∈ Ioo (0 : ℝ) 1) : Antitone (dls β) := by
  intro a b hab
  refine Real.toNNReal_le_toNNReal ?_
  refine (Real.rpow_le_rpow_iff (dl_pos hβ _).le (dl_pos hβ _).le hβ.1).1 ?_
  rw [dl_rpow hβ, dl_rpow hβ]
  refine inv_anti₀ (mul_pos (Gam_pos hβ) (by positivity)) (mul_le_mul_of_nonneg_left ?_ (Gam_pos hβ).le)
  exact add_le_add (Nat.cast_le.2 hab) le_rfl

lemma stableJumps_dls (hβ : β ∈ Ioo (0 : ℝ) 1) (k : ℕ) : stableJumps β (Ioi (dls β k)) = k + 1 := by
  have e : ((dls β k : ℝ≥0) : ℝ) = dl β k := Real.coe_toNNReal _ (dl_pos hβ k).le
  have h : dl β k ^ (-β) / Real.Gamma (1 - β) = (k : ℝ) + 1 := by
    rw [Real.rpow_neg (dl_pos hβ k).le, dl_rpow hβ, inv_inv, mul_div_cancel_left₀ _ (Gam_pos hβ).ne']
  rw [stableJumps_Ioi hβ (dls_pos hβ k), e, h, ENNReal.ofReal_add (Nat.cast_nonneg _) zero_le_one,
    ENNReal.ofReal_natCast, ENNReal.ofReal_one]

lemma lln_at [IsProbabilityMeasure P] (hβ : β ∈ Ioo (0 : ℝ) 1) (hN : IsPoisson N (stableInt β) P) (v : ℝ≥0) :
    ∀ᵐ ω ∂P, (∀ k, N ω (Iic v ×ˢ Ioi (dls β k)) ≠ ⊤) ∧
      Tendsto (fun k : ℕ => (N ω (Iic v ×ˢ Ioi (dls β k))).toReal / (k + 1)) atTop (𝓝 v) := by
  set J : ℕ → Set ℝ≥0 := fun k => Ioi (dls β k) with hJ
  have hJm : Monotone J := fun a b h => Ioi_subset_Ioi (antitone_dls hβ h)
  set B : ℕ → Set (ℝ≥0 × ℝ≥0) := fun n => Iic v ×ˢ disjointed J n with hB
  have hBm : ∀ n, MeasurableSet (B n) := fun n =>
    measurableSet_Iic.prod (MeasurableSet.disjointed (fun _ => measurableSet_Ioi) n)
  have hBd : Pairwise (Function.onFun Disjoint B) := fun i j h =>
    Disjoint.set_prod_right (disjoint_disjointed J h) _ _
  have hfin : ∀ n, stableJumps β (J n) = n + 1 := fun n => stableJumps_dls hβ n
  have hjump : ∀ n, stableJumps β (disjointed J n) = 1 := by
    intro n
    cases n with
    | zero => rw [disjointed_zero, hfin, Nat.cast_zero, zero_add]
    | succ n =>
      have e : disjointed J (n + 1) = J (n + 1) \ J n := by
        have h1 := hJm.disjointed_succ (not_isMax n)
        rwa [Order.succ_eq_add_one] at h1
      have hne : stableJumps β (J n) ≠ ⊤ := by
        rw [hfin]
        exact ENNReal.add_ne_top.2 ⟨ENNReal.natCast_ne_top n, ENNReal.one_ne_top⟩
      rw [e, measure_diff (hJm (Nat.le_succ n)) measurableSet_Ioi.nullMeasurableSet hne, hfin, hfin]
      push_cast
      exact ENNReal.add_sub_cancel_left
        (ENNReal.add_ne_top.2 ⟨ENNReal.natCast_ne_top n, ENNReal.one_ne_top⟩)
  have hM : ∀ n, stableInt β (B n) = v := by
    intro n
    rw [hB, stableInt_box, leb_Iic, hjump, mul_one]
  have hMt : ∀ n, stableInt β (B n) ≠ ⊤ := fun n => by
    rw [hM]
    exact ENNReal.coe_ne_top
  have hlaw : ∀ n, HasLaw (fun ω => N ω (B n)) ((poissonMeasure v).map fun k : ℕ => (k : ℝ≥0∞)) P := by
    intro n
    have h1 := hN.law (B n) (hBm n) (hMt n)
    rwa [hM, ENNReal.toNNReal_coe] at h1
  set Y : ℕ → Ω → ℝ := fun n ω => (N ω (B n)).toReal with hY
  have hfinae : ∀ᵐ ω ∂P, ∀ n, N ω (B n) ≠ ⊤ := ae_all_iff.2 fun n => count_nat hN (hBm n) (hMt n)
  have hmean : ∫⁻ ω, N ω (B 0) ∂P = v := by
    have h1 := lintegral_map' (μ := P) (f := fun a : ℝ≥0∞ => a) (g := fun ω => N ω (B 0))
      measurable_id.aemeasurable (hlaw 0).aemeasurable
    rw [← h1, (hlaw 0).map_eq, lintegral_map (show Measurable (fun a : ℝ≥0∞ => a) from measurable_id) .of_discrete]
    exact MoT.POIH.lintegral_poisson v
  have hint : Integrable (Y 0) P :=
    integrable_toReal_of_lintegral_ne_top (hlaw 0).aemeasurable (hmean ▸ ENNReal.coe_ne_top)
  have hEY : P[Y 0] = (v : ℝ) := by
    rw [hY, integral_toReal (hlaw 0).aemeasurable (hfinae.mono fun ω h => (h 0).lt_top), hmean]
    rfl
  have hind : Pairwise (Function.onFun (IndepFun · · P) Y) := by
    intro i j hij
    have hd : Pairwise (Function.onFun Disjoint ![B i, B j]) := by
      intro a b hab
      fin_cases a <;> fin_cases b
      · exact absurd rfl hab
      · exact hBd hij
      · exact hBd hij.symm
      · exact absurd rfl hab
    have h1 := hN.indep 2 ![B i, B j] (fun a => by fin_cases a <;> exact hBm _)
      (fun a => by fin_cases a <;> exact hMt _) hd
    have h2 := h1.indepFun (show (0 : Fin 2) ≠ 1 by decide)
    exact h2.comp ENNReal.measurable_toReal ENNReal.measurable_toReal
  have hid : ∀ n, IdentDistrib (Y n) (Y 0) P P := by
    intro n
    have h1 : IdentDistrib (fun ω => N ω (B n)) (fun ω => N ω (B 0)) P P :=
      ⟨(hlaw n).aemeasurable, (hlaw 0).aemeasurable, (hlaw n).map_eq.trans (hlaw 0).map_eq.symm⟩
    exact h1.comp ENNReal.measurable_toReal
  have hsum : ∀ ω k, N ω (Iic v ×ˢ J k) = ∑ i ∈ Finset.range (k + 1), N ω (B i) := by
    intro ω k
    have e : Iic v ×ˢ J k = ⋃ i ∈ Finset.range (k + 1), B i := by
      have h1 : J k = ⋃ i ∈ Finset.range (k + 1), disjointed J i := by
        have h2 := partialSups_disjointed J
        have h3 : partialSups J k = J k := by rw [hJm.partialSups_eq]
        rw [← h3, ← h2, partialSups_eq_biSup]
        simp only [Set.iSup_eq_iUnion, Finset.mem_range, Nat.lt_succ_iff]
      rw [h1, hB, prod_iUnion₂]
    rw [e, measure_biUnion_finset (fun i _ j _ h => hBd h) fun i _ => hBm i]
  filter_upwards [strong_law_ae_real Y hint hind hid, hfinae] with ω h1 h2
  have h3 : ∀ k, N ω (Iic v ×ˢ J k) ≠ ⊤ := fun k => by
    rw [hsum]
    exact ENNReal.sum_ne_top.2 fun i _ => h2 i
  refine ⟨h3, ?_⟩
  rw [hEY] at h1
  have h4 := (tendsto_add_atTop_iff_nat 1).2 h1
  refine h4.congr fun k => ?_
  change _ = (N ω (Iic v ×ˢ J k)).toReal / _
  rw [hsum, ENNReal.toReal_sum fun i _ => h2 i, Nat.cast_add_one]

lemma ae_lln [IsProbabilityMeasure P] (hβ : β ∈ Ioo (0 : ℝ) 1) (hN : IsPoisson N (stableInt β) P) :
    ∀ᵐ ω ∂P, ∀ v : ℝ≥0, Tendsto (fun k : ℕ => (N ω (Iic v ×ˢ Ioi (dls β k))).toReal / (k + 1)) atTop (𝓝 v) := by
  filter_upwards [ae_all_iff.2 fun m => lln_at hβ hN (d m)] with ω h v
  have hmono : ∀ {a b : ℝ≥0}, a ≤ b → ∀ m, b ≤ d m → ∀ k : ℕ,
      (N ω (Iic a ×ˢ Ioi (dls β k))).toReal ≤ (N ω (Iic b ×ˢ Ioi (dls β k))).toReal := by
    intro a b hab m hm k
    refine ENNReal.toReal_mono (ne_top_of_le_ne_top ((h m).1 k) ?_) ?_
    · exact measure_mono (prod_mono_left (Iic_subset_Iic.2 hm))
    · exact measure_mono (prod_mono_left (Iic_subset_Iic.2 hab))
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · rcases lt_or_ge a 0 with ha0 | ha0
    · exact .of_forall fun k => ha0.trans_le (div_nonneg ENNReal.toReal_nonneg (by positivity))
    have h1 : a.toNNReal < v := Real.toNNReal_lt_iff_lt_coe ha0 |>.2 ha
    obtain ⟨m, hm1, hm2⟩ := exists_d h1
    have h2 : a < d m := (Real.toNNReal_lt_iff_lt_coe ha0).1 hm1
    filter_upwards [(h m).2.eventually_const_lt h2] with k hk
    refine hk.trans_le (div_le_div_of_nonneg_right ?_ (by positivity))
    obtain ⟨m', hm', -⟩ := exists_d (lt_add_one v)
    refine ENNReal.toReal_mono (ne_top_of_le_ne_top ((h m').1 k) ?_) ?_
    · exact measure_mono (prod_mono_left (Iic_subset_Iic.2 hm'.le))
    · exact measure_mono (prod_mono_left (Iic_subset_Iic.2 hm2.le))
  · have hb0 : 0 ≤ b := v.coe_nonneg.trans hb.le
    have h1 : v < b.toNNReal := Real.lt_toNNReal_iff_coe_lt.2 hb
    obtain ⟨m, hm1, hm2⟩ := exists_d h1
    have h2 : (d m : ℝ) < b := Real.lt_toNNReal_iff_coe_lt.1 hm2
    filter_upwards [(h m).2.eventually_lt_const h2] with k hk
    exact (div_le_div_of_nonneg_right (hmono hm1.le m le_rfl k) (by positivity)).trans_lt hk

/-- The model: almost surely the next-point function of the closed range of the subordinator is `Nice`, and `Th`
of it is the subordinator. -/
theorem ae_model [IsProbabilityMeasure P] (hβ : β ∈ Ioo (0 : ℝ) 1) (hN : IsPoisson N (stableInt β) P) :
    ∀ᵐ ω ∂P, Nice β (next (subRange (N ω))) ∧ Th β (next (subRange (N ω))) = subT (N ω) ∧
      MoT.Pf.S02_B3b.Path (subT (N ω)) := by
  filter_upwards [ae_good hβ hN, ae_atoms hβ hN, ae_lln hβ hN] with ω hg ha hl
  have hx := path_subT hg
  refine and_assoc.1 ⟨nice_of hβ hx fun m => ?_, hx⟩
  change Tendsto (fun k : ℕ => (gapCount (subRange (N ω)) (dl β k) (d m) : ℝ) / (k + 1)) atTop _
  set L := invR (subT (N ω)) (d m) with hL
  set c : ℕ → ℝ≥0∞ := fun k => N ω (Iic L ×ˢ Ioi (dls β k)) with hc
  have h1 : ∀ k, (gapCount (subRange (N ω)) (dl β k) (d m) : ℝ≥0∞) ≤ c k ∧
      c k ≤ (gapCount (subRange (N ω)) (dl β k) (d m) : ℝ≥0∞) + 1 := fun k =>
    gapCount_subRange hg ha (dl_pos hβ k) (d m)
  have hct : ∀ k, c k ≠ ⊤ := fun k =>
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.natCast_ne_top _, ENNReal.one_ne_top⟩) (h1 k).2
  have h2 : Tendsto (fun k : ℕ => (c k).toReal / (k + 1) - 1 / ((k : ℝ) + 1)) atTop (𝓝 (L - 0)) :=
    (hl L).sub tendsto_one_div_add_atTop_nhds_zero_nat
  rw [sub_zero] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h2 (hl L) (fun k => ?_) fun k => ?_
  · have h3 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.natCast_ne_top _, ENNReal.one_ne_top⟩) (h1 k).2
    rw [ENNReal.toReal_add (ENNReal.natCast_ne_top _) ENNReal.one_ne_top, ENNReal.toReal_natCast,
      ENNReal.toReal_one] at h3
    change (c k).toReal / _ - 1 / _ ≤ _
    rw [div_sub_div_same]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  · have h3 := ENNReal.toReal_mono (hct k) (h1 k).1
    rw [ENNReal.toReal_natCast] at h3
    exact div_le_div_of_nonneg_right h3 (by positivity)

end MoT.Pf.S02_B6
