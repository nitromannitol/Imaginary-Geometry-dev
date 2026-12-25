import MoT.S15A22Def

/-!
# 15.A22, part A: the functionals of the driver

* `gp_eq_zero_iff`: the gap of `x` is zero exactly if `x` is swallowed; `gp_absorb`: then it stays zero.
* `im_congr`, `gp_congr`, `lcl_congr`, `mart_congr`: values at `t` depend only on the driver up to `t`.
* `loc_capT`, `loc_gridT`, `loc_stp`: the stopping rules see only the path up to themselves.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S15A22

open InteractingSLE InteractingSLE.MartChar InteractingSLE.MartChar.RealFlow

variable {w w' : Dr} {x y k r β : ℝ} {t s : ℝ≥0}

theorem rl_coe (w : Dr) (t : ℝ≥0) : rl w t = w t := by simp [rl]

theorem rl_zero (h0 : w 0 = 0) : rl w 0 = 0 := by simpa [rl] using h0

theorem rl_congr (h : ∀ u ≤ t, w u = w' u) : ∀ v ∈ Icc (0 : ℝ) t, rl w v = rl w' v := fun _ hv =>
  h _ (Real.toNNReal_le_iff_le_coe.2 hv.2)

theorem im_apply (x : ℝ) (w : Dr) (t : ℝ≥0) : im x w t = rightImg (rl w) x t := rfl
theorem gp_apply (x : ℝ) (w : Dr) (t : ℝ≥0) : gp x w t = im x w t - im 0 w t := rfl
theorem gap0_apply (w : Dr) (t : ℝ≥0) : gap0 w t = im 0 w t - w t := rfl

theorem im_congr (h : ∀ u ≤ t, w u = w' u) : im x w t = im x w' t :=
  InteractingSLE.Supp8.GB6.rightImg_congr (continuous_rl w') t.coe_nonneg (rl_congr h)

theorem gp_congr (h : ∀ u ≤ t, w u = w' u) : gp x w t = gp x w' t := by
  rw [gp_apply, gp_apply, im_congr h, im_congr h]

theorem gap0_congr (h : ∀ u ≤ t, w u = w' u) : gap0 w t = gap0 w' t := by
  rw [gap0_apply, gap0_apply, im_congr h, h t le_rfl]

theorem le_im (x : ℝ) (w : Dr) (t : ℝ≥0) : w t ≤ im x w t := by
  rw [← rl_coe w t]; exact le_rightImg (continuous_rl w) x t.coe_nonneg

theorem gap0_nonneg (w : Dr) (t : ℝ≥0) : 0 ≤ gap0 w t := sub_nonneg.2 (le_im 0 w t)

theorem im_mono (hxy : x ≤ y) (w : Dr) (t : ℝ≥0) : im x w t ≤ im y w t := rightImg_mono_index (continuous_rl w) t.coe_nonneg hxy

theorem gp_nonneg (hx : 0 ≤ x) (w : Dr) (t : ℝ≥0) : 0 ≤ gp x w t := sub_nonneg.2 (im_mono hx w t)

theorem gp_mono (hxy : x ≤ y) (w : Dr) (t : ℝ≥0) : gp x w t ≤ gp y w t := sub_le_sub_right (im_mono hxy w t) _

theorem gp_le (x : ℝ) (w : Dr) (t : ℝ≥0) : gp x w t ≤ im x w t - w t := sub_le_sub_left (le_im 0 w t) _

theorem im_zero (h0 : w 0 = 0) (hx : 0 ≤ x) : im x w 0 = x := by
  rw [im_apply, NNReal.coe_zero]; exact rightImg_zero (continuous_rl w) (rl_zero h0) hx

theorem gp_zero (h0 : w 0 = 0) (hx : 0 ≤ x) : gp x w 0 = x := by rw [gp_apply, im_zero h0 hx, im_zero h0 le_rfl, sub_zero]

theorem gp_absorb (hx : 0 ≤ x) (hst : s ≤ t) (h : gp x w s = 0) : gp x w t = 0 := by
  rcases hx.eq_or_lt with rfl | hx
  · exact sub_self _
  · exact sub_eq_zero.2 (rightImg_eq_of_eq (continuous_rl w) s.coe_nonneg hst hx (sub_eq_zero.1 h).symm).symm

/-- The gap of `x` is zero exactly if `x` is swallowed. -/
theorem gp_eq_zero_iff (hx : 0 < x) : gp x w t = 0 ↔ ¬ Alive (rl w) x t := by
  have hc := continuous_rl w
  constructor
  · intro h ha
    -- a smaller point is alive too
    have h1 : im 0 w t = im x w t := (sub_eq_zero.1 h).symm
    obtain ⟨z, hz0, hzx, hz⟩ := InteractingSLE.Sec7.ColCov.exists_alive_lt hc t.coe_nonneg ha hx
    have h2 : rightImg (rl w) 0 t ≤ gImg (rl w) z t := rightImg_le_gImg hc t.coe_nonneg hz0 hz
    have h3 : gImg (rl w) z t < gImg (rl w) x t := by
      have := (cflow_lt_and_sub_le hc hz hzx t.coe_nonneg ⟨t.coe_nonneg, le_rfl⟩).1
      unfold gImg; linarith
    rw [im_apply, im_apply, rightImg_eq_gImg hc t.coe_nonneg ha] at h1
    linarith
  · intro h
    refine sub_eq_zero.2 ?_
    show rightImg _ x _ = rightImg _ 0 _
    have e : imgSet (rl w) x t = imgSet (rl w) 0 t := by
      ext g
      constructor
      · rintro ⟨y', h1, h2, h3⟩; exact ⟨y', hx.trans h1, h2, h3⟩
      · rintro ⟨y', h1, h2, h3⟩
        exact ⟨y', lt_of_not_ge fun hle => h (h2.of_le hc hle t.coe_nonneg), h2, h3⟩
    rw [rightImg, rightImg, e]

theorem alive_of_gp (hx : 0 < x) (h : gp x w t ≠ 0) : Alive (rl w) x t := by
  by_contra h'; exact h ((gp_eq_zero_iff hx).2 h')

theorem gp_pos_iff (hx : 0 < x) : 0 < gp x w t ↔ Alive (rl w) x t :=
  ⟨fun h => alive_of_gp hx h.ne', fun h => lt_of_le_of_ne (gp_nonneg hx.le w t) fun e => (gp_eq_zero_iff hx).1 e.symm h⟩

/-! ## The swallowing time -/

theorem sw_le (h : gp x w t = 0) : sw x w ≤ t := csInf_le (OrderBot.bddBelow _) h

theorem gp_sw (h : gp x w t = 0) : gp x w (sw x w) = 0 := S08I.hit_mem ⟨t, h⟩

theorem gp_ne_of_lt (h : t < sw x w) : gp x w t ≠ 0 := S08I.hit_ne h

theorem sw_congr (h0 : gp x w (sw x w) = 0) (h : ∀ u ≤ sw x w, w u = w' u) : gp x w' (sw x w) = 0 ∧ sw x w' = sw x w := by
  have h1 : gp x w' (sw x w) = 0 := by rw [← gp_congr h]; exact h0
  refine ⟨h1, S08F.hit_eq h1 fun s hs => ?_⟩
  rw [← gp_congr fun u hu => h u (hu.trans hs.le)]
  exact gp_ne_of_lt hs

/-! ## Local rules -/

theorem Loc.inf {S T : Dr → ℝ≥0} (hS : Loc S) (hT : Loc T) : Loc fun w => min (S w) (T w) := by
  have key : ∀ {S T : Dr → ℝ≥0}, Loc S → Loc T → ∀ w w' : Dr, S w ≤ T w → (∀ u ≤ S w, w u = w' u) →
      min (S w') (T w') = S w := fun {S T} hS hT w w' hle h => by
    have h1 := hS w w' h
    rw [h1, min_eq_left]
    by_contra hlt
    have hlt := not_le.1 hlt
    have h2 := hT w' w fun u hu => (h u (hu.trans hlt.le)).symm
    exact absurd (h2 ▸ hle) (not_le.2 hlt)
  intro w w' h
  dsimp only at h ⊢
  rcases le_total (S w) (T w) with hle | hle
  · rw [min_eq_left hle] at h ⊢
    exact key hS hT w w' hle h
  · rw [min_eq_right hle] at h ⊢
    rw [min_comm]
    exact key hT hS w w' hle h

theorem capF_apply (n : ℕ) (x : ℝ) (w : Dr) (t : ℝ≥0) :
    capF n x w t = min (max ((n : ℝ) - t) 0) (max (gp x w t - 1 / ((n : ℝ) + 1)) 0) := rfl

theorem capF_eq_zero {n : ℕ} : capF n x w t = 0 ↔ (n : ℝ≥0) ≤ t ∨ gp x w t ≤ 1 / ((n : ℝ) + 1) := by
  have h1 : (0 : ℝ) ≤ max ((n : ℝ) - t) 0 := le_max_right _ _
  have h2 : (0 : ℝ) ≤ max (gp x w t - 1 / ((n : ℝ) + 1)) 0 := le_max_right _ _
  have e1 : max ((n : ℝ) - t) 0 = 0 ↔ (n : ℝ≥0) ≤ t := by
    rw [max_eq_right_iff, sub_nonpos, ← NNReal.coe_le_coe, NNReal.coe_natCast]
  have e2 : max (gp x w t - 1 / ((n : ℝ) + 1)) 0 = 0 ↔ gp x w t ≤ 1 / ((n : ℝ) + 1) := by rw [max_eq_right_iff, sub_nonpos]
  rw [capF_apply, ← e1, ← e2]
  constructor
  · intro h
    rcases min_choice (max ((n : ℝ) - t) 0) (max (gp x w t - 1 / ((n : ℝ) + 1)) 0) with h' | h'
    · exact Or.inl (h'.symm.trans h)
    · exact Or.inr (h'.symm.trans h)
  · rintro (h | h)
    · rw [h, min_eq_left h2]
    · rw [h, min_eq_right h1]

theorem capF_n (n : ℕ) (x : ℝ) (w : Dr) : capF n x w n = 0 := capF_eq_zero.2 (Or.inl le_rfl)

theorem capT_le (n : ℕ) (x : ℝ) (w : Dr) : capT n x w ≤ n := csInf_le (OrderBot.bddBelow _) (capF_n n x w)

theorem capT_spec (n : ℕ) (x : ℝ) (w : Dr) : capF n x w (capT n x w) = 0 := S08I.hit_mem ⟨_, capF_n n x w⟩

theorem lt_gp_of_lt_capT {n : ℕ} (h : t < capT n x w) : t < n ∧ 1 / ((n : ℝ) + 1) < gp x w t := by
  have := S08I.hit_ne h
  rw [Ne, capF_eq_zero, not_or, not_le, not_le] at this
  exact this

/-- Up to `capT` the gap is at least `1/(n+1)`, if it is so at the start. -/
theorem le_gp_of_le_capT {n : ℕ} (h0 : w 0 = 0) (hx : 1 / ((n : ℝ) + 1) < x) (h : t ≤ capT n x w) : 1 / ((n : ℝ) + 1) ≤ gp x w t := by
  have hx0 : 0 ≤ x := (by positivity : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1)).trans hx.le
  rcases eq_or_lt_of_le (show 0 ≤ t from bot_le) with ht | ht
  · rw [← ht, gp_zero h0 hx0]; exact hx.le
  haveI hne : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht⟩
  have hT : Tendsto (gp x w) (𝓝[<] t) (𝓝 (gp x w t)) := ((gp x w).continuous.tendsto t).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto hT (eventually_nhdsWithin_of_forall fun s hs => ?_)
  exact (lt_gp_of_lt_capT (lt_of_lt_of_le hs h)).2.le

theorem capT_pos {n : ℕ} (hn : 0 < n) (h0 : w 0 = 0) (hx : 1 / ((n : ℝ) + 1) < x) : 0 < capT n x w := by
  refine lt_of_le_of_ne bot_le fun e => ?_
  have hx0 : 0 ≤ x := (by positivity : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1)).trans hx.le
  have h1 := capT_spec n x w
  rw [← e, capF_eq_zero, gp_zero h0 hx0] at h1
  rcases h1 with h1 | h1
  · exact absurd h1 (not_le.2 (by exact_mod_cast hn))
  · exact absurd h1 (not_le.2 hx)

theorem loc_capT (n : ℕ) (x : ℝ) : Loc (capT n x) := fun w w' h => by
  have key : ∀ t ≤ capT n x w, capF n x w t = capF n x w' t := fun t ht => by
    rw [capF_apply, capF_apply, gp_congr fun u hu => h u (hu.trans ht)]
  refine S08F.hit_eq ((key _ le_rfl).symm.trans (capT_spec n x w)) fun s hs => ?_
  rw [← key s hs.le]; exact S08I.hit_ne hs

/-- If the gap of `x` is positive up to `t`, the rule `capT n` is later than `t` for large `n`. -/
theorem eventually_lt_capT (hx : 0 < x) (h : 0 < gp x w t) : ∀ᶠ n : ℕ in atTop, t < capT n x w := by
  have hpos : ∀ s ≤ t, 0 < gp x w s := fun s hs => lt_of_le_of_ne (gp_nonneg hx.le w s) fun e => h.ne' (gp_absorb hx.le hs e.symm)
  obtain ⟨m, hm, hmin⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).exists_isMinOn ⟨0, le_rfl, bot_le⟩ (gp x w).continuous.continuousOn
  have h1 : ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 1) < gp x w m := tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const (hpos m hm.2)
  filter_upwards [h1, eventually_gt_atTop ⌈(t : ℝ)⌉₊] with n hn hn'
  by_contra hle
  rcases capF_eq_zero.1 (capT_spec n x w) with h2 | h2
  · have h3 := h2.trans (not_lt.1 hle)
    have h4 : (t : ℝ) < n := (Nat.le_ceil _).trans_lt (by exact_mod_cast hn')
    exact absurd h3 (not_le.2 (by exact_mod_cast h4))
  · have h3 : gp x w m ≤ gp x w (capT n x w) := hmin ⟨bot_le, not_lt.1 hle⟩
    linarith

/-! ## The local time and the grid rule -/

theorem gapCount_congr {F F' : Set ℝ≥0} (δ : ℝ) (h : ∀ u ≤ t, u ∈ F ↔ u ∈ F') : Lev.gapCount F δ t = Lev.gapCount F' δ t := by
  have key : ∀ {F F' : Set ℝ≥0}, (∀ u ≤ t, u ∈ F ↔ u ∈ F') → ∀ a b, b ≤ t → Lev.IsGap F a b → Lev.IsGap F' a b :=
    fun h a b hb g => ⟨g.lt, (h a (g.lt.le.trans hb)).1 g.left, (h b hb).1 g.right,
      fun u hu hF => g.empty u hu ((h u (hu.2.le.trans hb)).2 hF)⟩
  unfold Lev.gapCount
  congr 1
  ext g
  exact ⟨fun ⟨h1, h2, h3⟩ => ⟨key h _ _ h2 h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨key (fun u hu => (h u hu).symm) _ _ h2 h1, h2, h3⟩⟩

theorem lcl_congr (h : ∀ u ≤ t, w u = w' u) : lcl β w t = lcl β w' t := by
  unfold lcl S08I.clk
  congr 1
  funext n
  rw [gapCount_congr _ fun u hu => ?_]
  show gap0 w u = 0 ↔ gap0 w' u = 0
  rw [gap0_congr fun z hz => h z (hz.trans hu)]

theorem lcl_zero (β : ℝ) (w : Dr) : lcl β w 0 = 0 := by
  unfold lcl S08I.clk
  have e : ∀ δ : ℝ, Lev.gapCount {t | gap0 w t = 0} δ 0 = 0 := fun δ => by
    unfold Lev.gapCount
    convert Set.ncard_empty (ℝ≥0 × ℝ≥0)
    ext g
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
    rintro ⟨h1, h2, -⟩
    exact absurd h1.lt (not_lt.2 (h2.trans bot_le))
  simp only [e, Nat.cast_zero, mul_zero]
  exact tendsto_const_nhds.limUnder_eq

theorem gr_mono (n : ℕ) : Monotone (gr n) := fun a b h => by unfold gr; gcongr

theorem gridT_spec (β : ℝ) (n : ℕ) (v : ℝ≥0) (w : Dr) : (v : ℝ) < lcl β w (gridT β n v w) ∨ (n : ℝ≥0) ≤ gridT β n v w :=
  Nat.find_spec (exists_grid β n v w)

theorem loc_gridT (β : ℝ) (n : ℕ) (v : ℝ≥0) : Loc (gridT β n v) := fun w w' h => by
  have key : ∀ m, gr n m ≤ gridT β n v w → lcl β w (gr n m) = lcl β w' (gr n m) := fun m hm => lcl_congr fun u hu => h u (hu.trans hm)
  show gr n (Nat.find (exists_grid β n v w')) = gr n (Nat.find (exists_grid β n v w))
  congr 1
  rw [Nat.find_eq_iff]
  refine ⟨?_, fun m hm => ?_⟩
  · have := gridT_spec β n v w
    rwa [show lcl β w (gridT β n v w) = lcl β w' (gridT β n v w) from key _ le_rfl] at this
  · rw [← key m (gr_mono n hm.le)]
    exact Nat.find_min _ hm

theorem gridT_pos {n : ℕ} (hn : 0 < n) (v : ℝ≥0) (w : Dr) : 0 < gridT β n v w := by
  refine lt_of_le_of_ne bot_le fun e => ?_
  rcases gridT_spec β n v w with h | h
  · rw [← e, lcl_zero] at h; exact absurd h (not_lt.2 v.2)
  · rw [← e] at h; exact absurd h (not_le.2 (by exact_mod_cast hn))

theorem loc_stp (β : ℝ) (n : ℕ) (v : ℝ≥0) (x : ℝ) : Loc (stp β n v x) := (loc_gridT β n v).inf (loc_capT n x)

theorem stp_le (β : ℝ) (n : ℕ) (v : ℝ≥0) (x : ℝ) (w : Dr) : stp β n v x w ≤ n := (min_le_right _ _).trans (capT_le n x w)

end MoT.S15A22
