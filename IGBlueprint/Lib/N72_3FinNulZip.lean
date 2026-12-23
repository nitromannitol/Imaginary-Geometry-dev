import IGBlueprint.Lib.N72_3FinNulOpn
import IGBlueprint.Lib.N23_1FinOde
import IGBlueprint.Lib.N23_1FinMono
import IGBlueprint.Lib.N23_1FinExclude
import IGBlueprint.Lib.N38_3FinAlive

/-!
# Node 72.3, `NullStep`: the backward curves which do not meet the driver

`free_real`, `gu_of_free`: a backward curve which does not meet the driver on `(s, T]` is real and gives a gap which follows the flow. `en_closed`: if the
path leaves the circle of its inverse map at once after the time `s`, the end values of the gaps on `(s, τ]` form a closed set.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_3Fin

open IGBlueprint IGBlueprint.Lib RadSew IGBlueprint.Lib.N23_1Fin

variable {W : Angle}

/-- The noise of the gaps. -/
def nz (W : Angle) (u : ℝ) : ℝ := -W u.toNNReal

theorem nz_cont (hW : Continuous W) : Continuous (nz W) := (hW.comp continuous_real_toNNReal).neg

/-- The backward curve does not meet the driver at the time `u`. -/
def Off (W : Angle) (T : ℝ≥0) (y : ℝ) (u : ℝ≥0) : Prop := ∀ k : ℤ, coverStep W u T y ≠ ((W u + 2 * π * k : ℝ) : ℂ)

theorem off_sin {T u : ℝ≥0} {y : ℝ} (h : Off W T y u) (him : (coverStep W u T y).im = 0) : Real.sin (((coverStep W u T y).re - W u) / 2) ≠ 0 :=
  N38_3Fin.sin_half_ne fun k hk => h k (Complex.ext (by rw [Complex.ofReal_re]; linarith) (by rw [him, Complex.ofReal_im]))

/-- **A backward curve which does not meet the driver is real.** -/
theorem free_real (hA : AllGen W) {s T : ℝ≥0} {y : ℝ} (h : ∀ u : ℝ≥0, s < u → u ≤ T → Off W T y u) :
    ∀ u : ℝ≥0, s ≤ u → u ≤ T → (coverStep W u T y).im = 0 := by
  by_contra! hbad
  obtain ⟨u₀, h1, h2, h3⟩ := hbad
  have hc : ContinuousOn (fun u : ℝ≥0 => (coverStep W u T y).im) (Iic T) :=
    Complex.continuous_im.comp_continuousOn (continuousOn_coverStep hA T (z := (y : ℂ)) (by simp))
  have hT : (coverStep W T T y).im = 0 := by rw [coverStep_self hA T (by simp)]; simp
  set S : Set ℝ≥0 := {v | v ∈ Icc u₀ T ∧ ∀ u ∈ Icc v T, (coverStep W u T y).im = 0} with hS
  have hTS : T ∈ S := ⟨⟨h2, le_rfl⟩, fun u hu => by rw [le_antisymm hu.2 hu.1]; exact hT⟩
  set b := sInf S
  have hb : b ∈ Icc u₀ T := ⟨le_csInf ⟨T, hTS⟩ fun v hv => hv.1.1, csInf_le (OrderBot.bddBelow S) hTS⟩
  have hab : ∀ u, b < u → u ≤ T → (coverStep W u T y).im = 0 := fun u hu huT => by
    obtain ⟨v, hv, hvu⟩ := exists_lt_of_csInf_lt ⟨T, hTS⟩ hu
    exact hv.2 u ⟨hvu.le, huT⟩
  have hb0 : (coverStep W b T y).im = 0 := by
    rcases hb.2.eq_or_lt with h' | h'
    · rw [h']; exact hT
    have : (𝓝[Ioo b T] b).NeBot := by rw [nhdsWithin_Ioo_eq_nhdsGT h']; infer_instance
    refine tendsto_nhds_unique (((hc b hb.2).mono (fun u hu => hu.2.le : Ioo b T ⊆ Iic T)).tendsto) (tendsto_const_nhds.congr' ?_)
    exact eventually_mem_nhdsWithin.mono fun u hu => (hab u hu.1 hu.2.le).symm
  have hub : u₀ < b := lt_of_le_of_ne hb.1 fun he => h3 (he ▸ hb0)
  have hsb : s < b := h1.trans_lt hub
  obtain ⟨Θ, h4, -, h5⟩ := coverStep_back hA (zero_le.trans_lt hsb) (off_sin (h b hsb hb.2) hb0)
  have hre : coverStep W b T y = ((coverStep W b T y).re : ℂ) := Complex.ext (by simp) (by simpa using hb0)
  obtain ⟨δ, hδ, h6⟩ := Metric.mem_nhdsWithin_iff.1 h5
  set d : ℝ := max (u₀ : ℝ) (b - δ / 2)
  have hub' : (u₀ : ℝ) < b := NNReal.coe_lt_coe.2 hub
  have hd : d < b := max_lt hub' (by linarith)
  have hd0 : 0 ≤ d := u₀.2.trans (le_max_left _ _)
  have key : ∀ u : ℝ≥0, d ≤ u → u ≤ b → (coverStep W u T y).im = 0 := fun u hu hub => by
    have h7 := h6 (show (u : ℝ) ∈ Metric.ball (b : ℝ) δ ∩ Iic (b : ℝ) from ⟨by
      rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 hub))]
      linarith [(le_max_right (u₀ : ℝ) (b - δ / 2)).trans hu], NNReal.coe_le_coe.2 hub⟩)
    simp only [mem_ofPred_eq, Real.toNNReal_coe] at h7
    rw [coverStep_comp hA hub hb.2 (by simp), hre, h7, Complex.ofReal_im]
  have hdS : (⟨d, hd0⟩ : ℝ≥0) ∈ S := by
    refine ⟨⟨NNReal.coe_le_coe.1 (le_max_left _ _), (NNReal.coe_lt_coe.1 (show ((⟨d, hd0⟩ : ℝ≥0) : ℝ) < b from hd)).le.trans hb.2⟩, fun u hu => ?_⟩
    rcases le_or_gt u b with h8 | h8
    · exact key u (NNReal.coe_le_coe.2 hu.1) h8
    · exact hab u h8 hu.2
  exact absurd (csInf_le (OrderBot.bddBelow S) hdS) (not_le.2 (NNReal.coe_lt_coe.1 (show ((⟨d, hd0⟩ : ℝ≥0) : ℝ) < b from hd)))

/-- The gap of the backward curve. -/
def cg (W : Angle) (T : ℝ≥0) (y : ℝ) (u : ℝ) : ℝ := (coverStep W u.toNNReal T y).re - W u.toNNReal

theorem cg_end (hA : AllGen W) (T : ℝ≥0) (y : ℝ) : cg W T y T = y - W T := by
  unfold cg; rw [Real.toNNReal_coe, coverStep_self hA T (by simp), Complex.ofReal_re]

/-- **A backward curve which does not meet the driver is a gap which follows the flow.** -/
theorem gu_of_free (hA : AllGen W) {s T : ℝ≥0} {y : ℝ} (hy : y - W T ∈ Ioo 0 (2 * π)) (h : ∀ u : ℝ≥0, s < u → u ≤ T → Off W T y u) :
    Gu (nz W) s T (cg W T y) := by
  have hre := free_real hA h
  have hc : ContinuousOn (cg W T y) (Icc (s : ℝ) T) :=
    (continuousOn_backre hA T y le_rfl).sub (hA.cont.comp continuous_real_toNNReal).continuousOn
  have hnn : ∀ u ∈ Ioc (s : ℝ) T, s < u.toNNReal ∧ u.toNNReal ≤ T := fun u hu =>
    ⟨(Real.lt_toNNReal_iff_coe_lt).2 hu.1, Real.toNNReal_le_iff_le_coe.2 hu.2⟩
  have hne : ∀ u ∈ Ioc (s : ℝ) T, ∀ k : ℤ, cg W T y u ≠ 2 * π * k := fun u hu k hk => by
    obtain ⟨h1, h2⟩ := hnn u hu
    refine h _ h1 h2 k (Complex.ext ?_ ?_)
    · rw [Complex.ofReal_re]; unfold cg at hk; linarith
    · rw [hre _ h1.le h2, Complex.ofReal_im]
  have hin : ∀ u ∈ Ioc (s : ℝ) T, cg W T y u ∈ Ioo 0 (2 * π) := fun u hu => by
    have hsub : Icc u (T : ℝ) ⊆ Icc (s : ℝ) T := Icc_subset_Icc_left hu.1.le
    have hio : ∀ x ∈ Icc u (T : ℝ), x ∈ Ioc (s : ℝ) T := fun x hx => ⟨hu.1.trans_le hx.1, hx.2⟩
    have he := cg_end hA T y
    constructor
    · by_contra! h1
      obtain ⟨x, hx, hx0⟩ := intermediate_value_Icc hu.2 (hc.mono hsub) (show (0 : ℝ) ∈ _ from ⟨h1, by rw [he]; exact hy.1.le⟩)
      exact hne x (hio x hx) 0 (by rw [hx0]; simp)
    · by_contra! h1
      obtain ⟨x, hx, hx0⟩ := intermediate_value_Icc' hu.2 (hc.mono hsub) (show (2 * π) ∈ _ from ⟨by rw [he]; exact hy.2.le, h1⟩)
      exact hne x (hio x hx) 1 (by rw [hx0]; simp)
  refine ⟨hc, hin, fun a ha t ht => ?_⟩
  have hio : ∀ x ∈ Icc a t, x ∈ Ioc (s : ℝ) T := fun x hx => ⟨ha.1.trans_le hx.1, hx.2.trans ht.2⟩
  have h1 := back_integral hA T y (s.2.trans ha.1.le) ht.1 ht.2 (fun u hu => hre _ (hnn u (hio u hu)).1.le (hnn u (hio u hu)).2)
    fun u hu => hin u (hio u hu)
  have h2 : ∫ r in a..t, Real.cot (cg W T y r / 2) = (coverStep W t.toNNReal T y).re - (coverStep W a.toNNReal T y).re := h1
  rw [h2]; unfold cg nz; ring

/-- **The last meeting with the driver.** -/
theorem last_hit (hA : AllGen W) {s T : ℝ≥0} {y : ℝ} (h : ¬ ∀ u : ℝ≥0, s < u → u ≤ T → Off W T y u) :
    ∃ v, s < v ∧ v ≤ T ∧ ¬ Off W T y v ∧ ∀ u, v < u → u ≤ T → Off W T y u := by
  push Not at h
  obtain ⟨u₀, h1, h2, h3⟩ := h
  have hiff : ∀ u, ¬ Off W T y u ↔ Complex.sin ((coverStep W u T y - W u) / 2) = 0 := fun u => by
    unfold Off
    push Not
    rw [Complex.sin_eq_zero_iff]
    refine exists_congr fun k => ⟨fun h => ?_, fun h => ?_⟩
    · rw [h]; push_cast; ring
    · push_cast; linear_combination 2 * h
  set S : Set ℝ≥0 := Icc u₀ T ∩ (fun u => Complex.sin ((coverStep W u T y - W u) / 2)) ⁻¹' {0}
  have hc : ContinuousOn (fun u : ℝ≥0 => Complex.sin ((coverStep W u T y - W u) / 2)) (Icc u₀ T) :=
    Complex.continuous_sin.comp_continuousOn ((((continuousOn_coverStep hA T (z := (y : ℂ)) (by simp)).mono fun u hu => hu.2).sub
      (Complex.continuous_ofReal.comp hA.cont).continuousOn).div_const 2)
  have hS : IsCompact S := isCompact_Icc.of_isClosed_subset (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨v, hv, hmax⟩ := hS.exists_isGreatest ⟨u₀, ⟨le_rfl, h2⟩, (hiff _).1 h3⟩
  refine ⟨v, h1.trans_le hv.1.1, hv.1.2, (hiff _).2 hv.2, fun u hu huT => ?_⟩
  by_contra hn
  exact absurd (hmax ⟨⟨hv.1.1.trans hu.le, huT⟩, (hiff _).1 hn⟩) (not_le.2 hu)

/-- **The end values are the real points of the circle at the time `s`.** -/
theorem en_eq (hA : AllGen W) {s τ : ℝ≥0} (hsτ : s < τ) (hk : ∀ u : ℝ≥0, s < u → u ≤ τ → 0 < (coverStep W s u (W u)).im) :
    En (nz W) s τ = Icc 0 (2 * π) ∩ (fun x : ℝ => (coverStep W s τ (((W τ + x : ℝ) : ℝ) : ℂ)).im) ⁻¹' {0} := by
  have hoff : ∀ y : ℝ, (coverStep W s τ y).im = 0 → ∀ u : ℝ≥0, s < u → u ≤ τ → Off W τ y u := fun y him u hu huτ k hkk => by
    have h1 := hk u hu huτ
    rw [coverStep_comp hA hu.le huτ (by simp), hkk] at him
    push_cast at him
    rw [coverStep_deck hA] at him
    rw [Complex.add_im] at him
    have : ((2 * π * k : ℂ)).im = 0 := by
      rw [show (2 * π * k : ℂ) = ((2 * π * k : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_im]
    linarith
  ext x
  constructor
  · rintro ⟨g, hg, rfl⟩
    have hgτ := hg.2.1 τ ⟨NNReal.coe_lt_coe.2 hsτ, le_rfl⟩
    refine ⟨Ioo_subset_Icc_self hgτ, ?_⟩
    show (coverStep W s τ _).im = 0
    refine free_real hA ?_ s le_rfl hsτ.le
    by_contra hn
    obtain ⟨v, h1, h2, h3, h4⟩ := last_hit hA hn
    have hvτ : v < τ := lt_of_le_of_ne h2 fun he => by
      subst he
      unfold Off at h3
      push Not at h3
      obtain ⟨k, h3⟩ := h3
      rw [coverStep_self hA v (by simp)] at h3
      have h5 : g v = 2 * π * k := by have := Complex.ofReal_injective h3; linarith
      rw [h5] at hgτ
      have h6 : (0 : ℝ) < k := by have := hgτ.1; have := Real.pi_pos; by_contra! h; nlinarith
      have h7 : (k : ℝ) < 1 := by have := hgτ.2; have := Real.pi_pos; by_contra! h; nlinarith
      have h8 : 0 < k := by exact_mod_cast h6
      have h9 : k < 1 := by exact_mod_cast h7
      omega
    have hG := gu_of_free hA (y := W τ + g τ) (by rw [add_sub_cancel_left]; exact hgτ) h4
    have hv' : (v : ℝ) ∈ Ioo (s : ℝ) τ := ⟨NNReal.coe_lt_coe.2 h1, NNReal.coe_lt_coe.2 hvτ⟩
    have hg' : Gu (nz W) v τ g := ⟨hg.1.mono (Icc_subset_Icc_left hv'.1.le), fun u hu => hg.2.1 u ⟨hv'.1.trans hu.1, hu.2⟩,
      fun a ha t ht => hg.2.2 a ⟨hv'.1.trans ha.1, ha.2⟩ t ht⟩
    have hgv := hg.2.1 v ⟨hv'.1, hv'.2.le⟩
    have hne : cg W τ (W τ + g τ) v ≠ g v := fun he => by
      unfold Off at h3
      push Not at h3
      obtain ⟨k, h3⟩ := h3
      have h5 : g v = 2 * π * k := by rw [← he]; unfold cg; rw [Real.toNNReal_coe, h3, Complex.ofReal_re]; ring
      rw [h5] at hgv
      have h6 : (0 : ℝ) < k := by have := hgv.1; have := Real.pi_pos; by_contra! h; nlinarith
      have h7 : (k : ℝ) < 1 := by have := hgv.2; have := Real.pi_pos; by_contra! h; nlinarith
      have h8 : 0 < k := by exact_mod_cast h6
      have h9 : k < 1 := by exact_mod_cast h7
      omega
    have he : cg W τ (W τ + g τ) τ = g τ := by rw [cg_end hA]; ring
    have hτ : (τ : ℝ) ∈ Icc (v : ℝ) τ := ⟨hv'.2.le, le_rfl⟩
    rcases lt_or_gt_of_ne hne with h5 | h5
    · exact (gu_lt (nz_cont hA.cont) hG hg' h5 _ hτ).ne he
    · exact (gu_lt (nz_cont hA.cont) hg' hG h5 _ hτ).ne' he
  · rintro ⟨hx, him⟩
    have h1 := hoff _ him
    have h2 := h1 τ hsτ le_rfl
    unfold Off at h2
    rw [coverStep_self hA τ (by simp)] at h2
    have h0 : x ≠ 0 := fun h => h2 0 (by rw [h]; simp)
    have h3 : x ≠ 2 * π := fun h => h2 1 (by rw [h]; simp)
    refine ⟨_, gu_of_free hA (y := W τ + x) ?_ h1, by rw [cg_end hA]; ring⟩
    rw [add_sub_cancel_left]
    exact ⟨lt_of_le_of_ne hx.1 h0.symm, lt_of_le_of_ne hx.2 h3⟩

theorem en_closed (hA : AllGen W) {s τ : ℝ≥0} (hsτ : s < τ) (hk : ∀ u : ℝ≥0, s < u → u ≤ τ → 0 < (coverStep W s u (W u)).im) :
    IsClosed (En (nz W) s τ) := by
  rw [en_eq hA hsτ hk]
  refine isClosed_Icc.inter (IsClosed.preimage ?_ isClosed_singleton)
  have h1 := (N23_1.radialCoverInv_spec (continuous_shiftW hA.cont s) (hA.gen s (τ - s))).1
  exact Complex.continuous_im.comp (h1.comp_continuous (by fun_prop) fun x => by simp)

end IGBlueprint.Lib.N72_3Fin
