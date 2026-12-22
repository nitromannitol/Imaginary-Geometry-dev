import IGBlueprint.Lib.N29_5Uniformize
import IGBlueprint.Lib.N29_5Cells
import IGBlueprint.Lib.N29_5Crosses

/-! The cell theory of 29.5 for two arbitrary walls: two lines, the second weakly above the
first. The contacts then come in the same order on both, every component of the gap is a Jordan
cell between two contacts, and it carries a lens. The proofs are those of `N29_5PinOrder`,
`N29_5Cells` and `N29_5Uniformize`, which use nothing else of the strip data. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric Bornology
open IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5
open InteractingSLE.Foundations.ThetaCurve (arc arcInt IsArcFrom)
open InteractingSLE.WangWu (jordanIn JordanSides)
open LQGMetric.JordanMap (IsJordanCurve)
open scoped Real

namespace IGBlueprint.Lib.N34_4

open IGBlueprint

variable {a b c : Passage} {u₁ u₂ v₁ v₂ : ℝ}

/-- Two walls of a cell: lines, the second weakly above the first. -/
def TwoWalls (a c : Passage) : Prop := a.line ∧ c.line ∧ N29_1.Above a.pos c.pos

/-- A crosscut through a common point of the walls: it meets every line in the strip only there,
and it has the two ends of each such line on two sides. -/
theorem exists_pin_cut2 (htw : TwoWalls a c) {z : ℂ} (hza : z ∈ range a.pos)
    (hzc : z ∈ range c.pos) :
    ∃ V W : Set ℂ, IsOpen V ∧ IsOpen W ∧ Disjoint V W ∧ upSet a.pos ∩ downSet c.pos ⊆ V ∪ W ∧
      ∀ f : ℝ → ℂ, ProperLine f →
      Disjoint (range f) (downSet a.pos) → Disjoint (range f) (upSet c.pos) →
      ∀ s, f s = z → (∀ u < s, f u ∈ V) ∧ (∀ u, s < u → f u ∈ W) := by
  have ha := properLine_of_line htw.1
  have hc := properLine_of_line htw.2.1
  obtain ⟨sa, hsa⟩ := hza
  obtain ⟨sc, hsc⟩ := hzc
  obtain ⟨σ, ⟨σc, σi, σ0, σ1⟩, σsub⟩ := exists_lower_access ha sa
  obtain ⟨τ, ⟨τc, τi, τ0, τ1⟩, τsub⟩ := exists_upper_access hc sc
  rw [hsa] at σ0
  rw [hsc] at τ0
  set k : ℝ → ℂ := fun u => if u ≤ 1 / 2 then σ (1 - 2 * u) else τ (2 * u - 1) with hk
  have kl : ∀ u : ℝ, u ≤ 1 / 2 → k u = σ (1 - 2 * u) := fun u h => if_pos h
  have kr : ∀ u : ℝ, ¬ u ≤ 1 / 2 → k u = τ (2 * u - 1) := fun u h => if_neg h
  have khalf : k (1 / 2) = dia z := by
    rw [kl _ le_rfl]
    norm_num [σ0]
  have klow : ∀ u ∈ Ioo (0 : ℝ) (1 / 2), k u ∈ dia '' downSet a.pos := by
    intro u hu
    rw [kl u hu.2.le]
    exact σsub ⟨_, ⟨by linarith [hu.2], by linarith [hu.1]⟩, rfl⟩
  have khigh : ∀ u ∈ Ioo (1 / 2 : ℝ) 1, k u ∈ dia '' upSet c.pos := by
    intro u hu
    rw [kr u (not_le.2 hu.1)]
    exact τsub ⟨_, ⟨by linarith [hu.1], by linarith [hu.2]⟩, rfl⟩
  have k0 : k 0 = -I := by
    rw [kl 0 (by norm_num)]
    norm_num [σ1]
  have k1 : k 1 = I := by
    rw [kr 1 (by norm_num)]
    norm_num [τ1]
  have kcases : ∀ u ∈ Icc (0 : ℝ) 1, (u = 0 ∧ k u = -I) ∨ (u = 1 ∧ k u = I) ∨
      (u = 1 / 2 ∧ k u = dia z) ∨ (u ∈ Ioo (0 : ℝ) (1 / 2) ∧ k u ∈ dia '' downSet a.pos) ∨
      (u ∈ Ioo (1 / 2 : ℝ) 1 ∧ k u ∈ dia '' upSet c.pos) := by
    intro u hu
    rcases hu.1.eq_or_lt with h | h
    · subst h; exact Or.inl ⟨rfl, k0⟩
    rcases hu.2.eq_or_lt with h' | h'
    · subst h'; exact Or.inr (Or.inl ⟨rfl, k1⟩)
    rcases lt_trichotomy u (1 / 2) with h'' | h'' | h''
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨h, h''⟩, klow u ⟨h, h''⟩⟩)))
    · subst h''; exact Or.inr (Or.inr (Or.inl ⟨rfl, khalf⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨h'', h'⟩, khigh u ⟨h'', h'⟩⟩)))
  have kmem : ∀ u ∈ Ioo (0 : ℝ) 1, k u ∈ diamond := by
    intro u hu
    rcases kcases u (Ioo_subset_Icc_self hu) with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩ | ⟨-, v, -, h⟩ |
      ⟨-, v, -, h⟩
    · exact absurd h hu.1.ne'
    · exact absurd h hu.2.ne
    · rw [h]; exact dia_mem z
    · rw [← h]; exact dia_mem v
    · rw [← h]; exact dia_mem v
  have kcont : ContinuousOn k (Icc 0 1) := by
    have h1 : ContinuousOn k (Icc 0 (1 / 2)) := by
      refine (σc.comp (by fun_prop : Continuous fun u : ℝ => 1 - 2 * u).continuousOn
        fun u hu => ⟨by linarith [hu.2], by linarith [hu.1]⟩).congr fun u hu => kl u hu.2
    have h2 : ContinuousOn k (Icc (1 / 2) 1) := by
      refine (τc.comp (by fun_prop : Continuous fun u : ℝ => 2 * u - 1).continuousOn
        fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩).congr fun u hu => ?_
      rcases hu.1.eq_or_lt with h | h
      · subst h
        show k (1 / 2) = τ (2 * (1 / 2) - 1)
        rw [khalf]
        norm_num [τ0]
      · exact kr u (not_le.2 h)
    have h3 := h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc
    rwa [Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)] at h3
  have hax : ∀ w : ℂ, w = I ∨ w = -I → w ∉ diamond := by
    rintro w (rfl | rfl) h
    · have h' : |(I : ℂ).re| + |(I : ℂ).im| < 1 := h
      norm_num at h'
    · have h' : |(-I : ℂ).re| + |(-I : ℂ).im| < 1 := h
      norm_num at h'
  have hII : (-I : ℂ) ≠ I := fun h => by
    have := congrArg Complex.im h
    norm_num at this
  have sep : Disjoint (dia '' downSet a.pos) (dia '' upSet c.pos) := by
    rw [disjoint_image_iff dia_injective]
    exact ((disjoint_up_down ha).mono_left
      (Above.up_subset ha hc (htw.2.2))).symm
  have zlow : dia z ∉ dia '' downSet a.pos := by
    rintro ⟨v, hv, h⟩
    rw [dia_injective h] at hv
    exact notMem_of_mem_down ha hv ⟨sa, hsa⟩
  have zhigh : dia z ∉ dia '' upSet c.pos := by
    rintro ⟨v, hv, h⟩
    rw [dia_injective h] at hv
    exact notMem_of_mem_up hc hv ⟨sc, hsc⟩
  have kinj : InjOn k (Icc 0 1) := by
    intro u hu v hv h
    rcases lt_trichotomy u (1 / 2) with hu' | hu' | hu' <;>
      rcases lt_trichotomy v (1 / 2) with hv' | hv' | hv'
    · rw [kl u hu'.le, kl v hv'.le] at h
      have := σi ⟨by linarith, by linarith [hu.1]⟩ ⟨by linarith, by linarith [hv.1]⟩ h
      linarith
    · rw [hv', khalf, kl u hu'.le, ← σ0] at h
      have := σi ⟨by linarith, by linarith [hu.1]⟩ (by norm_num) h
      linarith
    · exfalso
      have hL : k u = -I ∨ k u ∈ dia '' downSet a.pos := by
        rcases hu.1.eq_or_lt with e | e
        · exact Or.inl (e ▸ k0)
        · exact Or.inr (klow u ⟨e, hu'⟩)
      have hR : k v = I ∨ k v ∈ dia '' upSet c.pos := by
        rcases hv.2.eq_or_lt with e | e
        · exact Or.inl (e ▸ k1)
        · exact Or.inr (khigh v ⟨hv', e⟩)
      have hd : ∀ {S : Set ℂ} {w : ℂ}, w ∈ dia '' S → w ∈ diamond := by
        rintro S w ⟨y, -, rfl⟩; exact dia_mem y
      rw [h] at hL
      rcases hL with hL | hL <;> rcases hR with hR | hR
      · exact hII (hL.symm.trans hR)
      · exact hax _ (Or.inr hL) (hd hR)
      · exact hax _ (Or.inl hR) (hd hL)
      · exact sep.le_bot ⟨hL, hR⟩
    · rw [hu', khalf, kl v hv'.le, ← σ0] at h
      have := σi (by norm_num) ⟨by linarith, by linarith [hv.1]⟩ h
      linarith
    · rw [hu', hv']
    · rw [hu', khalf, kr v (not_le.2 hv'), ← τ0] at h
      have := τi (by norm_num) ⟨by linarith, by linarith [hv.2]⟩ h
      linarith
    · exfalso
      have hL : k v = -I ∨ k v ∈ dia '' downSet a.pos := by
        rcases hv.1.eq_or_lt with e | e
        · exact Or.inl (e ▸ k0)
        · exact Or.inr (klow v ⟨e, hv'⟩)
      have hR : k u = I ∨ k u ∈ dia '' upSet c.pos := by
        rcases hu.2.eq_or_lt with e | e
        · exact Or.inl (e ▸ k1)
        · exact Or.inr (khigh u ⟨hu', e⟩)
      have hd : ∀ {S : Set ℂ} {w : ℂ}, w ∈ dia '' S → w ∈ diamond := by
        rintro S w ⟨y, -, rfl⟩; exact dia_mem y
      rw [← h] at hL
      rcases hL with hL | hL <;> rcases hR with hR | hR
      · exact hII (hL.symm.trans hR)
      · exact hax _ (Or.inr hL) (hd hR)
      · exact hax _ (Or.inl hR) (hd hL)
      · exact sep.le_bot ⟨hL, hR⟩
    · rw [hv', khalf, kr u (not_le.2 hu'), ← τ0] at h
      have := τi ⟨by linarith, by linarith [hu.2]⟩ (by norm_num) h
      linarith
    · rw [kr u (not_le.2 hu'), kr v (not_le.2 hv')] at h
      have := τi ⟨by linarith, by linarith [hu.2]⟩ ⟨by linarith, by linarith [hv.2]⟩ h
      linarith
  -- the crosscut in the logarithmic plane, turned so that it is a proper line
  set K : ℝ → ℂ := fun t => diaInv (k (logistic t)) with hK
  have klog : ∀ t, k (logistic t) ∈ diamond := fun t => kmem _ (logistic_mem t)
  have Kcont : Continuous K :=
    continuousOn_diaInv.comp_continuous (kcont.comp_continuous continuous_logistic
      fun t => Ioo_subset_Icc_self (logistic_mem t)) klog
  have Kinj : Function.Injective K := by
    intro s t h
    have h1 := congrArg dia h
    simp only [hK] at h1
    rw [dia_diaInv (klog s), dia_diaInv (klog t)] at h1
    exact strictMono_logistic.injective (kinj (Ioo_subset_Icc_self (logistic_mem s))
      (Ioo_subset_Icc_self (logistic_mem t)) h1)
  have klim : ∀ {l : Filter ℝ} {e : ℝ}, e ∈ Icc (0 : ℝ) 1 → Tendsto logistic l (𝓝 e) →
      Tendsto (fun t => k (logistic t)) l (𝓝 (k e)) := by
    intro l e he hl
    refine (kcont e he).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hl, ?_⟩)
    exact Eventually.of_forall fun t => Ioo_subset_Icc_self (logistic_mem t)
  have ratio : ∀ {l : Filter ℝ} {y : ℝ}, Tendsto (fun t => k (logistic t)) l (𝓝 ((y : ℂ) * I)) →
      Tendsto (fun t => (k (logistic t)).im / (1 - |(k (logistic t)).re|)) l (𝓝 y) := by
    intro l y h
    have h1 := (continuous_im.tendsto _).comp h
    have h2 := (continuous_re.abs.tendsto _).comp h
    have e1 : ((y : ℂ) * I).im = y := by simp
    have e2 : |((y : ℂ) * I).re| = 0 := by simp
    rw [e1] at h1
    rw [e2] at h2
    have h3 := h1.div (tendsto_const_nhds.sub h2) (show (1 : ℝ) - 0 ≠ 0 by norm_num)
    rw [sub_zero, div_one] at h3
    exact h3
  have eim : ∀ t, squeeze (K t).im = (k (logistic t)).im / (1 - |(k (logistic t)).re|) :=
    fun t => squeeze_unsq (diamond_ratio (klog t))
  have Klo : Tendsto (fun t => (K t).im) atBot atBot := by
    have h0 : Tendsto (fun t => k (logistic t)) atBot (𝓝 (((-1 : ℝ) : ℂ) * I)) := by
      have := klim (by norm_num) tendsto_logistic_atBot
      rw [k0] at this
      simpa using this
    refine tendsto_atBot.2 fun M => ?_
    filter_upwards [(ratio h0).eventually
      (eventually_le_nhds (abs_lt.1 (abs_squeeze_lt M)).1)] with t ht
    rw [← eim] at ht
    exact strictMono_squeeze.le_iff_le.1 ht
  have Khi : Tendsto (fun t => (K t).im) atTop atTop := by
    have h0 : Tendsto (fun t => k (logistic t)) atTop (𝓝 (((1 : ℝ) : ℂ) * I)) := by
      have := klim (by norm_num) tendsto_logistic_atTop
      rw [k1] at this
      simpa using this
    refine tendsto_atTop.2 fun M => ?_
    filter_upwards [(ratio h0).eventually
      (eventually_ge_nhds (abs_lt.1 (abs_squeeze_lt M)).2)] with t ht
    rw [← eim] at ht
    exact strictMono_squeeze.le_iff_le.1 ht
  set L : ℝ → ℂ := fun t => -I * K t with hL
  have Lre : ∀ t, (L t).re = (K t).im := fun t => by simp [hL]
  have hLp : ProperLine L := by
    refine ⟨continuous_const.mul Kcont, fun s t h => Kinj (mul_left_cancel₀ ?_ h), ?_, ?_⟩
    · exact neg_ne_zero.2 I_ne_zero
    · exact Klo.congr fun t => (Lre t).symm
    · exact Khi.congr fun t => (Lre t).symm
  have Kbound : ∃ R : ℝ, ∀ t, |(K t).re| ≤ R := by
    obtain ⟨u₀, hu₀, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 zero_le_one)
      (continuous_re.abs.comp_continuousOn kcont)
    have hm : |(k u₀).re| < 1 := by
      rcases kcases u₀ hu₀ with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, v, -, h⟩ | ⟨-, v, -, h⟩
      · rw [h]; norm_num
      · rw [h]; norm_num
      · rw [h]; exact diamond_re (dia_mem z)
      · rw [← h]; exact diamond_re (dia_mem v)
      · rw [← h]; exact diamond_re (dia_mem v)
    refine ⟨unsq |(k u₀).re|, fun t => ?_⟩
    have h1 : |(k (logistic t)).re| ≤ |(k u₀).re| :=
      hmax (Ioo_subset_Icc_self (logistic_mem t))
    have hm' : |(|(k u₀).re|)| < 1 := by rwa [abs_abs]
    have h2 : squeeze |(K t).re| = |(k (logistic t)).re| := by
      have h3 : squeeze (K t).re = (k (logistic t)).re := squeeze_unsq (diamond_re (klog t))
      rcases le_total 0 (K t).re with h | h
      · have h4 : 0 ≤ squeeze (K t).re := by
          have := strictMono_squeeze.monotone h
          have e0 : squeeze 0 = 0 := by simp [squeeze]
          rwa [e0] at this
        rw [abs_of_nonneg h, ← h3, abs_of_nonneg h4]
      · have h4 : squeeze (K t).re ≤ 0 := by
          have := strictMono_squeeze.monotone h
          have e0 : squeeze 0 = 0 := by simp [squeeze]
          rwa [e0] at this
        rw [abs_of_nonpos h, squeeze_neg, ← h3, abs_of_nonpos h4]
    rw [← strictMono_squeeze.le_iff_le, h2, squeeze_unsq hm']
    exact h1
  obtain ⟨R, hR⟩ := Kbound
  obtain ⟨hU, hD, hdisj, hcov, -, -, -, -, -⟩ := hLp.sides'
  have gap : upSet a.pos ∩ downSet c.pos ⊆
      (fun w => -I * w) ⁻¹' upSet L ∪ (fun w => -I * w) ⁻¹' downSet L := by
    intro w hw
    rw [← preimage_union, mem_preimage, hcov]
    rintro ⟨t, ht⟩
    have e : w = K t := (mul_left_cancel₀ (neg_ne_zero.2 I_ne_zero) ht).symm
    have hu := logistic_mem t
    rcases lt_trichotomy (logistic t) (1 / 2) with h' | h' | h'
    · obtain ⟨v, hv, ev⟩ := klow _ ⟨hu.1, h'⟩
      have e' : K t = v := by simp only [hK, ← ev, diaInv_dia]
      exact (disjoint_up_down ha).le_bot ⟨hw.1, by rw [e, e']; exact hv⟩
    · have e' : K t = z := by simp only [hK, h', khalf, diaInv_dia]
      exact notMem_of_mem_up ha hw.1 ⟨sa, by rw [e, e', hsa]⟩
    · obtain ⟨v, hv, ev⟩ := khigh _ ⟨h', hu.2⟩
      have e' : K t = v := by simp only [hK, ← ev, diaInv_dia]
      exact (disjoint_up_down hc).le_bot ⟨by rw [e, e']; exact hv, hw.2⟩
  have hmul : Continuous fun w : ℂ => -I * w := continuous_const.mul continuous_id
  refine ⟨(fun w => -I * w) ⁻¹' upSet L, (fun w => -I * w) ⁻¹' downSet L, hU.preimage hmul,
    hD.preimage hmul, hdisj.preimage _, gap, ?_⟩
  intro f hf hfa hfc s hfs
  -- the line meets the crosscut only at the pin
  have meet : ∀ u t, f u = K t → u = s := by
    intro u t h
    have hu := logistic_mem t
    rcases lt_trichotomy (logistic t) (1 / 2) with h' | h' | h'
    · obtain ⟨v, hv, e⟩ := klow _ ⟨hu.1, h'⟩
      have e' : K t = v := by simp only [hK, ← e, diaInv_dia]
      exact absurd hv (fun hv => hfa.le_bot ⟨mem_range_self u, by rw [h, e']; exact hv⟩)
    · have e' : K t = z := by simp only [hK, h', khalf, diaInv_dia]
      exact hf.inj (h.trans (e'.trans hfs.symm))
    · obtain ⟨v, hv, e⟩ := khigh _ ⟨h', hu.2⟩
      have e' : K t = v := by simp only [hK, ← e, diaInv_dia]
      exact absurd hv (fun hv => hfc.le_bot ⟨mem_range_self u, by rw [h, e']; exact hv⟩)
  have off : ∀ u, u ≠ s → -I * f u ∈ upSet L ∪ downSet L := by
    intro u hu
    rw [hcov]
    rintro ⟨t, ht⟩
    exact hu (meet u t (mul_left_cancel₀ (neg_ne_zero.2 I_ne_zero) ht).symm)
  have side : ∀ S : Set ℝ, IsPreconnected S → s ∉ S → ∀ {P Q : Set ℂ}, IsOpen P → IsOpen Q →
      Disjoint P Q → P ∪ Q = upSet L ∪ downSet L → (∃ u ∈ S, -I * f u ∈ P) →
      ∀ u ∈ S, -I * f u ∈ P := by
    intro S hS hsS P Q hP hQ hPQ hun ⟨u₁, hu₁, h₁⟩ u hu
    have himg : IsPreconnected ((fun u => -I * f u) '' S) :=
      hS.image _ (continuous_const.mul hf.cont).continuousOn
    have hsub : (fun u => -I * f u) '' S ⊆ P ∪ Q := by
      rintro w ⟨v, hv, rfl⟩
      rw [hun]
      exact off v fun e => hsS (e ▸ hv)
    exact himg.subset_left_of_subset_union hP hQ hPQ hsub ⟨_, mem_image_of_mem _ hu₁, h₁⟩
      (mem_image_of_mem _ hu)
  constructor
  · intro u hu
    refine side (Iio s) isPreconnected_Iio (lt_irrefl s) hU hD hdisj rfl ?_ u hu
    obtain ⟨v, hv1, hv2⟩ := ((hf.lo.eventually (eventually_lt_atBot (-R))).and
      (eventually_lt_atBot s)).exists
    refine ⟨v, hv2, hLp.mem_upSet_of_ray fun τ' hτ => ?_⟩
    rintro ⟨t, ht⟩
    have e : K t = f v - (τ' : ℂ) := by
      have h1 := congrArg (fun w => I * w) ht
      simp only [hL] at h1
      linear_combination h1 + (K t - f v + (τ' : ℂ)) * (I_sq) * 1
    have h2 := congrArg Complex.re e
    rw [sub_re, ofReal_re] at h2
    have h3 := (abs_le.1 (hR t)).1
    have h4 : (f v).re < -R := hv1
    linarith
  · intro u hu
    refine side (Ioi s) isPreconnected_Ioi (lt_irrefl s) hD hU hdisj.symm (union_comm _ _) ?_ u hu
    obtain ⟨v, hv1, hv2⟩ := ((hf.hi.eventually (eventually_gt_atTop R)).and
      (eventually_gt_atTop s)).exists
    refine ⟨v, hv2, hLp.mem_downSet_of_ray fun τ' hτ => ?_⟩
    rintro ⟨t, ht⟩
    have e : K t = f v + (τ' : ℂ) := by
      have h1 := congrArg (fun w => I * w) ht
      simp only [hL] at h1
      linear_combination h1 + (K t - f v - (τ' : ℂ)) * (I_sq) * 1
    have h2 := congrArg Complex.re e
    rw [add_re, ofReal_re] at h2
    have h3 := (abs_le.1 (hR t)).2
    have h4 : R < (f v).re := hv1
    linarith

/-- Both walls lie in the closed strip between them. -/
theorem strip_lines2 (htw : TwoWalls a c) :
    ∀ f ∈ ({a.pos, c.pos} : Set (ℝ → ℂ)), ProperLine f ∧
      Disjoint (range f) (downSet a.pos) ∧ Disjoint (range f) (upSet c.pos) := by
  have ha := properLine_of_line htw.1
  have hc := properLine_of_line htw.2.1
  intro f hf
  rcases hf with rfl | rfl
  · exact ⟨ha, disjoint_left.2 fun x hx h => notMem_of_mem_down ha h hx,
      (hc.disjoint_closure_down.mono_right (Above.dual ha hc htw.2.2)).symm⟩
  · exact ⟨hc, (ha.disjoint_closure_up.mono_right htw.2.2).symm,
      disjoint_left.2 fun x hx h => notMem_of_mem_up hc h hx⟩

/-- Contacts of the two walls come in the same order on both. -/
theorem order_ac2 (htw : TwoWalls a c) {s t u v : ℝ}
    (hs' : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) (hu : u ∈ Icc (0 : ℝ) 1)
    (hv : v ∈ Icc (0 : ℝ) 1) (e1 : phi a.pos s = phi c.pos u) (e2 : phi a.pos t = phi c.pos v) :
    s ≤ t ↔ u ≤ v := by
  have ha := properLine_of_line htw.1
  have hc := properLine_of_line htw.2.1
  have main : ∀ {s t u v : ℝ}, s ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 → u ∈ Icc (0 : ℝ) 1 →
      v ∈ Icc (0 : ℝ) 1 → phi a.pos s = phi c.pos u → phi a.pos t = phi c.pos v → s ≤ t →
      u ≤ v := by
    intro s t u v hs' ht hu hv e1 e2 hst
    by_contra hcon
    have hvu : v < u := not_le.1 hcon
    have hst' : s < t := lt_of_le_of_ne hst fun h => by
      refine hvu.ne (injOn_phi hc hv hu ?_)
      rw [← e1, ← e2, h]
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have hs0 : 0 < s := lt_of_le_of_ne hs'.1 fun h => by
      have : u = 0 := injOn_phi hc hu h0 (by rw [← e1, ← h, phi_zero, phi_zero])
      linarith [hv.1]
    have ht1 : t < 1 := lt_of_le_of_ne ht.2 fun h => by
      have : v = 1 := injOn_phi hc hv h1 (by rw [← e2, h, phi_one, phi_one])
      linarith [hu.2]
    have hsI : s ∈ Ioo (0 : ℝ) 1 := ⟨hs0, hst'.trans_le ht.2⟩
    have htI : t ∈ Ioo (0 : ℝ) 1 := ⟨hs0.trans hst', ht1⟩
    have huI : u ∈ Ioo (0 : ℝ) 1 :=
      mem_Ioo_of_diamond c.pos hu (e1 ▸ phi_diamond a.pos hsI)
    have hvI : v ∈ Ioo (0 : ℝ) 1 :=
      mem_Ioo_of_diamond c.pos hv (e2 ▸ phi_diamond a.pos htI)
    have mono : ∀ {x y : ℝ}, x ∈ Ioo (0 : ℝ) 1 → y ∈ Ioo (0 : ℝ) 1 → x < y →
        logit x < logit y := fun hx hy h =>
      strictMono_logistic.lt_iff_lt.1 (by rwa [logistic_logit hx, logistic_logit hy])
    have z1 : a.pos (logit s) = c.pos (logit u) :=
      dia_injective (by rw [← phi_of_mem a.pos hsI, ← phi_of_mem c.pos huI, e1])
    have z2 : a.pos (logit t) = c.pos (logit v) :=
      dia_injective (by rw [← phi_of_mem a.pos htI, ← phi_of_mem c.pos hvI, e2])
    obtain ⟨V, W, -, -, hVW, -, cut⟩ := exists_pin_cut2 htw (z := a.pos (logit s))
      (mem_range_self _) (z1 ▸ mem_range_self _)
    obtain ⟨ha1, ha2, ha3⟩ := strip_lines2 htw a.pos (by simp)
    obtain ⟨hc1, hc2, hc3⟩ := strip_lines2 htw c.pos (by simp)
    have hW := (cut a.pos ha1 ha2 ha3 (logit s) rfl).2 (logit t) (mono hsI htI hst')
    have hV := (cut c.pos hc1 hc2 hc3 (logit u) z1.symm).1 (logit v) (mono hvI huI hvu)
    rw [← z2] at hV
    exact hVW.le_bot ⟨hV, hW⟩
  refine ⟨main hs' ht hu hv e1 e2, fun h => ?_⟩
  by_contra hlt
  have h1 := main ht hs' hv hu e2 e1 (not_le.1 hlt).le
  have h2 : u = v := le_antisymm h h1
  have h3 : s = t := injOn_phi ha hs' ht (by rw [e1, e2, h2])
  exact hlt h3.le

theorem vlt2 (e : Exc a c u₁ u₂ v₁ v₂) (htw : TwoWalls a c) :
    v₁ < v₂ := by
  have hc := properLine_of_line htw.2.1
  refine lt_of_le_of_ne ((order_ac2 htw e.v1 e.v2 e.u1 e.u2 e.e1 e.e2).2 e.lt.le) fun h => ?_
  exact e.lt.ne (injOn_phi hc e.u1 e.u2 (by rw [← e.e1, ← e.e2, h]))

theorem mid_a2 (e : Exc a c u₁ u₂ v₁ v₂) (htw : TwoWalls a c)
    {s : ℝ} (h : s ∈ Ioo v₁ v₂) : phi a.pos s ∉ phi c.pos '' Icc 0 1 := by
  rintro ⟨r, hr, er⟩
  have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨e.v1.1.trans h.1.le, h.2.le.trans e.v2.2⟩
  have h1 : u₁ < r := lt_of_not_ge fun hle => not_le.2 h.1
    ((order_ac2 htw hs' e.v1 hr e.u1 er.symm e.e1).2 hle)
  have h2 : r < u₂ := lt_of_not_ge fun hle => not_le.2 h.2
    ((order_ac2 htw e.v2 hs' e.u2 hr e.e2 er.symm).2 hle)
  exact e.miss r ⟨h1, h2⟩ (er ▸ mem_image_of_mem _ hs')

theorem loop_jordan2 (e : Exc a c u₁ u₂ v₁ v₂) (htw : TwoWalls a c) :
    IsJordanCurve (loop a c u₁ u₂ v₁ v₂) := by
  have ha := properLine_of_line htw.1
  have hc := properLine_of_line htw.2.1
  have sub : ∀ (f : ℝ → ℂ), ProperLine f → ∀ p q : ℝ, p ∈ Icc (0 : ℝ) 1 → q ∈ Icc (0 : ℝ) 1 →
      p < q → IsArcFrom (fun t => phi f (p + (q - p) * t)) (phi f p) (phi f q) ∧
        arc (fun t => phi f (p + (q - p) * t)) = phi f '' Icc p q := by
    intro f hf p q hp hq hpq
    have hm : ∀ t ∈ Icc (0 : ℝ) 1, p + (q - p) * t ∈ Icc (0 : ℝ) 1 := by
      intro t ht
      constructor
      · nlinarith [ht.1, hp.1, sub_pos.2 hpq]
      · nlinarith [ht.2, hq.2, sub_pos.2 hpq]
    refine ⟨⟨((continuous_phi hf).comp (by fun_prop)).continuousOn, fun s hs' t ht h => ?_,
      by simp, by
        show phi f (p + (q - p) * 1) = phi f q
        congr 1; ring⟩, ?_⟩
    · have h1 := injOn_phi hf (hm s hs') (hm t ht) h
      exact mul_left_cancel₀ (sub_pos.2 hpq).ne' (add_left_cancel h1)
    · change (phi f ∘ fun t => p + (q - p) * t) '' Icc 0 1 = _
      rw [image_comp]
      congr 1
      have e : (fun t => p + (q - p) * t) = (fun x => p + x) ∘ fun x => (q - p) * x := rfl
      rw [e, image_comp, image_mul_left_Icc (sub_pos.2 hpq).le zero_le_one, image_const_add_Icc]
      congr 1 <;> ring
  obtain ⟨σ1, σ2⟩ := sub a.pos ha v₁ v₂ e.v1 e.v2 (vlt2 e htw)
  obtain ⟨τ1, τ2⟩ := sub c.pos hc u₁ u₂ e.u1 e.u2 e.lt
  rw [← e.e1, ← e.e2] at τ1
  have h := InteractingSLE.Foundations.ThetaCurve.isJordanCurve_arc_union σ1 τ1 (by
    rw [σ2, τ2]
    rintro w ⟨⟨s, hs', rfl⟩, ⟨r, hr, er⟩⟩
    have hs01 : s ∈ Icc (0 : ℝ) 1 := ⟨e.v1.1.trans hs'.1, hs'.2.trans e.v2.2⟩
    rcases hr.1.eq_or_lt with h | h
    · exact Or.inl (by rw [← er, ← h, e.e1])
    rcases hr.2.eq_or_lt with h' | h'
    · exact Or.inr (by rw [mem_singleton_iff, ← er, h', e.e2])
    exact absurd (er ▸ mem_image_of_mem _ hs01) (e.miss r ⟨h, h'⟩))
  rwa [σ2, τ2] at h

theorem cell_props2 (e : Exc a c u₁ u₂ v₁ v₂) (htw : TwoWalls a c) :
    IsOpen (cell a c u₁ u₂ v₁ v₂) ∧ IsPreconnected (cell a c u₁ u₂ v₁ v₂) ∧
      IsBounded (cell a c u₁ u₂ v₁ v₂) ∧ (cell a c u₁ u₂ v₁ v₂).Nonempty ∧
      frontier (cell a c u₁ u₂ v₁ v₂) = loop a c u₁ u₂ v₁ v₂ := by
  obtain ⟨h1, h2, h3, h4, -, -, -, h5, -⟩ := JordanSides (loop_jordan2 e htw)
  exact ⟨h1, h2, h3, h4, h5⟩

theorem cell_closure2 (e : Exc a c u₁ u₂ v₁ v₂) (htw : TwoWalls a c) :
    closure (cell a c u₁ u₂ v₁ v₂) = cell a c u₁ u₂ v₁ v₂ ∪ loop a c u₁ u₂ v₁ v₂ := by
  obtain ⟨h1, -, -, -, h5⟩ := cell_props2 e htw
  rw [closure_eq_self_union_frontier, h5]

theorem cell_off_a2 (e : Exc a c u₁ u₂ v₁ v₂) (htw : TwoWalls a c) :
    Disjoint (phi a.pos '' Icc 0 1) (cell a c u₁ u₂ v₁ v₂) := by
  have ha := properLine_of_line htw.1
  rw [disjoint_left]
  rintro w ⟨s, hs', rfl⟩ hD
  have outer : ∀ S : Set ℝ, IsPreconnected S → S ⊆ Icc 0 1 → Disjoint S (Icc v₁ v₂) →
      s ∈ S → (∃ r ∈ S, r = 0 ∨ r = 1) → False := by
    intro S hS hS1 hSv hsS ⟨r, hr, hr01⟩
    have hd : Disjoint (phi a.pos '' S) (loop a c u₁ u₂ v₁ v₂) := by
      rw [disjoint_left]
      rintro w ⟨t, ht, rfl⟩ (⟨t', ht', h⟩ | ⟨m, hm, h⟩)
      · have h1 : t' = t := injOn_phi ha ⟨e.v1.1.trans ht'.1, ht'.2.trans e.v2.2⟩ (hS1 ht) h
        exact hSv.le_bot ⟨ht, h1 ▸ ht'⟩
      · rcases hm.1.eq_or_lt with h1 | h1
        · have h2 : v₁ = t := injOn_phi ha e.v1 (hS1 ht) (by rw [e.e1, h1, h])
          exact hSv.le_bot ⟨ht, h2 ▸ ⟨le_rfl, (vlt2 e htw).le⟩⟩
        rcases hm.2.eq_or_lt with h3 | h3
        · have h2 : v₂ = t := injOn_phi ha e.v2 (hS1 ht) (by rw [e.e2, ← h3, h])
          exact hSv.le_bot ⟨ht, h2 ▸ ⟨(vlt2 e htw).le, le_rfl⟩⟩
        exact e.miss m ⟨h1, h3⟩ (h ▸ mem_image_of_mem _ (hS1 ht))
    have hp : phi a.pos r ∉ diamond := by
      rcases hr01 with rfl | rfl
      · rw [phi_zero]; exact neg_one_notMem_diamond
      · rw [phi_one]; exact one_notMem_diamond
    exact (cell_disjoint e (hS.image _ (continuous_phi ha).continuousOn) hd
      (mem_image_of_mem _ hr) hp).le_bot ⟨mem_image_of_mem _ hsS, hD⟩
  rcases lt_or_ge s v₁ with h | h
  · refine outer (Icc 0 s) isPreconnected_Icc (Icc_subset_Icc_right hs'.2) ?_ ⟨hs'.1, le_rfl⟩
      ⟨0, ⟨le_rfl, hs'.1⟩, Or.inl rfl⟩
    exact disjoint_left.2 fun t ht ht' => not_lt.2 ht'.1 (ht.2.trans_lt h)
  rcases lt_or_ge v₂ s with h' | h'
  · refine outer (Icc s 1) isPreconnected_Icc (Icc_subset_Icc_left hs'.1) ?_ ⟨le_rfl, hs'.2⟩
      ⟨1, ⟨hs'.2, le_rfl⟩, Or.inr rfl⟩
    exact disjoint_left.2 fun t ht ht' => not_lt.2 ht'.2 (h'.trans_le ht.1)
  exact hD.1 (Or.inl ⟨s, ⟨h, h'⟩, rfl⟩)

theorem cell_off_c2 (e : Exc a c u₁ u₂ v₁ v₂) (htw : TwoWalls a c) :
    Disjoint (phi c.pos '' Icc 0 1) (cell a c u₁ u₂ v₁ v₂) := by
  have hc := properLine_of_line htw.2.1
  rw [disjoint_left]
  rintro w ⟨s, hs', rfl⟩ hD
  have outer : ∀ S : Set ℝ, IsPreconnected S → S ⊆ Icc 0 1 → Disjoint S (Icc u₁ u₂) →
      s ∈ S → (∃ r ∈ S, r = 0 ∨ r = 1) → False := by
    intro S hS hS1 hSu hsS ⟨r, hr, hr01⟩
    have hd : Disjoint (phi c.pos '' S) (loop a c u₁ u₂ v₁ v₂) := by
      rw [disjoint_left]
      rintro w ⟨m, hm, rfl⟩ (⟨t, ht, h⟩ | ⟨m', hm', h⟩)
      · have ht01 : t ∈ Icc (0 : ℝ) 1 := ⟨e.v1.1.trans ht.1, ht.2.trans e.v2.2⟩
        have h1 : u₁ ≤ m := (order_ac2 htw e.v1 ht01 e.u1 (hS1 hm) e.e1 h).1 ht.1
        have h2 : m ≤ u₂ := (order_ac2 htw ht01 e.v2 (hS1 hm) e.u2 h e.e2).1 ht.2
        exact hSu.le_bot ⟨hm, h1, h2⟩
      · have h1 : m' = m := injOn_phi hc ⟨e.u1.1.trans hm'.1, hm'.2.trans e.u2.2⟩ (hS1 hm) h
        exact hSu.le_bot ⟨hm, h1 ▸ hm'⟩
    have hp : phi c.pos r ∉ diamond := by
      rcases hr01 with rfl | rfl
      · rw [phi_zero]; exact neg_one_notMem_diamond
      · rw [phi_one]; exact one_notMem_diamond
    exact (cell_disjoint e (hS.image _ (continuous_phi hc).continuousOn) hd
      (mem_image_of_mem _ hr) hp).le_bot ⟨mem_image_of_mem _ hsS, hD⟩
  rcases lt_or_ge s u₁ with h | h
  · refine outer (Icc 0 s) isPreconnected_Icc (Icc_subset_Icc_right hs'.2) ?_ ⟨hs'.1, le_rfl⟩
      ⟨0, ⟨le_rfl, hs'.1⟩, Or.inl rfl⟩
    exact disjoint_left.2 fun t ht ht' => not_lt.2 ht'.1 (ht.2.trans_lt h)
  rcases lt_or_ge u₂ s with h' | h'
  · refine outer (Icc s 1) isPreconnected_Icc (Icc_subset_Icc_left hs'.1) ?_ ⟨le_rfl, hs'.2⟩
      ⟨1, ⟨hs'.2, le_rfl⟩, Or.inr rfl⟩
    exact disjoint_left.2 fun t ht ht' => not_lt.2 ht'.2 (h'.trans_le ht.1)
  exact hD.1 (Or.inr ⟨s, ⟨h, h'⟩, rfl⟩)

/-- The packed open gap. -/
theorem cell_gap2 (e : Exc a c u₁ u₂ v₁ v₂) (htw : TwoWalls a c) :
    cell a c u₁ u₂ v₁ v₂ ⊆ dia '' upSet a.pos ∩ dia '' downSet c.pos := by
  have ha := properLine_of_line htw.1
  have hc := properLine_of_line htw.2.1
  obtain ⟨-, hpre, -, ⟨y, hy⟩, -⟩ := cell_props2 e htw
  have hcl := cell_closure2 e htw
  have side : ∀ (P Q : Set ℂ), IsOpen P → IsOpen Q → Disjoint P Q →
      cell a c u₁ u₂ v₁ v₂ ⊆ P ∪ Q → ∀ w ∈ loop a c u₁ u₂ v₁ v₂, w ∈ P →
      cell a c u₁ u₂ v₁ v₂ ⊆ P := by
    intro P Q hP hQ hPQ hsub w hw hwP
    have hwc : w ∈ closure (cell a c u₁ u₂ v₁ v₂) := by rw [hcl]; exact Or.inr hw
    obtain ⟨z, hzP, hzD⟩ := mem_closure_iff.1 hwc P hP hwP
    exact hpre.subset_left_of_subset_union hP hQ hPQ hsub ⟨z, hzD, hzP⟩
  obtain ⟨oUa, oDa, dA, -, -⟩ := isOpen_sides ha
  obtain ⟨oUc, oDc, dC, -, -⟩ := isOpen_sides hc
  have hvlt := vlt2 e htw
  refine subset_inter ?_ ?_
  · set m := (u₁ + u₂) / 2 with hm
    have hm' : m ∈ Ioo u₁ u₂ := by
      constructor <;> rw [hm] <;> linarith [e.lt]
    have hm01 : m ∈ Ioo (0 : ℝ) 1 := ⟨e.u1.1.trans_lt hm'.1, hm'.2.trans_le e.u2.2⟩
    refine side _ (dia '' downSet a.pos) oUa oDa dA ?_ (phi c.pos m)
      (Or.inr (mem_image_of_mem _ (Ioo_subset_Icc_self hm'))) ?_
    · intro z hz
      rcases side_cover ha (cell_diamond e hz) with h | h | h
      exacts [Or.inl h, Or.inr h, absurd hz ((cell_off_a2 e htw).subset_compl_right h)]
    · rcases side_cover ha (phi_diamond c.pos hm01) with h | h | h
      · exact h
      · exact absurd h (phi_notMem_side (strip_lines2 htw c.pos (by simp)).2.1
          (Ioo_subset_Icc_self hm01))
      · exact absurd h (e.miss m hm')
  · set m := (v₁ + v₂) / 2 with hm
    have hm' : m ∈ Ioo v₁ v₂ := by
      constructor <;> rw [hm] <;> linarith
    have hm01 : m ∈ Ioo (0 : ℝ) 1 := ⟨e.v1.1.trans_lt hm'.1, hm'.2.trans_le e.v2.2⟩
    refine side _ (dia '' upSet c.pos) oDc oUc dC.symm ?_ (phi a.pos m)
      (Or.inl (mem_image_of_mem _ (Ioo_subset_Icc_self hm'))) ?_
    · intro z hz
      rcases side_cover hc (cell_diamond e hz) with h | h | h
      exacts [Or.inr h, Or.inl h, absurd hz ((cell_off_c2 e htw).subset_compl_right h)]
    · rcases side_cover hc (phi_diamond a.pos hm01) with h | h | h
      · exact absurd h (phi_notMem_side (strip_lines2 htw a.pos (by simp)).2.2
          (Ioo_subset_Icc_self hm01))
      · exact h
      · exact absurd h (mid_a2 e htw hm')

theorem gap_off2 (htw : TwoWalls a c) :
    Disjoint (dia '' upSet a.pos ∩ dia '' downSet c.pos) (phi a.pos '' Icc 0 1) ∧
      Disjoint (dia '' upSet a.pos ∩ dia '' downSet c.pos) (phi c.pos '' Icc 0 1) := by
  have ha := properLine_of_line htw.1
  have hc := properLine_of_line htw.2.1
  constructor
  · rw [disjoint_right]
    rintro w ⟨u, hu, rfl⟩ h
    exact phi_notMem_side (disjoint_left.2 fun w hw h => notMem_of_mem_up ha h hw) hu h.1
  · rw [disjoint_right]
    rintro w ⟨u, hu, rfl⟩ h
    exact phi_notMem_side (disjoint_left.2 fun w hw h => notMem_of_mem_down hc h hw) hu h.2

/-- The cell, in the logarithmic plane, is a component of the gap. -/
theorem cell_isComp2 (e : Exc a c u₁ u₂ v₁ v₂) (htw : TwoWalls a c)
    {z : ℂ} (hz : dia z ∈ cell a c u₁ u₂ v₁ v₂) :
    dia ⁻¹' cell a c u₁ u₂ v₁ v₂ = connectedComponentIn (a.gapRegion c) z := by
  change _ = connectedComponentIn (upSet a.pos ∩ downSet c.pos) z
  have hgap := cell_gap2 e htw
  have hsub : dia ⁻¹' cell a c u₁ u₂ v₁ v₂ ⊆ upSet a.pos ∩ downSet c.pos := by
    intro w hw
    obtain ⟨⟨x, hx, ex⟩, ⟨y, hy, ey⟩⟩ := hgap hw
    exact ⟨dia_injective ex ▸ hx, dia_injective ey ▸ hy⟩
  have hzg : z ∈ upSet a.pos ∩ downSet c.pos := hsub hz
  have hpre : IsPreconnected (dia ⁻¹' cell a c u₁ u₂ v₁ v₂) := by
    have e1 : dia ⁻¹' cell a c u₁ u₂ v₁ v₂ = diaInv '' cell a c u₁ u₂ v₁ v₂ := by
      conv_rhs => rw [← image_cell e]
      rw [image_image]
      simp only [diaInv_dia, image_id']
    rw [e1]
    exact (cell_props2 e htw).2.1.image _ (continuousOn_diaInv.mono (cell_diamond e))
  refine Subset.antisymm (hpre.subset_connectedComponentIn hz hsub) fun w hw => ?_
  have hV : dia '' connectedComponentIn (upSet a.pos ∩ downSet c.pos) z ⊆
      dia '' upSet a.pos ∩ dia '' downSet c.pos := by
    rw [← image_inter dia_injective]
    exact image_mono (connectedComponentIn_subset _ _)
  have hd : Disjoint (dia '' connectedComponentIn (upSet a.pos ∩ downSet c.pos) z)
      (loop a c u₁ u₂ v₁ v₂) :=
    (Disjoint.union_right (gap_off2 htw).1 (gap_off2 htw).2).mono hV (loop_subset_walls e)
  exact absorb (isPreconnected_connectedComponentIn.image _ continuous_dia.continuousOn) hd
    (mem_image_of_mem _ (mem_connectedComponentIn hzg)) hz (mem_image_of_mem _ hw)

theorem cell_isCell2 (e : Exc a c u₁ u₂ v₁ v₂) (htw : TwoWalls a c) :
    Cell a c (dia ⁻¹' cell a c u₁ u₂ v₁ v₂) (pt (phi a.pos v₁)) (pt (phi a.pos v₂)) := by
  have ha := properLine_of_line htw.1
  have hc := properLine_of_line htw.2.1
  obtain ⟨hopen, hpre, hbound, hne, hfr⟩ := cell_props2 e htw
  have hvlt := vlt2 e htw
  have ex : pt (phi a.pos v₁) = pt (phi c.pos u₁) := congrArg pt e.e1
  have ey : pt (phi a.pos v₂) = pt (phi c.pos u₂) := congrArg pt e.e2
  obtain ⟨y, hy⟩ := hne
  have hyz : dia (diaInv y) = y := dia_diaInv (cell_diamond e hy)
  have hball : cell a c u₁ u₂ v₁ v₂ ⊆ ball 0 1 := by
    intro w hw
    have h1 : |w.re| + |w.im| < 1 := cell_diamond e hw
    exact mem_ball_zero_iff.2 ((Complex.norm_le_abs_re_add_abs_im w).trans_lt h1)
  have ha2 := between_line a ha e.v1 e.v2 hvlt
  have hc2 := between_line c hc e.u1 e.u2 e.lt
  rw [← ex, ← ey] at hc2
  refine ⟨?_, ?_, ?_, (precedes_line a ha e.v1 e.v2).2 hvlt.le, ?_, ?_, ?_, ?_⟩
  · refine ⟨diaInv y, ?_, cell_isComp2 e htw (by rw [hyz]; exact hy)⟩
    have h : diaInv y ∈ dia ⁻¹' cell a c u₁ u₂ v₁ v₂ := by
      rw [mem_preimage, hyz]
      exact hy
    rw [cell_isComp2 e htw (by rw [hyz]; exact hy)] at h
    exact connectedComponentIn_subset _ _ h
  · rw [packed_image e]
    exact (jordan_domain (loop_jordan2 e htw) hopen ⟨⟨y, hy⟩, hpre⟩ hball hfr).1
  · intro h
    exact hvlt.ne (injOn_phi ha e.v1 e.v2 (OnePoint.coe_injective h))
  · rw [ex, ey]
    exact (precedes_line c hc e.u1 e.u2).2 e.lt.le
  · rw [ha2.2, trace_line c hc, disjoint_image_iff pt_inj, disjoint_left]
    rintro w ⟨s, hs', rfl⟩ h
    exact mid_a2 e htw hs' h
  · rw [hc2.2, trace_line a ha, disjoint_image_iff pt_inj, disjoint_left]
    rintro w ⟨r, hr, rfl⟩ h
    exact e.miss r hr h
  · rw [packed_image e, (frontier_pt hopen hbound).2, hfr, ha2.1, hc2.1]
    exact image_union _ _ _

theorem exists_exc2 (htw : TwoWalls a c) {z : ℂ}
    (hz : z ∈ a.gapRegion c) :
    ∃ u₁ u₂ v₁ v₂, Exc a c u₁ u₂ v₁ v₂ ∧ dia z ∈ cell a c u₁ u₂ v₁ v₂ := by
  have ha := properLine_of_line htw.1
  have hc := properLine_of_line htw.2.1
  change z ∈ upSet a.pos ∩ downSet c.pos at hz
  obtain ⟨oUa, -, -, pUa, -⟩ := isOpen_sides ha
  obtain ⟨oUc, oDc, dC, -, pDc⟩ := isOpen_sides hc
  have hwU : dia z ∈ dia '' upSet a.pos := mem_image_of_mem _ hz.1
  have hwD : dia z ∈ dia '' downSet c.pos := mem_image_of_mem _ hz.2
  obtain ⟨H, -, hup⟩ := exists_low hc 0 0
  set q : ℂ := ⟨0, H + 1⟩ with hq
  have hqc : q ∈ upSet c.pos := hup q ⟨le_rfl, le_rfl⟩ (by simp [hq])
  have hqa : dia q ∈ dia '' upSet a.pos :=
    mem_image_of_mem _ (Above.up_subset ha hc (htw.2.2) hqc)
  have hpath : IsPathConnected (dia '' upSet a.pos) :=
    (oUa.isConnected_iff_isPathConnected).1 ⟨⟨_, hwU⟩, pUa⟩
  obtain ⟨ρp, hρp⟩ := hpath.joinedIn _ hwU _ hqa
  set g : ℝ → ℂ := ⇑ρp.extend with hg
  have hgc : Continuous g := ρp.continuous_extend
  have hgU : ∀ t, g t ∈ dia '' upSet a.pos := fun t => hρp _
  have hg0 : g 0 = dia z := ρp.extend_zero
  have hg1 : g 1 = dia q := ρp.extend_one
  have notC : ∀ w ∈ dia '' downSet c.pos, w ∉ phi c.pos '' Icc 0 1 := by
    rintro w hw ⟨u, hu, rfl⟩
    exact phi_notMem_side (disjoint_left.2 fun x hx h => notMem_of_mem_down hc h hx) hu hw
  have side : ∀ S : Set ℝ, IsPreconnected S → 0 ∈ S →
      (∀ t ∈ S, g t ∉ phi c.pos '' Icc 0 1) → ∀ t ∈ S, g t ∈ dia '' downSet c.pos := by
    intro S hS h0 hoff t ht
    have hsub : g '' S ⊆ dia '' downSet c.pos ∪ dia '' upSet c.pos := by
      rintro w ⟨s, hs', rfl⟩
      rcases side_cover hc (image_dia_subset _ (hgU s)) with h | h | h
      exacts [Or.inr h, Or.inl h, absurd h (hoff s hs')]
    exact (hS.image _ hgc.continuousOn).subset_left_of_subset_union oDc oUc dC.symm hsub
      ⟨_, mem_image_of_mem g h0, hg0 ▸ hwD⟩ (mem_image_of_mem _ ht)
  set T : Set ℝ := Icc 0 1 ∩ g ⁻¹' (phi c.pos '' Icc 0 1) with hT
  have hTc : IsCompact T :=
    isCompact_Icc.inter_right ((arc_isCompact hc).isClosed.preimage hgc)
  have hTne : T.Nonempty := by
    by_contra hne
    have h1 := side (Icc 0 1) isPreconnected_Icc ⟨le_rfl, zero_le_one⟩
      (fun t ht h => hne ⟨t, ht, h⟩) 1 ⟨zero_le_one, le_rfl⟩
    rw [hg1] at h1
    exact dC.le_bot ⟨mem_image_of_mem _ hqc, h1⟩
  obtain ⟨τ, ⟨hτ01, hτC⟩, hτmin⟩ := hTc.exists_isLeast hTne
  have hτ0 : 0 < τ := lt_of_le_of_ne hτ01.1 fun h => by
    rw [mem_preimage, ← h, hg0] at hτC
    exact notC _ hwD hτC
  have before : ∀ t ∈ Ico 0 τ, g t ∈ dia '' downSet c.pos := by
    refine side (Ico 0 τ) isPreconnected_Ico ⟨le_rfl, hτ0⟩ fun t ht h => ?_
    exact not_le.2 ht.2 (hτmin ⟨⟨ht.1, ht.2.le.trans hτ01.2⟩, h⟩)
  obtain ⟨r, hr, er⟩ := hτC
  have hr01 : r ∈ Ioo (0 : ℝ) 1 :=
    mem_Ioo_of_diamond c.pos hr (er ▸ image_dia_subset _ (hgU τ))
  have hpa : phi c.pos r ∉ phi a.pos '' Icc 0 1 := by
    rintro ⟨s, hs', h⟩
    have h1 : phi a.pos s ∈ dia '' upSet a.pos := by rw [h, er]; exact hgU τ
    exact phi_notMem_side (disjoint_left.2 fun x hx h => notMem_of_mem_up ha h hx) hs' h1
  have hclosed : IsClosed (phi c.pos ⁻¹' (phi a.pos '' Icc 0 1)) :=
    (arc_isCompact ha).isClosed.preimage (continuous_phi hc)
  have h0a : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1a : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨u₁, ⟨hu1, hu1a⟩, hu1max⟩ :=
    (isCompact_Icc.inter_right hclosed (s := Icc 0 r)).exists_isGreatest
      ⟨0, ⟨le_rfl, hr.1⟩, 0, h0a, by rw [phi_zero, phi_zero]⟩
  obtain ⟨u₂, ⟨hu2, hu2a⟩, hu2min⟩ :=
    (isCompact_Icc.inter_right hclosed (s := Icc r 1)).exists_isLeast
      ⟨1, ⟨hr.2, le_rfl⟩, 1, h1a, by rw [phi_one, phi_one]⟩
  have h1r : u₁ < r := lt_of_le_of_ne hu1.2 fun h => hpa (h ▸ hu1a)
  have h2r : r < u₂ := lt_of_le_of_ne hu2.1 fun h => hpa (h.symm ▸ hu2a)
  obtain ⟨v₁, hv1, ev1⟩ := hu1a
  obtain ⟨v₂, hv2, ev2⟩ := hu2a
  have e : Exc a c u₁ u₂ v₁ v₂ := by
    refine ⟨⟨hu1.1, hu1.2.trans hr.2⟩, ⟨hr.1.trans hu2.1, hu2.2⟩, hv1, hv2,
      h1r.trans h2r, fun m hm h => ?_, ev1, ev2⟩
    rcases le_total m r with hmr | hmr
    · exact not_le.2 hm.1 (hu1max ⟨⟨hu1.1.trans hm.1.le, hmr⟩, h⟩)
    · exact not_le.2 hm.2 (hu2min ⟨⟨hmr, hm.2.le.trans hu2.2⟩, h⟩)
  refine ⟨u₁, u₂, v₁, v₂, e, ?_⟩
  -- the first point of the upper wall is a boundary point of the cell
  obtain ⟨-, hDpre, -, ⟨y0, hy0⟩, -⟩ := cell_props2 e htw
  have hDgap := cell_gap2 e htw
  have hpcl : phi c.pos r ∈ closure (cell a c u₁ u₂ v₁ v₂) := by
    rw [cell_closure2 e htw]
    exact Or.inr (Or.inr ⟨r, ⟨h1r.le, h2r.le⟩, rfl⟩)
  have hconnD : IsConnected (dia '' downSet c.pos) := ⟨⟨_, hwD⟩, pDc⟩
  have hballD : dia '' downSet c.pos ⊆ ball 0 1 := by
    intro w hw
    have h1 : |w.re| + |w.im| < 1 := image_dia_subset _ hw
    exact mem_ball_zero_iff.2 ((Complex.norm_le_abs_re_add_abs_im w).trans_lt h1)
  have hloc := (jordan_domain (jordan_lower hc) oDc hconnD hballD (frontier_lower hc)).2
  obtain ⟨M, hM, S, hS, hUM, hSU⟩ := hloc (phi c.pos r)
    (Or.inl ⟨r, Ioo_subset_Icc_self hr01, rfl⟩) _
    ((arc_isCompact ha).isClosed.isOpen_compl.mem_nhds hpa)
  have hSJ : Disjoint S (loop a c u₁ u₂ v₁ v₂) := by
    refine Disjoint.mono_right (loop_subset_walls e) (Disjoint.union_right ?_ ?_)
    · exact disjoint_left.2 fun w hw => (hSU hw).2
    · exact disjoint_left.2 fun w hw => notC w (hSU hw).1
  obtain ⟨y, hyM, hyD⟩ := mem_closure_iff_nhds.1 hpcl M hM
  have hyS : y ∈ S := hUM ⟨(hDgap hyD).2, hyM⟩
  have hSD := absorb hS hSJ hyS hyD
  have hnear : ∀ᶠ t in 𝓝 τ, g t ∈ M := hgc.continuousAt.eventually_mem (er ▸ hM)
  obtain ⟨t, htM, ht0, htτ⟩ : ∃ t, g t ∈ M ∧ 0 < t ∧ t < τ := by
    have h1 : ∀ᶠ t in 𝓝[<] τ, g t ∈ M ∧ 0 < t ∧ t < τ :=
      (hnear.filter_mono nhdsWithin_le_nhds).and
        (((eventually_gt_nhds hτ0).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin)
    exact h1.exists
  have htD : g t ∈ cell a c u₁ u₂ v₁ v₂ := hSD (hUM ⟨before t ⟨ht0.le, htτ⟩, htM⟩)
  have hpathsub : g '' Icc 0 t ⊆ dia '' upSet a.pos ∩ dia '' downSet c.pos := by
    rintro w ⟨s, hs', rfl⟩
    exact ⟨hgU s, before s ⟨hs'.1, hs'.2.trans_lt htτ⟩⟩
  have hd : Disjoint (g '' Icc 0 t) (loop a c u₁ u₂ v₁ v₂) :=
    (Disjoint.union_right (gap_off2 htw).1 (gap_off2 htw).2).mono hpathsub (loop_subset_walls e)
  exact absorb (isPreconnected_Icc.image _ hgc.continuousOn) hd
    (mem_image_of_mem g ⟨ht0.le, le_rfl⟩) htD ⟨0, ⟨le_rfl, ht0.le⟩, hg0⟩

theorem exc_of_isComp2 (htw : TwoWalls a c) {U : Set ℂ}
    (hU : IsComp (a.gapRegion c) U) :
    ∃ u₁ u₂ v₁ v₂, Exc a c u₁ u₂ v₁ v₂ ∧ U = dia ⁻¹' cell a c u₁ u₂ v₁ v₂ := by
  obtain ⟨z, hz, rfl⟩ := hU
  obtain ⟨u₁, u₂, v₁, v₂, e, h⟩ := exists_exc2 htw hz
  exact ⟨u₁, u₂, v₁, v₂, e, (cell_isComp2 e htw h).symm⟩

theorem exists_cellParam2 (e : Exc a c u₁ u₂ v₁ v₂) (htw : TwoWalls a c) :
    ∃ u v h σ, CellParam a c u₁ u₂ v₁ v₂ u v h σ := by
  have ha := properLine_of_line htw.1
  have hc := properLine_of_line htw.2.1
  obtain ⟨-, -, hda, hua, -, -, ⟨Y1, hY1⟩, ⟨Z1, hZ1⟩⟩ := ha.sides
  obtain ⟨-, -, hdc, huc, -, -, ⟨Y2, hY2⟩, ⟨Z2, hZ2⟩⟩ := hc.sides
  obtain ⟨u, hu1, hu2⟩ : ∃ u, u ∈ downSet a.pos ∧ u ∈ downSet c.pos :=
    ⟨((min Z1 Z2 : ℝ) : ℂ) * I, hZ1 _ (min_le_left _ _), hZ2 _ (min_le_right _ _)⟩
  obtain ⟨v, hv1, hv2⟩ : ∃ v, v ∈ upSet a.pos ∧ v ∈ upSet c.pos :=
    ⟨((max Y1 Y2 : ℝ) : ℂ) * I, hY1 _ (le_max_left _ _), hY2 _ (le_max_right _ _)⟩
  have huv : u ≠ v := fun h => disjoint_left.1 hda hv1 (h ▸ hu1)
  have hoff : ∀ {f : ℝ → ℂ}, upSet f ∪ downSet f = (range f)ᶜ → ∀ z, z ∈ upSet f ∨ z ∈ downSet f →
      z ∉ range f := fun {f} h z hz => by
    have h1 : z ∈ upSet f ∪ downSet f := hz
    rw [h] at h1
    exact h1
  obtain ⟨hDo, hDpre, hDb, hDne, hfr⟩ := cell_props2 e htw
  have hcl := cell_closure2 e htw
  have hDd := cell_diamond e
  have hJ := loop_jordan2 e htw
  have hDg := cell_gap2 e htw
  set D := cell a c u₁ u₂ v₁ v₂ with hD
  set J := loop a c u₁ u₂ v₁ v₂ with hJdef
  set K := D ∪ J with hK
  have hKc : IsCompact K := hcl ▸ hDb.isCompact_closure
  have hKsub : K ⊆ diamond ∪ {-1, 1} := by
    rintro w (hw | hw)
    exacts [Or.inl (hDd hw), (loop_mem_diamond_or e hw).1]
  have hKne : ∀ w ∈ K, w ∈ diamond → diaInv w ≠ u ∧ diaInv w ≠ v := by
    rintro w (hw | hw) hwd
    · obtain ⟨⟨z, hz, rfl⟩, ⟨z', hz', h'⟩⟩ := hDg hw
      cases dia_injective h'
      rw [diaInv_dia]
      exact ⟨fun h => disjoint_left.1 hda hz (h ▸ hu1),
        fun h => disjoint_left.1 hdc (h ▸ hv2) hz'⟩
    · rcases (loop_mem_diamond_or e hw).2 hwd with ⟨z, ⟨s, rfl⟩, rfl⟩ | ⟨z, ⟨s, rfl⟩, rfl⟩
      · rw [diaInv_dia]
        exact ⟨fun h => hoff hua u (Or.inr hu1) ⟨s, h⟩, fun h => hoff hua v (Or.inl hv1) ⟨s, h⟩⟩
      · rw [diaInv_dia]
        exact ⟨fun h => hoff huc u (Or.inr hu2) ⟨s, h⟩, fun h => hoff huc v (Or.inl hv2) ⟨s, h⟩⟩
  have hR0 : ∀ w ∈ K, cellR u v w ≠ 0 := by
    intro w hw
    by_cases hd : w ∈ diamond
    · rw [cellR_of_mem u v hd]
      exact div_ne_zero (sub_ne_zero.2 (hKne w hw hd).1) (sub_ne_zero.2 (hKne w hw hd).2)
    · rw [cellR_of_notMem u v hd]; exact one_ne_zero
  have hRc : ContinuousOn (cellR u v) K :=
    continuousOn_cellR u v hKsub fun w hw hd => (hKne w hw hd).2
  -- the logarithm, through a disk chart of the cell
  have hDball : D ⊆ Metric.ball 0 1 := by
    intro w hw
    have h1 : |w.re| + |w.im| < 1 := hDd hw
    exact mem_ball_zero_iff.2 ((Complex.norm_le_abs_re_add_abs_im w).trans_lt h1)
  obtain ⟨g₁, -, g₁c, g₁i, -, g₁cl⟩ := disk_chart hJ hDo ⟨hDne, hDpre⟩ hDball hfr
  rw [hcl] at g₁cl
  change g₁ '' closedBall 0 1 = K at g₁cl
  have g₁m : MapsTo g₁ (closedBall 0 1) K := fun z hz => g₁cl ▸ mem_image_of_mem _ hz
  obtain ⟨L₀, L₀c, L₀e⟩ := exists_log_closedBall (hRc.comp g₁c g₁m) fun z hz => hR0 _ (g₁m hz)
  set gi := Function.invFunOn g₁ (closedBall 0 1) with hgi
  have gic : ContinuousOn gi K := g₁cl ▸ continuousOn_invFunOn_compact (isCompact_closedBall _ _) g₁c g₁i
  have gim : MapsTo gi K (closedBall 0 1) := fun w hw =>
    Function.invFunOn_mem (g₁cl.symm ▸ hw : w ∈ g₁ '' closedBall 0 1)
  have gie : ∀ w ∈ K, g₁ (gi w) = w := fun w hw =>
    Function.invFunOn_eq (g₁cl.symm ▸ hw : w ∈ g₁ '' closedBall 0 1)
  set L : ℂ → ℂ := fun w => L₀ (gi w) with hL
  have hLc : ContinuousOn L K := L₀c.comp gic gim
  have hLe : ∀ w ∈ K, Complex.exp (L w) = cellR u v w := by
    intro w hw
    have h := L₀e (gi w) (gim hw)
    rw [Function.comp_apply, gie w hw] at h
    exact h
  -- the square root
  obtain ⟨M, hM⟩ : ∃ M, ∀ w ∈ K, ‖Complex.exp (L w / 2)‖ ≤ M :=
    hKc.exists_bound_of_continuousOn (Complex.continuous_exp.comp_continuousOn (hLc.div_const 2))
  have hM0 : 0 ≤ M := by
    obtain ⟨y, hy⟩ := hDne
    exact (norm_nonneg _).trans (hM y (Or.inl hy))
  set r : ℝ := 1 / (M + 1) with hr
  have hr0 : 0 < r := by positivity
  have hrc : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 hr0.ne'
  set S : ℂ → ℂ := fun w => r * Complex.exp (L w / 2) with hS
  have hSc : ContinuousOn S K :=
    continuousOn_const.mul (Complex.continuous_exp.comp_continuousOn (hLc.div_const 2))
  have hSsq : ∀ w ∈ K, cellR u v w = (S w / r) ^ 2 := by
    intro w hw
    rw [hS]
    simp only
    rw [mul_div_cancel_left₀ _ hrc, ← hLe w hw, sq, ← Complex.exp_add, add_halves]
  have hSball : ∀ w ∈ K, S w ∈ Metric.ball (0 : ℂ) 1 := by
    intro w hw
    rw [mem_ball_zero_iff, hS]
    simp only
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le, hr, div_mul_eq_mul_div, one_mul,
      div_lt_one (by positivity)]
    linarith [hM w hw]
  -- the two ends get opposite values
  have hends : (-1 : ℂ) ∈ K → (1 : ℂ) ∈ K → S 1 = -S (-1) := by
    intro hm hp
    have hloop : ∀ w : ℂ, w ∈ K → w ∉ diamond → w ∈ J := fun w hw hd =>
      hw.resolve_left fun h => hd (hDd h)
    have hw1 : v₁ = 0 := by
      rcases hloop _ hm neg_one_notMem_diamond with ⟨s, hs1, es⟩ | ⟨s, hs1, es⟩
      · have : s = 0 := injOn_phi ha ⟨e.v1.1.trans hs1.1, hs1.2.trans e.v2.2⟩ ⟨le_rfl, zero_le_one⟩
          (by rw [es, phi_zero])
        exact le_antisymm (this ▸ hs1.1) e.v1.1
      · have h0 : s = 0 := injOn_phi hc ⟨e.u1.1.trans hs1.1, hs1.2.trans e.u2.2⟩ ⟨le_rfl, zero_le_one⟩
          (by rw [es, phi_zero])
        have hu0 : u₁ = 0 := le_antisymm (h0 ▸ hs1.1) e.u1.1
        exact injOn_phi ha e.v1 ⟨le_rfl, zero_le_one⟩ (by rw [e.e1, hu0, phi_zero, phi_zero])
    have hw2 : v₂ = 1 := by
      rcases hloop _ hp one_notMem_diamond with ⟨s, hs1, es⟩ | ⟨s, hs1, es⟩
      · have : s = 1 := injOn_phi ha ⟨e.v1.1.trans hs1.1, hs1.2.trans e.v2.2⟩ ⟨zero_le_one, le_rfl⟩
          (by rw [es, phi_one])
        exact le_antisymm e.v2.2 (this ▸ hs1.2)
      · have h0 : s = 1 := injOn_phi hc ⟨e.u1.1.trans hs1.1, hs1.2.trans e.u2.2⟩ ⟨zero_le_one, le_rfl⟩
          (by rw [es, phi_one])
        have hu0 : u₂ = 1 := le_antisymm e.u2.2 (h0 ▸ hs1.2)
        exact injOn_phi ha e.v2 ⟨zero_le_one, le_rfl⟩ (by rw [e.e2, hu0, phi_one, phi_one])
    have hA : ∀ s, dia (a.pos s) ∈ K := by
      intro s
      refine Or.inr (Or.inl ⟨logistic s, ?_, phi_logistic _ _⟩)
      rw [hw1, hw2]
      exact Ioo_subset_Icc_self (logistic_mem s)
    obtain ⟨α, αc, αa, αb, αt⟩ := (lineArg_sides ha).2 u hu1
    obtain ⟨β, βc, βa, βb, βt⟩ := (lineArg_sides ha).1 v hv1
    have hLA : Continuous fun s => L (dia (a.pos s)) :=
      hLc.comp_continuous (continuous_dia.comp ha.cont) hA
    set G : ℝ → ℝ := fun s => (L (dia (a.pos s))).im - (α s - β s) with hG
    have hGc : Continuous G := (continuous_im.comp hLA).sub (αc.sub βc)
    have hGn : ∀ s, ∃ n : ℤ, G s = n * (2 * Real.pi) := by
      intro s
      set z := a.pos s with hz
      have h1 : Complex.exp (L (dia z)) = (u - z) / (v - z) := by
        rw [hLe _ (hA s), cellR_dia, ← neg_sub u z, ← neg_sub v z, neg_div_neg_eq]
      have hn1 : (0 : ℝ) < ‖u - z‖ := norm_pos_iff.2 (αa s).1
      have hn2 : (0 : ℝ) < ‖v - z‖ := norm_pos_iff.2 (βa s).1
      have h2 : (u - z) / (v - z) =
          ((‖u - z‖ / ‖v - z‖ : ℝ) : ℂ) * Complex.exp (((α s - β s : ℝ) : ℂ) * I) := by
        conv_lhs => rw [(αa s).2, (βa s).2]
        rw [cis, cis, ← hz, ofReal_div, ofReal_sub, sub_mul, Complex.exp_sub, mul_div_mul_comm]
      have h3 : Real.exp (L (dia z)).re = ‖u - z‖ / ‖v - z‖ := by
        have := congrArg norm (h1.trans h2)
        rwa [Complex.norm_exp, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (div_pos hn1 hn2).le, Complex.norm_exp_ofReal_mul_I, mul_one] at this
      have h4 : Complex.exp (((L (dia z)).im : ℂ) * I) = Complex.exp (((α s - β s : ℝ) : ℂ) * I) := by
        have := h1.trans h2
        rw [← h3, ofReal_exp] at this
        conv_lhs at this => rw [← re_add_im (L (dia z)), Complex.exp_add]
        exact mul_left_cancel₀ (Complex.exp_ne_zero _) this
      obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h4
      refine ⟨n, ?_⟩
      have := congrArg Complex.im hn
      simp [hG, ← hz] at this ⊢
      linarith
    have hre : Tendsto (fun s => (a.pos s).re) atBot atBot := ha.lo
    have hre' : Tendsto (fun s => (a.pos s).re) atTop atTop := ha.hi
    have hcob : ∀ {l : Filter ℝ}, Tendsto (fun s => ‖(a.pos s).re‖) l atTop →
        Tendsto a.pos l (cobounded ℂ) := by
      intro l h
      rw [← tendsto_norm_atTop_iff_cobounded]
      exact tendsto_atTop_mono (fun s => Complex.abs_re_le_norm _) h
    have cb : Tendsto a.pos atBot (cobounded ℂ) :=
      hcob (tendsto_abs_atBot_atTop.comp hre)
    have ct : Tendsto a.pos atTop (cobounded ℂ) :=
      hcob (tendsto_abs_atTop_atTop.comp hre')
    have lim0 : Tendsto (fun s => α s - β s) atBot (𝓝 0) := by
      have h : Tendsto (fun s => (u - a.pos s).arg - (v - a.pos s).arg) atBot (𝓝 0) := by
        refine tendsto_argDiff ?_ ?_ ?_
        · filter_upwards [hre.eventually_lt_atBot u.re] with s hs
          simpa using hs
        · filter_upwards [hre.eventually_lt_atBot v.re] with s hs
          simpa using hs
        · refine (tendsto_ratio_one u v cb).congr fun s => ?_
          rw [← neg_sub u, ← neg_sub v, neg_div_neg_eq]
      refine h.congr' ?_
      filter_upwards [αb, βb] with s h1 h2
      rw [h1, h2]
    have lim1 : Tendsto (fun s => α s - β s) atTop (𝓝 (0 - 2 * Real.pi)) := by
      have h : Tendsto (fun s => (a.pos s - u).arg - (a.pos s - v).arg) atTop (𝓝 0) := by
        refine tendsto_argDiff ?_ ?_ (tendsto_ratio_one u v ct)
        · filter_upwards [hre'.eventually_gt_atTop u.re] with s hs
          simpa using hs
        · filter_upwards [hre'.eventually_gt_atTop v.re] with s hs
          simpa using hs
      refine (h.sub_const (2 * Real.pi)).congr' ?_
      filter_upwards [αt, βt] with s h1 h2
      rw [h1, h2]
      simp only [fullTurn, Int.cast_neg, Int.cast_one, Int.cast_zero]
      ring
    have tend : ∀ {l : Filter ℝ} {t : ℝ} {e : ℂ}, Tendsto logistic l (𝓝 t) → phi a.pos t = e →
        e ∈ K → Tendsto (fun s => (L (dia (a.pos s))).im) l (𝓝 (L e).im) := by
      intro l t e hl he heK
      have h1 : Tendsto (fun s => dia (a.pos s)) l (𝓝[K] e) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall hA⟩
        have h := ((continuous_phi ha).tendsto t).comp hl
        rw [he] at h
        exact h.congr fun s => phi_logistic _ _
      exact (continuous_im.tendsto _).comp ((hLc e heK).tendsto.comp h1)
    have G0 : G 0 = (L (-1)).im := by
      have h := (tend tendsto_logistic_atBot (phi_zero _) hm).sub lim0
      rw [sub_zero] at h
      exact tendsto_nhds_unique (tendsto_const_nhds.congr fun s =>
        const_of_int_fullTurn hGc hGn 0 s) h
    have G1 : G 0 = (L 1).im - (0 - 2 * Real.pi) := by
      have h := (tend tendsto_logistic_atTop (phi_one _) hp).sub lim1
      exact tendsto_nhds_unique (tendsto_const_nhds.congr fun s =>
        const_of_int_fullTurn hGc hGn 0 s) h
    have hre0 : ∀ w : ℂ, w ∈ K → w ∉ diamond → (L w).re = 0 := by
      intro w hw hd
      have h := congrArg norm (hLe w hw)
      rw [cellR_of_notMem u v hd, Complex.norm_exp, norm_one, Real.exp_eq_one_iff] at h
      exact h
    have hL1 : L 1 = L (-1) - 2 * Real.pi * I := by
      apply Complex.ext
      · rw [hre0 1 hp one_notMem_diamond]
        simp [hre0 (-1) hm neg_one_notMem_diamond]
      · simp
        linarith
    rw [hS]
    simp only
    rw [hL1, show (L (-1) - 2 * Real.pi * I) / 2 = L (-1) / 2 - Real.pi * I by ring,
      Complex.exp_sub, Complex.exp_pi_mul_I]
    ring
  have hSi : InjOn S K := by
    intro w hw w' hw' h
    have hR : cellR u v w = cellR u v w' := by rw [hSsq w hw, hSsq w' hw', h]
    have hne1 : ∀ x ∈ K, x ∈ diamond → cellR u v x ≠ 1 := by
      intro x hx hd h1
      rw [cellR_of_mem u v hd, div_eq_one_iff_eq (sub_ne_zero.2 (hKne x hx hd).2)] at h1
      exact huv (by linear_combination -h1)
    by_cases hd : w ∈ diamond <;> by_cases hd' : w' ∈ diamond
    · have h1 := sub_ne_zero.2 (hKne w hw hd).2
      have h2 := sub_ne_zero.2 (hKne w' hw' hd').2
      rw [cellR_of_mem u v hd, cellR_of_mem u v hd', div_eq_div_iff h1 h2] at hR
      have : (u - v) * (diaInv w - diaInv w') = 0 := by linear_combination hR
      have h3 := sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 huv))
      rw [← dia_diaInv hd, ← dia_diaInv hd', h3]
    · exact (hne1 w hw hd (hR.trans (cellR_of_notMem u v hd'))).elim
    · exact (hne1 w' hw' hd' (hR.symm.trans (cellR_of_notMem u v hd))).elim
    · have m : ∀ x ∈ K, x ∉ diamond → x = -1 ∨ x = 1 := fun x hx hxd =>
        (hKsub hx).resolve_left hxd
      have S0 : S (-1) ≠ 0 := mul_ne_zero hrc (Complex.exp_ne_zero _)
      rcases m w hw hd with rfl | rfl <;> rcases m w' hw' hd' with rfl | rfl
      · rfl
      · rw [hends hw hw'] at h
        exact (S0 (by linear_combination h / 2)).elim
      · rw [hends hw' hw] at h
        exact (S0 (by linear_combination -h / 2)).elim
      · rfl
  -- the image of the cell is a Jordan domain
  have hUo : IsOpen (dia ⁻¹' D) := hDo.preimage continuous_dia
  have hUim : dia ⁻¹' D = diaInv '' D := by
    ext z
    constructor
    · exact fun hz => ⟨dia z, hz, diaInv_dia z⟩
    · rintro ⟨w, hw, rfl⟩
      rw [mem_preimage, dia_diaInv (hDd hw)]
      exact hw
  have hUpre : IsPreconnected (dia ⁻¹' D) :=
    hUim ▸ hDpre.image _ (continuousOn_diaInv.mono hDd)
  have hFd : DifferentiableOn ℂ (fun z => S (dia z)) (dia ⁻¹' D) := by
    intro z hz
    have hnd : dia ⁻¹' D ∈ 𝓝 z := hUo.mem_nhds hz
    have h1 : ContinuousAt (fun z => L (dia z)) z := by
      have : ContinuousOn (fun z => L (dia z)) (dia ⁻¹' D) :=
        hLc.comp continuous_dia.continuousOn fun x hx => Or.inl hx
      exact this.continuousAt hnd
    have hzv : z - v ≠ 0 := by
      have h := (hKne (dia z) (Or.inl hz) (dia_mem z)).2
      rw [diaInv_dia] at h
      exact sub_ne_zero.2 h
    have h2 : DifferentiableAt ℂ (fun z => L (dia z)) z := by
      refine IGBlueprint.Lib.N29_5.differentiableAt_of_exp_eq (h := fun z => (z - u) / (z - v)) h1
        ((differentiableAt_id.sub_const u).div (differentiableAt_id.sub_const v) hzv) ?_
      filter_upwards [hnd] with x hx
      rw [hLe _ (Or.inl hx), cellR_dia]
    exact ((h2.div_const 2).cexp.const_mul (r : ℂ)).differentiableWithinAt
  have hWim : (fun z => S (dia z)) '' (dia ⁻¹' D) = S '' D := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact mem_image_of_mem _ hz
    · rintro ⟨w, hw, rfl⟩
      exact ⟨diaInv w, by rw [mem_preimage, dia_diaInv (hDd hw)]; exact hw,
        by simp only [dia_diaInv (hDd hw)]⟩
  set W := S '' D with hW
  have hDK : D ⊆ K := subset_union_left
  have hJK : J ⊆ K := subset_union_right
  have hDJ : Disjoint D J := by
    rw [← hfr]
    exact disjoint_left.2 fun x hx hf => hf.2 (hDo.interior_eq.symm ▸ hx)
  have hWo : IsOpen W := by
    rcases (hFd.analyticOnNhd hUo).is_constant_or_isOpen hUpre with ⟨k, hk⟩ | h
    · exfalso
      obtain ⟨y, hy⟩ := hDne
      have hzU : diaInv y ∈ dia ⁻¹' D := by rw [mem_preimage, dia_diaInv (hDd hy)]; exact hy
      have h1 : ∀ᶠ x in 𝓝[≠] (diaInv y), x ∈ dia ⁻¹' D ∧ x ≠ diaInv y := by
        filter_upwards [nhdsWithin_le_nhds (hUo.mem_nhds hzU), self_mem_nhdsWithin] with x h1 h2
        exact ⟨h1, h2⟩
      obtain ⟨x, hx, hxne⟩ := h1.exists
      have h2 : S (dia x) = S (dia (diaInv y)) := by rw [hk x hx, hk _ hzU]
      exact hxne (dia_injective (hSi (hDK hx) (hDK hzU) h2))
    · rw [← hWim]; exact h _ Subset.rfl hUo
  have hWc : IsConnected W := ⟨hDne.image _, hDpre.image _ (hSc.mono hDK)⟩
  have hWball : W ⊆ Metric.ball 0 1 := by
    rintro _ ⟨w, hw, rfl⟩
    exact hSball w (hDK hw)
  have hWcl : closure W = S '' K := by
    apply Subset.antisymm
    · exact closure_minimal (image_mono hDK) (hKc.image_of_continuousOn hSc).isClosed
    · have h : ContinuousOn S (closure D) := by rw [hcl]; exact hSc
      have := h.image_closure
      rwa [hcl] at this
  have hWfr : frontier W = S '' J := by
    rw [frontier, hWo.interior_eq, hWcl]
    apply Subset.antisymm
    · rintro y ⟨⟨x, hx, rfl⟩, hn⟩
      exact mem_image_of_mem _ (hx.resolve_left fun h => hn (mem_image_of_mem _ h))
    · rintro _ ⟨x, hx, rfl⟩
      refine ⟨mem_image_of_mem _ (hJK hx), ?_⟩
      rintro ⟨x', hx', h⟩
      cases hSi (hDK hx') (hJK hx) h
      exact disjoint_left.1 hDJ hx' hx
  have hSJ : IsJordanCurve (S '' J) := by
    obtain ⟨γ, γc, γi, γim⟩ := hJ
    have γm : MapsTo γ (sphere 0 1) K := fun x hx => hJK (γim ▸ mem_image_of_mem _ hx)
    refine ⟨S ∘ γ, hSc.comp γc γm, fun x hx y hy h => γi hx hy (hSi (γm hx) (γm hy) h), ?_⟩
    rw [image_comp, γim]
  obtain ⟨g, gd, gc, gi', gball, gcl⟩ := disk_chart hSJ hWo hWc hWball hWfr
  rw [hWcl] at gcl
  set Si := Function.invFunOn S K with hSidef
  have Sic : ContinuousOn Si (S '' K) := continuousOn_invFunOn_compact hKc hSc hSi
  have gm : MapsTo g (closedBall 0 1) (S '' K) := fun z hz => gcl ▸ mem_image_of_mem _ hz
  have Sim : ∀ y ∈ S '' K, Si y ∈ K := fun y hy => Function.invFunOn_mem hy
  have Sie : ∀ y ∈ S '' K, S (Si y) = y := fun y hy => Function.invFunOn_eq hy
  set h : ℂ → ℂ := fun z => Si (g z) with hh
  have hhK : ∀ z ∈ closedBall (0 : ℂ) 1, h z ∈ K := fun z hz => Sim _ (gm hz)
  have hhc : ContinuousOn h (closedBall 0 1) := Sic.comp gc gm
  have hhD : h '' Metric.ball 0 1 = D := by
    change (Si ∘ g) '' Metric.ball 0 1 = D
    rw [image_comp, gball, hW]
    exact (hSi.leftInvOn_invFunOn.mono hDK).image_image
  have hsq : ∀ w ∈ closedBall (0 : ℂ) 1, cellR u v (h w) = (g w / r) ^ 2 := by
    intro w hw
    rw [hSsq _ (hhK w hw), show S (h w) = g w from Sie _ (gm hw)]
  refine ⟨u, v, h, fun z => g z / r, hu1, hu2, hv1, hv2, hhc, ?_, hhD, ?_, ?_,
    gc.div_const _, gd.div_const _, ?_, hsq⟩
  · intro x hx y hy hxy
    have h1 := congrArg S hxy
    rw [show S (h x) = g x from Sie _ (gm hx), show S (h y) = g y from Sie _ (gm hy)] at h1
    exact gi' hx hy h1
  · change (Si ∘ g) '' closedBall 0 1 = K
    rw [image_comp, gcl]
    exact hSi.leftInvOn_invFunOn.image_image
  · have hz : ∀ w ∈ Metric.ball (0 : ℂ) 1,
        diaInv (h w) = (v * (g w / r) ^ 2 - u) / ((g w / r) ^ 2 - 1) ∧ (g w / r) ^ 2 - 1 ≠ 0 := by
      intro w hw
      have hwD : h w ∈ D := hhD ▸ mem_image_of_mem _ hw
      have h1 := hsq w (ball_subset_closedBall hw)
      rw [cellR_of_mem u v (hDd hwD)] at h1
      have h2 := sub_ne_zero.2 (hKne _ (Or.inl hwD) (hDd hwD)).2
      rw [div_eq_iff h2] at h1
      have h3 : (g w / r) ^ 2 - 1 ≠ 0 := fun h0 => by
        rw [sub_eq_zero.1 h0, one_mul] at h1
        exact huv (by linear_combination -h1)
      refine ⟨?_, h3⟩
      rw [eq_div_iff h3]
      linear_combination -h1
    have hd : DifferentiableOn ℂ (fun w => (v * (g w / r) ^ 2 - u) / ((g w / r) ^ 2 - 1))
        (Metric.ball 0 1) :=
      (((gd.div_const _).pow 2).const_mul v |>.sub_const u).div
        (((gd.div_const _).pow 2).sub_const 1) fun w hw => (hz w hw).2
    exact hd.congr fun w hw => (hz w hw).1
  · intro x hx y hy hxy
    exact gi' hx hy ((div_left_inj' hrc).1 hxy)

/-- The set off the rays through which the winding numbers are transported. -/
theorem cell_bridge2 (e : Exc a c u₁ u₂ v₁ v₂) (htw : TwoWalls a c) :
    ∃ (S : Set ℂ) (zb : ℂ), IsPreconnected S ∧
      dia ⁻¹' cell a c u₁ u₂ v₁ v₂ ⊆ S ∧ upSet c.pos ⊆ S ∧
      (∀ z ∈ S, z ∈ range a.pos → False) ∧
      (∀ z ∈ S, z ∈ range c.pos → z = zb) ∧
      (∃ r ∈ Ioo u₁ u₂, c.pos (logit r) = zb) := by
  have ha := properLine_of_line htw.1
  have hc := properLine_of_line htw.2.1
  set D := dia ⁻¹' cell a c u₁ u₂ v₁ v₂ with hD
  set r := (u₁ + u₂) / 2 with hr
  have hrI : r ∈ Ioo u₁ u₂ := ⟨by rw [hr]; linarith [e.lt], by rw [hr]; linarith [e.lt]⟩
  have hr01 : r ∈ Ioo (0 : ℝ) 1 := ⟨e.u1.1.trans_lt hrI.1, hrI.2.trans_le e.u2.2⟩
  set zb := c.pos (logit r) with hzb
  have hdz : dia zb = phi c.pos r := (phi_of_mem c.pos hr01).symm
  have hDimg : D = diaInv '' cell a c u₁ u₂ v₁ v₂ := by
    ext z
    constructor
    · exact fun hz => ⟨dia z, hz, diaInv_dia z⟩
    · rintro ⟨w, hw, rfl⟩
      change dia (diaInv w) ∈ cell a c u₁ u₂ v₁ v₂
      rwa [dia_diaInv (cell_diamond e hw)]
  have hDpre : IsPreconnected D := by
    rw [hDimg]
    exact (cell_props2 e htw).2.1.image _ (continuousOn_diaInv.mono (cell_diamond e))
  have hzbD : zb ∈ closure D := by
    have h1 : phi c.pos r ∈ closure (cell a c u₁ u₂ v₁ v₂) := by
      rw [cell_closure2 e htw]
      exact Or.inr (Or.inr (mem_image_of_mem _ (Ioo_subset_Icc_self hrI)))
    have hd : phi c.pos r ∈ diamond := hdz ▸ dia_mem zb
    have h2 : ContinuousWithinAt diaInv (cell a c u₁ u₂ v₁ v₂) (phi c.pos r) :=
      ((continuousOn_diaInv.continuousAt (isOpen_diamond.mem_nhds hd))).continuousWithinAt
    have h3 := h2.mem_closure_image h1
    rwa [← hDimg, ← hdz, diaInv_dia] at h3
  have hup := (hc.subset_closure_sides (mem_range_self (logit r))).1
  have hupre : IsPreconnected (upSet c.pos) := hc.sides.2.2.2.2.1
  have S1 : IsPreconnected (D ∪ {zb}) :=
    hDpre.subset_closure subset_union_left
      (union_subset subset_closure (singleton_subset_iff.2 hzbD))
  have S2 : IsPreconnected (upSet c.pos ∪ {zb}) :=
    hupre.subset_closure subset_union_left
      (union_subset subset_closure (singleton_subset_iff.2 hup))
  have hDsub : ∀ z ∈ D, z ∈ upSet a.pos ∧ z ∈ downSet c.pos := by
    intro z hz
    obtain ⟨⟨p, hp, ep⟩, q, hq, eq⟩ := cell_gap2 e htw hz
    exact ⟨dia_injective ep ▸ hp, dia_injective eq ▸ hq⟩
  have hupa : upSet c.pos ⊆ upSet a.pos := Above.up_subset ha hc (htw.2.2)
  have hzba : zb ∉ range a.pos := by
    rintro ⟨s, es⟩
    refine e.miss r hrI ⟨logistic s, Ioo_subset_Icc_self (logistic_mem s), ?_⟩
    rw [phi_logistic, es, hdz]
  refine ⟨(D ∪ {zb}) ∪ (upSet c.pos ∪ {zb}), zb,
    S1.union zb (Or.inr rfl) (Or.inr rfl) S2, fun z hz => Or.inl (Or.inl hz),
    fun z hz => Or.inr (Or.inl hz), fun z hz hza => ?_, fun z hz hzc => ?_, r, hrI, rfl⟩
  · rcases hz with (hz | hz) | (hz | hz)
    · exact notMem_of_mem_up ha (hDsub z hz).1 hza
    · exact hzba (hz ▸ hza)
    · exact notMem_of_mem_up ha (hupa hz) hza
    · exact hzba (hz ▸ hza)
  · rcases hz with (hz | hz) | (hz | hz)
    · exact (notMem_of_mem_down hc (hDsub z hz).2 hzc).elim
    · exact hz
    · exact (notMem_of_mem_up hc hz hzc).elim
    · exact hz

/-- The balance at the left pin. -/
theorem cell_left2 (e : Exc a c u₁ u₂ v₁ v₂) (htw : TwoWalls a c)
    {w : ℂ} (hw : w ∈ dia ⁻¹' cell a c u₁ u₂ v₁ v₂ ∨ w ∈ upSet c.pos) {s r : ℝ}
    (hr : ∃ u ∈ Ioo (0 : ℝ) 1, u = u₁ ∧ logit u = r) (hpin : a.pos s = c.pos r)
    {βa βc : ℝ → ℝ} {ja jc : ℤ} (A : FullArg a.pos w ja βa) (C : FullArg c.pos w jc βc) :
    βa s = βc r := by
  have ha := properLine_of_line htw.1
  have hc := properLine_of_line htw.2.1
  obtain ⟨S, zb, hS, hDS, hupS, hSa, hSc, q, hq, hqz⟩ := cell_bridge2 e htw
  obtain ⟨u, hu, hu1, hur⟩ := hr
  have hq01 : q ∈ Ioo (0 : ℝ) 1 := ⟨e.u1.1.trans_lt hq.1, hq.2.trans_le e.u2.2⟩
  have hrq : r < logit q := hur ▸ logit_between hu hq01 (hu1 ▸ hq.1)
  have hoff : S ⊆ (a.pos '' Iic s ∪ c.pos '' Iic r)ᶜ := by
    rintro z hz (⟨t, -, rfl⟩ | ⟨t, ht, rfl⟩)
    · exact hSa _ hz (mem_range_self t)
    · have h1 := hSc _ hz (mem_range_self t)
      rw [← hqz] at h1
      exact (hc.inj h1 ▸ (mem_Iic.1 ht)).not_gt hrq
  obtain ⟨Ma, hMa⟩ := bddAbove_re_Iic ha s
  obtain ⟨Mc, hMc⟩ := bddAbove_re_Iic hc r
  set R := max Ma Mc + 1 with hR
  obtain ⟨Y, hY⟩ := (far_mem_upSet hc R).exists
  set z0 : ℂ := (R : ℂ) + (Y : ℂ) * I with hz0
  have hz0re : z0.re = R := by simp [hz0]
  have far : Bal a.pos c.pos (Iic s) (Iic r) s r atBot 1 0 z0 := by
    refine bal_of_re_pos ha.cont hc.cont hpin one_ne_zero ?_ (Iic_mem_atBot s) (Iic_mem_atBot r)
      (fun t ht => ?_) (fun t ht => ?_)
    · rw [inv_one]
      simpa using argOf_arg (one_ne_zero (α := ℂ))
    · rw [one_mul, sub_re, hz0re]
      linarith [hMa t ht, le_max_left Ma Mc]
    · rw [one_mul, sub_re, hz0re]
      linarith [hMc t ht, le_max_right Ma Mc]
  have hwS : w ∈ S := hw.elim (fun h => hDS h) (fun h => hupS h)
  obtain ⟨γa, γc, A', C', na, nc, eq⟩ := bal_connected ha hc isClosed_Iic isClosed_Iic
    self_mem_Iic self_mem_Iic hpin (Iic_mem_atBot s) (Iic_mem_atBot r) (tendsto_re_left ha)
    (tendsto_re_left hc) hS hoff (hupS hY) hwS far
  obtain ⟨A1, A2⟩ := A.left (Iic s)
  obtain ⟨C1, C2⟩ := C.left (Iic r)
  rw [← normed_unique isPreconnected_Iic (Iic_mem_atBot s) A' A1 na A2 s self_mem_Iic,
    ← normed_unique isPreconnected_Iic (Iic_mem_atBot r) C' C1 nc C2 r self_mem_Iic]
  exact eq

/-- The balance at the right pin. -/
theorem cell_right2 (e : Exc a c u₁ u₂ v₁ v₂) (htw : TwoWalls a c)
    {w : ℂ} (hw : w ∈ dia ⁻¹' cell a c u₁ u₂ v₁ v₂ ∨ w ∈ upSet c.pos) {s r : ℝ}
    (hr : ∃ u ∈ Ioo (0 : ℝ) 1, u = u₂ ∧ logit u = r) (hpin : a.pos s = c.pos r)
    {βa βc : ℝ → ℝ} {ja jc : ℤ} (A : FullArg a.pos w ja βa) (C : FullArg c.pos w jc βc) :
    βa s + (-ja : ℤ) * fullTurn = βc r + (-jc : ℤ) * fullTurn := by
  have ha := properLine_of_line htw.1
  have hc := properLine_of_line htw.2.1
  obtain ⟨S, zb, hS, hDS, hupS, hSa, hSc, q, hq, hqz⟩ := cell_bridge2 e htw
  obtain ⟨u, hu, hu2, hur⟩ := hr
  have hq01 : q ∈ Ioo (0 : ℝ) 1 := ⟨e.u1.1.trans_lt hq.1, hq.2.trans_le e.u2.2⟩
  have hqr : logit q < r := hur ▸ logit_between hq01 hu (hu2 ▸ hq.2)
  have hoff : S ⊆ (a.pos '' Ici s ∪ c.pos '' Ici r)ᶜ := by
    rintro z hz (⟨t, -, rfl⟩ | ⟨t, ht, rfl⟩)
    · exact hSa _ hz (mem_range_self t)
    · have h1 := hSc _ hz (mem_range_self t)
      rw [← hqz] at h1
      exact (hc.inj h1 ▸ (mem_Ici.1 ht)).not_gt hqr
  obtain ⟨Ma, hMa⟩ := bddBelow_re_Ici ha s
  obtain ⟨Mc, hMc⟩ := bddBelow_re_Ici hc r
  set R := min Ma Mc - 1 with hR
  obtain ⟨Y, hY⟩ := (far_mem_upSet hc R).exists
  set z0 : ℂ := (R : ℂ) + (Y : ℂ) * I with hz0
  have hz0re : z0.re = R := by simp [hz0]
  have far : Bal a.pos c.pos (Ici s) (Ici r) s r atTop (-1) π z0 := by
    refine bal_of_re_pos ha.cont hc.cont hpin (neg_ne_zero.2 one_ne_zero) ?_ (Ici_mem_atTop s)
      (Ici_mem_atTop r) (fun t ht => ?_) (fun t ht => ?_)
    · have h := argOf_arg (show (-1 : ℂ) ≠ 0 by norm_num)
      rw [Complex.arg_neg_one] at h
      rwa [inv_neg_one]
    · rw [neg_one_mul, neg_sub, sub_re, hz0re]
      linarith [hMa t ht, min_le_left Ma Mc]
    · rw [neg_one_mul, neg_sub, sub_re, hz0re]
      linarith [hMc t ht, min_le_right Ma Mc]
  have hwS : w ∈ S := hw.elim (fun h => hDS h) (fun h => hupS h)
  obtain ⟨γa, γc, A', C', na, nc, eq⟩ := bal_connected ha hc isClosed_Ici isClosed_Ici
    self_mem_Ici self_mem_Ici hpin (Ici_mem_atTop s) (Ici_mem_atTop r) (tendsto_re_right ha)
    (tendsto_re_right hc) hS hoff (hupS hY) hwS far
  obtain ⟨A1, A2⟩ := A.right (Ici s)
  obtain ⟨C1, C2⟩ := C.right (Ici r)
  rw [← normed_unique isPreconnected_Ici (Ici_mem_atTop s) A' A1 na A2 s self_mem_Ici,
    ← normed_unique isPreconnected_Ici (Ici_mem_atTop r) C' C1 nc C2 r self_mem_Ici]
  exact eq

/-- The argument of the pin ratio turns once along `a` forwards and `c` backwards. -/
theorem cell_winding2 (e : Exc a c u₁ u₂ v₁ v₂) (htw : TwoWalls a c)
    {w v : ℂ} (hw : w ∈ dia ⁻¹' cell a c u₁ u₂ v₁ v₂) (hva : v ∈ upSet a.pos)
    (hvc : v ∈ upSet c.pos) :
    ∃ βA βC : ℝ → ℝ, ContinuousOn βA (Icc 0 1) ∧ ContinuousOn βC (Icc 0 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ArgOf (βA t) (cellR w v (phi a.pos t))) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ArgOf (βC t) (cellR w v (phi c.pos t))) ∧
      (βA v₂ - βA v₁) - (βC u₂ - βC u₁) = fullTurn := by
  have ha := properLine_of_line htw.1
  have hc := properLine_of_line htw.2.1
  have hwa : w ∈ upSet a.pos ∧ w ∈ downSet c.pos := by
    obtain ⟨⟨p, hp, ep⟩, q, hq, eq⟩ := cell_gap2 e htw hw
    exact ⟨dia_injective ep ▸ hp, dia_injective eq ▸ hq⟩
  obtain ⟨βaw, Aw⟩ := exists_fullArg ((lineArg_sides ha).1 w hwa.1)
  obtain ⟨βcw, Cw⟩ := exists_fullArg ((lineArg_sides hc).2 w hwa.2)
  obtain ⟨βav, Av⟩ := exists_fullArg ((lineArg_sides ha).1 v hva)
  obtain ⟨βcv, Cv⟩ := exists_fullArg ((lineArg_sides hc).1 v hvc)
  obtain ⟨βA, cA, hA, a0, a1, am⟩ := exists_ratioArg ha Aw Av
  obtain ⟨βC, cC, hC, c0, c1, cm⟩ := exists_ratioArg hc Cw Cv
  refine ⟨βA, βC, cA, cC, hA, hC, ?_⟩
  have hvlt := vlt2 e htw
  have pin : ∀ (p q : ℝ), p ∈ Ioo (0 : ℝ) 1 → q ∈ Ioo (0 : ℝ) 1 → phi a.pos p = phi c.pos q →
      a.pos (logit p) = c.pos (logit q) := by
    intro p q hp hq h
    rw [phi_of_mem a.pos hp, phi_of_mem c.pos hq] at h
    exact dia_injective h
  have hne : (-1 : ℂ) ≠ 1 := by norm_num
  have ends : ∀ p q : ℝ, p ∈ Icc (0 : ℝ) 1 → q ∈ Icc (0 : ℝ) 1 → phi a.pos p = phi c.pos q →
      (p = 0 ↔ q = 0) ∧ (p = 1 ↔ q = 1) := by
    intro p q hp hq h
    have val : ∀ (f : ℝ → ℂ) (t : ℝ), t ∈ Icc (0 : ℝ) 1 →
        (phi f t = -1 ↔ t = 0) ∧ (phi f t = 1 ↔ t = 1) := by
      intro f t ht
      rcases phi_cases f ht with ⟨rfl, p⟩ | ⟨rfl, p⟩ | ⟨hm, p⟩ <;> rw [p]
      · exact ⟨⟨fun _ => rfl, fun _ => rfl⟩,
          ⟨fun h => (hne h).elim, fun h => (zero_ne_one h).elim⟩⟩
      · exact ⟨⟨fun h => (hne h.symm).elim, fun h => (one_ne_zero h).elim⟩,
          ⟨fun _ => rfl, fun _ => rfl⟩⟩
      · refine ⟨⟨fun h => ?_, fun h => (hm.1.ne' h).elim⟩,
          ⟨fun h => ?_, fun h => (hm.2.ne h).elim⟩⟩
        · exact (neg_one_notMem_diamond (h ▸ dia_mem _)).elim
        · exact (one_notMem_diamond (h ▸ dia_mem _)).elim
    constructor
    · rw [← (val a.pos p hp).1, ← (val c.pos q hq).1, h]
    · rw [← (val a.pos p hp).2, ← (val c.pos q hq).2, h]
  have left : βA v₁ = βC u₁ := by
    obtain ⟨z0, -⟩ := ends v₁ u₁ e.v1 e.u1 e.e1
    rcases e.v1.1.eq_or_lt with h | h
    · rw [← h, z0.1 h.symm, a0, c0]
    have hv1 : v₁ ∈ Ioo (0 : ℝ) 1 := ⟨h, hvlt.trans_le e.v2.2⟩
    have hu1 : u₁ ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_ne e.u1.1 fun h' => h.ne' (z0.2 h'.symm), e.lt.trans_le e.u2.2⟩
    have hp := pin _ _ hv1 hu1 e.e1
    have h1 := cell_left2 e htw (Or.inl hw) ⟨u₁, hu1, rfl, rfl⟩ hp Aw Cw
    have h2 := cell_left2 e htw (Or.inr hvc) ⟨u₁, hu1, rfl, rfl⟩ hp Av Cv
    rw [am _ hv1, cm _ hu1, h1, h2]
  have right : βA v₂ = βC u₂ + fullTurn := by
    obtain ⟨-, z1⟩ := ends v₂ u₂ e.v2 e.u2 e.e2
    rcases e.v2.2.eq_or_lt with h | h
    · rw [h, z1.1 h, a1, c1]
      push_cast
      ring
    have hv2 : v₂ ∈ Ioo (0 : ℝ) 1 := ⟨e.v1.1.trans_lt hvlt, h⟩
    have hu2 : u₂ ∈ Ioo (0 : ℝ) 1 :=
      ⟨e.u1.1.trans_lt e.lt, lt_of_le_of_ne e.u2.2 fun h' => h.ne (z1.2 h')⟩
    have hp := pin _ _ hv2 hu2 e.e2
    have h1 := cell_right2 e htw (Or.inl hw) ⟨u₂, hu2, rfl, rfl⟩ hp Aw Cw
    have h2 := cell_right2 e htw (Or.inr hvc) ⟨u₂, hu2, rfl, rfl⟩ hp Av Cv
    push_cast at h1 h2
    rw [am _ hv2, cm _ hu2]
    linarith
  rw [left, right]
  ring

/-- The counterclockwise arc from the left pin to the right pin is carried into the wall `a`. -/
theorem cell_orient2 (e : Exc a c u₁ u₂ v₁ v₂) (htw : TwoWalls a c)
    {u v : ℂ} {h σ : ℂ → ℂ} (P : CellParam a c u₁ u₂ v₁ v₂ u v h σ) {θp θq : ℝ}
    (hpq : θp < θq) (hq : θq < θp + 2 * π) (hx : h (cis θp) = phi a.pos v₁)
    (hy : h (cis θq) = phi a.pos v₂) :
    ∀ θ ∈ Ioo θp θq, h (cis θ) ∈ phi a.pos '' Ioo v₁ v₂ := by
  have ha := properLine_of_line htw.1
  have hc := properLine_of_line htw.2.1
  have hvlt := vlt2 e htw
  have I01a : Icc v₁ v₂ ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc e.v1.1 e.v2.2
  have I01c : Icc u₁ u₂ ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc e.u1.1 e.u2.2
  set x := phi a.pos v₁ with hxd
  set y := phi a.pos v₂ with hyd
  set ΩA := phi a.pos '' Ioo v₁ v₂ with hΩA
  set ΩC := phi c.pos '' Ioo u₁ u₂ with hΩC
  have hcis : ∀ θ : ℝ, cis θ ∈ closedBall (0 : ℂ) 1 ∧ cis θ ∉ Metric.ball (0 : ℂ) 1 := by
    intro θ
    have : ‖cis θ‖ = 1 := by unfold cis; exact Complex.norm_exp_ofReal_mul_I θ
    rw [mem_closedBall_zero_iff, mem_ball_zero_iff, this]
    exact ⟨le_rfl, lt_irrefl _⟩
  have hcisc : Continuous cis := by unfold cis; fun_prop
  have hcont : Continuous fun θ => h (cis θ) :=
    P.cont.comp_continuous hcisc fun θ => (hcis θ).1
  have cisinj : ∀ s t : ℝ, |s - t| < 2 * π → cis s = cis t → s = t := by
    intro s t hst hcs
    unfold cis at hcs
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 hcs
    have h1 := congrArg Complex.im hk
    simp at h1
    have h2 : |(k : ℝ)| * (2 * π) < 1 * (2 * π) := by
      rw [one_mul, ← abs_of_pos Real.two_pi_pos, ← abs_mul, abs_of_pos Real.two_pi_pos]
      rwa [show (k : ℝ) * (2 * π) = s - t by linarith]
    have h3 : |k| < 1 := by
      exact_mod_cast lt_of_mul_lt_mul_right h2 Real.two_pi_pos.le
    have h4 : k = 0 := Int.abs_lt_one_iff.1 h3
    rw [h4] at h1
    simpa using h1
  have heq : ∀ s t : ℝ, |s - t| < 2 * π → h (cis s) = h (cis t) → s = t := fun s t hst hh =>
    cisinj s t hst (P.inj (hcis s).1 (hcis t).1 hh)
  have honloop : ∀ θ : ℝ, h (cis θ) ∈ loop a c u₁ u₂ v₁ v₂ := by
    intro θ
    have h1 : h (cis θ) ∈ h '' closedBall 0 1 := mem_image_of_mem _ (hcis θ).1
    rw [P.image_closed] at h1
    refine h1.resolve_left fun h2 => ?_
    rw [← P.image_open] at h2
    obtain ⟨z, hz, ez⟩ := h2
    have := P.inj (ball_subset_closedBall hz) (hcis θ).1 ez
    exact (hcis θ).2 (this ▸ hz)
  have split : ∀ z ∈ loop a c u₁ u₂ v₁ v₂, z ≠ x → z ≠ y → z ∈ ΩA ∨ z ∈ ΩC := by
    rintro z (⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩) hzx hzy
    · exact Or.inl ⟨r, ⟨lt_of_le_of_ne hr.1 fun h => hzx (by rw [hxd, h]),
        lt_of_le_of_ne hr.2 fun h => hzy (by rw [hyd, h])⟩, rfl⟩
    · exact Or.inr ⟨r, ⟨lt_of_le_of_ne hr.1 fun h => hzx (by rw [hxd, e.e1, h]),
        lt_of_le_of_ne hr.2 fun h => hzy (by rw [hyd, e.e2, h])⟩, rfl⟩
  -- the two open arcs are separated
  have clA : closure ΩA ⊆ phi a.pos '' Icc v₁ v₂ :=
    closure_minimal (image_mono Ioo_subset_Icc_self)
      (isCompact_Icc.image_of_continuousOn (continuous_phi ha).continuousOn).isClosed
  have clC : closure ΩC ⊆ phi c.pos '' Icc u₁ u₂ :=
    closure_minimal (image_mono Ioo_subset_Icc_self)
      (isCompact_Icc.image_of_continuousOn (continuous_phi hc).continuousOn).isClosed
  have sepA : ∀ z ∈ ΩA, z ∉ closure ΩC := by
    rintro z ⟨r, hr, rfl⟩ h
    exact mid_a2 e htw hr (image_mono I01c (clC h))
  have sepC : ∀ z ∈ ΩC, z ∉ closure ΩA := by
    rintro z ⟨r, hr, rfl⟩ h
    obtain ⟨s, hs', es⟩ := clA h
    exact e.miss r hr ⟨s, I01a hs', es⟩
  have dich : ∀ K : Set ℂ, IsPreconnected K → K ⊆ ΩA ∪ ΩC → K ⊆ ΩA ∨ K ⊆ ΩC := by
    intro K hK hsub
    by_cases h1 : K ⊆ ΩA
    · exact Or.inl h1
    by_cases h2 : K ⊆ ΩC
    · exact Or.inr h2
    exfalso
    obtain ⟨z, hz, hzn⟩ := not_subset.1 h1
    obtain ⟨z', hz', hzn'⟩ := not_subset.1 h2
    obtain ⟨p, hpK, hpU, hpV⟩ := hK (closure ΩC)ᶜ (closure ΩA)ᶜ isClosed_closure.isOpen_compl
      isClosed_closure.isOpen_compl
      (fun p hp => (hsub hp).imp (sepA p) (sepC p))
      ⟨z', hz', sepA z' ((hsub hz').resolve_right hzn')⟩
      ⟨z, hz, sepC z ((hsub hz).resolve_left hzn)⟩
    rcases hsub hpK with h | h
    · exact hpV (subset_closure h)
    · exact hpU (subset_closure h)
  set F : ℝ → ℂ := fun θ => h (cis θ) with hF
  have hFp : F θp = x := hx
  have hFq : F θq = y := hy
  have hFp' : F (θp + 2 * π) = x := by
    show h (cis (θp + 2 * π)) = x
    rw [cis_two_pi_add]; exact hx
  have hFne : ∀ s t : ℝ, |s - t| < 2 * π → s ≠ t → F s ≠ F t := fun s t hst hne hh =>
    hne (heq s t hst hh)
  have K1sub : F '' Ioo θp θq ⊆ ΩA ∪ ΩC := by
    rintro _ ⟨θ, hθ, rfl⟩
    refine split _ (honloop θ) (hFp ▸ ?_) (hFq ▸ ?_)
    · refine hFne _ _ (abs_lt.2 ⟨?_, ?_⟩) hθ.1.ne'
      · linarith [hθ.1, Real.two_pi_pos]
      · linarith [hθ.2]
    · refine hFne _ _ (abs_lt.2 ⟨?_, ?_⟩) hθ.2.ne
      · linarith [hθ.1]
      · linarith [hθ.2, Real.two_pi_pos]
  have K2sub : F '' Ioo θq (θp + 2 * π) ⊆ ΩA ∪ ΩC := by
    rintro _ ⟨θ, hθ, rfl⟩
    refine split _ (honloop θ) (hFp' ▸ ?_) (hFq ▸ ?_)
    · refine hFne _ _ (abs_lt.2 ⟨?_, ?_⟩) hθ.2.ne
      · linarith [hθ.1]
      · linarith [hθ.2, Real.two_pi_pos]
    · refine hFne _ _ (abs_lt.2 ⟨?_, ?_⟩) hθ.1.ne'
      · linarith [hθ.1, Real.two_pi_pos]
      · linarith [hθ.2]
  have K1pre : IsPreconnected (F '' Ioo θp θq) := isPreconnected_Ioo.image _ hcont.continuousOn
  have K2pre : IsPreconnected (F '' Ioo θq (θp + 2 * π)) :=
    isPreconnected_Ioo.image _ hcont.continuousOn
  intro θ hθ
  have hmem : F θ ∈ F '' Ioo θp θq := mem_image_of_mem _ hθ
  rcases dich _ K1pre K1sub with H | H1
  · exact H hmem
  exfalso
  have H2 : F '' Ioo θq (θp + 2 * π) ⊆ ΩA := by
    set r := (v₁ + v₂) / 2 with hr
    have hrI : r ∈ Ioo v₁ v₂ := ⟨by rw [hr]; linarith, by rw [hr]; linarith⟩
    have hrA : phi a.pos r ∈ ΩA := mem_image_of_mem _ hrI
    have hr01 : r ∈ Icc (0 : ℝ) 1 := I01a (Ioo_subset_Icc_self hrI)
    have hrloop : phi a.pos r ∈ loop a c u₁ u₂ v₁ v₂ :=
      Or.inl (mem_image_of_mem _ (Ioo_subset_Icc_self hrI))
    have hrim : phi a.pos r ∈ h '' closedBall 0 1 := by
      rw [P.image_closed]; exact Or.inr hrloop
    obtain ⟨ζ, hζ, eζ⟩ := hrim
    have hζ1 : ‖ζ‖ = 1 := by
      refine le_antisymm (mem_closedBall_zero_iff.1 hζ) (not_lt.1 fun hlt => ?_)
      have h1 : phi a.pos r ∈ cell a c u₁ u₂ v₁ v₂ := by
        rw [← P.image_open]
        exact ⟨ζ, mem_ball_zero_iff.2 hlt, eζ⟩
      obtain ⟨hopen, -, -, -, hfr⟩ := cell_props2 e htw
      rw [← hfr, hopen.frontier_eq] at hrloop
      exact hrloop.2 h1
    have hcarg : cis ζ.arg = ζ := by
      have := Complex.norm_mul_exp_arg_mul_I ζ
      rwa [hζ1, Complex.ofReal_one, one_mul] at this
    set t := toIcoMod Real.two_pi_pos θp ζ.arg with ht
    have htI : t ∈ Ico θp (θp + 2 * π) := toIcoMod_mem_Ico _ _ _
    have hct : cis t = ζ := by
      rw [← hcarg, ht, toIcoMod]
      unfold cis
      rw [show ((ζ.arg - toIcoDiv Real.two_pi_pos θp ζ.arg • (2 * π) : ℝ) : ℂ) * I =
          (ζ.arg : ℂ) * I - (toIcoDiv Real.two_pi_pos θp ζ.arg : ℂ) * (2 * π * I) by
        push_cast [zsmul_eq_mul]; ring, Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I, div_one]
    have hFt : F t = phi a.pos r := by
      show h (cis t) = _
      rw [hct]; exact eζ
    have htp : t ≠ θp := fun h' => by
      rw [h', hFp, hxd] at hFt
      exact hrI.1.ne (injOn_phi ha e.v1 hr01 hFt)
    have htq : t ≠ θq := fun h' => by
      rw [h', hFq, hyd] at hFt
      exact hrI.2.ne' (injOn_phi ha e.v2 hr01 hFt)
    have ht2 : t ∈ Ioo θq (θp + 2 * π) := by
      refine ⟨lt_of_le_of_ne (not_lt.1 fun hlt => ?_) htq.symm, htI.2⟩
      have : F t ∈ ΩC := H1 (mem_image_of_mem _ ⟨lt_of_le_of_ne htI.1 htp.symm, hlt⟩)
      rw [hFt] at this
      exact sepA _ hrA (subset_closure this)
    rcases dich _ K2pre K2sub with H | H
    · exact H
    · have : F t ∈ ΩC := H (mem_image_of_mem _ ht2)
      rw [hFt] at this
      exact (sepA _ hrA (subset_closure this)).elim
  -- the wrong orientation contradicts the winding number
  set w : ℂ := diaInv (h 0) with hwd
  have h0ball : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have h0cl : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall h0ball
  have h0cell : h 0 ∈ cell a c u₁ u₂ v₁ v₂ := by
    rw [← P.image_open]; exact mem_image_of_mem _ h0ball
  have h0d : h 0 ∈ diamond := cell_diamond e h0cell
  have hdw : dia w = h 0 := dia_diaInv h0d
  have hwD : w ∈ dia ⁻¹' cell a c u₁ u₂ v₁ v₂ := by
    show dia w ∈ cell a c u₁ u₂ v₁ v₂
    rw [hdw]; exact h0cell
  have hwa : w ∈ upSet a.pos ∧ w ∈ downSet c.pos := by
    obtain ⟨⟨p, hp, ep⟩, q, hq', eq⟩ := cell_gap2 e htw hwD
    exact ⟨dia_injective ep ▸ hp, dia_injective eq ▸ hq'⟩
  obtain ⟨βA, βC, cA, cC, hA, hC, hturn⟩ := cell_winding2 e htw hwD P.va P.vc
  have huv : u ≠ v := fun h' =>
    disjoint_left.1 (disjoint_up_down ha) P.va (h' ▸ P.ua)
  have hwv : w ≠ v := fun h' =>
    disjoint_left.1 (disjoint_up_down hc) P.vc (h' ▸ hwa.2)
  have hwu : w ≠ u := fun h' =>
    disjoint_left.1 (disjoint_up_down ha) hwa.1 (h' ▸ P.ua)
  set K : ℂ := (u - v) / (w - v) with hKd
  have hK0 : K ≠ 0 := div_ne_zero (sub_ne_zero.2 huv) (sub_ne_zero.2 hwv)
  have himg : ∀ z ∈ closedBall (0 : ℂ) 1,
      h z ∈ cell a c u₁ u₂ v₁ v₂ ∨ h z ∈ loop a c u₁ u₂ v₁ v₂ := by
    intro z hz
    have : h z ∈ h '' closedBall 0 1 := mem_image_of_mem _ hz
    rwa [P.image_closed] at this
  have hne_v : ∀ z ∈ closedBall (0 : ℂ) 1, h z ∈ diamond → diaInv (h z) ≠ v := by
    intro z hz hd hv
    have hdv : dia v = h z := by rw [← hv]; exact dia_diaInv hd
    rcases himg z hz with h1 | h1
    · obtain ⟨-, q, hq', eq⟩ := cell_gap2 e htw h1
      have : v ∈ downSet c.pos := dia_injective (eq.trans hdv.symm) ▸ hq'
      exact disjoint_left.1 (disjoint_up_down hc) P.vc this
    · rcases (loop_mem_diamond_or e h1).2 hd with ⟨q, hq', eq⟩ | ⟨q, hq', eq⟩
      · exact notMem_of_mem_up ha P.va (dia_injective (eq.trans hdv.symm) ▸ hq')
      · exact notMem_of_mem_up hc P.vc (dia_injective (eq.trans hdv.symm) ▸ hq')
  have hR0 : cellR u v (h 0) = (w - u) / (w - v) := cellR_of_mem u v h0d
  have hR : ∀ z ∈ closedBall (0 : ℂ) 1,
      cellR u v (h z) - cellR u v (h 0) = K * cellR w v (h z) := by
    intro z hz
    rw [hR0, hKd]
    have h1 : w - v ≠ 0 := sub_ne_zero.2 hwv
    by_cases hd : h z ∈ diamond
    · have h2 : diaInv (h z) - v ≠ 0 := sub_ne_zero.2 (hne_v z hz hd)
      rw [cellR_of_mem u v hd, cellR_of_mem w v hd]
      field_simp
      ring
    · rw [cellR_of_notMem u v hd, cellR_of_notMem w v hd]
      field_simp
      ring
  have hσ0 : σ 0 ≠ 0 := by
    intro h'
    have h1 := P.sq 0 h0cl
    rw [h', hR0] at h1
    simp [sub_eq_zero, hwu, hwv] at h1
  have hplus : ∀ z ∈ closedBall (0 : ℂ) 1, σ z + σ 0 ≠ 0 := by
    intro z hz h'
    have e1 : σ z = -σ 0 := eq_neg_of_add_eq_zero_left h'
    have h1 := hR z hz
    rw [P.sq z hz, P.sq 0 h0cl, e1, neg_sq, sub_self] at h1
    have h2 : cellR w v (h z) = 0 := (mul_eq_zero.1 h1.symm).resolve_left hK0
    have hd : h z ∈ diamond := by
      by_contra hd
      rw [cellR_of_notMem w v hd] at h2
      exact one_ne_zero h2
    rw [cellR_of_mem w v hd, div_eq_zero_iff, sub_eq_zero, sub_eq_zero] at h2
    have h3 : h z = h 0 := by
      rcases h2 with h2 | h2
      · rw [← hdw, ← h2, dia_diaInv hd]
      · exact (hne_v z hz hd h2).elim
    have h4 := P.inj hz h0cl h3
    rw [h4] at h'
    exact hσ0 (add_self_eq_zero.1 h')
  set m : ℂ → ℂ := fun z => dslope σ 0 z * (σ z + σ 0) with hm
  have hdiff : DifferentiableAt ℂ σ 0 := P.shol.differentiableAt (isOpen_ball.mem_nhds h0ball)
  have hds : ∀ z ∈ closedBall (0 : ℂ) 1, dslope σ 0 z ≠ 0 := by
    intro z hz h'
    by_cases hz0 : z = 0
    · rw [hz0, dslope_same] at h'
      exact QuantumZipper.CA.deriv_ne_zero_of_injOn isOpen_ball P.shol
        (P.sinj.mono ball_subset_closedBall) h0ball h'
    · have h1 := sub_smul_dslope σ 0 z
      rw [h', smul_zero] at h1
      exact hz0 (P.sinj hz h0cl (sub_eq_zero.1 h1.symm))
  have hmc : ContinuousOn m (closedBall 0 1) :=
    ((continuousOn_dslope (closedBall_mem_nhds 0 one_pos)).2 ⟨P.scont, hdiff⟩).mul
      (P.scont.add continuousOn_const)
  obtain ⟨Lg, Lc, Le⟩ := exists_log_closedBall hmc
    (fun z hz => mul_ne_zero (hds z hz) (hplus z hz))
  have hfact : ∀ z ∈ closedBall (0 : ℂ) 1, K * cellR w v (h z) = z * m z := by
    intro z hz
    rw [← hR z hz, P.sq z hz, P.sq 0 h0cl]
    have h1 := sub_smul_dslope σ 0 z
    rw [sub_zero, smul_eq_mul] at h1
    show _ = z * (dslope σ 0 z * (σ z + σ 0))
    rw [← mul_assoc, h1]
    ring
  set γ : ℝ → ℝ := fun θ => θ + (Lg (cis θ)).im - K.arg with hγ
  have γc : Continuous γ :=
    (continuous_id.add (Complex.continuous_im.comp
      (Lc.comp_continuous hcisc fun θ => (hcis θ).1))).sub continuous_const
  have γa : ∀ θ, ArgOf (γ θ) (cellR w v (F θ)) := by
    intro θ
    have hz := (hcis θ).1
    have e1 : cellR w v (F θ) = Complex.exp (θ * I + Lg (cis θ) - Complex.log K) := by
      rw [Complex.exp_sub, Complex.exp_add, Complex.exp_log hK0, Le _ hz, eq_div_iff hK0, mul_comm]
      exact hfact _ hz
    have e2 : γ θ = (θ * I + Lg (cis θ) - Complex.log K).im := by
      simp [hγ, Complex.log_im]
    rw [e1, e2]
    exact argOf_exp _
  have γturn : γ (θp + 2 * π) - γ θp = fullTurn := by
    simp only [hγ, cis_two_pi_add]
    unfold fullTurn
    ring
  -- the other continuous argument, along the two arcs
  have mapC : MapsTo F (Icc θp θq) (phi c.pos '' Icc u₁ u₂) := by
    intro t ht
    rcases ht.1.eq_or_lt with h1 | h1
    · rw [← h1, hFp, hxd, e.e1]; exact mem_image_of_mem _ (left_mem_Icc.2 e.lt.le)
    rcases ht.2.eq_or_lt with h2 | h2
    · rw [h2, hFq, hyd, e.e2]; exact mem_image_of_mem _ (right_mem_Icc.2 e.lt.le)
    exact image_mono Ioo_subset_Icc_self (H1 (mem_image_of_mem _ ⟨h1, h2⟩))
  have mapA : MapsTo F (Icc θq (θp + 2 * π)) (phi a.pos '' Icc v₁ v₂) := by
    intro t ht
    rcases ht.1.eq_or_lt with h1 | h1
    · rw [← h1, hFq, hyd]; exact mem_image_of_mem _ (right_mem_Icc.2 hvlt.le)
    rcases ht.2.eq_or_lt with h2 | h2
    · rw [h2, hFp', hxd]; exact mem_image_of_mem _ (left_mem_Icc.2 hvlt.le)
    exact image_mono Ioo_subset_Icc_self (H2 (mem_image_of_mem _ ⟨h1, h2⟩))
  have injC : InjOn (phi c.pos) (Icc u₁ u₂) := (injOn_phi hc).mono I01c
  have injA : InjOn (phi a.pos) (Icc v₁ v₂) := (injOn_phi ha).mono I01a
  set U : ℝ → ℝ := fun t => Function.invFunOn (phi c.pos) (Icc u₁ u₂) (F t) with hU
  set V : ℝ → ℝ := fun t => Function.invFunOn (phi a.pos) (Icc v₁ v₂) (F t) with hV
  have Uc : ContinuousOn U (Icc θp θq) :=
    (continuousOn_invFunOn_line isCompact_Icc (continuous_phi hc).continuousOn injC).comp
      hcont.continuousOn mapC
  have Vc : ContinuousOn V (Icc θq (θp + 2 * π)) :=
    (continuousOn_invFunOn_line isCompact_Icc (continuous_phi ha).continuousOn injA).comp
      hcont.continuousOn mapA
  have Um : ∀ t ∈ Icc θp θq, U t ∈ Icc u₁ u₂ ∧ phi c.pos (U t) = F t := fun t ht =>
    ⟨Function.invFunOn_mem (mapC ht), Function.invFunOn_eq (mapC ht)⟩
  have Vm : ∀ t ∈ Icc θq (θp + 2 * π), V t ∈ Icc v₁ v₂ ∧ phi a.pos (V t) = F t := fun t ht =>
    ⟨Function.invFunOn_mem (mapA ht), Function.invFunOn_eq (mapA ht)⟩
  have I1 : θp ∈ Icc θp θq := left_mem_Icc.2 hpq.le
  have I2 : θq ∈ Icc θp θq := right_mem_Icc.2 hpq.le
  have J1 : θq ∈ Icc θq (θp + 2 * π) := left_mem_Icc.2 hq.le
  have J2 : θp + 2 * π ∈ Icc θq (θp + 2 * π) := right_mem_Icc.2 hq.le
  have Up : U θp = u₁ := injC (Um _ I1).1 (left_mem_Icc.2 e.lt.le)
    ((Um _ I1).2.trans (hFp.trans (hxd.trans e.e1)))
  have Uq : U θq = u₂ := injC (Um _ I2).1 (right_mem_Icc.2 e.lt.le)
    ((Um _ I2).2.trans (hFq.trans (hyd.trans e.e2)))
  have Vq : V θq = v₂ := injA (Vm _ J1).1 (right_mem_Icc.2 hvlt.le)
    ((Vm _ J1).2.trans (hFq.trans hyd))
  have Vp : V (θp + 2 * π) = v₁ := injA (Vm _ J2).1 (left_mem_Icc.2 hvlt.le)
    ((Vm _ J2).2.trans (hFp'.trans hxd))
  set β : ℝ → ℝ := fun t => if t ≤ θq then βC (U t) else βC u₂ + (βA (V t) - βA v₂) with hβ
  have β1 : ∀ t ∈ Icc θp θq, β t = βC (U t) := fun t ht => by rw [hβ]; exact if_pos ht.2
  have β2 : ∀ t ∈ Icc θq (θp + 2 * π), β t = βC u₂ + (βA (V t) - βA v₂) := by
    intro t ht
    rcases ht.1.eq_or_lt with h1 | h1
    · subst h1
      rw [β1 _ I2, Uq, Vq, sub_self, add_zero]
    · rw [hβ]; exact if_neg (not_le.2 h1)
  have βc : ContinuousOn β (Icc θp (θp + 2 * π)) := by
    rw [← Icc_union_Icc_eq_Icc hpq.le hq.le]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
    · exact (cC.comp Uc fun t ht => I01c (Um t ht).1).congr β1
    · exact (continuousOn_const.add ((cA.comp Vc fun t ht => I01a (Vm t ht).1).sub
        continuousOn_const)).congr β2
  obtain ⟨k, hk⟩ : ∃ k : ℤ, βC u₂ - βA v₂ = k * fullTurn := by
    have h1 := hA v₂ e.v2
    have h2 := hC u₂ e.u2
    rw [← e.e2] at h2
    exact argOf_sub h1 h2
  have βa : ∀ t ∈ Icc θp (θp + 2 * π), ArgOf (β t) (cellR w v (F t)) := by
    intro t ht
    rcases le_total t θq with h1 | h1
    · have ht1 : t ∈ Icc θp θq := ⟨ht.1, h1⟩
      rw [β1 t ht1, ← (Um t ht1).2]
      exact hC _ (I01c (Um t ht1).1)
    · have ht2 : t ∈ Icc θq (θp + 2 * π) := ⟨h1, ht.2⟩
      rw [β2 t ht2, ← (Vm t ht2).2,
        show βC u₂ + (βA (V t) - βA v₂) = βA (V t) + k * fullTurn by rw [← hk]; ring]
      exact argOf_periodic (hA _ (I01a (Vm t ht2).1)) k
  have IJ : θp ∈ Icc θp (θp + 2 * π) := left_mem_Icc.2 (by linarith [Real.two_pi_pos])
  have IJ' : θp + 2 * π ∈ Icc θp (θp + 2 * π) := right_mem_Icc.2 (by linarith [Real.two_pi_pos])
  have hcst := const_of_int_on isPreconnected_Icc (g := fun t => β t - γ t)
    (βc.sub γc.continuousOn) (fun t ht => argOf_sub (γa t) (βa t ht)) _ IJ _ IJ'
  have βturn : β (θp + 2 * π) - β θp = -fullTurn := by
    rw [β2 _ J2, β1 _ I1, Vp, Up]
    linarith
  have : (0 : ℝ) < fullTurn := by unfold fullTurn; positivity
  linarith

theorem uniformize2 (htw : TwoWalls a c)
    {U : Set ℂ} {x y : Sph} (he : Cell a c U x y) :
    ∃ l : Lens, l.incident a c ∧ points l.dom = U ∧ l.entry = x ∧ l.exit = y := by
  obtain ⟨hcomp, -, hxy, hpa, hpc, hda, -, hfr⟩ := he
  obtain ⟨u₁, u₂, v₁, v₂, e, rfl⟩ := exc_of_isComp2 htw hcomp
  have ha := properLine_of_line htw.1
  have hc := properLine_of_line htw.2.1
  obtain ⟨hopen, -, hbdd, -, hfrD⟩ := cell_props2 e htw
  have I01a : Icc v₁ v₂ ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc e.v1.1 e.v2.2
  have I01c : Icc u₁ u₂ ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc e.u1.1 e.u2.2
  have hvlt := vlt2 e htw
  have hfr' : frontier (packed '' (dia ⁻¹' cell a c u₁ u₂ v₁ v₂)) =
      pt '' loop a c u₁ u₂ v₁ v₂ := by
    rw [packed_image e, (frontier_pt hopen hbdd).2, hfrD]
  -- the two ends of the cell are the pins of the excursion
  have hpa' := hpa
  have hpc' := hpc
  obtain ⟨hxa, hya, -⟩ := hpa
  obtain ⟨hxc, hyc, -⟩ := hpc
  have hxa' := hxa
  have hya' := hya
  rw [trace_line a ha] at hxa' hya'
  obtain ⟨_, ⟨s1, hs1, rfl⟩, rfl⟩ := hxa'
  obtain ⟨_, ⟨s2, hs2, rfl⟩, rfl⟩ := hya'
  have hxc' := hxc
  have hyc' := hyc
  rw [trace_line c hc] at hxc' hyc'
  obtain ⟨_, ⟨t1, ht1, rfl⟩, ex⟩ := hxc'
  obtain ⟨_, ⟨t2, ht2, rfl⟩, ey⟩ := hyc'
  have s12 : s1 < s2 := lt_of_le_of_ne ((precedes_line a ha hs1 hs2).1 hpa') fun h =>
    hxy (by rw [h])
  have t12 : t1 < t2 := by
    have h1 : c.packedLine.precedes (pt (phi c.pos t1)) (pt (phi c.pos t2)) := by
      rw [ex, ey]; exact hpc'
    exact lt_of_le_of_ne ((precedes_line c hc ht1 ht2).1 h1) fun h =>
      hxy (by rw [← ex, ← ey, h])
  have Ba := between_line a ha hs1 hs2 s12
  have Bc := between_line c hc ht1 ht2 t12
  rw [ex, ey] at Bc
  have pinj : Function.Injective pt := OnePoint.coe_injective
  have S1 : Icc s1 s2 ⊆ Icc v₁ v₂ := by
    rw [← closure_Ioo s12.ne]
    refine isClosed_Icc.closure_subset_iff.2 fun r hr => ?_
    have hr01 : r ∈ Icc (0 : ℝ) 1 := Icc_subset_Icc hs1.1 hs2.2 (Ioo_subset_Icc_self hr)
    have hmem : pt (phi a.pos r) ∈ pt '' loop a c u₁ u₂ v₁ v₂ := by
      rw [← hfr', hfr]
      exact Or.inl (by
        rw [Ba.1]; exact mem_image_of_mem _ (mem_image_of_mem _ (Ioo_subset_Icc_self hr)))
    obtain ⟨z, hz, ez⟩ := hmem
    rw [pinj ez] at hz
    rcases hz with ⟨v, hv, ev⟩ | ⟨q, hq, eq⟩
    · rwa [← injOn_phi ha (I01a hv) hr01 ev]
    · have m1 : pt (phi a.pos r) ∈
          (a.packedLine.between (pt (phi a.pos s1)) (pt (phi a.pos s2))).openTrace := by
        rw [Ba.2]; exact mem_image_of_mem _ (mem_image_of_mem _ hr)
      have m2 : pt (phi a.pos r) ∈ c.packedLine.trace := by
        rw [trace_line c hc, ← eq]
        exact mem_image_of_mem _ (mem_image_of_mem _ (I01c hq))
      exact (Set.disjoint_left.1 hda m1 m2).elim
  have S2 : Icc v₁ v₂ ⊆ Icc s1 s2 := by
    rw [← closure_Ioo hvlt.ne]
    refine isClosed_Icc.closure_subset_iff.2 fun r hr => ?_
    have hr01 : r ∈ Icc (0 : ℝ) 1 := I01a (Ioo_subset_Icc_self hr)
    have hmem : pt (phi a.pos r) ∈ frontier (packed '' (dia ⁻¹' cell a c u₁ u₂ v₁ v₂)) := by
      rw [hfr']
      exact mem_image_of_mem _ (Or.inl (mem_image_of_mem _ (Ioo_subset_Icc_self hr)))
    rw [hfr] at hmem
    rcases hmem with h1 | h1
    · rw [Ba.1] at h1
      obtain ⟨_, ⟨s, hs', rfl⟩, es⟩ := h1
      have hs01 : s ∈ Icc (0 : ℝ) 1 := Icc_subset_Icc hs1.1 hs2.2 hs'
      rwa [← injOn_phi ha hs01 hr01 (pinj es)]
    · rw [Bc.1] at h1
      obtain ⟨_, ⟨t, ht', rfl⟩, et⟩ := h1
      exact (mid_a2 e htw hr
        ⟨t, Icc_subset_Icc ht1.1 ht2.2 ht', pinj et⟩).elim
  have es1 : s1 = v₁ := le_antisymm (S2 (left_mem_Icc.2 hvlt.le)).1 (S1 (left_mem_Icc.2 s12.le)).1
    |> fun h => by
      have h1 := (S2 (left_mem_Icc.2 hvlt.le)).1
      have h2 := (S1 (left_mem_Icc.2 s12.le)).1
      exact le_antisymm h1 h2
  have es2 : s2 = v₂ := le_antisymm (S1 (right_mem_Icc.2 s12.le)).2 (S2 (right_mem_Icc.2 hvlt.le)).2
  subst es1 es2
  have et1 : t1 = u₁ := injOn_phi hc ht1 e.u1 (pinj (ex.trans (congrArg pt e.e1)))
  have et2 : t2 = u₂ := injOn_phi hc ht2 e.u2 (pinj (ey.trans (congrArg pt e.e2)))
  subst et1 et2
  -- the disk parametrization and the angles of the pins
  obtain ⟨u, v, h, σ, P⟩ := exists_cellParam2 e htw
  have hcis : ∀ θ : ℝ, cis θ ∈ closedBall (0 : ℂ) 1 ∧ cis θ ∉ Metric.ball (0 : ℂ) 1 := by
    intro θ
    rw [mem_closedBall_zero_iff, mem_ball_zero_iff, norm_cis]
    exact ⟨le_rfl, lt_irrefl _⟩
  have onloop : ∀ w ∈ loop a c t1 t2 s1 s2, ∀ t : ℝ,
      ∃ θ ∈ Ico t (t + 2 * π), h (cis θ) = w := by
    intro w hw t
    have him : w ∈ h '' closedBall 0 1 := by rw [P.image_closed]; exact Or.inr hw
    obtain ⟨ζ, hζ, eζ⟩ := him
    have hζ1 : ‖ζ‖ = 1 := by
      refine le_antisymm (mem_closedBall_zero_iff.1 hζ) (not_lt.1 fun hlt => ?_)
      have h1 : w ∈ cell a c t1 t2 s1 s2 := by
        rw [← P.image_open]
        exact ⟨ζ, mem_ball_zero_iff.2 hlt, eζ⟩
      rw [← hfrD, hopen.frontier_eq] at hw
      exact hw.2 h1
    exact ⟨_, toIcoMod_mem_Ico _ _ _, by rw [cis_toIcoMod t hζ1]; exact eζ⟩
  obtain ⟨θp, -, hp⟩ := onloop (phi a.pos s1)
    (Or.inl (mem_image_of_mem _ (left_mem_Icc.2 hvlt.le))) 0
  obtain ⟨θq, hqI, hq⟩ := onloop (phi a.pos s2)
    (Or.inl (mem_image_of_mem _ (right_mem_Icc.2 hvlt.le))) θp
  have hpq : θp < θq := by
    refine lt_of_le_of_ne hqI.1 fun h' => ?_
    rw [← h', hp] at hq
    exact hvlt.ne (injOn_phi ha e.v1 e.v2 hq)
  have heq : ∀ s t : ℝ, |s - t| < 2 * π → h (cis s) = h (cis t) → s = t := fun s t hst hh =>
    cis_inj_of_lt hst (P.inj (hcis s).1 (hcis t).1 hh)
  set α : ℝ := (θq - θp) / 2 with hαd
  have hα : α ∈ Ioo 0 π := ⟨by rw [hαd]; linarith, by rw [hαd]; linarith [hqI.2]⟩
  have hθq : θq = θp + 2 * α := by rw [hαd]; ring
  -- the two arcs of the circle are the two walls
  have orient := cell_orient2 e htw P hpq hqI.2 hp hq
  have hcisc : Continuous cis := by unfold cis; fun_prop
  have hcont : Continuous fun θ => h (cis θ) :=
    P.cont.comp_continuous hcisc fun θ => (hcis θ).1
  have injA : InjOn (phi a.pos) (Icc s1 s2) := (injOn_phi ha).mono I01a
  have mapA : MapsTo (fun θ => h (cis θ)) (Icc θp θq) (phi a.pos '' Icc s1 s2) := by
    intro θ hθ
    rcases hθ.1.eq_or_lt with h1 | h1
    · show h (cis θ) ∈ _
      rw [← h1, hp]; exact mem_image_of_mem _ (left_mem_Icc.2 hvlt.le)
    rcases hθ.2.eq_or_lt with h2 | h2
    · show h (cis θ) ∈ _
      rw [h2, hq]; exact mem_image_of_mem _ (right_mem_Icc.2 hvlt.le)
    exact image_mono Ioo_subset_Icc_self (orient θ ⟨h1, h2⟩)
  have A1 : (fun θ => h (cis θ)) '' Ioo θp θq = phi a.pos '' Ioo s1 s2 := by
    refine Subset.antisymm (image_subset_iff.2 orient) ?_
    rintro _ ⟨r, hr, rfl⟩
    set V : ℝ → ℝ := fun θ => Function.invFunOn (phi a.pos) (Icc s1 s2) (h (cis θ)) with hV
    have Vc : ContinuousOn V (Icc θp θq) :=
      (continuousOn_invFunOn_line isCompact_Icc (continuous_phi ha).continuousOn injA).comp
        hcont.continuousOn mapA
    have Vm : ∀ θ ∈ Icc θp θq, V θ ∈ Icc s1 s2 ∧ phi a.pos (V θ) = h (cis θ) := fun θ hθ =>
      ⟨Function.invFunOn_mem (mapA hθ), Function.invFunOn_eq (mapA hθ)⟩
    have Vp : V θp = s1 := injA (Vm _ (left_mem_Icc.2 hpq.le)).1 (left_mem_Icc.2 hvlt.le)
      ((Vm _ (left_mem_Icc.2 hpq.le)).2.trans hp)
    have Vq : V θq = s2 := injA (Vm _ (right_mem_Icc.2 hpq.le)).1 (right_mem_Icc.2 hvlt.le)
      ((Vm _ (right_mem_Icc.2 hpq.le)).2.trans hq)
    obtain ⟨θ, hθ, eθ⟩ := intermediate_value_Ioo hpq.le Vc (by rw [Vp, Vq]; exact hr)
    exact ⟨θ, hθ, by
      show h (cis θ) = _
      rw [← (Vm θ (Ioo_subset_Icc_self hθ)).2, eθ]⟩
  have A2 : (fun θ => h (cis θ)) '' Ioo θq (θp + 2 * π) = phi c.pos '' Ioo t1 t2 := by
    have onarc : ∀ r ∈ Icc s1 s2, ∃ t ∈ Icc θp θq, h (cis t) = phi a.pos r := by
      intro r hr
      rcases hr.1.eq_or_lt with h1 | h1
      · exact ⟨θp, left_mem_Icc.2 hpq.le, by rw [← h1]; exact hp⟩
      rcases hr.2.eq_or_lt with h2 | h2
      · exact ⟨θq, right_mem_Icc.2 hpq.le, by rw [h2]; exact hq⟩
      have : phi a.pos r ∈ (fun θ => h (cis θ)) '' Ioo θp θq := by
        rw [A1]; exact mem_image_of_mem _ ⟨h1, h2⟩
      obtain ⟨θ, hθ, eθ⟩ := this
      exact ⟨θ, Ioo_subset_Icc_self hθ, eθ⟩
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨θ, hθ, rfl⟩
      have hl : h (cis θ) ∈ loop a c t1 t2 s1 s2 := by
        have h1 : h (cis θ) ∈ h '' closedBall 0 1 := mem_image_of_mem _ (hcis θ).1
        rw [P.image_closed] at h1
        refine h1.resolve_left fun h2 => ?_
        rw [← P.image_open] at h2
        obtain ⟨ζ, hζ, eζ⟩ := h2
        have := P.inj (ball_subset_closedBall hζ) (hcis θ).1 eζ
        exact (hcis θ).2 (this ▸ hζ)
      have notA : h (cis θ) ∉ phi a.pos '' Icc s1 s2 := by
        rintro ⟨r, hr, er⟩
        obtain ⟨t, ht, et⟩ := onarc r hr
        have h1 : θ = t := heq θ t (abs_lt.2 ⟨by linarith [hθ.1, ht.2, Real.two_pi_pos],
          by linarith [hθ.2, ht.1]⟩) (er.symm.trans et.symm)
        linarith [hθ.1, ht.2]
      obtain ⟨r, hr, er⟩ := hl.resolve_left notA
      refine ⟨r, ⟨lt_of_le_of_ne hr.1 fun h' => ?_, lt_of_le_of_ne hr.2 fun h' => ?_⟩, er⟩
      · refine notA ⟨s1, left_mem_Icc.2 hvlt.le, ?_⟩
        rw [← er, ← h']; exact e.e1
      · refine notA ⟨s2, right_mem_Icc.2 hvlt.le, ?_⟩
        rw [← er, h']; exact e.e2
    · rintro _ ⟨r, hr, rfl⟩
      obtain ⟨θ, hθ, eθ⟩ := onloop (phi c.pos r)
        (Or.inr (mem_image_of_mem _ (Ioo_subset_Icc_self hr))) θp
      refine ⟨θ, ⟨lt_of_not_ge fun h1 => ?_, hθ.2⟩, eθ⟩
      have h2 := mapA ⟨hθ.1, h1⟩
      have h3 : h (cis θ) ∈ phi a.pos '' Icc 0 1 := image_mono I01a h2
      rw [eθ] at h3
      exact e.miss r hr h3
  -- the chart
  set M : Sph → ℂ := fun s => s.elim (cis (θp + 2 * α)) (mob θp α) with hM
  set chart : SphereMap := fun s => pt (h (M s)) with hchart
  have Mpt : ∀ z, M (pt z) = mob θp α z := fun z => rfl
  have Mpole : M pole = cis (θp + 2 * α) := rfl
  set D : Set ℂ := cell a c t1 t2 s1 s2 with hD
  have Dd : D ⊆ diamond := cell_diamond e
  set W : Set ℂ := dia ⁻¹' D with hW
  have Wopen : IsOpen W := hopen.preimage continuous_dia
  set dom : Window := ⟨W, Wopen⟩ with hdom
  have room : packed '' W = pt '' D := packed_image e
  have cl : closure half = insert pole (pt '' {z : ℂ | 0 ≤ z.im}) := closure_half
  have Mmaps : MapsTo M (closure half) (closedBall 0 1) := by
    intro s hs'
    rw [mem_closedBall_zero_iff]
    rw [cl] at hs'
    rcases hs' with rfl | ⟨z, hz, rfl⟩
    · rw [Mpole, norm_cis]
    · exact norm_mob_le hα hz
  have Mcont : ContinuousOn M (closure half) := by
    intro s hs'
    refine ContinuousAt.continuousWithinAt ?_
    rw [cl] at hs'
    rcases hs' with rfl | ⟨z, hz, rfl⟩
    · refine OnePoint.continuousAt_infty'.2 ?_
      show Tendsto (mob θp α) (coclosedCompact ℂ) (𝓝 (M OnePoint.infty))
      rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
      exact tendsto_mob
    · refine OnePoint.continuousAt_coe.2 ?_
      show ContinuousAt (mob θp α) z
      have : mob θp α = fun z => (cis (θp + 2 * α) * z + cis (θp + α)) / (z + cis α) := rfl
      rw [this]
      exact ((continuousAt_const.mul continuousAt_id).add continuousAt_const).div
        (continuousAt_id.add continuousAt_const) (mob_den hα hz)
  have Minj : InjOn M (closure half) := by
    intro s hs' s' hs'' hh
    rw [cl] at hs' hs''
    rcases hs' with rfl | ⟨z, hz, rfl⟩ <;> rcases hs'' with rfl | ⟨z', hz', rfl⟩
    · rfl
    · rw [Mpole, Mpt] at hh
      exact (mob_ne_top hα hz' hh.symm).elim
    · rw [Mpole, Mpt] at hh
      exact (mob_ne_top hα hz hh).elim
    · exact congrArg pt (mob_injOn hα hz hz' hh)
  have Msurj : SurjOn M (closure half) (closedBall 0 1) := by
    intro w hw
    rw [cl]
    by_cases h1 : w = cis (θp + 2 * α)
    · exact ⟨pole, Or.inl rfl, h1.symm⟩
    · exact ⟨pt (mobInv θp α w), Or.inr ⟨_, mobInv_im hα h1 (mem_closedBall_zero_iff.1 hw), rfl⟩,
        mob_mobInv hα h1⟩
  have inball : ∀ z ∈ H, mob θp α z ∈ Metric.ball (0 : ℂ) 1 := fun z hz =>
    mem_ball_zero_iff.2 (norm_mob_lt hα hz)
  have inD : ∀ z ∈ H, h (mob θp α z) ∈ D := fun z hz => by
    rw [hD, ← P.image_open]; exact mem_image_of_mem _ (inball z hz)
  have Hle : ∀ z ∈ H, (0 : ℝ) ≤ z.im := fun z (hz : 0 < z.im) => hz.le
  set F : SphereMap := pt ∘ unpack ∘ chart with hF
  set T : ℂ → ℂ := fun z => diaInv (h (mob θp α z)) with hT
  have FT : ∀ z, h (mob θp α z) ∈ diamond → F (pt z) = pt (T z) := by
    intro z hz
    show pt (unpack (pt (h (mob θp α z)))) = _
    rw [unpack_pt hz]
  have Tdiff : DifferentiableOn ℂ T H := by
    intro z hz
    have h1 : DifferentiableAt ℂ (fun w => diaInv (h w)) (mob θp α z) :=
      P.hol.differentiableAt (isOpen_ball.mem_nhds (inball z hz))
    have h2 : DifferentiableAt ℂ (mob θp α) z := by
      have : mob θp α = fun z => (cis (θp + 2 * α) * z + cis (θp + α)) / (z + cis α) := rfl
      rw [this]
      exact (((differentiableAt_const _).mul differentiableAt_id).add
        (differentiableAt_const _)).div (differentiableAt_id.add (differentiableAt_const _))
        (mob_den hα (Hle z hz))
    exact (h1.comp z h2).differentiableWithinAt
  have FTev : ∀ z ∈ H, (F ∘ pt) =ᶠ[𝓝 z] fun w => pt (T w) := by
    intro z hz
    filter_upwards [isOpen_H'.mem_nhds hz] with w hw
    exact FT w (Dd (inD w hw))
  have valid1 : IsUniformization F half (onSphere dom) := by
    have hpc : Continuous pt := OnePoint.continuous_coe
    refine ⟨⟨OnePoint.isOpen_image_coe.2 isOpen_H', ?_⟩,
      ⟨OnePoint.isOpen_image_coe.2 Wopen, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · have h1 : IsConnected H := by
        refine ⟨⟨I, ?_⟩, (convex_halfSpace_im_gt 0).isPreconnected⟩
        show (0 : ℝ) < I.im
        rw [I_im]; exact one_pos
      exact h1.image _ hpc.continuousOn
    · have h1 : IsConnected W := by
        obtain ⟨z, hz, ez⟩ := hcomp
        have : W = connectedComponentIn (a.gapRegion c) z := ez
        rw [this]
        exact isConnected_connectedComponentIn_iff.2 hz
      exact h1.image _ hpc.continuousOn
    · rintro _ ⟨z, hz, rfl⟩
      rw [FT z (Dd (inD z hz))]
      refine mem_image_of_mem _ ?_
      show dia (T z) ∈ D
      rw [hT]
      show dia (diaInv (h (mob θp α z))) ∈ D
      rw [dia_diaInv (Dd (inD z hz))]
      exact inD z hz
    · rintro _ ⟨z, hz, rfl⟩ _ ⟨z', hz', rfl⟩ hh
      rw [FT z (Dd (inD z hz)), FT z' (Dd (inD z' hz'))] at hh
      have h1 : diaInv (h (mob θp α z)) = diaInv (h (mob θp α z')) := OnePoint.coe_injective hh
      have h2 := congrArg dia h1
      rw [dia_diaInv (Dd (inD z hz)), dia_diaInv (Dd (inD z' hz'))] at h2
      have h3 := P.inj (ball_subset_closedBall (inball z hz))
        (ball_subset_closedBall (inball z' hz')) h2
      rw [mob_injOn hα (Hle z hz) (Hle z' hz') h3]
    · rintro _ ⟨ζ, hζ, rfl⟩
      have h1 : dia ζ ∈ h '' Metric.ball 0 1 := by rw [P.image_open]; exact hζ
      obtain ⟨w, hw, ew⟩ := h1
      have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.1 hw
      have hne : w ≠ cis (θp + 2 * α) := fun h' => by
        rw [h', norm_cis] at hw1; exact lt_irrefl _ hw1
      have him := mobInv_im hα hne hw1.le
      have hm := mob_mobInv hα hne
      have him' : 0 < (mobInv θp α w).im := by
        refine lt_of_le_of_ne him fun h' => ?_
        have e1 : mobInv θp α w = ((mobInv θp α w).re : ℂ) :=
          Complex.ext (ofReal_re _).symm (by rw [ofReal_im]; exact h'.symm)
        have h2 := norm_mob_real (t := θp) hα (mobInv θp α w).re
        rw [← e1, hm] at h2
        exact hw1.ne h2
      refine ⟨pt (mobInv θp α w), mem_image_of_mem _ (show mobInv θp α w ∈ H from him'), ?_⟩
      have h3 : h (mob θp α (mobInv θp α w)) = dia ζ := by rw [hm, ew]
      rw [FT _ (by rw [h3]; exact dia_mem _)]
      show pt (diaInv (h (mob θp α (mobInv θp α w)))) = pt ζ
      rw [h3, diaInv_dia]
    · rintro _ ⟨z, hz, rfl⟩
      refine ContinuousAt.continuousWithinAt (OnePoint.continuousAt_coe.2 ?_)
      exact ((hpc.continuousAt.comp (Tdiff.differentiableAt
        (isOpen_H'.mem_nhds hz)).continuousAt)).congr (FTev z hz).symm
    · rintro z ⟨z', hz, ez⟩ -
      obtain rfl : z' = z := OnePoint.coe_injective ez
      have h1 : localCoord F =ᶠ[𝓝 z'] T := by
        filter_upwards [FTev z' hz] with w hw
        show value ((F ∘ pt) w) = T w
        rw [hw]; rfl
      exact (Tdiff.differentiableAt (isOpen_H'.mem_nhds hz)).congr_of_eventuallyEq h1
  have valid2 : MapsTo chart half (packed '' points dom) := by
    rintro _ ⟨z, hz, rfl⟩
    show pt (h (mob θp α z)) ∈ packed '' W
    rw [room]
    exact mem_image_of_mem _ (inD z hz)
  have valid3 : ContinuousOn chart (closure half) :=
    OnePoint.continuous_coe.comp_continuousOn (P.cont.comp Mcont Mmaps)
  have clroom : closure (packed '' points dom) =
      pt '' (D ∪ loop a c t1 t2 s1 s2) := by
    show closure (packed '' W) = _
    rw [room, (frontier_pt hopen hbdd).1, closure_eq_self_union_frontier, hfrD]
  have valid4 : BijOn chart (closure half) (closure (packed '' points dom)) := by
    rw [clroom]
    have hM' : BijOn M (closure half) (closedBall 0 1) := ⟨Mmaps, Minj, Msurj⟩
    have hh' : BijOn h (closedBall 0 1) (D ∪ loop a c t1 t2 s1 s2) := by
      rw [← P.image_closed]
      exact P.inj.bijOn_image
    have hp' : BijOn pt (D ∪ loop a c t1 t2 s1 s2) (pt '' (D ∪ loop a c t1 t2 s1 s2)) :=
      OnePoint.coe_injective.injOn.bijOn_image
    exact hp'.comp (hh'.comp hM')
  -- the divided differences
  have slot : closure H \ {0} = Slot := by
    rw [closure_H]
    ext z
    simp [Slot]
  have hxa1 : ∀ p ∈ Icc (0 : ℝ) 1, ∀ f : ℝ → ℂ, phi f p = -1 → p = 0 := by
    intro p hp' f hh
    rcases phi_cases f hp' with ⟨h1, -⟩ | ⟨-, h1⟩ | ⟨-, h1⟩
    · exact h1
    · rw [h1] at hh; norm_num at hh
    · exact (neg_one_notMem_diamond (hh ▸ h1 ▸ dia_mem _)).elim
  have hxa2 : ∀ p ∈ Icc (0 : ℝ) 1, ∀ f : ℝ → ℂ, phi f p = 1 → p = 1 := by
    intro p hp' f hh
    rcases phi_cases f hp' with ⟨-, h1⟩ | ⟨h1, -⟩ | ⟨-, h1⟩
    · rw [h1] at hh; norm_num at hh
    · exact h1
    · exact (one_notMem_diamond (hh ▸ h1 ▸ dia_mem _)).elim
  have phi0 : ∀ f : ℝ → ℂ, phi f 0 = -1 := by
    intro f
    rcases phi_cases f (left_mem_Icc.2 zero_le_one) with ⟨-, h1⟩ | ⟨h1, -⟩ | ⟨h1, -⟩
    · exact h1
    · exact (zero_ne_one h1).elim
    · exact (lt_irrefl _ h1.1).elim
  have phi1 : ∀ f : ℝ → ℂ, phi f 1 = 1 := by
    intro f
    rcases phi_cases f (right_mem_Icc.2 zero_le_one) with ⟨h1, -⟩ | ⟨-, h1⟩ | ⟨h1, -⟩
    · exact (one_ne_zero h1).elim
    · exact h1
    · exact (lt_irrefl _ h1.2).elim
  have Sd : ∀ z ∈ Slot, h (mob θp α z) ∈ diamond := by
    rintro z ⟨hz, hz0⟩
    set w := mob θp α z with hw
    have hw1 : w ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 (norm_mob_le hα hz)
    have hwp : w ≠ cis θp := fun h' => by
      rw [← mob_zero (t := θp) (α := α)] at h'
      exact hz0 (mob_injOn hα hz (show (0 : ℝ) ≤ (0 : ℂ).im by simp) h')
    have hwq : w ≠ cis θq := by rw [hθq]; exact mob_ne_top hα hz
    have h1 : h w ∈ h '' closedBall 0 1 := mem_image_of_mem _ hw1
    rw [P.image_closed] at h1
    rcases h1 with h1 | h1
    · exact Dd h1
    rcases (loop_mem_diamond_or e h1).1 with h2 | h2 | h2
    · exact h2
    · refine (hwp (P.inj hw1 (hcis θp).1 ?_)).elim
      rw [hp, h2]
      rcases h1 with ⟨q, hq', eq⟩ | ⟨q, hq', eq⟩
      · have h3 := hxa1 q (I01a hq') _ (eq.trans h2)
        have : s1 = 0 := le_antisymm (h3 ▸ hq'.1) e.v1.1
        rw [this, phi0]
      · have h3 := hxa1 q (I01c hq') _ (eq.trans h2)
        have : t1 = 0 := le_antisymm (h3 ▸ hq'.1) e.u1.1
        rw [e.e1, this, phi0]
    · have h2' : h w = 1 := h2
      refine (hwq (P.inj hw1 (hcis θq).1 ?_)).elim
      rw [hq, h2']
      rcases h1 with ⟨q, hq', eq⟩ | ⟨q, hq', eq⟩
      · have h3 := hxa2 q (I01a hq') _ (eq.trans h2')
        have : s2 = 1 := le_antisymm e.v2.2 (h3 ▸ hq'.2)
        rw [this, phi1]
      · have h3 := hxa2 q (I01c hq') _ (eq.trans h2')
        have : t2 = 1 := le_antisymm e.u2.2 (h3 ▸ hq'.2)
        rw [e.e2, this, phi1]
  have Sm : ∀ z ∈ Slot, mob θp α z ∈ closedBall (0 : ℂ) 1 := fun z hz =>
    mem_closedBall_zero_iff.2 (norm_mob_le hα hz.1)
  have Tc : ContinuousOn T Slot := by
    have h1 : ContinuousOn (mob θp α) Slot := by
      intro z hz
      have : mob θp α = fun z => (cis (θp + 2 * α) * z + cis (θp + α)) / (z + cis α) := rfl
      rw [this]
      exact (((continuousAt_const.mul continuousAt_id).add continuousAt_const).div
        (continuousAt_id.add continuousAt_const) (mob_den hα hz.1)).continuousWithinAt
    exact continuousOn_diaInv.comp (P.cont.comp h1 Sm) Sd
  have Ti : InjOn T Slot := by
    intro z hz z' hz' hh
    have h1 := congrArg dia (show diaInv (h (mob θp α z)) = diaInv (h (mob θp α z')) from hh)
    rw [dia_diaInv (Sd z hz), dia_diaInv (Sd z' hz')] at h1
    exact mob_injOn hα hz.1 hz'.1 (P.inj (Sm z hz) (Sm z' hz') h1)
  obtain ⟨L, hL⟩ := exists_pairLift_slot Tc Ti Tdiff
  set l : Lens := ⟨dom, chart, L⟩ with hl
  have lift : ∀ z ∈ Slot, l.liftMap z = T z := by
    intro z hz
    show unpack (pt (h (mob θp α z))) = _
    rw [unpack_pt (Sd z hz)]
  have valid5 : PairLift (closure H \ {0}) l.liftMap L := by
    rw [slot]
    refine ⟨hL.1, fun z hz w hw hne => ?_⟩
    rw [lift z hz, lift w hw]
    exact hL.2 z hz w hw hne
  -- the walls
  have entry : l.entry = pt (phi a.pos s1) := by
    show pt (h (mob θp α 0)) = _
    rw [mob_zero, hp]
  have exit : l.exit = pt (phi a.pos s2) := by
    show pt (h (cis (θp + 2 * α))) = _
    rw [← hθq, hq]
  have right_ray : Side.right.physicalRay = pt '' (ofReal '' Ioi (0 : ℝ)) := by
    rw [image_image]
    unfold Side.physicalRay Side.ray Side.sign
    simp only [one_mul]
    rfl
  have left_ray : Side.left.physicalRay = pt '' (ofReal '' Iio (0 : ℝ)) := by
    rw [image_image]
    unfold Side.physicalRay Side.ray Side.sign
    simp only [neg_mul, one_mul, Left.neg_pos_iff]
    rfl
  have bankR : bank chart .right = pt '' (phi a.pos '' Ioo s1 s2) := by
    unfold bank
    rw [right_ray, ← A1, image_image, image_image, image_image]
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨θ, hθ, eθ⟩ := mob_pos_arc (t := θp) hα hx
      rw [← hθq] at hθ
      refine ⟨θ, hθ, ?_⟩
      show pt (h (cis θ)) = pt (h (mob θp α x))
      rw [eθ]
    · rintro _ ⟨θ, hθ, rfl⟩
      rw [hθq] at hθ
      obtain ⟨x, hx, ex'⟩ := mob_arc_pos hα hθ
      refine ⟨x, hx, ?_⟩
      show pt (h (mob θp α x)) = pt (h (cis θ))
      rw [ex']
  have bankL : bank chart .left = pt '' (phi c.pos '' Ioo t1 t2) := by
    unfold bank
    rw [left_ray, ← A2, image_image, image_image, image_image]
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨θ, hθ, eθ⟩ := mob_neg_arc (t := θp) hα hx
      rw [← hθq] at hθ
      refine ⟨θ, hθ, ?_⟩
      show pt (h (cis θ)) = pt (h (mob θp α x))
      rw [eθ]
    · rintro _ ⟨θ, hθ, rfl⟩
      rw [hθq] at hθ
      obtain ⟨x, hx, ex'⟩ := mob_arc_neg hα hθ
      refine ⟨x, hx, ?_⟩
      show pt (h (mob θp α x)) = pt (h (cis θ))
      rw [ex']
  refine ⟨l, ⟨⟨valid1, valid2, valid3, valid4, valid5⟩, hcomp, ?_⟩, rfl, entry, exit⟩
  refine ⟨by rw [entry, exit]; exact hpa', by rw [entry, exit]; exact hpc', ?_, ?_⟩
  · rw [entry, exit]
    exact Ba.2.trans bankR.symm
  · rw [entry, exit]
    exact Bc.2.trans bankL.symm

end IGBlueprint.Lib.N34_4
