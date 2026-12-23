import IGBlueprint.Lib.N29_5Access
import IGBlueprint.Lib.N29_5Curve
import IGBlueprint.Lib.N29_5Projection

/-! # Node 29.5: the pins of the two walls come in the same order on the three lines. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex
open IGBlueprint.Lib.N29_1
open InteractingSLE.Foundations.ThetaCurve (arc arcInt IsArcFrom)

namespace IGBlueprint.Lib.N29_5

variable {a b c : Passage}

/-- The packed path of a line. -/
def packedPath (f : ℝ → ℂ) (u : ℝ) : Sph := pt (phi f u)

theorem packedLine_eq (a : Passage) : a.packedLine = Curve.ofFun (packedPath a.pos) := by
  refine congrArg Curve.ofFun (funext fun u => ?_)
  unfold packedPath phi logit
  split_ifs <;> first | rfl | exact packed_eq _

theorem line_facts {f : ℝ → ℂ} (hf : ProperLine f) :
    ContinuousOn (packedPath f) unitInterval ∧ InjOn (packedPath f) unitInterval :=
  ⟨(OnePoint.continuous_coe.comp (continuous_phi hf)).continuousOn,
    OnePoint.coe_injective.comp_injOn (injOn_phi hf)⟩

/-- A crosscut through a common point of two ordered walls: it meets every line between them
only there, and it has the two ends of each such line on two sides. -/
theorem exists_pin_cut_of (hal : a.line) (hcl : c.line) (hac : Above a.pos c.pos) {z : ℂ}
    (hza : z ∈ range a.pos) (hzc : z ∈ range c.pos) :
    ∃ V W : Set ℂ, IsOpen V ∧ IsOpen W ∧ Disjoint V W ∧ upSet a.pos ∩ downSet c.pos ⊆ V ∪ W ∧
      ∀ f : ℝ → ℂ, ProperLine f →
      Disjoint (range f) (downSet a.pos) → Disjoint (range f) (upSet c.pos) →
      ∀ s, f s = z → (∀ u < s, f u ∈ V) ∧ (∀ u, s < u → f u ∈ W) := by
  have ha := properLine_of_line hal
  have hc := properLine_of_line hcl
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
      (Above.up_subset ha hc hac)).symm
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

/-- The crosscut through a common point of the walls of a strip. -/
theorem exists_pin_cut (hs : StripData a b c) {z : ℂ} (hza : z ∈ range a.pos)
    (hzc : z ∈ range c.pos) :
    ∃ V W : Set ℂ, IsOpen V ∧ IsOpen W ∧ Disjoint V W ∧ upSet a.pos ∩ downSet c.pos ⊆ V ∪ W ∧
      ∀ f : ℝ → ℂ, ProperLine f →
      Disjoint (range f) (downSet a.pos) → Disjoint (range f) (upSet c.pos) →
      ∀ s, f s = z → (∀ u < s, f u ∈ V) ∧ (∀ u, s < u → f u ∈ W) :=
  exists_pin_cut_of hs.1 hs.2.2.1 (above_ac hs) hza hzc

/-- The three lines lie in the closed strip. -/
theorem strip_lines (hs : StripData a b c) :
    ∀ f ∈ ({a.pos, b.pos, c.pos} : Set (ℝ → ℂ)), ProperLine f ∧
      Disjoint (range f) (downSet a.pos) ∧ Disjoint (range f) (upSet c.pos) := by
  have ha := properLine_of_line hs.1
  have hb := properLine_of_line hs.2.1
  have hc := properLine_of_line hs.2.2.1
  rintro f (rfl | rfl | rfl)
  · refine ⟨ha, disjoint_left.2 fun w hw h => notMem_of_mem_down ha h hw, ?_⟩
    exact (hc.disjoint_closure_down.mono_right (Above.dual ha hc (above_ac hs))).symm
  · exact ⟨hb, (ha.disjoint_closure_up.mono_right (above_ab hs)).symm,
      (hc.disjoint_closure_down.mono_right (Above.dual hb hc (above_bc hs))).symm⟩
  · exact ⟨hc, (ha.disjoint_closure_up.mono_right (above_ac hs)).symm,
      disjoint_left.2 fun w hw h => notMem_of_mem_up hc h hw⟩

/-- A common point of the walls lies on the middle line. -/
theorem pin_mem_middle (hs : StripData a b c) {z : ℂ} (hza : z ∈ range a.pos)
    (hzc : z ∈ range c.pos) : z ∈ range b.pos := by
  have ha := properLine_of_line hs.1
  have hb := properLine_of_line hs.2.1
  have hc := properLine_of_line hs.2.2.1
  rw [← hb.closure_up_inter]
  exact ⟨above_bc hs hzc, Above.dual ha hb (above_ab hs) hza⟩

/-- The pins of two lines are the two vertices and the packed common points. -/
theorem pin_cases_two (hal : a.line) (hcl : c.line) {x : Sph} (hx : x ∈ Pins a c) :
    x = pt (-1) ∨ x = pt 1 ∨ ∃ z, z ∈ range a.pos ∧ z ∈ range c.pos ∧ x = pt (dia z) := by
  have ha := properLine_of_line hal
  have hc := properLine_of_line hcl
  obtain ⟨hxa, hxc⟩ := hx
  rw [packedLine_eq, (curve_facts (line_facts ha).1 (line_facts ha).2).2.1] at hxa
  rw [packedLine_eq, (curve_facts (line_facts hc).1 (line_facts hc).2).2.1] at hxc
  obtain ⟨u, hu, rfl⟩ := hxa
  obtain ⟨v, hv, h⟩ := hxc
  have h' : phi c.pos v = phi a.pos u := OnePoint.coe_injective h
  rcases phi_cases a.pos hu with ⟨-, p⟩ | ⟨-, p⟩ | ⟨-, p⟩
  · exact Or.inl (congrArg pt p)
  · exact Or.inr (Or.inl (congrArg pt p))
  rw [p] at h'
  rcases phi_cases c.pos hv with ⟨-, q⟩ | ⟨-, q⟩ | ⟨-, q⟩ <;> rw [q] at h'
  · exact absurd (h' ▸ dia_mem _) neg_one_notMem_diamond
  · exact absurd (h' ▸ dia_mem _) one_notMem_diamond
  have hz : a.pos (logit u) ∈ range c.pos := ⟨logit v, dia_injective h'⟩
  exact Or.inr (Or.inr ⟨_, mem_range_self _, hz, congrArg pt p⟩)

/-- Two proper lines, one weakly above the other, pass their common points in one order. -/
theorem order_of_above (hal : a.line) (hcl : c.line) (hac : Above a.pos c.pos) :
    ∀ x ∈ Pins a c, ∀ y ∈ Pins a c, a.packedLine.precedes x y → c.packedLine.precedes x y := by
  intro x hx y hy hxy
  have ha := properLine_of_line hal
  have hc := properLine_of_line hcl
  have fa := curve_facts (line_facts ha).1 (line_facts ha).2
  have fc := curve_facts (line_facts hc).1 (line_facts hc).2
  have cut_a : Disjoint (range a.pos) (downSet a.pos) ∧ Disjoint (range a.pos) (upSet c.pos) :=
    ⟨disjoint_left.2 fun w hw h => notMem_of_mem_down ha h hw,
      (hc.disjoint_closure_down.mono_right (Above.dual ha hc hac)).symm⟩
  have cut_c : Disjoint (range c.pos) (downSet a.pos) ∧ Disjoint (range c.pos) (upSet c.pos) :=
    ⟨(ha.disjoint_closure_up.mono_right hac).symm,
      disjoint_left.2 fun w hw h => notMem_of_mem_up hc h hw⟩
  -- it is enough to have parameters of the upper line in the right order
  suffices H : ∃ u ∈ Icc (0 : ℝ) 1, ∃ v ∈ Icc (0 : ℝ) 1,
      packedPath c.pos u = x ∧ packedPath c.pos v = y ∧ u ≤ v by
    obtain ⟨u, hu, v, hv, h1, h2, huv⟩ := H
    rw [packedLine_eq, ← h1, ← h2]
    exact (fc.2.2.1 u hu v hv).2 huv
  have e0 : packedPath c.pos 0 = pt (-1) := congrArg pt (phi_zero _)
  have e1 : packedPath c.pos 1 = pt 1 := congrArg pt (phi_one _)
  have ep : ∀ s, packedPath c.pos (logistic s) = pt (dia (c.pos s)) := fun s =>
    congrArg pt (phi_logistic _ s)
  have par : ∀ w ∈ Pins a c, ∃ u ∈ Icc (0 : ℝ) 1, packedPath c.pos u = w := by
    intro w hw
    rcases pin_cases_two hal hcl hw with rfl | rfl | ⟨z, -, h3, rfl⟩
    · exact ⟨0, by simp, e0⟩
    · exact ⟨1, by simp, e1⟩
    · obtain ⟨s, rfl⟩ := h3
      exact ⟨_, Ioo_subset_Icc_self (logistic_mem s), ep s⟩
  obtain ⟨u, hu, hux⟩ := par x hx
  obtain ⟨v, hv, hvy⟩ := par y hy
  -- the order on the lower wall
  rw [packedLine_eq] at hxy
  have inj := (line_facts hc).2
  have inja := (line_facts ha).2
  have ea0 : packedPath a.pos 0 = pt (-1) := congrArg pt (phi_zero _)
  have ea1 : packedPath a.pos 1 = pt 1 := congrArg pt (phi_one _)
  by_cases hx0 : x = pt (-1)
  · have h : u = 0 := inj hu (by simp) (hux.trans (hx0.trans e0.symm))
    exact ⟨u, hu, v, hv, hux, hvy, h ▸ hv.1⟩
  by_cases hy1 : y = pt 1
  · have h : v = 1 := inj hv (by simp) (hvy.trans (hy1.trans e1.symm))
    exact ⟨u, hu, v, hv, hux, hvy, h ▸ hu.2⟩
  obtain ⟨p, hp, q, hq, hpx, hqy⟩ : ∃ p ∈ Icc (0 : ℝ) 1, ∃ q ∈ Icc (0 : ℝ) 1,
      packedPath a.pos p = x ∧ packedPath a.pos q = y := by
    have h1 := hxy.1
    have h2 := hxy.2.1
    rw [fa.2.1] at h1 h2
    obtain ⟨p, hp, h1⟩ := h1
    obtain ⟨q, hq, h2⟩ := h2
    exact ⟨p, hp, q, hq, h1, h2⟩
  have hpq : p ≤ q := by
    rw [← hpx, ← hqy] at hxy
    exact (fa.2.2.1 p hp q hq).1 hxy
  have hx1 : x ≠ pt 1 := fun h => by
    have hp1 : p = 1 := inja hp (by simp) (hpx.trans (h.trans ea1.symm))
    have hq1 : q = 1 := le_antisymm hq.2 (hp1 ▸ hpq)
    exact hy1 (hqy.symm.trans (hq1 ▸ ea1))
  have hy0 : y ≠ pt (-1) := fun h => by
    have hq0 : q = 0 := inja hq (by simp) (hqy.trans (h.trans ea0.symm))
    have hp0 : p = 0 := le_antisymm (hq0 ▸ hpq) hp.1
    exact hx0 (hpx.symm.trans (hp0 ▸ ea0))
  obtain h | h | ⟨z, za, zc, ez⟩ := pin_cases_two hal hcl hx
  · exact absurd h hx0
  · exact absurd h hx1
  obtain h | h | ⟨r, ra, rc, er⟩ := pin_cases_two hal hcl hy
  · exact absurd h hy0
  · exact absurd h hy1
  by_cases hzr : z = r
  · have h : u = v := inj hu hv (by rw [hux, hvy, ez, er, hzr])
    exact ⟨u, hu, v, hv, hux, hvy, h.le⟩
  obtain ⟨V, W, -, -, hVW, -, cut⟩ := exists_pin_cut_of hal hcl hac za zc
  obtain ⟨sa, hsa⟩ := za
  obtain ⟨ta, hta⟩ := ra
  have hst : sa < ta := by
    have h1 : p = logistic sa := inja hp (Ioo_subset_Icc_self (logistic_mem _))
      (by rw [hpx, ez, ← hsa]; exact (congrArg pt (phi_logistic _ _)).symm)
    have h2 : q = logistic ta := inja hq (Ioo_subset_Icc_self (logistic_mem _))
      (by rw [hqy, er, ← hta]; exact (congrArg pt (phi_logistic _ _)).symm)
    rw [h1, h2, strictMono_logistic.le_iff_le] at hpq
    exact lt_of_le_of_ne hpq fun h => hzr (by rw [← hsa, ← hta, h])
  have hr : r ∈ W := hta ▸ (cut a.pos ha cut_a.1 cut_a.2 sa hsa).2 ta hst
  obtain ⟨s, hs'⟩ := zc
  obtain ⟨t, ht'⟩ := rc
  have h1 : u = logistic s := inj hu (Ioo_subset_Icc_self (logistic_mem _))
    (by rw [hux, ez, ← hs']; exact (ep s).symm)
  have h2 : v = logistic t := inj hv (Ioo_subset_Icc_self (logistic_mem _))
    (by rw [hvy, er, ← ht']; exact (ep t).symm)
  refine ⟨u, hu, v, hv, hux, hvy, ?_⟩
  rw [h1, h2, strictMono_logistic.le_iff_le]
  by_contra hlt
  have hV : r ∈ V := ht' ▸ (cut c.pos hc cut_c.1 cut_c.2 s hs').1 t (not_le.1 hlt)
  exact hVW.le_bot ⟨hV, hr⟩

/-- The pins are the two vertices and the packed common points of all three lines. -/
theorem pin_cases (hs : StripData a b c) {x : Sph} (hx : x ∈ Pins a c) :
    x = pt (-1) ∨ x = pt 1 ∨
      ∃ z, z ∈ range a.pos ∧ z ∈ range b.pos ∧ z ∈ range c.pos ∧ x = pt (dia z) := by
  obtain h | h | ⟨z, za, zc, e⟩ := pin_cases_two hs.1 hs.2.2.1 hx
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨z, za, pin_mem_middle hs za zc, zc, e⟩)

theorem pinOrder (hs : StripData a b c) : OrderedPins a b c := by
  have ha := properLine_of_line hs.1
  have hb := properLine_of_line hs.2.1
  have hc := properLine_of_line hs.2.2.1
  have fa := curve_facts (line_facts ha).1 (line_facts ha).2
  have fb := curve_facts (line_facts hb).1 (line_facts hb).2
  have fc := curve_facts (line_facts hc).1 (line_facts hc).2
  -- a pin of the two walls is a pin of the lower wall and the middle line
  have mid : ∀ x ∈ Pins a c, x ∈ Pins a b := by
    intro x hx
    refine ⟨hx.1, ?_⟩
    rw [packedLine_eq, fb.2.1]
    obtain h | h | ⟨z, -, ⟨s, rfl⟩, -, h⟩ := pin_cases hs hx
    · exact ⟨0, by simp, (congrArg pt (phi_zero b.pos)).trans h.symm⟩
    · exact ⟨1, by simp, (congrArg pt (phi_one b.pos)).trans h.symm⟩
    · exact ⟨_, Ioo_subset_Icc_self (logistic_mem s),
        (congrArg pt (phi_logistic b.pos s)).trans h.symm⟩
  exact ⟨by rw [packedLine_eq]; exact fa.1, by rw [packedLine_eq]; exact fb.1,
    by rw [packedLine_eq]; exact fc.1, fun x hx y hy hxy =>
      ⟨order_of_above hs.1 hs.2.2.1 (above_ac hs) x hx y hy hxy,
        order_of_above hs.1 hs.2.1 (above_ab hs) x (mid x hx) y (mid y hy) hxy⟩⟩

end IGBlueprint.Lib.N29_5
