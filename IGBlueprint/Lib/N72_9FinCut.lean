import IGBlueprint.S72ConeData
import IGBlueprint.Lib.N57_2FinPhi
import IGBlueprint.Lib.N62_4OrderedSubarc
import IGBlueprint.Lib.N29_5FinPack
import IGBlueprint.Lib.N29_5FinOrd
import IGBlueprint.Lib.N37_4FinPsC
import IGBlueprint.Lib.N11_3FinStp
import IGBlueprint.Lib.N15_1Gaps

/-!
# Node 72.9: a bank in the logarithmic coordinate, extended to a line

`kp v`: the point of the cover with the logarithm `v`; `kv`: its inverse. `cut`: a simple curve from `0` which contains the beginning of a line
begins with it. `Ext`: the bank with the right real axis added is a proper line with the same beginning (`exists_ext`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N72_9Fin.Cut
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N57_2Fin (wp wp_ne wp_inj wp_cont wp_zero wp_tendsto wp_wc wc_wp wc_im wc_far half_wc)
open IGBlueprint.Lib.N59_2Fin (wc wc_pole continuousAt_wc)
open IGBlueprint.Lib.N29_1 (ProperLine)

/-- The point of the cover with the logarithm `v`. -/
def kp (v : ℂ) : Sph := wp (-Complex.I * v)
/-- The logarithm of a point of the cover. -/
def kv (x : Sph) : ℂ := Complex.I * wc x

theorem kp_ne (v : ℂ) : kp v ≠ pt 0 := wp_ne _
theorem kv_kp (v : ℂ) : kv (kp v) = v := by
  unfold kv kp; rw [wc_wp]; linear_combination -v * Complex.I_sq
theorem kp_kv {x : Sph} (h : x ≠ pt 0) : kp (kv x) = x := by
  unfold kv kp
  rw [show -Complex.I * (Complex.I * wc x) = wc x by linear_combination -(wc x) * Complex.I_sq, wp_wc h]
theorem kp_inj : Function.Injective kp := fun a b h => by rw [← kv_kp a, h, kv_kp]
theorem kp_cont : Continuous kp := wp_cont.comp (continuous_const.mul continuous_id)
theorem kv_cont {x : Sph} (h : x ≠ pt 0) : ContinuousAt kv x := continuousAt_const.mul (continuousAt_wc h)
theorem kp_zero : kp 0 = pole := by unfold kp; rw [mul_zero, wp_zero]
theorem kv_pole : kv pole = 0 := by rw [← kp_zero, kv_kp]
theorem kv_norm (x : Sph) : ‖kv x‖ = ‖wc x‖ := by unfold kv; rw [norm_mul, Complex.norm_I, one_mul]
theorem kv_re (x : Sph) : (kv x).re = -(wc x).im := by unfold kv; simp
theorem kv_re_le {x : Sph} (hx : x ≠ pt 0) (h : x ∈ closure half) : (kv x).re ≤ 0 := by
  rw [kv_re]; linarith [wc_im hx h]
theorem kv_re_lt {x : Sph} (h : x ∈ half) : (kv x).re < 0 := by rw [kv_re]; linarith [half_wc h]

/-- The coordinate of the cover is the variable `coverTurn`. -/
theorem kp_eq {v : ℂ} (hv : v ≠ 0) : kp v = pt (coverTurn v) := by
  unfold kp wp
  rw [N33_1Fin.exchange_pt (mul_ne_zero (neg_ne_zero.2 Complex.I_ne_zero) hv)]
  congr 1
  unfold coverTurn
  have := Complex.I_ne_zero
  field_simp
  linear_combination Complex.I_sq

theorem turn_kp (v : ℂ) : coverTurn (value (kp v)) = v := by
  rcases eq_or_ne v 0 with rfl | hv
  · rw [kp_zero]; show -Complex.I / 0 = 0; simp
  · rw [kp_eq hv]
    show -Complex.I / (-Complex.I / v) = v
    have := Complex.I_ne_zero
    field_simp

theorem packed_kp (v : ℂ) : ConeProfile.packedLog (kp v) = packed v := by
  unfold ConeProfile.packedLog; rw [ite_eq_right (kp_ne v), turn_kp]

theorem packed_inj {v w : ℂ} (h : packed v = packed w) : v = w :=
  N29_5Fin.pk_injective (OnePoint.coe_injective (by rwa [N29_5Fin.packed_eq, N29_5Fin.packed_eq] at h))

theorem proj_kp (v : ℂ) : coneProjection (kp v) = pt (Complex.exp v) := by
  show dilation (-1) (coverDisk Complex.I (kp v)) = _
  unfold coverDisk
  rw [ite_eq_right (kp_ne v), turn_kp]
  show pt (((-1 : ℝ) : ℂ) * _) = _
  have h : cis (2 * Complex.I.arg) = -1 := by
    rw [Complex.arg_I, show 2 * (π/2) = π by ring]; unfold cis; exact Complex.exp_pi_mul_I
  rw [h]; congr 1; push_cast; ring

/-- The beginning of a line, as a curve from the source. -/
def beg (ℓ : ℝ → ℂ) (T : ℝ) (t : ℝ) : Sph := if t ≤ 0 then pt 0 else kp (ℓ (T + Real.log t))

theorem kp_low {ℓ : ℝ → ℂ} (h : Tendsto (Complex.re ∘ ℓ) atBot atBot) : Tendsto (fun t => kp (ℓ t)) atBot (𝓝 (pt 0)) := by
  refine wp_tendsto ?_
  refine tendsto_atTop_mono (fun t => ?_) (tendsto_abs_atBot_atTop.comp h)
  rw [norm_mul, norm_neg, Complex.norm_I, one_mul]; exact Complex.abs_re_le_norm _

theorem beg_cont {ℓ : ℝ → ℂ} (h : ProperLine ℓ) (T : ℝ) : ContinuousOn (beg ℓ T) (Icc 0 1) := by
  intro t ht
  rcases ht.1.eq_or_lt with rfl | h0
  · show Tendsto _ _ (𝓝 (if (0:ℝ) ≤ 0 then pt 0 else _))
    rw [ite_eq_left le_rfl]
    have h2 : Tendsto (beg ℓ T) (𝓝[>] 0) (𝓝 (pt 0)) :=
      ((kp_low h.lo).comp (tendsto_atBot_add_const_left _ T Real.tendsto_log_nhdsGT_zero)).congr' (by
        filter_upwards [self_mem_nhdsWithin] with t ht; exact (ite_eq_right (not_le.2 ht)).symm)
    have h3 : Tendsto (beg ℓ T) (𝓝[≤] 0) (𝓝 (pt 0)) :=
      tendsto_const_nhds.congr' (by filter_upwards [self_mem_nhdsWithin] with t ht; exact (ite_eq_left ht).symm)
    have h4 := h3.sup h2
    rw [nhdsLE_sup_nhdsGT] at h4
    exact h4.mono_left nhdsWithin_le_nhds
  · refine ContinuousAt.continuousWithinAt ?_
    have h1 : ContinuousAt (fun t => kp (ℓ (T + Real.log t))) t :=
      (kp_cont.comp h.cont).continuousAt.comp (f := fun t => T + Real.log t) (continuousAt_const.add (Real.continuousAt_log h0.ne'))
    exact h1.congr (by filter_upwards [Ioi_mem_nhds h0] with u hu; exact (ite_eq_right (not_le.2 hu)).symm)

/-- **A simple curve from the source which contains the beginning of a line begins with it.** -/
theorem cut {X : Curve} (hX : X.Simple) (hs : X.start = pt 0) (hf : X.finish = pole) {ℓ : ℝ → ℂ} (h : ProperLine ℓ) {T : ℝ}
    (hre : ∀ t ≤ T, (ℓ t).re < 0) (hR : ∀ t ≤ T, kp (ℓ t) ∈ X.trace) :
    ∃ v ∈ Ioo (0 : ℝ) 1, X.run v = kp (ℓ T) ∧ X.run '' Ioc 0 v = (fun t => kp (ℓ t)) '' Iic T := by
  have hc := beg_cont h T
  have hlog : ∀ t ∈ Icc (0 : ℝ) 1, T + Real.log t ≤ T := fun t ht => by simpa using Real.log_nonpos ht.1 ht.2
  have hi : InjOn (beg ℓ T) (Icc 0 1) := by
    intro a ha b hb e
    simp only [beg] at e
    split_ifs at e with h1 h2 h2
    · exact (le_antisymm h1 ha.1).trans (le_antisymm h2 hb.1).symm
    · exact absurd e.symm (kp_ne _)
    · exact absurd e (kp_ne _)
    · exact Real.log_injOn_pos (not_le.1 h1) (not_le.1 h2) (add_left_cancel (h.inj (kp_inj e)))
  set d := Curve.ofFun (beg ℓ T) with hd
  have hdS : d.Simple := N11_3Fin.simple_ofFun hc hi
  have hdt : d.trace = insert (pt 0) ((fun t => kp (ℓ t)) '' Iic T) := by
    rw [hd, N5_2.trace_ofFun hc]
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      unfold beg
      split_ifs with h1
      · exact mem_insert _ _
      · exact Or.inr ⟨_, hlog t ht, rfl⟩
    · rintro (rfl | ⟨t, ht, rfl⟩)
      · exact ⟨0, ⟨le_rfl, zero_le_one⟩, ite_eq_left le_rfl⟩
      · refine ⟨Real.exp (t - T), ⟨(Real.exp_pos _).le, by rw [← Real.exp_zero]; exact Real.exp_le_exp.2 (sub_nonpos.2 ht)⟩, ?_⟩
        unfold beg
        rw [ite_eq_right (not_le.2 (Real.exp_pos _)), Real.log_exp, add_sub_cancel]
  have hsub : d.trace ⊆ X.trace := by
    rw [hdt]
    rintro _ (rfl | ⟨t, ht, rfl⟩)
    · rw [← hs]; exact ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
    · exact hR t ht
  have hd1 : d.finish = kp (ℓ T) := by
    rw [hd, N37_4Fin.finish_ofFun hc]; unfold beg; rw [ite_eq_right (by norm_num), Real.log_one, add_zero]
  have hd0 : d.start = pt 0 := by rw [hd, N4_3Rep.start_ofFun hc]; exact ite_eq_left le_rfl
  obtain ⟨v, hv, ev⟩ := hR T le_rfl
  have hv0 : v ≠ 0 := by rintro rfl; exact kp_ne _ (ev.symm.trans hs)
  have hv1 : v ≠ 1 := by
    rintro rfl
    have h1 := hre T le_rfl
    rw [kp_inj ((ev.symm.trans hf).trans kp_zero.symm)] at h1
    exact lt_irrefl _ h1
  have h0v := hv.1.lt_of_ne hv0.symm
  refine ⟨v, ⟨h0v, hv.2.lt_of_ne hv1⟩, ev, ?_⟩
  have h1 := N62_4.ordered_subarc_of_trace hX hdS hsub le_rfl h0v hv.2 (hs.trans hd0.symm) (ev.trans hd1.symm)
  have h2 := N15_1.trace_part X le_rfl hv.1 hv.2
  rw [h1, hdt] at h2
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩
    rcases h2.symm.subset ⟨t, ⟨ht.1.le, ht.2⟩, rfl⟩ with h3 | h3
    · exact absurd (hX ⟨ht.1.le, ht.2.trans hv.2⟩ ⟨le_rfl, zero_le_one⟩ (h3.trans hs.symm)) ht.1.ne'
    · exact h3
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨u, hu, e⟩ := h2.subset (Or.inr ⟨t, ht, rfl⟩)
    refine ⟨u, ⟨hu.1.lt_of_ne ?_, hu.2⟩, e⟩
    rintro rfl
    exact kp_ne _ (e.symm.trans hs)

/-- After any time a proper line is bounded on the left. -/
theorem re_low {f : ℝ → ℂ} (hf : ProperLine f) (T : ℝ) : ∃ M : ℝ, ∀ t ≥ T, M ≤ (f t).re := by
  obtain ⟨S, hS⟩ := eventually_atTop.1 (hf.hi.eventually (eventually_ge_atTop 0))
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := T) (b := S)).bddBelow_image (Complex.continuous_re.comp hf.cont).continuousOn
  refine ⟨min M 0, fun t ht => ?_⟩
  rcases le_total t S with h | h
  · exact (min_le_left _ _).trans (hM ⟨t, ⟨ht, h⟩, rfl⟩)
  · exact (min_le_right _ _).trans (hS t h)

/-- The curve in the logarithmic coordinate, with the right real axis, and with the beginning of the line. -/
def ext (X : Curve) (ℓ : ℝ → ℂ) (T v : ℝ) (t : ℝ) : ℂ :=
  if t ≤ T then ℓ t else if t ≤ T + 1 then kv (X.run (v + max 0 (min 1 (t - T)) * (1 - v))) else ((t - T - 1 : ℝ) : ℂ)

/-- **The extended bank is a proper line.** -/
theorem exists_ext {X : Curve} (hX : X.Simple) (hs : X.start = pt 0) (hf : X.finish = pole) (hc : X.trace ⊆ closure half)
    {ℓ : ℝ → ℂ} (h : ProperLine ℓ) {T v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1) (ev : X.run v = kp (ℓ T))
    (hcut : X.run '' Ioc 0 v = (fun t => kp (ℓ t)) '' Iic T) :
    ∃ L : ℝ → ℂ, ProperLine L ∧ (∀ t ≤ T, L t = ℓ t) ∧ (∀ t ∈ Ioc (0 : ℝ) 1, kv (X.run t) ∈ range L) ∧
      ∀ t, (∃ a ∈ Ioc (0 : ℝ) 1, L t = kv (X.run a)) ∨ ∃ a : ℝ, 0 ≤ a ∧ L t = a := by
  have hv1 : 0 < 1 - v := sub_pos.2 hv.2
  set σ : ℝ → ℝ := fun t => v + max 0 (min 1 (t - T)) * (1 - v) with hσ
  have hσc : Continuous σ := by fun_prop
  have hσm : ∀ t, σ t ∈ Icc v 1 := fun t => by
    have h1 : 0 ≤ max 0 (min 1 (t - T)) := le_max_left _ _
    have h2 : max 0 (min 1 (t - T)) ≤ 1 := max_le zero_le_one (min_le_left _ _)
    exact ⟨by simp only [hσ]; nlinarith, by simp only [hσ]; nlinarith⟩
  have hσe : ∀ t, T ≤ t → t ≤ T + 1 → σ t = v + (t - T) * (1 - v) := fun t h1 h2 => by
    simp only [hσ]; rw [min_eq_right (by linarith), max_eq_right (by linarith)]
  have hX0 : ∀ t ∈ Ioc (0 : ℝ) 1, X.run t ≠ pt 0 := fun t ht e =>
    ht.1.ne' (hX ⟨ht.1.le, ht.2⟩ ⟨le_rfl, zero_le_one⟩ (e.trans hs.symm))
  have hσ0 : ∀ t, σ t ∈ Ioc (0 : ℝ) 1 := fun t => ⟨hv.1.trans_le (hσm t).1, (hσm t).2⟩
  have hmc : Continuous fun t => kv (X.run (σ t)) := continuous_iff_continuousAt.2 fun t =>
    (kv_cont (hX0 _ (hσ0 t))).comp (f := fun t => X.run (σ t)) ((N17_2Window.continuous_run X).comp hσc).continuousAt
  have hLc : Continuous (ext X ℓ T v) := by
    refine Continuous.if_le h.cont (Continuous.if_le hmc (by fun_prop) continuous_id continuous_const fun t ht => ?_)
      continuous_id continuous_const fun t ht => ?_
    · have h1 : σ t = 1 := by rw [hσe t (by linarith) ht.le, ht]; ring
      show kv (X.run (σ t)) = _
      rw [h1]
      show kv X.finish = _
      rw [hf, kv_pole, ht]; simp
    · have h1 : σ t = v := by rw [hσe t ht.ge (by linarith), ht]; ring
      rw [ite_eq_left (by linarith)]
      show _ = kv (X.run (σ t))
      rw [h1, ev, kv_kp, ht]
  have hre : ∀ a ∈ Ioc (0 : ℝ) 1, (kv (X.run a)).re ≤ 0 := fun a ha => kv_re_le (hX0 a ha) (hc ⟨a, ⟨ha.1.le, ha.2⟩, rfl⟩)
  have h1 : ∀ t ≤ T, ext X ℓ T v t = ℓ t := fun t ht => ite_eq_left ht
  have h2 : ∀ t, T < t → t ≤ T + 1 → ext X ℓ T v t = kv (X.run (σ t)) := fun t a b => by
    unfold ext; rw [ite_eq_right (not_le.2 a), ite_eq_left b]
  have h3 : ∀ t, T + 1 < t → ext X ℓ T v t = ((t - T - 1 : ℝ) : ℂ) := fun t a => by
    unfold ext; rw [ite_eq_right (by linarith), ite_eq_right (not_le.2 a)]
  have hP : ∀ t ≤ T, ∃ a ∈ Ioc (0 : ℝ) v, ℓ t = kv (X.run a) := fun t ht => by
    obtain ⟨a, ha, e⟩ := hcut.symm.subset ⟨t, ht, rfl⟩
    exact ⟨a, ha, by rw [e, kv_kp]⟩
  have hQ : ∀ t, T < t → t ≤ T + 1 → v < σ t := fun t a b => by
    rw [hσe t a.le b]; nlinarith [mul_pos (sub_pos.2 a) hv1]
  have hin : ∀ a ∈ Ioc (0 : ℝ) 1, ∀ b ∈ Ioc (0 : ℝ) 1, kv (X.run a) = kv (X.run b) → a = b := fun a ha b hb e =>
    hX ⟨ha.1.le, ha.2⟩ ⟨hb.1.le, hb.2⟩ (by rw [← kp_kv (hX0 a ha), e, kp_kv (hX0 b hb)])
  -- the parameter of a point of the bank
  have hcls : ∀ t, t ≤ T + 1 → ∃ a ∈ Ioc (0 : ℝ) 1, ext X ℓ T v t = kv (X.run a) := fun t ht => by
    rcases le_or_gt t T with h4 | h4
    · obtain ⟨a, ha, e⟩ := hP t h4
      exact ⟨a, ⟨ha.1, ha.2.trans hv.2.le⟩, by rw [h1 t h4, e]⟩
    · exact ⟨σ t, hσ0 t, h2 t h4 ht⟩
  have hinj : ∀ s t, s < t → ext X ℓ T v s ≠ ext X ℓ T v t := fun s t hst e => by
    rcases le_or_gt t (T + 1) with ht | ht
    · rcases le_or_gt t T with ht' | ht'
      · rw [h1 t ht', h1 s (hst.le.trans ht')] at e; exact hst.ne (h.inj e)
      · rw [h2 t ht' ht] at e
        rcases le_or_gt s T with hs' | hs'
        · obtain ⟨a, ha, e'⟩ := hP s hs'
          rw [h1 s hs', e'] at e
          have := hin a ⟨ha.1, ha.2.trans hv.2.le⟩ _ (hσ0 t) e
          linarith [ha.2, hQ t ht' ht]
        · rw [h2 s hs' (hst.le.trans ht)] at e
          have h4 := hin _ (hσ0 s) _ (hσ0 t) e
          rw [hσe s hs'.le (hst.le.trans ht), hσe t ht'.le ht] at h4
          nlinarith [mul_pos (sub_pos.2 hst) hv1]
    · rcases le_or_gt s (T + 1) with hs' | hs'
      · obtain ⟨a, ha, e'⟩ := hcls s hs'
        have h4 := hre a ha
        rw [← e', e, h3 t ht, Complex.ofReal_re] at h4
        linarith
      · rw [h3 s hs', h3 t ht] at e
        have : s - T - 1 = t - T - 1 := by exact_mod_cast e
        linarith
  refine ⟨ext X ℓ T v, ⟨hLc, fun s t e => ?_, ?_, ?_⟩, h1, fun a ha => ?_, fun t => ?_⟩
  · rcases lt_trichotomy s t with h4 | h4 | h4
    · exact absurd e (hinj s t h4)
    · exact h4
    · exact absurd e.symm (hinj t s h4)
  · refine h.lo.congr' ?_
    filter_upwards [eventually_le_atBot T] with t ht
    show _ = (ext X ℓ T v t).re
    rw [h1 t ht]; rfl
  · refine (tendsto_atTop_add_const_right _ (-(T + 1)) tendsto_id).congr' ?_
    filter_upwards [eventually_gt_atTop (T + 1)] with t ht
    show _ = (ext X ℓ T v t).re
    rw [h3 t ht, Complex.ofReal_re]; simp only [id]; ring
  · rcases le_or_gt a v with h4 | h4
    · obtain ⟨t, ht, e⟩ := hcut.subset ⟨a, ⟨ha.1, h4⟩, rfl⟩
      exact ⟨t, by rw [h1 t ht, ← e, kv_kp]⟩
    · refine ⟨T + (a - v) / (1 - v), ?_⟩
      have h5 : 0 < (a - v) / (1 - v) := div_pos (sub_pos.2 h4) hv1
      have h6 : (a - v) / (1 - v) ≤ 1 := (div_le_one hv1).2 (by linarith [ha.2])
      rw [h2 _ (by linarith) (by linarith), hσe _ (by linarith) (by linarith)]
      congr 2
      field_simp; ring
  · rcases le_or_gt t (T + 1) with ht | ht
    · exact Or.inl (hcls t ht)
    · exact Or.inr ⟨t - T - 1, by linarith, h3 t ht⟩

end IGBlueprint.Lib.N72_9Fin.Cut
