import IGBlueprint.Lib.N77_4StubCurve
import IGBlueprint.Lib.CurveBorel

/-! Node 77.4, first half, clause (a): nearby curves which keep the stubs have nearby lines, so the
level drop of the lines is a level drop of the curves. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric
open InteractingSLE IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.CurveBorel
open IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5 IGBlueprint.Lib.N34_4 IGBlueprint.Lib.N77_4
open IGBlueprint.Lib.N62_7Fin (Clk Clocked)
open IGBlueprint.Lib.N29_5Fin (Below below_of_up)
open scoped Real

namespace IGBlueprint.Lib.N77_4S

/-! ### Changes of clock -/

theorem proper_clock {f : ℝ → ℂ} (hf : ProperLine f) (χ : ℝ ≃o ℝ) :
    ProperLine (fun t => f (χ t)) :=
  ⟨hf.cont.comp χ.continuous, hf.inj.comp χ.injective, hf.lo.comp χ.tendsto_atBot,
    hf.hi.comp χ.tendsto_atTop⟩

theorem above_range {f f' g g' : ℝ → ℂ} (h1 : range f = range f') (h2 : range g = range g')
    (h : Above f' g') : Above f g := by
  have e : upSet f = upSet f' := by
    unfold upSet
    rw [h1]
  show range g ⊆ closure (upSet f)
  rw [h2, e]
  exact h

theorem nshare_range {f f' g g' : ℝ → ℂ} (pf : ProperLine f) (pf' : ProperLine f')
    (h1 : range f = range f') (h2 : range g = range g') (n : ¬Shares f' g') : ¬Shares f g := by
  rintro ⟨s, t, hst, h⟩
  obtain ⟨c, d, hcd, e⟩ := arc_of_sub pf' pf hst (h1 ▸ image_subset_range _ _)
  exact n ⟨c, d, hcd, by rw [e, ← h2]; exact h⟩

theorem range_ut_congr {f g : ℝ → ℂ} (h : range f = range g) (i : ℤ) :
    range (ut f i) = range (ut g i) := by
  ext z
  rw [mem_ut, mem_ut, h]

theorem sw_clock {u v : ℝ → ℂ} (W : SW u v) (χ χ' : ℝ ≃o ℝ) :
    SW (fun t => u (χ t)) (fun t => v (χ' t)) := by
  have pu := proper_clock W.U χ
  have pv := proper_clock W.V χ'
  have ru : range (fun t => u (χ t)) = range u := χ.surjective.range_comp u
  have rv : range (fun t => v (χ' t)) = range v := χ'.surjective.range_comp v
  refine ⟨pu, pv, above_range ru rv W.uv, above_range rv (range_ut_congr ru 1) W.vu,
    nshare_range pu W.U ru rv W.n1,
    nshare_range (proper_ut pu 1) (proper_ut W.U 1) (range_ut_congr ru 1) rv W.n2⟩

theorem sw_turn {u v : ℝ → ℂ} (W : SW u v) (k : ℤ) : SW (ut u k) (ut v k) := by
  refine ⟨proper_ut W.U k, proper_ut W.V k, W.uvj k, ?_, ?_, ?_⟩
  · rw [ut_ut]
    have := W.vuj (k + 1)
    rwa [add_sub_cancel_right] at this
  · rintro ⟨s, t, hst, h⟩
    refine W.n1 ⟨s, t, hst, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    have := mem_ut.1 (h ⟨y, hy, rfl⟩)
    simpa only [ut, add_sub_cancel_right] using this
  · rintro ⟨s, t, hst, h⟩
    refine W.n2 ⟨s, t, hst, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    rw [ut_ut] at h
    have := mem_ut.1 (h ⟨y, hy, rfl⟩)
    have e : ut u (k + 1) y - turn k = ut u 1 y := by
      simp only [ut, turn_add]; ring
    rwa [e] at this

theorem isoOf {φ : ℝ → ℝ} (h : Clk φ) (hs : StrictMonoOn φ (Icc 0 1)) :
    ∃ e : unitInterval ≃o unitInterval, ∀ r : unitInterval, (e r : ℝ) = φ r := by
  let f : unitInterval → unitInterval := fun r => ⟨φ r, h.maps r.2⟩
  have fs : StrictMono f := fun a b hab => hs a.2 b.2 hab
  have fo : Function.Surjective f := fun y => by
    obtain ⟨x, hx, e⟩ := h.surj y.2
    exact ⟨⟨x, hx⟩, Subtype.ext e⟩
  exact ⟨fs.orderIsoOfSurjective f fo, fun r => rfl⟩

theorem clockIso {u : ℝ → ℂ} (hu : ProperLine u) :
    ∃ e : unitInterval ≃o unitInterval, ∀ r : unitInterval, (cv u).run (e r) = proj u r := by
  obtain ⟨ψ, hψc, ψs, -, -, hψ⟩ := clock hu
  obtain ⟨e, he⟩ := isoOf hψc ψs
  refine ⟨e, fun r => ?_⟩
  rw [he r]
  exact hψ.run r r.2

theorem cv_clock {f : ℝ → ℂ} (hf : ProperLine f) (χ : ℝ ≃o ℝ) : cv (fun t => f (χ t)) = cv f := by
  unfold cv
  set τ : ℝ → ℝ := fun r => logistic (χ (logit r)) with hτ
  set σ : ℝ → ℝ := fun r => if r ≤ 0 then 0 else if 1 ≤ r then 1 else τ r with hσ
  have inner : ∀ r ∈ Ioo (0 : ℝ) 1, σ r = τ r := fun r hr => by
    simp only [hσ, if_neg (not_le.2 hr.1), if_neg (not_le.2 hr.2)]
  have s0 : σ 0 = 0 := by simp only [hσ, if_pos le_rfl]
  have s1 : σ 1 = 1 := by simp only [hσ, if_neg (not_le.2 (zero_lt_one' ℝ)), if_pos le_rfl]
  have σc : Clk σ := by
    have m : MapsTo σ (Icc 0 1) (Icc 0 1) := fun r hr => by
      rcases icc_cases hr with h | h | h
      · rw [h, s0]; exact ⟨le_rfl, zero_le_one⟩
      · rw [h, s1]; exact ⟨zero_le_one, le_rfl⟩
      · rw [inner r h]; exact lg _
    have mono : MonotoneOn σ (Icc 0 1) := by
      intro y hy z hz hyz
      rcases icc_cases hy with h | h | h
      · rw [h, s0]; exact (m hz).1
      · rcases eq_or_lt_of_le hyz with e | e
        · rw [e]
        · exact absurd (h ▸ e) (not_lt.2 hz.2)
      rcases icc_cases hz with h' | h' | h'
      · exact absurd (h' ▸ hyz) (not_le.2 h.1)
      · rw [h', s1]; exact (m hy).2
      rw [inner y h, inner z h']
      refine strictMono_logistic.monotone (χ.monotone ?_)
      rcases eq_or_lt_of_le hyz with e | e
      · rw [e]
      · refine (strictMono_logistic.lt_iff_lt.1 ?_).le
        rw [logistic_logit h, logistic_logit h']
        exact e
    refine ⟨mono, m, fun y hy => ?_⟩
    rcases icc_cases hy with h | h | h
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, h ▸ s0⟩
    · exact ⟨1, ⟨zero_le_one, le_rfl⟩, h ▸ s1⟩
    · set r := logistic (χ.symm (logit y)) with hr
      refine ⟨r, lg _, ?_⟩
      rw [inner r (logistic_mem _)]
      show logistic (χ (logit r)) = y
      rw [hr, logit_logistic, OrderIso.apply_symm_apply, logistic_logit h]
  refine N62_7Fin.ofFun_reparam (cont_proj hf) σc fun r hr => ?_
  rcases icc_cases hr with h | h | h
  · rw [h, s0, proj_zero, proj_zero]
  · rw [h, s1, proj_one, proj_one]
  · rw [inner r h, proj_mem _ (logistic_mem _), logit_logistic, proj_mem _ h]

/-! ### Two lines with the same stub -/

theorem proj_strict {u : ℝ → ℂ} (hu : ProperLine u) :
    ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∃ c ∈ Icc a b, proj u c ≠ proj u a := by
  intro a b ha hab hb
  by_contra c
  push Not at c
  have hsub : Ioo a b ⊆ Ioo (0 : ℝ) 1 := fun w hw =>
    ⟨ha.trans_lt hw.1, hw.2.trans_le hb⟩
  set f : ℝ → ℂ := fun w => u (logit w) with hf
  have hinj : InjOn f (Ioo a b) := fun y hy z hz h => by
    have := hu.inj h
    rw [← logistic_logit (hsub hy), ← logistic_logit (hsub hz), this]
  have hcount : (f '' Ioo a b).Countable := by
    obtain ⟨m, hm⟩ := exists_between hab
    refine (countable_range fun n : ℤ => f m + turn n).mono ?_
    rintro _ ⟨w, hw, rfl⟩
    have h1 : proj u w = proj u m := by
      rw [c w (Ioo_subset_Icc_self hw), c m (Ioo_subset_Icc_self hm)]
    rw [proj_mem _ (hsub hw), proj_mem _ (hsub hm)] at h1
    obtain ⟨n, hn⟩ := pt_exp_eq h1
    exact ⟨n, hn.symm⟩
  have : (Ioo a b).Countable := (mapsTo_image f _).countable_of_injOn hinj hcount
  exact absurd (Cardinal.Real.Ioo_countable_iff.1 this) (not_le.2 hab)

theorem piece_strict {u : ℝ → ℂ} (hu : ProperLine u) {c d : ℝ} (hc : 0 ≤ c) (hd : 0 < d)
    (hcd : c + d ≤ 1) : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
      ∃ x ∈ Icc a b, proj u (c + d * x) ≠ proj u (c + d * a) := by
  intro a b ha hab hb
  obtain ⟨x, hx, ne⟩ := proj_strict hu (c + d * a) (c + d * b)
    (add_nonneg hc (mul_nonneg hd.le ha)) (by nlinarith) (by nlinarith)
  have e : c + d * ((x - c) / d) = x := by
    rw [mul_div_cancel₀ _ hd.ne']
    ring
  refine ⟨(x - c) / d, ⟨?_, ?_⟩, by rwa [e]⟩
  · rw [le_div_iff₀ hd]
    linarith [hx.1, mul_comm a d]
  · rw [div_le_iff₀ hd]
    linarith [hx.2, mul_comm b d]

theorem same_curve {F1 F2 : ℝ → Sph} (c1 : ContinuousOn F1 (Icc 0 1))
    (c2 : ContinuousOn F2 (Icc 0 1))
    (n1 : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∃ c ∈ Icc a b, F1 c ≠ F1 a)
    (n2 : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∃ c ∈ Icc a b, F2 c ≠ F2 a)
    (e : Curve.ofFun F1 = Curve.ofFun F2) :
    ∃ τ : unitInterval ≃o unitInterval, ∀ r : unitInterval, F2 (τ r) = F1 r := by
  obtain ⟨φ1, h1⟩ := N62_7Fin.exists_clocked c1
  obtain ⟨φ2, h2⟩ := N62_7Fin.exists_clocked c2
  obtain ⟨e1, he1⟩ := isoOf h1.toClk (h1.strict n1)
  obtain ⟨e2, he2⟩ := isoOf h2.toClk (h2.strict n2)
  refine ⟨e1.trans e2.symm, fun r => ?_⟩
  set s := (e1.trans e2.symm) r with hs
  have es : e2 s = e1 r := by
    rw [hs]
    simp
  have a := h1.run r r.2
  have b := h2.run s s.2
  rw [← he1] at a
  rw [← he2, es, ← e] at b
  rw [← b, a]

theorem iso_ends (τ : unitInterval ≃o unitInterval) : τ 0 = 0 ∧ τ 1 = 1 :=
  ⟨le_antisymm (by
      have := τ.monotone (unitInterval.nonneg' (t := τ.symm 0))
      rwa [τ.apply_symm_apply] at this) unitInterval.nonneg',
    le_antisymm unitInterval.le_one' (by
      have := τ.monotone (unitInterval.le_one' (t := τ.symm 1))
      rwa [τ.apply_symm_apply] at this)⟩

theorem init_rel {f g : ℝ → ℂ} (hf : ProperLine f) (hg : ProperLine g) {p p0 : ℝ}
    (e : (Curve.ofFun fun r => proj f (logistic p * r)) =
      Curve.ofFun fun r => proj g (logistic p0 * r)) :
    ∃ χ : ℝ → ℝ, StrictMonoOn χ (Iic p) ∧ χ p = p0 ∧ SurjOn χ (Iic p) (Iic p0) ∧
      ∀ s ≤ p, cexp (g (χ s)) = cexp (f s) := by
  set a := logistic p with ha
  set b := logistic p0 with hb
  have am := logistic_mem p
  have bm := logistic_mem p0
  rw [← ha] at am
  rw [← hb] at bm
  have n1 := piece_strict hf (c := 0) (d := a) le_rfl am.1 (by linarith [am.2])
  have n2 := piece_strict hg (c := 0) (d := b) le_rfl bm.1 (by linarith [bm.2])
  simp only [zero_add] at n1 n2
  obtain ⟨τ, hτ⟩ := same_curve (cont_init hf (lg p)) (cont_init hg (lg p0)) n1 n2 e
  obtain ⟨τ0, τ1⟩ := iso_ends τ
  set T : ℝ → ℝ := fun r => (τ (projIcc (0 : ℝ) 1 zero_le_one r) : ℝ) with hT
  have Tv : ∀ r : ℝ, ∀ hr : r ∈ Icc (0 : ℝ) 1, T r = τ ⟨r, hr⟩ := fun r hr => by
    rw [hT]
    simp only [projIcc_of_mem zero_le_one hr]
  have dom : ∀ s ≤ p, logistic s / a ∈ Ioc (0 : ℝ) 1 := fun s hs =>
    ⟨div_pos (logistic_mem s).1 am.1,
      (div_le_one am.1).2 (strictMono_logistic.monotone hs)⟩
  have Tpos : ∀ r ∈ Ioc (0 : ℝ) 1, T r ∈ Ioc (0 : ℝ) 1 := fun r hr => by
    have m := Ioc_subset_Icc_self hr
    rw [Tv r m]
    refine ⟨?_, (τ _).2.2⟩
    have : τ 0 < τ ⟨r, m⟩ := τ.strictMono (show (0 : unitInterval) < ⟨r, m⟩ from hr.1)
    rw [τ0] at this
    exact this
  have val : ∀ s ≤ p, b * T (logistic s / a) ∈ Ioo (0 : ℝ) 1 := fun s hs => by
    have t := Tpos _ (dom s hs)
    exact ⟨mul_pos bm.1 t.1, lt_of_le_of_lt (mul_le_of_le_one_right bm.1.le t.2) bm.2⟩
  set χ : ℝ → ℝ := fun s => logit (b * T (logistic s / a)) with hχ
  have lχ : ∀ s ≤ p, logistic (χ s) = b * T (logistic s / a) := fun s hs =>
    logistic_logit (val s hs)
  have mono : StrictMonoOn χ (Iic p) := by
    intro x hx y hy hxy
    refine strictMono_logistic.lt_iff_lt.1 ?_
    rw [lχ x hx, lχ y hy]
    refine mul_lt_mul_of_pos_left ?_ bm.1
    have mx := Ioc_subset_Icc_self (dom x hx)
    have my := Ioc_subset_Icc_self (dom y hy)
    rw [Tv _ mx, Tv _ my]
    exact τ.strictMono (show (⟨_, mx⟩ : unitInterval) < ⟨_, my⟩ from
      div_lt_div_of_pos_right (strictMono_logistic hxy) am.1)
  refine ⟨χ, mono, ?_, ?_, ?_⟩
  · have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have t1 : T 1 = 1 := by
      rw [Tv 1 m1]
      show ((τ 1 : unitInterval) : ℝ) = 1
      rw [τ1]
      rfl
    show logit (b * T (logistic p / a)) = p0
    rw [← ha, div_self am.1.ne', t1, mul_one, hb, logit_logistic]
  · intro y hy
    have yb : logistic y / b ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (logistic_mem y).1.le bm.1.le,
        (div_le_one bm.1).2 (strictMono_logistic.monotone hy)⟩
    set r := τ.symm ⟨_, yb⟩ with hr
    have rpos : (0 : ℝ) < r := by
      have h0 : (0 : unitInterval) < ⟨_, yb⟩ := div_pos (logistic_mem y).1 bm.1
      have := τ.symm.strictMono h0
      rw [show τ.symm 0 = 0 by rw [τ.symm_apply_eq, τ0]] at this
      exact this
    have ar : a * (r : ℝ) ∈ Ioo (0 : ℝ) 1 :=
      ⟨mul_pos am.1 rpos, lt_of_le_of_lt (mul_le_of_le_one_right am.1.le r.2.2) am.2⟩
    set s := logit (a * r) with hs
    have ls : logistic s = a * r := logistic_logit ar
    have sp : s ≤ p := by
      refine strictMono_logistic.le_iff_le.1 ?_
      rw [ls, ← ha]
      exact mul_le_of_le_one_right am.1.le r.2.2
    refine ⟨s, sp, strictMono_logistic.injective ?_⟩
    rw [lχ s sp, ls, mul_div_cancel_left₀ _ am.1.ne', Tv _ r.2]
    have : τ ⟨(r : ℝ), r.2⟩ = ⟨_, yb⟩ := by
      rw [Subtype.coe_eta, hr, τ.apply_symm_apply]
    rw [this]
    show b * (logistic y / b) = logistic y
    rw [mul_div_cancel₀ _ bm.1.ne']
  · intro s hs
    have d := Ioc_subset_Icc_self (dom s hs)
    have h := hτ ⟨_, d⟩
    rw [← Tv _ d] at h
    simp only at h
    rw [mul_div_cancel₀ _ am.1.ne', proj_mem _ (logistic_mem s), proj_mem _ (val s hs),
      logit_logistic] at h
    exact OnePoint.coe_injective h

theorem fin_rel {f g : ℝ → ℂ} (hf : ProperLine f) (hg : ProperLine g) {q q0 : ℝ}
    (e : (Curve.ofFun fun r => proj f (logistic q + (1 - logistic q) * r)) =
      Curve.ofFun fun r => proj g (logistic q0 + (1 - logistic q0) * r)) :
    ∃ χ : ℝ → ℝ, StrictMonoOn χ (Ici q) ∧ χ q = q0 ∧ SurjOn χ (Ici q) (Ici q0) ∧
      ∀ s, q ≤ s → cexp (g (χ s)) = cexp (f s) := by
  set a := logistic q with ha
  set b := logistic q0 with hb
  have am := logistic_mem q
  have bm := logistic_mem q0
  rw [← ha] at am
  rw [← hb] at bm
  have a1 : 0 < 1 - a := by linarith [am.2]
  have b1 : 0 < 1 - b := by linarith [bm.2]
  have n1 := piece_strict hf (c := a) (d := 1 - a) am.1.le a1 (by linarith)
  have n2 := piece_strict hg (c := b) (d := 1 - b) bm.1.le b1 (by linarith)
  obtain ⟨τ, hτ⟩ := same_curve (cont_fin hf (lg q)) (cont_fin hg (lg q0)) n1 n2 e
  obtain ⟨τ0, τ1⟩ := iso_ends τ
  set T : ℝ → ℝ := fun r => (τ (projIcc (0 : ℝ) 1 zero_le_one r) : ℝ) with hT
  have Tv : ∀ r : ℝ, ∀ hr : r ∈ Icc (0 : ℝ) 1, T r = τ ⟨r, hr⟩ := fun r hr => by
    rw [hT]
    simp only [projIcc_of_mem zero_le_one hr]
  have dom : ∀ s, q ≤ s → (logistic s - a) / (1 - a) ∈ Ico (0 : ℝ) 1 := fun s hs =>
    ⟨div_nonneg (sub_nonneg.2 (strictMono_logistic.monotone hs)) a1.le,
      (div_lt_one a1).2 (by linarith [(logistic_mem s).2])⟩
  have Tlt : ∀ r ∈ Ico (0 : ℝ) 1, T r ∈ Ico (0 : ℝ) 1 := fun r hr => by
    have m := Ico_subset_Icc_self hr
    rw [Tv r m]
    refine ⟨(τ _).2.1, ?_⟩
    have : τ ⟨r, m⟩ < τ 1 := τ.strictMono (show (⟨r, m⟩ : unitInterval) < 1 from hr.2)
    rw [τ1] at this
    exact this
  have val : ∀ s, q ≤ s → b + (1 - b) * T ((logistic s - a) / (1 - a)) ∈ Ioo (0 : ℝ) 1 := by
    intro s hs
    have t := Tlt _ (dom s hs)
    exact ⟨by nlinarith [t.1, bm.1], by nlinarith [t.2, bm.1]⟩
  set χ : ℝ → ℝ := fun s => logit (b + (1 - b) * T ((logistic s - a) / (1 - a))) with hχ
  have lχ : ∀ s, q ≤ s → logistic (χ s) = b + (1 - b) * T ((logistic s - a) / (1 - a)) :=
    fun s hs => logistic_logit (val s hs)
  have mono : StrictMonoOn χ (Ici q) := by
    intro x hx y hy hxy
    refine strictMono_logistic.lt_iff_lt.1 ?_
    rw [lχ x hx, lχ y hy]
    have mx := Ico_subset_Icc_self (dom x hx)
    have my := Ico_subset_Icc_self (dom y hy)
    have : T ((logistic x - a) / (1 - a)) < T ((logistic y - a) / (1 - a)) := by
      rw [Tv _ mx, Tv _ my]
      exact τ.strictMono (show (⟨_, mx⟩ : unitInterval) < ⟨_, my⟩ from
        div_lt_div_of_pos_right (sub_lt_sub_right (strictMono_logistic hxy) _) a1)
    nlinarith
  refine ⟨χ, mono, ?_, ?_, ?_⟩
  · have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have t0 : T 0 = 0 := by
      rw [Tv 0 m0]
      show ((τ 0 : unitInterval) : ℝ) = 0
      rw [τ0]
      rfl
    show logit (b + (1 - b) * T ((logistic q - a) / (1 - a))) = q0
    rw [← ha, sub_self, zero_div, t0, mul_zero, add_zero, hb, logit_logistic]
  · intro y hy
    have by' : b ≤ logistic y := strictMono_logistic.monotone hy
    have yb : (logistic y - b) / (1 - b) ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.2 by') b1.le,
        (div_le_one b1).2 (by linarith [(logistic_mem y).2])⟩
    set r := τ.symm ⟨_, yb⟩ with hr
    have rlt : (r : ℝ) < 1 := by
      have h1 : (⟨_, yb⟩ : unitInterval) < 1 :=
        show (logistic y - b) / (1 - b) < 1 from
          (div_lt_one b1).2 (by linarith [(logistic_mem y).2])
      have := τ.symm.strictMono h1
      rw [show τ.symm 1 = 1 by rw [τ.symm_apply_eq, τ1]] at this
      exact this
    have ar : a + (1 - a) * (r : ℝ) ∈ Ioo (0 : ℝ) 1 :=
      ⟨by nlinarith [r.2.1, am.1], by nlinarith [am.1]⟩
    set s := logit (a + (1 - a) * r) with hs
    have ls : logistic s = a + (1 - a) * r := logistic_logit ar
    have sq : q ≤ s := by
      refine strictMono_logistic.le_iff_le.1 ?_
      rw [ls, ← ha]
      nlinarith [r.2.1]
    refine ⟨s, sq, strictMono_logistic.injective ?_⟩
    have ea : (logistic s - a) / (1 - a) = r := by
      rw [ls, add_sub_cancel_left, mul_div_cancel_left₀ _ a1.ne']
    rw [lχ s sq, ea, Tv _ r.2]
    have : τ ⟨(r : ℝ), r.2⟩ = ⟨_, yb⟩ := by
      rw [Subtype.coe_eta, hr, τ.apply_symm_apply]
    rw [this]
    show b + (1 - b) * ((logistic y - b) / (1 - b)) = logistic y
    rw [mul_div_cancel₀ _ b1.ne']
    ring
  · intro s hs
    have d := Ico_subset_Icc_self (dom s hs)
    have h := hτ ⟨_, d⟩
    rw [← Tv _ d] at h
    simp only at h
    rw [mul_div_cancel₀ _ a1.ne', add_sub_cancel, proj_mem _ (logistic_mem s),
      proj_mem _ (val s hs), logit_logistic] at h
    exact OnePoint.coe_injective h

theorem glue {p q p0 q0 : ℝ} (pq : p < q) (pq0 : p0 < q0) {χ1 χ2 : ℝ → ℝ}
    (s1 : StrictMonoOn χ1 (Iic p)) (e1 : χ1 p = p0) (o1 : SurjOn χ1 (Iic p) (Iic p0))
    (s2 : StrictMonoOn χ2 (Ici q)) (e2 : χ2 q = q0) (o2 : SurjOn χ2 (Ici q) (Ici q0)) :
    ∃ θ : ℝ ≃o ℝ, EqOn θ χ1 (Iic p) ∧ EqOn θ χ2 (Ici q) := by
  set mid : ℝ → ℝ := fun s => p0 + (s - p) * ((q0 - p0) / (q - p)) with hmid
  set θ : ℝ → ℝ := fun s => if s ≤ p then χ1 s else if q ≤ s then χ2 s else mid s with hθ
  have c : 0 < (q0 - p0) / (q - p) := div_pos (sub_pos.2 pq0) (sub_pos.2 pq)
  have mp : mid p = p0 := by simp [hmid]
  have mq : mid q = q0 := by
    simp only [hmid]
    rw [mul_div_cancel₀ _ (sub_pos.2 pq).ne']
    ring
  have ms : StrictMono mid := fun x y h => by
    simp only [hmid]
    have := mul_lt_mul_of_pos_right (sub_lt_sub_right h p) c
    linarith
  have h1 : EqOn θ χ1 (Iic p) := fun s hs => if_pos hs
  have h2 : EqOn θ χ2 (Ici q) := fun s hs => by
    simp only [hθ, if_neg (not_le.2 (pq.trans_le hs)), if_pos (show q ≤ s from hs)]
  have h3 : EqOn θ mid (Icc p q) := fun s hs => by
    rcases eq_or_lt_of_le hs.1 with h | h
    · rw [← h, h1 (self_mem_Iic), e1, mp]
    rcases eq_or_lt_of_le hs.2 with h' | h'
    · rw [h', h2 (self_mem_Ici), e2, mq]
    simp only [hθ, if_neg (not_le.2 h), if_neg (not_le.2 h')]
  have S1 : StrictMonoOn θ (Iic p) := s1.congr h1.symm
  have S2 : StrictMonoOn θ (Ici q) := s2.congr h2.symm
  have S3 : StrictMonoOn θ (Icc p q) := (ms.strictMonoOn _).congr h3.symm
  have S4 : StrictMonoOn θ (Ici p) := by
    have := S3.union S2 (isGreatest_Icc pq.le) isLeast_Ici
    rwa [Icc_union_Ici_eq_Ici pq.le] at this
  have S : StrictMono θ := S1.Iic_union_Ici S4
  have O : Function.Surjective θ := fun y => by
    rcases le_or_gt y p0 with h | h
    · obtain ⟨s, hs, e⟩ := o1 h
      exact ⟨s, (h1 hs).trans e⟩
    rcases le_or_gt q0 y with h' | h'
    · obtain ⟨s, hs, e⟩ := o2 h'
      exact ⟨s, (h2 hs).trans e⟩
    set s := p + (y - p0) / ((q0 - p0) / (q - p)) with hs
    have es : mid s = y := by
      simp only [hmid, hs]
      rw [add_sub_cancel_left, div_mul_cancel₀ _ c.ne']
      ring
    have sm : s ∈ Icc p q := by
      refine ⟨ms.le_iff_le.1 ?_, ms.le_iff_le.1 ?_⟩
      · rw [mp, es]; exact h.le
      · rw [mq, es]; exact h'.le
    exact ⟨s, (h3 sm).trans es⟩
  exact ⟨S.orderIsoOfSurjective θ O, h1, h2⟩

/-! ### Integers along a connected set -/

theorem turns4 : (4 : ℝ) < fullTurn := by
  unfold fullTurn
  have := Real.pi_gt_three
  linarith

theorem idx_const {J : Set ℝ} (hJ : IsPreconnected J) {Z Z' : ℝ → ℂ} (c : ContinuousOn Z J)
    (c' : ContinuousOn Z' J) (hclose : ∀ τ ∈ J, ∃ n : ℤ, dist (Z' τ) (Z τ + turn n) < 1)
    {t t' : ℝ} (ht : t ∈ J) (ht' : t' ∈ J) {m m' : ℤ} (e : dist (Z' t) (Z t + turn m) < 1)
    (e' : dist (Z' t') (Z t' + turn m') < 1) : m = m' := by
  have P := fullTurn_pos'
  have T := turns4
  set g : ℝ → ℝ := fun τ => ((Z' τ).im - (Z τ).im) / fullTurn with hg
  have gc : ContinuousOn g J :=
    ((Complex.continuous_im.comp_continuousOn c').sub
      (Complex.continuous_im.comp_continuousOn c)).div_const _
  have near : ∀ τ : ℝ, ∀ n : ℤ, dist (Z' τ) (Z τ + turn n) < 1 → |g τ - n| < 1 / 4 := by
    intro τ n h
    have h1 := (abs_im_le_norm (Z' τ - (Z τ + turn n))).trans_lt (by rwa [← dist_eq_norm])
    rw [Complex.sub_im, Complex.add_im, turn_im] at h1
    have : g τ - n = ((Z' τ).im - ((Z τ).im + fullTurn * n)) / fullTurn := by
      rw [hg]
      field_simp
      ring
    rw [this, abs_div, abs_of_pos P, div_lt_iff₀ P]
    linarith
  have key : ∀ a ∈ J, ∀ b ∈ J, ∀ x y : ℤ, |g a - x| < 1 / 4 → |g b - y| < 1 / 4 → ¬x < y := by
    intro a ha b hb x y hx hy hxy
    have xy : (x : ℝ) + 1 ≤ y := by exact_mod_cast hxy
    rw [abs_lt] at hx hy
    have mem : (x : ℝ) + 1 / 2 ∈ g '' J :=
      (hJ.image g gc).Icc_subset (mem_image_of_mem g ha) (mem_image_of_mem g hb)
        ⟨by linarith [hx.2], by linarith [hy.1]⟩
    obtain ⟨τ, hτ, e2⟩ := mem
    obtain ⟨n, hn⟩ := hclose τ hτ
    have := near τ n hn
    rw [e2, abs_lt] at this
    rcases le_or_gt n x with h | h
    · have : (n : ℝ) ≤ x := by exact_mod_cast h
      linarith
    · have : (x : ℝ) + 1 ≤ n := by exact_mod_cast h
      linarith
  have a := near t m e
  have b := near t' m' e'
  rcases lt_trichotomy m m' with h | h | h
  · exact absurd h (key t ht t' ht' m m' a b)
  · exact h
  · exact absurd h (key t' ht' t ht m' m b a)

/-- Exponentials which are equal along a connected set differ by a constant turn. -/
theorem exp_const {J : Set ℝ} (hJ : IsPreconnected J) {Z Z' : ℝ → ℂ} (c : ContinuousOn Z J)
    (c' : ContinuousOn Z' J) (e : ∀ τ ∈ J, cexp (Z' τ) = cexp (Z τ)) {t : ℝ} (ht : t ∈ J) :
    ∃ k : ℤ, ∀ τ ∈ J, Z' τ = Z τ + turn k := by
  have one : ∀ τ ∈ J, ∃ n : ℤ, Z' τ = Z τ + turn n := fun τ hτ => by
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (e τ hτ)
    refine ⟨n, ?_⟩
    rw [hn]
    unfold turn fullTurn
    push_cast
    ring
  have d0 : ∀ τ : ℝ, ∀ n : ℤ, Z' τ = Z τ + turn n → dist (Z' τ) (Z τ + turn n) < 1 :=
    fun τ n h => by rw [h, dist_self]; exact one_pos
  obtain ⟨k, hk⟩ := one t ht
  refine ⟨k, fun τ hτ => ?_⟩
  obtain ⟨n, hn⟩ := one τ hτ
  have := idx_const hJ c c' (fun s hs => by
    obtain ⟨n, hn⟩ := one s hs
    exact ⟨n, d0 s n hn⟩) hτ ht (d0 τ n hn) (d0 t k hk)
  rw [hn, this]

/-! ### The sphere and the logarithm -/

theorem sdist_pos' {x w : Sph} (ne : x ≠ w) : 0 < sdist x w := by
  letI : MetricSpace Sph := CurveBorel.sphMetric
  have : 0 < sarg x w := by
    have := dist_pos.2 ne
    rw [sph_dist] at this
    linarith
  rw [sdist_eq]
  exact mul_pos two_pos (Real.arcsin_pos.2 this)

theorem near_pt {K : Set ℂ} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ a ∈ K, ∀ x : Sph, sdist (pt a) x < δ → ∃ b : ℂ, x = pt b ∧ ‖b - a‖ < ε := by
  set O : Set (ℂ × Sph) := Prod.map id ((↑) : ℂ → Sph) '' {p : ℂ × ℂ | ‖p.2 - p.1‖ < ε} with hO
  have Oo : IsOpen O := (IsOpenMap.id.prodMap OnePoint.isOpenEmbedding_coe.isOpenMap) _
    (isOpen_lt (by fun_prop) continuous_const)
  set S : Set (ℂ × Sph) := K ×ˢ univ \ O with hS
  have Sc : IsCompact S := (hK.prod isCompact_univ).diff Oo
  have cF : Continuous fun p : ℂ × Sph => sdist (pt p.1) p.2 := by
    have c0 : Continuous fun p : ℂ × Sph => ((p.1 : Sph), p.2) :=
      (OnePoint.continuous_coe.comp continuous_fst).prodMk continuous_snd
    have h := N17_2Moves.continuous_sdist.comp c0
    exact h
  have pos : ∀ p ∈ S, (0 : ℝ) < sdist (pt p.1) p.2 := by
    rintro ⟨a, x⟩ ⟨-, h⟩
    refine sdist_pos' fun c => h ⟨(a, a), ?_, ?_⟩
    · show ‖a - a‖ < ε
      rw [sub_self, norm_zero]
      exact hε
    · exact Prod.ext rfl c
  obtain ⟨δ, δ0, hδ⟩ := Sc.exists_forall_le' cF.continuousOn pos
  refine ⟨δ, δ0, fun a ha x h => ?_⟩
  by_contra c
  refine (hδ (a, x) ⟨⟨ha, trivial⟩, ?_⟩).not_gt h
  rintro ⟨⟨a', b⟩, hb, e⟩
  obtain ⟨e1, e2⟩ := Prod.mk.inj e
  refine c ⟨b, e2.symm, ?_⟩
  simp only [id] at e1
  rw [e1] at hb
  exact hb

/-- Points of the sphere near `exp z` have a logarithm near a turn of `z`. -/
theorem exp_close (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ z z' : ℂ, |z.re| ≤ R → sdist (pt (cexp z)) (pt (cexp z')) < δ →
      ∃ m : ℤ, dist z' (z + turn m) < ε := by
  have lc : ContinuousAt Complex.log 1 := continuousAt_clog (by simp [Complex.slitPlane])
  obtain ⟨ε1, ε10, h1⟩ := Metric.continuousAt_iff.1 lc ε hε
  set K : Set ℂ := closedBall 0 (Real.exp R) ∩ {a | Real.exp (-R) ≤ ‖a‖} with hK
  have Kc : IsCompact K := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const continuous_norm)
  obtain ⟨δ, δ0, hδ⟩ := near_pt Kc (mul_pos ε10 (Real.exp_pos (-R)))
  refine ⟨δ, δ0, fun z z' hz h => ?_⟩
  rw [abs_le] at hz
  have n : ‖cexp z‖ = Real.exp z.re := Complex.norm_exp _
  have mem : cexp z ∈ K := by
    refine ⟨?_, ?_⟩
    · rw [mem_closedBall_zero_iff, n]
      exact Real.exp_le_exp.2 hz.2
    · show Real.exp (-R) ≤ ‖cexp z‖
      rw [n]
      exact Real.exp_le_exp.2 hz.1
  obtain ⟨b, eb, hb⟩ := hδ _ mem _ h
  have eb' : cexp z' = b := OnePoint.coe_injective eb
  have q : dist (cexp (z' - z)) 1 < ε1 := by
    have ne : cexp z ≠ 0 := Complex.exp_ne_zero _
    have e : cexp (z' - z) - 1 = (cexp z' - cexp z) / cexp z := by
      rw [Complex.exp_sub, sub_div, div_self ne]
    rw [dist_eq_norm, e, norm_div, div_lt_iff₀ (norm_pos_iff.2 ne), eb']
    refine hb.trans_le (mul_le_mul_of_nonneg_left ?_ ε10.le)
    exact mem.2
  have l := h1 q
  rw [Complex.log_one, dist_zero_right] at l
  have ex : cexp (Complex.log (cexp (z' - z))) = cexp (z' - z) :=
    Complex.exp_log (Complex.exp_ne_zero _)
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 ex
  refine ⟨-k, ?_⟩
  have : z' - (z + turn (-k)) = Complex.log (cexp (z' - z)) := by
    rw [hk, turn_neg']
    unfold turn fullTurn
    push_cast
    ring
  rw [dist_eq_norm, this]
  exact l

/-- Near curves have clocks of the lines under which the two exponentials are near. -/
theorem clocks {u w : ℝ → ℂ} (hu : ProperLine u) (hw : ProperLine w) {δ : ℝ}
    (hfd : (cv u).fd (cv w) < δ) :
    ∃ h : ℝ ≃o ℝ, ∀ s, sdist (pt (cexp (u s))) (pt (cexp (w (h s)))) < δ := by
  have h1 : matchCost (cv u).rep (cv w).rep < δ := by
    rwa [← dist_ofRaw, IGBlueprint.Lib.CurveMeas.ofRaw_rep, IGBlueprint.Lib.CurveMeas.ofRaw_rep,
      dist_eq_fd]
  obtain ⟨c, hc⟩ := exists_mc_lt h1
  obtain ⟨e1, he1⟩ := clockIso hu
  obtain ⟨e2, he2⟩ := clockIso hw
  set g : unitInterval ≃o unitInterval := (e1.trans c).trans e2.symm with hg
  have run : ∀ (X : Curve) (t : unitInterval), X.run t = X.rep t := fun X t => by
    rw [N17_2Window.run_eq, projIcc_of_mem zero_le_one t.2]
  have near : ∀ r : unitInterval, sdist (proj u r) (proj w (g r)) < δ := by
    intro r
    have e : e2 (g r) = c (e1 r) := by
      rw [hg]
      simp
    rw [← he1 r, ← he2 (g r), e, run, run]
    exact (le_mc _ _ c (e1 r)).trans_lt hc
  obtain ⟨g0, g1⟩ := iso_ends g
  set G : ℝ → ℝ := fun r => (g (projIcc (0 : ℝ) 1 zero_le_one r) : ℝ) with hG
  have Gv : ∀ r : ℝ, ∀ hr : r ∈ Icc (0 : ℝ) 1, G r = g ⟨r, hr⟩ := fun r hr => by
    rw [hG]
    simp only [projIcc_of_mem zero_le_one hr]
  have Gi : ∀ r ∈ Ioo (0 : ℝ) 1, G r ∈ Ioo (0 : ℝ) 1 := fun r hr => by
    have m := Ioo_subset_Icc_self hr
    rw [Gv r m]
    have a : g 0 < g ⟨r, m⟩ := g.strictMono (show (0 : unitInterval) < ⟨r, m⟩ from hr.1)
    have b : g ⟨r, m⟩ < g 1 := g.strictMono (show (⟨r, m⟩ : unitInterval) < 1 from hr.2)
    rw [g0] at a
    rw [g1] at b
    exact ⟨a, b⟩
  set H : ℝ → ℝ := fun s => logit (G (logistic s)) with hH
  have lH : ∀ s, logistic (H s) = G (logistic s) := fun s =>
    logistic_logit (Gi _ (logistic_mem s))
  have Hs : StrictMono H := fun x y hxy => by
    refine strictMono_logistic.lt_iff_lt.1 ?_
    rw [lH, lH, Gv _ (lg x), Gv _ (lg y)]
    exact g.strictMono (show (⟨_, lg x⟩ : unitInterval) < ⟨_, lg y⟩ from strictMono_logistic hxy)
  have Ho : Function.Surjective H := fun y => by
    set r := g.symm ⟨_, lg y⟩ with hr
    have a : (0 : unitInterval) < r := by
      have h0 : (0 : unitInterval) < ⟨_, lg y⟩ := (logistic_mem y).1
      have := g.symm.strictMono h0
      rwa [show g.symm 0 = 0 by rw [g.symm_apply_eq, g0]] at this
    have b : r < 1 := by
      have h0 : (⟨_, lg y⟩ : unitInterval) < 1 := (logistic_mem y).2
      have := g.symm.strictMono h0
      rwa [show g.symm 1 = 1 by rw [g.symm_apply_eq, g1]] at this
    have ro : (r : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨a, b⟩
    refine ⟨logit r, strictMono_logistic.injective ?_⟩
    rw [lH, logistic_logit ro, Gv _ r.2, Subtype.coe_eta, hr, g.apply_symm_apply]
  refine ⟨Hs.orderIsoOfSurjective H Ho, fun s => ?_⟩
  show sdist (pt (cexp (u s))) (pt (cexp (w (H s)))) < δ
  have := near ⟨_, lg s⟩
  rw [← Gv _ (lg s)] at this
  simp only at this
  rwa [proj_mem _ (logistic_mem s), proj_mem _ (Gi _ (logistic_mem s)), logit_logistic] at this

/-- A point of the line which is visited once is approached only at its own parameter. -/
theorem visit_near {u : ℝ → ℂ} (hu : ProperLine u) {p : ℝ}
    (vp : ∀ j : ℤ, j ≠ 0 → u p - turn j ∉ range u) {κ : ℝ} (hκ : 0 < κ) :
    ∃ δ > 0, ∀ s, sdist (pt (cexp (u s))) (pt (cexp (u p))) < δ → |s - p| < κ := by
  set K : Set ℝ := Icc 0 1 \ Ioo (logistic (p - κ)) (logistic (p + κ)) with hK
  have Kc : IsCompact K := isCompact_Icc.diff isOpen_Ioo
  have cF : ContinuousOn (fun r => sdist (proj u r) (pt (cexp (u p)))) K := by
    have c0 : ContinuousOn (fun r => (proj u r, (pt (cexp (u p)) : Sph))) K :=
      ((cont_proj hu).mono diff_subset).prodMk continuousOn_const
    have h := N17_2Moves.continuous_sdist.comp_continuousOn c0
    exact h
  have pos : ∀ r ∈ K, (0 : ℝ) < sdist (proj u r) (pt (cexp (u p))) := by
    rintro r ⟨hr, out⟩
    refine sdist_pos' fun c => ?_
    rcases icc_cases hr with h | h | h
    · rw [h, proj_zero] at c
      exact absurd (OnePoint.coe_injective c).symm (Complex.exp_ne_zero _)
    · rw [h, proj_one] at c
      exact absurd c.symm (OnePoint.coe_ne_infty _)
    rw [proj_mem _ h] at c
    obtain ⟨k, hk⟩ := pt_exp_eq c
    have k0 : k = 0 := by
      by_contra ne
      refine vp (-k) (neg_ne_zero.2 ne) ⟨logit r, ?_⟩
      rw [hk, turn_neg', sub_neg_eq_add]
    rw [k0, turn_zero, add_zero] at hk
    have e := hu.inj hk
    refine out ⟨?_, ?_⟩
    · rw [← logistic_logit h, e]
      exact strictMono_logistic (by linarith)
    · rw [← logistic_logit h, e]
      exact strictMono_logistic (by linarith)
  obtain ⟨δ, δ0, hδ⟩ := Kc.exists_forall_le' cF pos
  refine ⟨δ, δ0, fun s h => ?_⟩
  by_contra c
  have mem : logistic s ∈ K := by
    refine ⟨lg s, fun hs => c ?_⟩
    have a := strictMono_logistic.lt_iff_lt.1 hs.1
    have b := strictMono_logistic.lt_iff_lt.1 hs.2
    rw [abs_lt]
    constructor <;> linarith
  have := hδ _ mem
  rw [proj_mem _ (logistic_mem s), logit_logistic] at this
  exact this.not_gt h

/-! ### The first path near -/

theorem ends_congr {A D : Curve} {u w : ℝ → ℂ} {p q : ℝ} (hu : ProperLine u)
    (E : Ends A D u p q) (e : EqOn w u (Iic p ∪ Ici q)) : Ends A D w p q := by
  have am := logistic_mem p
  have bm := logistic_mem q
  have z : ∀ f g : ℝ → ℂ, proj f 0 = proj g 0 := fun f g => by rw [proj_zero, proj_zero]
  have o : ∀ f g : ℝ → ℂ, proj f 1 = proj g 1 := fun f g => by rw [proj_one, proj_one]
  constructor
  · rw [E.a]
    refine N62_7Fin.ofFun_congr (cont_init hu (lg p)) (fun r hr => ?_) |>.symm
    have le : logistic p * r ≤ logistic p := mul_le_of_le_one_right am.1.le hr.2
    rcases (mul_nonneg am.1.le hr.1).eq_or_lt with h | h
    · rw [← h]
      exact z _ _
    have m : logistic p * r ∈ Ioo (0 : ℝ) 1 := ⟨h, le.trans_lt am.2⟩
    have s : logit (logistic p * r) ≤ p := by
      refine strictMono_logistic.le_iff_le.1 ?_
      rw [logistic_logit m]
      exact le
    rw [proj_mem _ m, proj_mem _ m, e (Or.inl s)]
  · rw [E.d]
    refine N62_7Fin.ofFun_congr (cont_fin hu (lg q)) (fun r hr => ?_) |>.symm
    have ge : logistic q ≤ logistic q + (1 - logistic q) * r :=
      le_add_of_nonneg_right (mul_nonneg (by linarith [bm.2]) hr.1)
    have le : logistic q + (1 - logistic q) * r ≤ 1 := by nlinarith [hr.2, bm.2]
    rcases le.eq_or_lt with h | h
    · rw [h]
      exact o _ _
    have m : logistic q + (1 - logistic q) * r ∈ Ioo (0 : ℝ) 1 := ⟨bm.1.trans_le ge, h⟩
    have s : q ≤ logit (logistic q + (1 - logistic q) * r) := by
      refine strictMono_logistic.le_iff_le.1 ?_
      rw [logistic_logit m]
      exact ge
    rw [proj_mem _ m, proj_mem _ m, e (Or.inr s)]

/-- Lines of a pair which keeps the stubs, matched with given lines of the same stubs. -/
theorem align {A D : Curve} {j : ℤ} (hdis : Disjoint (innerF A) (outerF D)) {u : ℝ → ℂ}
    {p q : ℝ} (hu : ProperLine u) (pq : p < q) (E : Ends A D u p q)
    (J : ⌊((u q).im - (u p).im - (value D.start).arg + (value A.finish).arg) / fullTurn⌋ = j)
    {x : Curve × Curve} (h : keeps A D j x) :
    ∃ w y, Real' A D j x w y p q ∧ EqOn w u (Iic p ∪ Ici q) := by
  obtain ⟨-, w0, v0, p0, q0, R⟩ := real_of_keeps hdis h
  have pw := R.W.U
  obtain ⟨χ1, s1, c1, o1, x1⟩ := init_rel hu pw (E.a.symm.trans R.E.a)
  obtain ⟨χ2, s2, c2, o2, x2⟩ := fin_rel hu pw (E.d.symm.trans R.E.d)
  obtain ⟨θ, t1, t2⟩ := glue pq R.S.pq s1 c1 o1 s2 c2 o2
  have cw : Continuous fun s => w0 (θ s) := pw.cont.comp θ.continuous
  obtain ⟨k, hk⟩ := exp_const (J := Iic p) isPreconnected_Iic (Z := u)
    (Z' := fun s => w0 (θ s)) hu.cont.continuousOn cw.continuousOn
    (fun s hs => by rw [t1 hs]; exact x1 s hs) (t := p) self_mem_Iic
  obtain ⟨k', hk'⟩ := exp_const (J := Ici q) isPreconnected_Ici (Z := u)
    (Z' := fun s => w0 (θ s)) hu.cont.continuousOn cw.continuousOn
    (fun s hs => by rw [t2 hs]; exact x2 s hs) (t := q) self_mem_Ici
  have ep : w0 p0 = u p + turn k := by
    have := hk p self_mem_Iic
    rwa [t1 self_mem_Iic, c1] at this
  have eq' : w0 q0 = u q + turn k' := by
    have := hk' q self_mem_Ici
    rwa [t2 self_mem_Ici, c2] at this
  have kk : k' = k := by
    have J0 := R.J
    have P := fullTurn_pos'
    have e : ((w0 q0).im - (w0 p0).im - (value D.start).arg + (value A.finish).arg) / fullTurn =
        ((u q).im - (u p).im - (value D.start).arg + (value A.finish).arg) / fullTurn +
          ((k' - k : ℤ) : ℝ) := by
      rw [ep, eq', Complex.add_im, Complex.add_im, turn_im, turn_im]
      push_cast
      field_simp
      ring
    rw [e, Int.floor_add_intCast, J] at J0
    omega
  set w : ℝ → ℂ := fun s => ut w0 (-k) (θ s) with hw
  set y : ℝ → ℂ := fun s => ut v0 (-k) (θ s) with hy
  have we : EqOn w u (Iic p ∪ Ici q) := by
    intro s hs
    show w0 (θ s) + turn (-k) = u s
    rw [turn_neg']
    rcases hs with hs | hs
    · rw [hk s hs]; ring
    · rw [hk' s hs, kk]; ring
  have W : SW w y := sw_clock (sw_turn R.W (-k)) θ θ
  have X : x.1 = cv w := by
    rw [R.X, ← cv_ut w0 (-k)]
    exact (cv_clock (proper_ut pw (-k)) θ).symm
  have Y : x.2 = cv y := by
    rw [R.Y, ← cv_ut v0 (-k)]
    exact (cv_clock (proper_ut R.W.V (-k)) θ).symm
  have E' : Ends A D w p q := ends_congr hu E we
  have S : Stubs w y p q := by
    obtain ⟨-, -, vA, vD, oA, oD, -, -⟩ := h
    exact stubs_of W.U W.V pq E' (stub_disj hdis) (X ▸ vA) (X ▸ vD) (Y ▸ oA) (Y ▸ oD)
  refine ⟨w, y, ⟨W, S, E', X, Y, ?_⟩, we⟩
  rw [we (Or.inr self_mem_Ici), we (Or.inl self_mem_Iic)]
  exact J

/-- The middle of a near line with the same stubs stays near the middle. -/
theorem middle_near {u v : ℝ → ℂ} {p q : ℝ} (hu : ProperLine u) (S : Stubs u v p q) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ δ > 0, ∀ w : ℝ → ℂ, ProperLine w → w p = u p → w q = u q → (cv u).fd (cv w) < δ →
      w '' Icc p q ⊆ thickening ε (u '' Icc p q) := by
  have pq := S.pq
  set I : Set ℝ := Icc (p - 1) (q + 1) with hI
  have Ic : IsCompact I := isCompact_Icc
  have uc := Ic.uniformContinuousOn_of_continuous hu.cont.continuousOn
  set e2 := min (ε / 2) (1 / 2) with he2
  have e20 : 0 < e2 := lt_min (by linarith) (by norm_num)
  obtain ⟨κ0, κ00, hκ⟩ := Metric.uniformContinuousOn_iff.1 uc e2 e20
  set κ := min (κ0 / 2) (min ((q - p) / 3) 1) with hκd
  have κpos : 0 < κ := lt_min (by linarith) (lt_min (by linarith) one_pos)
  have κ1 : κ ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  have κ3 : κ ≤ (q - p) / 3 := (min_le_right _ _).trans (min_le_left _ _)
  have κu : κ < κ0 := (min_le_left _ _).trans_lt (by linarith)
  obtain ⟨R, hR⟩ := Ic.exists_bound_of_continuousOn hu.cont.continuousOn
  obtain ⟨δ1, δ10, h1⟩ := exp_close R e20
  obtain ⟨δp, δp0, hp⟩ := visit_near hu S.vp κpos
  obtain ⟨δq, δq0, hq⟩ := visit_near hu S.vq κpos
  refine ⟨min δ1 (min δp δq), lt_min δ10 (lt_min δp0 δq0), fun w hw wp wq hfd => ?_⟩
  obtain ⟨h, hh⟩ := clocks hu hw hfd
  set s1 := h.symm p with hs1
  set s2 := h.symm q with hs2
  have hs1' : h s1 = p := h.apply_symm_apply p
  have hs2' : h s2 = q := h.apply_symm_apply q
  have n1 : |s1 - p| < κ := by
    refine hp s1 ?_
    have := hh s1
    rw [hs1', wp] at this
    exact this.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have n2 : |s2 - q| < κ := by
    refine hq s2 ?_
    have := hh s2
    rw [hs2', wq] at this
    exact this.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  rw [abs_lt] at n1 n2
  have s12 : s1 ≤ s2 := by linarith [n1.2, n2.1]
  have sub : Icc s1 s2 ⊆ I := Icc_subset_Icc (by linarith [n1.1]) (by linarith [n2.2])
  have cl : ∀ σ ∈ Icc s1 s2, ∃ m : ℤ, dist (w (h σ)) (u σ + turn m) < e2 := by
    intro σ hσ
    exact h1 (u σ) (w (h σ)) ((abs_re_le_norm _).trans (hR σ (sub hσ)))
      ((hh σ).trans_le (min_le_left _ _))
  have le1 : e2 ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have zero : ∀ σ ∈ Icc s1 s2, dist (w (h σ)) (u σ) < e2 := by
    intro σ hσ
    obtain ⟨m, hm⟩ := cl σ hσ
    have m1 : s1 ∈ Icc s1 s2 := ⟨le_rfl, s12⟩
    have at1 : dist (w (h s1)) (u s1 + turn 0) < 1 := by
      rw [hs1', wp, turn_zero, add_zero]
      have : dist p s1 < κ0 := by
        rw [Real.dist_eq, abs_sub_comm, abs_lt]
        constructor <;> linarith [n1.1, n1.2]
      have pI : p ∈ I := ⟨by linarith, by linarith⟩
      exact (hκ p pI s1 (sub m1) this).trans_le le1
    have m0 : m = 0 := idx_const (J := Icc s1 s2) isPreconnected_Icc (Z := u)
      (Z' := fun σ => w (h σ)) hu.cont.continuousOn (hw.cont.comp h.continuous).continuousOn
      (fun τ hτ => by
        obtain ⟨n, hn⟩ := cl τ hτ
        exact ⟨n, hn.trans_le le1⟩) hσ m1 (hm.trans_le le1) at1
    rwa [m0, turn_zero, add_zero] at hm
  rintro _ ⟨s, hs, rfl⟩
  set σ := h.symm s with hσ
  have es : h σ = s := h.apply_symm_apply s
  have σm : σ ∈ Icc s1 s2 := ⟨h.symm.monotone hs.1, h.symm.monotone hs.2⟩
  have d := zero σ σm
  rw [es] at d
  set c := max p (min σ q) with hc
  have cm : c ∈ Icc p q := ⟨le_max_left _ _, max_le pq.le (min_le_right _ _)⟩
  have cσ : dist σ c < κ0 := by
    refine lt_of_le_of_lt ?_ κu
    have l : p - κ ≤ σ := by linarith [σm.1, n1.1]
    have r : σ ≤ q + κ := by linarith [σm.2, n2.2]
    rw [Real.dist_eq, abs_le, hc]
    rcases le_total σ p with a | a
    · rw [min_eq_left (a.trans pq.le), max_eq_left a]
      constructor <;> linarith
    rcases le_total σ q with b | b
    · rw [min_eq_left b, max_eq_right a]
      constructor <;> linarith
    · rw [min_eq_right b, max_eq_right pq.le]
      constructor <;> linarith
  have cI : c ∈ I := ⟨by linarith [cm.1], by linarith [cm.2]⟩
  have d2 := hκ σ (sub σm) c cI cσ
  rw [mem_thickening_iff]
  refine ⟨u c, mem_image_of_mem u cm, ?_⟩
  have le2 : e2 ≤ ε / 2 := min_le_left _ _
  calc dist (w s) (u c) ≤ dist (w s) (u σ) + dist (u σ) (u c) := dist_triangle _ _ _
    _ < ε := by linarith

/-! ### The second path near -/

theorem below_chain {w x : ℝ → ℂ} (W : SW w x) :
    ∀ m n : ℤ, m ≤ n → Below (ut w m) (ut w n) := by
  have step : ∀ i : ℤ, Below (ut w i) (ut w (i + 1)) := by
    intro i
    have a := W.uvj i
    have b := W.vuj (i + 1)
    rw [add_sub_cancel_right] at b
    exact (below_of_up (proper_ut W.U i) (proper_ut W.V i) a).trans
      (below_of_up (proper_ut W.V i) (proper_ut W.U (i + 1)) b)
  intro m n h
  refine Int.le_induction (motive := fun n _ => Below (ut w m) (ut w n)) ?_ (fun n _ ih => ?_) n h
  · exact ⟨Subset.rfl, Subset.rfl⟩
  · exact ih.trans (step n)

theorem downSet_ut (f : ℝ → ℂ) (j : ℤ) {y : ℂ} (h : y ∈ downSet f) :
    y + turn j ∈ downSet (ut f j) := by
  have e : downSet (ut f j) = vshift (fullTurn * j) '' downSet f := downSet_translate _ f
  rw [e]
  exact ⟨y, h, rfl⟩

/-- A second path near a turn of a point which is off the walls is near the point itself. -/
theorem turn_zero_of_strip {w x x2 : ℝ → ℂ} (W : SW w x) (W2 : SW w x2) {s s' r : ℝ} (r0 : 0 < r)
    (off : ∀ z ∈ ball (x s') r, z ∉ range w ∧ z ∉ range (ut w 1)) {m : ℤ}
    (h : dist (x2 s) (x s' + turn m) < r) : m = 0 := by
  have pw := W.U
  have pw1 := proper_ut pw 1
  have c0 : x s' ∈ ball (x s') r := mem_ball_self r0
  have z0u : x s' ∈ upSet w :=
    closure_upSet_sub pw (W.uv ⟨s', rfl⟩) (off _ c0).1
  have below1 : Below x (ut w 1) := below_of_up W.V pw1 W.vu
  have z0d : x s' ∈ downSet (ut w 1) := by
    have h1 : range x ⊆ closure (downSet (ut w 1)) := by
      have := (plower_of_above (a := linePass x) (b := linePass (ut w 1)) W.V pw1 W.vu).2.2.1
      exact this
    exact closure_downSet_sub pw1 (h1 ⟨s', rfl⟩) (off _ c0).2
  have inu : ball (x s') r ⊆ upSet w := by
    refine (convex_ball _ _).isPreconnected.subset_of_closure_inter_subset pw.sides.1
      ⟨_, c0, z0u⟩ fun z hz => ?_
    exact closure_upSet_sub pw hz.1 (off z hz.2).1
  have ind : ball (x s') r ⊆ downSet (ut w 1) := by
    refine (convex_ball _ _).isPreconnected.subset_of_closure_inter_subset pw1.sides.2.1
      ⟨_, c0, z0d⟩ fun z hz => ?_
    exact closure_downSet_sub pw1 hz.1 (off z hz.2).2
  have mem : x2 s - turn m ∈ ball (x s') r := by
    rw [mem_ball]
    rwa [show dist (x2 s - turn m) (x s') = dist (x2 s) (x s' + turn m) by
      rw [dist_eq_norm, dist_eq_norm]
      exact congrArg _ (by ring)]
  have zu : x2 s ∈ closure (upSet w) := W2.uv ⟨s, rfl⟩
  have zd : x2 s ∈ closure (downSet (ut w 1)) := by
    have := (plower_of_above (a := linePass x2) (b := linePass (ut w 1)) W2.V pw1 W2.vu).2.2.1
    exact this ⟨s, rfl⟩
  have u0 : ut w 0 = w := ut_zero w
  rcases lt_trichotomy m 0 with c | c | c
  · have a := downSet_ut (ut w 1) m (ind mem)
    rw [sub_add_cancel, ut_ut] at a
    have b := (below_chain W (1 + m) 0 (by omega)).1 a
    rw [u0] at b
    exact absurd zu (Set.disjoint_left.1 (pw.sides.1 |> fun _ =>
      (disjoint_up_down pw).symm.closure_right pw.sides.2.1) b)
  · exact c
  · have a := upSet_ut w m (inu mem)
    rw [sub_add_cancel] at a
    have b := (below_chain W 1 m (by omega)).2 a
    exact absurd zd (Set.disjoint_left.1 ((disjoint_up_down pw1).closure_right pw1.sides.1) b)

theorem exists_off {x f g : ℝ → ℂ} (px : ProperLine x) (pf : ProperLine f)
    (nf : ¬Shares x f) (ng : ¬Shares x g) {a b : ℝ} (ab : a < b) :
    ∃ s ∈ Ioo a b, x s ∉ range f ∧ x s ∉ range g := by
  have cl : IsClosed (range f) := (proper_map pf).isClosedMap.isClosed_range
  obtain ⟨m, hm⟩ := exists_between ab
  obtain ⟨n, hn⟩ := exists_between hm.2
  have s0 : ∃ s0 ∈ Ioo a b, x s0 ∉ range f := by
    by_contra c
    push Not at c
    refine nf ⟨m, n, hn.1, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    exact c s ⟨hm.1.trans_le hs.1, hs.2.trans_lt hn.2⟩
  obtain ⟨s0, hs0, h0⟩ := s0
  have o : IsOpen (Ioo a b ∩ x ⁻¹' (range f)ᶜ) := isOpen_Ioo.inter (cl.isOpen_compl.preimage px.cont)
  obtain ⟨ρ, ρ0, hρ⟩ := Metric.isOpen_iff.1 o s0 ⟨hs0, h0⟩
  by_contra c
  push Not at c
  refine ng ⟨s0, s0 + ρ / 2, by linarith, ?_⟩
  rintro _ ⟨s, hs, rfl⟩
  have m : s ∈ ball s0 ρ := by
    rw [mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hs.1, hs.2]
  exact c s (hρ m).1 (hρ m).2

theorem close_second {w x : ℝ → ℂ} (W : SW w x) (R0 : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ x2 : ℝ → ℂ, SW w x2 → (cv x).fd (cv x2) < δ →
      ∀ y ∈ range x2, |y.re| ≤ R0 → ∃ y' ∈ range x, dist y y' < η := by
  have px := W.V
  have pw := W.U
  have pw1 := proper_ut pw 1
  have nw : ¬Shares x w := fun h => W.n1 (shares_flip px pw h)
  have nw1 : ¬Shares x (ut w 1) := fun h => W.n2 (shares_flip px pw1 h)
  set R := max R0 0 with hR
  set T : Set ℝ := {σ | |(x σ).re| ≤ R + 1 / 2} with hT
  have Tc : IsCompact T := by
    have cl : IsClosed T :=
      isClosed_le (Complex.continuous_re.comp px.cont).abs continuous_const
    obtain ⟨a, ha⟩ := eventually_atBot.1 (px.lo.eventually (eventually_lt_atBot (-(R + 1))))
    obtain ⟨b, hb⟩ := eventually_atTop.1 (px.hi.eventually (eventually_gt_atTop (R + 1)))
    refine (isCompact_Icc (a := a) (b := b)).of_isClosed_subset cl fun σ hσ => ?_
    have h := abs_le.1 (show |(x σ).re| ≤ R + 1 / 2 from hσ)
    refine ⟨le_of_not_gt fun c => ?_, le_of_not_gt fun c => ?_⟩
    · have : (x σ).re < -(R + 1) := ha σ c.le
      linarith [h.1]
    · have : R + 1 < (x σ).re := hb σ c.le
      linarith [h.2]
  -- around each time of `T` a short interval with a point off the walls
  have pick : ∀ σ0 ∈ T, ∃ ρ > 0, (∀ τ ∈ Ioo (σ0 - ρ) (σ0 + ρ), |(x τ).re| < R + 1) ∧
      ∃ s ∈ Ioo (σ0 - ρ) (σ0 + ρ), ∃ r > 0,
        ∀ z ∈ ball (x s) r, z ∉ range w ∧ z ∉ range (ut w 1) := by
    intro σ0 h0
    have o : IsOpen {τ : ℝ | |(x τ).re| < R + 1} :=
      isOpen_lt (Complex.continuous_re.comp px.cont).abs continuous_const
    have m : |(x σ0).re| < R + 1 := lt_of_le_of_lt h0 (by linarith)
    obtain ⟨ρ, ρ0, hρ⟩ := Metric.isOpen_iff.1 o σ0 m
    rw [Real.ball_eq_Ioo] at hρ
    refine ⟨ρ, ρ0, hρ, ?_⟩
    obtain ⟨s, hs, a, b⟩ := exists_off px pw nw nw1 (show σ0 - ρ < σ0 + ρ by linarith)
    have oo : IsOpen ((range w)ᶜ ∩ (range (ut w 1))ᶜ) :=
      (proper_map pw).isClosedMap.isClosed_range.isOpen_compl.inter
        (proper_map pw1).isClosedMap.isClosed_range.isOpen_compl
    obtain ⟨r, r0, hr⟩ := Metric.isOpen_iff.1 oo (x s) ⟨a, b⟩
    exact ⟨s, hs, r, r0, hr⟩
  choose! ρ ρ0 hρ s hs r r0 hr using pick
  obtain ⟨t, tT, cover⟩ := Tc.elim_nhds_subcover (fun σ => Ioo (σ - ρ σ) (σ + ρ σ))
    fun σ h => Ioo_mem_nhds (by linarith [ρ0 σ h]) (by linarith [ρ0 σ h])
  obtain ⟨r1, hr1, r10⟩ : ∃ r1 : ℝ, (∀ σ ∈ t, r1 ≤ r σ) ∧ 0 < r1 := by
    have : ∀ᶠ r1 in 𝓝[>] (0 : ℝ), ∀ σ ∈ t, r1 ≤ r σ := (eventually_all_finset t).2 fun σ h =>
      mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (r0 σ (tT σ h)))
    exact (this.and self_mem_nhdsWithin).exists
  set e1 := min (1 / 2 : ℝ) (min η r1) with he1
  have e10 : 0 < e1 := lt_min (by norm_num) (lt_min hη r10)
  have e1h : e1 ≤ 1 / 2 := min_le_left _ _
  have e1η : e1 ≤ η := (min_le_right _ _).trans (min_le_left _ _)
  have e1r : e1 ≤ r1 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨δ, δ0, hδ⟩ := exp_close (R + 1) e10
  refine ⟨δ, δ0, fun x2 W2 hfd y hy hR0 => ?_⟩
  obtain ⟨σ2, rfl⟩ := hy
  obtain ⟨h, hh⟩ := clocks px W2.V hfd
  set σ := h.symm σ2 with hσ
  have es : h σ = σ2 := h.apply_symm_apply σ2
  have yR : |(x2 (h σ)).re| ≤ R := by
    rw [es]
    exact hR0.trans (le_max_left _ _)
  have R1 : |(x2 (h σ)).re| ≤ R + 1 := yR.trans (by linarith)
  obtain ⟨m, hm⟩ := hδ (x2 (h σ)) (x σ) R1 (by rw [sdist_comm]; exact hh σ)
  have σT : σ ∈ T := by
    have a := (abs_re_le_norm (x σ - (x2 (h σ) + turn m))).trans_lt (by rwa [← dist_eq_norm])
    rw [Complex.sub_re, Complex.add_re, turn_re, add_zero] at a
    show |(x σ).re| ≤ R + 1 / 2
    have := abs_sub_abs_le_abs_sub (x σ).re (x2 (h σ)).re
    linarith
  obtain ⟨σ0, hσ0, mem⟩ := mem_iUnion₂.1 (cover σT)
  have h0 := tT σ0 hσ0
  have JI : uIcc σ (s σ0) ⊆ Ioo (σ0 - ρ σ0) (σ0 + ρ σ0) :=
    (ordConnected_Ioo).uIcc_subset mem (hs σ0 h0)
  have cl : ∀ τ ∈ uIcc σ (s σ0), ∃ n : ℤ, dist (x2 (h τ)) (x τ + turn n) < e1 := by
    intro τ hτ
    have b := (hρ σ0 h0 τ (JI hτ)).le
    exact hδ (x τ) (x2 (h τ)) b (hh τ)
  have le1 : e1 ≤ 1 := e1h.trans (by norm_num)
  obtain ⟨n, hn⟩ := cl σ left_mem_uIcc
  obtain ⟨n', hn'⟩ := cl (s σ0) right_mem_uIcc
  have n'0 : n' = 0 := by
    refine turn_zero_of_strip W W2 (s := h (s σ0)) (s' := s σ0) (r := r σ0) (r0 σ0 h0)
      (hr σ0 h0) (hn'.trans_le (e1r.trans (hr1 σ0 hσ0)))
  have nn : n = n' := idx_const (J := uIcc σ (s σ0)) isPreconnected_uIcc (Z := x)
    (Z' := fun τ => x2 (h τ)) px.cont.continuousOn
    (W2.V.cont.comp h.continuous).continuousOn
    (fun τ hτ => by
      obtain ⟨k, hk⟩ := cl τ hτ
      exact ⟨k, hk.trans_le le1⟩) left_mem_uIcc right_mem_uIcc (hn.trans_le le1)
    (hn'.trans_le le1)
  rw [nn, n'0, turn_zero, add_zero] at hn
  refine ⟨x σ, ⟨σ, rfl⟩, ?_⟩
  rw [← es]
  exact hn.trans_le e1η

/-- The second path of a near pair, with the same first line. -/
theorem second_lines {A D : Curve} {j : ℤ} (hdis : Disjoint (innerF A) (outerF D))
    {X Y Y2 : Curve} {w x : ℝ → ℂ} {p q : ℝ} (R : Real' A D j (X, Y) w x p q)
    (h : keeps A D j (X, Y2)) : ∃ x2, Real' A D j (X, Y2) w x2 p q := by
  obtain ⟨-, w2, v2, p2, q2, R2⟩ := real_of_keeps hdis h
  have l2 : lifted (linePass w2) (cv w2) := lifts_line R2.W.U
  have l1 : lifted (linePass w) (cv w2) := by
    have e : cv w2 = cv w := R2.X.symm.trans R.X
    rw [e]
    exact lifts_line R.W.U
  obtain ⟨i, φ, hφ⟩ := lifts_unique l2 l1
  have we : w = fun t => ut w2 i (φ t) := by
    funext t
    have := hφ t
    rw [deck_eq] at this
    exact this
  set x2 : ℝ → ℂ := fun t => ut v2 i (φ t) with hx2
  have W : SW w x2 := by
    rw [we]
    exact sw_clock (sw_turn R2.W i) φ φ
  have Y : Y2 = cv x2 := by
    have e : Y2 = cv v2 := R2.Y
    rw [e, ← cv_ut v2 i]
    exact (cv_clock (proper_ut R2.W.V i) φ).symm
  have S : Stubs w x2 p q := by
    obtain ⟨-, -, vA, vD, oA, oD, -, -⟩ := h
    have eX : X = cv w := R.X
    exact stubs_of W.U W.V R.S.pq R.E (stub_disj hdis) (eX ▸ vA) (eX ▸ vD) (Y ▸ oA) (Y ▸ oD)
  exact ⟨x2, ⟨W, S, R.E, R.X, Y, R.J⟩⟩

/-! ### The level of a pair -/

def level (A D : Curve) (j : ℤ) (X Y : Curve) : ℕ :=
  sInf {n | ∃ u v p q, Real' A D j (X, Y) u v p q ∧ n = lvl u v p q}

theorem level_le {A D : Curve} {j : ℤ} {X Y : Curve} {u v : ℝ → ℂ} {p q : ℝ}
    (R : Real' A D j (X, Y) u v p q) : level A D j X Y ≤ lvl u v p q :=
  Nat.sInf_le ⟨u, v, p, q, R, rfl⟩

theorem level_real {A D : Curve} {j : ℤ} (hdis : Disjoint (innerF A) (outerF D)) {X Y : Curve}
    (h : keeps A D j (X, Y)) :
    ∃ u v p q, Real' A D j (X, Y) u v p q ∧ level A D j X Y = lvl u v p q := by
  obtain ⟨-, u, v, p, q, R⟩ := real_of_keeps hdis h
  exact Nat.sInf_mem (s := {n | ∃ u v p q, Real' A D j (X, Y) u v p q ∧ n = lvl u v p q})
    ⟨_, u, v, p, q, R, rfl⟩

theorem drop (A D : Curve) (j : ℤ) (hdis : Disjoint (innerF A) (outerF D)) :
    ∀ X Y, keeps A D j (X, Y) → 0 < level A D j X Y →
      ∃ X', keeps A D j (X', Y) ∧ ∃ δ > 0, ∀ X'', X'.fd X'' < δ → keeps A D j (X'', Y) →
        ∃ Y', keeps A D j (X'', Y') ∧ ∃ η > 0, ∀ Y'', Y'.fd Y'' < η → keeps A D j (X'', Y'') →
          level A D j X'' Y'' < level A D j X Y := by
  intro X Y h hl
  obtain ⟨rr, -⟩ := real_of_keeps hdis h
  obtain ⟨u, v, p, q, R, el⟩ := level_real hdis h
  have hn : ¬Nice u p q := fun c => by
    rw [el, lvl, if_pos c] at hl
    exact lt_irrefl 0 hl
  obtain ⟨u', W', S', ue, ε, ε0, H⟩ := level_drop R.W R.S hn
  have E' : Ends A D u' p q := ends_congr R.W.U R.E ue
  have up : u' p = u p := ue (Or.inl self_mem_Iic)
  have uq : u' q = u q := ue (Or.inr self_mem_Ici)
  have J' : ⌊((u' q).im - (u' p).im - (value D.start).arg + (value A.finish).arg) / fullTurn⌋ = j := by
    rw [up, uq]
    exact R.J
  have R' : Real' A D j (cv u', Y) u' v p q := ⟨W', S', E', rfl, R.Y, J'⟩
  refine ⟨cv u', keeps_of_real hdis rr R', ?_⟩
  obtain ⟨δ, δ0, mid⟩ := middle_near W'.U S' ε0
  refine ⟨δ, δ0, fun X'' hfd hk => ?_⟩
  obtain ⟨w, x, Rw, we⟩ := align hdis W'.U S'.pq E' J' hk
  have st : stubSet w p q = stubSet u p q := by
    unfold stubSet
    exact (we.trans ue).image_eq
  have eX : X'' = cv w := Rw.X
  have wm := mid w Rw.W.U (we (Or.inl self_mem_Iic)) (we (Or.inr self_mem_Ici)) (eX ▸ hfd)
  obtain ⟨x', Wx, Sx, η, η0, H2⟩ := H w x p q Rw.W Rw.S st wm
  have Rx : Real' A D j (X'', cv x') w x' p q := ⟨Wx, Sx, Rw.E, Rw.X, rfl, Rw.J⟩
  refine ⟨cv x', keeps_of_real hdis rr Rx, ?_⟩
  obtain ⟨R0, hR0⟩ := (isCompact_Icc (a := p) (b := q)).exists_bound_of_continuousOn
    (Complex.continuous_re.comp Rw.W.U.cont).continuousOn
  obtain ⟨η2, η20, cls⟩ := close_second Wx R0 η0
  refine ⟨η2, η20, fun Y'' hfd2 hk2 => ?_⟩
  obtain ⟨x2, R2⟩ := second_lines hdis Rx hk2
  have := H2 x2 R2.W fun y hy ⟨t, ht, le⟩ =>
    cls x2 R2.W (R2.Y ▸ hfd2) y hy (le.trans (hR0 t ht))
  rw [el]
  exact lt_of_le_of_lt (level_le R2) this

end IGBlueprint.Lib.N77_4S
