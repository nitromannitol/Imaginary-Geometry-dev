import IGBlueprint.Lib.N14_1FinTrcTrfArc
import IGBlueprint.Lib.N14_1FinTrcFwdGte
import IGBlueprint.Lib.N14_1FinTrcCorFn
import IGBlueprint.Lib.N14_1FinTrcRfiTst
import IGBlueprint.Lib.N14_1FinTrcFwdAsm

/-!
# The transfer: one cut at a fixed level

`low_cut`: two words in the same region, with the same force at the origin and no other marks below the level `c`. The arc at the level `τ < c` from the
wall to the first visit of the curve `X` is a cut (`CutU`). The start of the chords is on its inner side. The bank on the curve is joined to the
start, as far as `X` stays below the level `τ₀ < τ`; after this `v` is `0` on `X`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real ENNReal

namespace IGBlueprint.Lib.N14_1FinTrcFwd
open IGBlueprint
open IGBlueprint.Lib.N9_3Fin (Cht ext)
open IGBlueprint.Lib.N14_1FinTrc (OutS Cur Far)

local notation "I" => unitInterval

theorem high_real {τ r : ℝ} (hr : r ≠ 0) : high τ (realPt r) ↔ τ < Real.log |r| := by
  constructor
  · rintro (h | ⟨-, h⟩)
    · exact absurd h (OnePoint.coe_ne_infty _)
    · have : level (realPt r) = Real.log |r| := by show Real.log ‖(r : ℂ)‖ = _; rw [Complex.norm_real, Real.norm_eq_abs]
      rwa [this] at h
  · refine fun h => .inr ⟨fun e => hr ?_, ?_⟩
    · rw [← realPt_zero] at e; exact realPt_inj e
    · show τ < Real.log ‖(r : ℂ)‖; rwa [Complex.norm_real, Real.norm_eq_abs]

theorem not_high_zero (τ : ℝ) : ¬ high τ (pt 0) := by
  rintro (h | h)
  · exact OnePoint.coe_ne_infty _ h
  · exact h.1 rfl

theorem not_high_real {τ r r' : ℝ} (hr : r ≠ 0) (hr' : r' ≠ 0) (h : |r'| ≤ |r|) (h1 : ¬ high τ (realPt r)) : ¬ high τ (realPt r') := by
  rw [high_real hr'] ; rw [high_real hr] at h1
  exact fun h2 => h1 (h2.trans_le (Real.log_le_log (abs_pos.2 hr') h))

theorem uIcc_ray {i : Side} {r y : ℝ} (hy : y ∈ i.ray) (hr : r ∈ uIcc 0 y) : r = 0 ∨ r ∈ i.ray ∧ |r| ≤ |y| := by
  by_cases h0 : r = 0
  · exact .inl h0
  right
  cases i <;> simp only [Side.ray, Side.sign, mem_ofPred_eq] at hy ⊢
  · have h1 : y < 0 := by linarith
    rw [uIcc_of_ge h1.le] at hr
    have h2 := lt_of_le_of_ne hr.2 h0
    rw [abs_of_neg h2, abs_of_neg h1]; exact ⟨by linarith, by linarith [hr.1]⟩
  · have h1 : 0 < y := by linarith
    rw [uIcc_of_le h1.le] at hr
    have h2 := lt_of_le_of_ne hr.1 (Ne.symm h0)
    rw [abs_of_pos h2, abs_of_pos h1]; exact ⟨by linarith, hr.2⟩

theorem mem_marks {w : Word} {x : ℝ} (h : x ∈ w.marks) : x = 0 ∨ ∃ i : Side, ∃ m ∈ w.atSide i, m.1 = x := by
  rcases h with h | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · exact .inl h
  · exact .inr ⟨.left, _, List.get_mem w.left i, rfl⟩
  · exact .inr ⟨.right, _, List.get_mem w.right i, rfl⟩

/-- The partial sum below the marks away from the origin. -/
theorem cum_low {w : Word} {i : Side} {r : ℝ} (hr : 0 ≤ r) (h : ∀ m ∈ w.atSide i, m.1 = 0 ∨ r < |m.1|) : w.cum i r = w.cum i 0 := by
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases h _ (List.get_mem (w.atSide i) j) with h1 | h1
  · rw [h1]; simp [hr]
  · rw [ite_eq_right (not_le.2 h1), ite_eq_right (not_le.2 (hr.trans_lt h1))]

variable {s : Side} {X : Curve} {d b : ChordData} {τ₀ τ c : ℝ}

/-- Below the level `τ` there are no marks but at the origin. -/
theorem far_marks (hX : Cur s X) (h : OutS s X d) (hF : Far c d) (hc : τ < c) {r b₀ : ℝ} (hr : r ∈ s.ray) (hb : d.f (realPt r) = realPt b₀)
    (hτ : ¬ high τ (realPt b₀)) (hb0 : b₀ ≠ 0) : ∀ m ∈ d.w.atSide s, m.1 = 0 ∨ r ∈ s.ray ∧ |r| < |m.1| := by
  intro m hm
  rcases hF s m hm with h1 | h1
  · exact .inl h1
  by_cases h0 : m.1 = 0
  · exact .inl h0
  refine .inr ⟨hr, not_le.1 fun h2 => ?_⟩
  have hms : m.1 ∈ s.ray := by
    have ho := h.legal.1
    have hm' := hm
    cases s
    · obtain ⟨j, hj⟩ := List.get_of_mem hm'
      have h3 := ho.2.1 j
      have h4 : d.w.xL j = m.1 := by show (d.w.left.get j).1 = _; exact congrArg Prod.fst hj
      rw [h4] at h3
      show 0 < (-1 : ℝ) * m.1
      have := lt_of_le_of_ne h3 h0
      linarith
    · obtain ⟨j, hj⟩ := List.get_of_mem hm'
      have h3 := ho.2.2.2 j
      have h4 : d.w.xR j = m.1 := by show (d.w.right.get j).1 = _; exact congrArg Prod.fst hj
      rw [h4] at h3
      show 0 < (1 : ℝ) * m.1
      have := lt_of_le_of_ne h3 (Ne.symm h0)
      linarith
  obtain ⟨r', hr', e, hle⟩ := wall_out hX h hms hr hb h2
  rw [e] at h1
  exact not_high_real hb0 (ray_ne hr') hle hτ (N10_8Fin.high_mono hc.le h1)

/-- **The cut at the level `τ`.** -/
theorem low_cut (hX : Cur s X) (h : OutS s X d) (h' : OutS s X b) (hf : d.f = b.f) (h0 : d.w.cum s 0 = b.w.cum s 0) (hF : Far c d)
    (hF' : Far c b) (hc : τ < c) {N : ℕ} {B E B₁ ρ : ℝ} (hN : d.bounded N B) (hN' : b.bounded N B) {u v : ℂ → ℝ}
    (hu : Tfn u E) (hu1 : ∀ y ∈ Icc 0 π, ext u (logPoint ⟨τ, y⟩) = 1) (hu0 : ∀ p, ¬ high τ₀ p → ext u p = 0)
    (hv : Tfn v E) (hv' : ∀ z, ‖fderiv ℝ v z‖ ≤ B₁) (hv'' : ∀ z ∈ tsupport v, ‖z‖ ≤ ρ)
    (hv1 : ∀ r ∈ s.ray, high τ₀ (realPt r) → ¬ high τ (realPt r) → ext v (realPt r) = 1) {T : ℝ} (_hT : T ∈ I)
    (hT1 : ∀ t ∈ Icc 0 T, ¬ high τ₀ (X.run t)) (hT2 : ∀ t ∈ Icc T 1, ext v (X.run t) = 0) :
    ∃ h e U σ, CutU N B E B₁ ρ d b h e e u U v σ := by
  have hD := outS_dom hX h
  have hC := outS_cht hX h
  have hgood : ∀ {x : ChordData}, OutS s X x → x.good := fun hx => by
    obtain ⟨U, hU⟩ := hx.strip; exact N14_1FinTrc.good_of_strip hx.legal hU hx.up
  -- the arc
  set β : ℝ → Sph := fun r => logPoint ⟨τ, (1 - r) * bankCoord s + r * bankCoord s.opp⟩ with hβ
  have hpi := Real.pi_pos
  have hbk : ∀ i : Side, bankCoord i ∈ Icc 0 π := fun i => by cases i <;> simp [bankCoord, Side.select, hpi.le]
  have hbr : ∀ r ∈ I, (1 - r) * bankCoord s + r * bankCoord s.opp ∈ Icc 0 π := fun r hr => by
    have h1 := hbk s; have h2 := hbk s.opp
    have h3 : 0 ≤ 1 - r := by linarith [hr.2]
    exact ⟨add_nonneg (mul_nonneg h3 h1.1) (mul_nonneg hr.1 h2.1), by nlinarith [mul_le_mul_of_nonneg_left h1.2 h3, mul_le_mul_of_nonneg_left h2.2 hr.1]⟩
  have hβc : Continuous β := by
    refine OnePoint.continuous_coe.comp (Complex.continuous_exp.comp ?_)
    have : (fun r : ℝ => (⟨τ, (1 - r) * bankCoord s + r * bankCoord s.opp⟩ : ℂ)) =
        fun r : ℝ => (τ : ℂ) + (((1 - r) * bankCoord s + r * bankCoord s.opp : ℝ) : ℂ) * Complex.I := by
      funext r; apply Complex.ext <;> simp
    rw [this]; fun_prop
  have hne : bankCoord s ≠ bankCoord s.opp := by cases s <;> simp [bankCoord, Side.select, Side.opp, hpi.ne, hpi.ne']
  have hβi : InjOn β I := fun r hr r' hr' e => by
    have h1 := N14_1FinTrcCor.exp_inj (hbr r hr).1 (hbr r hr).2 (hbr r' hr').1 (hbr r' hr').2 (OnePoint.coe_injective e)
    have h2 := congrArg Complex.im h1
    simp only at h2
    have h3 : (r - r') * (bankCoord s.opp - bankCoord s) = 0 := by linarith
    rcases mul_eq_zero.1 h3 with h4 | h4
    · linarith
    · exact absurd (by linarith) hne
  have hβ0 : β 0 ∈ s.physicalRay := N9_3Fin.logPoint_bank (by simp)
  have hβ1 : β 1 ∈ s.opp.physicalRay := N9_3Fin.logPoint_bank (by simp)
  have hβh : ∀ r ∈ Ioo (0 : ℝ) 1, β r ∈ half := fun r hr => N14_1FinTrc.half_log.2 ⟨_, by
    have h1 := hbk s; have h2 := hbk s.opp
    rcases h1.1.eq_or_lt with h3 | h3
    · have : 0 < bankCoord s.opp := lt_of_le_of_ne h2.1 (h3 ▸ hne)
      show 0 < (1 - r) * _ + r * _
      exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith [hr.2]) h1.1) (mul_pos hr.1 this)
    · show 0 < (1 - r) * _ + r * _
      exact add_pos_of_pos_of_nonneg (mul_pos (by linarith [hr.2]) h3) (mul_nonneg hr.1.le h2.1), by
    have h1 := hbk s; have h2 := hbk s.opp
    show (1 - r) * bankCoord s + r * bankCoord s.opp < π
    rcases h1.2.eq_or_lt with h3 | h3
    · have h4 : bankCoord s.opp < π := lt_of_le_of_ne h2.2 (h3 ▸ hne.symm)
      nlinarith [mul_lt_mul_of_pos_left h4 hr.1, hr.2]
    · nlinarith [mul_lt_mul_of_pos_left h3 (show 0 < 1 - r by linarith [hr.2]), mul_le_mul_of_nonneg_left h2.2 hr.1.le], rfl⟩
  obtain ⟨t₀, ht₀, hXt, -, hin⟩ := hD.first hβc.continuousOn hβ0 hβ1 hβh
  have himg : (d.f ∘ exchange) '' half ⊆ d.f '' half := by
    rintro _ ⟨p, hp, rfl⟩; exact ⟨_, N9_3Fin.cht_exchange.up hp, rfl⟩
  -- the ends
  obtain ⟨_, ⟨y₁, hy₁, rfl⟩, e₁⟩ : β 0 ∈ bank d.f s := by rw [h.ray]; exact hβ0
  obtain ⟨_, ⟨y₀, hy₀, rfl⟩, e₀⟩ : β t₀ ∈ bank d.f s.opp := by rw [h.crv]; exact hXt
  obtain ⟨b₁, hb₁, eb⟩ := hβ0
  have scl : ∀ r ∈ I, t₀ * r ∈ I := fun r hr => ⟨mul_nonneg ht₀.1.le hr.1, by nlinarith [ht₀.1, ht₀.2, hr.1, hr.2]⟩
  obtain ⟨κ, hκ, hκf⟩ := pull_arc hC (α := fun r => β (t₀ * r)) (hβc.comp (continuous_const.mul continuous_id)).continuousOn
    (fun r hr r' hr' e => mul_left_cancel₀ ht₀.1.ne' (hβi (scl r hr) (scl r' hr') e))
    (fun r hr => himg (hin _ ⟨mul_pos ht₀.1 hr.1, by nlinarith [hr.2, ht₀.1]⟩)) (y₁ := y₁) (y₀ := y₀)
    (by simp only [mul_zero]; exact e₁.symm) (by simp only [mul_one]; exact e₀.symm) (ray_mul hy₁ hy₀)
  obtain ⟨m, q, hq, hm, m0, mct, mq, mq', mnp, mbk⟩ := crosscut_chart hκ
  have hq0 : q ≠ 0 := by rcases hq with rfl | rfl <;> norm_num
  have hqa : |q| = 1 := by rcases hq with rfl | rfl <;> simp
  have hreal : ∀ x : ℝ, 1 ≤ |x| → ∃ y : ℝ, m (realPt x) = realPt y := fun x hx => by
    obtain ⟨y, -, e⟩ := mbk x hx; exact ⟨y, e⟩
  have f0 : d.f (pt 0) = pt 0 := by obtain ⟨U, hU⟩ := h.strip; exact hU.1.2.1
  have hu00 : ext u (pt 0) = 0 := hu0 _ (not_high_zero _)
  have nz : ∀ {x r : ℝ}, m (realPt x) = realPt r → r ≠ 0 := fun {x r} e e' => by
    rw [e', realPt_zero, ← m0] at e
    exact OnePoint.coe_ne_infty _ (hm.cht.inj (real_closed x) N4_5.pole_mem_closure_half e)
  -- the two banks
  obtain ⟨_, -, -, -, -, kw, kw'⟩ := tail hm m0 hreal (x := q) hqa.ge mq
  obtain ⟨_, -, -, -, -, kc, kc'⟩ := tail hm m0 hreal (x := -q) (by rw [abs_neg, hqa]) mq'
  have wall : ∀ x : ℝ, 1 ≤ |x| → 0 < q * x → ∃ r ∈ s.ray, m (realPt x) = realPt r ∧ |r| ≤ |y₁| := fun x hx hx' => by
    obtain ⟨r, hr, e⟩ := kw' _ (kw x (by rwa [hqa]) hx')
    rcases uIcc_ray hy₁ hr with h1 | h1
    · exact absurd h1 (nz e)
    · exact ⟨r, h1.1, e, h1.2⟩
  have crv : ∀ x : ℝ, 1 ≤ |x| → 0 < -q * x → ∃ r ∈ s.opp.ray, m (realPt x) = realPt r ∧ |r| ≤ |y₀| := fun x hx hx' => by
    obtain ⟨r, hr, e⟩ := kc' _ (kc x (by rwa [abs_neg, hqa]) hx')
    rcases uIcc_ray hy₀ hr with h1 | h1
    · exact absurd h1 (nz e)
    · exact ⟨r, h1.1, e, h1.2⟩
  have sides : ∀ x : ℝ, 1 ≤ |x| → 0 < q * x ∨ 0 < -q * x := fun x hx => by
    have : q * x ≠ 0 := mul_ne_zero hq0 fun e => by rw [e, abs_zero] at hx; linarith
    rcases this.lt_or_gt with h1 | h1
    · right; linarith
    · exact .inl h1
  -- the images
  have lb : ¬ high τ (realPt b₁) := by rw [eb]; exact fun h1 => lt_irrefl _ (N10_9Fin.high_log.1 h1)
  have hb0 := ray_ne hb₁
  have wallf : ∀ r ∈ s.ray, |r| ≤ |y₁| → ∃ r' ∈ s.ray, d.f (realPt r) = realPt r' ∧ ¬ high τ (realPt r') := fun r hr hle => by
    obtain ⟨r', h1, h2, h3⟩ := wall_out hX h hr hy₁ (e₁.trans eb.symm) hle
    exact ⟨r', h1, h2, not_high_real hb0 (ray_ne h1) h3 lb⟩
  obtain ⟨t₁, ht₁, et⟩ := open_sub X hXt
  have crvf : ∀ r ∈ s.opp.ray, |r| ≤ |y₀| → ∃ t ∈ Icc 0 t₁, d.f (realPt r) = X.run t := fun r hr hle =>
    crv_out hX h hr hy₀ ht₁ (e₀.trans et.symm) hle
  -- points which are joined to the start
  have join : ∀ x : ℝ, 1 ≤ |x| → ∀ y : ℝ, m (realPt x) = realPt y → (∀ r ∈ uIcc 0 y, ext u (d.f (realPt r)) = 0) →
      JoinedU (fun p => ext u ((d.f ∘ m) p)) (realPt x) := fun x hx y hy hh => by
    obtain ⟨K, k1, k2, k3, k4, -, k5⟩ := tail hm m0 hreal hx hy
    refine ⟨K, k1, k2, k3, k4, fun p hp => ?_⟩
    obtain ⟨r, hr, e⟩ := k5 p hp
    show ext u (d.f (m p)) = 0
    rw [e]; exact hh r hr
  have hsem : N13_1Fin.Sem m := ⟨hm.cht.cont, hm.cht.inj.mono subset_closure, hm.cht.up, hm.cht.diff⟩
  have noMark : ∀ {z : ChordData}, OutS s X z → z.f = d.f → Far c z → ∀ x : ℝ, 1 ≤ |x| →
      ¬ (m (realPt x) = pole ∨ ∃ μ ∈ z.w.marks, m (realPt x) = realPt μ) := fun {z} hz hzf hFz x hx hh => by
    obtain ⟨r, er⟩ := hreal x hx
    rcases hh with h1 | ⟨μ, hμ, e⟩
    · rw [er] at h1; exact OnePoint.coe_ne_infty _ h1
    rw [er] at e
    obtain rfl := realPt_inj e
    rcases mem_marks hμ with h1 | ⟨i, w, hw, ew⟩
    · exact nz er h1
    have his : i = s := by
      by_contra hn
      have : i = s.opp := by cases i <;> cases s <;> simp_all [Side.opp]
      rw [this, hz.only] at hw; simp at hw
    subst his
    rcases sides x hx with h1 | h1
    · obtain ⟨r', hr', er', hle⟩ := wall x hx h1
      obtain rfl := realPt_inj (er.symm.trans er')
      obtain ⟨b', hb', eb', hl⟩ := wallf r hr' hle
      rcases far_marks hX hz hFz hc hr' (by rw [hzf]; exact eb') hl (ray_ne hb') w hw with h2 | h2
      · exact nz er (ew.symm.trans h2)
      · rw [ew] at h2; exact lt_irrefl _ h2.2
    · obtain ⟨r', hr', er', -⟩ := crv x hx h1
      obtain rfl := realPt_inj (er.symm.trans er')
      rcases hFz i w hw with h2 | -
      · exact nz er (ew.symm.trans h2)
      · have ho := hz.legal.1
        cases i
        · obtain ⟨j, hj⟩ := List.get_of_mem hw
          have h3 := ho.2.1 j
          have h4 : z.w.xL j = r := by exact (congrArg Prod.fst hj).trans ew
          rw [h4] at h3
          have h5 : 0 < (1 : ℝ) * r := hr'
          linarith
        · obtain ⟨j, hj⟩ := List.get_of_mem hw
          have h3 := ho.2.2.2 j
          have h4 : z.w.xR j = r := by exact (congrArg Prod.fst hj).trans ew
          rw [h4] at h3
          have h5 : 0 < (-1 : ℝ) * r := hr'
          linarith
  have hbey : ∀ {z : ChordData}, OutS s X z → z.f = d.f → Beyond z (d.f ∘ m) m := fun {z} hz hzf =>
    ⟨hgood hz, hz.legal, hsem, hm.cht.inj, fun p _ => by rw [hzf]; rfl, m0, hm.cut, hm.bank⟩
  have hb1 := hbey h rfl
  refine ⟨d.f ∘ m, m, fun p => ext u ((d.f ∘ m) p), -q, hb1, hbey h' hf.symm, hN, hN', hu, Rdg.self hb1.semh hu, fun x hx => ?_, hv, hv', hv'',
    by rcases hq with rfl | rfl <;> simp, fun x hx => ?_, fun x hx => ?_, fun x hx hh => absurd hh (noMark h rfl hF x hx),
    fun x hx hh => absurd hh (noMark h' hf.symm hF' x hx), fun x hx => ?_, .inr ⟨mnp, mnp⟩⟩
  · obtain ⟨z, ⟨t, ht, rfl⟩, e⟩ : m (realPt x) ∈ pt '' (κ '' I) := mct ▸ ⟨_, ⟨x, abs_le.1 hx, rfl⟩, rfl⟩
    show ext u (d.f (m (realPt x))) = 1
    rw [← e, hκf t ht]
    exact hu1 _ (hbr _ (scl t ht))
  · have hx1 : 1 ≤ |-q * x| := by rw [abs_mul, abs_neg, hqa, one_mul]; exact hx.le.trans (le_abs_self x)
    have hx2 : 0 < -q * (-q * x) := by have := mul_self_pos.2 hq0; nlinarith
    obtain ⟨r, hr, er, hle⟩ := crv _ hx1 hx2
    obtain ⟨t, ht, e⟩ := crvf r hr hle
    rcases le_total T t with h1 | h1
    · left
      show ext v (d.f (m _)) = 0
      rw [er, e]; exact hT2 t ⟨h1, ht.2.trans ht₁.2⟩
    · right
      refine join _ hx1 r er fun r' hr' => ?_
      rcases uIcc_ray hr hr' with rfl | h2
      · rw [realPt_zero, f0]; exact hu00
      · obtain ⟨t', ht', e'⟩ := crv_out hX h h2.1 hr ⟨ht.1, ht.2.trans ht₁.2⟩ e h2.2
        rw [e']; exact hu0 _ (hT1 t' ⟨ht'.1, ht'.2.trans h1⟩)
  · have hx1 : 1 ≤ |-(-q * x)| := by rw [abs_neg, abs_mul, abs_neg, hqa, one_mul]; exact hx.le.trans (le_abs_self x)
    have hx2 : 0 < q * -(-q * x) := by have := mul_self_pos.2 hq0; nlinarith
    obtain ⟨r, hr, er, hle⟩ := wall _ hx1 hx2
    obtain ⟨b', hb', e, hl⟩ := wallf r hr hle
    by_cases h1 : high τ₀ (realPt b')
    · left
      show ext v (d.f (m _)) = 1
      rw [er, e]; exact hv1 b' hb' h1 hl
    · right
      refine join _ hx1 r er fun r' hr' => ?_
      rcases uIcc_ray hr hr' with rfl | h2
      · rw [realPt_zero, f0]; exact hu00
      · obtain ⟨b'', hb'', e', hle'⟩ := wall_out hX h h2.1 hr e h2.2
        rw [e']; exact hu0 _ (not_high_real (ray_ne hb') (ray_ne hb'') hle' h1)
  · obtain ⟨r, er⟩ := hreal x hx
    refine .inr (.inr ?_)
    rcases sides x hx with h1 | h1
    · obtain ⟨r', hr', er', hle⟩ := wall x hx h1
      obtain ⟨b', hb', eb', hl⟩ := wallf r' hr' hle
      refine ⟨s, r', hr', r', hr', er', er', ?_⟩
      rw [cum_low (abs_nonneg _) fun w hw => (far_marks hX h hF hc hr' eb' hl (ray_ne hb') w hw).imp id And.right,
        cum_low (abs_nonneg _) fun w hw => (far_marks hX h' hF' hc hr' (by rw [← hf]; exact eb') hl (ray_ne hb') w hw).imp id And.right, h0]
    · obtain ⟨r', hr', er', -⟩ := crv x hx h1
      refine ⟨s.opp, r', hr', r', hr', er', er', ?_⟩
      have : ∀ {z : ChordData}, OutS s X z → z.w.cum s.opp |r'| = z.w.cum s.opp 0 := fun hz =>
        cum_low (abs_nonneg _) fun w hw => by rw [hz.only] at hw; simp at hw
      have h2 : ∀ {z : ChordData}, OutS s X z → z.w.cum s.opp 0 = 0 := fun {z} hz => by
        exact Finset.sum_eq_zero fun j _ => by
          have h3 : ∀ y ∈ z.w.atSide s.opp, False := by rw [hz.only]; simp
          exact (h3 _ (List.get_mem (z.w.atSide s.opp) j)).elim
      rw [this h, this h', h2 h, h2 h']

end IGBlueprint.Lib.N14_1FinTrcFwd
