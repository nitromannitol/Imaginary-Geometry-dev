import IGBlueprint.Lib.N68_2FinIdx
import IGBlueprint.Lib.N62_7FinCrv
import IGBlueprint.Lib.N15_1Simple

/-!
# Node 68.2: the flank of a component, in the plane

`Pic γ τ Y`: the arms `Y s` are the paths `γ s` on `[0, τ s]`, up to the clock. `piece_of`: a short piece of the arm about its only visit of the generic point.
`flank_of`: the flank.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N68_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.ArcTurn (CTurns)
open IGBlueprint.Lib.N62_7Fin (Clk Clocked exists_clocked)
open IGBlueprint.Lib.N31_8Fin (side_preconnected side_near side_open)

/-- The arms are the paths up to the times `τ`. -/
structure Pic (γ : Side → ℝ → ℂ) (τ : Side → ℝ) (Y : Side → Curve) : Prop where
  time : ∀ s, τ s ∈ Ioo (0 : ℝ) 1
  real : ∀ s, γ s (τ s) ∉ H
  clock : ∀ s, ∃ φ, Clk φ ∧ ∀ x ∈ Icc (0 : ℝ) 1, (Y s).run (φ x) = pt (γ s (τ s * x))
  turn : ∀ s v A, Lft (γ s) v 0 (τ s) A → CTurns (Y s) v (A (τ s) - A 0)

variable {γ : Side → ℝ → ℂ} {τ : Side → ℝ} {Y : Side → Curve} {u z : ℂ} {D : Set ℂ} {f : Flattening} {s : Side} {R : ℝ}

/-- Each run value of an arm on a part is a value of the path. -/
theorem Clk.back {φ : ℝ → ℝ} (h : Clk φ) {a b x : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) (hx : x ∈ Icc (φ a) (φ b)) (hab : a ≤ b) :
    ∃ y ∈ Icc a b, φ y = x := by
  have h1 := h.maps ha
  have h2 := h.maps hb
  obtain ⟨y, hy, rfl⟩ := h.surj (show x ∈ Icc (0 : ℝ) 1 from ⟨h1.1.trans hx.1, hx.2.trans h2.2⟩)
  rcases le_total y a with h3 | h3
  · exact ⟨a, ⟨le_rfl, hab⟩, le_antisymm hx.1 (h.mono hy ha h3)⟩
  · rcases le_total b y with h4 | h4
    · exact ⟨b, ⟨hab, le_rfl⟩, le_antisymm (h.mono hb hy h4) hx.2⟩
    · exact ⟨y, ⟨h3, h4⟩, rfl⟩

theorem Pic.trace (h : Pic γ τ Y) (s : Side) : (Y s).trace = pt '' (γ s '' Icc 0 (τ s)) := by
  obtain ⟨φ, hφ, h1⟩ := h.clock s
  have hτ := (h.time s).1
  ext p; constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨y, hy, rfl⟩ := hφ.surj hx
    exact ⟨_, ⟨τ s * y, ⟨mul_nonneg hτ.le hy.1, mul_le_of_le_one_right hτ.le hy.2⟩, rfl⟩, (h1 y hy).symm⟩
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    have hy' : y / τ s ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hy.1 hτ.le, (div_le_one hτ).2 hy.2⟩
    exact ⟨φ (y / τ s), hφ.maps hy', by rw [h1 _ hy', mul_div_cancel₀ _ hτ.ne']⟩

/-- A part of a curve on which the run is injective. -/
theorem part_simple {c : Curve} {r t : ℝ} (hrt : r < t) (hi : InjOn c.run (Icc r t)) :
    (c.part r t).Simple ∧ (c.part r t).openTrace ⊆ c.run '' Ioo r t := by
  have hc : ContinuousOn (fun x => c.run (r + (t - r) * x)) (Icc (0 : ℝ) 1) := ((N17_2Window.continuous_run c).comp (by fun_prop)).continuousOn
  obtain ⟨φ, h⟩ := exists_clocked hc
  have hin : ∀ x ∈ Icc (0 : ℝ) 1, r + (t - r) * x ∈ Icc r t := fun x hx => ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
  have hrun : ∀ x ∈ Icc (0 : ℝ) 1, (c.part r t).run (φ x) = c.run (r + (t - r) * x) := h.run
  constructor
  · intro a ha b hb e
    obtain ⟨x, hx, rfl⟩ := h.surj ha
    obtain ⟨y, hy, rfl⟩ := h.surj hb
    rw [hrun x hx, hrun y hy] at e
    have h1 := hi (hin x hx) (hin y hy) e
    have h2 : (t - r) * x = (t - r) * y := by linarith
    rw [mul_left_cancel₀ (sub_ne_zero.2 hrt.ne') h2]
  · rintro _ ⟨a, ha, rfl⟩
    obtain ⟨x, hx, rfl⟩ := h.surj (Ioo_subset_Icc_self ha)
    have h0 : 0 < x := hx.1.lt_of_ne fun e => by rw [← e, h.zero] at ha; exact lt_irrefl _ ha.1
    have h1 : x < 1 := hx.2.lt_of_ne fun e => by rw [e, h.one] at ha; exact lt_irrefl _ ha.2
    exact ⟨_, ⟨by nlinarith, by nlinarith⟩, (hrun x hx).symm⟩

/-- **A small disc about the generic point**: the banks are there only near the visit `t`, in the arm. -/
theorem small_disc (h : Two γ u) (hB : Band γ) (d : Dsc γ u D f s z R) {t : ℝ} (hτ : τ s < 1) (ht : t ∈ Ioo 0 (τ s)) (e : γ s t = z) :
    ∃ N ∈ 𝓝 t, N ⊆ Ioo 0 (τ s) ∧ StrictMonoOn (fun r => (f.F (γ s r)).re) N ∧ (∀ r ∈ N, (f.F (γ s r)).im = 0) ∧ ∃ R' ∈ Ioc 0 R,
      ∀ s', ∀ r ∈ Icc (0 : ℝ) 1, ‖f.F (γ s' r)‖ < R' → s' = s ∧ r ∈ N := by
  have ht1 : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, (ht.2.trans hτ).le⟩
  obtain ⟨N, hN, hm, hre⟩ := (d.runs s t ht1 e).2
  refine ⟨N ∩ Ioo 0 (τ s), inter_mem hN (Ioo_mem_nhds ht.1 ht.2), inter_subset_right, hm.mono inter_subset_left, fun r hr => hre r hr.1, ?_⟩
  have key : ∀ s', ∃ r > 0, ∀ t' ∈ Icc (0 : ℝ) 1, ‖f.F (γ s' t')‖ < r → t' ∈ {t' | s' = s ∧ t' ∈ N ∩ Ioo 0 (τ s)} := fun s' =>
    far_off d.base (h.cont s') fun r hr hr' => by
      obtain ⟨rfl, -⟩ := d.runs s' r hr hr'
      obtain rfl := one_visit h hB d ht1 e hr hr'
      filter_upwards [inter_mem hN (Ioo_mem_nhds ht.1 ht.2)] with x hx using ⟨rfl, hx⟩
  choose ρ hρ hk using key
  refine ⟨min R (min (ρ .left) (ρ .right)), ⟨lt_min d.pos (lt_min (hρ _) (hρ _)), min_le_left _ _⟩, fun s' r hr hr' => hk s' r hr (hr'.trans_le ?_)⟩
  exact (min_le_right _ _).trans (by cases s'; exacts [min_le_left _ _, min_le_right _ _])

/-- **The piece of the arm.** -/
theorem piece_of (h : Two γ u) (k : Pic γ τ Y) (d : Dsc γ u D f s z R) {t : ℝ} (e : γ s t = z) {N : Set ℝ} (hN : N ∈ 𝓝 t) (hNs : N ⊆ Ioo 0 (τ s))
    (hm : StrictMonoOn (fun r => (f.F (γ s r)).re) N) (hre : ∀ r ∈ N, (f.F (γ s r)).im = 0) {R' : ℝ} (hR : R' ∈ Ioc 0 R)
    (hfar : ∀ s', ∀ r ∈ Icc (0 : ℝ) 1, ‖f.F (γ s' r)‖ < R' → s' = s ∧ r ∈ N) :
    ∃ r ∈ Ioo (0 : ℝ) 1, ∃ q ∈ Ioo r 1, ((Y s).part r q).Simple ∧
      ((Y s).part r q).trace ⊆ pt '' {v | ‖f.F v‖ < R' ∧ (f.F v).im = 0} ∧
      Disjoint ((Y s).part r q).openTrace ((Y s.opp).trace ∪ ((Y s).part 0 r).trace ∪ ((Y s).part q 1).trace) := by
  obtain ⟨φ, hφ, hrun⟩ := k.clock s
  have hτ := k.time s
  have hct : ContinuousAt (γ s) t := (h.cont s).continuousAt (Icc_mem_nhds (hNs (mem_of_mem_nhds hN)).1 ((hNs (mem_of_mem_nhds hN)).2.trans hτ.2))
  have hO : ∀ᶠ r in 𝓝 t, r ∈ N ∧ ‖f.F (γ s r)‖ < R' := by
    filter_upwards [hN, hct ((isOpen_dsc f R').mem_nhds (by rw [e]; show ‖f.F z‖ < R'; rw [d.base, norm_zero]; exact hR.1))] with r h1 h2 using ⟨h1, h2⟩
  obtain ⟨ε, hε, hO⟩ := Metric.eventually_nhds_iff.1 hO
  set p := t - ε / 2 with hp
  set q := t + ε / 2 with hq
  have hpq : ∀ r ∈ Icc p q, r ∈ N ∧ ‖f.F (γ s r)‖ < R' := fun r hr => hO (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1, hr.2])
  have hlt : p < q := by linarith
  have mp : p ∈ Icc p q := ⟨le_rfl, hlt.le⟩
  have mq : q ∈ Icc p q := ⟨hlt.le, le_rfl⟩
  have hinj : ∀ a ∈ N, ∀ b ∈ N, γ s a = γ s b → a = b := fun a ha b hb e => hm.injOn ha hb (by simp only [e])
  -- the times on the clock of the arm
  have hdiv : ∀ r ∈ Icc 0 (τ s), r / τ s ∈ Icc (0 : ℝ) 1 ∧ (Y s).run (φ (r / τ s)) = pt (γ s r) := fun r hr => by
    have h1 : r / τ s ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hr.1 hτ.1.le, (div_le_one hτ.1).2 hr.2⟩
    exact ⟨h1, by rw [hrun _ h1, mul_div_cancel₀ _ hτ.1.ne']⟩
  have hsub : ∀ a ∈ N, a ∈ Icc 0 (τ s) := fun a ha => Ioo_subset_Icc_self (hNs ha)
  obtain ⟨p1, p2⟩ := hdiv p (hsub p (hpq p mp).1)
  obtain ⟨q1, q2⟩ := hdiv q (hsub q (hpq q mq).1)
  have back : ∀ a b x, a ∈ Icc 0 (τ s) → b ∈ Icc 0 (τ s) → a ≤ b → x ∈ Icc (φ (a / τ s)) (φ (b / τ s)) → ∃ y ∈ Icc a b, φ (y / τ s) = x ∧ (Y s).run x = pt (γ s y) :=
    fun a b x ha hb hab hx => by
      obtain ⟨y, hy, rfl⟩ := Clk.back hφ (hdiv a ha).1 (hdiv b hb).1 hx (div_le_div_of_nonneg_right hab hτ.1.le)
      have h1 : τ s * y ∈ Icc a b := ⟨(div_le_iff₀' hτ.1).1 hy.1, (le_div_iff₀' hτ.1).1 hy.2⟩
      have h2 : τ s * y / τ s = y := mul_div_cancel_left₀ _ hτ.1.ne'
      exact ⟨τ s * y, h1, by rw [h2], by rw [← h2, (hdiv _ ⟨ha.1.trans h1.1, h1.2.trans hb.2⟩).2, h2]⟩
  set r₁ := φ (p / τ s) with hr1
  set r₂ := φ (q / τ s) with hr2
  have i1 := hφ.maps p1
  have i2 := hφ.maps q1
  have hr : r₁ < r₂ := by
    refine (hφ.mono p1 q1 (div_le_div_of_nonneg_right hlt.le hτ.1.le)).lt_of_ne fun e1 => hlt.ne (hinj p (hpq p mp).1 q (hpq q mq).1 ?_)
    exact OnePoint.coe_injective (p2.symm.trans ((congrArg _ e1).trans q2))
  have h0 : 0 < r₁ := i1.1.lt_of_ne fun e1 => by
    have h2 : (Y s).run r₁ = pt (γ s 0) := by
      have h3 := (hdiv 0 ⟨le_rfl, hτ.1.le⟩).2
      rw [zero_div, hφ.zero] at h3
      exact (congrArg _ e1.symm).trans h3
    have h3 : γ s p = γ s 0 := OnePoint.coe_injective (p2.symm.trans h2)
    exact (d.room _ ((hpq p mp).2.trans_le hR.2)).2 (h3.trans (h.zero s))
  have h1 : r₂ < 1 := i2.2.lt_of_ne fun e1 => by
    have h2 := (hdiv (τ s) ⟨hτ.1.le, le_rfl⟩).2
    rw [div_self hτ.1.ne', hφ.one, ← e1] at h2
    have h3 : γ s q = γ s (τ s) := OnePoint.coe_injective (q2.symm.trans h2)
    exact k.real s (h3 ▸ (d.room _ ((hpq q mq).2.trans_le hR.2)).1)
  have bk : ∀ x ∈ Icc r₁ r₂, ∃ y ∈ Icc p q, φ (y / τ s) = x ∧ (Y s).run x = pt (γ s y) := fun x hx =>
    back p q x (hsub p (hpq p mp).1) (hsub q (hpq q mq).1) hlt.le hx
  have hi : InjOn (Y s).run (Icc r₁ r₂) := fun a ha b hb e1 => by
    obtain ⟨y, hy, e2, e3⟩ := bk a ha
    obtain ⟨y', hy', e2', e3'⟩ := bk b hb
    rw [e3, e3'] at e1
    rw [← e2, ← e2', hinj y (hpq y hy).1 y' (hpq y' hy').1 (OnePoint.coe_injective e1)]
  obtain ⟨s1, s2⟩ := part_simple hr hi
  refine ⟨r₁, ⟨h0, hr.trans h1⟩, r₂, ⟨hr, h1⟩, s1, ?_, ?_⟩
  · rw [N15_1.trace_part _ i1.1 hr.le i2.2]
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, -, e3⟩ := bk x hx
    exact ⟨_, ⟨(hpq y hy).2, hre y (hpq y hy).1⟩, e3.symm⟩
  · refine disjoint_left.2 fun v hv hv' => ?_
    obtain ⟨x, hx, rfl⟩ := s2 hv
    obtain ⟨y, hy, e2, e3⟩ := bk x (Ioo_subset_Icc_self hx)
    obtain ⟨n1, n2⟩ := hpq y hy
    have y1 : p < y := hy.1.lt_of_ne fun e4 => by rw [← e2, ← e4] at hx; exact lt_irrefl _ hx.1
    have y2 : y < q := hy.2.lt_of_ne fun e4 => by rw [← e2, e4] at hx; exact lt_irrefl _ hx.2
    have other : ∀ b ∈ Icc 0 (τ s), (Y s).run x = pt (γ s b) → b = y := fun b hb e4 => by
      have e5 : γ s y = γ s b := OnePoint.coe_injective (e3.symm.trans e4)
      exact (hinj y n1 b (hfar s b ⟨hb.1, hb.2.trans hτ.2.le⟩ (e5 ▸ n2)).2 e5).symm
    rcases hv' with (hv' | hv') | hv'
    · rw [k.trace] at hv'
      obtain ⟨_, ⟨b, hb, rfl⟩, e4⟩ := hv'
      have e5 : γ s y = γ s.opp b := OnePoint.coe_injective (e3.symm.trans e4.symm)
      have := (hfar s.opp b ⟨hb.1, hb.2.trans (k.time _).2.le⟩ (e5 ▸ n2)).1
      cases s <;> simp [Side.opp] at this
    · rw [N15_1.trace_part _ le_rfl i1.1 i1.2] at hv'
      obtain ⟨x', hx', e4⟩ := hv'
      obtain ⟨b, hb, -, e5⟩ := back 0 p x' ⟨le_rfl, hτ.1.le⟩ (hsub p (hpq p mp).1) (hsub p (hpq p mp).1).1 (by rwa [zero_div, hφ.zero])
      have := other b ⟨hb.1, hb.2.trans (hsub p (hpq p mp).1).2⟩ (e4.symm.trans e5)
      linarith [hb.2]
    · rw [N15_1.trace_part _ i2.1 i2.2 le_rfl] at hv'
      obtain ⟨x', hx', e4⟩ := hv'
      obtain ⟨b, hb, -, e5⟩ := back q (τ s) x' (hsub q (hpq q mq).1) ⟨hτ.1.le, le_rfl⟩ (hsub q (hpq q mq).1).2 (by rwa [div_self hτ.1.ne', hφ.one])
      have := other b ⟨(hsub q (hpq q mq).1).1.trans hb.1, hb.2⟩ (e4.symm.trans e5)
      linarith [hb.1]

end IGBlueprint.Lib.N68_2Fin
