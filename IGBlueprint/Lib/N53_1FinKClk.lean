import IGBlueprint.Lib.N53_1FinKCvr

/-!
# Node 53.1, `HostStep`: clocks of prefixes and of a common stretch

`pre_clk`: a curve follows each curve of which it is a prefix. `early_clk`: a curve which shares an early stretch with a ray runs along the ray for a while.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N53_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N17_3Fin (Clocked clocked_fun)
open IGBlueprint.Lib.N63_1Fin (Mvs clk_inv clk_cont clk_strict)
open IGBlueprint.Lib.N28_4Fin (Ridge crv ck ck_mem ck_strictMono exists_ck run_ck)

local notation "I" => unitInterval

/-- **A curve follows each curve of which it is a prefix.** -/
theorem pre_clk {c c' : Curve} (h : c.Prefix c') (hne : ∃ r ∈ I, c.run r ≠ c.run 0) :
    ∃ σ : ℝ → ℝ, ContinuousOn σ I ∧ StrictMonoOn σ I ∧ MapsTo σ I I ∧ σ 0 = 0 ∧ ∀ r ∈ I, c'.run (σ r) = c.run r := by
  obtain ⟨t, ht, e⟩ := h
  have z0 : (0:ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
  obtain ⟨φ, k⟩ := N49_4Fin.part_clock c' 0 t
  rw [e] at k
  obtain ⟨r, hr, hne⟩ := hne
  have ht0 : 0 < t := by
    refine lt_of_le_of_ne ht.1 fun h0 => ?_
    have h1 : ∀ r ∈ I, c.run r = c'.run 0 := fun r hr => by
      obtain ⟨x, hx, rfl⟩ := k.surj hr
      rw [k.run x hx, ← h0]; simp
    exact hne ((h1 r hr).trans (h1 0 z0).symm)
  have hm' : Mvs c'.run := by
    obtain ⟨x, hx, e1⟩ := k.surj hr
    obtain ⟨y, hy, e2⟩ := k.surj z0
    have hI : ∀ x ∈ I, 0 + (t - 0) * x ∈ I := fun x hx => ⟨by have := mul_nonneg ht0.le hx.1; linarith, by have := mul_le_mul ht.2 hx.2 hx.1 zero_le_one; linarith⟩
    refine mvs_run (hI x hx) (hI y hy) fun h1 => hne ?_
    rw [← e1, ← e2, k.run x hx, k.run y hy]; exact h1
  have hq : Mvs fun s => c'.run (0 + (t - 0) * s) := by
    intro a ha b hb hab
    obtain ⟨x, hx, h1⟩ := hm' (t * a) ⟨mul_nonneg ht0.le ha.1, by have := mul_le_mul ht.2 ha.2 ha.1 zero_le_one; linarith⟩ (t * b)
      ⟨mul_nonneg ht0.le hb.1, by have := mul_le_mul ht.2 hb.2 hb.1 zero_le_one; linarith⟩ (mul_lt_mul_of_pos_left hab ht0)
    refine ⟨x / t, ⟨(le_div_iff₀ ht0).2 (by linarith [hx.1]), (div_le_iff₀ ht0).2 (by linarith [hx.2])⟩, ?_⟩
    show c'.run (0 + (t - 0) * (x / t)) ≠ c'.run (0 + (t - 0) * a)
    rwa [zero_add, zero_add, sub_zero, mul_div_cancel₀ _ ht0.ne']
  obtain ⟨ψ, p1, p2, p3, p4, p5⟩ := clk_inv k hq
  have h0 : ψ 0 = 0 := by
    obtain ⟨y, hy, e2⟩ := k.surj z0
    have h1 : φ 0 = 0 := le_antisymm (e2 ▸ k.mono z0 hy hy.1) (k.maps z0).1
    exact (clk_strict k hq).injOn (p3 z0) z0 ((p5 0 z0).trans h1.symm)
  refine ⟨fun r => t * ψ r, continuousOn_const.mul p1, fun a ha b hb hab => mul_lt_mul_of_pos_left (p2 ha hb hab) ht0, fun r hr => ?_, by simp [h0], fun r hr => ?_⟩
  · exact ⟨mul_nonneg ht0.le (p3 hr).1, by have := mul_le_mul ht.2 (p3 hr).2 (p3 hr).1 zero_le_one; linarith⟩
  · have := p4 r hr
    rw [this]; simp

theorem ck_continuous {x : ℝ → ℂ} {z : ℂ} (h : Ridge x z) : Continuous (ck h) := continuous_iff_continuousAt.2 fun s =>
  ((ck_strictMono h).strictMonoOn univ).continuousAt_of_image_mem_nhds univ_mem (mem_of_superset (Ioo_mem_nhds (ck_mem h s).1 (ck_mem h s).2) fun _ hr => by
    obtain ⟨t, ht⟩ := exists_ck h hr; exact ⟨t, mem_univ _, ht⟩)

theorem part_in (c : Curve) {u w a b : ℝ} (huw : u < w) (ha : u ≤ a) (hab : a ≤ b) (hb : b ≤ w) : (c.part a b).subarc (c.part u w) := by
  have hd := sub_pos.2 huw
  obtain ⟨κ, -, -, -, km, kmo, hk⟩ := N63_1Fin.sub_clock c u w
  have e : ∀ x, u + (w - u) * ((x - u) / (w - u)) = x := fun x => by rw [mul_div_cancel₀ _ hd.ne']; ring
  have h1 : 0 ≤ (a - u) / (w - u) := div_nonneg (by linarith) hd.le
  have h2 : (a - u) / (w - u) ≤ (b - u) / (w - u) := div_le_div_of_nonneg_right (by linarith) hd.le
  have h3 : (b - u) / (w - u) ≤ 1 := (div_le_one hd).2 (by linarith)
  have h4 := hk _ _ h1 h2 h3
  rw [e, e] at h4
  exact ⟨_, km ⟨h1, h2.trans h3⟩, _, ⟨kmo ⟨h1, h2.trans h3⟩ ⟨h1.trans h2, h3⟩ h2, (km ⟨h1.trans h2, h3⟩).2⟩, h4⟩

/-- **A curve which shares an early stretch with a ray.** -/
theorem early_clk {c : Curve} {Φ : SphereMap} {y : ℝ → ℂ} {z : ℂ} {V : Set Sph} (hy : Ridge y z) (hΦ : ContinuousOn Φ c.trace) (hΦi : InjOn Φ c.trace)
    (h : (c.map Φ).sharesEarly (crv y z) V) : ∃ ρ₀ ρ₁, ρ₀ < ρ₁ ∧ ∃ σ : ℝ → ℝ, ContinuousOn σ (Icc ρ₀ ρ₁) ∧ StrictMonoOn σ (Icc ρ₀ ρ₁) ∧
      (∀ ρ ∈ Icc ρ₀ ρ₁, σ ρ ∈ I ∧ Φ (c.run (σ ρ)) = pt (y ρ)) ∧ ∀ r ≤ ρ₁, pt (y r) ∈ V := by
  obtain ⟨s, hs, t, ht, u, hu, v, hv, hV, e⟩ := h
  obtain ⟨τ₀, rfl⟩ := exists_ck hy ht
  obtain ⟨τ₁, rfl⟩ := exists_ck hy (q := v) ⟨ht.1.trans hv.1, hv.2⟩
  have h01 : τ₀ < τ₁ := (ck_strictMono hy).lt_iff_lt.1 hv.1
  obtain ⟨d, hd, -, hi⟩ := hy.arc ((τ₀ + τ₁) / 2)
  set d' := min d ((τ₁ - τ₀) / 2) with hd'
  have hdp : 0 < d' := lt_min hd (by linarith)
  set ρ₀ := (τ₀ + τ₁) / 2 - d' with hρ₀
  set ρ₁ := (τ₀ + τ₁) / 2 + d' with hρ₁
  have a0 : τ₀ ≤ ρ₀ := by linarith [min_le_right d ((τ₁ - τ₀) / 2)]
  have a1 : ρ₁ ≤ τ₁ := by linarith [min_le_right d ((τ₁ - τ₀) / 2)]
  have a2 : ρ₀ < ρ₁ := by linarith
  have hi' : InjOn y (Icc ρ₀ ρ₁) := hi.mono (Icc_subset_Icc (by linarith [min_le_left d ((τ₁ - τ₀) / 2)]) (by linarith [min_le_left d ((τ₁ - τ₀) / 2)]))
  have hck := (ck_strictMono hy).monotone
  set b := crv y z with hb
  have hP : (b.part (ck hy ρ₀) (ck hy ρ₁)).subarc (b.part (ck hy τ₀) (ck hy τ₁)) :=
    part_in b (ck_strictMono hy h01) (hck a0) (hck a2.le) (hck a1)
  have e2 : b.part (ck hy ρ₀) (ck hy ρ₁) = Curve.ofFun fun r => pt (y (ρ₀ + (ρ₁ - ρ₀) * r)) :=
    N47_2Fin.part_of (G := fun r => pt (y r)) a2.le (ck_continuous hy).continuousOn (hck.monotoneOn _) fun r _ => run_ck hy r
  have hS : (Curve.ofFun fun r => pt (y (ρ₀ + (ρ₁ - ρ₀) * r))).subarc (Curve.ofFun (Φ ∘ c.run)) := by
    rw [← e2]
    rw [← e] at hP
    exact N63_1Fin.subarc_trans hP ⟨s, ⟨hs.1.le, hs.2.le⟩, u, ⟨hu.1.le, hu.2.le⟩, rfl⟩
  have hqc : ContinuousOn (Φ ∘ c.run) I := hΦ.comp (N17_2Window.continuous_run c).continuousOn fun x hx => mem_image_of_mem _ hx
  have hgi : InjOn (fun r => pt (y r)) (Icc ρ₀ ρ₁) := fun a ha a' ha' h => hi' ha ha' (OnePoint.coe_injective h)
  have hMv : Mvs (Φ ∘ c.run) := by
    have h1 : ∃ x ∈ I, ∃ x' ∈ I, c.run x ≠ c.run x' := by
      by_contra hcon
      push Not at hcon
      obtain ⟨v, hv, v', hv', e⟩ := hS
      obtain ⟨φ, hφ⟩ := clocked_fun hqc
      have h2 : ∀ x ∈ I, (Curve.ofFun (Φ ∘ c.run)).run x = Φ (c.run 0) := fun x hx => by
        obtain ⟨x', hx', rfl⟩ := hφ.surj hx
        exact (hφ.run x' hx').trans (congrArg Φ (hcon _ hx' _ ⟨le_rfl, zero_le_one⟩))
      rw [← e2] at e
      have h3 := congrArg Curve.start e
      have h4 := congrArg Curve.finish e
      rw [N47_3Fin.run_part_zero, N47_3Fin.run_part_zero, h2 _ hv, run_ck] at h3
      rw [N47_3Fin.run_part_one, N47_3Fin.run_part_one, h2 _ ⟨hv.1.trans hv'.1, hv'.2⟩, run_ck] at h4
      exact a2.ne (hgi ⟨le_rfl, a2.le⟩ ⟨a2.le, le_rfl⟩ (h3.symm.trans h4))
    obtain ⟨x, hx, x', hx', hne⟩ := h1
    intro v hv v' hv' hvv
    obtain ⟨t, ht, h2⟩ := mvs_run hx hx' hne v hv v' hv' hvv
    exact ⟨t, ht, fun e => h2 (hΦi ⟨t, ⟨hv.1.trans ht.1, ht.2.trans hv'.2⟩, rfl⟩ ⟨v, hv, rfl⟩ e)⟩
  obtain ⟨σ, s1, s2, s3⟩ := follow (g := fun r => pt (y r)) a2 (OnePoint.continuous_coe.comp hy.cont).continuousOn hgi hqc hMv hS
  refine ⟨ρ₀, ρ₁, a2, σ, s1, s2, s3, fun r hr => hV (.inr ?_)⟩
  have hm : ck hy r ∈ Icc 0 (ck hy τ₁) := ⟨(ck_mem hy r).1.le, hck (hr.trans a1)⟩
  have h1 : 0 < ck hy τ₁ := (ck_mem hy τ₁).1
  rw [N15_1.trace_part b le_rfl h1.le hv.2.le]
  exact ⟨ck hy r, hm, run_ck hy r⟩

end IGBlueprint.Lib.N53_1Fin
