import IGBlueprint.Lib.N46_3FinArg
import IGBlueprint.Lib.N46_3FinLns
import IGBlueprint.Lib.N45_1FinMark

/-!
# Node 46.3: the lines through a boundary point at a visit

`Vd`: the data at a visit when the domains are bounded. A point of the closed half-plane at height `x` is joined to the left end by its
radius in the domain (`ray`), and a point of the closed past is joined to the right end inside the open past (`exists_inner`). `lin2` is the
proper path of both pieces.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N46_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet LineArg)
open IGBlueprint.Lib.N45_1Fin (lift chart impression_eq impression_turn impression_cont fin_cl lift_inj exp_cl bd lg)
open IGBlueprint.Lib.N46_3Fin.Ar (Pp)

/-- The data at a visit. -/
structure Vd (a b : Passage) (l : Lens) (c : Curve) (d : InwardLift) (θ : ℝ → ℝ) (s : ℝ) (y : ℂ) (P Q : Region) : Prop where
  ful : Ful a b l
  run : Run c (epr l) d θ
  L : ∀ t, d.L t = lpr l (c.run (θ t))
  clk : d.clock
  bdd : ∀ s, Bornology.IsBounded (d.regionAt s)
  vis : Vis c (θ (d.phys s)) y P Q

/-- **A path to the right end inside the past.** -/
theorem exists_inner {P : Region} (hP : Jd P) (h0 : pt 0 ∈ closure P) {q : Sph} (hq : q ∈ closure P) (hne : q ≠ pt 0) :
    ∃ σ : ℝ → Sph, Continuous σ ∧ σ 0 = q ∧ (∀ t > 0, σ t ∈ P) ∧ Tendsto σ atTop (𝓝 (pt 0)) := by
  obtain ⟨-, g, g1, -, g3, g4⟩ := hP
  rw [← g4] at h0 hq
  obtain ⟨u₀, hu₀, e₀⟩ := h0
  obtain ⟨u, hu, e⟩ := hq
  have hun : u ≠ u₀ := fun h => hne (by rw [← e, h, e₀])
  let τ : ℝ → ℝ := fun t => max t 0 / (1 + max t 0)
  have hp : ∀ t : ℝ, 0 < 1 + max t 0 := fun t => by linarith [le_max_right t 0]
  have hτc : Continuous τ := (by fun_prop : Continuous fun t : ℝ => max t 0).div (by fun_prop) fun t => (hp t).ne'
  have hτ0 : ∀ t, 0 ≤ τ t := fun t => div_nonneg (le_max_right _ _) (hp t).le
  have hτ1 : ∀ t, τ t < 1 := fun t => (div_lt_one (hp t)).2 (by linarith)
  let m : ℝ → ℂ := fun t => ((1 - τ t : ℝ) : ℂ) * u + (τ t : ℂ) * u₀
  have hmc : Continuous m := ((Complex.continuous_ofReal.comp (continuous_const.sub hτc)).mul continuous_const).add
    ((Complex.continuous_ofReal.comp hτc).mul continuous_const)
  have hm : ∀ t, m t ∈ closedBall (0:ℂ) 1 := fun t => by
    have := (convex_closedBall (0:ℂ) 1) hu hu₀ (sub_nonneg.2 (hτ1 t).le) (hτ0 t) (by ring)
    simpa [m, Complex.real_smul] using this
  refine ⟨g ∘ m, g1.comp_continuous hmc hm, ?_, fun t ht => ?_, ?_⟩
  · have : m 0 = u := by simp [m, τ]
    show g (m 0) = q
    rw [this, e]
  · have h1 : 0 < τ t := div_pos (lt_max_of_lt_left ht) (hp t)
    have h2 : m t ∈ ball (0:ℂ) 1 := by
      have := openSegment_subset_ball_of_ne hu hu₀ hun ⟨1 - τ t, τ t, sub_pos.2 (hτ1 t), h1, by ring, rfl⟩
      simpa [m, Complex.real_smul] using this
    rw [← g3]; exact mem_image_of_mem _ h2
  · have h1 : Tendsto τ atTop (𝓝 1) := by
      have h2 : Tendsto (fun t : ℝ => 1 - (1 + t)⁻¹) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ _ tendsto_id))
      rw [sub_zero] at h2
      refine h2.congr' ?_
      filter_upwards [eventually_ge_atTop 0] with t ht
      show _ = max t 0 / (1 + max t 0)
      rw [max_eq_left ht]
      have : (1:ℝ) + t ≠ 0 := by linarith
      field_simp; ring
    have h2 : Tendsto m atTop (𝓝 u₀) := by
      have h3 := ((Complex.continuous_ofReal.tendsto _).comp ((tendsto_const_nhds (x := (1:ℝ))).sub h1)).mul_const u |>.add
        (((Complex.continuous_ofReal.tendsto _).comp h1).mul_const u₀)
      simpa [Function.comp_def, m] using h3
    have h3 := (g1 u₀ hu₀).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨h2, Eventually.of_forall hm⟩)
    rwa [e₀] at h3

/-- The proper path: the radius at height `x`, then the path `σ` on the sheet `k`. -/
def lin2 (d : InwardLift) (l : Lens) (s x : ℝ) (k : ℤ) (σ : ℝ → Sph) (t : ℝ) : ℂ :=
  if t ≤ 0 then lift (d.f s) s (x + ((-t : ℝ) : ℂ) * Complex.I) else deck k (lpr l (σ t))

namespace Vd

variable {a b : Passage} {l : Lens} {c : Curve} {d : InwardLift} {θ : ℝ → ℝ} {s : ℝ} {y : ℂ} {P Q : Region} (V : Vd a b l c d θ s y P Q)
include V

theorem val : d.valid := V.run.valid

theorem zero_cl : pt 0 ∈ closure P := by
  rw [← V.vis.past]
  exact ⟨0, ⟨le_rfl, (V.run.clk.mem _).1.le⟩, V.run.cut.start⟩

theorem cl_half : closure P ⊆ closure half := closure_mono V.vis.ph

theorem cl_Aa {q : Sph} (hq : q ∈ closure P) (h0 : q ≠ pt 0) : q ∈ Aa ∧ ∃ t ≤ d.phys s, q = c.run (θ t) := by
  have h1 := hq
  rw [← V.vis.past] at h1
  obtain ⟨r, hr, e⟩ := h1
  have h2 : 0 < r := lt_of_le_of_ne hr.1 fun h => h0 (by rw [← e, ← h]; exact V.run.cut.start)
  obtain ⟨t, rfl⟩ := V.run.clk.surj r ⟨h2, hr.2.trans_lt (V.run.clk.mem _).2⟩
  exact ⟨e ▸ V.run.cut.mem (V.run.clk.mem t), t, V.run.clk.mono.le_iff_le.1 hr.2, e.symm⟩

/-- **The copies of the past.** -/
theorem mem_copy {z : ℂ} {j : ℤ} : z ∈ d.prefixCopy s j ↔ ∃ q ∈ closure P, q ≠ pt 0 ∧ z = deck j (lpr l q) := by
  constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    refine ⟨c.run (θ t), ?_, fun h => (V.run.cut.mem (V.run.clk.mem t)).2 (.inl h), by rw [V.L]⟩
    rw [← V.vis.past]
    exact ⟨θ t, ⟨(V.run.clk.mem t).1.le, V.run.clk.mono.monotone ht⟩, rfl⟩
  · rintro ⟨q, hq, h0, rfl⟩
    obtain ⟨-, t, ht, rfl⟩ := V.cl_Aa hq h0
    exact ⟨_, ⟨t, ht, rfl⟩, by rw [V.L]⟩

/-! ### The radius -/

theorem ray_in {z : ℂ} (hz : 0 < z.im) : Complex.exp (lift (d.f s) s z) ∈ d.regionAt s := by
  have h1 := (chart V.clk s).lift_exp hz.le (fin_cl V.val V.clk V.bdd s (exp_cl hz.le))
  have h2 : Complex.exp (Complex.I * z) ∈ D := by
    refine mem_ball_zero_iff.2 ?_
    rw [Complex.norm_exp, Real.exp_lt_one_iff]; simpa using hz
  have h3 := ((chart V.clk s).in_iff (exp_cl hz.le) h1.symm).2 h2
  rwa [N45_1Fin.points_region V.val] at h3

/-- A boundary value is not in the domain. -/
theorem bdy_out (x : ℝ) : Complex.exp (d.impression s x) ∉ d.regionAt s := fun h => by
  rw [impression_eq] at h
  have h1 := (chart V.clk s).lift_exp (z := x) (by simp) (fin_cl V.val V.clk V.bdd s (exp_cl (by simp)))
  rw [← N45_1Fin.points_region V.val] at h
  have h2 := ((chart V.clk s).in_iff (exp_cl (by simp)) h1.symm).1 h
  have h3 := mem_ball_zero_iff.1 h2
  rw [N45_1Fin.cis_eq, show ‖cis x‖ = 1 by unfold cis; exact Complex.norm_exp_ofReal_mul_I x] at h3
  exact lt_irrefl _ h3

theorem ray_cont (x : ℝ) : ContinuousOn (fun t : ℝ => lift (d.f s) s (x + ((-t : ℝ) : ℂ) * Complex.I)) (Iic 0) := by
  refine (chart V.clk s).lift_cont.comp (by fun_prop) fun t ht => ?_
  have h1 : 0 ≤ ((x : ℂ) + ((-t : ℝ) : ℂ) * Complex.I).im := by simpa using ht
  exact ⟨h1, fin_cl V.val V.clk V.bdd s (exp_cl h1)⟩

/-- **The left end of the radius.** -/
theorem ray_lim (x : ℝ) : Tendsto (fun t : ℝ => lift (d.f s) s (x + ((-t : ℝ) : ℂ) * Complex.I) - ((t : ℂ) + x * Complex.I)) atBot (𝓝 ((-s : ℝ) : ℂ)) := by
  have h1 : Tendsto (fun t : ℝ => Complex.exp (Complex.I * (x + ((-t : ℝ) : ℂ) * Complex.I))) atBot (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine Real.tendsto_exp_atBot.congr fun t => ?_
    rw [Complex.norm_exp]; congr 1; simp
  have h0 : (0:ℂ) ∈ D := mem_ball_self one_pos
  have h2 : ContinuousAt (bd (d.f s) s) 0 := by
    have h3 := (chart V.clk s).bd_cont 0 ⟨subset_closure h0, fin_cl V.val V.clk V.bdd s (subset_closure h0)⟩
    refine h3.continuousAt (mem_of_superset (isOpen_ball.mem_nhds h0) fun v hv => ⟨subset_closure hv, fin_cl V.val V.clk V.bdd s (subset_closure hv)⟩)
  have h3 : bd (d.f s) s 0 = ((-s : ℝ) : ℂ) := by rw [(chart V.clk s).bd_D h0, (chart V.clk s).lg_spec.2.1]
  have h4 := h2.tendsto.comp h1
  rw [h3] at h4
  refine h4.congr fun t => ?_
  show bd _ _ _ = Complex.I * _ + bd _ _ _ - _
  push_cast
  linear_combination (t:ℂ) * Complex.I_sq

end Vd

end IGBlueprint.Lib.N46_3Fin
