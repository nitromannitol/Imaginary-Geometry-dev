import InteractingSLE.Spec.Sec7.R6FcCore
import IGBlueprint.Lib.N72_8FinTtcGam
import IGBlueprint.Lib.N5_3LiftBase

/-!
# Node 72.8, `TurnCone`: the clauses of the slit

From `Geo`: `Γ` is one to one up to the base; ahead of the root it runs along the rest of the strand (`ahead`), at the root it is `0` (`zero`), behind the root it goes to the points `> 0` of the
line with the height of the flank (`behind`); its argument can be taken with the limit `0` behind the root (`exists_arg`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N72_8Fin.Ttc

open IGBlueprint IGBlueprint.Lib
open InteractingSLE.R16 (IsRealBoundaryConformal)
open QuantumZipper (Hbar)

variable {D : Dat} {r₁ : ℝ} {m : ℤ} {Γ : ℂ → ℂ} {n : ℝ → ℝ}

namespace Geo

theorem real_in {x : ℝ} (hx : x ∈ Ioo (-r₁) r₁) : 0 ≤ ((x : ℝ) : ℂ).im ∧ ‖((x : ℝ) : ℂ)‖ < r₁ :=
  ⟨(Complex.ofReal_im x).ge, by rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_lt.2 hx⟩

theorem cases {z : ℂ} (h1 : 0 ≤ z.im) (h2 : ‖z‖ < r₁) : z ∈ halfDisk r₁ ∨ ∃ x ∈ Ioo (-r₁) r₁, z = ((x : ℝ) : ℂ) := by
  rcases h1.lt_or_eq with h3 | h3
  · exact .inl ⟨h3, mem_ball_zero_iff.2 h2⟩
  · have e : z = ((z.re : ℝ) : ℂ) := Complex.ext rfl (by simpa using h3.symm)
    rw [e, Complex.norm_real, Real.norm_eq_abs, abs_lt] at h2
    exact .inr ⟨z.re, h2, e⟩

theorem mem_tr (g : Geo D r₁ m Γ n) (h : D.Ok) {x : ℝ} (hx : x ∈ Ioo (-r₁) r₁) : D.A.run (n x) ∈ D.A.trace := by
  have h1 := g.nmaps (Ioo_subset_Icc_self hx)
  exact ⟨n x, ⟨h.hq₀.trans h1.1.le, h1.2.le.trans h.hw₀⟩, rfl⟩

theorem inj (g : Geo D r₁ m Γ n) (h : D.Ok) : InjOn Γ {z | 0 ≤ z.im ∧ ‖z‖ < r₁} := by
  intro z hz z' hz' e
  rcases cases hz.1 hz.2 with h1 | ⟨x, hx, rfl⟩ <;> rcases cases hz'.1 hz'.2 with h2 | ⟨x', hx', rfl⟩
  · exact g.injh h1 h2 e
  · exact absurd (by rw [e, g.base x' hx']; exact g.mem_tr h hx') (g.off z h1).2
  · exact absurd (by rw [← e, g.base x hx]; exact g.mem_tr h hx) (g.off z' h2).2
  · have h3 : D.A.run (n x) = D.A.run (n x') := by rw [← g.base x hx, ← g.base x' hx', e]
    have k1 := g.nmaps (Ioo_subset_Icc_self hx)
    have k2 := g.nmaps (Ioo_subset_Icc_self hx')
    have h4 := h.simA ⟨h.hq₀.trans k1.1.le, k1.2.le.trans h.hw₀⟩ ⟨h.hq₀.trans k2.1.le, k2.2.le.trans h.hw₀⟩ h3
    rw [g.nanti.injOn (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hx') h4]

theorem pt_cl (g : Geo D r₁ m Γ n) {z : ℂ} (h1 : 0 ≤ z.im) (h2 : ‖z‖ < r₁) : pt (Γ z) ∈ closure half := N4_5.pt_mem_closure_half (g.im z h1 h2)

theorem creal (g : Geo D r₁ m Γ n) : ContinuousOn (fun x : ℝ => Γ x) (Ioo (-r₁) r₁) :=
  g.cont.comp Complex.continuous_ofReal.continuousOn fun _ hx => real_in hx

theorem n_ahead (g : Geo D r₁ m Γ n) {x : ℝ} (hx : x ∈ Icc (-r₁) 0) : n x ∈ Ico D.v D.w₀ := by
  have h1 : x ∈ Icc (-r₁) r₁ := ⟨hx.1, hx.2.trans g.rad.le⟩
  refine ⟨?_, (g.nmaps h1).2⟩
  rw [← g.nzero]; exact g.nanti.antitoneOn h1 ⟨by linarith [g.rad], g.rad.le⟩ hx.2

/-- The clock of the rest of the strand on the base ahead. -/
theorem clk (g : Geo D r₁ m Γ n) (h : D.Ok) : ContinuousOn (fun x => D.κ (n x)) (Icc (-r₁) 0) ∧ StrictAntiOn (fun x => D.κ (n x)) (Icc (-r₁) 0) ∧ D.κ (n 0) = 0 := by
  have hs : Icc (-r₁) 0 ⊆ Icc (-r₁) r₁ := Icc_subset_Icc le_rfl g.rad.le
  have hm : MapsTo n (Icc (-r₁) 0) (Ico D.v D.s₁) := fun x hx => ⟨(g.n_ahead hx).1, (g.n_ahead hx).2.trans_le h.hs₁.1⟩
  exact ⟨h.rest.cont.comp (g.ncont.mono hs) hm, fun a ha b hb hab => h.rest.mono (hm hb) (hm ha) (g.nanti (hs ha) (hs hb) hab), by rw [g.nzero]; exact h.rest.zero⟩

/-- **Ahead of the root the base goes to the rest of the strand.** -/
theorem ahead (g : Geo D r₁ m Γ n) (h : D.Ok) : ∀ x ∈ Ioc (-r₁) 0, D.X₁.path.run (D.κ (n x)) = pt (Γ x) := by
  obtain ⟨c1, c2, c3⟩ := g.clk h
  have hS : Ioc (-r₁) 0 ⊆ Ioo (-r₁) r₁ := fun x hx => ⟨hx.1, hx.2.trans_lt g.rad⟩
  have cL : ContinuousOn (fun x => D.X₁.path.run (D.κ (n x))) (Ioc (-r₁) 0) := (N17_2Window.continuous_run D.X₁.path).comp_continuousOn (c1.mono Ioc_subset_Icc_self)
  have cR : ContinuousOn (fun x : ℝ => pt (Γ x)) (Ioc (-r₁) 0) := OnePoint.continuous_coe.comp_continuousOn (g.creal.mono hS)
  intro x₀ hx₀
  by_contra hne
  have h1 : ∀ᶠ x in 𝓝[Ioc (-r₁) 0] x₀, D.X₁.path.run (D.κ (n x)) ≠ pt (Γ x) :=
    ((cL x₀ hx₀).prodMk (cR x₀ hx₀)).eventually (isClosed_diagonal.isOpen_compl.mem_nhds (show (D.X₁.path.run (D.κ (n x₀)), pt (Γ x₀)) ∈ (diagonal Sph)ᶜ from hne))
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhdsWithin_iff.1 h1
  set a := max (-r₁) (x₀ - ε) with ha
  have ha0 : a < x₀ := max_lt hx₀.1 (by linarith)
  obtain ⟨a', haa', ha'⟩ := exists_between ha0
  have i1 : Icc a' x₀ ⊆ Icc (-r₁) 0 := Icc_subset_Icc ((le_max_left _ _).trans haa'.le) hx₀.2
  have m1 := i1 ⟨ha'.le, le_rfl⟩
  have m2 := i1 ⟨le_rfl, ha'.le⟩
  have t1 : D.κ (n x₀) < D.κ (n a') := c2 m2 m1 ha'
  obtain ⟨o, ho, hoh⟩ := h.nice₁.leaves (D.κ (n x₀)) (D.κ (n a')) (h.run_Z (g.n_ahead m1)).1.1 t1 (h.run_Z (g.n_ahead m2)).1.2
  obtain ⟨x, hx, rfl⟩ := intermediate_value_Icc' ha'.le (c1.mono i1) (Ioo_subset_Icc_self ho)
  have hxS : x ∈ Ioc (-r₁) 0 := ⟨((le_max_left _ _).trans_lt haa').trans_le hx.1, hx.2.trans hx₀.2⟩
  have hxb : x ∈ ball x₀ ε := by
    rw [mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hx.1, (le_max_right (-r₁) (x₀ - ε)).trans_lt haa'], by linarith [hx.2]⟩
  refine hb ⟨hxb, hxS⟩ ?_
  have e1 := (h.run_Z (g.n_ahead (Ioc_subset_Icc_self hxS))).2.2
  have e2 := g.base x (hS hxS)
  have k1 : pt (Γ x) ∈ half := by
    by_contra hn
    refine N77_3Fin.Sup.ext_out h.rest.chart.1 (g.pt_cl (real_in (hS hxS)).1 (real_in (hS hxS)).2) hn ?_
    rw [e2, ← e1]; exact ⟨_, hoh, rfl⟩
  exact h.rest.chart.1.1.2.2.1.injOn hoh k1 (e1.trans e2.symm)

theorem zero (g : Geo D r₁ m Γ n) (h : D.Ok) : Γ 0 = 0 := by
  have h1 := g.ahead h 0 ⟨by linarith [g.rad], le_rfl⟩
  rw [(g.clk h).2.2, h.nice₁.start, Complex.ofReal_zero] at h1
  exact (OnePoint.coe_injective h1).symm

/-- **Behind the root the base goes to the line.** -/
theorem real_behind (g : Geo D r₁ m Γ n) (h : D.Ok) {x : ℝ} (hx : x ∈ Ioo 0 r₁) : (Γ x).im = 0 := by
  have hx' : x ∈ Ioo (-r₁) r₁ := ⟨by linarith [hx.1, g.rad], hx.2⟩
  by_contra hne
  have h1 : pt (Γ x) ∈ half := ⟨_, lt_of_le_of_ne (g.im _ (real_in hx').1 (real_in hx').2) (Ne.symm hne), rfl⟩
  have h2 := (h.Z_off h1).2
  rw [g.base x hx', h.past_eq] at h2
  have h3 := g.nmaps (Ioo_subset_Icc_self hx')
  refine h2 ⟨n x, ⟨h.hq₀.trans h3.1.le, ?_⟩, rfl⟩
  rw [← g.nzero]; exact g.nanti.antitoneOn ⟨by linarith [g.rad], g.rad.le⟩ (Ioo_subset_Icc_self hx') hx.1.le

theorem rbc (g : Geo D r₁ m Γ n) (h : D.Ok) {x : ℝ} (hx : x ∈ Ioo 0 r₁) : ∃ δ > 0, H ∩ ball (x : ℂ) δ ⊆ halfDisk r₁ ∧ Ioo (x - δ) (x + δ) ⊆ Ioo 0 r₁ ∧
    IsRealBoundaryConformal Γ x δ := by
  set δ := min x (r₁ - x) with hδ
  have h1 : ∀ z ∈ ball (x : ℂ) δ, ‖z‖ < r₁ := fun z hz => by
    have h2 := norm_le_norm_add_norm_sub' z (x : ℂ)
    rw [mem_ball_iff_norm] at hz
    rw [Complex.norm_real, Real.norm_of_nonneg hx.1.le] at h2
    linarith [min_le_right x (r₁ - x)]
  have h2 : Ioo (x - δ) (x + δ) ⊆ Ioo 0 r₁ := fun y hy => ⟨by linarith [hy.1, min_le_left x (r₁ - x)], by linarith [hy.2, min_le_right x (r₁ - x)]⟩
  have h3 : H ∩ ball (x : ℂ) δ ⊆ halfDisk r₁ := fun z hz => ⟨hz.1, mem_ball_zero_iff.2 (h1 z hz.2)⟩
  refine ⟨δ, lt_min hx.1 (by linarith [hx.2]), h3, h2, g.diff.mono h3, g.cont.mono fun z hz => ⟨hz.1, h1 z hz.2⟩, fun z hz h0 => ?_, g.maps.mono_left h3, g.injh.mono h3⟩
  have e : z = ((z.re : ℝ) : ℂ) := Complex.ext rfl (by simpa using h0)
  rw [e]
  refine g.real_behind h (h2 ?_)
  rw [e, mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt] at hz
  exact ⟨by linarith [hz.1], by linarith [hz.2]⟩

/-- **Behind the root the map is increasing.** -/
theorem mono (g : Geo D r₁ m Γ n) (h : D.Ok) : StrictMonoOn (fun x : ℝ => (Γ x).re) (Ico 0 r₁) := by
  have key : ∀ c ∈ Ioo 0 r₁, StrictMonoOn (fun x : ℝ => (Γ x).re) (Icc 0 c) := fun c hc => by
    have hs : Icc 0 c ⊆ Ioo (-r₁) r₁ := fun y hy => ⟨by linarith [hy.1, g.rad], hy.2.trans_lt hc.2⟩
    have him : ∀ y ∈ Icc 0 c, (Γ y).im = 0 := fun y hy => by
      rcases hy.1.eq_or_lt with h0 | h0
      · rw [← h0, Complex.ofReal_zero, g.zero h]; rfl
      · exact g.real_behind h ⟨h0, hy.2.trans_lt hc.2⟩
    have hi : InjOn (fun x : ℝ => (Γ x).re) (Icc 0 c) := fun a ha b hb e =>
      Complex.ofReal_injective (g.inj h (real_in (hs ha)) (real_in (hs hb)) (Complex.ext e (by rw [him a ha, him b hb])))
    rcases (Complex.continuous_re.comp_continuousOn (g.creal.mono hs)).strictMonoOn_of_injOn_Icc' hc.1.le hi with h1 | h1
    · exact h1
    · exfalso
      obtain ⟨δ, hδ, -, h2, hR⟩ := g.rbc h (x := c / 2) ⟨by linarith [hc.1], by linarith [hc.1, hc.2]⟩
      have h3 := InteractingSLE.Sec7.R6Fc.strictMonoOn_re_of_isRealBoundaryConformal hR
      have hc1 := hc.1
      have e0 : 0 < min δ c := lt_min hδ hc.1
      have m1 := min_le_left δ c
      have m2 := min_le_right δ c
      have a1 := h3 (a := c / 2) (b := c / 2 + min δ c / 4) ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
      have a2 := h1 (a := c / 2) (b := c / 2 + min δ c / 4) ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
      exact lt_asymm a1 a2
  intro a ha b hb hab
  have hb' : b ∈ Ioo 0 r₁ := ⟨ha.1.trans_lt hab, hb.2⟩
  exact key b hb' ⟨ha.1, hab.le⟩ ⟨hb'.1.le, le_rfl⟩ hab

theorem pos (g : Geo D r₁ m Γ n) (h : D.Ok) {x : ℝ} (hx : x ∈ Ioo 0 r₁) : 0 < (Γ x).re := by
  have := g.mono h ⟨le_rfl, g.rad⟩ ⟨hx.1.le, hx.2⟩ hx.1
  simpa only [Complex.ofReal_zero, g.zero h, Complex.zero_re] using this

/-- **The height of the flank.** -/
theorem flank (g : Geo D r₁ m Γ n) (h : D.Ok) {x : ℝ} (hx : x ∈ Ioo 0 r₁) : ∀ y ∈ Ioc 0 (Γ x).re, y ∉ D.w₁.marks ∧ D.w₁.heights (dual D.p.K) y = lam (dual D.p.K) := by
  obtain ⟨x', h1, h2⟩ := exists_between hx.2
  have hx' : x' ∈ Ioo 0 r₁ := ⟨hx.1.trans h1, h2⟩
  have h3 := g.mono h ⟨hx.1.le, hx.2⟩ ⟨hx'.1.le, hx'.2⟩ h1
  intro y hy
  refine h.rest.flank (Γ x').re (g.pos h hx') (fun y' hy' => ?_) y ⟨hy.1, hy.2.trans_lt h3⟩
  have hs : Icc 0 x' ⊆ Ioo (-r₁) r₁ := fun u hu => ⟨by linarith [hu.1, g.rad], hu.2.trans_lt h2⟩
  have hc := intermediate_value_Icc hx'.1.le (Complex.continuous_re.comp_continuousOn (g.creal.mono hs))
  simp only [Function.comp_apply, Complex.ofReal_zero, g.zero h, Complex.zero_re] at hc
  obtain ⟨u, hu, e⟩ := hc (Ioc_subset_Icc_self hy')
  have hu0 : 0 < u := lt_of_le_of_ne hu.1 fun e0 => by
    rw [← e0] at e
    dsimp only at e
    rw [Complex.ofReal_zero, g.zero h] at e; exact hy'.1.ne e
  have hu' : u ∈ Ioo 0 r₁ := ⟨hu0, hu.2.trans_lt h2⟩
  have e1 : Γ u = ((y' : ℝ) : ℂ) := Complex.ext e (by rw [g.real_behind h hu', Complex.ofReal_im])
  have e2 := g.base u (hs hu)
  rw [e1] at e2
  have h4 := g.nmaps (Ioo_subset_Icc_self (hs hu))
  exact ⟨n u, ⟨h.hs₀.2.trans_lt h4.1, by rw [← g.nzero]; exact g.nanti ⟨by linarith [g.rad], g.rad.le⟩ (Ioo_subset_Icc_self (hs hu)) hu0⟩, e2.symm⟩

/-- **The argument** with the limit `0` behind the root. -/
theorem exists_arg (g : Geo D r₁ m Γ n) (h : D.Ok) : ∃ a, Lift (halfDisk r₁) Γ a ∧ ∀ x ∈ Ioo 0 r₁, Tendsto a (𝓝[H] (x : ℂ)) (𝓝 0) := by
  have hv : Convex ℝ (halfDisk r₁) := (convex_halfSpace_im_gt 0).inter (convex_ball _ _)
  have ho := N26_2.isOpen_halfDisk r₁
  have hr := g.rad
  have hz₀ : (((r₁ / 2 : ℝ) : ℂ) * Complex.I) ∈ halfDisk r₁ := by
    refine ⟨?_, ?_⟩
    · show 0 < (((r₁ / 2 : ℝ) : ℂ) * Complex.I).im
      rw [Complex.mul_I_im, Complex.ofReal_re]; positivity
    · rw [mem_ball_zero_iff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; linarith
  have hd : ∀ z ∈ halfDisk r₁, deriv Γ z ≠ 0 := fun z hz => QuantumZipper.CA.deriv_ne_zero_of_injOn ho g.diff g.injh hz
  obtain ⟨a, a1, -, a2⟩ := N5_3LiftBase.exists_arg_lift_convex hv (g.diff.deriv ho).continuousOn hd hz₀ (N59_2Fin.argOf_principal (hd _ hz₀))
  obtain ⟨k, hk⟩ := arg_base (φ := Γ) (a := a) (S := Ioo 0 r₁) isPreconnected_Ioo fun x hx => by
    obtain ⟨δ, hδ, h1, -, h2⟩ := g.rbc h hx
    exact ⟨δ, hδ, h2, a1.mono h1, fun z hz => a2 z (h1 hz)⟩
  refine ⟨_, Goi.lift_turn ⟨a1, a2⟩ (-k), fun x hx => ?_⟩
  have h3 := (hk x hx).add_const (2 * π * ((-k : ℤ) : ℝ))
  have e : (k : ℝ) * (2 * π) + 2 * π * ((-k : ℤ) : ℝ) = 0 := by push_cast; ring
  rwa [e] at h3

end Geo

end IGBlueprint.Lib.N72_8Fin.Ttc
