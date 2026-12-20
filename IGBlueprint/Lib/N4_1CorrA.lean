import IGBlueprint.Lib.N4_1CorrH
import IGBlueprint.Lib.N4_1Avoid
import IGBlueprint.Lib.N4_2Core
import IGBlueprint.Lib.N2_2Ref

/-! # Node 4.1: assembly of the corridor clause

* `harmonicAt_comp`: a harmonic function composed with a holomorphic map is harmonic.
* `argOf_mul'`, `harmonicOnNhd_lift`: a continuous lift of the argument of a nonvanishing
  holomorphic derivative is harmonic (locally the imaginary part of a logarithm).
* `VSide q`: the conditional-domain side of the corridor comparison (item 2 of report 2320).
* **`corridorClause_of_vside`**: `CorridorClause q` from `VSide q`, with the half-plane side
  (`equivalent_restrict_half`) and the mean shift (`equivalent_ref_shift`) proved.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped ENNReal Real

namespace IGBlueprint.Lib.N4_1

open IGBlueprint LQGMetric IGBlueprint.Lib.N25_2

/-- A harmonic function composed with a holomorphic map is harmonic. -/
theorem harmonicAt_comp {m : ℂ → ℝ} {f : ℂ → ℂ} {z : ℂ}
    (hm : InnerProductSpace.HarmonicAt m (f z)) (hf : AnalyticAt ℂ f z) :
    InnerProductSpace.HarmonicAt (m ∘ f) z := by
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.1
    (InnerProductSpace.isOpen_setOfPred_harmonicAt (f := m)) (f z) hm
  have hmR : InnerProductSpace.HarmonicOnNhd m (ball (f z) R) := fun x hx => hball hx
  obtain ⟨F, hF, hFre⟩ := hmR.exists_analyticOnNhd_ball_re_eq
  have hev : ∀ᶠ x in 𝓝 z, f x ∈ ball (f z) R :=
    hf.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (mem_ball_self hR))
  have heq : (fun x => (F (f x)).re) =ᶠ[𝓝 z] m ∘ f := by
    filter_upwards [hev] with x hx
    exact hFre hx
  exact (InnerProductSpace.harmonicAt_congr_nhds heq).1
    (((hF (f z) (mem_ball_self hR)).comp hf).harmonicAt_re)

theorem argOf_mul' {α β : ℝ} {u v : ℂ} (hu : ArgOf α u) (hv : ArgOf β v) :
    ArgOf (α + β) (u * v) := by
  refine ⟨mul_ne_zero hu.1 hv.1, ?_⟩
  conv_lhs => rw [hu.2, hv.2]
  rw [norm_mul, IGBlueprint.cis, IGBlueprint.cis, IGBlueprint.cis, ofReal_mul, ofReal_add,
    add_mul, Complex.exp_add]
  ring

/-- **A continuous lift of the argument of a nonvanishing holomorphic derivative is harmonic.** -/
theorem harmonicOnNhd_lift {O : Set ℂ} (hO : IsOpen O) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f O) {a : ℂ → ℝ} (ha : Lift O f a) :
    InnerProductSpace.HarmonicOnNhd a O := by
  intro z₀ hz₀
  have hfa : AnalyticAt ℂ f z₀ := hf.analyticAt (hO.mem_nhds hz₀)
  have hd0 : deriv f z₀ ≠ 0 := (ha.2 z₀ hz₀).1
  set g : ℂ → ℂ := fun x => deriv f x / deriv f z₀ with hg
  have hga : AnalyticAt ℂ g z₀ := hfa.deriv.div analyticAt_const hd0
  have hg0 : g z₀ = 1 := div_self hd0
  have hLa : AnalyticAt ℂ (fun x => log (g x)) z₀ :=
    hga.clog (by rw [hg0]; exact one_mem_slitPlane)
  set b : ℂ → ℝ := fun x => a z₀ + (log (g x)).im with hb
  have hbh : InnerProductSpace.HarmonicAt b z₀ :=
    (InnerProductSpace.harmonicAt_const (a z₀)).add hLa.harmonicAt_im
  -- `a` and `b` are lifts of the same argument, continuous and equal at `z₀`
  have hgne : ∀ᶠ x in 𝓝 z₀, g x ≠ 0 :=
    hga.continuousAt.eventually_ne (by rw [hg0]; exact one_ne_zero)
  have hcont : ContinuousAt (fun x => a x - b x) z₀ :=
    ((ha.1.continuousAt (hO.mem_nhds hz₀))).sub
      (continuousAt_const.add (continuous_im.continuousAt.comp hLa.continuousAt))
  have hval : a z₀ - b z₀ = 0 := by
    simp only [hb, hg0, log_one, zero_im, add_zero, sub_self]
  have hsmall : ∀ᶠ x in 𝓝 z₀, |a x - b x| < 2 * π := by
    have := hcont.eventually (Metric.ball_mem_nhds (a z₀ - b z₀) Real.two_pi_pos)
    filter_upwards [this] with x hx
    change dist (a x - b x) (a z₀ - b z₀) < 2 * π at hx
    rw [hval, Real.dist_eq, sub_zero] at hx
    exact hx
  have heq : a =ᶠ[𝓝 z₀] b := by
    filter_upwards [hsmall, hgne, hO.mem_nhds hz₀] with x hx hgx hxO
    have h1 : ArgOf (a x) (deriv f x) := ha.2 x hxO
    have h2 : ArgOf (b x) (deriv f x) := by
      have hlog : (log (g x)).im = arg (g x) := log_im _
      have hmul := argOf_mul' (ha.2 z₀ hz₀) (N4_2.argOf_arg hgx)
      have e : deriv f z₀ * g x = deriv f x := by
        simp only [hg]; field_simp
      rw [e] at hmul
      simp only [hb, hlog]
      exact hmul
    have he := (N4_2.exp_eq_unit h1).trans (N4_2.exp_eq_unit h2).symm
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 he
    have hk0 : k = 0 := by
      have habs : |(k : ℝ) * (2 * π)| < 2 * π := by
        rw [show (k : ℝ) * (2 * π) = a x - b x by linarith]
        exact hx
      rw [abs_mul, abs_of_pos Real.two_pi_pos] at habs
      have : |(k : ℝ)| < 1 := by nlinarith [Real.two_pi_pos]
      have h' : |k| < 1 := by exact_mod_cast this
      exact Int.abs_lt_one_iff.1 h'
    rw [hk, hk0]
    simp
  exact (InnerProductSpace.harmonicAt_congr_nhds heq.symm).1 hbh

/-! ### The corridor clause -/

/-- **The conditional-domain side** of the corridor comparison (item 2 of report 2320): the field
of the conditional domain `V`, read in the corridor chart, is equivalent to the zero-boundary
field of the corridor plus the pulled-back mean. -/
def VSide (q : ℝ) : Prop :=
  ∀ (C : Corridor) (V : Window) (w : Word) (m : ℂ → ℝ), C.fits V → w.ordered →
    Harmonic (points V) m → C.matched q w m →
    Equivalent ((gffLaw V m).map (coordField C.obs C.f C.a (chi q)))
      (ref C.outer C.obs fun z => m (C.f z) - chi q * C.a z)

/-- **The corridor clause from the conditional-domain side.** -/
theorem corridorClause_of_vside {q : ℝ} (hV : VSide q) : CorridorClause q := by
  intro C V w m hfit hw hm hmat
  have hfit' := hfit
  obtain ⟨-, -, hOH, hObreg, hObc, hclO, hObO, -, -, -, hfd, -, hfmaps, hlift, hcont⟩ := hfit'
  have hne : (points C.obs).Nonempty := hObreg.2.nonempty
  have hMc : ContinuousOn (w.mean q) H := N2_2Integrand.continuousOn_mean w q
  have hM : LocallyIntegrableOn (w.mean q) (points hWin) :=
    hMc.locallyIntegrableOn hWin.isOpen.measurableSet
  have hcon : ∀ x : ℝ, (x : ℂ) ∈ closure (points C.obs) → ∃ r : ℝ, 0 < r ∧
      ball (x : ℂ) r ∩ H ⊆ points C.outer := fun x hx => by
    obtain ⟨r, hr, hsub, -⟩ := hcont x hx
    exact ⟨r, hr, hsub⟩
  have h1 := equivalent_restrict_half hM hOH hObO hObc hclO hne hcon
  -- the mean shift
  have hOopen : IsOpen (points C.outer) := C.outer.isOpen
  have hmc : ContinuousOn m (points V) := hm.continuousOn
  have hs₁ : ContinuousOn (fun z => m (C.f z) - chi q * C.a z) (points C.outer) :=
    (hmc.comp hfd.continuousOn hfmaps).sub (continuousOn_const.mul hlift.1)
  have hd : InnerProductSpace.HarmonicOnNhd
      (fun z => (m (C.f z) - chi q * C.a z) - w.mean q z) (points C.outer) := by
    intro z hz
    have hfz : AnalyticAt ℂ C.f z := hfd.analyticAt (hOopen.mem_nhds hz)
    have h1 := harmonicAt_comp (hm (C.f z) (hfmaps hz)) hfz
    have h2 := (harmonicOnNhd_lift hOopen hfd hlift z hz).const_smul (c := chi q)
    have h3 : InnerProductSpace.HarmonicAt (w.mean q) z := (N2_2Integrand.mean_ext w q).1 z (hOH hz)
    exact (h1.sub h2).sub h3
  have hloc : ∀ x : ℝ, (x : ℂ) ∈ closure (points C.obs) → ∃ r : ℝ, 0 < r ∧
      ball (x : ℂ) r ∩ H ⊆ points C.outer ∧ ∀ t ∈ Ioo (x - r) (x + r),
        Tendsto (fun z => (m (C.f z) - chi q * C.a z) - w.mean q z) (𝓝[H] (t : ℂ)) (𝓝 0) := by
    intro x hx
    obtain ⟨r₁, hr₁, hsub, -⟩ := hcont x hx
    obtain ⟨r₂, hr₂, hlim⟩ := hmat x hx
    refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun z hz => hsub ⟨ball_subset_ball (min_le_left _ _) hz.1,
      hz.2⟩, fun t ht => hlim t ⟨?_, ?_⟩⟩
    · linarith [ht.1, min_le_right r₁ r₂]
    · linarith [ht.2, min_le_right r₁ r₂]
  have h3 := equivalent_ref_shift hOH hObO hObc hclO (hne.mono hObO) (hs₁.mono hObO)
    (hMc.mono (hObO.trans hOH)) hd hloc
  have h2 := hV C V w m hfit hw hm hmat
  exact equivalent_trans h2 (equivalent_trans h3 (equivalent_symm h1))

/-- **Node 4.1 from L2 and the conditional-domain side.** -/
theorem n4_1_of_vside {q : ℝ} (hq : 0 < q) (hL2 : ExperimentEquivalent q) (hV : VSide q) :
    (∀ (N : Nest) (A B : Launch), N.valid → A.valid N → B.valid N → A.matchesOn N q B →
      Equivalent (A.experiment N q) (B.experiment N q) ∧
      ∃ G, Measurable G ∧ A.agreement N q G ∧ B.agreement N q G) ∧
    (∀ (C : Corridor) (V : Window) (w : Word) (m : ℂ → ℝ), C.fits V →
      w.ordered → Harmonic (points V) m → C.matched q w m → C.comparison V q w m) :=
  n4_1_of hq hL2 (corridorClause_of_vside hV)

end IGBlueprint.Lib.N4_1
