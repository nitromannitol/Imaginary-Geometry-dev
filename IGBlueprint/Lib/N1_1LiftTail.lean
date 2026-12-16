import IGBlueprint.Lib.N1_1LiftChart

/-!
# Node 1.1, step 1C-b: the restarted tail lifts through the hull map

`TailLift x y`: the curve `y` lifts continuously through `invExt (Kx x)` on `[0, 1)` with null
real trace. If `f w = invExt K (α w + b)` on the closed half plane (`Pre.chart`) and `d` is a chord
of the half plane from `0` to `∞` with null real trace that reaches `∞` only at its end, then
`TailLift x (d.map f)` (`tailLift_of_chart`).

Proof. The lift of `u ↦ f (d u)` is `u ↦ α d u + b`. It is constant on the fibres of the
normalized clock of `f ∘ d`: on a fibre `f ∘ d` is constant; preimages of a point of `H \ K` are
single points of `H`, and preimages of a boundary point are real, so the lift runs in a
connected subset of a null subset of `ℝ`. Hence it factors through the clock (`exists_lift_Phi`)
and gives the lift of the constant-clock representative of `d.map f`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open QuantumZipper (H Hbar)

namespace IGBlueprint.Lib.N1_1

open IGBlueprint InteractingSLE InteractingSLE.YuanCharacterisation IGBlueprint.Lib.CurveBorel
  IGBlueprint.Lib.CurveRepMeasurable IGBlueprint.Lib.N4_3Rep

local notation "I" => unitInterval

/-- The curve `y` lifts continuously through the hull map of `x` on `[0, 1)`, with null real
trace. -/
def TailLift (x y : Curve) : Prop :=
  ∃ ψ : ℝ → ℂ, ContinuousOn ψ (Ico 0 1) ∧ MapsTo ψ (Ico 0 1) Hbar ∧
    (∀ v ∈ Ico (0 : ℝ) 1, y.run v = pt (invExt (Kx x) (ψ v))) ∧
    volume {t : ℝ | (t : ℂ) ∈ ψ '' Ico 0 1} = 0

/-- The affine map `w ↦ α w + b` on the sphere. -/
def affS (α b : ℝ) : SphereMap := atInfinity (fun w : ℂ => (α : ℂ) * w + b)

theorem affS_pt (α b : ℝ) (w : ℂ) : affS α b (pt w) = pt ((α : ℂ) * w + b) := rfl

theorem affS_pole (α b : ℝ) : affS α b pole = pole := rfl

theorem continuous_affS {α b : ℝ} (hα : 0 < α) : Continuous (affS α b) := by
  show Continuous (OnePoint.map fun w : ℂ => (α : ℂ) * w + b)
  refine OnePoint.continuous_map ((continuous_const.mul continuous_id).add continuous_const) ?_
  rw [Filter.coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
  refine tendsto_norm_atTop_iff_cobounded.1 (tendsto_atTop.2 fun R => ?_)
  filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop ((R + |b|) / α)] with w hw
  have h1 : α * ‖w‖ - |b| ≤ ‖(α : ℂ) * w + b‖ := by
    have := norm_sub_norm_le ((α : ℂ) * w) (-(b : ℂ))
    rw [sub_neg_eq_add, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hα,
      Complex.norm_real, Real.norm_eq_abs] at this
    exact this
  have h2 : R + |b| ≤ α * ‖w‖ := (div_le_iff₀' hα).1 hw
  linarith

theorem im_aff {α b : ℝ} (z : ℂ) : ((α : ℂ) * z + b).im = α * z.im := by
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    add_zero]

theorem re_aff {α b : ℝ} (z : ℂ) (hz : z.im = 0) : ((α : ℂ) * z + b).re = α * z.re + b := by
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, hz]

/-- An affine preimage of a null subset of `ℝ` is null. -/
theorem volume_aff_preimage {α : ℝ} (hα : α ≠ 0) (b : ℝ) {S : Set ℝ} (hS : volume S = 0) :
    volume ((fun r : ℝ => (r - b) / α) ⁻¹' S) = 0 := by
  have e : (fun r : ℝ => (r - b) / α) ⁻¹' S =
      (fun r : ℝ => r + (-b)) ⁻¹' ((fun s : ℝ => α⁻¹ * s) ⁻¹' S) := by
    ext r
    simp only [mem_preimage]
    rw [div_eq_inv_mul, sub_eq_add_neg]
  rw [e, measure_preimage_add_right, Real.volume_preimage_mul_left (inv_ne_zero hα), hS, mul_zero]

theorem run_mk (c : Curve) {t : ℝ} (ht : t ∈ I) : c.run t = c.rep ⟨t, ht⟩ :=
  N1_2.run_eq_rep c ⟨t, ht⟩

/-- **The tail of a restart lifts through the hull map.** -/
theorem tailLift_of_chart {x d : Curve} {f : SphereMap} {α b : ℝ} (hx : Pre x) (hα : 0 < α)
    (hf : ∀ w : ℂ, 0 ≤ w.im → f (pt w) = pt (invExt (Kx x) (α * w + b))) (hfp : f pole = pole)
    (hfc : ContinuousOn f (closure half))
    (hd : IsChord half (pt 0) pole d) (hdn : volume d.realTrace = 0) (hdf : d.times pole = {1}) :
    TailLift x (d.map f) := by
  obtain ⟨F, hF, hFeq⟩ := hx.bdryExt
  set K := Kx x with hKdef
  have hHo : IsOpen (QuantumZipper.H \ K) := hF.hull.2.2.1
  -- `F w ∈ H \ K` exactly for `w ∈ H`
  have hFmem : ∀ w : ℂ, 0 ≤ w.im → F w ∈ QuantumZipper.H \ K → 0 < w.im := fun w hw hm => by
    rcases hw.lt_or_eq with h | h
    · exact h
    · exfalso
      have hwr : w = ((w.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [h.symm])
      have hfr := hF.frontier_mem w.re
      rw [← hwr] at hfr
      exact hfr.2 (by rw [hHo.interior_eq]; exact hm)
  -- the chord
  have hdcl : ∀ s : I, d.rep s ∈ closure half := fun s =>
    hd.2.2 ⟨s, s.2, N1_2.run_eq_rep d s⟩
  have hdpole : ∀ s : I, d.rep s = pole → (s : ℝ) = 1 := fun s h => by
    have : (s : ℝ) ∈ d.times pole := ⟨s.2, by rw [N1_2.run_eq_rep]; exact h⟩
    rw [hdf] at this
    exact this
  have hd1 : d.rep 1 = pole := by
    rw [← N1_2.run_eq_rep]
    exact hd.2.1
  have hd0 : d.rep 0 = pt 0 := by
    rw [← N1_2.run_eq_rep]
    exact hd.1
  have hval : ∀ s : I, d.rep s ≠ pole → ∃ z : ℂ, 0 ≤ z.im ∧ d.rep s = pt z := fun s hs => by
    rcases mem_cl_cases (hdcl s) with h | h
    · exact absurd h hs
    · exact h
  -- the raw curve `f ∘ d`
  let p : RawCurve := ⟨fun s => f (d.rep s), hfc.comp_continuous d.rep.continuous hdcl⟩
  have hpdef : ∀ s, p s = f (d.rep s) := fun _ => rfl
  have hy : d.map f = Curve.ofRaw p := by
    show Curve.ofFun (f ∘ d.run) = _
    exact N1_2.ofFun_eq_ofRaw fun u => by
      show f (d.rep u) = f (d.run u)
      rw [N1_2.run_eq_rep]
  have hp1 : p 1 = pole := by rw [hpdef, hd1, hfp]
  have hp0 : p 0 ≠ pole := by
    rw [hpdef, hd0, show (pt 0 : Sph) = pt ((0 : ℂ)) from rfl, hf 0 (le_refl _)]
    exact OnePoint.coe_ne_infty _
  have hL : 0 < Curve.clock p 1 := by
    rcases (clock_nonneg p 1).lt_or_eq with h | h
    · exact h
    · exfalso
      have := eq_of_clock_eq p (show (0 : I) ≤ 1 from zero_le_one) (by rw [clock_zero, h])
      rw [hp1] at this
      exact hp0 this
  -- the lift of `f ∘ d`
  let Ψ : I → Sph := fun s => affS α b (d.rep s)
  have hΨc : Continuous Ψ := (continuous_affS hα).comp d.rep.continuous
  have hfib1 : ∀ a c : I, a ≤ c → Phi p a = Phi p c → Ψ a = Ψ c := by
    intro a c hac hPhi
    have hconst : ∀ t : I, a ≤ t → t ≤ c → f (d.rep t) = f (d.rep a) := fun t h1 h2 =>
      const_of_Phi_eq hL hac hPhi ⟨h1, h2⟩
    by_cases ha : d.rep a = pole
    · have ha1 := hdpole a ha
      have hc1 : (c : ℝ) = 1 := le_antisymm c.2.2 (ha1 ▸ hac)
      have : a = c := Subtype.ext (ha1.trans hc1.symm)
      rw [this]
    obtain ⟨za, hza, hpa⟩ := hval a ha
    have hfa : f (d.rep a) = pt (invExt K (α * za + b)) := by rw [hpa]; exact hf za hza
    -- every time in `[a, c]` is finite, with the same image under `invExt`
    have hpt : ∀ t : I, a ≤ t → t ≤ c → ∃ z : ℂ, 0 ≤ z.im ∧ d.rep t = pt z ∧
        F (α * z + b) = F (α * za + b) := fun t h1 h2 => by
      have hne : d.rep t ≠ pole := fun h => by
        have := hconst t h1 h2
        rw [h, hfp, hfa] at this
        exact OnePoint.infty_ne_coe _ this
      obtain ⟨z, hz, hpz⟩ := hval t hne
      refine ⟨z, hz, hpz, ?_⟩
      have h3 := hconst t h1 h2
      rw [hpz, hf z hz, hfa] at h3
      have h4 := OnePoint.coe_injective h3
      have hmz : (α : ℂ) * z + b ∈ Hbar := show (0 : ℝ) ≤ _ by rw [im_aff]; positivity
      have hma : (α : ℂ) * za + b ∈ Hbar := show (0 : ℝ) ≤ _ by rw [im_aff]; positivity
      rw [← hFeq hmz, ← hFeq hma]
      exact h4
    obtain ⟨zc, hzc, hpc, hFc⟩ := hpt c hac le_rfl
    show affS α b (d.rep a) = affS α b (d.rep c)
    rw [hpa, hpc, affS_pt, affS_pt]
    congr 1
    have hma : 0 ≤ ((α : ℂ) * za + b).im := by rw [im_aff]; positivity
    have hmc : 0 ≤ ((α : ℂ) * zc + b).im := by rw [im_aff]; positivity
    by_cases hwa : 0 < ((α : ℂ) * za + b).im
    · -- an interior value: `F` is injective on `H`
      have hFa := (hF.mem _ hwa).1
      have hwc : 0 < ((α : ℂ) * zc + b).im := hFmem _ hmc (by rw [hFc]; exact hFa)
      exact (hF.injOn hwc hwa hFc).symm
    · -- a boundary value: the lift runs in a null subset of `ℝ`
      have hreal : ∀ t : I, a ≤ t → t ≤ c → ∀ z : ℂ, 0 ≤ z.im → d.rep t = pt z → z.im = 0 :=
        fun t h1 h2 z hz hpz => by
          obtain ⟨z', hz', hpz', hF'⟩ := hpt t h1 h2
          have hzz : z' = z := OnePoint.coe_injective (hpz'.symm.trans hpz)
          subst hzz
          have hm' : 0 ≤ ((α : ℂ) * z' + b).im := by rw [im_aff]; positivity
          by_contra hne
          have hpos : 0 < ((α : ℂ) * z' + b).im := by
            rw [im_aff]
            exact mul_pos hα (lt_of_le_of_ne hz' (Ne.symm hne))
          exact hwa (hFmem _ hma (by rw [← hF']; exact (hF.mem _ hpos).1))
      set h : ℝ → ℝ := fun t => (value (affS α b (d.run t))).re with hhdef
      have hhc : ContinuousOn h (Icc (a : ℝ) c) := by
        intro t ht
        have htI : t ∈ I := ⟨a.2.1.trans ht.1, ht.2.trans c.2.2⟩
        obtain ⟨z, hz, hpz, -⟩ := hpt ⟨t, htI⟩ ht.1 ht.2
        have hr : d.run t = pt z := (run_mk d htI).trans hpz
        have h1 := (N1_2.continuousOn_run d t htI).mono (Icc_subset_Icc a.2.1 c.2.2)
        have h2 : ContinuousAt (fun p => (value (affS α b p)).re) (d.run t) := by
          rw [hr]
          refine Complex.continuous_re.continuousAt.comp ?_
          refine ContinuousAt.comp (g := value) ?_ (continuous_affS hα).continuousAt
          rw [affS_pt]
          exact continuousAt_value _
        exact h2.comp_continuousWithinAt h1
      have hS := isPreconnected_Icc.image h hhc
      have hsub : h '' Icc (a : ℝ) c ⊆ (fun r : ℝ => (r - b) / α) ⁻¹' d.realTrace := by
        rintro _ ⟨t, ht, rfl⟩
        have htI : t ∈ I := ⟨a.2.1.trans ht.1, ht.2.trans c.2.2⟩
        obtain ⟨z, hz, hpz, -⟩ := hpt ⟨t, htI⟩ ht.1 ht.2
        have hz0 := hreal ⟨t, htI⟩ ht.1 ht.2 z hz hpz
        have hr : d.run t = pt z := (run_mk d htI).trans hpz
        show realPt ((h t - b) / α) ∈ d.trace
        have hht : h t = α * z.re + b := by
          simp only [hhdef, hr, affS_pt]
          exact re_aff z hz0
        rw [hht, add_sub_cancel_right, mul_div_cancel_left₀ _ hα.ne']
        have hzr : (z.re : ℂ) = z := Complex.ext (by simp) (by simp [hz0])
        show pt (z.re : ℂ) ∈ d.trace
        rw [hzr, ← hr]
        exact ⟨t, htI, rfl⟩
      have hnull := measure_mono_null hsub (volume_aff_preimage hα.ne' b hdn)
      have hss := subsingleton_of_null hS hnull
      have ha' : (a : ℝ) ∈ Icc (a : ℝ) c := ⟨le_rfl, hac⟩
      have hc' : (c : ℝ) ∈ Icc (a : ℝ) c := ⟨hac, le_rfl⟩
      have heq := hss ⟨a, ha', rfl⟩ ⟨c, hc', rfl⟩
      have hza0 := hreal a le_rfl hac za hza hpa
      have hzc0 := hreal c hac le_rfl zc hzc hpc
      have hra : d.run a = pt za := by rw [N1_2.run_eq_rep]; exact hpa
      have hrc : d.run c = pt zc := by rw [N1_2.run_eq_rep]; exact hpc
      simp only [hhdef, hra, hrc, affS_pt] at heq
      have e1 : ((α : ℂ) * za + b).re = ((α : ℂ) * zc + b).re := heq
      apply Complex.ext e1
      rw [im_aff, im_aff, hza0, hzc0]
  have hfib : ∀ a c : I, Phi p a = Phi p c → Ψ a = Ψ c := fun a c h => by
    rcases le_total a c with hac | hca
    · exact hfib1 a c hac h
    · exact (hfib1 c a hca h.symm).symm
  obtain ⟨Ψ', hΨ'c, hΨ'⟩ := exists_lift_Phi hL hΨc hfib
  have hyrep : ∀ t : I, (d.map f).rep (Phi p t) = f (d.rep t) := fun t => by
    rw [hy]
    exact rep_ofRaw_Phi hL t
  have hfin : ∀ v : I, (v : ℝ) < 1 → ∃ z : ℂ, 0 ≤ z.im ∧ Ψ' v = pt (α * z + b) ∧
      (d.map f).rep v = pt (invExt K (α * z + b)) := fun v hv => by
    obtain ⟨t, rfl⟩ := Phi_surj p hL v
    have hne : d.rep t ≠ pole := fun h => by
      have := hdpole t h
      have ht1 : t = 1 := Subtype.ext this
      rw [ht1, Phi_one p hL] at hv
      exact lt_irrefl _ hv
    obtain ⟨z, hz, hpz⟩ := hval t hne
    refine ⟨z, hz, ?_, ?_⟩
    · rw [hΨ' t]
      show affS α b (d.rep t) = _
      rw [hpz, affS_pt]
    · rw [hyrep t, hpz, hf z hz]
  let ψ : ℝ → ℂ := fun v => value (Ψ' (Set.projIcc 0 1 zero_le_one v))
  have hproj : ∀ v (hv : v ∈ Ico (0 : ℝ) 1), Set.projIcc 0 1 zero_le_one v = ⟨v, hv.1, hv.2.le⟩ := by
    intro v hv
    exact Set.projIcc_of_mem _ ⟨hv.1, hv.2.le⟩
  have hψ : ∀ v ∈ Ico (0 : ℝ) 1, ∃ z : ℂ, 0 ≤ z.im ∧
      Ψ' (Set.projIcc 0 1 zero_le_one v) = pt (α * z + b) ∧ ψ v = α * z + b ∧
      (d.map f).run v = pt (invExt K (α * z + b)) := fun v hv => by
    obtain ⟨z, hz, h1, h2⟩ := hfin ⟨v, hv.1, hv.2.le⟩ hv.2
    refine ⟨z, hz, by rw [hproj v hv]; exact h1, ?_, ?_⟩
    · show value (Ψ' (Set.projIcc 0 1 zero_le_one v)) = _
      rw [hproj v hv, h1]
      rfl
    · rw [show v = ((⟨v, hv.1, hv.2.le⟩ : I) : ℝ) from rfl, N1_2.run_eq_rep]
      exact h2
  refine ⟨ψ, fun v hv => ?_, fun v hv => ?_, fun v hv => ?_, ?_⟩
  · obtain ⟨z, -, h1, -, -⟩ := hψ v hv
    have hc : Continuous fun v : ℝ => Ψ' (Set.projIcc 0 1 zero_le_one v) :=
      hΨ'c.comp continuous_projIcc
    refine (ContinuousAt.comp (g := value) ?_ hc.continuousAt).continuousWithinAt
    rw [h1]
    exact continuousAt_value _
  · obtain ⟨z, hz, -, h2, -⟩ := hψ v hv
    show (0 : ℝ) ≤ (ψ v).im
    rw [h2, im_aff]
    positivity
  · obtain ⟨z, -, -, h2, h3⟩ := hψ v hv
    rw [h3, h2]
  · refine measure_mono_null ?_ (volume_aff_preimage hα.ne' b hdn)
    rintro r ⟨v, hv, hvr⟩
    obtain ⟨z, hz, h1, h2, -⟩ := hψ v hv
    rw [h2] at hvr
    -- `z` is real and `pt z` is on the trace of `d`
    have hz0 : z.im = 0 := by
      have := congrArg Complex.im hvr
      rw [im_aff, Complex.ofReal_im] at this
      exact (mul_eq_zero.1 this).resolve_left hα.ne'
    have hre : r = α * z.re + b := by
      have := congrArg Complex.re hvr
      rw [re_aff z hz0, Complex.ofReal_re] at this
      exact this.symm
    show realPt ((r - b) / α) ∈ d.trace
    rw [hre, add_sub_cancel_right, mul_div_cancel_left₀ _ hα.ne']
    have hzr : (z.re : ℂ) = z := Complex.ext (by simp) (by simp [hz0])
    show pt (z.re : ℂ) ∈ d.trace
    rw [hzr]
    -- the value `Ψ' v` is `affS (d.rep t)` for a time `t`
    obtain ⟨t, ht⟩ := Phi_surj p hL (Set.projIcc 0 1 zero_le_one v)
    have h4 := hΨ' t
    rw [ht, h1] at h4
    have hne : d.rep t ≠ pole := fun h => by
      rw [show Ψ t = affS α b (d.rep t) from rfl, h, affS_pole] at h4
      exact OnePoint.coe_ne_infty _ h4
    obtain ⟨z', hz', hpz'⟩ := hval t hne
    rw [show Ψ t = affS α b (d.rep t) from rfl, hpz', affS_pt] at h4
    have h5 := OnePoint.coe_injective h4
    have hzz : z = z' := by
      have : (α : ℂ) * z = α * z' := add_right_cancel h5
      exact mul_left_cancel₀ (by exact_mod_cast hα.ne') this
    rw [hzz, ← hpz']
    exact ⟨t, t.2, N1_2.run_eq_rep d t⟩

end IGBlueprint.Lib.N1_1
