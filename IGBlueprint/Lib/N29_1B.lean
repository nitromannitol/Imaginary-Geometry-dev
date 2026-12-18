import IGBlueprint.Lib.N29_1
import IGBlueprint.Lib.RadialLog
import IGBlueprint.S23

/-!
# Node 29.1, step 2: the log tip is a logarithm of the tip

`PlaneRay.tipLog` is `t + log B(ξ) + i U t` with `B(z) = e^{-t} z f(z)` for the reciprocal disk
map `f = e.inv t` and the driver point `ξ = cis (-U t)`. At a tip time (`atTip`) with nonzero tip
its exponential is the tip, so its real part is `log ‖η t‖`. A ray whose log tip is continuous
and which has the simple lifts of node 23.1 then has an injective proper log path.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N29_1

open IGBlueprint

/-- The function whose normalized logarithm defines the log tip. -/
def diskB (t : ℝ) (f : SphereMap) : ℂ → ℂ := fun z => if z = 0 then (1 : ℂ) else
  (Real.exp (-t) : ℂ) * z * localCoord f z

theorem tipLog_eq (e : PlaneRay) (t : ℝ) : e.tipLog t =
    (t : ℂ) + limUnder (𝓝[D] (cis (-e.U t))) (logAt D (diskB t (e.inv t)) 0 0) +
      e.U t * Complex.I := rfl

theorem zero_mem_D : (0 : ℂ) ∈ D := Metric.mem_ball_self one_pos

theorem pt_mem_disc {z : ℂ} (hz : z ∈ D) : pt z ∈ disc := ⟨z, hz, rfl⟩

theorem isOpen_D' : IsOpen D := Metric.isOpen_ball

theorem D_mem_nhds_zero : D ∈ 𝓝 (0 : ℂ) := isOpen_D'.mem_nhds zero_mem_D

theorem value_pt (w : ℂ) : value (pt w) = w := rfl

theorem tendsto_value_pt (w : ℂ) : Tendsto value (𝓝 (pt w)) (𝓝 w) := by
  show Tendsto value (𝓝 ((w : OnePoint ℂ))) (𝓝 w)
  rw [OnePoint.nhds_coe_eq, tendsto_map'_iff]
  exact tendsto_id

section Disk

variable {K : Set ℂ} {t : ℝ} {f : SphereMap}

theorem rd_ne_pole (hf : reciprocalDisk K t f) {z : ℂ} (hz : z ∈ D) (hz0 : z ≠ 0) :
    f (pt z) ≠ pole := by
  intro h
  have hinj := hf.1.1.2.2.1.injOn
  have := hinj (pt_mem_disc hz) (pt_mem_disc zero_mem_D) (h.trans hf.2.1.symm)
  exact hz0 (OnePoint.coe_injective this)

theorem rd_exists (hf : reciprocalDisk K t f) (hK : (0 : ℂ) ∈ K) {z : ℂ} (hz : z ∈ D)
    (hz0 : z ≠ 0) : ∃ w : ℂ, w ≠ 0 ∧ f (pt z) = pt w := by
  obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 (rd_ne_pole hf hz hz0)
  refine ⟨w, ?_, hw.symm⟩
  rintro rfl
  have hV : f (pt z) ∈ unboundedComp K := hf.1.1.2.2.1.mapsTo (pt_mem_disc hz)
  have := connectedComponentIn_subset _ _ hV
  exact this ⟨0, hK, hw⟩

theorem rd_diffAt (hf : reciprocalDisk K t f) {z : ℂ} (hz : z ∈ D) (hz0 : z ≠ 0) :
    DifferentiableAt ℂ (localCoord f) z :=
  hf.1.1.2.2.2.2 z (pt_mem_disc hz) (rd_ne_pole hf hz hz0)

theorem diskB_of_ne {z : ℂ} (hz0 : z ≠ 0) :
    diskB t f z = (Real.exp (-t) : ℂ) * z * localCoord f z := by
  simp only [diskB, if_neg hz0]

theorem diskB_ne_zero (hf : reciprocalDisk K t f) (hK : (0 : ℂ) ∈ K) {z : ℂ} (hz : z ∈ D) :
    diskB t f z ≠ 0 := by
  by_cases hz0 : z = 0
  · simp [diskB, hz0]
  · rw [diskB_of_ne hz0]
    obtain ⟨w, hw0, hw⟩ := rd_exists hf hK hz hz0
    have : localCoord f z = w := by
      show value (f (pt z)) = w
      rw [hw]
      rfl
    rw [this]
    exact mul_ne_zero (mul_ne_zero (by exact_mod_cast (Real.exp_pos _).ne') hz0) hw0

theorem diskB_diffOn_punct (hf : reciprocalDisk K t f) :
    DifferentiableOn ℂ (diskB t f) (D \ {0}) := by
  intro z hz
  have hz0 : z ≠ 0 := hz.2
  have hev : diskB t f =ᶠ[𝓝 z] fun z => (Real.exp (-t) : ℂ) * z * localCoord f z := by
    filter_upwards [isOpen_ne.mem_nhds hz0] with x hx
    exact diskB_of_ne hx
  have hd : DifferentiableAt ℂ (fun z => (Real.exp (-t) : ℂ) * z * localCoord f z) z :=
    ((differentiableAt_const _).mul differentiableAt_id).mul (rd_diffAt hf hz.1 hz0)
  exact (hd.congr_of_eventuallyEq hev).differentiableWithinAt

theorem diskB_continuousAt_zero (hf : reciprocalDisk K t f) (hK : (0 : ℂ) ∈ K) :
    ContinuousAt (diskB t f) 0 := by
  set φ := localCoord (invert ∘ f)
  set c : ℂ := (Real.exp (-t) : ℂ)
  have hc0 : c ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'
  have hφd : DifferentiableAt ℂ φ 0 := by
    by_contra h
    have := hf.2.2
    rw [deriv_zero_of_not_differentiableAt h] at this
    exact hc0 this.symm
  have hφ : HasDerivAt φ c 0 := by
    have := hφd.hasDerivAt
    rwa [hf.2.2] at this
  have hφ0 : φ 0 = 0 := by
    show value (invert (f (pt 0))) = 0
    rw [hf.2.1]
    rfl
  have hφz : ∀ z ∈ D, z ≠ 0 → φ z = (localCoord f z)⁻¹ := by
    intro z hz hz0
    obtain ⟨w, hw0, hw⟩ := rd_exists hf hK hz hz0
    show value (invert (f (pt z))) = (value (f (pt z)))⁻¹
    rw [hw]
    show value (if w = 0 then pole else pt w⁻¹) = w⁻¹
    rw [if_neg hw0]
    rfl
  have hsl := hφ.tendsto_slope
  have hlim : Tendsto (fun z => c * (slope φ 0 z)⁻¹) (𝓝[≠] 0) (𝓝 (c * c⁻¹)) :=
    (hsl.inv₀ hc0).const_mul c
  rw [mul_inv_cancel₀ hc0] at hlim
  apply continuousWithinAt_compl_self.1
  show Tendsto (diskB t f) (𝓝[≠] 0) (𝓝 (diskB t f 0))
  have hB0 : diskB t f 0 = 1 := by simp [diskB]
  rw [hB0]
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds D_mem_nhds_zero] with z hz hzD
  have hz0 : z ≠ 0 := hz
  rw [diskB_of_ne hz0, slope_def_field, hφ0, sub_zero, sub_zero, hφz z hzD hz0]
  obtain ⟨w, hw0, hw⟩ := rd_exists hf hK hzD hz0
  have : localCoord f z = w := by
    show value (f (pt z)) = w
    rw [hw]
    rfl
  rw [this]
  field_simp
  rfl

theorem diskB_diffOn (hf : reciprocalDisk K t f) (hK : (0 : ℂ) ∈ K) :
    DifferentiableOn ℂ (diskB t f) D :=
  (Complex.differentiableOn_compl_singleton_and_continuousAt_iff D_mem_nhds_zero).1
    ⟨diskB_diffOn_punct hf, diskB_continuousAt_zero hf hK⟩

theorem logAt_diskB (hf : reciprocalDisk K t f) (hK : (0 : ℂ) ∈ K) :
    DifferentiableOn ℂ (logAt D (diskB t f) 0 0) D ∧ logAt D (diskB t f) 0 0 0 = 0 ∧
      ∀ z ∈ D, Complex.exp (logAt D (diskB t f) 0 0 z) = diskB t f z := by
  have hBd := diskB_diffOn hf hK
  obtain ⟨g, hgc, hge⟩ := Complex.exists_continuousOn_eqOn_exp_comp isSimplyConnected_D
    isOpen_D' hBd.continuousOn (by
      rintro ⟨z, hz, h0⟩
      exact diskB_ne_zero hf hK hz h0)
  have hge' : ∀ z ∈ D, Complex.exp (g z) = diskB t f z := fun z hz => hge hz
  have hgd : DifferentiableOn ℂ g D := fun z hz =>
    (differentiableAt_of_exp_eq isOpen_D' hBd hgc hge' hz).differentiableWithinAt
  have hg0 : Complex.exp (g 0) = Complex.exp 0 := by
    rw [hge' 0 zero_mem_D, Complex.exp_zero]
    simp [diskB]
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 hg0
  have spec := Classical.epsilon_spec
    (p := fun h : ℂ → ℂ => DifferentiableOn ℂ h D ∧ h 0 = 0 ∧
      ∀ x ∈ D, Complex.exp (h x) = diskB t f x)
    ⟨fun z => g z - n * (2 * Real.pi * Complex.I), hgd.sub_const _, by
      show g 0 - n * (2 * Real.pi * Complex.I) = 0
      rw [hn]
      ring, fun x hx => by
      show Complex.exp (g x - n * (2 * Real.pi * Complex.I)) = _
      rw [Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I, div_one]
      exact hge' x hx⟩
  exact spec

/-- A continuous logarithm of a constant on a preconnected set is constant. -/
theorem eqOn_of_exp_const {S : Set ℂ} (hS : IsPreconnected S) {h : ℂ → ℂ} (hc : ContinuousOn h S)
    {a : ℂ} (he : ∀ z ∈ S, Complex.exp (h z) = a) {z₀ : ℂ} (hz₀ : z₀ ∈ S) :
    ∀ z ∈ S, h z = h z₀ := by
  haveI : PreconnectedSpace S := Subtype.preconnectedSpace hS
  have hc1 : Continuous (S.restrict h) := continuousOn_iff_continuous_restrict.1 hc
  have hc2 : Continuous (fun _ : S => h z₀) := continuous_const
  have key := Complex.isCoveringMap_exp.eq_of_comp_eq hc1 hc2
    (funext fun x => Subtype.ext (by
      exact (he x x.2).trans (he z₀ hz₀).symm)) ⟨z₀, hz₀⟩ rfl
  intro z hz
  exact congrFun key ⟨z, hz⟩

theorem tendsto_logAt_diskB (hf : reciprocalDisk K t f) (hK : (0 : ℂ) ∈ K) {ξ : ℂ}
    (hξ : ‖ξ‖ = 1) {w : ℂ} (hw : w ≠ 0) (hfξ : f (pt ξ) = pt w)
    (hc : ContinuousWithinAt f (closure disc) (pt ξ)) :
    ∃ L, Tendsto (logAt D (diskB t f) 0 0) (𝓝[D] ξ) (𝓝 L) ∧
      Complex.exp L = (Real.exp (-t) : ℂ) * ξ * w := by
  obtain ⟨hld, -, hle⟩ := logAt_diskB hf hK
  set g := logAt D (diskB t f) 0 0
  set c : ℂ := (Real.exp (-t) : ℂ)
  have hc0 : c ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'
  have hξ0 : ξ ≠ 0 := by
    intro h
    rw [h, norm_zero] at hξ
    exact zero_ne_one hξ
  set a := c * ξ * w with ha
  have ha0 : a ≠ 0 := mul_ne_zero (mul_ne_zero hc0 hξ0) hw
  -- the boundary limit of `diskB`
  have hpt : Tendsto pt (𝓝[D] ξ) (𝓝[closure disc] (pt ξ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨(OnePoint.continuous_coe.tendsto ξ).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact subset_closure (pt_mem_disc hz)
  have hfl : Tendsto (fun z => value (f (pt z))) (𝓝[D] ξ) (𝓝 w) := by
    have := hc.tendsto.comp hpt
    rw [hfξ] at this
    exact (tendsto_value_pt w).comp this
  have hB : Tendsto (diskB t f) (𝓝[D] ξ) (𝓝 a) := by
    have h1 : Tendsto (fun z => c * z * value (f (pt z))) (𝓝[D] ξ) (𝓝 a) :=
      ((tendsto_const_nhds.mul (tendsto_id.mono_left nhdsWithin_le_nhds)).mul hfl)
    apply h1.congr'
    filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds hξ0)] with z hz
    rw [diskB_of_ne hz]
    rfl
  have hq : Tendsto (fun z => diskB t f z / a) (𝓝[D] ξ) (𝓝 1) := by
    have := hB.div_const a
    rwa [div_self ha0] at this
  obtain ⟨δ, hδ, hδq⟩ := Metric.tendsto_nhdsWithin_nhds.1 hq 1 one_pos
  set S := D ∩ Metric.ball ξ δ
  have hSmem : S ∈ 𝓝[D] ξ :=
    inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds ξ hδ))
  have hSq : ∀ z ∈ S, diskB t f z / a ∈ Complex.slitPlane := by
    intro z hz
    have hsplit : diskB t f z / a = 1 + (diskB t f z / a - 1) := by ring
    rw [hsplit]
    apply Complex.mem_slitPlane_of_norm_lt_one
    have := hδq hz.1 (by rw [← Metric.mem_ball]; exact hz.2)
    rwa [dist_eq_norm] at this
  have hξcl : ξ ∈ closure D := by
    show ξ ∈ closure (Metric.ball (0 : ℂ) 1)
    rw [closure_ball _ one_ne_zero, mem_closedBall_zero_iff, hξ]
  obtain ⟨z₀, hz₀⟩ : S.Nonempty := by
    obtain ⟨z, hzD, hz⟩ := Metric.mem_closure_iff.1 hξcl δ hδ
    exact ⟨z, hzD, by rw [Metric.mem_ball, dist_comm]; exact hz⟩
  set h := fun z => g z - Complex.log (diskB t f z / a)
  have hBc : ContinuousOn (diskB t f) D := (diskB_diffOn hf hK).continuousOn
  have hhc : ContinuousOn h S := by
    apply (hld.continuousOn.mono inter_subset_left).sub
    intro z hz
    apply ContinuousAt.continuousWithinAt
    exact ContinuousAt.comp (f := fun z => diskB t f z / a) (continuousAt_clog (hSq z hz))
      ((hBc.continuousAt (isOpen_D'.mem_nhds hz.1)).div_const a)
  have hhe : ∀ z ∈ S, Complex.exp (h z) = a := by
    intro z hz
    show Complex.exp (g z - Complex.log (diskB t f z / a)) = a
    rw [Complex.exp_sub, Complex.exp_log (div_ne_zero (diskB_ne_zero hf hK hz.1) ha0),
      hle z hz.1]
    field_simp [diskB_ne_zero hf hK hz.1]
  have hS : IsPreconnected S :=
    ((convex_ball (0 : ℂ) 1).inter (convex_ball ξ δ)).isPreconnected
  have hconst := eqOn_of_exp_const hS hhc hhe hz₀
  refine ⟨h z₀, ?_, hhe z₀ hz₀⟩
  have hlog : Tendsto (fun z => h z₀ + Complex.log (diskB t f z / a)) (𝓝[D] ξ)
      (𝓝 (h z₀ + Complex.log 1)) :=
    tendsto_const_nhds.add ((continuousAt_clog Complex.one_mem_slitPlane).tendsto.comp hq)
  rw [Complex.log_one, add_zero] at hlog
  apply hlog.congr'
  filter_upwards [hSmem] with z hz
  have := hconst z hz
  show h z₀ + Complex.log (diskB t f z / a) = g z
  rw [← this]
  show g z - Complex.log (diskB t f z / a) + Complex.log (diskB t f z / a) = g z
  ring

end Disk

/-! ### The log tip -/

theorem cis_neg_fracTurn (x : ℝ) : cis (-fracTurn x) = cis (-x) := by
  have h1 : cis (fracTurn x) = cis x := by
    unfold fracTurn cis
    have hn : ‖Complex.exp ((x : ℂ) * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I x
    have := Complex.norm_mul_exp_arg_mul_I (Complex.exp ((x : ℂ) * Complex.I))
    rw [hn, Complex.ofReal_one, one_mul] at this
    exact this
  have hneg : ∀ y : ℝ, cis (-y) = (cis y)⁻¹ := by
    intro y
    unfold cis
    rw [← Complex.exp_neg]
    push_cast
    ring_nf
  rw [hneg, hneg, h1]

variable {e : PlaneRay}

theorem exp_tipLog {t : ℝ} (ht : e.atTip t) (hη : e.η t ≠ 0) :
    Complex.exp (e.tipLog t) = e.η t := by
  have hf := ht.1
  have hK : (0 : ℂ) ∈ e.trace t := mem_insert _ _
  set ξ := cis (-e.U t)
  have hξ : ‖ξ‖ = 1 := by
    show ‖Complex.exp (((-e.U t : ℝ) : ℂ) * Complex.I)‖ = 1
    exact Complex.norm_exp_ofReal_mul_I _
  have hfξ : e.inv t (pt ξ) = pt (e.η t) := by
    have := ht.2
    rw [cpt, PlaneRay.w, cis_neg_fracTurn] at this
    exact this
  have hξcl : ξ ∈ closure D := by
    show ξ ∈ closure (Metric.ball (0 : ℂ) 1)
    rw [closure_ball _ one_ne_zero, mem_closedBall_zero_iff, hξ]
  have hptcl : pt ξ ∈ closure disc :=
    image_closure_subset_closure_image OnePoint.continuous_coe ⟨ξ, hξcl, rfl⟩
  have hc : ContinuousWithinAt (e.inv t) (closure disc) (pt ξ) := hf.1.2 _ hptcl
  obtain ⟨L, hL, hLe⟩ := tendsto_logAt_diskB hf hK hξ hη hfξ hc
  haveI : (𝓝[D] ξ).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hξcl
  rw [tipLog_eq, hL.limUnder_eq, Complex.exp_add, Complex.exp_add, hLe]
  have h1 : Complex.exp (t : ℂ) * (Real.exp (-t) : ℂ) = 1 := by
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    push_cast
    simp
  have h2 : ξ * Complex.exp (e.U t * Complex.I) = 1 := by
    show Complex.exp (((-e.U t : ℝ) : ℂ) * Complex.I) * _ = 1
    rw [← Complex.exp_add]
    push_cast
    ring_nf
    exact Complex.exp_zero
  linear_combination (ξ * Complex.exp (e.U t * Complex.I) * e.η t) * h1 + e.η t * h2

theorem re_tipLog {t : ℝ} (ht : e.atTip t) (hη : e.η t ≠ 0) :
    (e.tipLog t).re = Real.log ‖e.η t‖ := by
  rw [← exp_tipLog ht hη, Complex.norm_exp, Real.log_exp]

/-! ### Injective proper log paths -/

theorem re_deck (k : ℤ) (w : ℂ) : (deck k w).re = w.re := by
  simp [deck, fullTurn]

/-- The regularity of a ray used for its log path. -/
structure LogProps (e : PlaneRay) : Prop extends TipProps e where
  tip : ∀ t, e.atTip t
  ne : ∀ t, e.η t ≠ 0
  lift : ∀ T, e.simpleLiftTo T

theorem injective_tipLog (he : LogProps e) (hc : Continuous e.tipLog) :
    Function.Injective e.tipLog := by
  intro s t hst
  obtain ⟨l, hlc, hli, hle⟩ := he.lift (max s t)
  set S := Iic (max s t)
  have hd : ∀ u ∈ S, Complex.exp (e.tipLog u - l u) = 1 := by
    intro u hu
    rw [Complex.exp_sub, exp_tipLog (he.tip u) (he.ne u), hle u hu,
      div_self (he.ne u)]
  have hdc : ContinuousOn (fun u => e.tipLog u - l u) S := hc.continuousOn.sub hlc
  haveI : PreconnectedSpace S := Subtype.preconnectedSpace isPreconnected_Iic
  have hmax : max s t ∈ S := le_refl (max s t)
  have key := Complex.isCoveringMap_exp.eq_of_comp_eq
    (continuousOn_iff_continuous_restrict.1 hdc)
    (continuous_const (y := e.tipLog (max s t) - l (max s t)))
    (funext fun u => Subtype.ext (by
      exact (hd u u.2).trans (hd _ hmax).symm)) ⟨max s t, hmax⟩ rfl
  have hs : s ∈ S := le_max_left s t
  have ht : t ∈ S := le_max_right s t
  have e1 := congrFun key ⟨s, hs⟩
  have e2 := congrFun key ⟨t, ht⟩
  simp only [restrict_apply] at e1 e2
  apply hli hs ht
  have : e.tipLog s - l s = e.tipLog t - l t := e1.trans e2.symm
  rw [hst] at this
  linear_combination -this

theorem tendsto_re_tipLog_atBot (he : LogProps e) :
    Tendsto (Complex.re ∘ e.tipLog) atBot atBot := by
  have heq : Complex.re ∘ e.tipLog = fun t => Real.log ‖e.η t‖ := by
    funext t
    exact re_tipLog (he.tip t) (he.ne t)
  rw [heq]
  apply Real.tendsto_log_nhdsGT_zero.comp
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, Eventually.of_forall fun t => norm_pos_iff.2 (he.ne t)⟩
  have := he.zero.norm
  rwa [norm_zero] at this

theorem tendsto_re_tipLog_atTop (he : LogProps e) :
    Tendsto (Complex.re ∘ e.tipLog) atTop atTop := by
  have heq : Complex.re ∘ e.tipLog = fun t => Real.log ‖e.η t‖ := by
    funext t
    exact re_tipLog (he.tip t) (he.ne t)
  rw [heq]
  exact Real.tendsto_log_atTop.comp (tendsto_norm_cobounded_atTop.comp he.infty)

/-- The body of `Passage.line`. -/
def IsLine (a : Passage) : Prop :=
  a.I = univ ∧ Continuous a.pos ∧ Function.Injective a.pos ∧
    Tendsto (Complex.re ∘ a.pos) atBot atBot ∧ Tendsto (Complex.re ∘ a.pos) atTop atTop

/-- The log lines of a ray with continuous log tip are proper lines. -/
theorem isLine_logLine (he : LogProps e) (hc : Continuous e.tipLog) (i j : ℤ) (p : Seed)
    (θ : ℝ) : IsLine (Passage.logLine ⊤ (e.addIndex i).sequence p θ j) := by
  have hpos := logLine_pos he.toTipProps i j ⊤ rfl p θ
  have hre : Complex.re ∘ (deck (i + j) ∘ e.tipLog) = Complex.re ∘ e.tipLog := by
    funext t
    exact re_deck _ _
  refine ⟨logLine_I he.toTipProps i j p θ, ?_, ?_, ?_, ?_⟩
  · rw [hpos]
    exact (by unfold deck; fun_prop : Continuous (deck (i + j))).comp hc
  · rw [hpos]
    refine Function.Injective.comp ?_ (injective_tipLog he hc)
    intro u v huv
    simpa [deck] using huv
  · rw [hpos, hre]
    exact tendsto_re_tipLog_atBot he
  · rw [hpos, hre]
    exact tendsto_re_tipLog_atTop he

end IGBlueprint.Lib.N29_1
