import IGBlueprint.Lib.N81_2FinGroC

/-!
# Node 81.2, `GrowthAlong`: both drivers read the same value of the disk lift

`tipLimit_of`, `sameLift_of'`.

Taken over from `81.2/GrowthAlong.lean` of the other group (lines 1911 to 2851), text and names unchanged; what the library has already is left out.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.QMeas
open IGBlueprint.QGrow (stub_facts pole_notin_outer chart_facts hole_facts fill_closure strip_facts)
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib
attribute [-instance] curveTopology
attribute [local instance] IGBlueprint.Lib.CurveMeas.sph_borel IGBlueprint.Lib.CurveBorel.sphMetric

section Tip
open Complex Metric

/-- PIECE (x2, proved: `cut_lift`). The disk lift is a logarithm of the disk coordinate, 0 at the outer edge at
height 0. -/
def LiftData : Prop := ∀ I : AnnularCut, I.marked →
  DifferentiableOn ℂ I.diskLift I.openStrip ∧ (∀ w ∈ I.openStrip, Complex.exp (I.diskLift w) = I.diskLog w) ∧
  Tendsto I.diskLift (𝓝[I.openStrip] (I.modulus : ℂ)) (𝓝 0)

theorem openStrip_convex (I : AnnularCut) : Convex ℝ I.openStrip :=
  (convex_Ioo (0 : ℝ) I.modulus).linear_preimage Complex.reLm

theorem openStrip_closure {I : AnnularCut} (hm : 0 < I.modulus) {w : ℂ} (hw : w.re ∈ Icc 0 I.modulus) :
    w ∈ closure I.openStrip := by
  have : I.openStrip = Complex.re ⁻¹' Ioo 0 I.modulus := rfl
  rw [this, Complex.closure_preimage_re, closure_Ioo hm.ne]
  exact hw

/-- A continuous map with exponential 1 is constant on a connected set. -/
theorem exp_one_const {X : Type*} [TopologicalSpace X] {S : Set X} (hS : IsPreconnected S) {δ : X → ℂ}
    (hδ : ContinuousOn δ S) (h1 : ∀ x ∈ S, Complex.exp (δ x) = 1) {a b : X} (ha : a ∈ S) (hb : b ∈ S) :
    δ a = δ b := by
  have hint : ∀ x ∈ S, ∃ n : ℤ, δ x = n * (2 * Real.pi * Complex.I) := fun x hx => Complex.exp_eq_one_iff.1 (h1 x hx)
  set f : X → ℝ := fun x => (δ x).im / (2 * Real.pi) with hf
  have hfc : ContinuousOn f S := (Complex.continuous_im.comp_continuousOn hδ).div_const _
  have hfn : ∀ x (n : ℤ), δ x = n * (2 * Real.pi * Complex.I) → f x = n := by
    intro x n hn
    have : (δ x).im = n * (2 * Real.pi) := by
      rw [hn]
      simp
    show (δ x).im / (2 * Real.pi) = n
    rw [this, mul_div_cancel_right₀ _ Real.two_pi_pos.ne']
  have key : ∀ x ∈ S, ∀ y ∈ S, ∀ n m : ℤ, f x = n → f y = m → ¬ n < m := by
    intro x hx y hy n m hn hm hlt
    have h2 : (n : ℝ) + 1 ≤ m := by exact_mod_cast hlt
    have hmem : (n : ℝ) + 1 / 2 ∈ Icc (f x) (f y) := by
      rw [hn, hm]
      exact ⟨by linarith, by linarith⟩
    obtain ⟨z, hz, hfz⟩ := hS.intermediate_value hx hy hfc hmem
    obtain ⟨k, hk⟩ := hint z hz
    rw [hfn z k hk] at hfz
    have h3 : ((2 * k : ℤ) : ℝ) = ((2 * n + 1 : ℤ) : ℝ) := by
      push_cast
      linarith
    have h4 : 2 * k = 2 * n + 1 := by exact_mod_cast h3
    omega
  obtain ⟨n, hn⟩ := hint a ha
  obtain ⟨m, hm⟩ := hint b hb
  have e : n = m := le_antisymm (not_lt.1 (key b hb a ha m n (hfn b m hm) (hfn a n hn)))
    (not_lt.1 (key a ha b hb n m (hfn a n hn) (hfn b m hm)))
  rw [hn, hm, e]

/-- A logarithm on a convex set has a limit wherever its exponential has a limit other than 0. -/
theorem log_lim {S : Set ℂ} (hS : Convex ℝ S) {ζ D : ℂ → ℂ} {w0 L : ℂ} (hw0 : w0 ∈ closure S)
    (hζ : ContinuousOn ζ S) (hexp : ∀ w ∈ S, Complex.exp (ζ w) = D w) (hD : Tendsto D (𝓝[S] w0) (𝓝 L))
    (hL : L ≠ 0) : ∃ l, Tendsto ζ (𝓝[S] w0) (𝓝 l) ∧ Complex.exp l = L := by
  have hq : Tendsto (fun w => D w / L) (𝓝[S] w0) (𝓝 1) := by
    have := hD.div_const L
    rwa [div_self hL] at this
  have hev : ∀ᶠ w in 𝓝[S] w0, D w / L ∈ ball (1 : ℂ) (1 / 2) := hq.eventually (ball_mem_nhds _ (by norm_num))
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhdsWithin_iff.1 hev
  set T := ball w0 r ∩ S with hT
  have hTc : Convex ℝ T := (convex_ball _ _).inter hS
  have hTS : T ⊆ S := inter_subset_right
  have hslit : ∀ w ∈ T, D w / L ∈ Complex.slitPlane := by
    intro w hw
    have h : ‖D w / L - 1‖ < 1 / 2 := by
      have := hsub hw
      rwa [mem_setOf_eq, mem_ball, dist_eq_norm] at this
    refine Or.inl ?_
    have h2 := (abs_le.1 (Complex.abs_re_le_norm (D w / L - 1))).1
    rw [Complex.sub_re, Complex.one_re] at h2
    linarith
  have hDc : ContinuousOn (fun w => D w / L) T :=
    ((Complex.continuous_exp.comp_continuousOn (hζ.mono hTS)).congr fun w hw => (hexp w (hTS hw)).symm).div_const _
  set φ : ℂ → ℂ := fun w => ζ w - Complex.log (D w / L) with hφ
  have hφc : ContinuousOn φ T := (hζ.mono hTS).sub (hDc.clog hslit)
  have hφe : ∀ w ∈ T, Complex.exp (φ w) = L := by
    intro w hw
    have h0 : D w / L ≠ 0 := Complex.slitPlane_ne_zero (hslit w hw)
    have hD0 : D w ≠ 0 := fun h => h0 (by rw [h, zero_div])
    rw [hφ]
    beta_reduce
    rw [Complex.exp_sub, Complex.exp_log h0, hexp w (hTS hw), div_div_cancel₀ hD0]
  obtain ⟨w1, hw1S, hw1d⟩ := Metric.mem_closure_iff.1 hw0 r hr
  have hw1 : w1 ∈ T := ⟨mem_ball'.2 hw1d, hw1S⟩
  have hconst : ∀ w ∈ T, φ w = φ w1 := by
    intro w hw
    have h := exp_one_const (δ := fun w => φ w - φ w1) hTc.isPreconnected (hφc.sub continuousOn_const)
      (fun v hv => by rw [Complex.exp_sub, hφe v hv, hφe w1 hw1, div_self hL]) hw hw1
    rwa [sub_self, sub_eq_zero] at h
  refine ⟨φ w1, ?_, hφe w1 hw1⟩
  have hlog : Tendsto (fun w => φ w1 + Complex.log (D w / L)) (𝓝[S] w0) (𝓝 (φ w1)) := by
    have := (hq.clog Complex.one_mem_slitPlane).const_add (φ w1)
    rwa [Complex.log_one, add_zero] at this
  refine hlog.congr' ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds w0 hr)] with w hwS hwr
  rw [← hconst w ⟨hwr, hwS⟩, hφ]
  exact sub_add_cancel _ _

/-- The chart coordinate of a point of the outer region, continuous there. -/
theorem chart_inv (I : AnnularCut) (hI : I.marked) : ∃ H : ℂ → ℂ,
    ContinuousOn H (localCoord I.outer.diskChart '' ball 0 1) ∧
    (∀ v ∈ localCoord I.outer.diskChart '' ball 0 1, (v ≠ 0 → H v ≠ 0) ∧
      localCoord (InverseOn I.outer.diskChart disc) v = H v) := by
  obtain ⟨hDd, hDi, hD0, hDv, hDimg, hDo⟩ := chart_facts I hI
  set D := localCoord I.outer.diskChart with hD
  refine ⟨Function.invFunOn D (ball 0 1), (Lib.N79_1Ring.differentiableOn_invFunOn isOpen_ball hDd hDi).continuousOn,
    fun v hv => ?_⟩
  obtain ⟨ζ, hζ, hζv⟩ := hv
  have hH : Function.invFunOn D (ball 0 1) v = ζ := by
    rw [← hζv]
    exact hDi.leftInvOn_invFunOn hζ
  refine ⟨fun h0 h => h0 ?_, ?_⟩
  · rw [← hζv, ← hH, h, hD0]
  · have hch : I.outer.diskChart (pt ζ) = pt v := by rw [hDv ζ hζ, hζv]
    have hex : ∃ y, y ∈ disc ∧ I.outer.diskChart y = pt v := ⟨pt ζ, ⟨ζ, hζ, rfl⟩, hch⟩
    have h3 := Classical.epsilon_spec hex
    have hinv : InverseOn I.outer.diskChart disc (pt v) = pt ζ :=
      (hI.1.2.2.2.1.1.2.2.1).injOn h3.1 ⟨ζ, hζ, rfl⟩ (h3.2.trans hch.symm)
    show value (InverseOn I.outer.diskChart disc (pt v)) = _
    rw [hinv, hH]
    rfl

/-- Left of the outer edge the strip maps into the outer region. -/
theorem logPoint_outer (I : AnnularCut) (hI : I.marked) {w : ℂ} (hw : w.re ∈ Ico 0 I.modulus) :
    I.logPoint w ∈ I.outer.region ∧ I.logPoint w = pt (value (I.logPoint w)) ∧
      value (I.logPoint w) ∈ localCoord I.outer.diskChart '' ball 0 1 := by
  have sI := strip_facts I hI
  have hreg : I.logPoint w ∈ I.outer.region := by
    rcases hw.1.lt_or_eq with h | h
    · exact (sI.mem w ⟨h, hw.2⟩).1
    · exact stub_in_region hI (sI.edge w h.symm)
  have hpt : I.logPoint w = pt (value (I.logPoint w)) := by
    obtain ⟨v, hv⟩ := OnePoint.ne_infty_iff_exists.1 (sI.fin w hw)
    rw [← hv]
    rfl
  refine ⟨hreg, hpt, ?_⟩
  obtain ⟨-, -, -, -, himg, -⟩ := chart_facts I hI
  rw [← himg, hpt] at hreg
  obtain ⟨v, hv, e⟩ := hreg
  rwa [← OnePoint.coe_injective e]

/-- The disk coordinate is continuous up to the inner edge. -/
theorem diskLog_cont (I : AnnularCut) (hI : I.marked) :
    ContinuousOn I.diskLog {w : ℂ | w.re ∈ Ico 0 I.modulus} := by
  obtain ⟨H, hH, hH2⟩ := chart_inv I hI
  refine (hH.comp (contQ I hI) fun w hw => (logPoint_outer I hI hw).2.2).congr fun w hw => ?_
  exact (hH2 _ (logPoint_outer I hI hw).2.2).2

theorem diskLog_ne (I : AnnularCut) (hI : I.marked) {w : ℂ} (hw : w.re ∈ Ico 0 I.modulus)
    (h0 : I.logPoint w ≠ pt 0) : I.diskLog w ≠ 0 := by
  obtain ⟨H, -, hH2⟩ := chart_inv I hI
  have h := hH2 _ (logPoint_outer I hI hw).2.2
  show localCoord (InverseOn I.outer.diskChart disc) (value (I.logPoint w)) ≠ 0
  rw [h.2]
  refine h.1 fun hv => h0 ?_
  rw [(logPoint_outer I hI hw).2.1, hv]

/-- Every point of the outer edge of the strip reads a disk angle. -/
theorem edge_lim (I : AnnularCut) (hI : I.marked) (y : ℝ) : ∃ a : ℝ,
    Tendsto I.diskLog (𝓝[I.openStrip] ((I.modulus : ℂ) + y * Complex.I)) (𝓝 (Complex.exp (a * Complex.I))) := by
  have sI := strip_facts I hI
  have hfit := hI.2.2.2.2.2.2.2.2
  have base : ∀ y0 ∈ Ico (0 : ℝ) fullTurn, ∃ a : ℝ,
      Tendsto I.diskLog (𝓝[I.openStrip] ((I.modulus : ℂ) + y0 * Complex.I)) (𝓝 (Complex.exp (a * Complex.I))) := by
    intro y0 hy0
    rcases hy0.1.lt_or_eq with h | h
    · obtain ⟨a, -, ha⟩ := hfit.2.2 y0 ⟨h, hy0.2⟩
      exact ⟨a, ha⟩
    · refine ⟨0, ?_⟩
      rw [← h]
      simpa using hfit.1
  have htp : (0 : ℝ) < fullTurn := Real.two_pi_pos
  set n : ℤ := toIcoDiv htp 0 y with hn
  set y0 : ℝ := toIcoMod htp 0 y with hy0
  have hy : y = y0 + n * fullTurn := by
    have := toIcoMod_add_toIcoDiv_zsmul htp 0 y
    rw [zsmul_eq_mul] at this
    exact this.symm
  obtain ⟨a, ha⟩ := base y0 (by
    have := toIcoMod_mem_Ico htp 0 y
    rwa [zero_add] at this)
  refine ⟨a, ?_⟩
  set τ : ℂ := (n : ℂ) * ((fullTurn : ℂ) * Complex.I) with hτ
  have hτre : τ.re = 0 := by simp [hτ]
  have hsh : Tendsto (fun w : ℂ => w - τ) (𝓝[I.openStrip] ((I.modulus : ℂ) + y * Complex.I))
      (𝓝[I.openStrip] ((I.modulus : ℂ) + y0 * Complex.I)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have he : (I.modulus : ℂ) + y * Complex.I - τ = (I.modulus : ℂ) + y0 * Complex.I := by
        rw [hy, hτ]
        push_cast
        ring
      rw [← he]
      exact ((continuous_id.sub continuous_const).tendsto _).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with w hw
      show (w - τ).re ∈ Ioo 0 I.modulus
      rw [Complex.sub_re, hτre, sub_zero]
      exact hw
  refine (ha.comp hsh).congr fun w => ?_
  have := sI.per (w - τ) n
  have hτn : (IGBlueprint.Lib.N79_1RingEdge.τ : ℂ) = (fullTurn : ℂ) * Complex.I := by
    unfold IGBlueprint.Lib.N79_1RingEdge.τ fullTurn
    push_cast
    ring
  rw [hτn, show w - τ + (n : ℂ) * ((fullTurn : ℂ) * Complex.I) = w by rw [hτ]; ring] at this
  show localCoord (InverseOn I.outer.diskChart disc) (value (I.logPoint (w - τ))) =
    localCoord (InverseOn I.outer.diskChart disc) (value (I.logPoint w))
  rw [this]

/-- The disk lift extends continuously up to the inner edge off the origin, and to the outer edge. -/
theorem lift_ext (hLD : LiftData) (I : AnnularCut) (hI : I.marked) : ∃ Z : ℂ → ℂ,
    ContinuousOn Z {w : ℂ | w.re ∈ Icc 0 I.modulus ∧ (w.re < I.modulus → I.diskLog w ≠ 0)} ∧
    (∀ w : ℂ, w.re ∈ Icc 0 I.modulus → (w.re < I.modulus → I.diskLog w ≠ 0) →
      Tendsto I.diskLift (𝓝[I.openStrip] w) (𝓝 (Z w))) ∧
    (∀ w : ℂ, w.re ∈ Ico 0 I.modulus → I.diskLog w ≠ 0 → Complex.exp (Z w) = I.diskLog w) ∧
    (∀ w : ℂ, w.re = I.modulus → Z w = I.edgeAngle w.im * Complex.I) := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  obtain ⟨hd, hex, -⟩ := hLD I hI
  have hS := openStrip_convex I
  have inner : ∀ w : ℂ, w.re ∈ Ico 0 I.modulus → I.diskLog w ≠ 0 →
      ∃ l, Tendsto I.diskLift (𝓝[I.openStrip] w) (𝓝 l) ∧ Complex.exp l = I.diskLog w := by
    intro w hw h0
    refine log_lim hS (openStrip_closure hm ⟨hw.1, hw.2.le⟩) hd.continuousOn hex ?_ h0
    refine ((diskLog_cont I hI) w hw).tendsto.mono_left (nhdsWithin_mono _ fun v hv => ?_)
    exact ⟨hv.1.le, hv.2⟩
  have outer : ∀ w : ℂ, w.re = I.modulus →
      Tendsto I.diskLift (𝓝[I.openStrip] w) (𝓝 (I.edgeAngle w.im * Complex.I)) := by
    intro w hw
    have hwe : (I.modulus : ℂ) + w.im * Complex.I = w := by
      rw [← hw]
      exact Complex.re_add_im w
    obtain ⟨a, ha⟩ := edge_lim I hI w.im
    rw [hwe] at ha
    have hcl : w ∈ closure I.openStrip := openStrip_closure hm ⟨hw ▸ hm.le, hw.le⟩
    have : (𝓝[I.openStrip] w).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
    obtain ⟨l, hl, hle⟩ := log_lim hS hcl hd.continuousOn hex ha (Complex.exp_ne_zero _)
    have hre : l.re = 0 := by
      have h := congrArg (‖·‖) hle
      simp only [Complex.norm_exp_ofReal_mul_I] at h
      rw [Complex.norm_exp] at h
      exact Real.exp_eq_one_iff _ |>.1 h
    have hang : I.edgeAngle w.im = l.im := by
      show (limUnder (𝓝[I.openStrip] ((I.modulus : ℂ) + w.im * Complex.I)) I.diskLift).im = l.im
      rw [hwe, hl.limUnder_eq]
    have hle2 : (I.edgeAngle w.im : ℂ) * Complex.I = l := by
      rw [hang]
      apply Complex.ext <;> simp [hre]
    rwa [hle2]
  have all : ∀ w : ℂ, w.re ∈ Icc 0 I.modulus → (w.re < I.modulus → I.diskLog w ≠ 0) →
      ∃ l, Tendsto I.diskLift (𝓝[I.openStrip] w) (𝓝 l) := by
    intro w hw h0
    rcases hw.2.lt_or_eq with h | h
    · obtain ⟨l, hl, -⟩ := inner w ⟨hw.1, h⟩ (h0 h)
      exact ⟨l, hl⟩
    · exact ⟨_, outer w h⟩
  refine ⟨extendFrom I.openStrip I.diskLift, ?_, fun w hw h0 => tendsto_extendFrom (all w hw h0), ?_, ?_⟩
  · exact continuousOn_extendFrom (fun w hw => openStrip_closure hm hw.1) fun w hw => all w hw.1 hw.2
  · intro w hw h0
    obtain ⟨l, hl, hle⟩ := inner w hw h0
    rw [extendFrom_eq (openStrip_closure hm ⟨hw.1, hw.2.le⟩) hl, hle]
  · intro w hw
    exact extendFrom_eq (openStrip_closure hm ⟨hw ▸ hm.le, hw.le⟩) (outer w hw)

/-- The disk lift of a grown cut at its driver is the lift of the old cut at the tip of the grown piece. -/
theorem grown_limit (hLD : LiftData) {I J : AnnularCut} {A : Curve} (hI : I.marked) (hJ : J.marked)
    (hout : J.outer = I.outer) (hg : I.grownAlong A J) {l : ℂ}
    (hl : Tendsto I.diskLift (𝓝[I.openStrip] (value A.finish)) (𝓝 l)) :
    Tendsto J.diskLift (𝓝[J.openStrip] (J.driver * Complex.I)) (𝓝 l) := by
  obtain ⟨Φ, hΦc, hΦ, hΦm, hΦd, -⟩ := hg
  obtain ⟨hd, hex, h0⟩ := hLD I hI
  obtain ⟨hd', hex', h0'⟩ := hLD J hJ
  have hm : 0 < J.modulus := hJ.2.2.2.1
  have hmaps : MapsTo Φ J.openStrip I.openStrip := fun w hw => (hΦ w hw).1
  have hδ1 : ∀ w ∈ J.openStrip, Complex.exp (J.diskLift w - I.diskLift (Φ w)) = 1 := by
    intro w hw
    have e : J.diskLog w = I.diskLog (Φ w) := by
      show localCoord (InverseOn J.outer.diskChart disc) (value (J.logPoint w)) =
        localCoord (InverseOn I.outer.diskChart disc) (value (I.logPoint (Φ w)))
      rw [hout, (hΦ w hw).2]
    rw [Complex.exp_sub, hex' w hw, hex _ (hmaps hw), e, div_self]
    rw [← hex _ (hmaps hw)]
    exact Complex.exp_ne_zero _
  have hδc : ContinuousOn (fun w => J.diskLift w - I.diskLift (Φ w)) J.openStrip :=
    hd'.continuousOn.sub (hd.continuousOn.comp hΦc hmaps)
  have hm0 : ((J.modulus : ℂ)) ∈ closure J.openStrip := openStrip_closure hm (by simp [hm.le])
  have : (𝓝[J.openStrip] (J.modulus : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hm0
  have hΦm' : Tendsto Φ (𝓝[J.openStrip] (J.modulus : ℂ)) (𝓝[I.openStrip] (I.modulus : ℂ)) :=
    tendsto_nhdsWithin_iff.2 ⟨hΦm, eventually_mem_nhdsWithin.mono fun w hw => hmaps hw⟩
  have hzero : ∀ w ∈ J.openStrip, J.diskLift w = I.diskLift (Φ w) := by
    intro w hw
    have h1 : Tendsto (fun w => J.diskLift w - I.diskLift (Φ w)) (𝓝[J.openStrip] (J.modulus : ℂ)) (𝓝 0) := by
      have := h0'.sub (h0.comp hΦm')
      rwa [sub_zero] at this
    have h2 : Tendsto (fun w => J.diskLift w - I.diskLift (Φ w)) (𝓝[J.openStrip] (J.modulus : ℂ))
        (𝓝 (J.diskLift w - I.diskLift (Φ w))) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with v hv
      exact exp_one_const (openStrip_convex J).isPreconnected hδc hδ1 hw hv
    exact sub_eq_zero.1 (tendsto_nhds_unique h2 h1)
  have hΦd' : Tendsto Φ (𝓝[J.openStrip] (J.driver * Complex.I)) (𝓝[I.openStrip] (value A.finish)) :=
    tendsto_nhdsWithin_iff.2 ⟨hΦd, eventually_mem_nhdsWithin.mono fun w hw => hmaps hw⟩
  refine (hl.comp hΦd').congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  exact (hzero w hw).symm

/-- The path leaves the outer region at its first hit of the frontier. -/
theorem exit_out {I : AnnularCut} (hm : I.marked) {F : Curve} {e : PlaneRay} {κ : ℝ → ℝ}
    (h : Lib.N77_2Fin.Kap e κ) (hpath : e.path = F) :
    F.run (F.firstTime (frontier I.outer.region)) ∉ I.outer.region ∧
      F.firstTime (frontier I.outer.region) ∈ Icc (0 : ℝ) 1 ∧
      ∀ u ∈ Ico 0 (F.firstTime (frontier I.outer.region)), F.run u ∉ frontier I.outer.region := by
  have hopen : IsOpen I.outer.region :=
    IsOpen.connectedComponentIn
      ((Lib.N5_4.isCompact_trace _).isClosed.union (Lib.N5_4.isCompact_trace _).isClosed).isOpen_compl
  have hpole : F.run 1 ∉ I.outer.region := by
    intro h1
    rw [← hpath, h.run1] at h1
    refine (connectedComponentIn_subset _ _ h1) (Or.inl ?_)
    exact ⟨1, ⟨zero_le_one, le_rfl⟩, hm.1.1⟩
  have hbdd : BddBelow (insert (1 : ℝ) {u | u ∈ unitInterval ∧ F.run u ∈ frontier I.outer.region}) := by
    refine ⟨0, ?_⟩
    rintro v (rfl | hv)
    · exact zero_le_one
    · exact hv.1.1
  set d := F.firstTime (frontier I.outer.region) with hd
  have hmem : d ∈ insert (1 : ℝ) {u | u ∈ unitInterval ∧ F.run u ∈ frontier I.outer.region} := by
    refine IsClosed.csInf_mem ?_ (insert_nonempty _ _) hbdd
    rw [insert_eq]
    exact isClosed_singleton.union
      (isClosed_Icc.inter (isClosed_frontier.preimage (Lib.N17_2Window.continuous_run F)))
  have hd1 : d ≤ 1 := csInf_le hbdd (mem_insert _ _)
  refine ⟨?_, ⟨le_csInf (insert_nonempty _ _) ?_, hd1⟩, fun u hu hfr => ?_⟩
  · rcases hmem with h1 | h1
    · rw [h1]; exact hpole
    · have := h1.2
      rw [hopen.frontier_eq] at this
      exact this.2
  · rintro v (rfl | hv)
    · exact zero_le_one
    · exact hv.1.1
  · have : d ≤ u := csInf_le hbdd (mem_insert_of_mem _ ⟨⟨hu.1, hu.2.le.trans hd1⟩, hfr⟩)
    exact (not_le.2 hu.2) this

/-- The first line read in the parameter of the path: a continuous path in the closed strip which maps to the path
and has, at the time of every initial piece of the line, the end of that piece. -/
theorem line_param {x : OuterTrial} (hx : x.success) (hp : pole ∉ x.crossing.1.trace) {κ : ℝ → ℝ}
    (h : Lib.N77_2Fin.Kap (coordinateRay x.full.1) κ) (hpath : (coordinateRay x.full.1).path = x.full.1) :
    κ x.data.time < x.full.1.firstTime (frontier x.data.outer.region) ∧
    x.full.1.firstTime (frontier x.data.outer.region) ≤ 1 ∧
    x.data.stub = x.full.1.part 0 (κ x.data.time) ∧
    ∃ z : ℝ → ℂ,
      ContinuousOn z (Icc (κ x.data.time) (x.full.1.firstTime (frontier x.data.outer.region))) ∧
      (∀ u ∈ Icc (κ x.data.time) (x.full.1.firstTime (frontier x.data.outer.region)),
        x.data.logPoint (z u) = x.full.1.run u ∧ (z u).re ∈ Icc 0 x.data.modulus ∧
        (u < x.full.1.firstTime (frontier x.data.outer.region) → (z u).re < x.data.modulus)) ∧
      z (x.full.1.firstTime (frontier x.data.outer.region)) = value x.crossing.1.finish ∧
      ∀ T ∈ Ioc (0 : ℝ) 1, ∃ u ∈ Ioc (κ x.data.time) (x.full.1.firstTime (frontier x.data.outer.region)),
        (x.crossing.1.part 0 T).map (x.data.logPoint ∘ value) = x.full.1.part (κ x.data.time) u ∧
        z u = value (x.crossing.1.run T) := by
  have hgc := line_cont hx hp
  obtain ⟨-, hm, -, -, hmp, -, hcr, hlog, -⟩ := hx
  set I := x.data with hI
  set F := x.full.1 with hF
  set A := x.crossing.1 with hA
  set e := coordinateRay F with he
  set d := F.firstTime (frontier I.outer.region) with hd
  set c := κ I.time with hc
  set g : Sph → Sph := I.logPoint ∘ value with hg
  have hmod : (0 : ℝ) < I.modulus := hm.2.2.2.1
  have hsingle : F.times (pt (e.η I.time)) = {e.capTime F I.time} := hmp.2
  have h0 : I.stub = e.prefixTo I.time := hmp.1
  have hstubF : I.stub = F.part 0 c := by
    rw [h0, ← hpath]
    exact (h.part_eq I.time).symm
  have hfirst : F.firstTime {I.stub.finish} = c := by
    have hfin : I.stub.finish = pt (e.η I.time) := by
      rw [hstubF, Lib.N1_1J.part_finish, ← hpath, hc, h.run]
    have hκ : e.capTime F I.time = c := by
      rw [← hpath]
      exact h.capTime_eq I.time
    have hs : {t ∈ unitInterval | F.run t ∈ ({I.stub.finish} : Set Sph)} = {c} := by
      rw [← hκ, ← hsingle, hfin]
      rfl
    unfold Curve.firstTime
    rw [hs, csInf_pair]
    exact min_eq_right (h.mem I.time).2.le
  have hlog1 : A.map g = F.part c d := by
    rw [← hfirst]
    exact hlog.1
  have hin := ray_in (t := I.time) hm h hpath (h0 ▸ stub_in_region hm)
  have hex := exit_out hm h hpath
  have hcI := h.mem I.time
  have hcd : c < d := hin.1
  have hd1 : d ≤ 1 := hex.2.1.2
  refine ⟨hcd, hd1, hstubF, ?_⟩
  have hcu : c ∈ unitInterval := ⟨hcI.1.le, hcI.2.le⟩
  have hdu : d ∈ unitInterval := hex.2.1
  have hnot : F.run d ≠ F.run c := fun h => hin.2 h.symm
  obtain ⟨p, -, hL, hpG, hpart, -⟩ := Lib.N79_1StubAfter.read (A := A) (g := g) hcu hdu hnot hgc hlog1
  obtain ⟨φ, hφ0, hφ1, hφmono, hφm, hφs, hφrun, hφp⟩ := Lib.N79_1PrefixLine.part_clock F hcu hdu hnot
  set ρ : ℝ → ℝ := Lib.StrongMarkov.phr p with hρ
  have hAs : A.Simple := (hcr.1.1 false).1
  have hAst : A.start = I.start false := (hcr.1.1 false).2.1
  have hAfin : A.finish ∈ I.oneEdge := (hcr.1.1 false).2.2.1
  have hAcl : A.trace ⊆ closure I.strip := (hcr.1.1 false).2.2.2.1
  have hAfirst : A.firstTime I.oneEdge = 1 := (hcr.1.1 false).2.2.2.2.1
  set w : ℝ → ℂ := fun s => value (A.run s) with hw
  have hmemA : ∀ s ∈ unitInterval, A.run s ∈ A.trace := fun s hs => ⟨s, hs, rfl⟩
  have hrz : ∀ s ∈ unitInterval, A.run s = pt (w s) := by
    intro s hs
    obtain ⟨v, hv⟩ := OnePoint.ne_infty_iff_exists.1 (fun h : A.run s = pole => hp (h ▸ hmemA s hs))
    rw [hw]
    beta_reduce
    rw [← hv]
    rfl
  have hwc : ContinuousOn w unitInterval := by
    intro s hs
    have hv : ContinuousAt value (A.run s) := by
      rw [hrz s hs]
      show ContinuousAt value ((w s : OnePoint ℂ))
      rw [OnePoint.continuousAt_coe]
      exact continuousAt_id
    exact (hv.comp (Lib.N17_2Window.continuous_run A).continuousAt).continuousWithinAt
  have hrange : ∀ s ∈ unitInterval, (w s).re ∈ Icc 0 I.modulus := by
    intro s hs
    have h1 : (pt (w s) : Sph) ∈ closure I.strip := by
      rw [← hrz s hs]
      exact hAcl (hmemA s hs)
    have h3 := OnePoint.isOpenEmbedding_coe.isOpenMap.preimage_closure_subset_closure_preimage (s := I.strip) h1
    rw [show ((↑) : ℂ → Sph) ⁻¹' I.strip = {v : ℂ | v.re ∈ Ioo 0 I.modulus} from
      preimage_image_eq _ OnePoint.coe_injective] at h3
    have hcl : IsClosed {v : ℂ | v.re ∈ Icc 0 I.modulus} := isClosed_Icc.preimage Complex.continuous_re
    have hsub : {v : ℂ | v.re ∈ Ioo 0 I.modulus} ⊆ {v : ℂ | v.re ∈ Icc 0 I.modulus} :=
      preimage_mono Ioo_subset_Icc_self
    exact closure_minimal hsub hcl h3
  have hwm : w 1 ∈ {v : ℂ | v.re = I.modulus} := by
    have h1 : A.run 1 ∈ I.oneEdge := hAfin
    rw [hrz 1 (by simp)] at h1
    obtain ⟨v, hv, e1⟩ := h1
    rwa [OnePoint.coe_injective e1] at hv
  have hlt : ∀ s ∈ unitInterval, s < 1 → (w s).re < I.modulus := by
    intro s hs hs1
    refine lt_of_le_of_ne (hrange s hs).2 fun heq => ?_
    have hmemE : A.run s ∈ I.oneEdge := by
      rw [hrz s hs]
      exact ⟨w s, heq, rfl⟩
    have : A.firstTime I.oneEdge ≤ s := by
      refine csInf_le ⟨0, ?_⟩ (mem_insert_of_mem _ ⟨hs, hmemE⟩)
      rintro v (rfl | hv)
      · exact zero_le_one
      · exact hv.1.1
    rw [hAfirst] at this
    exact (not_le.2 hs1) this
  have hgw : ∀ s ∈ unitInterval, p (projIcc 0 1 zero_le_one s) = I.logPoint (w s) := fun s hs => hpG s hs
  -- the clock of the image of the line is strictly increasing
  have hρne : ∀ a ∈ unitInterval, ∀ b ∈ unitInterval, a < b → ρ a ≠ ρ b := by
    intro a ha b hb hab heq
    have hconst := Lib.N79_1StubAfter.const_of_phr_eq hL ha hb hab.le heq
    set b' := (a + b) / 2 with hb'
    have hab' : a < b' := by rw [hb']; linarith
    have hb'b : b' < b := by rw [hb']; linarith
    have hJ : ∀ s ∈ Icc a b', s ∈ unitInterval ∧ s < 1 ∧ I.logPoint (w s) = I.logPoint (w a) := by
      intro s hs
      have hsI : s ∈ unitInterval := ⟨ha.1.trans hs.1, (hs.2.trans hb'b.le).trans hb.2⟩
      refine ⟨hsI, (hs.2.trans_lt hb'b).trans_le hb.2, ?_⟩
      rw [← hgw s hsI, ← hgw a ha]
      exact hconst s ⟨hs.1, hs.2.trans hb'b.le⟩
    have nsimple : ∀ s t, s ∈ unitInterval → t ∈ unitInterval → s ≠ t → w s = w t → False := by
      intro s t hs ht hst he
      exact hst (hAs hs ht (by rw [hrz s hs, hrz t ht, he]))
    have hwcJ : ContinuousOn w (Icc a b') := hwc.mono fun s hs => (hJ s hs).1
    by_cases hz : ∀ s ∈ Icc a b', (w s).re = 0
    · set v : ℝ → ℝ := fun s => (w s).im with hv
      have hwv : ∀ s ∈ Icc a b', w s = (v s : ℂ) * Complex.I := by
        intro s hs
        apply Complex.ext <;> simp [hv, hz s hs]
      have haa : a ∈ Icc a b' := ⟨le_rfl, hab'.le⟩
      have hbb : b' ∈ Icc a b' := ⟨hab'.le, le_rfl⟩
      have hvc : ContinuousOn v (Icc a b') := Complex.continuous_im.comp_continuousOn hwcJ
      by_cases hconstv : ∀ s ∈ Icc a b', v s = v a
      · refine nsimple a b' (hJ a haa).1 (hJ b' hbb).1 hab'.ne ?_
        rw [hwv a haa, hwv b' hbb, hconstv b' hbb]
      · push Not at hconstv
        obtain ⟨s1, hs1, hne⟩ := hconstv
        have hIm : uIcc (v a) (v s1) ⊆ v '' Icc a b' := by
          have hsub : uIcc a s1 ⊆ Icc a b' := uIcc_subset_Icc haa hs1
          exact (intermediate_value_uIcc (hvc.mono hsub)).trans (image_mono hsub)
        refine inner_not_const I hm (c := min (v a) (v s1)) (d := max (v a) (v s1))
          (min_lt_max.2 hne.symm) fun y hy => ?_
        have key : ∀ y ∈ uIcc (v a) (v s1), I.logPoint (y * Complex.I) = I.logPoint (w a) := by
          intro y hy
          obtain ⟨s, hs, rfl⟩ := hIm hy
          rw [← hwv s hs]
          exact (hJ s hs).2.2
        rw [key y hy, key (min (v a) (v s1)) ⟨le_rfl, min_le_max⟩]
    · push Not at hz
      obtain ⟨s1, hs1, hne⟩ := hz
      have hs1I := (hJ s1 hs1).1
      have hpos : 0 < (w s1).re := lt_of_le_of_ne (hrange s1 hs1I).1 (Ne.symm hne)
      have hstripw : w s1 ∈ I.openStrip := ⟨hpos, hlt s1 hs1I (hJ s1 hs1).2.1⟩
      have htp : (0 : ℝ) < fullTurn := Real.two_pi_pos
      have hev : ∀ᶠ s in 𝓝[Icc a b'] s1, 0 < (w s).re ∧ dist (w s) (w s1) < fullTurn := by
        have hcw := (hwcJ s1 hs1).tendsto
        exact ((Complex.continuous_re.tendsto _).comp hcw |>.eventually (lt_mem_nhds hpos)).and
          (hcw.eventually (ball_mem_nhds _ htp))
      have hne' : (𝓝[Icc a b' \ {s1}] s1).NeBot := by
        rw [← mem_closure_iff_nhdsWithin_neBot]
        have : Icc a b' ⊆ closure (Icc a b' \ {s1}) := by
          have hIoo : Ioo a b' \ {s1} ⊆ Icc a b' \ {s1} := diff_subset_diff_left Ioo_subset_Icc_self
          have hdense : Ioo a b' ⊆ closure (Ioo a b' \ {s1}) := by
            rw [diff_eq]
            exact (dense_compl_singleton s1).open_subset_closure_inter isOpen_Ioo
          calc Icc a b' = closure (Ioo a b') := (closure_Ioo hab'.ne).symm
            _ ⊆ closure (Ioo a b' \ {s1}) := closure_minimal hdense isClosed_closure
            _ ⊆ _ := closure_mono hIoo
        exact this hs1
      obtain ⟨s, ⟨hsre, hsd⟩, hsm⟩ :=
        ((hev.filter_mono (nhdsWithin_mono s1 (diff_subset : Icc a b' \ {s1} ⊆ Icc a b'))).and
          self_mem_nhdsWithin).exists
      have hsI := (hJ s hsm.1).1
      have hstrips : w s ∈ I.openStrip := ⟨hsre, hlt s hsI (hJ s hsm.1).2.1⟩
      have sI := strip_facts I hm
      have hval : value (I.logPoint (w s1)) = value (I.logPoint (w s)) := by
        rw [(hJ s1 hs1).2.2, (hJ s hsm.1).2.2]
      obtain ⟨n, hn⟩ := (sI.inj (w s1) hstripw (w s) hstrips).1 hval
      rw [show (IGBlueprint.Lib.N79_1RingEdge.τ : ℂ) = (fullTurn : ℂ) * Complex.I by
        unfold IGBlueprint.Lib.N79_1RingEdge.τ fullTurn
        push_cast
        ring] at hn
      have hn0 : n = 0 := by
        by_contra hn0
        have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
        have h2 : dist (w s) (w s1) = |(n : ℝ)| * fullTurn := by
          rw [dist_eq_norm, hn, add_sub_cancel_left, norm_mul, Complex.norm_intCast, norm_mul,
            Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg htp.le]
        rw [h2] at hsd
        nlinarith
      refine nsimple s s1 hsI hs1I (fun h => hsm.2 h) ?_
      rw [hn, hn0]
      simp
  -- the parametrization
  have hρmem : ∀ s, ρ s ∈ unitInterval := Lib.StrongMarkov.phr_mem p
  have hρ0 : ρ 0 = 0 := Lib.StrongMarkov.phr_zero hL
  have hρ1 : ρ 1 = 1 := Lib.StrongMarkov.phr_one hL
  set R : unitInterval → unitInterval := fun s => ⟨ρ s, hρmem s⟩ with hR
  have hRc : Continuous R := ((Lib.StrongMarkov.continuous_phr p).comp continuous_subtype_val).subtype_mk _
  have hRi : Function.Injective R := by
    intro a b hab
    have e1 : ρ a = ρ b := congrArg Subtype.val hab
    rcases lt_trichotomy (a : ℝ) b with h | h | h
    · exact absurd e1 (hρne a a.2 b b.2 h)
    · exact Subtype.ext h
    · exact absurd e1.symm (hρne b b.2 a a.2 h)
  have hRs : Function.Surjective R := by
    intro y
    have hy : (y : ℝ) ∈ Icc (ρ 0) (ρ 1) := by rw [hρ0, hρ1]; exact y.2
    obtain ⟨s, hs, e1⟩ := intermediate_value_Icc zero_le_one (Lib.StrongMarkov.continuous_phr p).continuousOn hy
    exact ⟨⟨s, hs⟩, Subtype.ext e1⟩
  set E : unitInterval ≃ unitInterval := Equiv.ofBijective R ⟨hRi, hRs⟩ with hE
  set H := Continuous.homeoOfEquivCompactToT2 (f := E) hRc with hH
  set Φ : unitInterval → unitInterval := fun α => ⟨φ α, hφm α⟩ with hΦ
  have hΦc : Continuous Φ := by
    refine Monotone.continuous_of_surjective (fun a b hab => hφmono hab) fun y => ?_
    obtain ⟨a, ha, e1⟩ := hφs y.2
    exact ⟨⟨a, ha⟩, Subtype.ext e1⟩
  set α : ℝ → ℝ := fun u => (u - c) / (d - c) with hα
  set z : ℝ → ℂ := fun u => w (H.symm (Φ (projIcc 0 1 zero_le_one (α u)))) with hz
  have hdc : 0 < d - c := sub_pos.2 hcd
  have hαm : ∀ u ∈ Icc c d, α u ∈ unitInterval := fun u hu =>
    ⟨div_nonneg (sub_nonneg.2 hu.1) hdc.le, (div_le_one hdc).2 (by linarith [hu.2])⟩
  have hzc : Continuous z := by
    have h1 : Continuous fun u => ((H.symm (Φ (projIcc 0 1 zero_le_one (α u))) : unitInterval) : ℝ) :=
      continuous_subtype_val.comp (H.symm.continuous.comp (hΦc.comp (continuous_projIcc.comp
        ((continuous_id.sub continuous_const).div_const _))))
    exact hwc.comp_continuous h1 fun u => Subtype.coe_prop _
  have hHs : ∀ (y : unitInterval), ρ (H.symm y) = y := fun y => congrArg Subtype.val (H.apply_symm_apply y)
  have hHinv : ∀ (s y : unitInterval), (y : ℝ) = ρ s → H.symm y = s := by
    intro s y hy
    apply H.injective
    rw [H.apply_symm_apply]
    exact Subtype.ext hy
  have hraw : F.part c d = Curve.ofRaw p := by
    rw [← hlog1]
    refine Lib.N1_2.ofFun_eq_ofRaw fun s => ?_
    have := hpG s s.2
    rw [projIcc_val] at this
    exact this
  have hzu : ∀ u ∈ Icc c d, ∀ s : unitInterval, (s : ℝ) = H.symm (Φ (projIcc 0 1 zero_le_one (α u))) →
      I.logPoint (z u) = F.run u ∧ z u = w s := by
    intro u hu s hs
    have hzs : z u = w s := by rw [hz]; beta_reduce; rw [← hs]
    refine ⟨?_, hzs⟩
    have hρs : ρ s = φ (α u) := by
      rw [hs, hHs]
      show φ (projIcc 0 1 zero_le_one (α u) : ℝ) = φ (α u)
      rw [projIcc_of_mem zero_le_one (hαm u hu)]
    rw [hzs, ← hgw s s.2, ← Lib.StrongMarkov.run_phr hL, ← hraw]
    show (F.part c d).run (ρ s) = F.run u
    rw [hρs, hφrun _ (hαm u hu)]
    congr 1
    rw [hα]
    beta_reduce
    rw [mul_div_cancel₀ _ hdc.ne', add_sub_cancel]
  have hzd : z d = w 1 := by
    refine (hzu d ⟨hcd.le, le_rfl⟩ ⟨1, by simp⟩ ?_).2
    have e1 : α d = 1 := by rw [hα]; exact div_self hdc.ne'
    have e2 : H.symm (Φ (projIcc 0 1 zero_le_one (α d))) = ⟨1, by simp⟩ := by
      refine hHinv _ _ ?_
      show φ (projIcc 0 1 zero_le_one (α d) : ℝ) = ρ 1
      rw [e1, projIcc_right, hρ1]
      exact hφ1
    rw [e2]
  refine ⟨z, hzc.continuousOn, fun u hu => ?_, ?_, fun T hT => ?_⟩
  · set s : unitInterval := H.symm (Φ (projIcc 0 1 zero_le_one (α u))) with hs
    obtain ⟨h1, h2⟩ := hzu u hu s rfl
    refine ⟨h1, h2 ▸ hrange s s.2, fun hud => ?_⟩
    rcases lt_or_eq_of_le s.2.2 with h3 | h3
    · exact h2 ▸ hlt s s.2 h3
    · exfalso
      have heq : F.run u = F.run d := by
        have h4 := (hzu d ⟨hcd.le, le_rfl⟩ ⟨1, by simp⟩ (by
          have := (hzu d ⟨hcd.le, le_rfl⟩ _ rfl).2
          have e1 : α d = 1 := by rw [hα]; exact div_self hdc.ne'
          have e2 : H.symm (Φ (projIcc 0 1 zero_le_one (α d))) = ⟨1, by simp⟩ := by
            refine hHinv _ _ ?_
            show φ (projIcc 0 1 zero_le_one (α d) : ℝ) = ρ 1
            rw [e1, projIcc_right, hρ1]
            exact hφ1
          rw [e2])).1
        rw [← h1, h2, h3, ← hzd, h4]
      have hu0 : 0 < u := hcI.1.trans_le hu.1
      have hu1 : u < 1 := hud.trans_le hd1
      have hfr : F.run d ∈ frontier I.outer.region ∨ F.run d = pole := by
        by_cases hd1' : d = 1
        · right
          rw [hd1', ← hpath, h.run1]
        · left
          have hmem : d ∈ insert (1 : ℝ) {u | u ∈ unitInterval ∧ F.run u ∈ frontier I.outer.region} := by
            refine IsClosed.csInf_mem ?_ (insert_nonempty _ _) ⟨0, ?_⟩
            · rw [insert_eq]
              exact isClosed_singleton.union
                (isClosed_Icc.inter (isClosed_frontier.preimage (Lib.N17_2Window.continuous_run F)))
            · rintro v (rfl | hv)
              · exact zero_le_one
              · exact hv.1.1
          rcases hmem with h5 | h5
          · exact absurd h5 hd1'
          · exact h5.2
      rcases hfr with h5 | h5
      · exact hex.2.2 u ⟨hu0.le, hud⟩ (heq ▸ h5)
      · obtain ⟨t, ht⟩ := h.onto u ⟨hu0, hu1⟩
        have h6 : F.run u = pt (e.η t) := by rw [← hpath, ← ht, h.run]
        rw [heq, h5] at h6
        exact (OnePoint.coe_ne_infty _) h6.symm
  · have e1 : value A.finish = w 1 := rfl
    rw [e1, ← hzd]
  · have hTu : T ∈ unitInterval := ⟨hT.1.le, hT.2⟩
    obtain ⟨a, ha, haT⟩ := hφs (hρmem T)
    have ha0 : 0 < a := by
      refine lt_of_le_of_ne ha.1 fun h0a => ?_
      rw [← h0a, hφ0, ← hρ0] at haT
      exact hρne 0 (by simp) T hTu hT.1 haT
    set u := c + (d - c) * a with hu
    have hαu : α u = a := by
      rw [hα, hu]
      beta_reduce
      rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hdc.ne']
    have huc : c < u := by rw [hu]; nlinarith
    have hud : u ≤ d := by rw [hu]; nlinarith [ha.2]
    refine ⟨u, ⟨huc, hud⟩, ?_, ?_⟩
    · rw [hpart T hTu]
      show (F.part c d).part 0 (ρ T) = F.part c u
      have h1 := hφp 0 (by simp) a ha ha.1
      rw [hφ0, haT, mul_zero, add_zero] at h1
      exact h1
    · refine (hzu u ⟨huc.le, hud⟩ ⟨T, hTu⟩ ?_).2
      have e2 : H.symm (Φ (projIcc 0 1 zero_le_one (α u))) = ⟨T, hTu⟩ := by
        refine hHinv _ _ ?_
        show φ (projIcc 0 1 zero_le_one (α u) : ℝ) = ρ T
        rw [hαu, projIcc_of_mem zero_le_one ha]
        exact haT
      rw [e2]

/-- A receiver is shorter than one turn. -/
theorem receiver_close {I : AnnularCut} (hm : I.marked) {a b : ℝ} (ha : a ∈ I.outer.receivers false)
    (hb : b ∈ I.outer.receivers false) : |a - b| < fullTurn := by
  have hg := hm.1
  have hlt := hg.2.2.2.2.2.2.2.1
  have hdis := hg.2.2.2.2.2.2.2.2.1
  have htp : (0 : ℝ) < fullTurn := Real.two_pi_pos
  set lo := (I.outer.receiverEnds false).1 with hlo
  set hi := (I.outer.receiverEnds false).2 with hhi
  have hlen : hi - lo ≤ fullTurn := by
    by_contra hcon
    push Not at hcon
    obtain ⟨r, hr⟩ : (I.outer.receivers true).Nonempty := nonempty_Ioo.2 (hlt true)
    have hs := toIocMod_mem_Ioc htp lo r
    set s := toIocMod htp lo r with hsdef
    have hsm : s ∈ I.outer.receivers false := ⟨hs.1, hs.2.trans_lt (by rw [← hhi]; linarith)⟩
    have hcis : cis s = cis r := by
      have h1 := toIocMod_add_toIocDiv_zsmul htp lo r
      rw [zsmul_eq_mul, ← hsdef] at h1
      unfold cis
      refine Complex.exp_eq_exp_iff_exists_int.2 ⟨-(toIocDiv htp lo r), ?_⟩
      have h2 : s = r - (toIocDiv htp lo r : ℝ) * fullTurn := by linarith
      rw [h2]
      unfold fullTurn
      push_cast
      ring
    exact Set.disjoint_left.1 hdis ⟨s, hsm, rfl⟩ ⟨r, hr, hcis.symm⟩
  rw [abs_sub_lt_iff]
  have h1 : lo < a ∧ a < hi := ha
  have h2 : lo < b ∧ b < hi := hb
  exact ⟨by linarith [h1.1, h1.2, h2.1, h2.2], by linarith [h1.1, h1.2, h2.1, h2.2]⟩

theorem tipLimit_of (hLD : LiftData) : TipLimit := by
  intro x x' hx hx' hsg hnr hp hp' ho hf s J J' hg hg' hstub hmod
  have hsg' : stubGeometry x'.full.1 := hf ▸ hsg
  have hJ := stubPrefix_of hx hp hsg hg
  have hJ' := stubPrefix_of hx' hp' hsg' hg'
  rw [← hf] at hJ'
  have hxo : x.data.outer = x'.data.outer := by rw [← hx.1, ← hx'.1, ho]
  obtain ⟨hJo, hJm, -, -, -, T, hT, hjoin, hgrown⟩ := hg
  obtain ⟨hJo', hJm', -, -, -, T', hT', hjoin', hgrown'⟩ := hg'
  set F := x.full.1 with hF
  set e := coordinateRay F with he
  obtain ⟨hpath, hgen, -, hmono, -, -, htop, -⟩ := hsg
  have hm : x.data.marked := hx.2.1
  have hm' : x'.data.marked := hx'.2.1
  have hsingle : F.times (pt (e.η x.data.time)) = {e.capTime F x.data.time} := hx.2.2.2.2.1.2
  have hsingle' : F.times (pt (e.η x'.data.time)) = {e.capTime F x'.data.time} := by
    have := hx'.2.2.2.2.1.2
    rwa [← hf] at this
  obtain ⟨κ, h, hκ, -, -⟩ := Lib.N79_1StubAfter.stub_data hpath hgen hmono htop hsingle
  have P := line_param hx hp h hpath
  have P' : κ x'.data.time < F.firstTime (frontier x'.data.outer.region) ∧
      F.firstTime (frontier x'.data.outer.region) ≤ 1 ∧ x'.data.stub = F.part 0 (κ x'.data.time) ∧
      ∃ z : ℝ → ℂ, ContinuousOn z (Icc (κ x'.data.time) (F.firstTime (frontier x'.data.outer.region))) ∧
        (∀ u ∈ Icc (κ x'.data.time) (F.firstTime (frontier x'.data.outer.region)),
          x'.data.logPoint (z u) = F.run u ∧ (z u).re ∈ Icc 0 x'.data.modulus ∧
          (u < F.firstTime (frontier x'.data.outer.region) → (z u).re < x'.data.modulus)) ∧
        z (F.firstTime (frontier x'.data.outer.region)) = value x'.crossing.1.finish ∧
        ∀ T ∈ Ioc (0 : ℝ) 1, ∃ u ∈ Ioc (κ x'.data.time) (F.firstTime (frontier x'.data.outer.region)),
          (x'.crossing.1.part 0 T).map (x'.data.logPoint ∘ value) = F.part (κ x'.data.time) u ∧
          z u = value (x'.crossing.1.run T) := by
    have Q := line_param (κ := κ) hx' hp'
    rw [← hf] at Q
    exact Q h hpath
  rw [← hxo] at P'
  obtain ⟨hcd, hd1, hIstub, z, hzc, hz, hzd, hzT⟩ := P
  obtain ⟨hcd', -, hIstub', z', hzc', hz', hzd', hzT'⟩ := P'
  set I := x.data with hI
  set I' := x'.data with hI'
  set d := F.firstTime (frontier I.outer.region) with hd
  set c := κ I.time with hc
  set c' := κ I'.time with hc'
  -- the common time of the grown tip
  have hstubJ : J.stub = e.prefixTo J.time := hJ
  have hstubJ' : J'.stub = e.prefixTo J'.time := hJ'
  have htime : J.time = J'.time :=
    Lib.N79_1StubPrefix.time_of_trace hgen hgen (congrArg Curve.trace (by rw [← hstubJ, ← hstubJ', hstub]))
  set x1 := κ J.time with hx1
  have hJx : J.stub = F.part 0 x1 := by
    rw [hstubJ, ← hpath]
    exact (h.part_eq J.time).symm
  have hex := exit_out hm h hpath
  rw [← hd] at hex
  have tipu : ∀ u ∈ Ioc (0 : ℝ) d, F.part 0 u = J.stub → u = x1 := by
    intro u hu hus
    have hu1 : u ≤ 1 := hu.2.trans hd1
    have hmemu : F.run u ∈ J.stub.trace := by
      rw [← hus, Lib.N79_1StubPrefix.trace_part_image]
      refine ⟨1, by simp, ?_⟩
      show F.run (0 + (u - 0) * 1) = F.run u
      rw [zero_add, sub_zero, mul_one]
    have hud : u < d := by
      refine lt_of_le_of_ne hu.2 fun h1 => ?_
      have h2 := stub_in_region hJm hmemu
      rw [hJo, h1] at h2
      exact hex.1 h2
    obtain ⟨t2, ht2⟩ := h.onto u ⟨hu.1, hud.trans_le hd1⟩
    have h3 : e.prefixTo t2 = J.stub := by
      rw [← hus, ← ht2, ← hpath]
      exact (h.part_eq t2).symm
    have h4 : t2 = J.time :=
      Lib.N79_1StubPrefix.time_of_trace hgen hgen (congrArg Curve.trace (by rw [h3, ← hstubJ]))
    rw [← ht2, h4]
  obtain ⟨u, hu, hmapu, hzu⟩ := hzT T ⟨hT.1, hT.2.le⟩
  obtain ⟨u', hu', hmapu', hzu'⟩ := hzT' T' ⟨hT'.1, hT'.2.le⟩
  have hc0 : 0 < c := (h.mem I.time).1
  have hc0' : 0 < c' := (h.mem I'.time).1
  have hsj : ∀ t0 v : ℝ, F.times (pt (e.η t0)) = {e.capTime F t0} → κ t0 < v → v ≤ 1 →
      (F.part 0 (κ t0)).join (F.part (κ t0) v) = F.part 0 v := by
    intro t0 v hs hv hv1
    have h9 := h.capTime_eq t0
    rw [hpath] at h9
    exact Lib.N79_1StubAfter.stub_join h hpath (hs.trans (congrArg (fun r : ℝ => ({r} : Set ℝ)) h9)) hv hv1
  have hux : u = x1 := by
    refine tipu u ⟨hc0.trans hu.1, hu.2⟩ ?_
    have h1 := hsj I.time u hsingle hu.1 (hu.2.trans hd1)
    rw [← hc, ← hIstub, ← hmapu, ← hjoin] at h1
    exact h1.symm
  have hux' : u' = x1 := by
    refine tipu u' ⟨hc0'.trans hu'.1, hu'.2⟩ ?_
    have h1 := hsj I'.time u' hsingle' hu'.1 (hu'.2.trans hd1)
    rw [← hc', ← hIstub', ← hmapu', ← hjoin', ← hstub] at h1
    exact h1.symm
  have hzx : z x1 = value (x.crossing.1.run T) := hux ▸ hzu
  have hzx' : z' x1 = value (x'.crossing.1.run T') := hux' ▸ hzu'
  have hx1c : c < x1 := hux ▸ hu.1
  have hx1c' : c' < x1 := hux' ▸ hu'.1
  have hx1d : x1 < d := by
    have h1 := ray_in (t := J.time) hm h hpath (by
      rw [← hstubJ, ← hJo]
      exact stub_in_region hJm)
    exact h1.1
  -- the two lifts along the path
  obtain ⟨Z, hZc, hZt, hZe, hZo⟩ := lift_ext hLD I hm
  obtain ⟨Z', hZc', hZt', hZe', hZo'⟩ := lift_ext hLD I' hm'
  have into : ∀ (I0 : AnnularCut), I0.marked → ∀ (c0 : ℝ) (z0 : ℝ → ℂ), 0 < c0 →
      (∀ u ∈ Icc c0 d, I0.logPoint (z0 u) = F.run u ∧ (z0 u).re ∈ Icc 0 I0.modulus ∧
        (u < d → (z0 u).re < I0.modulus)) → ∀ u ∈ Icc c0 d,
      (z0 u).re < I0.modulus → I0.diskLog (z0 u) ≠ 0 := by
    intro I0 hI0 c0 z0 hc00 h0 u hu hlt
    refine diskLog_ne I0 hI0 ⟨(h0 u hu).2.1.1, hlt⟩ ?_
    rw [(h0 u hu).1]
    exact hnr u ⟨(hc00.trans_le hu.1).le, hu.2.trans hd1⟩ (hc00.trans_le hu.1)
  set m0 := max c c' with hm0
  have hsub : Icc m0 d ⊆ Icc c d := Icc_subset_Icc_left (le_max_left _ _)
  have hsub' : Icc m0 d ⊆ Icc c' d := Icc_subset_Icc_left (le_max_right _ _)
  have hm0d : m0 < d := max_lt hcd hcd'
  set δ : ℝ → ℂ := fun u => Z (z u) - Z' (z' u) with hδ
  have hδc : ContinuousOn δ (Icc m0 d) := by
    refine (hZc.comp (hzc.mono hsub) fun u hu => ?_).sub (hZc'.comp (hzc'.mono hsub') fun u hu => ?_)
    · exact ⟨(hz u (hsub hu)).2.1, into I hm c z hc0 hz u (hsub hu)⟩
    · exact ⟨(hz' u (hsub' hu)).2.1, into I' hm' c' z' hc0' hz' u (hsub' hu)⟩
  have h1 : ∀ u ∈ Ico m0 d, Complex.exp (δ u) = 1 := by
    intro u hu
    have huc := hsub (Ico_subset_Icc_self hu)
    have huc' := hsub' (Ico_subset_Icc_self hu)
    have l1 := (hz u huc).2.2 hu.2
    have l2 := (hz' u huc').2.2 hu.2
    have n1 := into I hm c z hc0 hz u huc l1
    have n2 := into I' hm' c' z' hc0' hz' u huc' l2
    have e1 : I.diskLog (z u) = I'.diskLog (z' u) := by
      show localCoord (InverseOn I.outer.diskChart disc) (value (I.logPoint (z u))) =
        localCoord (InverseOn I'.outer.diskChart disc) (value (I'.logPoint (z' u)))
      rw [(hz u huc).1, (hz' u huc').1, hxo]
    rw [hδ]
    beta_reduce
    rw [Complex.exp_sub, hZe _ ⟨(hz u huc).2.1.1, l1⟩ n1, hZe' _ ⟨(hz' u huc').2.1.1, l2⟩ n2, e1, div_self n2]
  have h1' : ∀ u ∈ Icc m0 d, Complex.exp (δ u) = 1 := by
    have hE : EqOn (fun u => Complex.exp (δ u)) (fun _ => (1 : ℂ)) (Icc m0 d) :=
      EqOn.of_subset_closure h1 (Complex.continuous_exp.comp_continuousOn hδc) continuousOn_const
        Ico_subset_Icc_self (by rw [closure_Ico hm0d.ne])
    exact fun u hu => hE hu
  have hdd : δ d = 0 := by
    have hrec := hx.2.2.2.2.2.2.1.2.1
    have hrec' := hx'.2.2.2.2.2.2.1.2.1
    have r1 := hrec.2
    have r2 := hrec'.2
    rw [← hI] at r1
    rw [← hI', ← hxo] at r2
    have e1 : (z d).re = I.modulus := by
      rw [hzd]
      obtain ⟨v, hv, e2⟩ := hrec.1
      rw [show value x.crossing.1.finish = v by rw [← e2]; rfl]
      exact hv
    have e1' : (z' d).re = I'.modulus := by
      rw [hzd']
      obtain ⟨v, hv, e2⟩ := hrec'.1
      rw [show value x'.crossing.1.finish = v by rw [← e2]; rfl]
      exact hv
    rw [← hzd] at r1
    rw [← hzd'] at r2
    have hclose := receiver_close hm r1 r2
    rw [sub_sub_sub_cancel_right] at hclose
    have h2 := h1' d ⟨hm0d.le, le_rfl⟩
    have h3 : δ d = ((I.edgeAngle (z d).im - I'.edgeAngle (z' d).im : ℝ) : ℂ) * Complex.I := by
      rw [hδ]
      beta_reduce
      rw [hZo _ e1, hZo' _ e1']
      push_cast
      ring
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h2
    rw [h3] at hn
    have h4 : I.edgeAngle (z d).im - I'.edgeAngle (z' d).im = n * fullTurn := by
      have := congrArg Complex.im hn
      simpa [fullTurn] using this
    have htp : (0 : ℝ) < fullTurn := Real.two_pi_pos
    have hn0 : n = 0 := by
      by_contra hn0
      have h5 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
      rw [h4, abs_mul, abs_of_pos htp] at hclose
      nlinarith
    rw [h3, h4, hn0]
    simp
  have hx1m : x1 ∈ Icc m0 d := ⟨max_le hx1c.le hx1c'.le, hx1d.le⟩
  have hδx : δ x1 = 0 := by
    rw [exp_one_const isPreconnected_Icc hδc h1' hx1m ⟨hm0d.le, le_rfl⟩, hdd]
  have hZZ : Z (z x1) = Z' (z' x1) := sub_eq_zero.1 hδx
  -- the limits at the two drivers
  have tip : ∀ (I0 J0 : AnnularCut) (B : Curve) (Z0 : ℂ → ℂ) (b : ℂ) (T0 : ℝ), I0.marked → J0.marked →
      J0.outer = I0.outer → I0.grownAlong (B.part 0 T0) J0 → value (B.run T0) = b →
      b.re ∈ Icc 0 I0.modulus → (b.re < I0.modulus → I0.diskLog b ≠ 0) →
      (∀ w : ℂ, w.re ∈ Icc 0 I0.modulus → (w.re < I0.modulus → I0.diskLog w ≠ 0) →
        Tendsto I0.diskLift (𝓝[I0.openStrip] w) (𝓝 (Z0 w))) →
      Tendsto J0.diskLift (𝓝[J0.openStrip] (J0.driver * Complex.I)) (𝓝 (Z0 b)) := by
    intro I0 J0 B Z0 b T0 hI0 hJ0 ho0 hgr hb hbr hbn hZ0
    refine grown_limit hLD hI0 hJ0 ho0 hgr ?_
    rw [Lib.N1_1J.part_finish, hb]
    exact hZ0 b hbr hbn
  have hx1I : x1 ∈ Icc c d := ⟨hx1c.le, hx1d.le⟩
  have hx1I' : x1 ∈ Icc c' d := ⟨hx1c'.le, hx1d.le⟩
  have L1 := tip I J x.crossing.1 Z (z x1) T hm hJm hJo hgrown hzx.symm (hz x1 hx1I).2.1
    (into I hm c z hc0 hz x1 hx1I) hZt
  have L2 := tip I' J' x'.crossing.1 Z' (z' x1) T' hm' hJm' hJo' hgrown' hzx'.symm (hz' x1 hx1I').2.1
    (into I' hm' c' z' hc0' hz' x1 hx1I') hZt'
  have hout : J'.outer = J.outer := by rw [hJo', hJo, ← hxo]
  have hlp : J'.logPoint = J.logPoint := logPoint_eq hout hstub.symm hmod.symm
  have hos : J'.openStrip = J.openStrip := by
    unfold AnnularCut.openStrip
    rw [← hmod]
  have hdl : J'.diskLift = J.diskLift := by
    have e1 : J'.diskLog = J.diskLog := by
      funext w
      unfold AnnularCut.diskLog
      rw [hlp, hout]
    unfold AnnularCut.diskLift
    rw [e1, hos, ← hmod]
  rw [hdl, hos, ← hZZ] at L2
  exact ⟨_, L1, L2⟩

end Tip

/-- **The lift of driver and force is fixed**, from the two proved facts on the disk lift and the stub mark. -/
theorem sameLift_of' (hGM : GrownMark) (hLT : LiftTurn) (hLD : LiftData) : SameLift :=
  sameLift_of hGM hLT driverTurn forceUnique (tipLimit_of hLD)

end IGBlueprint.QMeas
