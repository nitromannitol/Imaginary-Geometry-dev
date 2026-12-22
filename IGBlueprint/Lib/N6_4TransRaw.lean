import IGBlueprint.Lib.N6_4Shared
import IGBlueprint.Lib.N3_2FullBranch
import IGBlueprint.Lib.N6_4Tip

/-! Node 6.4, the transition between the charts of two pockets. Where the chart
of the first pocket lands in the window of the second, the composite with the
inverse chart of the second is holomorphic and its derivative has the difference
of the calibrated arguments as argument. In the right normalized charts the
same holds with the arguments read through the mirror for left pockets. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex

namespace IGBlueprint.Lib.N6_4

open IGBlueprint IGBlueprint.Lib

theorem argOf_inv' {x : ℝ} {z : ℂ} (h : ArgOf x z) : ArgOf (-x) z⁻¹ := by
  refine ⟨inv_ne_zero h.1, ?_⟩
  have hz := h.2
  calc z⁻¹ = ((‖z‖ : ℂ) * cis x)⁻¹ := by rw [← hz]
    _ = ((‖z⁻¹‖ : ℝ) : ℂ) * cis (-x) := by
      unfold cis
      rw [mul_inv, ← Complex.exp_neg, norm_inv]
      push_cast
      ring_nf

theorem argOf_neg_conj {x : ℝ} {z : ℂ} (h : ArgOf x z) : ArgOf (-x) (starRingEnd ℂ z) := by
  refine ⟨(map_ne_zero _).2 h.1, ?_⟩
  have hz := h.2
  calc starRingEnd ℂ z = starRingEnd ℂ ((‖z‖ : ℂ) * cis x) := by rw [← hz]
    _ = ((‖starRingEnd ℂ z‖ : ℝ) : ℂ) * cis (-x) := by
      unfold cis
      rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.norm_conj]
      congr 2
      simp [Complex.conj_ofReal]

variable {c d : Curve} {p q : Pocket}

theorem chart_inj (hq : q.ofChord d) : InjOn q.chart (closure half) := hq.2.2.2.2.1.2

theorem chart_cont (hq : q.ofChord d) : ContinuousOn q.chart (closure half) :=
  hq.2.2.2.2.1.1.1.2

theorem isCompact_closure_half : IsCompact (closure half : Set Sph) :=
  isClosed_closure.isCompact

theorem chart_lift (hp : p.ofChord c) : Lift QuantumZipper.H (localCoord p.chart) p.arg :=
  hp.2.2.2.2.2.2.2.2.2.1

theorem chart_arg_lim (hp : p.ofChord c) {x : ℝ} (hx : x ∈ p.side.ray) :
    Tendsto p.arg (𝓝[QuantumZipper.H] (x : ℂ)) (𝓝 0) :=
  hp.2.2.2.2.2.2.2.2.2.2 x hx

theorem lc_hasDerivAt (hp : p.ofChord c) {w : ℂ} (hw : w ∈ QuantumZipper.H) :
    HasDerivAt (localCoord p.chart) (deriv (localCoord p.chart) w) w :=
  (differentiableAt_of_deriv_ne_zero ((chart_lift hp).2 w hw).1).hasDerivAt

theorem chart_mem_dom (hp : p.ofChord c) {w : ℂ} (hw : w ∈ QuantumZipper.H) :
    p.chart (pt w) ∈ onSphere p.dom :=
  N9_8.image_half hp ▸ mem_image_of_mem _ (N17_2Chart.mem_half.2 hw)

theorem pt_value_of_dom {y : Sph} {U : Window} (hy : y ∈ onSphere U) : pt (value y) = y := by
  obtain ⟨w, -, rfl⟩ := hy
  rfl

/-- The inverse chart in complex coordinates. -/
def lcInv (q : Pocket) (w : ℂ) : ℂ := value (InverseOn q.chart (closure half) (pt w))

/-- The raw transition. -/
def τraw (p q : Pocket) (w : ℂ) : ℂ := lcInv q (localCoord p.chart w)

theorem inverseOn_dom (hq : q.ofChord d) {y : Sph} (hy : y ∈ onSphere q.dom) :
    InverseOn q.chart (closure half) y ∈ half ∧ q.chart (InverseOn q.chart (closure half) y) = y := by
  rw [← N9_8.image_half hq] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  rw [inverseOn_self (subset_closure hx) (chart_inj hq)]
  exact ⟨hx, rfl⟩

theorem lcInv_spec (hq : q.ofChord d) {w : ℂ} (hw : w ∈ points q.dom) :
    pt (lcInv q w) = InverseOn q.chart (closure half) (pt w) ∧ lcInv q w ∈ QuantumZipper.H := by
  obtain ⟨h1, -⟩ := inverseOn_dom hq ⟨w, hw, rfl⟩
  obtain ⟨u, hu, e⟩ := h1
  refine ⟨?_, ?_⟩
  · unfold lcInv
    rw [← e]
    rfl
  · unfold lcInv
    rw [← e]
    exact hu

theorem lc_lcInv (hq : q.ofChord d) {w : ℂ} (hw : w ∈ points q.dom) :
    localCoord q.chart (lcInv q w) = w := by
  show value (q.chart (pt (lcInv q w))) = w
  rw [(lcInv_spec hq hw).1, (inverseOn_dom hq ⟨w, hw, rfl⟩).2]
  rfl

theorem lcInv_cont (hq : q.ofChord d) {w : ℂ} (hw : w ∈ points q.dom) : ContinuousAt (lcInv q) w := by
  have hinv := N14_1.continuousOn_inverseOn isCompact_closure_half (chart_cont hq) (chart_inj hq)
  have hsub : onSphere q.dom ⊆ q.chart '' closure half := by
    rw [← N9_8.image_half hq]
    exact image_mono subset_closure
  have h1 : ContinuousAt (fun w : ℂ => InverseOn q.chart (closure half) (pt w)) w := by
    have hcw : ContinuousWithinAt (fun w : ℂ => InverseOn q.chart (closure half) (pt w))
        (points q.dom) w :=
      (hinv (pt w) (hsub ⟨w, hw, rfl⟩)).comp OnePoint.continuous_coe.continuousWithinAt
        fun z hz => hsub ⟨z, hz, rfl⟩
    exact hcw.continuousAt (q.dom.isOpen.mem_nhds hw)
  have h2 : ContinuousAt value (InverseOn q.chart (closure half) (pt w)) := by
    rw [← (lcInv_spec hq hw).1]
    exact OnePoint.continuousAt_coe.2 continuousAt_id
  exact ContinuousAt.comp (x := w) h2 h1

theorem lcInv_hasDerivAt (hq : q.ofChord d) {w : ℂ} (hw : w ∈ points q.dom) :
    HasDerivAt (lcInv q) (deriv (localCoord q.chart) (lcInv q w))⁻¹ w := by
  have hH := (lcInv_spec hq hw).2
  refine HasDerivAt.of_local_left_inverse (lcInv_cont hq hw) (lc_hasDerivAt hq hH)
    ((chart_lift hq).2 _ hH).1 ?_
  filter_upwards [q.dom.isOpen.mem_nhds hw] with z hz
  exact lc_lcInv hq hz

theorem lc_mem_dom (hp : p.ofChord c) {w : ℂ} (hw : w ∈ QuantumZipper.H)
    (hpq : p.chart (pt w) ∈ onSphere q.dom) : localCoord p.chart w ∈ points q.dom ∧
      pt (localCoord p.chart w) = p.chart (pt w) := by
  obtain ⟨w', hw', e⟩ := hpq
  refine ⟨?_, ?_⟩
  · show value (p.chart (pt w)) ∈ _
    rw [← e]
    exact hw'
  · show pt (value (p.chart (pt w))) = _
    rw [← e]
    rfl

theorem τraw_hasDerivAt (hp : p.ofChord c) (hq : q.ofChord d) {w : ℂ} (hw : w ∈ QuantumZipper.H)
    (hpq : p.chart (pt w) ∈ onSphere q.dom) :
    HasDerivAt (τraw p q)
      ((deriv (localCoord q.chart) (τraw p q w))⁻¹ * deriv (localCoord p.chart) w) w := by
  have h := (lcInv_hasDerivAt hq (lc_mem_dom hp hw hpq).1).comp w (lc_hasDerivAt hp hw)
  exact h

theorem τraw_mem_H (hp : p.ofChord c) (hq : q.ofChord d) {w : ℂ} (hw : w ∈ QuantumZipper.H)
    (hpq : p.chart (pt w) ∈ onSphere q.dom) : τraw p q w ∈ QuantumZipper.H :=
  (lcInv_spec hq (lc_mem_dom hp hw hpq).1).2

theorem τraw_argOf (hp : p.ofChord c) (hq : q.ofChord d) {w : ℂ} (hw : w ∈ QuantumZipper.H)
    (hpq : p.chart (pt w) ∈ onSphere q.dom) :
    ArgOf (p.arg w - q.arg (τraw p q w)) (deriv (τraw p q) w) := by
  rw [(τraw_hasDerivAt hp hq hw hpq).deriv]
  have h1 := argOf_inv' ((chart_lift hq).2 _ (τraw_mem_H hp hq hw hpq))
  have h2 := (chart_lift hp).2 w hw
  have h := N4_5X.argOf_mul h1 h2
  rwa [show -q.arg (τraw p q w) + p.arg w = p.arg w - q.arg (τraw p q w) by ring] at h

/-- The raw transition in sphere form. -/
theorem pt_τraw (hp : p.ofChord c) (hq : q.ofChord d) {w : ℂ} (hw : w ∈ QuantumZipper.H)
    (hpq : p.chart (pt w) ∈ onSphere q.dom) :
    pt (τraw p q w) = InverseOn q.chart (closure half) (p.chart (pt w)) := by
  unfold τraw
  rw [(lcInv_spec hq (lc_mem_dom hp hw hpq).1).1, (lc_mem_dom hp hw hpq).2]

/-! ### The right normalized transition -/

/-- The mirror in complex coordinates for left pockets. -/
def nmap (s : Side) (y : ℂ) : ℂ := if s = .left then -(starRingEnd ℂ y) else y

theorem nmap_right (y : ℂ) : nmap .right y = y := rfl

theorem nmap_left (y : ℂ) : nmap .left y = -(starRingEnd ℂ y) := rfl

theorem nmap_mem_H (s : Side) {y : ℂ} (hy : y ∈ QuantumZipper.H) : nmap s y ∈ QuantumZipper.H := by
  cases s
  · show 0 < (-(starRingEnd ℂ y)).im
    simpa using (show (0 : ℝ) < y.im from hy)
  · exact hy

theorem continuous_nmap (s : Side) : Continuous (nmap s) := by
  cases s
  · exact (Complex.continuous_conj).neg
  · exact continuous_id

theorem nmap_nmap (s : Side) (y : ℂ) : nmap s (nmap s y) = y := by
  cases s
  · simp [nmap_left]
  · rfl

theorem toRight_pt (s : Side) (y : ℂ) : s.toRight (pt y) = pt (nmap s y) := by
  cases s
  · rw [toRight_left, nmap_left]
    rfl
  · rfl

theorem nmap_ofReal (s : Side) (x : ℝ) : nmap s (x : ℂ) = ((s.sign * x : ℝ) : ℂ) := by
  cases s
  · simp [nmap_left, Side.sign]
  · simp [nmap_right, Side.sign]

/-- The normalized calibrated argument. -/
def narg (p : Pocket) (y : ℂ) : ℝ := p.side.sign * p.arg (nmap p.side y)

theorem narg_cont (hp : p.ofChord c) : ContinuousOn (narg p) QuantumZipper.H :=
  continuousOn_const.mul ((chart_lift hp).1.comp (continuous_nmap _).continuousOn
    fun _ hy => nmap_mem_H _ hy)

theorem narg_lim (hp : p.ofChord c) {x : ℝ} (hx : 0 < x) :
    Tendsto (narg p) (𝓝[QuantumZipper.H] (x : ℂ)) (𝓝 0) := by
  have hmem : p.side.sign * x ∈ p.side.ray := by
    show 0 < p.side.sign * (p.side.sign * x)
    rw [← mul_assoc, sign_mul_self, one_mul]
    exact hx
  have hT : Tendsto (nmap p.side) (𝓝[QuantumZipper.H] (x : ℂ))
      (𝓝[QuantumZipper.H] ((p.side.sign * x : ℝ) : ℂ)) := by
    rw [← nmap_ofReal]
    exact tendsto_nhdsWithin_iff.2 ⟨((continuous_nmap _).tendsto _).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun _ hy => nmap_mem_H _ hy⟩
  have h := ((chart_arg_lim hp hmem).comp hT).const_mul p.side.sign
  rw [mul_zero] at h
  exact h

/-- The normalized transition. -/
def ntrans (p q : Pocket) (y : ℂ) : ℂ := value (InverseOn (nchart q) (closure half) (nchart p (pt y)))

theorem nchart_pt (p : Pocket) (y : ℂ) : nchart p (pt y) = p.chart (pt (nmap p.side y)) := by
  show p.chart (p.side.toRight (pt y)) = _
  rw [toRight_pt]

theorem inverseOn_nchart (hq : q.ofChord d) {Y : Sph} (hY : Y ∈ q.chart '' closure half) :
    InverseOn (nchart q) (closure half) Y =
      q.side.toRight (InverseOn q.chart (closure half) Y) := by
  obtain ⟨h1, h2⟩ := N14_1.inverseOn_spec hY
  have hm : q.side.toRight (InverseOn q.chart (closure half) Y) ∈ closure half :=
    mapsTo_toRight _ h1
  have he : nchart q (q.side.toRight (InverseOn q.chart (closure half) Y)) = Y := by
    show q.chart (q.side.toRight (q.side.toRight _)) = Y
    rw [N1_1.toRight_invol, h2]
  conv_lhs => rw [← he]
  exact inverseOn_self hm (nchart_inj hq)

/-- The normalized transition through the raw one. -/
theorem ntrans_eq (hp : p.ofChord c) (hq : q.ofChord d) (hs : p.side = q.side) {y : ℂ}
    (hy : y ∈ QuantumZipper.H) (hpq : nchart p (pt y) ∈ onSphere q.dom) :
    ntrans p q y = nmap q.side (τraw p q (nmap p.side y)) := by
  have hmy := nmap_mem_H p.side hy
  rw [nchart_pt] at hpq
  have hY : p.chart (pt (nmap p.side y)) ∈ q.chart '' closure half := by
    rw [← N9_8.image_half hq] at hpq
    exact image_mono subset_closure hpq
  unfold ntrans
  rw [nchart_pt, inverseOn_nchart hq hY, ← pt_τraw hp hq hmy hpq, toRight_pt]
  rfl

/-- The shared set in normalized coordinates. -/
def sharedSet (p q : Pocket) : Set ℂ := {y : ℂ | y ∈ QuantumZipper.H ∧ nchart p (pt y) ∈ onSphere q.dom}

theorem isOpen_sharedSet (hp : p.ofChord c) (hq : q.ofChord d) : IsOpen (sharedSet p q) := by
  have hcont : ContinuousOn (nchart p ∘ pt) QuantumZipper.H :=
    (continuousOn_comp_pt (nchart_cont hp)).mono fun _ hy => le_of_lt (show (0 : ℝ) < _ from hy)
  exact hcont.isOpen_inter_preimage QuantumZipper.isOpen_H (N6_6Region.dom_region hq).1

theorem ntrans_mem_H (hp : p.ofChord c) (hq : q.ofChord d) (hs : p.side = q.side) {y : ℂ}
    (hy : y ∈ sharedSet p q) : ntrans p q y ∈ QuantumZipper.H := by
  rw [ntrans_eq hp hq hs hy.1 hy.2]
  have hpq' : p.chart (pt (nmap p.side y)) ∈ onSphere q.dom := by rw [← nchart_pt]; exact hy.2
  exact nmap_mem_H _ (τraw_mem_H hp hq (nmap_mem_H _ hy.1) hpq')

theorem ntrans_hasDerivAt (hp : p.ofChord c) (hq : q.ofChord d) (hs : p.side = q.side) {y : ℂ}
    (hy : y ∈ sharedSet p q) :
    ∃ D : ℂ, HasDerivAt (ntrans p q) D y ∧ ArgOf (narg p y - narg q (ntrans p q y)) D := by
  have hqs : q.side = p.side := hs.symm
  have hmy := nmap_mem_H p.side hy.1
  have hpq' : p.chart (pt (nmap p.side y)) ∈ onSphere q.dom := by rw [← nchart_pt]; exact hy.2
  have hτ := τraw_hasDerivAt hp hq hmy hpq'
  have hA := τraw_argOf hp hq hmy hpq'
  rw [hτ.deriv] at hA
  have hent := ntrans_eq hp hq hs hy.1 hy.2
  have hev : ntrans p q =ᶠ[𝓝 y] fun y => nmap p.side (τraw p q (nmap p.side y)) := by
    filter_upwards [(isOpen_sharedSet hp hq).mem_nhds hy] with y' hy'
    rw [ntrans_eq hp hq hs hy'.1 hy'.2, hqs]
  unfold narg
  rw [hent, hqs]
  generalize hD0 : (deriv (localCoord q.chart) (τraw p q (nmap p.side y)))⁻¹ *
    deriv (localCoord p.chart) (nmap p.side y) = D0 at hτ hA
  generalize hS : p.side = S at hτ hA hev hmy ⊢
  cases S
  · simp only [nmap_left] at hτ hA hev ⊢
    have h1 := hτ.comp (starRingEnd ℂ y) (hasDerivAt_neg (starRingEnd ℂ y))
    have h2 := h1.conj_conj
    rw [Complex.conj_conj] at h2
    have h3 := h2.neg
    have e : -(starRingEnd ℂ (D0 * -1)) = starRingEnd ℂ D0 := by simp
    rw [e] at h3
    refine ⟨starRingEnd ℂ D0, h3.congr_of_eventuallyEq hev, ?_⟩
    have h4 := argOf_neg_conj hA
    have e2 : -(p.arg (-(starRingEnd ℂ) y) - q.arg (τraw p q (-(starRingEnd ℂ) y))) =
        Side.left.sign * p.arg (-(starRingEnd ℂ) y) -
          Side.left.sign * q.arg (-(starRingEnd ℂ) (-(starRingEnd ℂ) (τraw p q (-(starRingEnd ℂ) y)))) := by
      simp only [map_neg, Complex.conj_conj, neg_neg, Side.sign]
      ring
    rwa [e2] at h4
  · simp only [nmap_right] at hτ hA hev ⊢
    refine ⟨D0, hτ.congr_of_eventuallyEq hev, ?_⟩
    simpa [Side.sign] using hA

theorem ntrans_lift (hp : p.ofChord c) (hq : q.ofChord d) (hs : p.side = q.side) :
    Lift (sharedSet p q) (ntrans p q) (fun y => narg p y - narg q (ntrans p q y)) := by
  have hdiff : ∀ y ∈ sharedSet p q, DifferentiableAt ℂ (ntrans p q) y := fun y hy => by
    obtain ⟨D, hD, -⟩ := ntrans_hasDerivAt hp hq hs hy
    exact hD.differentiableAt
  refine ⟨((narg_cont hp).mono fun _ hy => hy.1).sub ((narg_cont hq).comp
    (fun y hy => (hdiff y hy).continuousAt.continuousWithinAt)
    fun _ hy => ntrans_mem_H hp hq hs hy), fun y hy => ?_⟩
  obtain ⟨D, hD, hA⟩ := ntrans_hasDerivAt hp hq hs hy
  rw [hD.deriv]
  exact hA

end IGBlueprint.Lib.N6_4
