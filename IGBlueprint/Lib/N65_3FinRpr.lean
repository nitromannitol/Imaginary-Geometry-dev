import IGBlueprint.Lib.N65_3FinRpc

/-!
# Node 65.3, `PortStep`: the receiver

`port_rcv`: a flow stage near a real point `y` of the later half-plane (`StageAt`) and a chart `F` of this half-plane give a receiver for the contact rule. The field of the stage is
the field in the chart `F` only on the open set `O`, which contains `y`; so the half-disk of the receiver is taken so small that the chart of the stage maps it into `O`.
The proof follows `N65_4Fin.exists_rcv`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N65_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N61_3Fin (Ag)
open IGBlueprint.Lib.N65_4Fin (StageAt turnAngle heldOf hbar_im pt_cl rim_sub argOf_sub_turn cum_marks)
open QuantumZipper (Hbar)

theorem opp_opp' (s : Side) : s.opp.opp = s := by cases s <;> rfl

/-- The receiver: the chart of the stage, followed by the chart `F`. -/
def portRcv (F : SphereMap) (α : ℂ → ℝ) (τ : Side) (f : ℂ → ℂ) (θ : ℂ → ℝ) (c v r : ℝ) : Receiver :=
  ⟨v, r, τ, fun p => F (atInfinity f p), fun z => α (f z) + θ z - c⟩

/-- What a contact needs apart from the clocks (`Faced`), for the wall `P`. -/
structure PortAt (F : SphereMap) (k φ : ℝ) (g : HField) (P : Passage) (w : Word) (X : Stage) (G : HField) (f : ℂ → ℂ) (v : ℝ) (R : Receiver) (q : ℝ)
    (ρ : ℝ → ℝ) : Prop where
  pos : 0 < R.radius
  low : -2 < q
  read : OpenReading w R.s R.base q
  cont : ContinuousOn R.F R.rim
  inj : InjOn R.F R.rim
  diff : DifferentiableOn ℂ (localCoord R.F) (points R.cap)
  lift : Lift (points R.cap) (localCoord R.F) R.arg
  trans : R.transports k φ g (heldOf w X G)
  mid : v ∈ R.base
  wcont : ContinuousOn ρ R.base
  wmono : StrictMonoOn (fun x => R.s.sign * ρ x) R.base
  wall : ∀ x ∈ R.base, ρ x ∈ P.I ∧ R.F (realPt x) = pt (P.pos (ρ x))
  map : ∀ z, R.F (pt z) = F (pt (f z))
  near : ∃ r > 0, ∀ z ∈ Hbar, ‖z - v‖ < r → pt z ∈ R.rim

/-- **The receiver.** -/
theorem port_rcv {F : SphereMap} {α : ℂ → ℝ} (hL : Pchart F α) {E : Set (Word × (Stage × HField))} {s τ : Side} {m : ℕ} {Y : Curve} {k : ℝ} {g₀ g : HField}
    {O : Set ℂ} {P : Passage} {δ : ℝ} {b : ℝ → ℝ}
    {t y : ℝ} {w : Word} {X : Stage} {G : HField} {f : ℂ → ℂ} {θ : ℂ → ℝ} {v r ε : ℝ} {κ : ℝ → ℝ}
    (S : StageAt E k (turnAngle s τ m) g₀ Y τ t y w X G f θ v r ε κ) (ho : w.ordered) (hO : IsOpen O) (hyO : (y : ℂ) ∈ O)
    (hfld : Ag O g₀ (coordField hWin (localCoord F) α (chi k) g)) (hδ : 0 < δ) (hl : P.localArc (b y)) (b1 : ContinuousOn b (Ioo (y - δ) (y + δ)))
    (b2 : StrictMonoOn (fun x => τ.sign * b x) (Ioo (y - δ) (y + δ))) (b3 : ∀ x ∈ Ioo (y - δ) (y + δ), pt (P.pos (b x)) = F (realPt x))
    (hin : F (realPt y) ∈ half) : ∃ R q ρ, PortAt F k s.θ g P w X G f v R q ρ := by
  obtain ⟨δ', hδ', L, W⟩ := hL.land (σ := τ.opp) hδ hl b1 (by rw [opp_opp']; exact b2) b3
  have hP := S.plate
  have hfH : ∀ z ∈ Hbar, f z ∈ Hbar := fun z hz => hP.maps hz
  have hvH : (v : ℂ) ∈ Hbar := by show 0 ≤ ((v : ℝ) : ℂ).im; simp
  -- the points near `y` go to the open half-plane
  obtain ⟨r₁, hr₁, h1⟩ : ∃ r₁ > 0, ∀ z ∈ Hbar, ‖z - y‖ < r₁ → F (pt z) ∈ half := by
    have hc : ContinuousWithinAt (fun z : ℂ => F (pt z)) Hbar (y : ℂ) :=
      (hL.cont _ (pt_cl (by show 0 ≤ ((y : ℝ) : ℂ).im; simp))).comp OnePoint.continuous_coe.continuousWithinAt fun z hz => pt_cl hz
    obtain ⟨r₁, hr₁, h2⟩ := Metric.mem_nhdsWithin_iff.1 (hc (N60_1Fin.half_open.mem_nhds hin))
    exact ⟨r₁, hr₁, fun z hz hzr => h2 ⟨by rwa [mem_ball, dist_eq_norm], hz⟩⟩
  obtain ⟨r₅, hr₅, h5'⟩ := Metric.isOpen_iff.1 hO _ hyO
  -- the chart of the stage is continuous at `v`
  set e := min (min r₁ r₅) (min δ δ') with he
  have he0 : 0 < e := lt_min (lt_min hr₁ hr₅) (lt_min hδ hδ')
  obtain ⟨r₂, hr₂, h2⟩ : ∃ r₂ > 0, ∀ z ∈ Hbar, ‖z - v‖ < r₂ → ‖f z - y‖ < e := by
    obtain ⟨r₂, hr₂, h3⟩ := Metric.continuousWithinAt_iff.1 (hP.cont _ hvH) e he0
    refine ⟨r₂, hr₂, fun z hz hzr => ?_⟩
    have := h3 hz (by rwa [dist_eq_norm])
    rwa [S.at_, dist_eq_norm] at this
  obtain ⟨r₃, hr₃, h3⟩ := S.real
  obtain ⟨r₄, hr₄, h4⟩ := Metric.eventually_nhds_iff.1 (cum_marks ho S.side S.free)
  have hv0 : 0 < |v| := abs_pos.2 fun h => N7_2Fin.ray_ne S.side h
  set ρ := min (min r₂ r₃) (min r₄ |v|) / 2 with hρ
  have hm : 0 < min (min r₂ r₃) (min r₄ |v|) := lt_min (lt_min hr₂ hr₃) (lt_min hr₄ hv0)
  have hρ0 : 0 < ρ := half_pos hm
  have a2 : ρ < r₂ := (half_lt_self hm).trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have a3 : ρ < r₃ := (half_lt_self hm).trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have a4 : ρ < r₄ := (half_lt_self hm).trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have a5 : ρ < |v| := (half_lt_self hm).trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hfe : ∀ z ∈ Hbar, ‖z - v‖ ≤ ρ → ‖f z - y‖ < e := fun z hz hr => h2 z hz (hr.trans_lt a2)
  have hreal : ∀ x : ℝ, |x - v| ≤ ρ → f x = ((f x).re : ℝ) := fun x hx =>
    Complex.ext rfl (h3 x ⟨by linarith [(abs_le.1 hx).1], by linarith [(abs_le.1 hx).2]⟩)
  have hmono : StrictMonoOn (fun x : ℝ => (f x).re) (Ioo (v - r₃) (v + r₃)) := N59_1Fin.real_strict hP fun u hu => by
    rw [mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt] at hu
    exact h3 u ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hI : ∀ x : ℝ, |x - v| ≤ ρ → x ∈ Ioo (v - r₃) (v + r₃) := fun x hx => ⟨by linarith [(abs_le.1 hx).1], by linarith [(abs_le.1 hx).2]⟩
  -- the chart of the stage is injective on the closed half disc
  have hfi : ∀ z ∈ Hbar, ‖z - v‖ ≤ ρ → ∀ z' ∈ Hbar, ‖z' - v‖ ≤ ρ → f z = f z' → z = z' := by
    have cs : ∀ z ∈ Hbar, ‖z - v‖ ≤ ρ → z ∈ H ∨ ∃ x : ℝ, z = x ∧ |x - v| ≤ ρ := fun z hz hr => by
      rcases (hbar_im.1 hz).lt_or_eq with h | h
      · exact Or.inl h
      · have e : z = ((z.re : ℝ) : ℂ) := Complex.ext rfl h.symm
        rw [e, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hr
        exact Or.inr ⟨z.re, e, hr⟩
    have mix : ∀ z ∈ H, ∀ x : ℝ, |x - v| ≤ ρ → f z ≠ f x := fun z hz x hx h => by
      have h5 : 0 < (f z).im := hP.up hz
      rw [h, hreal x hx, Complex.ofReal_im] at h5
      exact lt_irrefl _ h5
    intro z hz hr z' hz' hr' h
    rcases cs z hz hr with h5 | ⟨x, rfl, hx⟩ <;> rcases cs z' hz' hr' with h6 | ⟨x', rfl, hx'⟩
    · exact hP.inj h5 h6 h
    · exact absurd h (mix z h5 x' hx')
    · exact absurd h.symm (mix z' h6 x hx)
    · rw [hmono.injOn (hI x hx) (hI x' hx') (congrArg Complex.re h)]
  set c := τ.sign * (2 * π * m) with hc
  set R := portRcv F α τ f θ c v ρ with hR
  have hcap : points R.cap ⊆ H := by rw [N62_8Fin.cap_points]; exact inter_subset_left
  have hrim : ∀ p ∈ R.rim, ∃ z ∈ Hbar, ‖z - v‖ ≤ ρ ∧ p = pt z := fun p hp => rim_sub hp
  have hmaps : MapsTo R.F R.rim (onSphere hWin) := fun p hp => by
    obtain ⟨z, hz, hr, rfl⟩ := hrim p hp
    exact h1 _ (hfH z hz) ((hfe z hz hr).trans_le ((min_le_left _ _).trans (min_le_left _ _)))
  have hnear : ∀ z ∈ Hbar, ‖z - v‖ ≤ ρ → f z ∈ near y δ' := fun z hz hr =>
    near_of (hfH z hz) ((hfe z hz hr).trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  have hbase : ∀ x ∈ R.base, |x - v| ≤ ρ := fun x hx => abs_le.2 ⟨by have : v - ρ < x := hx.1; linarith, by have : x < v + ρ := hx.2; linarith⟩
  have hfb : ∀ x ∈ R.base, (f x).re ∈ Ioo (y - min δ δ') (y + min δ δ') := fun x hx => by
    have h5 := hfe x (by show 0 ≤ ((x : ℝ) : ℂ).im; simp) (by rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]; exact hbase x hx)
    rw [hreal x (hbase x hx), ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h5
    have h6 := abs_lt.1 (h5.trans_le (min_le_right _ _))
    exact ⟨by linarith [h6.1], by linarith [h6.2]⟩
  have hfb1 : ∀ x ∈ R.base, (f x).re ∈ Ioo (y - δ) (y + δ) := fun x hx =>
    Ioo_subset_Ioo (by linarith [min_le_left δ δ']) (by linarith [min_le_left δ δ']) (hfb x hx)
  have hfb2 : ∀ x ∈ R.base, (f x).re ∈ Ioo (y - δ') (y + δ') := fun x hx =>
    Ioo_subset_Ioo (by linarith [min_le_right δ δ']) (by linarith [min_le_right δ δ']) (hfb x hx)
  have hlift : Lift H (fun z => localCoord F (f z)) (fun z => α (f z) + θ z) :=
    N14_1.lift_comp_on QuantumZipper.isOpen_H QuantumZipper.isOpen_H hL.diff hP.hol hP.up hL.lift hP.lift
  have hF : ContinuousOn R.F R.rim := by
    intro p hp
    obtain ⟨z, hz, hr, rfl⟩ := hrim p hp
    have k1 : ContinuousWithinAt value R.rim (pt z) := (N1_1.continuousAt_value z).continuousWithinAt
    have k2 : ContinuousWithinAt (fun p => f (value p)) R.rim (pt z) := ContinuousWithinAt.comp (t := Hbar) (f := value) (g := f)
      (hP.cont z hz) k1 fun p hp => by obtain ⟨z', hz', -, rfl⟩ := hrim p hp; exact hz'
    have k3 : ContinuousWithinAt (fun p => F (pt (f (value p)))) R.rim (pt z) := ContinuousWithinAt.comp (t := closure half)
      (f := fun p => pt (f (value p))) (g := F) (hL.cont _ (pt_cl (hfH z hz)))
      (OnePoint.continuous_coe.continuousAt.comp_continuousWithinAt k2) fun p hp => by
        obtain ⟨z', hz', -, rfl⟩ := hrim p hp; exact pt_cl (hfH z' hz')
    exact k3.congr (fun p hp => by obtain ⟨z', -, -, rfl⟩ := hrim p hp; rfl) rfl
  refine ⟨R, w.cum τ |v|, fun x => b (f x).re, hρ0, S.read, ⟨isOpen_Ioo, isConnected_Ioo (by show v - ρ < v + ρ; linarith), fun x hx => ?_, fun x hx => ?_⟩,
    hF, fun p hp p' hp' h => ?_, ?_, ?_, ⟨hmaps, ?_⟩, ⟨by show v - ρ < v; linarith, by show v < v + ρ; linarith⟩, ?_, fun x hx x' hx' hxx => ?_, fun x hx => ?_,
    fun _ => rfl, ρ, hρ0, fun z hz hr => N62_8Fin.mem_rim (d := R) hρ0 hz hr.le⟩
  · have h5 := abs_le.1 (hbase x hx)
    have h6 : 0 < τ.sign * v := S.side
    show 0 < τ.sign * x
    cases hs : τ <;> rw [hs] at h6 <;> simp only [Side.sign] at h6 ⊢
    · rw [abs_of_neg (by linarith)] at a5; linarith [h5.2]
    · rw [abs_of_pos (by linarith)] at a5; linarith [h5.1]
  · exact h4 (by rw [Real.dist_eq]; exact (hbase x hx).trans_lt a4)
  · obtain ⟨z, hz, hr, rfl⟩ := hrim p hp
    obtain ⟨z', hz', hr', rfl⟩ := hrim p' hp'
    rw [hfi z hz hr z' hz' hr' (L.inj (hnear z hz hr) (hnear z' hz' hr') (congrArg value h))]
  · exact (hL.diff.comp hP.hol hP.up).mono hcap
  · refine ⟨((hlift.1.sub continuousOn_const).mono hcap), fun z hz => ?_⟩
    have h5 := argOf_sub_turn (hlift.2 z (hcap hz)) (τ.select (-(m : ℤ)) (m : ℤ))
    have h6 : ((τ.select (-(m : ℤ)) (m : ℤ) : ℤ) : ℝ) * (2 * π) = c := by
      rw [hc]; cases τ <;> simp [Side.select, Side.sign] <;> ring
    rw [h6] at h5
    exact h5
  · have hcO : MapsTo f (points R.cap) (H ∩ O) := fun z hz => by
      rw [N62_8Fin.cap_points] at hz
      have hzr : ‖z - v‖ ≤ ρ := by rw [← dist_eq_norm]; exact (mem_ball.1 hz.2).le
      refine ⟨hP.up hz.1, h5' ?_⟩
      rw [mem_ball, dist_eq_norm]
      exact (hfe z (le_of_lt (show (0 : ℝ) < z.im from hz.1)) hzr).trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have hθ : ContinuousOn (fun z => -chi k * θ z) H := continuousOn_const.mul hP.lift.1
    show restrictField R.cap G = _
    rw [S.fld, show turnAngle s τ m = s.θ + c from rfl]
    unfold coordField
    rw [N27_5FinHR.restrict_pull (U := hWin) (A := R.cap) (B := hWin) hcap hP.hol hP.inj hP.up hθ,
      (ag_shift hfld ((s.θ + c) * chi k)).pull hO (hP.hol.mono hcap) (hP.inj.mono hcap) hcO (hθ.mono hcap), hL.low k c s.θ g]
    exact N14_1.coordField_comp_on (U := hWin) (V := hWin) (W := R.cap) (chi k) hL.diff hL.inj hL.maps (hL.lift.1.sub continuousOn_const) (hP.hol.mono hcap)
      (hP.inj.mono hcap) (fun z hz => hP.up (hcap hz)) (hP.lift.1.mono hcap) (fun _ _ => rfl)
      (fun z _ => by show α (f z) - c + θ z = _; exact (sub_add_eq_add_sub _ _ _)) _
  · refine b1.comp (Complex.continuous_re.comp_continuousOn ((hP.cont.comp Complex.continuous_ofReal.continuousOn fun x _ => ?_).mono (subset_univ _))) hfb1
    show 0 ≤ ((x : ℝ) : ℂ).im; simp
  · exact b2 (hfb1 x hx) (hfb1 x' hx') (hmono (hI x (hbase x hx)) (hI x' (hbase x' hx')) hxx)
  · refine ⟨(W.mem _ (hfb2 x hx)).1, ?_⟩
    rw [b3 _ (hfb1 x hx)]
    show F (pt (f x)) = F (pt (((f x).re : ℝ) : ℂ))
    rw [← hreal x (hbase x hx)]

end IGBlueprint.Lib.N65_3Fin
