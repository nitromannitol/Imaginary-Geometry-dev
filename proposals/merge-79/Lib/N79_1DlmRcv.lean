import IGBlueprint.Lib.N79_1DlmOrd
import IGBlueprint.Lib.N79_1DlmFld
import IGBlueprint.Lib.N79_1DlmStg

/-!
# Node 79.1, a contact with line 1: the receiver at the contact

`rcv`: the half disc of the stage about the contact with the closed reading map `Φc`. `Tight`: the radius is small enough. Under `Tight` the receiver has
all the properties which node 62.8 asks.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N79_1Dlm

open IGBlueprint IGBlueprint.Lib IGBlueprint.AnnularCut IGBlueprint.Lib.N62_8Fin IGBlueprint.Root79Tail
open IGBlueprint.Lib.N79_1RingEdge (strip τ)
open IGBlueprint.Lib.N28_4Fin (sd)

/-- The receiver at the contact height `y₀`, in the stage with the root height `y`. -/
def rcv (I J : AnnularCut) (Φ Φc : ℂ → ℂ) (y y₀ ρ : ℝ) (s : Side) (n : ℤ) : Receiver where
  center := y - y₀
  radius := ρ
  s := s
  F := fun q => pt (Φc (toStrip y (value q)))
  arg := stageArg I J Φ y n

/-- The radius `ρ` is small enough at the contact height `y₀`. -/
structure Tight (J : AnnularCut) (Φc : ℂ → ℂ) (y₀ c ε : ℝ) (X : Window) (ρ : ℝ) : Prop where
  pos : 0 < ρ
  mod : ρ < J.modulus
  inj : InjOn Φc {w : ℂ | 0 ≤ w.re ∧ ‖w - y₀ * Complex.I‖ ≤ ρ}
  maps : ∀ w : ℂ, 0 ≤ w.re → ‖w - y₀ * Complex.I‖ ≤ ρ → Φc w ∈ points X
  disc : |y₀ - c| + ρ ≤ ε

theorem half_closed {J : AnnularCut} {y₀ ρ : ℝ} (h : ρ < J.modulus) {w : ℂ} (h0 : 0 ≤ w.re) (h1 : ‖w - y₀ * Complex.I‖ ≤ ρ) :
    w ∈ closedStrip J.modulus ∧ w.re < J.modulus := by
  have h2 := (le_abs_self _).trans ((Complex.abs_re_le_norm (w - y₀ * Complex.I)).trans h1)
  have : (w - y₀ * Complex.I).re = w.re := by simp
  rw [this] at h2
  exact ⟨⟨h0, (h2.trans_lt h).le⟩, h2.trans_lt h⟩

/-- **Small half discs are tight.** -/
theorem tight_exists {I J : AnnularCut} {A : Curve} {T : ℝ} {Φ Φc : ℂ → ℂ} (hg : Grown I J A T Φ) (hc : Closes I J Φ Φc) {y₀ c ε : ℝ}
    (hd : ∀ n : ℤ, y₀ ≠ J.driver + fullTurn * n) (hy : |y₀ - c| < ε) {X : Window} (hX : Φc (y₀ * Complex.I) ∈ points X) :
    ∃ ρ₀ > 0, ∀ ρ ∈ Ioc 0 ρ₀, Tight J Φc y₀ c ε X ρ := by
  have E := edgeRead hg hc
  have mJ : 0 < J.modulus := hg.markJ.2.2.2.1
  have hf : fullTurn = 2 * π := rfl
  have hp : (0 : ℝ) < 2 * π := by positivity
  -- the period of the contact
  set m : ℤ := ⌊(y₀ - J.driver) / (2 * π)⌋ with hm
  have m1 : (m : ℝ) * (2 * π) ≤ y₀ - J.driver := (le_div_iff₀ hp).1 (Int.floor_le _)
  have m2 : y₀ - J.driver < ((m : ℝ) + 1) * (2 * π) := (div_lt_iff₀ hp).1 (Int.lt_floor_add_one _)
  have m1' : (m : ℝ) * (2 * π) < y₀ - J.driver := lt_of_le_of_ne m1 fun h => hd m (by rw [hf]; linarith)
  have z0 : (y₀ : ℂ) * Complex.I ∈ closedStrip J.modulus := by
    show ((y₀ : ℂ) * Complex.I).re ∈ Icc 0 J.modulus
    simp [mJ.le]
  have near : ∀ᶠ w in 𝓝[closedStrip J.modulus] ((y₀ : ℂ) * Complex.I), Φc w ∈ points X := (hc.cont _ z0).eventually (X.isOpen.mem_nhds hX)
  obtain ⟨r, hr, hr'⟩ := Metric.mem_nhdsWithin_iff.1 near
  refine ⟨min (min (J.modulus / 2) (r / 2)) (min (ε - |y₀ - c|) (min (y₀ - J.driver - m * (2 * π)) (((m : ℝ) + 1) * (2 * π) - (y₀ - J.driver)))), ?_, ?_⟩
  · refine lt_min (lt_min (by linarith) (by linarith)) (lt_min (by linarith) (lt_min (by linarith) (by linarith)))
  rintro ρ ⟨h0, h1⟩
  have a1 : ρ ≤ J.modulus / 2 := h1.trans ((min_le_left _ _).trans (min_le_left _ _))
  have a2 : ρ ≤ r / 2 := h1.trans ((min_le_left _ _).trans (min_le_right _ _))
  have a3 : ρ ≤ ε - |y₀ - c| := h1.trans ((min_le_right _ _).trans (min_le_left _ _))
  have a4 : ρ ≤ y₀ - J.driver - m * (2 * π) := h1.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have a5 : ρ ≤ ((m : ℝ) + 1) * (2 * π) - (y₀ - J.driver) := h1.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hmod : ρ < J.modulus := by linarith
  refine ⟨h0, hmod, ?_, fun w hw hw' => hr' ⟨by rw [mem_ball, dist_eq_norm]; linarith, (half_closed hmod hw hw').1⟩, by linarith⟩
  -- points of the edge
  have edge : ∀ w : ℂ, w.re = 0 → ‖w - y₀ * Complex.I‖ ≤ ρ → w = (w.im : ℂ) * Complex.I ∧
      w.im ∈ Icc (J.driver + m * (2 * π)) (J.driver + m * (2 * π) + 2 * π) := by
    intro w hw hw'
    have h2 := (Complex.abs_im_le_norm (w - y₀ * Complex.I)).trans hw'
    have : (w - y₀ * Complex.I).im = w.im - y₀ := by simp
    rw [this] at h2
    have h3 := abs_le.1 h2
    exact ⟨Complex.ext (by simp [hw]) (by simp), by linarith [h3.1], by linarith [h3.2]⟩
  have inside : ∀ w : ℂ, 0 < w.re → ‖w - y₀ * Complex.I‖ ≤ ρ → w ∈ strip J.modulus := fun w hw hw' => ⟨hw, (half_closed hmod hw.le hw').2⟩
  have mix : ∀ w w' : ℂ, 0 < w.re → ‖w - y₀ * Complex.I‖ ≤ ρ → w'.re = 0 → ‖w' - y₀ * Complex.I‖ ≤ ρ → Φc w ≠ Φc w' := by
    intro w w' h1 h2 h3 h4 e
    refine E.notimg w'.im ⟨w, inside w h1 h2, ?_⟩
    rw [← (edge w' h3 h4).1, ← e, hc.eq (inside w h1 h2)]
  rintro w ⟨hw, hw'⟩ v ⟨hv, hv'⟩ e
  rcases hw.eq_or_lt with h1 | h1 <;> rcases hv.eq_or_lt with h2 | h2
  · obtain ⟨e1, i1⟩ := edge w h1.symm hw'
    obtain ⟨e2, i2⟩ := edge v h2.symm hv'
    have := (base_inj hg hc).1 m i1 i2 (by show Φc _ = Φc _; rw [← e1, ← e2, e])
    rw [e1, e2, this]
  · exact absurd e.symm (mix v w h2 hv' h1.symm hw')
  · exact absurd e (mix w v h1 hw' h2.symm hv')
  · have e' : Φ w = Φ v := by rw [← hc.eq (inside w h1 hw'), ← hc.eq (inside v h2 hv'), e]
    exact E.read.injOn (inside w h1 hw') (inside v h2 hv') e'

section
variable {I J : AnnularCut} {Φ Φc : ℂ → ℂ} {y y₀ c ε ρ : ℝ} {X : Window} {s : Side} {n : ℤ}

theorem toStrip_dist (y y₀ : ℝ) (z : ℂ) : ‖toStrip y z - y₀ * Complex.I‖ = ‖z - ((y - y₀ : ℝ) : ℂ)‖ := by
  have : toStrip y z - y₀ * Complex.I = -Complex.I * (z - ((y - y₀ : ℝ) : ℂ)) := by
    unfold toStrip; push_cast; ring
  rw [this, norm_mul, norm_neg, Complex.norm_I, one_mul]

theorem rcv_rim : (rcv I J Φ Φc y y₀ ρ s n).rim ⊆ pt '' {z : ℂ | 0 ≤ z.im ∧ ‖z - ((y - y₀ : ℝ) : ℂ)‖ ≤ ρ} := by
  have hK : IsCompact {z : ℂ | 0 ≤ z.im ∧ ‖z - ((y - y₀ : ℝ) : ℂ)‖ ≤ ρ} := by
    have h1 : IsClosed {z : ℂ | 0 ≤ z.im} := isClosed_le continuous_const Complex.continuous_im
    have h2 := (isCompact_closedBall (((y - y₀ : ℝ) : ℂ)) ρ).inter_left h1
    convert h2 using 1
    ext z
    simp [mem_closedBall, dist_eq_norm]
  refine closure_minimal ?_ (hK.image OnePoint.continuous_coe).isClosed
  rintro _ ⟨z, hz, rfl⟩
  rw [cap_points] at hz
  refine ⟨z, ⟨le_of_lt hz.1, ?_⟩, rfl⟩
  have := hz.2
  rw [mem_ball, dist_eq_norm] at this
  exact this.le

theorem Tight.strip (_ : Tight J Φc y₀ c ε X ρ) {z : ℂ} (h0 : 0 ≤ z.im) (h1 : ‖z - ((y - y₀ : ℝ) : ℂ)‖ ≤ ρ) :
    0 ≤ (toStrip y z).re ∧ ‖toStrip y z - y₀ * Complex.I‖ ≤ ρ := ⟨by rwa [toStrip_re], by rwa [toStrip_dist]⟩

theorem rcv_cont (hc : Closes I J Φ Φc) (h : Tight J Φc y₀ c ε X ρ) :
    ContinuousOn (rcv I J Φ Φc y y₀ ρ s n).F (rcv I J Φ Φc y y₀ ρ s n).rim := by
  refine OnePoint.continuous_coe.comp_continuousOn (hc.cont.comp ((toStrip_diff y).continuous.comp_continuousOn ((Root79Line2.cont_value univ).mono fun q hq => ?_)) fun q hq => ?_)
  · obtain ⟨z, -, rfl⟩ := rcv_rim hq
    exact ⟨z, mem_univ _, rfl⟩
  · obtain ⟨z, hz, rfl⟩ := rcv_rim hq
    obtain ⟨h1, h2⟩ := h.strip (y := y) hz.1 hz.2
    exact (half_closed h.mod h1 h2).1

theorem rcv_inj (h : Tight J Φc y₀ c ε X ρ) : InjOn (rcv I J Φ Φc y y₀ ρ s n).F (rcv I J Φ Φc y y₀ ρ s n).rim := by
  intro q hq q' hq' e
  obtain ⟨z, hz, rfl⟩ := rcv_rim hq
  obtain ⟨z', hz', rfl⟩ := rcv_rim hq'
  have := h.inj (h.strip (y := y) hz.1 hz.2) (h.strip (y := y) hz'.1 hz'.2) (OnePoint.coe_injective e)
  rw [toStrip_inj y this]

theorem rcv_maps (h : Tight J Φc y₀ c ε X ρ) : MapsTo (rcv I J Φ Φc y y₀ ρ s n).F (rcv I J Φ Φc y y₀ ρ s n).rim (onSphere X) := by
  intro q hq
  obtain ⟨z, hz, rfl⟩ := rcv_rim hq
  obtain ⟨h1, h2⟩ := h.strip (y := y) hz.1 hz.2
  exact ⟨_, h.maps _ h1 h2, rfl⟩

theorem cap_strip (h : Tight J Φc y₀ c ε X ρ) {z : ℂ} (hz : z ∈ points (rcv I J Φ Φc y y₀ ρ s n).cap) :
    toStrip y z ∈ J.openStrip ∧ 0 < z.im ∧ ‖z - ((y - y₀ : ℝ) : ℂ)‖ < ρ := by
  rw [cap_points] at hz
  have h2 := hz.2
  rw [mem_ball, dist_eq_norm] at h2
  have h0 : 0 < z.im := hz.1
  obtain ⟨h3, h4⟩ := h.strip (y := y) h0.le h2.le
  exact ⟨⟨by rwa [toStrip_re], (half_closed h.mod h3 h4).2⟩, h0, h2⟩

theorem rcv_eq (hc : Closes I J Φ Φc) (h : Tight J Φc y₀ c ε X ρ) :
    EqOn (localCoord (rcv I J Φ Φc y y₀ ρ s n).F) (fun z => Φ (toStrip y z)) (points (rcv I J Φ Φc y y₀ ρ s n).cap) :=
  fun _ hz => hc.eq (cap_strip h hz).1

theorem rcv_lift {A : Curve} {T : ℝ} (hg : Grown I J A T Φ) (hc : Closes I J Φ Φc) (h : Tight J Φc y₀ c ε X ρ) :
    DifferentiableOn ℂ (localCoord (rcv I J Φ Φc y y₀ ρ s n).F) (points (rcv I J Φ Φc y y₀ ρ s n).cap) ∧
      Lift (points (rcv I J Φ Φc y y₀ ρ s n).cap) (localCoord (rcv I J Φ Φc y y₀ ρ s n).F) (rcv I J Φ Φc y y₀ ρ s n).arg := by
  have hR := hg.reads
  have hd := (IGBlueprint.ChartTurn.chart_turn I J hg.markI hg.markJ hg.outer hR.1 hR.2.1 hR.2.2.1).1
  have hL := stage_lift hg.markI hg.markJ hg.outer hR.1 hR.2.1 hR.2.2.1 (y := y) (C := points (rcv I J Φ Φc y y₀ ρ s n).cap)
    (fun z hz => (cap_strip h hz).1) n
  refine ⟨(hd.comp (toStrip_diff y).differentiableOn fun z hz => (cap_strip h hz).1).congr (rcv_eq hc h), hL.1, fun z hz => ?_⟩
  rw [(rcv_eq hc h).deriv (rcv I J Φ Φc y y₀ ρ s n).cap.isOpen hz]
  exact hL.2 z hz

theorem rcv_field (p : PairParameters) (hp : p.good) {A : Curve} {T : ℝ} (hg : Grown I J A T Φ) (hc : Closes I J Φ Φc)
    (h : Tight J Φc y₀ c ε X ρ) (hf : Fld I.window) (hε : 2 * ε < min π J.modulus) {g : HField}
    (hgf : restrictField (halfDisc c ε) g = J.edgeField p (restrictField J.window hf) c ε) (hle : J.window ≤ I.window)
    (hXs : points X ⊆ I.openStrip) (hXi : InjOn (localCoord (I.logPoint ∘ value)) (points X)) (φ : ℝ) :
    restrictField (rcv I J Φ Φc y y₀ ρ s n).cap (pullAdd hWin (fun z => z + ((-y : ℝ) : ℂ)) (fun _ => φ) g) =
      coordField (rcv I J Φ Φc y y₀ ρ s n).cap (localCoord (rcv I J Φ Φc y y₀ ρ s n).F) (rcv I J Φ Φc y y₀ ρ s n).arg (chi p.q)
        (shift (shift (I.angularField p hf X) (n * (sd p.q).r)) φ) := by
  have hR := hg.reads
  rw [stage_field p hp hg.markI hg.markJ hg.outer hle hR.1 hR.2.1 hR.2.2.1 hf hε hgf (y := y) (C := (rcv I J Φ Φc y y₀ ρ s n).cap) (X := X)
    (fun z hz => (cap_strip h hz).2.1) (fun z hz => ?_) hXs hXi (fun z hz => ?_) n φ]
  · exact N4_6FieldRead.pullAdd_congr_on _ (fun z hz => (rcv_eq hc h hz).symm) fun z hz => rfl
  · obtain ⟨-, h1, h2⟩ := cap_strip h hz
    have ho : IsOpen {ζ : ℂ | 0 < ζ.im ∧ ‖ζ+c‖ < ε} :=
      (isOpen_lt continuous_const Complex.continuous_im).inter (isOpen_lt (continuous_id.add continuous_const).norm continuous_const)
    have hhd : points (halfDisc c ε) = {ζ : ℂ | 0 < ζ.im ∧ ‖ζ+c‖ < ε} := ho.interior_eq
    rw [hhd]
    refine ⟨by simpa using h1, ?_⟩
    have e : z + ((-y : ℝ) : ℂ) + c = (z - ((y - y₀ : ℝ) : ℂ)) + (((-(y₀ - c) : ℝ)) : ℂ) := by push_cast; ring
    rw [e]
    refine (norm_add_le _ _).trans_lt ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_neg]
    linarith [h.disc]
  · obtain ⟨h1, h2, h3⟩ := cap_strip h hz
    rw [← hc.eq h1]
    obtain ⟨h4, h5⟩ := h.strip (y := y) h2.le h3.le
    exact h.maps _ h4 h5

theorem rcv_real (x : ℝ) : (rcv I J Φ Φc y y₀ ρ s n).F (realPt x) = pt (Φc (((y - x : ℝ) : ℂ) * Complex.I)) := by
  show pt (Φc (toStrip y (x : ℂ))) = _
  rw [toStrip_real]

end

end IGBlueprint.Lib.N79_1Dlm
