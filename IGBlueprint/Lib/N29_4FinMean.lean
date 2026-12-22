import IGBlueprint.Lib.N29_4FinMark
import IGBlueprint.Lib.N29_4FinArg
import InteractingSLE.GFF.LocalSets.PointVariance

/-! # Node 29.4: point values of the force mean and of the Green covariance

Radial bump tests read harmonic functions at their centre, so the force mean and the Green
covariance tested against unit bumps are point values. -/

set_option autoImplicit false
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped NNReal ComplexConjugate

namespace IGBlueprint.Lib.N29_4Fin

open InteractingSLE InteractingSLE.Restart
open QuantumZipper (greenH zeroGFFTestCov)
local notation "QH" => QuantumZipper.H

/-! ### The word as one finite family -/

abbrev Ix (w : Word) := Fin w.left.length ⊕ Fin w.right.length

def sd (w : Word) : Ix w → Side := Sum.elim (fun _ => .left) (fun _ => .right)
def xx (w : Word) : Ix w → ℝ := Sum.elim (fun i => (w.left.get i).1) (fun i => (w.right.get i).1)
def rr (w : Word) : Ix w → ℝ := Sum.elim (fun i => (w.left.get i).2) (fun i => (w.right.get i).2)

def VV (a : HalfPath) (w : Word) (t : ℝ≥0) (i : Ix w) : ℝ := a.mark (sd w i) (xx w i) t

theorem sign_xx {w : Word} (hw : w.legal) (i : Ix w) : 0 ≤ (sd w i).sign * xx w i := by
  obtain ⟨⟨-, h1, -, h2⟩, -⟩ := hw
  rcases i with i | i
  · have := h1 i
    simp only [sd, xx, Sum.elim_inl, Side.sign]
    change (w.left.get i).1 ≤ 0 at this
    linarith
  · have := h2 i
    simp only [sd, xx, Sum.elim_inr, Side.sign]
    change 0 ≤ (w.right.get i).1 at this
    linarith

theorem readA_eq (a : HalfPath) (w : Word) (t : ℝ≥0) (W e : ℝ) :
    N29_4.readA a w t W e = AA (rr w) W (VV a w t) e (a.edge .left t) (a.edge .right t) := by
  unfold N29_4.readA AA N29_4.moment
  rw [Fintype.sum_sum_type]
  rfl

theorem tot_eq (w : Word) : N29_4.tot w .left + N29_4.tot w .right = ∑ i, rr w i := by
  rw [Fintype.sum_sum_type]; rfl

/-- The constant `c = 1/√q`. -/
def cc (q : ℝ) : ℝ := (Real.sqrt q)⁻¹

theorem cc_pos {q : ℝ} (hq : 0 < q) : 0 < cc q := inv_pos.2 (Real.sqrt_pos.2 hq)

/-- The force mean through the mapping-out function of the hull. -/
def Nz (a : HalfPath) (q : ℝ) (w : Word) (b : ℝ) (t : ℝ≥0) (W e : ℝ) (z : ℂ) : ℝ :=
  NN b (cc q) (chi q) (rr w) (Gf a t z) W (VV a w t) e (a.edge .left t) (a.edge .right t) (Lf a t z).im

variable {a : HalfPath} {t : ℝ≥0}

theorem forceMean_eq (ha : a.valid) (q : ℝ) (w : Word) (b W e : ℝ) {z : ℂ} (hz : z ∈ a.exterior t) :
    a.forceMean q w b t W e z = Nz a q w b t W e z := by
  unfold HalfPath.forceMean Nz NN HalfPath.weightedArgs
  rw [g_eq ha t hz, argDeriv_eq ha t hz, Fintype.sum_sum_type]
  rfl

theorem isOpen_ext (ha : a.valid) (t : ℝ≥0) : IsOpen (a.exterior t) := by
  rw [ext_eq ha]; exact (hull ha t).isOpen

theorem ext_sub (ha : a.valid) (t : ℝ≥0) : a.exterior t ⊆ QH := by
  rw [ext_eq ha]; exact diff_subset

/-- **The force mean is harmonic** on the exterior. -/
theorem harmonic_mean (ha : a.valid) (q : ℝ) (w : Word) (b W e : ℝ) :
    InnerProductSpace.HarmonicOnNhd (a.forceMean q w b t W e) (a.exterior t) := by
  intro z hz
  have hop := isOpen_ext ha t
  have hg := mapOut ha t
  have hn := hop.mem_nhds hz
  have hn' : QH \ Kf a t ∈ 𝓝 z := by rwa [← ext_eq ha]
  have hz' : z ∈ QH \ Kf a t := by rwa [← ext_eq ha]
  have hG : AnalyticAt ℂ (Gf a t) z := hg.1.1.analyticAt hn'
  have hL : AnalyticAt ℂ (Lf a t) z := (canon ha t).1.1.analyticAt hn'
  have hi : 0 < (Gf a t z).im := hg.1.2.mapsTo hz'
  have hlog : ∀ u : ℝ, AnalyticAt ℂ (fun v => Complex.log (Gf a t v - u)) z := fun u =>
    (hG.sub analyticAt_const).clog (Or.inr (by simpa using hi.ne'))
  set Φ : ℂ → ℂ := fun v => (b : ℂ) * Complex.I - (cc q : ℂ) *
    (2 * Complex.log (Gf a t v - W) + ∑ i, (rr w i : ℂ) * Complex.log (Gf a t v - VV a w t i) +
      (e : ℂ) * (Complex.log (Gf a t v - a.edge .right t) - Complex.log (Gf a t v - a.edge .left t))) -
    (chi q : ℂ) * Lf a t v with hΦ
  have hΦa : AnalyticAt ℂ Φ z := by
    refine (analyticAt_const.sub (analyticAt_const.mul (((analyticAt_const.mul (hlog _)).add ?_).add
      (analyticAt_const.mul ((hlog _).sub (hlog _)))))).sub (analyticAt_const.mul hL)
    exact Finset.analyticAt_fun_sum _ fun i _ => analyticAt_const.mul (hlog _)
  refine (InnerProductSpace.harmonicAt_congr_nhds ?_).2 hΦa.harmonicAt_im
  filter_upwards [hn] with v hv
  rw [forceMean_eq ha q w b W e hv, hΦ]
  unfold Nz NN
  simp only [Complex.sub_im, Complex.add_im, Complex.im_ofReal_mul, Complex.im_sum, Complex.log_im,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, mul_zero,
    zero_mul, add_zero, zero_add]
  norm_num

/-- The mass of the unit bump. -/
abbrev mass : ℝ := GFF.bumpMass

/-- The unit bump test at `z`. -/
def tst (z : ℂ) (h : closedBall z 1 ⊆ (hWin : Set ℂ)) : HTest := GFF.bumpTest z one_pos h

theorem tst_survives {z : ℂ} (h : closedBall z 1 ⊆ (hWin : Set ℂ)) (hz : closedBall z 1 ⊆ a.exterior t) :
    a.survives (tst z h) t := (GFF.tsupport_bumpFun_subset one_pos).trans hz

theorem integral_mean (ha : a.valid) (q : ℝ) (w : Word) (b W e : ℝ) {z : ℂ}
    (h : closedBall z 1 ⊆ (hWin : Set ℂ)) (hz : closedBall z 1 ⊆ a.exterior t) :
    ∫ y, a.forceMean q w b t W e y * tst z h y = Nz a q w b t W e z * mass := by
  have := GFF.integral_mul_bumpFun_of_harmonic (isOpen_ext ha t) (harmonic_mean ha q w b W e)
    one_pos hz
  rw [one_pow, one_mul, forceMean_eq ha q w b W e (hz (mem_closedBall_self zero_le_one))] at this
  exact this

theorem harmonic_green {V : Set ℂ} (hV : IsOpen V) {m : ℂ → ℂ} (hm : DifferentiableOn ℂ m V)
    (hi : InjOn m V) (hmH : MapsTo m V QH) {y : ℂ} (hy : y ∈ V) :
    InnerProductSpace.HarmonicOnNhd (fun x => greenH (m x) (m y)) (V \ {y}) := by
  intro x hx
  have hma : AnalyticAt ℂ m x := hm.analyticAt (hV.mem_nhds hx.1)
  have h1 : 0 < (m x).im := hmH hx.1
  have h2 : 0 < (m y).im := hmH hy
  refine InnerProductSpace.HarmonicAt.sub ?_ ?_
  · refine (hma.sub analyticAt_const).harmonicAt_log_norm fun h0 => ?_
    have := congrArg Complex.im h0
    simp at this
    linarith
  · refine (hma.sub analyticAt_const).harmonicAt_log_norm fun h0 => hx.2 ?_
    exact hi hx.1 hy (sub_eq_zero.1 h0)

theorem greenH_comm (x y : ℂ) : greenH x y = greenH y x := by
  unfold QuantumZipper.greenH
  rw [norm_sub_rev x y]
  congr 2
  rw [← Complex.norm_conj, map_sub, Complex.conj_conj, norm_sub_rev]

/-- **The Green covariance of two disjoint unit bumps** is a point value. -/
theorem green_bumps (ha : a.valid) {z v : ℂ} (hz : closedBall z 1 ⊆ a.exterior t)
    (hv : closedBall v 1 ⊆ a.exterior t) (hd : Disjoint (closedBall z 1) (closedBall v 1)) :
    greenCov (a.exterior t) (GFF.bumpFun z 1) (GFF.bumpFun v 1) =
      greenH (Gf a t z) (Gf a t v) * mass ^ 2 := by
  have hop := isOpen_ext ha t
  let V : TopologicalSpace.Opens ℂ := ⟨a.exterior t, hop⟩
  have hVH : (V : Set ℂ) ⊆ QH := ext_sub ha t
  have hg := mapOut ha t
  have hbij : SupercriticalConformalCovariance.IsConformalBijection (Gf a t) (V : Set ℂ) QH := by
    change SupercriticalConformalCovariance.IsConformalBijection (Gf a t) (a.exterior t) QH
    rw [ext_eq ha]; exact hg.1
  have hm : QuantumZipper.K3.IsConformalOnto (Gf a t) V QH :=
    (isConformalBijection_iff_isConformalOnto hop).1 hbij
  let φ : LQGMetric.TestOn V := GFF.bumpTest z one_pos hz
  let ψ : LQGMetric.TestOn V := GFF.bumpTest v one_pos hv
  have g := LQGMetric.zeroGFFTestCov_eq_green (V := V) hVH hm φ ψ
  change greenCov (a.exterior t) (GFF.bumpFun z 1) (GFF.bumpFun v 1) = _ at g
  rw [g]
  -- integrability
  obtain ⟨M1, R1, b1⟩ := LQGMetric.bddDens_test φ.continuous φ.hasCompactSupport
  obtain ⟨M2, R2, b2⟩ := LQGMetric.bddDens_test ψ.continuous ψ.hasCompactSupport
  have hf0 : ∀ x ∉ (V : Set ℂ), φ x = 0 := fun x hx => φ.zero_on_compl hx
  have hg0 : ∀ x ∉ (V : Set ℂ), ψ x = 0 := fun x hx => ψ.zero_on_compl hx
  have hφ0 : ∀ x, 0 ≤ φ x := GFF.bumpFun_nonneg z 1
  have hψ0 : ∀ x, 0 ≤ ψ x := GFF.bumpFun_nonneg v 1
  have hi := LQGMetric.integrable_greenDensProd hm φ.continuous ψ.continuous hf0 hg0
    (LQGMetric.kerInt_ne_top hm hVH b1 b2)
  have hint : Integrable (fun p : ℂ × ℂ => φ p.1 * ψ p.2 * greenH (Gf a t p.1) (Gf a t p.2))
      ((volume : Measure ℂ).prod volume) := by
    refine hi.congr (Filter.Eventually.of_forall fun p => ?_)
    simp only [LQGMetric.greenDensProd]
    by_cases h1 : p.1 ∈ (V : Set ℂ)
    · by_cases h2 : p.2 ∈ (V : Set ℂ)
      · rw [QuantumZipper.K3.confMod_eqOn h1, QuantumZipper.K3.confMod_eqOn h2,
          max_eq_left (hφ0 _), max_eq_left (hψ0 _)]
      · simp [hg0 _ h2]
    · simp [hf0 _ h1]
  rw [integral_prod _ hint]
  have hsupp : ∀ (c x : ℂ), GFF.bumpFun c 1 x ≠ 0 → x ∈ closedBall c 1 := fun c x hx => by
    by_contra h
    rw [mem_closedBall, not_le] at h
    exact hx (GFF.bumpFun_eq_zero one_pos h.le)
  have hmv : ∀ (c x : ℂ), closedBall c 1 ⊆ a.exterior t → x ∈ a.exterior t → x ∉ closedBall c 1 →
      ∫ y, greenH (Gf a t y) (Gf a t x) * GFF.bumpFun c 1 y = greenH (Gf a t c) (Gf a t x) * mass := by
    intro c x hc hx hxc
    have := GFF.integral_mul_bumpFun_of_harmonic (V := a.exterior t \ {x})
      (hop.sdiff isClosed_singleton) (harmonic_green hop hbij.1 hbij.2.injOn hbij.2.mapsTo hx)
      (x := c) one_pos (fun y hy => ⟨hc hy, fun h => hxc (by rw [← mem_singleton_iff.1 h]; exact hy)⟩)
    rwa [one_pow, one_mul] at this
  have hinner : ∀ x, ∫ y, φ x * ψ y * greenH (Gf a t x) (Gf a t y) =
      mass * (greenH (Gf a t x) (Gf a t v) * GFF.bumpFun z 1 x) := by
    intro x
    change ∫ y, GFF.bumpFun z 1 x * GFF.bumpFun v 1 y * greenH (Gf a t x) (Gf a t y) = _
    by_cases hx : GFF.bumpFun z 1 x = 0
    · simp [hx]
    have hxz := hsupp z x hx
    have := hmv v x hv (hz hxz) (disjoint_left.1 hd hxz)
    rw [greenH_comm (Gf a t v)] at this
    calc _ = GFF.bumpFun z 1 x * ∫ y, greenH (Gf a t y) (Gf a t x) * GFF.bumpFun v 1 y := by
          rw [← integral_const_mul]
          exact integral_congr_ae (Eventually.of_forall fun y => by
            simp only [greenH_comm (Gf a t y)]; ring)
      _ = _ := by rw [this]; ring
  simp_rw [hinner]
  rw [integral_const_mul, hmv z v hz (hv (mem_closedBall_self zero_le_one))
    (disjoint_right.1 hd (mem_closedBall_self zero_le_one))]
  ring

end IGBlueprint.Lib.N29_4Fin
