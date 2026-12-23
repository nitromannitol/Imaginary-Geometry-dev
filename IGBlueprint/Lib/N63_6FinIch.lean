import IGBlueprint.Lib.N63_6FinDefs
import IGBlueprint.Lib.N43_4FinPrC
import IGBlueprint.Lib.N36_2FinReaCht
import IGBlueprint.Lib.N62_4ChartCompose
import IGBlueprint.Lib.N62_4ChartLaunch

/-!
# Node 63.6: charts around an interior seed

A sample `o = (s, X)` gives the real symmetric chart `cf o v = s + primCode X v`. For a point `u` of the upper half of the unit disk
`cq o u` is this chart after the affine map which takes `I` to `u`; its window is `dw u`. `ae_code`: for a fixed chart with
`cq o u I = z`, almost surely the ray from `z` up to its exit from the image of a window `W` is the image of the code from `I` in the
field of the chart.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N63_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N43_1Fin (codeO Conf imW Pair ratW ratW_basis RatIx Reads version_of pullW)
open IGBlueprint.Lib.N43_2Fin (frozen28_3)
open IGBlueprint.Lib.N62_4ChartLaw IGBlueprint.Lib.N62_4

/-- A shift and a sequence of coefficients. -/
abbrev Smp := ℝ × (ℕ → ℝ)

/-- The affine map which takes `I` to `u`. -/
def af (u v : ℂ) : ℂ := (u.re : ℂ) + (u.im : ℂ) * v
/-- The real symmetric chart of a sample. -/
def cf (o : Smp) (v : ℂ) : ℂ := (o.1 : ℂ) + primCode o.2 v
/-- The chart with `I` over `u`. -/
def cq (o : Smp) (u v : ℂ) : ℂ := cf o (af u v)
/-- The argument of its derivative. -/
def ca (o : Smp) (u v : ℂ) : ℝ := (logCode o.2 (af u v)).im

theorem af_I (u : ℂ) : af u Complex.I = u := Complex.ext (by simp [af]) (by simp [af])
theorem af_im (u v : ℂ) : (af u v).im = u.im * v.im := by simp [af]
theorem af_cont (u : ℂ) : Continuous (af u) := by unfold af; fun_prop

theorem dw_open (u : ℂ) : IsOpen {v : ℂ | 0 < v.im ∧ ‖af u v‖ < 1} :=
  (isOpen_lt continuous_const Complex.continuous_im).inter (isOpen_lt (af_cont u).norm continuous_const)

/-- The window of the chart. -/
def dw (u : ℂ) : Window := ⟨{v : ℂ | 0 < v.im ∧ ‖af u v‖ < 1}, dw_open u⟩

theorem mem_dw {u v : ℂ} : v ∈ points (dw u) ↔ 0 < v.im ∧ ‖af u v‖ < 1 := Iff.rfl

theorem dw_le (u : ℂ) : dw u ≤ hWin := fun _ hv => hv.1

theorem dw_convex (u : ℂ) : Convex ℝ (points (dw u)) := by
  have h1 : Convex ℝ {v : ℂ | 0 < v.im} := convex_halfSpace_im_gt 0
  have h2 : Convex ℝ {v : ℂ | ‖af u v‖ < 1} := by
    have h3 : {v : ℂ | ‖af u v‖ < 1} = (fun v => (u.im : ℂ) * v) ⁻¹' ball (-(u.re : ℂ)) 1 := by
      ext v
      simp only [mem_ofPred_eq, mem_preimage, mem_ball, dist_eq_norm, sub_neg_eq_add, af, add_comm]
    rw [h3]
    exact (convex_ball _ _).is_linear_preimage
      (f := fun v : ℂ => (u.im : ℂ) * v) ⟨fun x y => mul_add _ _ _, fun c x => by
        simp only [Complex.real_smul]; ring⟩
  exact h1.inter h2

section Geo

variable {o : Smp} {u : ℂ}

theorem cf_hol (ho : o.2 ∈ ChartCodeGood) : DifferentiableOn ℂ (cf o) (ball 0 1) :=
  (chart_code_geometry ho).2.1.const_add _

theorem cf_inj (ho : o.2 ∈ ChartCodeGood) : InjOn (cf o) (ball 0 1) := fun _ hx _ hy h =>
  (chart_code_geometry ho).2.2.1 hx hy (add_left_cancel h)

theorem cf_up (ho : o.2 ∈ ChartCodeGood) {v : ℂ} (h0 : 0 < v.im) (h1 : ‖v‖ < 1) : cf o v ∈ H := by
  have h2 : 0 < (primCode o.2 v).im := chart_code_upper ho ⟨h0, mem_ball_zero_iff.2 h1⟩
  show 0 < (cf o v).im
  simpa [cf] using h2

theorem af_ball {v : ℂ} (hv : v ∈ points (dw u)) : af u v ∈ ball (0:ℂ) 1 := mem_ball_zero_iff.2 hv.2

theorem cq_up (ho : o.2 ∈ ChartCodeGood) (hu : 0 < u.im) {v : ℂ} (hv : v ∈ points (dw u)) : cq o u v ∈ H :=
  cf_up ho (by rw [af_im]; exact mul_pos hu hv.1) hv.2

theorem af_diff (u : ℂ) : Differentiable ℂ (af u) := by unfold af; fun_prop

theorem af_inj (hu : 0 < u.im) : Function.Injective (af u) := fun _ _ h =>
  mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hu.ne') (add_left_cancel h)

theorem cq_hol (ho : o.2 ∈ ChartCodeGood) : DifferentiableOn ℂ (cq o u) (points (dw u)) :=
  (cf_hol ho).comp (af_diff u).differentiableOn fun _ hv => af_ball hv

theorem cq_inj (ho : o.2 ∈ ChartCodeGood) (hu : 0 < u.im) : InjOn (cq o u) (points (dw u)) := fun _ hx _ hy h =>
  af_inj hu (cf_inj ho (af_ball hx) (af_ball hy) h)

theorem ca_cont (ho : o.2 ∈ ChartCodeGood) : ContinuousOn (ca o u) (points (dw u)) :=
  Complex.continuous_im.comp_continuousOn
    ((chart_code_geometry ho).2.2.2.1.continuousOn.comp (af_cont u).continuousOn fun _ hv => af_ball hv)

theorem cq_arg (ho : o.2 ∈ ChartCodeGood) (hu : 0 < u.im) {v : ℂ} (hv : v ∈ points (dw u)) :
    ArgOf (ca o u v) (deriv (cq o u) v) := by
  have h1 := (hasDerivAt_primCode ho.1 (af_ball hv)).const_add (o.1 : ℂ)
  have h2 : HasDerivAt (af u) (u.im : ℂ) v := by
    have h := ((hasDerivAt_id v).const_mul (u.im : ℂ)).const_add (u.re : ℂ)
    rw [mul_one] at h; exact h
  have h3 : deriv (cq o u) v = Complex.exp (logCode o.2 (af u v)) * u.im := (h1.comp v h2).deriv
  rw [h3]
  obtain ⟨h4, h5⟩ := N27_1Fin.argOf_im (L := logCode o.2 (af u v)) rfl
  have h6 : (u.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hu.ne'
  refine ⟨mul_ne_zero h4 h6, ?_⟩
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hu.le, Complex.ofReal_mul]
  conv_lhs => rw [h5]
  unfold ca; ring

theorem dw_I (h1 : ‖u‖ < 1) : Complex.I ∈ points (dw u) := ⟨by simp, by rw [af_I]; exact h1⟩

/-- The chart and its inverse. -/
theorem cq_conf (ho : o.2 ∈ ChartCodeGood) (hu : 0 < u.im) (h1 : ‖u‖ < 1) :
    points (imW (cq o u) (dw u)) = cq o u '' points (dw u) ∧
      Conf (imW (cq o u) (dw u)) (dw u) (Function.invFunOn (cq o u) (points (dw u))) (cq o u)
        (fun w => -ca o u (Function.invFunOn (cq o u) (points (dw u)) w)) := by
  have hne : points (dw u) ≠ univ := fun h => by
    have : (0:ℂ) ∈ points (dw u) := h ▸ mem_univ _
    exact absurd this.1 (by simp)
  obtain ⟨e, C⟩ := N43_1Fin.conf_of (W := dw u) (f := cq o u) (a := ca o u)
    (N43_1Fin.sc_convex (dw_convex u) ⟨_, dw_I h1⟩ hne) (cq_hol ho) (cq_inj ho hu) (ca_cont ho) fun v hv => cq_arg ho hu hv
  refine ⟨e, C.sc2, C.sc1, C.gd, ⟨C.gmaps, C.gi, fun v hv => ⟨cq o u v, C.bij.mapsTo hv, C.inv.1 hv⟩⟩, C.inv.symm, ?_, fun w hw => C.garg hw⟩
  exact (C.acont.comp C.gd.continuousOn C.gmaps).neg

end Geo

/-- The field of the chart in a window. -/
def fq (k : ℝ) (o : Smp) (u : ℂ) (O : Window) (h : HField) : Fld O := pullAdd O (cq o u) (fun v => -chi k * ca o u v) h

/-- The code from `I` in the field of the chart. -/
def cde (k c : ℝ) (o : Smp) (u : ℂ) (w : Window × Window) (h : HField) : Curve :=
  codeO (.flow k 0 0) Complex.I c w.1 w.2 (fq k o u w.2 h)

/-- **The ray read in a fixed chart.** -/
theorem ae_code {k θ : ℝ} {b : Steps} {z u : ℂ} {o : Smp} (hk : flowing k) (hb : b.valid) (ho : o.2 ∈ ChartCodeGood)
    (hu : 0 < u.im) (h1 : ‖u‖ < 1) (hz : cq o u Complex.I = z) :
    ∀ᵐ h ∂b.law, ∀ i : RatIx (points hWin), Complex.I ∈ points (ratW _ i).1 → closure (points (ratW _ i).2) ⊆ points (dw u) →
      let c := cde k (θ * (Seed.flow k 0 0).σ) o u (ratW _ i) h
      c.trace ⊆ pt '' closure (points (ratW _ i).2) ∧
        Reads hWin z (halfRay k θ b z h) (imW (cq o u) (ratW _ i).1) (c.map (atInfinity (cq o u))) := by
  obtain ⟨e, C⟩ := cq_conf (o := o) ho hu h1
  set D := imW (cq o u) (dw u)
  set F := Function.invFunOn (cq o u) (points (dw u))
  have hI := dw_I h1
  have hDX : D ≤ hWin := fun w hw => by
    have hw' : w ∈ points D := hw
    rw [e] at hw'
    obtain ⟨v, hv, rfl⟩ := hw'
    exact cq_up ho hu hv
  obtain ⟨hHG, hHt, hHc, -⟩ := N43_1Fin.half_greenian
  have hB := ratW_basis (points hWin)
  have hHm : Harmonic (points hWin) b.mean := (N25_6Fin.mean_spec hb).1
  have hzH : z ∈ H := hz ▸ cq_up ho hu hI
  have f1 := N43_1Fin.ae_chart hk (version_of frozen28_3 hk) C hHG hHt hHc hDX hHm θ hB (dw_le u) (q := fun _ => Complex.I)
    (e := fun _ => 0)
  have f2 := N43_4Fin.ae_reads (θ := θ) hk hb hzH (w := pullW (cq o u) (ratW (points hWin)) (points (dw u)))
    fun i => ((C.pull_basis hB (dw_le u)).pair i).mono (((C.pull_basis hB (dw_le u)).pair i).sub.trans hDX)
  have f1' : ∀ᵐ g ∂b.law, _ := f1
  filter_upwards [f1', f2] with g g1 g2 i hi1 hi2
  have g3 := g1 (dw u) (pullAdd (dw u) (cq o u) (fun v => -chi k * ca o u v) g) le_rfl fun O _ hO => by
    have hO' : points O ⊆ points D := subset_closure.trans hO
    have h2 := N27_3Fin.pull_back (U := hWin) (V := dw u) (W := O) (f := cq o u) (fi := F) (g := fun v => -chi k * ca o u v)
      (fun w hw => hDX (hO' hw)) (cq_hol ho) (cq_inj ho hu) (fun v hv => cq_up ho hu hv) (continuousOn_const.mul (ca_cont ho))
      (C.fd.mono hO') (C.bij.mapsTo.mono_left hO') (fun w hw => C.inv.1 (hO' hw)) g
    rw [← h2]
    congr 1
    funext w; ring
  have s2 : points (ratW (points hWin) i).2 ⊆ points (dw u) := subset_closure.trans hi2
  have hP := hB.pair i
  have s1 : points (ratW (points hWin) i).1 ⊆ points (dw u) := (subset_closure.trans hP.ins.2).trans s2
  have g4 := g3.eq 0 ⟨i, hi2⟩ hi1
  have g5 := g3.tr 0 ⟨i, hi2⟩ hi1
  have e3 : restrictField (ratW (points hWin) i).2 (pullAdd (dw u) (cq o u) (fun v => -chi k * ca o u v) g) =
      fq k o u (ratW (points hWin) i).2 g := by
    have hO : (ratW (points hWin) i).2 ≤ dw u := s2
    rw [← N27_3Fin.pullAdd_self hO]
    have q4 := N4_6FieldCompose.pullAdd_comp (U := hWin) (V := dw u) (W := (ratW (points hWin) i).2) (f := cq o u)
      (g := fun v => v) (a := fun v => -chi k * ca o u v) (b := fun _ => 0) (cq_hol ho) (cq_inj ho hu)
      (fun v hv => cq_up ho hu hv) (continuousOn_const.mul (ca_cont ho)) differentiableOn_id (injOn_id _)
      (fun v hv => hO hv) continuousOn_const g
    exact q4.trans (N14_1.pullAdd_congrOn (fun v _ => rfl) (fun v _ => add_zero _) g)
  rw [e3] at g4
  have hmem : z ∈ points (pullW (cq o u) (ratW (points hWin)) (points (dw u)) ⟨i, hi2⟩).1 := by
    show z ∈ points (imW (cq o u) _)
    rw [C.homeo.symm.points_imW s1]; exact ⟨_, hi1, hz⟩
  have g6 := g2 ⟨i, hi2⟩ hmem
  have hPi := (C.pull_basis hB (dw_le u)).pair ⟨i, hi2⟩
  have g7 := C.map_back hPi.cpt hPi.sub g5
  have e2 : closure (points (pullW (cq o u) (ratW (points hWin)) (points (dw u)) ⟨i, hi2⟩).2) =
      cq o u '' closure (points (ratW (points hWin) i).2) := by
    show closure (points (imW (cq o u) (ratW (points hWin) i).2)) = _
    rw [C.homeo.symm.points_imW s2, C.homeo.symm.closure_image hP.cpt hi2]
  subst hz
  refine ⟨?_, ?_⟩
  · show (codeO _ _ _ _ _ _).trace ⊆ _
    rw [← g4]
    refine (N43_1Fin.trace_map_sub hPi.cpt (C.fd.continuousOn.mono hPi.sub) g5).trans (image_mono ?_)
    rw [e2]
    rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    rw [C.inv.2 (hi2 hv)]; exact hv
  · show Reads hWin _ _ _ ((codeO _ _ _ _ _ _).map _)
    rw [← g4, g7]
    exact g6

end IGBlueprint.Lib.N63_6Fin
