import IGBlueprint.S34InwardData
import IGBlueprint.Lib.RadialLog
import IGBlueprint.Lib.RadGen
import IGBlueprint.Lib.N4_6FieldCompose
import IGBlueprint.Lib.N4_6PullCongr
import IGBlueprint.Lib.PlaneFieldChartCore
import IGBlueprint.Lib.N24_3DiskChart
import IGBlueprint.Lib.N21_2Anchor
import IGBlueprint.Lib.N34_2_Compose
import IGBlueprint.Lib.RadSewC

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N34_2
variable {p : Seed} {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y]

/-- A nonvanishing holomorphic function on the disk has a logarithm with a prescribed value at
the origin, and `logAt` picks it. -/
theorem logAt_disk_spec {q : ℂ → ℂ} (hq : DifferentiableOn ℂ q D) (h0 : ∀ z ∈ D, q z ≠ 0)
    (v : ℂ) (hv : Complex.exp v = q 0) :
    DifferentiableOn ℂ (logAt D q 0 v) D ∧ logAt D q 0 v 0 = v ∧
      ∀ z ∈ D, Complex.exp (logAt D q 0 v z) = q z := by
  have hDo : IsOpen D := Metric.isOpen_ball
  have h0D : (0 : ℂ) ∈ D := Metric.mem_ball_self one_pos
  obtain ⟨f, hfc, hfe⟩ := Complex.exists_continuousOn_eqOn_exp_comp IGBlueprint.Lib.isSimplyConnected_D
    hDo hq.continuousOn (by
      rintro ⟨z, hz, h⟩
      exact h0 z hz h)
  have hfe' : ∀ z ∈ D, Complex.exp (f z) = q z := fun z hz => hfe hz
  have hfd : DifferentiableOn ℂ f D := fun z hz =>
    (IGBlueprint.Lib.differentiableAt_of_exp_eq hDo hq hfc hfe' hz).differentiableWithinAt
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 ((hfe' 0 h0D).trans hv.symm)
  exact Classical.epsilon_spec
    (p := fun g : ℂ → ℂ => DifferentiableOn ℂ g D ∧ g 0 = v ∧ ∀ x ∈ D, Complex.exp (g x) = q x)
    ⟨fun z => f z - n * (2 * π * Complex.I), hfd.sub_const _, by
      show f 0 - n * (2 * π * Complex.I) = v
      rw [hn]; ring, fun z hz => by
      rw [Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I, div_one, hfe' z hz]⟩

/-- The logarithms of the ratio and of the derivative of a normalized univalent map. -/
structure DiskLogs (f : ℂ → ℂ) (v : ℝ) : Prop where
  ratio_diff : DifferentiableOn ℂ (logRatio D f v) D
  ratio_zero : logRatio D f v 0 = v
  ratio_exp : ∀ z ∈ D, Complex.exp (logRatio D f v z) = if z = 0 then deriv f 0 else f z / z
  deriv_diff : DifferentiableOn ℂ (logDeriv D f v) D
  deriv_zero : logDeriv D f v 0 = v
  deriv_exp : ∀ z ∈ D, Complex.exp (logDeriv D f v z) = deriv f z

theorem diskLogs {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f D) (hi : InjOn f D) (h0 : f 0 = 0)
    {v : ℝ} (hv : deriv f 0 = (Real.exp v : ℂ)) : DiskLogs f v := by
  have hDo : IsOpen D := Metric.isOpen_ball
  have h0D : (0 : ℂ) ∈ D := Metric.mem_ball_self one_pos
  have hd0 : ∀ z ∈ D, deriv f z ≠ 0 := fun z hz =>
    QuantumZipper.CA.Koebe.deriv_ne_zero_of_injOn hDo hd hi hz
  have hexp0 : Complex.exp (v : ℂ) = deriv f 0 := by rw [hv, Complex.ofReal_exp]
  set q : ℂ → ℂ := fun z => if z = 0 then deriv f 0 else f z / z with hq
  have hqs : q = dslope f 0 := by
    funext z
    by_cases hz : z = 0
    · subst hz; simp [hq]
    · rw [dslope_of_ne _ hz]
      simp [hq, hz, slope_def_field, h0]
  have hqd : DifferentiableOn ℂ q D := by
    rw [hqs]
    exact (Complex.differentiableOn_dslope (hDo.mem_nhds h0D)).2 hd
  have hq0 : ∀ z ∈ D, q z ≠ 0 := by
    intro z hz
    by_cases hz0 : z = 0
    · simp only [hq, hz0, if_true]; exact hd0 0 h0D
    · have hfz : f z ≠ 0 := fun h => hz0 (hi hz h0D (h.trans h0.symm))
      simp only [hq, if_neg hz0]
      exact div_ne_zero hfz hz0
  have hr := logAt_disk_spec hqd hq0 (v : ℂ) (by simpa [hq] using hexp0)
  have hr' := logAt_disk_spec (hd.deriv hDo) hd0 (v : ℂ) hexp0
  exact ⟨hr.1, hr.2.1, hr.2.2, hr'.1, hr'.2.1, hr'.2.2⟩

/-- Cocycle of both logarithms under composition. -/
theorem diskLogs_comp {F R G : ℂ → ℂ} {a b c : ℝ} (hF : DiskLogs F a) (hR : DiskLogs R b)
    (hG : DiskLogs G c) (hFd : DifferentiableOn ℂ F D) (hRd : DifferentiableOn ℂ R D)
    (hRi : InjOn R D) (hRm : MapsTo R D D) (hR0 : R 0 = 0) (he : EqOn G (F ∘ R) D)
    (habc : a + b = c) :
    ∀ z ∈ D, logRatio D F a (R z) + logRatio D R b z = logRatio D G c z ∧
      logDeriv D F a (R z) + logDeriv D R b z = logDeriv D G c z := by
  have hDo : IsOpen D := Metric.isOpen_ball
  have h0D : (0 : ℂ) ∈ D := Metric.mem_ball_self one_pos
  have hder : ∀ z ∈ D, deriv G z = deriv F (R z) * deriv R z := by
    intro z hz
    have h1 : G =ᶠ[𝓝 z] F ∘ R := Filter.mem_of_superset (hDo.mem_nhds hz) fun u hu => he hu
    rw [h1.deriv_eq]
    exact deriv_comp z (hFd.differentiableAt (hDo.mem_nhds (hRm hz)))
      (hRd.differentiableAt (hDo.mem_nhds hz))
  have h1 := IGBlueprint.Lib.eq_of_exp_eq_on_D
    (g₁ := fun z => logRatio D F a (R z) + logRatio D R b z) (g₂ := logRatio D G c)
    ((hF.ratio_diff.continuousOn.comp hRd.continuousOn hRm).add hR.ratio_diff.continuousOn)
    hG.ratio_diff.continuousOn (fun z hz => by
      rw [Complex.exp_add, hF.ratio_exp _ (hRm hz), hR.ratio_exp z hz, hG.ratio_exp z hz]
      by_cases hz0 : z = 0
      · subst hz0
        simp only [hR0, if_true]
        rw [hder 0 h0D, hR0]
      · have hRz : R z ≠ 0 := fun h => hz0 (hRi hz h0D (h.trans hR0.symm))
        rw [if_neg hz0, if_neg hz0, if_neg hRz, he hz, Function.comp_apply]
        field_simp) (by
      rw [hR0, hF.ratio_zero, hR.ratio_zero, hG.ratio_zero]; exact_mod_cast habc)
  have h2 := IGBlueprint.Lib.eq_of_exp_eq_on_D
    (g₁ := fun z => logDeriv D F a (R z) + logDeriv D R b z) (g₂ := logDeriv D G c)
    ((hF.deriv_diff.continuousOn.comp hRd.continuousOn hRm).add hR.deriv_diff.continuousOn)
    hG.deriv_diff.continuousOn (fun z hz => by
      rw [Complex.exp_add, hF.deriv_exp _ (hRm hz), hR.deriv_exp z hz, hG.deriv_exp z hz,
        hder z hz]) (by
      rw [hR0, hF.deriv_zero, hR.deriv_zero, hG.deriv_zero]; exact_mod_cast habc)
  exact fun z hz => ⟨h1 z hz, h2 z hz⟩

/-- The normalized chart of a chain at level `s`. -/
theorem chain_chart (e : Inward) (he : e.chain) (s : ℝ) :
    DifferentiableOn ℂ (localCoord (e.f s)) D ∧ InjOn (localCoord (e.f s)) D ∧
      localCoord (e.f s) 0 = 0 ∧ deriv (localCoord (e.f s)) 0 = (Real.exp (-s) : ℂ) := by
  obtain ⟨hu, h0, hd0⟩ := he.2.2.2.1 s
  obtain ⟨hd, hbij⟩ := IGBlueprint.Lib.N24_3.disk_uniformization_local hu
  refine ⟨hd, hbij.injOn, ?_, hd0⟩
  show value (e.f s (pt 0)) = 0
  rw [h0]
  rfl

theorem Rechart (P : Measure Ω) (d : InwardSurvey p Ω Y) (hd : d.valid P) (j : ℕ) (i : ℕ) :
    ∀ᵐ x ∂d.law P i, x ∈ d.active j → d.s j x < d.s i x →
      let t := (d.s i x - d.s j x).toNNReal
      d.chart i x = shift ((d.tail j x).rechart p.a p.σ p.b t (d.chart j x))
        (-((d.turn i x - d.turn j x : ℤ) : ℝ)*p.r) := by
  have hchain : ∀ᵐ x ∂d.law P i, (d.e x).chain :=
    ae_restrict_of_ae (hd.2.1.mono fun x hx => hx.1)
  have hpin := (hd.2.2 i).2.2.2.2.2.2.2
  filter_upwards [hchain, hpin] with x hx hp hj hlt
  intro t
  have hDo : IsOpen D := Metric.isOpen_ball
  have h0D : (0 : ℂ) ∈ D := Metric.mem_ball_self one_pos
  have hdW : points dWin = D := by
    show interior D = D
    exact hDo.interior_eq
  have hst : d.s j x + (t : ℝ) = d.s i x := by
    show d.s j x + ((d.s i x - d.s j x).toNNReal : ℝ) = d.s i x
    rw [Real.coe_toNNReal _ (sub_nonneg.2 hlt.le)]; ring
  set e := d.e x with he
  set s := d.s j x with hs
  set r := d.tail j x with hr
  set F := localCoord (e.f s) with hF
  set G := localCoord (e.f (d.s i x)) with hG
  set R := r.inv t with hR
  have hcomp : EqOn G (F ∘ R) D := by
    have h := (Compose e hx s t (d.turn j x)).1
    rw [hst] at h
    exact h
  have hw : Continuous e.w := continuousOn_univ.1 hx.2.1.1
  have hW : ContinuousOn (fun u : ℝ => r.W u.toNNReal) (Icc 0 (t : ℝ)) := by
    have h : Continuous (fun u : ℝ => e.w (s + (u.toNNReal : ℝ)) + (d.turn j x : ℝ)*fullTurn) :=
      (hw.comp (continuous_const.add
        (NNReal.continuous_coe.comp continuous_real_toNNReal))).add continuous_const
    exact h.continuousOn
  have hRd : DifferentiableOn ℂ R D := IGBlueprint.Lib.radialInv_differentiableOn hW
  have hRb : BijOn R D (radialDomain r.W t) := IGBlueprint.Lib.RadGen.bijOn_radialInv hW
  have hRm : MapsTo R D D := fun z hz =>
    IGBlueprint.Lib.RadSew.radialDomain_subset_D (hRb.mapsTo hz)
  have hR0 : R 0 = 0 := IGBlueprint.Lib.radialInv_zero hW
  have hRder : deriv R 0 = (Real.exp (-(t : ℝ)) : ℂ) :=
    (IGBlueprint.Lib.radialInv_hasDerivAt_zero hW).deriv.trans
      (by rw [Complex.ofReal_exp, Complex.ofReal_neg])
  obtain ⟨hFd, hFi, hF0, hF1⟩ := chain_chart e hx s
  obtain ⟨hGd, hGi, hG0, hG1⟩ := chain_chart e hx (d.s i x)
  have lF : DiskLogs F (-s) := diskLogs hFd hFi hF0 hF1
  have lG : DiskLogs G (-d.s i x) := diskLogs hGd hGi hG0 hG1
  have lR : DiskLogs R (-(t : ℝ)) := diskLogs hRd hRb.injOn hR0 hRder
  have hc := diskLogs_comp lF lR lG hFd hRd hRb.injOn hRm hR0 hcomp (by rw [← hst]; ring)
  set gF : ℂ → ℝ := fun u => p.a*(logRatio D F (-s) u).im + p.b*(logRatio D F (-s) u).re
    - p.σ*(logDeriv D F (-s) u).im with hgF
  set gG : ℂ → ℝ := fun u => p.a*(logRatio D G (-d.s i x) u).im
    + p.b*(logRatio D G (-d.s i x) u).re - p.σ*(logDeriv D G (-d.s i x) u).im with hgG
  set gR : ℂ → ℝ := fun z => p.a*(logRatio D R (-(t : ℝ)) z).im
    - p.σ*(logDeriv D R (-(t : ℝ)) z).im + p.b*(logRatio D R (-(t : ℝ)) z).re with hgR
  have contg : ∀ {f : ℂ → ℂ} {v : ℝ}, DiskLogs f v → ∀ a b c : ℝ,
      ContinuousOn (fun u => a*(logRatio D f v u).im + b*(logRatio D f v u).re
        - c*(logDeriv D f v u).im) D := by
    intro f v l a b c
    have h1 := l.ratio_diff.continuousOn
    have h2 := l.deriv_diff.continuousOn
    exact ((continuousOn_const.mul (Complex.continuous_im.comp_continuousOn h1)).add
      (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn h1))).sub
      (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn h2))
  have hgFc : ContinuousOn gF D := contg lF _ _ _
  have hgGc : ContinuousOn gG D := contg lG _ _ _
  have hgRc : ContinuousOn gR D := by
    refine (contg lR p.a p.b p.σ).congr fun z _ => ?_
    simp only [hgR]; ring
  have hfield : -(d.field i x)
      = shift (-(d.field j x)) (-((d.turn i x - d.turn j x : ℤ) : ℝ)*p.r) := by
    have hpij : d.pin i x - d.pin j x = d.turn i x - d.turn j x := by
      have h := hp j hj
      omega
    have hr' : ((d.turn i x - d.turn j x : ℤ) : ℝ) = (d.pin i x : ℝ) - (d.pin j x : ℝ) := by
      rw [← hpij]; push_cast; ring
    rw [hr']
    refine DFunLike.ext _ _ fun φ => ?_
    show -(shift (d.h x).rep (d.pin i x*p.r) φ) =
      shift (-(shift (d.h x).rep (d.pin j x*p.r)))
        (-((d.pin i x : ℝ) - (d.pin j x : ℝ))*p.r) φ
    rw [N21_2.shift_apply_window (-(shift (d.h x).rep (d.pin j x*p.r)))]
    show -(shift (d.h x).rep (d.pin i x*p.r) φ) =
      -(shift (d.h x).rep (d.pin j x*p.r) φ) + _
    rw [N21_2.shift_apply_window, N21_2.shift_apply_window]
    ring
  have hFm : MapsTo F (points dWin) (points (⊤ : Window)) := fun _ _ => trivial
  have hGm : MapsTo G (points dWin) (points (⊤ : Window)) := fun _ _ => trivial
  have hchartj : d.chart j x = pullAdd dWin F gF (-(d.field j x)) := rfl
  have hcharti : d.chart i x = pullAdd dWin G gG (-(d.field i x)) := rfl
  have hrech : r.rechart p.a p.σ p.b t (d.chart j x) = pullAdd dWin R gR (d.chart j x) := rfl
  have h1 : pullAdd dWin G gG (-(d.field i x))
      = shift (pullAdd dWin G gG (-(d.field j x)))
          (-((d.turn i x - d.turn j x : ℤ) : ℝ)*p.r) := by
    rw [hfield]
    have h := IGBlueprint.Lib.PlaneTurn.pullAdd_shift (V := dWin) (U := ⊤) (f := G) (g := gG)
      (g' := gG) (hdW.symm ▸ hGd) (hdW.symm ▸ hGi) hGm (hdW.symm ▸ hgGc)
      (-((d.turn i x - d.turn j x : ℤ) : ℝ)*p.r) 0 (fun z _ => by simp) (-(d.field j x))
    rwa [sub_zero] at h
  have h2 : pullAdd dWin R gR (pullAdd dWin F gF (-(d.field j x)))
      = pullAdd dWin G gG (-(d.field j x)) := by
    rw [N4_6FieldCompose.pullAdd_comp (U := ⊤) (V := dWin) (W := dWin) (hdW.symm ▸ hFd)
      (hdW.symm ▸ hFi) hFm (hdW.symm ▸ hgFc) (hdW.symm ▸ hRd) (hdW.symm ▸ hRb.injOn)
      (by rw [hdW]; exact hRm) (hdW.symm ▸ hgRc)]
    refine N4_6FieldRead.pullAdd_congr_on _ (by rw [hdW]; exact hcomp.symm) (fun z hz => ?_)
    rw [hdW] at hz
    obtain ⟨c1, c2⟩ := hc z hz
    simp only [hgF, hgG, hgR, ← c1, ← c2, Complex.add_im, Complex.add_re]
    ring
  rw [hcharti, h1, hrech, hchartj, h2]

end IGBlueprint.Lib.N34_2
