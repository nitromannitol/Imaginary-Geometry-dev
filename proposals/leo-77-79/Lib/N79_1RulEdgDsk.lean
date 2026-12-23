import IGBlueprint.Lib.N79_1RulEdgCht
import IGBlueprint.Lib.N79_1RulGroRng
import IGBlueprint.Lib.N79_1RulLevCor
import IGBlueprint.Lib.N46_3FinRdXTrc
import IGBlueprint.Lib.N27_3_FlatPieces
import IGBlueprint.Lib.N8_4FinSmall

/-!
# Node 79.1, `EdgeStep`: one disk of the held line

On the image of the disk in the ring the ring field is a free field with some harmonic mean `n`, and the mean in the disk is `n ∘ zeta + corr`
(`disk_law`). If the ring field has zero trace at the edges and `n` grows at most like a logarithm, then `n` tends to 0 at every edge point of
the wall (`disk_edge`): zero and `n` are two traces of one field in a half disc, so `n` is odd across the edge.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal

namespace IGBlueprint.Lib.N79_1Rul.Edg

open IGBlueprint IGBlueprint.AnnularCut
open IGBlueprint.Lib.N79_1Rul.Gro
open IGBlueprint.Lib.N46_3Fin.RdX (Tr tr_free tr_of_bank tr_odd)
open SupercriticalConformalCovariance (IsConformalBijection)

variable {p : PairParameters} {I : AnnularCut} {A : Curve} {second : Bool} {D : Chamber} {a m : ℂ → ℝ}

/-- **The ring field on the image of a disk.** -/
theorem disk_law (hI : I.marked) (hD : D ∈ I.disks A second) {κ : Measure (Fld I.window)} (hκ : IsProbabilityMeasure κ)
    (hm : IsMean p I second κ D a m) :
    ∃ (V : Window) (n : ℂ → ℝ), V ≤ ringW I ∧ points V = zeta I D '' H ∧ LQGMetric.ZBAdmissible V ∧ Harmonic (points V) n ∧
      (κ.map (ringField p I)).map (restrictField V) = gffLaw V n ∧ ∀ z ∈ H, n (zeta I D z) = m z - corr p I second D a z := by
  obtain ⟨ha, hmh, hl⟩ := hm
  have hi : InjOn (zeta I D) H := zeta_inj (inj_of_law hκ hmh hl)
  have hzd := zeta_diff hD
  have hHo : IsOpen H := QuantumZipper.isOpen_H
  set V : Window := ⟨zeta I D '' H, SmallGammaGeodesics.CC.isOpen_image_conf hHo hzd hi⟩ with hV
  have hVR : V ≤ ringW I := (zeta_maps hD).image_subset
  have hVb : points V ⊆ ball 0 1 := (zeta_maps hD).image_subset.trans (ringW_sub I)
  have hVa : LQGMetric.ZBAdmissible V := LQGMetric.zbAdmissible_of_isBounded (isBounded_ball.subset hVb)
  have hz : IsConformalBijection (zeta I D) (points hWin) (points V) := ⟨hzd, hi.bijOn_image⟩
  set η : ℂ → ℂ := Function.invFunOn (zeta I D) H with hη
  have hηb : IsConformalBijection η (points V) (points hWin) := InteractingSLE.isConformalBijection_invFunOn hHo hz
  have hr : ∀ y ∈ points V, zeta I D (η y) = y := fun y hy => Function.invFunOn_eq hy
  have hl' : ∀ z ∈ H, η (zeta I D z) = z := fun z hz' => hi.leftInvOn_invFunOn hz'
  have hcc : ContinuousOn (corr p I second D a) H := corr_cont hI hD ha
  have hgη : ContinuousOn (fun y => -corr p I second D a (η y)) (points V) := (hcc.comp hηb.1.continuousOn hηb.2.mapsTo).neg
  have hmc : ContinuousOn m (points hWin) := fun z hz' => (hmh z hz').1.continuousAt.continuousWithinAt
  refine ⟨V, fun y => m (η y) + -corr p I second D a (η y), hVR, rfl, hVa, fun y hy => ?_, ?_, fun z hz' => ?_⟩
  · have h1 : AnalyticAt ℂ η y := hηb.1.analyticAt (V.isOpen.mem_nhds hy)
    exact (N4_1.harmonicAt_comp (hmh _ (hηb.2.mapsTo hy)) h1).add (N4_1.harmonicAt_comp (corr_harm (p := p) hI hD ha _ (hηb.2.mapsTo hy)) h1).neg
  · have hrm : Measurable (restrictField V : Fld (ringW I) → Fld V) := N2_3R.measurable_restrictField hVR
    have h1 : (gffLaw hWin m).map (pullAdd V η fun y => -corr p I second D a (η y)) = gffLaw V fun y => m (η y) + -corr p I second D a (η y) :=
      N9_5Fin.pull_law (LQGMetric.zbAdmissible_of_subset_H subset_rfl) hVa hηb hmc hgη
    have hpm : Measurable (pullAdd V η (fun y => -corr p I second D a (η y)) : HField → Fld V) := N9_5Fin.meas_pull hηb hgη
    rw [← h1, ← hl.2, AEMeasurable.map_map_of_aemeasurable hpm.aemeasurable hl.1, Measure.map_map hrm (ring_meas p hI)]
    congr 1
    funext h
    show restrictField V (ringField p I h) = pullAdd V η _ (readDisk p I second D a h)
    rw [← read_disk hI hD ha hi h]
    exact (read_back hVR hz hηb hr hcc (ringField p I h)).symm
  · show m (η (zeta I D z)) + -corr p I second D a (η (zeta I D z)) = _
    rw [hl' z hz']; ring

/-! ### The wall at an edge -/

/-- The chart of the disk, continued to a finite point of the wall. -/
theorem wall_tendsto (hD : D.marked) {z v : ℂ} (hz : 0 ≤ z.im) (hv : D.chart (pt z) = pt v) :
    ContinuousWithinAt (localCoord D.chart) QuantumZipper.Hbar z ∧ localCoord D.chart z = v := by
  have h0 : localCoord D.chart z = v := by show value (D.chart (pt z)) = v; rw [hv]; rfl
  refine ⟨?_, h0⟩
  have h1 : ContinuousWithinAt (fun w : ℂ => D.chart (pt w)) QuantumZipper.Hbar z :=
    ((chart_cont hD) (pt z) (N8_4Fin.half_pt.2 hz)).comp OnePoint.continuous_coe.continuousWithinAt fun w hw => N8_4Fin.half_pt.2 hw
  have h2 : ContinuousAt value (D.chart (pt z)) := by rw [hv]; exact SphereRiemann.continuousAt_value v
  exact h2.comp_continuousWithinAt (f := fun w : ℂ => D.chart (pt w)) h1

/-- The zero trace of the ring field at the half discs with rational height and radius of the edge `(b,σ)`. -/
def EdgeTrace (p : PairParameters) (I : AnnularCut) (b σ : ℝ) (h : Fld I.window) : Prop :=
  ∀ c r : ℚ, (0 : ℝ) < r → (r : ℝ) < Real.pi → (r : ℝ) < I.modulus →
    Tr r (fun _ => (0 : ℝ) - 0 * 0) (coordField (hCap r) (edgeMap I.modulus b c σ) (fun _ => 0) 0 (ringField p I h))

/-- **The free part of the mean vanishes at the edges.** -/
theorem disk_edge (hI : I.marked) (hD : D ∈ I.disks A second) {κ : Measure (Fld I.window)} (hκ : IsProbabilityMeasure κ)
    (hlog : ∀ (V : Window) (n : ℂ → ℝ), V ≤ ringW I → LQGMetric.ZBAdmissible V → Harmonic (points V) n →
      (κ.map (ringField p I)).map (restrictField V) = gffLaw V n → N26_2.logBound n (points V) (points V)ᶜ)
    {b σ : ℝ} (he : IsEdge I.modulus b σ) (htr : ∀ᵐ h ∂κ, EdgeTrace p I b σ h) (hm : IsMean p I second κ D a m) {x y : ℝ}
    (hx : D.chart (realPt x) = pt ((b : ℂ) + y * Complex.I)) (hn : ∀ᶠ t in 𝓝 x, ∃ s : ℝ, D.chart (realPt t) = pt ((b : ℂ) + s * Complex.I)) :
    Tendsto (localCoord D.chart) (𝓝[H] (x : ℂ)) (𝓝[I.openStrip] ((b : ℂ) + y * Complex.I)) ∧
      Tendsto (fun z => m z - corr p I second D a z) (𝓝[H] (x : ℂ)) (𝓝 0) := by
  have hσ := edge_sq he
  have hM : 0 < I.modulus := hI.2.2.2.1
  set F := localCoord D.chart with hF
  obtain ⟨hFd, hFs⟩ := disk_map hD
  obtain ⟨hFc, hFx⟩ := wall_tendsto hD.2.1 (z := x) (v := (b : ℂ) + y * Complex.I) (by simp) hx
  have hHb : H ⊆ QuantumZipper.Hbar := fun z hz => (show 0 < z.im from hz).le
  have lim : Tendsto F (𝓝[H] (x : ℂ)) (𝓝[I.openStrip] ((b : ℂ) + y * Complex.I)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun z hz => hFs hz⟩
    have h1 := (hFc.mono hHb).tendsto
    rwa [hFx] at h1
  refine ⟨lim, ?_⟩
  -- the chart, turned so that the edge is the real axis
  set g : ℂ → ℂ := fun z => σ * Complex.I * (F z - b) with hg
  have hgim : ∀ z, (g z).im = σ * ((F z).re - b) := fun z => by simp [hg]
  have hgx : g x = ((-(σ * y) : ℝ) : ℂ) := by
    have h1 : F x = (b : ℂ) + y * Complex.I := hFx
    simp only [hg, h1, Complex.ofReal_neg, Complex.ofReal_mul]
    linear_combination (σ * y : ℂ) * Complex.I_mul_I
  obtain ⟨ρ, hρ, hnear⟩ := Metric.eventually_nhds_iff.1 hn
  have hwall : ∀ z ∈ ball (x : ℂ) ρ, z.im = 0 → ∃ s : ℝ, D.chart (pt z) = pt ((b : ℂ) + s * Complex.I) := fun z hz h0 => by
    have e : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [h0])
    obtain ⟨s, hs⟩ := hnear (y := z.re) (by
      have h1 : ‖z - x‖ < ρ := by rwa [← dist_eq_norm]
      rw [Real.dist_eq]
      refine lt_of_le_of_lt ?_ h1
      have := Complex.abs_re_le_norm (z - x)
      simpa using this)
    exact ⟨s, by rw [e]; exact hs⟩
  obtain ⟨ε, hε, hcov⟩ := half_covered (g := g) (x := x) hρ
    (((hFd.mono inter_subset_left).sub_const _).const_mul _)
    (by
      refine continuousOn_const.mul (ContinuousOn.sub (fun z hz => ?_) continuousOn_const)
      rcases (show 0 ≤ z.im from hz.1).eq_or_lt with h | h
      · obtain ⟨s, hs⟩ := hwall z hz.2 h.symm
        exact (wall_tendsto hD.2.1 h.le hs).1.mono inter_subset_left
      · exact (hFd.differentiableAt (QuantumZipper.isOpen_H.mem_nhds h)).continuousAt.continuousWithinAt)
    (fun z hz h0 => by
      obtain ⟨s, hs⟩ := hwall z hz h0
      rw [hgim, hF, (wall_tendsto hD.2.1 h0.ge hs).2]; simp)
    (fun z hz => by rw [hgim]; exact edge_im he (hFs hz.1))
  -- a rational half disc
  obtain ⟨r, hr0, hr1⟩ := exists_rat_btwn (show 0 < min (ε / 2) (min Real.pi I.modulus) from lt_min (by linarith) (lt_min Real.pi_pos hM))
  have hr2 : (r : ℝ) < ε / 2 := hr1.trans_le (min_le_left _ _)
  have hr3 : (r : ℝ) < Real.pi := hr1.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hr4 : (r : ℝ) < I.modulus := hr1.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨c, hc1, hc2⟩ := exists_rat_btwn (show y - r < y + r by linarith)
  have hcy : |(c : ℝ) - y| < r := abs_lt.2 ⟨by linarith, by linarith⟩
  have hσ1 : |σ| = 1 := by rcases he with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> norm_num
  set f := edgeMap I.modulus b c σ with hf
  have hread : ∀ z, f (g z + σ * c) = zeta I D z := fun z => by
    show Complex.exp (flat b c σ (g z + σ * c) - (I.modulus : ℂ)) = Complex.exp (F z - (I.modulus : ℂ))
    congr 2
    have hσ' : (σ : ℂ) * σ = 1 := by exact_mod_cast hσ
    simp only [flat, hg]
    linear_combination (-(F z - b) * Complex.I * Complex.I - c * Complex.I) * hσ' - (F z - b) * Complex.I_mul_I
  obtain ⟨V, n, hVR, hVe, hVa, hnh, hlaw, hnm⟩ := disk_law hI hD hκ hm
  have hch : bankChart (points (ringW I)) r f := edge_chart he hr0 hr3 hr4
  have hmaps : MapsTo f (halfDisk r) (points V) := fun w hw => by
    have h1 : ‖w‖ < r := mem_ball_zero_iff.1 hw.2
    obtain ⟨z, hz, h2⟩ := hcov (w - σ * c) (by simpa using (show 0 < w.im from hw.1)) (by
      have e : w - σ * c - g x = w - ((σ * (c - y) : ℝ) : ℂ) := by rw [hgx]; push_cast; ring
      rw [e]
      refine (norm_sub_le _ _).trans_lt ?_
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, hσ1, one_mul]
      linarith)
    rw [hVe]
    refine ⟨z, hz, ?_⟩
    rw [← hread z, h2, sub_add_cancel]
  have hchV : bankChart (points V) r f := ⟨hch.1, hch.2.1, hch.2.2.1, hmaps, fun t ht L hL hLc => hch.2.2.2.2 t ht L (hL.trans hVR) hLc⟩
  have hbd : N26_2.chartBound (n ∘ f) r :=
    N26_2.chartBound_of_logBound' (hlog V n hVR hVa hnh hlaw) hch.2.1 hch.2.2.1 fun z hz => ⟨hmaps hz, fun h => h (hmaps hz)⟩
  have hnf : Harmonic (halfDisk r) (n ∘ f) := fun w hw =>
    N4_1.harmonicAt_comp (hnh _ (hmaps hw)) (hch.2.1.analyticAt ((QuantumZipper.isOpen_H.inter isOpen_ball).mem_nhds hw))
  -- two traces of one field
  have hRm := ring_meas p hI
  have t1 : ∀ᵐ h ∂κ, Tr r (fun z => n (f z) - 0 * 0) (coordField (hCap r) f (fun _ => 0) 0 (ringField p I h)) :=
    ae_of_ae_map hRm.aemeasurable (tr_of_bank hVR hVa hnh hlaw hchV continuousOn_const 0)
  obtain ⟨h, h1, h2⟩ := (t1.and htr).exists
  have e : (fun z => n (f z) - 0 * 0 - ((0 : ℝ) - 0 * 0)) = n ∘ f := funext fun z => by simp
  have hodd : oddAcross r (n ∘ f) := by
    rw [← e]
    refine tr_odd hr0 h1 (h2 c r hr0 hr3 hr4) (fun w hw => (hnf w hw).sub (InnerProductSpace.harmonicAt_const _)) (fun _ _ => InnerProductSpace.harmonicAt_const _) ?_
    rw [e]
    exact N26_2.locallyIntegrableOn_oddExt hnf hbd
  -- back to the disk
  have hxr : σ * (c - y) ∈ Ioo (-(r : ℝ)) r := abs_lt.1 (by rwa [abs_mul, hσ1, one_mul])
  have h3 := N27_3.odd_zero_limit hodd hxr
  have h4 : Tendsto (fun z => g z + σ * c) (𝓝[H] (x : ℂ)) (𝓝[H] ((σ * (c - y) : ℝ) : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun z hz => ?_⟩
    · have h5 : Tendsto (fun z => (σ : ℂ) * Complex.I * (F z - b) + σ * c) (𝓝[H] (x : ℂ)) (𝓝 (g x + σ * c)) := by
        have h6 := ((lim.mono_right nhdsWithin_le_nhds).sub_const (b : ℂ)).const_mul ((σ : ℂ) * Complex.I) |>.add_const ((σ : ℂ) * c)
        rwa [← hFx] at h6
      have e2 : g x + σ * c = ((σ * (c - y) : ℝ) : ℂ) := by rw [hgx]; push_cast; ring
      rwa [e2] at h5
    · show 0 < (g z + σ * c).im
      have h6 := edge_im he (hFs hz)
      rw [Complex.add_im, hgim]; simpa using h6
  refine (h3.comp h4).congr' (eventually_mem_nhdsWithin.mono fun z hz => ?_)
  show n (f (g z + σ * c)) = _
  rw [hread z, hnm z hz]

end IGBlueprint.Lib.N79_1Rul.Edg
