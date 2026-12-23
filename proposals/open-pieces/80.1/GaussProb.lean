import IGBlueprint.S81EndsData
import IGBlueprint.S76LimitData
import IGBlueprint.S29ConesData
import IGBlueprint.S29BanksData
import IGBlueprint.S30AccessData
import IGBlueprint.S60ShoreData
import IGBlueprint.Lib.CurveBorel
import IGBlueprint.Lib.N22_1MarkovCore
import IGBlueprint.Lib.N17_2Window
import IGBlueprint.Lib.N31_6
import IGBlueprint.S22
import IGBlueprint.Lib.N22_1AdmissibleBall
import IGBlueprint.Lib.N27_1_FromFrame
import IGBlueprint.Lib.PlaneTurn
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import IGBlueprint.Lib.N27_1PrefixState
import IGBlueprint.Lib.N4_1Pull
import IGBlueprint.Lib.N79_2CutMaps
import IGBlueprint.Lib.N79_2Cover
import IGBlueprint.Lib.N79_2EdgeArg
import IGBlueprint.Lib.N79_2DiskTurn
import IGBlueprint.Lib.N79_2Glue
import IGBlueprint.Lib.N79_2EdgeLimit
import IGBlueprint.Lib.N79_2Collar
import IGBlueprint.Lib.N1_1Prefix
import IGBlueprint.Lib.N4_1Transfer
import IGBlueprint.Lib.N21_1Final
import IGBlueprint.Lib.N27_1CapChart
import IGBlueprint.Lib.AeFactor
import IGBlueprint.Lib.RadTransfer
import IGBlueprint.Lib.N14_1Field
import IGBlueprint.Lib.N27_5PlainRead
import IGBlueprint.Lib.CurvePartClock
import IGBlueprint.Lib.N46_1LoopCurves
import IGBlueprint.Lib.N21_2FinTurn


section File_w2_Cylinder
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric Complex IGBlueprint.Lib.N79_2
open scoped Real

namespace IGBlueprint
namespace AnnularCut

/-! ### `harmonicCylinder` exists, is unique, and has its left data as a two dimensional limit -/

theorem edgeAngle_props {I : AnnularCut} (hI : I.marked) :
    Continuous I.edgeAngle ∧ StrictMono I.edgeAngle := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  have ho := hI.1
  have hc : Extended I.outer.diskChart disc I.outer.region := ho.2.2.2.1
  obtain ⟨e, hg, hs, -⟩ := hI.2.2.2.2.2.2.2.1
  have h0 : pt 0 ∈ I.fill := by
    have h := pt_zero_mem_fill hg I.time
    rw [← hs] at h
    exact h
  have h0' : I.outer.diskChart (pt 0) ∉ I.region := by
    rw [ho.2.2.1]
    exact fun h => h.2 h0
  have h := ((stripDisk_edge hm hI.2.2.2.2.1 hc (show I.region ⊆ I.outer.region from sdiff_subset)
    h0' (pole_not_mem_region ho.1 _) hI.2.2.2.2.2.2.2.2.1 hI.2.2.2.2.2.2.2.2.2.2 _ rfl).2
    I.edgeAngle rfl)
  exact ⟨h.1, h.2.1⟩

/-- `harmonicCylinder` is `IsCylinder`. -/
theorem harmonicCylinder_iff (p : PairParameters) (I : AnnularCut) (u : ℂ → ℝ) :
    harmonicCylinder p I u ↔ IsCylinder I.modulus p.r I.driver I.force (-π * chi p.q / 2)
      (-lam p.q) (lam p.q - p.r) I.rightBank u := by
  have hd (z : ℂ) : deck 1 z = z + (2 * π : ℝ) * Complex.I := by
    simp [deck, fullTurn]
  unfold harmonicCylinder IsCylinder Harmonic
  simp only [hd]
  rfl

theorem exists_harmonicCylinder (p : PairParameters) {I : AnnularCut} (hI : I.marked) :
    ∃ u, harmonicCylinder p I u := by
  obtain ⟨hc, hm⟩ := edgeAngle_props hI
  obtain ⟨u, hu⟩ := exists_isCylinder hI.2.2.2.1 p.r I.driver I.force (-π * chi p.q / 2)
    (-lam p.q) (lam p.q - p.r) I.outer.jumps hc hm.injective
  exact ⟨u, (harmonicCylinder_iff p I u).2 hu⟩

theorem regularMean_spec (p : PairParameters) {I : AnnularCut} (hI : I.marked) :
    harmonicCylinder p I (I.regularMean p) :=
  Classical.epsilon_spec (exists_harmonicCylinder p hI)

theorem harmonicCylinder_unique (p : PairParameters) {I : AnnularCut} (hI : I.marked)
    {u : ℂ → ℝ} (hu : harmonicCylinder p I u) : EqOn u (I.regularMean p) I.openStrip :=
  isCylinder_unique hI.2.2.2.1 ((harmonicCylinder_iff p I u).1 hu)
    ((harmonicCylinder_iff p I _).1 (regularMean_spec p hI))

theorem regularMean_bounded (p : PairParameters) {I : AnnularCut} (hI : I.marked) :
    ∃ C, ∀ w ∈ I.openStrip, |I.regularMean p w| ≤ C :=
  (regularMean_spec p hI).2.2.1

theorem regularMean_bank (p : PairParameters) {I : AnnularCut} (hI : I.marked) :
    ∀ y : ℝ, (∀ j : ℤ, y ≠ I.driver + fullTurn * j ∧ y ≠ I.force + fullTurn * j) →
      Tendsto (I.regularMean p) (𝓝[I.openStrip] ((y : ℂ) * Complex.I))
        (𝓝 (leftHeight p I y + γ p * y)) := fun _ hy =>
  tendsto_cylinder_left hI.2.2.2.1 ((harmonicCylinder_iff p I _).1 (regularMean_spec p hI)) hy

end AnnularCut
end IGBlueprint
end
end File_w2_Cylinder

/-! ## Block Q: the lines in the strip -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.QLines


/-! ### the exterior chart of the stub and the disk lift of a cut -/

open IGBlueprint.Lib.N79_2 IGBlueprint.Lib.N21_3

theorem cut_fill {I : AnnularCut} {e : PlaneRay} (hg : e.generated)
    (hs : I.stub = e.prefixTo I.time) : I.fill = (e.domain I.time)ᶜ := by
  unfold AnnularCut.fill
  rw [hs, IGBlueprint.Lib.N27_1.PrefixState.trace_prefixTo hg]
  rfl

/-- What the lemmas of the strip ask of a marked cut. -/
theorem cut_data {I : AnnularCut} (hI : I.marked) {e : PlaneRay} (hg : e.generated)
    (hs : I.stub = e.prefixTo I.time) :
    reciprocalDisk (e.trace I.time) I.time (e.inv I.time) ∧
      Extended I.map (pt '' ringSet I.modulus) (I.outer.region ∩ e.domain I.time) ∧
      (e.domain I.time)ᶜ ⊆ I.outer.region ∧ ((e.domain I.time)ᶜ).Nonempty ∧
      I.region = I.outer.region ∩ e.domain I.time ∧ IsOpen I.outer.region ∧
      IsPreconnected I.outer.region ∧ pole ∉ I.outer.region ∧
      Extended I.outer.diskChart disc I.outer.region ∧
      I.outer.diskChart (pt 0) ∉ I.outer.region ∩ e.domain I.time ∧
      Tendsto (stripDisk I.modulus I.map I.outer.diskChart)
        (𝓝[strip I.modulus] (I.modulus : ℂ)) (𝓝 1) := by
  have hfill := cut_fill hg hs
  have hreg : I.region = I.outer.region ∩ e.domain I.time := by
    unfold AnnularCut.region
    rw [hfill, sdiff_eq, compl_compl]
  have ho := hI.1
  have hc : Extended I.outer.diskChart disc I.outer.region := ho.2.2.2.1
  have h0 : pt 0 ∈ (e.domain I.time)ᶜ := by
    have h := pt_zero_mem_fill hg I.time
    rw [← hs] at h
    exact hfill ▸ h
  refine ⟨((hg I.time).2.2.2 I.time le_rfl).2.1.1, hreg ▸ hI.2.2.2.2.1, hfill ▸ hI.2.1,
    ⟨_, h0⟩, hreg, hc.1.2.1.1, hc.1.2.1.2.isPreconnected,
    pole_not_mem_region ho.1 _, hc, ?_, hI.2.2.2.2.2.2.2.2.1⟩
  rw [ho.2.2.1]
  exact fun h => h0 h.2

/-- The exterior chart of the stub read on the strip. -/

theorem cut_lift {I : AnnularCut} (hI : I.marked) :
    (DifferentiableOn ℂ I.diskLift (strip I.modulus) ∧
      (∀ w ∈ strip I.modulus, Complex.exp (I.diskLift w) = I.diskLog w) ∧
      Tendsto I.diskLift (𝓝[strip I.modulus] (I.modulus : ℂ)) (𝓝 0)) ∧
      (∀ w ∈ strip I.modulus,
        I.diskLift (w + (2 * π : ℝ) * Complex.I) = I.diskLift w + (2 * π : ℝ) * Complex.I) ∧
      InnerProductSpace.HarmonicOnNhd (fun w => (I.diskLift w).im) (strip I.modulus) ∧
      Lift (strip I.modulus) I.diskLift I.diskTurn ∧
      Tendsto I.diskTurn (𝓝[strip I.modulus] (I.modulus : ℂ)) (𝓝 0) ∧
      InnerProductSpace.HarmonicOnNhd I.diskTurn (strip I.modulus) ∧
      (∀ w ∈ strip I.modulus, I.diskTurn (w + (2 * π : ℝ) * Complex.I) = I.diskTurn w) := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  obtain ⟨e, hg, hs, -⟩ := hI.2.2.2.2.2.2.2.1
  obtain ⟨hf, hF, hK, hKne, hreg, hO, hOc, hpole, hc, h0, h1⟩ := cut_data hI hg hs
  have hdom : IsOpen (e.domain I.time) := hf.1.1.2.1.1
  have hsp := (stripDisk_edge hm hF hc inter_subset_left h0 hpole h1
    hI.2.2.2.2.2.2.2.2.2.2 _ rfl).1
  have hζ : DifferentiableOn ℂ I.diskLift (strip I.modulus) ∧
      (∀ w ∈ strip I.modulus, Complex.exp (I.diskLift w) =
        stripDisk I.modulus I.map I.outer.diskChart w) ∧
      Tendsto I.diskLift (𝓝[strip I.modulus] (I.modulus : ℂ)) (𝓝 0) := hsp
  obtain ⟨hζp, hζh, τ, hτl, hτ0, hτh, hτp, hτu⟩ := disk_turn hm hF hO hOc hpole hdom hK hKne hc
    h0 hζ.1 hζ.2.1 hζ.2.2
  have hasp : Lift (strip I.modulus) I.diskLift I.diskTurn ∧
      Tendsto I.diskTurn (𝓝[strip I.modulus] (I.modulus : ℂ)) (𝓝 0) :=
    Classical.epsilon_spec (p := fun a => Lift (strip I.modulus) I.diskLift a ∧
      Tendsto a (𝓝[strip I.modulus] (I.modulus : ℂ)) (𝓝 0)) ⟨τ, hτl, hτ0⟩
  have heq : EqOn I.diskTurn τ (strip I.modulus) := hτu _ hasp.1 hasp.2
  have hsh {w : ℂ} (hw : w ∈ strip I.modulus) : w + (2 * π : ℝ) * Complex.I ∈ strip I.modulus := by
    simpa [strip] using hw
  refine ⟨⟨hζ.1, hζ.2.1, hζ.2.2⟩, hζp, hζh, hasp.1, hasp.2, fun w hw => ?_, fun w hw => ?_⟩
  · refine (InnerProductSpace.harmonicAt_congr_nhds ?_).2 (hτh w hw)
    exact heq.eventuallyEq_of_mem ((isOpen_strip _).mem_nhds hw)
  · rw [heq (hsh hw), heq hw]
    exact hτp w hw

/-- A harmonic function read through a holomorphic map is harmonic. -/
theorem harmonicAt_comp_of_analyticAt {u : ℂ → ℝ} {g : ℂ → ℂ} {z : ℂ} {S : Set ℂ} (hS : IsOpen S)
    (hu : InnerProductSpace.HarmonicOnNhd u S) (hg : AnalyticAt ℂ g z) (hz : g z ∈ S) :
    InnerProductSpace.HarmonicAt (fun w => u (g w)) z := by
  obtain ⟨t, ht, hsub⟩ := Metric.isOpen_iff.1 hS _ hz
  have hvt : InnerProductSpace.HarmonicOnNhd u (Metric.ball (g z) t) := fun w hw => hu w (hsub hw)
  obtain ⟨F, hFa, hFe⟩ := hvt.exists_analyticOnNhd_ball_re_eq
  have ha : AnalyticAt ℂ (fun w => F (g w)) z :=
    AnalyticAt.comp (hFa _ (Metric.mem_ball_self ht)) hg
  refine (InnerProductSpace.harmonicAt_congr_nhds ?_).1 ha.harmonicAt_re
  filter_upwards [hg.continuousAt.eventually_mem (Metric.ball_mem_nhds _ ht)] with w hw using hFe hw

/-- The mean of the physical field of a marked cut is harmonic on its window. -/
theorem physicalMean_harmonic (p : PairParameters) {I : AnnularCut} (hI : I.marked) :
    Harmonic (points I.window) (I.physicalMean p) := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  obtain ⟨e, hg, hs, -⟩ := hI.2.2.2.2.2.2.2.1
  obtain ⟨-, hF, -, -, hreg, hO, -, hpole, -⟩ := cut_data hI hg hs
  have hV : pole ∉ I.outer.region ∩ e.domain I.time := fun h => hpole h.1
  obtain ⟨hLd, hLpt, -, hLinj, hLimg⟩ := logMap_props hF hV
  have hsopen : IsOpen (strip I.modulus) :=
    (isOpen_Ioo (a := (0 : ℝ)) (b := I.modulus)).preimage Complex.continuous_re
  have hmemj (j : ℤ) (w : ℂ) (hw : w ∈ strip I.modulus) :
      w + (j * (2 * π) : ℝ) * Complex.I ∈ strip I.modulus := by
    simpa [strip] using hw
  have hlog (w : ℂ) (hw : w ∈ strip I.modulus) : I.logPoint w = pt (logMap I.modulus I.map w) := by
    rw [hLpt w hw]; rfl
  have hlper (j : ℤ) (w : ℂ) : I.logPoint (w + (j * (2 * π) : ℝ) * Complex.I) = I.logPoint w := by
    unfold AnnularCut.logPoint
    have e1 : w + (j * (2 * π) : ℝ) * Complex.I - (I.modulus : ℂ) =
        (w - I.modulus) + j * (2 * π * Complex.I) := by push_cast; ring
    rw [e1, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  obtain ⟨-, hζper, hζh, -, -, hτh, hτper⟩ := cut_lift hI
  have hu := (AnnularCut.harmonicCylinder_iff p I _).1 (AnnularCut.regularMean_spec p hI)
  set v : ℂ → ℝ := fun w =>
    I.regularMean p w + AnnularCut.γ p * ((I.diskLift w).im - w.im) + chi p.q * I.diskTurn w with hv
  have hvh : InnerProductSpace.HarmonicOnNhd v (strip I.modulus) := by
    intro w hw
    have h1 : InnerProductSpace.HarmonicAt (I.regularMean p) w := hu.1 w hw
    have h2 : InnerProductSpace.HarmonicAt (fun w => (I.diskLift w).im) w := hζh w hw
    have h3 : InnerProductSpace.HarmonicAt (fun w : ℂ => w.im) w :=
      (analyticAt_id (𝕜 := ℂ) (z := w)).harmonicAt_im
    have h4 : InnerProductSpace.HarmonicAt I.diskTurn w := hτh w hw
    have h := (h1.add ((h2.sub h3).const_smul (c := AnnularCut.γ p))).add
      (h4.const_smul (c := chi p.q))
    refine (InnerProductSpace.harmonicAt_congr_nhds ?_).1 h
    refine Filter.Eventually.of_forall fun z => ?_
    simp only [hv, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have hvper (w : ℂ) (hw : w ∈ strip I.modulus) :
      v (w + (2 * π : ℝ) * Complex.I) = v w := by
    have h1 := hu.2.1 w hw
    have h2 := hζper w hw
    have h3 := hτper w hw
    simp only [hv]
    rw [h1, h2, h3]
    simp
  have hvj (j : ℤ) (w : ℂ) (hw : w ∈ strip I.modulus) :
      v (w + (j * (2 * π) : ℝ) * Complex.I) = v w := by
    have hstep (k : ℤ) : v (w + ((k + 1 : ℤ) * (2 * π) : ℝ) * Complex.I) =
        v (w + (k * (2 * π) : ℝ) * Complex.I) := by
      have e1 : w + ((k + 1 : ℤ) * (2 * π) : ℝ) * Complex.I =
          (w + (k * (2 * π) : ℝ) * Complex.I) + (2 * π : ℝ) * Complex.I := by push_cast; ring
      rw [e1, hvper _ (hmemj k w hw)]
    induction j using Int.induction_on with
    | zero => simp
    | succ k ih => rw [hstep k, ih]
    | pred k ih =>
      have h := hstep (-(k : ℤ) - 1)
      rw [sub_add_cancel] at h
      rw [← h, ih]
  intro z hz
  have hzV : pt z ∈ I.outer.region ∩ e.domain I.time := by
    have h : pt z ∈ I.region := interior_subset (s := pt ⁻¹' I.region) hz
    rwa [hreg] at h
  obtain ⟨w0, hw0, hw0z⟩ : z ∈ logMap I.modulus I.map '' strip I.modulus := by
    rw [hLimg]; exact hzV
  set B : Set ℂ := strip I.modulus ∩ Metric.ball w0 π with hB
  have hBo : IsOpen B := hsopen.inter Metric.isOpen_ball
  have hw0B : w0 ∈ B := ⟨hw0, Metric.mem_ball_self Real.pi_pos⟩
  set f := logMap I.modulus I.map with hf
  have hfd : DifferentiableOn ℂ f B := hLd.mono Set.inter_subset_left
  have hfi : Set.InjOn f B := by
    intro a ha b hb hab
    obtain ⟨j, hj⟩ := hLinj a ha.1 b hb.1 hab
    have hd : dist b a < 2 * π := by
      have h1 := Metric.mem_ball.1 ha.2
      have h2 := Metric.mem_ball'.1 hb.2
      have h3 := dist_triangle b w0 a
      rw [dist_comm w0 b] at h2
      rw [dist_comm a w0] at h1
      linarith
    have hd' : |(j : ℝ)| * (2 * π) < 2 * π := by
      have e1 : dist b a = |(j : ℝ)| * (2 * π) := by
        rw [hj, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
          Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos Real.two_pi_pos]
      rwa [e1] at hd
    have hj1 : |(j : ℝ)| < 1 := by
      have := Real.two_pi_pos
      nlinarith
    have hj0 : j = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hj1)
    rw [hj, hj0]; simp
  set g := Function.invFunOn f B with hgdef
  have hgf : ∀ w ∈ B, g (f w) = w := fun w hw => hfi.leftInvOn_invFunOn hw
  have hfg : ∀ y ∈ f '' B, g y ∈ B ∧ f (g y) = y := fun y hy =>
    ⟨Function.invFunOn_mem hy, Function.invFunOn_eq hy⟩
  have himo : IsOpen (f '' B) :=
    (IGBlueprint.Lib.N4_1.imgWin ⟨B, hBo⟩ f hfd hfi).isOpen
  have hgd : DifferentiableOn ℂ g (f '' B) := fun y hy =>
    (SmallGammaGeodesics.CC.hasDerivAt_leftInv hBo hfd hfi hgf hy).differentiableAt
      |>.differentiableWithinAt
  have hzim : z ∈ f '' B := ⟨w0, hw0B, hw0z⟩
  have hga : AnalyticAt ℂ g z := hgd.analyticAt (himo.mem_nhds hzim)
  have hgz : g z ∈ strip I.modulus := (hfg z hzim).1.1
  have h := harmonicAt_comp_of_analyticAt hsopen hvh hga hgz
  refine (InnerProductSpace.harmonicAt_congr_nhds ?_).1 h
  filter_upwards [himo.mem_nhds hzim] with y hy
  obtain ⟨hyB, hfy⟩ := hfg y hy
  have hex : ∃ w : ℂ, w.re ∈ Set.Ioo 0 I.modulus ∧ w.im ∈ Set.Ico 0 fullTurn ∧
      I.logPoint w = pt y := by
    set j : ℤ := -⌊(g y).im / (2 * π)⌋ with hj
    refine ⟨g y + (j * (2 * π) : ℝ) * Complex.I, hmemj j _ hyB.1, ?_, ?_⟩
    · have h1 := Int.floor_le ((g y).im / (2 * π))
      have h2 := Int.lt_floor_add_one ((g y).im / (2 * π))
      rw [le_div_iff₀ Real.two_pi_pos] at h1
      rw [div_lt_iff₀ Real.two_pi_pos] at h2
      have e1 : (g y + (j * (2 * π) : ℝ) * Complex.I).im =
          (g y).im - ⌊(g y).im / (2 * π)⌋ * (2 * π) := by
        simp [hj]; ring
      rw [e1]
      refine ⟨by linarith, ?_⟩
      show _ < 2 * π
      linarith
    · rw [hlper, hlog _ hyB.1]
      exact congrArg pt hfy
  obtain ⟨h1, -, h3⟩ := Classical.epsilon_spec hex
  set w1 := Classical.epsilon fun w : ℂ => w.re ∈ Set.Ioo 0 I.modulus ∧
    w.im ∈ Set.Ico 0 fullTurn ∧ I.logPoint w = pt y with hw1
  have hf1 : f (g y) = f w1 := by
    have h4 : pt (f w1) = pt y := by rw [← hlog w1 h1]; exact h3
    rw [hfy]
    exact (OnePoint.coe_injective h4).symm
  obtain ⟨j, hj⟩ := hLinj (g y) hyB.1 w1 h1 hf1
  show v (g y) = v w1
  rw [hj, hvj j _ hyB.1]


/-! ### the Gaussian law of a marked cut is a probability -/

theorem cut_window_admissible {I : AnnularCut} (hI : I.marked) : LQGMetric.ZBAdmissible I.window := by
  obtain ⟨e, hg, hs, -⟩ := hI.2.2.2.2.2.2.2.1
  obtain ⟨-, -, -, -, hreg, -, -, hpole, hc, -, -⟩ := cut_data hI hg hs
  have hc' : Extended I.outer.diskChart (pt '' Metric.ball (0 : ℂ) 1) I.outer.region := hc
  obtain ⟨-, hpt, hφd, hφi⟩ := IGBlueprint.Lib.N79_2.plane_chart Metric.isOpen_ball hc' hpole
  set φ : ℂ → ℂ := localCoord I.outer.diskChart with hφ
  have ho := QuantumZipper.CA.isOpen_image_of_injOn' Metric.isOpen_ball hφd hφi
  have hsub : points I.window ⊆ φ '' Metric.ball (0 : ℂ) 1 := by
    intro z hz
    have h : pt z ∈ I.region := interior_subset (s := pt ⁻¹' I.region) hz
    rw [hreg] at h
    obtain ⟨x, ⟨b, hb, rfl⟩, hbz⟩ := hc'.1.2.2.1.surjOn h.1
    exact ⟨b, hb, OnePoint.coe_injective ((hpt b hb).trans hbz)⟩
  set g : ℂ → ℂ := Function.invFunOn φ (Metric.ball 0 1) with hgdef
  have hgd : DifferentiableOn ℂ g (points I.window) := by
    intro z hz
    obtain ⟨b, hb, rfl⟩ := hsub hz
    exact (QuantumZipper.CA.Koebe.hasDerivAt_invFunOn_of_injOn Metric.isOpen_ball hφd hφi
      hb).differentiableAt.differentiableWithinAt
  have hgi : InjOn g (points I.window) := by
    intro a ha b hb h
    obtain ⟨a', ha', rfl⟩ := hsub ha
    obtain ⟨b', hb', rfl⟩ := hsub hb
    have e1 : g (φ a') = a' := hφi.leftInvOn_invFunOn ha'
    have e2 : g (φ b') = b' := hφi.leftInvOn_invFunOn hb'
    rw [e1, e2] at h
    rw [h]
  have hgD : MapsTo g (points I.window) (Metric.ball 0 1) := fun z hz =>
    Function.invFunOn_mem (hsub hz)
  exact SupercriticalConformalCovariance.ZBConformal.zbAdmissible_of_conf
    (IGBlueprint.Lib.N4_1.bij_imgWin hgd hgi)
    (IGBlueprint.Lib.N79_2.zbAdmissible_of_subset_disk hgD.image_subset)

/-- `GaussianProb`: the Gaussian law of a marked cut is a probability. -/
theorem gaussian_prob (p : PairParameters) :
    ∀ I : AnnularCut, I.marked → IsProbabilityMeasure (I.gaussian p) := by
  intro I hI
  have h : ContinuousOn (I.physicalMean p) (points I.window) := fun z hz =>
    (physicalMean_harmonic p hI z hz).1.continuousAt.continuousWithinAt
  exact IGBlueprint.Lib.N25_2.isProbabilityMeasure_gffLaw (cut_window_admissible hI)
    (h.locallyIntegrableOn I.window.isOpen.measurableSet)

end IGBlueprint.QLines

#print axioms IGBlueprint.QLines.gaussian_prob
