import IGBlueprint.Lib.N29_7FinRun
import MoT.S05M2
import MoT.S13C0A
import MoT.SrfCut

/-!
# Piece 8.S1, part B: a piece of the slit plane as a point of a standard Borel space

`Code`: `(w, ω)` fixes the Moebius map `mob w ω` of the half-plane onto the disk (`w ↦ 0`, `∞ ↦ ω`), then the chart on the closed half-plane, then
the times on the two banks as functions on `[0, 1]`. `Codes e n c d`: `d` is the code of a piece of the plane cut along `c`, in the component of `e n`,
where `e n` is the first point of the sequence `e` in this component, with the chart normalized by `|F⁻¹(e n)| = 1`.
Here: a code gives a piece (`Codes.isPiece`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory IGBlueprint IGBlueprint.Lib
open scoped Real ComplexConjugate

namespace MoT.S08S1

open MoT.S13C0 MoT.S05M2

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

/-! ### Moebius maps -/

/-- The Moebius map of the half-plane onto the disk with `w ↦ 0`, `∞ ↦ ω`. -/
def mob (w ω z : ℂ) : ℂ := ω * ((z - w) / (z - conj w))

/-- Its inverse for `ω = 1`. -/
def imob (w ζ : ℂ) : ℂ := (w - conj w * ζ) / (1 - ζ)

theorem mem_H {z : ℂ} : z ∈ H ↔ 0 < z.im := Iff.rfl

theorem sub_conj_ne {w z : ℂ} (hw : 0 < w.im) (hz : z ∈ H) : z - conj w ≠ 0 := fun h => by
  have h1 := congrArg Complex.im h
  simp at h1
  linarith [mem_H.1 hz]

theorem mob_mem {w ω z : ℂ} (hw : 0 < w.im) (hω : ‖ω‖ = 1) (hz : z ∈ H) : mob w ω z ∈ ball (0 : ℂ) 1 := by
  have h0 := sub_conj_ne hw hz
  rw [mem_ball_zero_iff, mob, norm_mul, hω, one_mul, norm_div, div_lt_one (norm_pos_iff.2 h0),
    ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp
  nlinarith [mul_pos hw (mem_H.1 hz)]

theorem mob_diff {w ω : ℂ} (hw : 0 < w.im) : DifferentiableOn ℂ (mob w ω) H := fun z hz =>
  (((differentiableAt_id.sub_const w).div (differentiableAt_id.sub_const _) (sub_conj_ne hw hz)).const_mul ω).differentiableWithinAt

theorem mob_self {w ω : ℂ} : mob w ω w = 0 := by simp [mob]

theorem one_sub_ne {ζ : ℂ} (h : ζ ∈ ball (0 : ℂ) 1) : 1 - ζ ≠ 0 := fun h1 => by
  rw [mem_ball_zero_iff, ← sub_eq_zero.1 h1, norm_one] at h
  exact lt_irrefl _ h

theorem imob_mem {w ζ : ℂ} (hw : 0 < w.im) (hζ : ζ ∈ ball (0 : ℂ) 1) : imob w ζ ∈ H := by
  have h0 := one_sub_ne hζ
  have h1 : 0 < Complex.normSq (1 - ζ) := Complex.normSq_pos.2 h0
  have h2 : ζ.re * ζ.re + ζ.im * ζ.im < 1 := by
    rw [mem_ball_zero_iff, ← sq_lt_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, Complex.normSq_apply] at hζ
    linarith
  rw [mem_H, imob, Complex.div_im, ← sub_div]
  refine div_pos ?_ h1
  simp
  nlinarith [mul_pos hw (sub_pos.2 h2)]

theorem mob_imob {w ζ : ℂ} (hw : 0 < w.im) (hζ : ζ ∈ ball (0 : ℂ) 1) : mob w 1 (imob w ζ) = ζ := by
  have h0 := one_sub_ne hζ
  have h1 := sub_conj_ne hw (imob_mem hw hζ)
  have h2 : imob w ζ * (1 - ζ) = w - conj w * ζ := div_mul_cancel₀ _ h0
  rw [mob, one_mul, div_eq_iff h1]
  linear_combination h2

theorem imob_mob {w z : ℂ} (hw : 0 < w.im) (hz : z ∈ H) : imob w (mob w 1 z) = z := by
  have h1 := sub_conj_ne hw hz
  have h2 : mob w 1 z * (z - conj w) = z - w := by rw [mob, one_mul]; exact div_mul_cancel₀ _ h1
  rw [imob, div_eq_iff (one_sub_ne (mob_mem hw norm_one hz))]
  linear_combination h2

theorem mob_eq (w ω z : ℂ) : mob w ω z = ω * mob w 1 z := by simp [mob]

theorem mob_bij {w ω : ℂ} (hw : 0 < w.im) (hω : ‖ω‖ = 1) : BijOn (mob w ω) H (ball 0 1) := by
  have h0 : ω ≠ 0 := fun h => by simp [h] at hω
  refine ⟨fun z hz => mob_mem hw hω hz, fun z hz z' hz' h => ?_, fun ζ hζ => ?_⟩
  · rw [mob_eq, mob_eq w ω z'] at h
    rw [← imob_mob hw hz, mul_left_cancel₀ h0 h, imob_mob hw hz']
  · have h1 : ω⁻¹ * ζ ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, norm_inv, hω, inv_one, one_mul]; exact mem_ball_zero_iff.1 hζ
    exact ⟨_, imob_mem hw h1, by rw [mob_eq, mob_imob hw h1, mul_inv_cancel_left₀ h0]⟩

/-! ### Components -/

/-- The plane without the trace. -/
def off (c : Curve) : Window := win (c.finiteTrace)ᶜ

theorem mem_off {c : Curve} {z : ℂ} : z ∈ points (off c) ↔ pt z ∉ c.trace := by
  rw [off, points_win (ChartChoice.isClosed_finiteTrace c)]; rfl

/-- The region whose components are the pieces of the slit plane. -/
def slitReg (c : Curve) : Region := planeRegion \ (c.trace ∪ c.trace)

theorem mem_slitReg {c : Curve} {z : ℂ} : pt z ∈ slitReg c ↔ z ∈ points (off c) := by
  rw [mem_off, slitReg, union_self]
  exact ⟨fun h => h.2, fun h => ⟨⟨z, trivial, rfl⟩, h⟩⟩

theorem pole_notMem_slitReg {c : Curve} : pole ∉ slitReg c := by
  rintro ⟨⟨z, -, h⟩, -⟩
  exact OnePoint.coe_ne_infty z h

theorem slitReg_eq (c : Curve) : slitReg c = pt '' points (off c) := by
  ext x
  induction x using OnePoint.rec with
  | infty => exact ⟨fun h => absurd h pole_notMem_slitReg, fun ⟨z, _, h⟩ => absurd h (OnePoint.coe_ne_infty z)⟩
  | coe z => exact mem_slitReg.trans ⟨fun h => ⟨z, h, rfl⟩, fun ⟨w, hw, h⟩ => OnePoint.coe_injective h ▸ hw⟩

theorem continuousOn_value {A : Region} (h : pole ∉ A) : ContinuousOn value A := fun x hx => by
  induction x using OnePoint.rec with
  | infty => exact absurd hx h
  | coe z =>
    have h1 : ContinuousAt value (OnePoint.some z) := OnePoint.continuousAt_coe.2 (show ContinuousAt (fun z : ℂ => z) z from continuousAt_id)
    exact h1.continuousWithinAt

/-- The components of the region on the sphere are those of the open set in the plane. -/
theorem comp_eq {c : Curve} {z : ℂ} (hz : z ∈ points (off c)) :
    connectedComponentIn (slitReg c) (pt z) = pt '' points (cpt (off c) z) := by
  apply Subset.antisymm
  · intro x hx
    have h1 := (continuousOn_value (pole_notMem_slitReg (c := c))).image_connectedComponentIn_subset (mem_slitReg.2 hz)
    have h2 : value '' slitReg c = points (off c) := by
      rw [slitReg_eq, image_image]
      exact (image_congr fun w _ => rfl).trans (image_id _)
    rw [h2] at h1
    have h3 := h1 (mem_image_of_mem _ hx)
    induction x using OnePoint.rec with
    | infty => exact absurd (connectedComponentIn_subset _ _ hx) pole_notMem_slitReg
    | coe w => exact ⟨w, h3, rfl⟩
  · have h1 := (OnePoint.continuous_coe (X := ℂ)).continuousOn.image_connectedComponentIn_subset (s := points (off c)) hz
    rw [slitReg_eq]
    exact h1

theorem isComp_iff {c : Curve} {U : Region} : IsComp (slitReg c) U ↔ ∃ z ∈ points (off c), U = pt '' points (cpt (off c) z) := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    induction x using OnePoint.rec with
    | infty => exact absurd hx pole_notMem_slitReg
    | coe z => exact ⟨z, mem_slitReg.1 hx, comp_eq (mem_slitReg.1 hx)⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨pt z, mem_slitReg.2 hz, (comp_eq hz).symm⟩

/-! ### Codes -/

/-- The closed half-plane, with the point at infinity. -/
abbrev Kh := N42_1ChartRead.K

instance : CompactSpace Kh := isCompact_iff_compactSpace.1 isClosed_closure.isCompact

abbrev Code : Type := (ℂ × ℂ) × C(Kh, Sph) × (Side → C(unitInterval, ℝ))

/-- The time `x / (1 + x)`. -/
def tm (x : ℝ) : unitInterval := projIcc 0 1 zero_le_one (x / (1 + x))

theorem tm_coe {x : ℝ} (hx : 0 ≤ x) : (tm x : ℝ) = x / (1 + x) := by
  rw [tm, projIcc_of_mem]
  exact ⟨by positivity, (div_le_one (by positivity)).2 (by linarith)⟩

theorem tm_mem {x : ℝ} (hx : 0 < x) : 0 < tm x ∧ tm x < 1 := by
  constructor
  · rw [← Subtype.coe_lt_coe, tm_coe hx.le]; show (0 : ℝ) < _; positivity
  · rw [← Subtype.coe_lt_coe, tm_coe hx.le]; show _ < (1 : ℝ); exact (div_lt_one (by positivity)).2 (by linarith)

theorem tm_lt {x y : ℝ} (hx : 0 < x) (hxy : x < y) : tm x < tm y := by
  rw [← Subtype.coe_lt_coe, tm_coe hx.le, tm_coe (hx.trans hxy).le, div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem tm_surj {t : unitInterval} (h0 : 0 < t) (h1 : t < 1) : ∃ x > 0, tm x = t := by
  have h0' : (0 : ℝ) < t := h0
  have h1' : (t : ℝ) < 1 := h1
  have h2 : (0 : ℝ) < 1 - t := by linarith
  refine ⟨t / (1 - t), div_pos h0' h2, Subtype.ext ?_⟩
  rw [tm_coe (div_pos h0' h2).le]
  field_simp
  ring

theorem tm_cont : ContinuousOn tm (Ioi 0) := fun x hx =>
  (continuous_projIcc.continuousAt.comp (f := fun x : ℝ => x / (1 + x))
    (continuousAt_id.div (continuousAt_const.add continuousAt_id) (ne_of_gt (by have : (0 : ℝ) < x := hx; simp; linarith)))).continuousWithinAt

theorem real_mem (x : ℝ) : realPt x ∈ closure half := by
  have h1 : (x : ℂ) ∈ closure H := by
    rw [show H = {z : ℂ | 0 < z.im} from rfl, Complex.closure_setOfPred_lt_im]; simp
  exact image_closure_subset_closure_image OnePoint.continuous_coe (mem_image_of_mem _ h1)

/-- The bank point at distance `x`. -/
def bp (s : Side) (x : ℝ) : Kh := ⟨realPt (s.sign * x), real_mem _⟩

theorem bp_cont (s : Side) : Continuous (bp s) :=
  (OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id))).subtype_mk _

/-- `d` is the code of the piece in the component of `e n`. -/
structure Codes (e : ℕ → ℂ) (n : ℕ) (c : Curve) (d : Code) : Prop where
  lead : Lead e (off c) n
  disky : Disky (off c) (e n)
  norm_w : ‖d.1.1‖ = 1
  im_w : 0 < d.1.1.im
  norm_ω : ‖d.1.2‖ = 1
  chart : ∀ q : ℚ × ℚ, ∀ h : rpt q ∈ H, d.2.1 ⟨pt (rpt q), subset_closure ⟨_, h, rfl⟩⟩ = pt (rmap (off c) (e n) (mob d.1.1 d.1.2 (rpt q)))
  mono : ∀ s, Monotone (d.2.2 s)
  strict : ∀ s, ∀ q r : ℚ, 0 < q → q < r → d.2.2 s (tm q) < d.2.2 s (tm r)
  ends : ∀ s, 0 ≤ d.2.2 s 0 ∧ d.2.2 s 1 ≤ 1
  bank : ∀ s, ∀ q : ℚ, 0 < q → d.2.1 (bp s q) = c.run (d.2.2 s (tm q))

/-- A map on the closed half-plane as a map of the sphere. -/
def ext (g : C(Kh, Sph)) : SphereMap := by classical exact fun x => if h : x ∈ closure half then g ⟨x, h⟩ else pole

theorem ext_eq (g : C(Kh, Sph)) (x : Kh) : ext g x = g x := by
  unfold ext; rw [dite_eq_left x.2]

theorem ext_cont (g : C(Kh, Sph)) : ContinuousOn (ext g) (closure half) :=
  continuousOn_iff_continuous_domRestrict.2 (g.continuous.congr fun x => (ext_eq g x).symm)

/-- The piece of a code. -/
def mkPiece (c : Curve) (z : ℂ) (d : Code) : Piece where
  U := pt '' points (cpt (off c) z)
  F := ext d.2.1
  a s := d.2.2 s 0
  b s := d.2.2 s 1
  u s x := d.2.2 s (tm x)

/-- Rational points are dense in an open set. -/
theorem eqOn_of_rat {X : Type} [TopologicalSpace X] [T2Space X] {O : Set ℂ} (hO : IsOpen O) {f g : ℂ → X} (hf : ContinuousOn f O) (hg : ContinuousOn g O)
    (h : ∀ q : ℚ × ℚ, rpt q ∈ O → f (rpt q) = g (rpt q)) : EqOn f g O := by
  have hd : DenseRange rpt := by
    have h1 : DenseRange (Prod.map ((↑) : ℚ → ℝ) ((↑) : ℚ → ℝ)) := Rat.denseRange_cast.prodMap Rat.denseRange_cast
    exact (Complex.equivRealProdCLM.symm.surjective.denseRange).comp h1 Complex.equivRealProdCLM.symm.continuous
  have h2 : O ⊆ closure (O ∩ range rpt) := Dense.open_subset_closure_inter hd hO
  exact (EqOn.of_subset_closure (s := O ∩ range rpt) (by rintro _ ⟨h3, q, rfl⟩; exact h q h3) hf hg inter_subset_left h2)

namespace Codes
variable {e : ℕ → ℂ} {n : ℕ} {c : Curve} {d : Code} (h : Codes e n c d)
include h

theorem chart_all {z : ℂ} (hz : z ∈ H) : ext d.2.1 (pt z) = pt (rmap (off c) (e n) (mob d.1.1 d.1.2 z)) := by
  have hop : IsOpen H := QuantumZipper.isOpen_H
  refine eqOn_of_rat hop (f := fun z => ext d.2.1 (pt z)) (g := fun z => pt (rmap (off c) (e n) (mob d.1.1 d.1.2 z))) ?_ ?_ (fun q hq => ?_) hz
  · exact (ext_cont _).comp OnePoint.continuous_coe.continuousOn fun z hz => subset_closure ⟨z, hz, rfl⟩
  · exact OnePoint.continuous_coe.comp_continuousOn
      ((rmap_isNorm h.disky).1.1.continuousOn.comp (mob_diff h.im_w).continuousOn fun z hz => mob_mem h.im_w h.norm_ω hz)
  · exact (ext_eq _ ⟨pt (rpt q), subset_closure ⟨_, hq, rfl⟩⟩).trans (h.chart q hq)

theorem conf : BijOn (fun z => rmap (off c) (e n) (mob d.1.1 d.1.2 z)) H (points (cpt (off c) (e n))) :=
  (rmap_isNorm h.disky).1.2.comp (mob_bij h.im_w h.norm_ω)

theorem bank_all (s : Side) {x : ℝ} (hx : 0 < x) : d.2.1 (bp s x) = c.run (d.2.2 s (tm x)) := by
  have h1 : ContinuousOn (fun x => d.2.1 (bp s x)) (Ioi 0) := (d.2.1.continuous.comp (bp_cont s)).continuousOn
  have h2 : ContinuousOn (fun x => c.run (d.2.2 s (tm x))) (Ioi 0) :=
    ((N17_2Window.continuous_run c).comp (d.2.2 s).continuous).comp_continuousOn tm_cont
  have h3 : Ioi (0 : ℝ) ⊆ closure (Ioi 0 ∩ range ((↑) : ℚ → ℝ)) := Dense.open_subset_closure_inter Rat.denseRange_cast isOpen_Ioi
  refine EqOn.of_subset_closure (s := Ioi (0 : ℝ) ∩ range ((↑) : ℚ → ℝ)) ?_ h1 h2 inter_subset_left h3 hx
  rintro _ ⟨h4, q, rfl⟩
  have h5 : (0 : ℝ) < q := h4
  exact h.bank s q (by exact_mod_cast h5)

theorem strict_tm (s : Side) : StrictMonoOn (fun x => d.2.2 s (tm x)) (Ioi 0) := fun x hx y _ hxy => by
  obtain ⟨q, h1, h2⟩ := exists_rat_btwn hxy
  obtain ⟨r, h3, h4⟩ := exists_rat_btwn h2
  have hx0 : (0 : ℝ) < x := hx
  have hq : (0 : ℝ) < q := hx0.trans h1
  have hqr : (q : ℝ) < r := h3
  exact (h.mono s (tm_lt hx0 h1).le).trans_lt ((h.strict s q r (by exact_mod_cast hq) (by exact_mod_cast hqr)).trans_le
    (h.mono s (tm_lt (hq.trans hqr) h4).le))

theorem lt_ends (s : Side) {x : ℝ} (hx : 0 < x) : d.2.2 s 0 < d.2.2 s (tm x) ∧ d.2.2 s (tm x) < d.2.2 s 1 := by
  have h1 : (0 : ℝ) < x / 2 := by linarith
  constructor
  · exact (h.mono s (tm_mem h1).1.le).trans_lt (h.strict_tm s h1 hx (by linarith))
  · exact (h.strict_tm s hx (show (0 : ℝ) < x + 1 by linarith) (by linarith)).trans_le (h.mono s (tm_mem (show (0 : ℝ) < x + 1 by linarith)).2.le)

theorem image_u (s : Side) : (fun x => d.2.2 s (tm x)) '' Ioi 0 = Ioo (d.2.2 s 0) (d.2.2 s 1) := by
  ext t
  constructor
  · rintro ⟨x, hx, rfl⟩; exact h.lt_ends s hx
  · rintro ⟨h1, h2⟩
    obtain ⟨u, -, hu⟩ := intermediate_value_Icc (zero_le_one : (0 : unitInterval) ≤ 1) (d.2.2 s).continuous.continuousOn ⟨h1.le, h2.le⟩
    have h0 : 0 < u := lt_of_le_of_ne unitInterval.nonneg' fun h3 => by rw [← h3] at hu; exact h1.ne hu
    have h1 : u < 1 := lt_of_le_of_ne unitInterval.le_one' fun h3 => by rw [h3] at hu; exact h2.ne hu.symm
    obtain ⟨x, hx, rfl⟩ := tm_surj h0 h1
    exact ⟨x, hx, hu⟩

/-- The two ends of a bank. -/
theorem at_ends (s : Side) : ext d.2.1 (pt 0) = c.run (d.2.2 s 0) ∧ ext d.2.1 pole = c.run (d.2.2 s 1) := by
  have hr := (N17_2Window.continuous_run c).comp (d.2.2 s).continuous
  have hB : ∀ᶠ x : ℝ in 𝓝[>] 0, d.2.1 (bp s x) = c.run (d.2.2 s (tm x)) := by
    filter_upwards [self_mem_nhdsWithin] with x hx using h.bank_all s hx
  constructor
  · have h1 : Tendsto (fun x => d.2.1 (bp s x)) (𝓝[>] 0) (𝓝 (d.2.1 (bp s 0))) :=
      ((d.2.1.continuous.comp (bp_cont s)).tendsto 0).mono_left nhdsWithin_le_nhds
    have h2 : Tendsto tm (𝓝[>] 0) (𝓝 0) := by
      have h3 : ContinuousAt tm 0 := continuous_projIcc.continuousAt.comp (f := fun x : ℝ => x / (1 + x))
        (continuousAt_id.div (continuousAt_const.add continuousAt_id) (by simp))
      have h4 : tm 0 = 0 := Subtype.ext (by rw [tm_coe le_rfl]; simp)
      rw [← h4]; exact h3.tendsto.mono_left nhdsWithin_le_nhds
    have h5 := tendsto_nhds_unique (h1.congr' hB) ((hr.tendsto 0).comp h2)
    have h6 : (bp s 0 : Sph) = pt 0 := by simp [bp, realPt]
    rw [← h6, ext_eq]; exact h5
  · have h2 : Tendsto tm atTop (𝓝 1) := by
      have h3 : Tendsto (fun x : ℝ => x / (1 + x)) atTop (𝓝 1) := by
        have h4 : Tendsto (fun x : ℝ => 1 - (1 + x)⁻¹) atTop (𝓝 (1 - 0)) :=
          tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ 1 tendsto_id))
        rw [sub_zero] at h4
        refine h4.congr' ?_
        filter_upwards [eventually_gt_atTop 0] with x hx
        have : 1 + x ≠ 0 := by positivity
        field_simp; ring
      have h4 := (continuous_projIcc (h := (zero_le_one : (0 : ℝ) ≤ 1))).tendsto 1
      have h5 : projIcc (0 : ℝ) 1 zero_le_one 1 = 1 := projIcc_right _
      rw [h5] at h4
      exact h4.comp h3
    have h1 : Tendsto (bp s) atTop (𝓝 ⟨pole, N1_1.pole_mem_closure_half⟩) := by
      refine tendsto_subtype_rng.2 ?_
      show Tendsto (fun x : ℝ => pt ((s.sign * x : ℝ) : ℂ)) atTop (𝓝 OnePoint.infty)
      have h3 : Tendsto (fun x : ℝ => ((s.sign * x : ℝ) : ℂ)) atTop (cocompact ℂ) := by
        rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
        refine tendsto_id.congr' ?_
        filter_upwards [eventually_gt_atTop 0] with x hx
        cases s <;> simp [Side.sign, abs_of_pos hx]
      have h4 := OnePoint.tendsto_coe_infty (X := ℂ)
      rw [coclosedCompact_eq_cocompact] at h4
      exact h4.comp h3
    have h5 := tendsto_nhds_unique (((d.2.1.continuous.tendsto _).comp h1).congr' (by
      filter_upwards [eventually_gt_atTop 0] with x hx using h.bank_all s hx)) ((hr.tendsto 1).comp h2)
    exact (ext_eq _ ⟨pole, N1_1.pole_mem_closure_half⟩).trans h5

/-- **A code gives a piece.** -/
theorem isPiece : IsPiece planeRegion (slitWalls fun _ => c) (mkPiece c (e n) d) := by
  have hop : IsOpen H := QuantumZipper.isOpen_H
  refine ⟨isComp_iff.2 ⟨e n, h.lead.1, rfl⟩, fun s => ⟨⟨⟨⟨N1_2.isRegion_half, ⟨?_, ?_⟩, ?_, ?_, ?_⟩, ext_cont _⟩, (h.at_ends s).1, (h.at_ends s).2⟩, ?_⟩⟩
  · exact OnePoint.isOpenEmbedding_coe.isOpenMap _ (cpt (off c) (e n)).isOpen
  · exact h.disky.conn.image _ OnePoint.continuous_coe.continuousOn
  · have h1 := h.conf
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨z, hz, rfl⟩; exact ⟨_, h1.mapsTo hz, (h.chart_all hz).symm⟩
    · rintro _ ⟨z, hz, rfl⟩ _ ⟨z', hz', rfl⟩ he
      have he' : ext d.2.1 (pt z) = ext d.2.1 (pt z') := he
      rw [h.chart_all hz, h.chart_all hz'] at he'
      exact congrArg pt (h1.injOn hz hz' (OnePoint.coe_injective he'))
    · rintro _ ⟨w, hw, rfl⟩
      obtain ⟨z, hz, rfl⟩ := h1.surjOn hw
      exact ⟨pt z, ⟨z, hz, rfl⟩, h.chart_all hz⟩
  · exact (ext_cont _).mono subset_closure
  · intro z hz _
    have hz' : z ∈ H := S13C0.pt_mem.1 hz
    have h2 : DifferentiableOn ℂ (fun z => rmap (off c) (e n) (mob d.1.1 d.1.2 z)) H :=
      (rmap_isNorm h.disky).1.1.comp (mob_diff h.im_w) fun z hz => mob_mem h.im_w h.norm_ω hz
    refine ((h2 z hz').differentiableAt (hop.mem_nhds hz')).congr_of_eventuallyEq ?_
    filter_upwards [hop.mem_nhds hz'] with w hw
    exact congrArg value (h.chart_all hw)
  · refine ⟨(h.ends s).1, (h.lt_ends s one_pos).1.trans (h.lt_ends s one_pos).2, (h.ends s).2,
      (d.2.2 s).continuous.comp_continuousOn tm_cont, h.strict_tm s, h.image_u s, fun x hx => ?_⟩
    exact (ext_eq _ (bp s x)).trans (h.bank_all s hx)

end Codes

end MoT.S08S1
