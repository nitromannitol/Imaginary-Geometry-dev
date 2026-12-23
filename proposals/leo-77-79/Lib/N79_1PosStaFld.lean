import IGBlueprint.Lib.N79_1PosStaMat
import IGBlueprint.Lib.N79_1PosStaEqv
import IGBlueprint.Lib.N79_1PosStaPul
import IGBlueprint.Lib.N79_1Transfer

/-!
# Step 1a of 79.1, `StartStep`: the three fields in the common coordinate

`bandTo` reads a field of the band and `edgeTo` a field of the half disc in the coordinate `z` of the launches.
`chord_field`, `line_field`: these are the local fields of the two launches. `strip_field`: for the field of the strip both readings
are the same.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N79_1PosSta

open IGBlueprint IGBlueprint.AnnularCut
open IGBlueprint.Lib.N6_3Nest (semiNest)
open IGBlueprint.Lib.N79_1Pos (turn bandWin stripRead mark)
open IGBlueprint.Lib.N79_1Edge (halfBall)

variable {I : AnnularCut} {p : PairParameters} {m : Bool → ℝ} {η : ℝ} {j : Bool} {T : N79_1Pos.Tube} {c ε s y : ℝ} {G : ℂ → ℂ}
  {α : ℂ → ℝ}

/-- The window of the common coordinate. -/
abbrev Dw : Window := (semiNest 1).middle.inside

def bandTo (p : PairParameters) (s y : ℝ) {V : Window} (k : Fld V) : Fld Dw := pullAdd Dw (spin s y) (fun _ => π * chi p.q / 2) k

def edgeTo (p : PairParameters) (j : Bool) (s y : ℝ) {V : Window} (k : Fld V) : Fld Dw :=
  pullAdd Dw (fun z => s * z + ((-y : ℝ) : ℂ)) (fun _ => turn p j) k

theorem isOpen_near (I : AnnularCut) (m : Bool → ℝ) (j : Bool) (δ : ℝ) : IsOpen (N79_1Pos.near I m j δ) :=
  isOpen_lt (by fun_prop) continuous_const

theorem isOpen_band (I : AnnularCut) (m : Bool → ℝ) (j : Bool) (δ : ℝ) : IsOpen (N79_1Pos.band I m j δ) :=
  (isOpen_Ioo.preimage Complex.continuous_re).inter (isOpen_near I m j δ)

theorem points_band (I : AnnularCut) (m : Bool → ℝ) (η : ℝ) (j : Bool) : points (bandWin I m η j) = N79_1Pos.band I m j (3 / 2 * η) :=
  (isOpen_band I m j _).interior_eq

theorem band_mono {δ δ' : ℝ} (h : δ ≤ δ') (hI : 0 < I.modulus) : N79_1Pos.band I m j δ ⊆ N79_1Pos.band I m j δ' := fun _ hw =>
  ⟨hw.1, lt_of_lt_of_le hw.2 (mul_le_mul_of_nonneg_right h hI.le)⟩

/-- In a band the map to the annulus is injective. -/
theorem band_inj (hI : I.marked) (hη : 0 < η) (hR : N80_3Fin.RibbonFits I m η) : InjOn (E I) (N79_1Pos.band I m j (3 / 2 * η)) := by
  intro a ha b hb h
  have hM : 0 < I.modulus := hI.2.2.2.1
  obtain ⟨n, hn⟩ := (map_facts hI).2.1 a ha.1 b hb.1 h
  have e0 : (((n * (2 * π) : ℝ) : ℂ) * Complex.I).im = n * (2*π) := by rw [Complex.im_ofReal_mul, Complex.I_im, mul_one]
  have e1 : (((n * (2 * π) : ℝ) : ℂ) * Complex.I).re = 0 := by rw [Complex.re_ofReal_mul, Complex.I_re, mul_zero]
  have e2 := congrArg Complex.im hn
  have e3 := congrArg Complex.re hn
  rw [Complex.add_im, e0] at e2
  rw [Complex.add_re, e1, add_zero] at e3
  have h1 := abs_lt.1 (show |a.im - (mark I j + m j * a.re)| < 3 / 2 * η * I.modulus from ha.2)
  have h2 := abs_lt.1 (show |b.im - (mark I j + m j * b.re)| < 3 / 2 * η * I.modulus from hb.2)
  rw [e3] at h2
  have h3 : 5 * η * I.modulus ≤ fullTurn - 5 * η * I.modulus := hR.2.1.1.trans hR.2.1.2
  have h4 : fullTurn = 2 * π := rfl
  have h5 : 0 < η * I.modulus := mul_pos hη hM
  have hn0 : n = 0 := by
    by_contra hne
    have h6 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hne
    have h7 : |(n : ℝ) * (2 * π)| < 2 * π := by rw [abs_lt]; constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]
    rw [abs_mul, abs_of_pos Real.two_pi_pos] at h7
    nlinarith [Real.two_pi_pos]
  rw [hn, hn0]; simp

/-- The chord read in the band is the second launch. -/
theorem chord_field (hT : T.fits p I m η j) (hI : 0 < I.modulus) (hη : 0 < η) (hs : 0 < s) (hG : Flat T.chart s (mark I j) G)
    (hin : ∀ z ∈ halfDisk 4, spin s (mark I j) z ∈ N79_1Pos.band I m j (2 * η)) (hin' : ∀ z ∈ halfDisk 2, spin s (mark I j) z ∈ N79_1Pos.band I m j (3 / 2 * η))
    (hα : Lift (ball 0 4) G α) (hα0 : α 0 = 0) (h : HField) :
    bandTo p s (mark I j) (T.read p (bandWin I m η j) h) = (flatB T.word G α).localField (semiNest 1) p.q h := by
  have hsub : N79_1Pos.band I m j (3 / 2 * η) ⊆ N79_1Pos.band I m j (2 * η) := band_mono (by linarith) hI
  have h24 : halfDisk 2 ⊆ halfDisk 4 := fun z hz => ⟨hz.1, ball_subset_ball (by norm_num) hz.2⟩
  have hst : I.start j = pt (mark I j * Complex.I) := by cases j <;> rfl
  have hc := hT.1
  rw [hst] at hc
  have harg := hG.argument hc hs hin hT.2.1 hT.2.2.1 hα hα0
  have hmaps : MapsTo (inv T.chart) (N79_1Pos.band I m j (3 / 2 * η)) H := fun w hw => (inv_spec hc (hsub hw)).1
  show pullAdd Dw (spin s (mark I j)) (fun _ => π * chi p.q / 2)
    (pullAdd (bandWin I m η j) (inv T.chart) (fun w => chi p.q * T.arg (inv T.chart w)) h) = _
  rw [N4_6FieldCompose.pullAdd_comp (U := hWin) (f := inv T.chart)
    (by rw [points_band]; exact (inv_diff hc).mono hsub) (by rw [points_band]; exact (inv_inj hc).mono hsub)
    (by rw [points_band]; exact hmaps)
    (by rw [points_band]; exact continuousOn_const.mul (hT.2.1.1.comp ((inv_diff hc).continuousOn.mono hsub) hmaps))
    (spin_diff _ _).differentiableOn (spin_inj hs.ne' _).injOn (by rw [points_band, middle_points]; exact hin') continuousOn_const]
  refine pull_congr (fun z hz => ?_) (fun z hz => ?_) h
  · rw [middle_points] at hz
    exact (hG.eq z (h24 hz)).symm
  · rw [middle_points] at hz
    have e := harg z (h24 hz)
    show chi p.q * T.arg (inv T.chart (spin s (mark I j) z)) + π * chi p.q / 2 = -chi p.q * α z
    rw [← hG.eq z (h24 hz)]
    have e' : T.arg (G z) = -(π / 2) - α z := by linarith
    rw [e']; ring

/-- The field of the steps read in the half disc is the first launch. -/
theorem line_field (hp : p.good) (hs : 0 < s) (hD : ∀ z ∈ halfDisk 2, (s : ℂ) * z + ((-y : ℝ) : ℂ) ∈ points (halfBall (-c) ε)) (g : HField) :
    edgeTo p j s y (restrictField (halfDisc c ε) g) =
      (flatA (edgeWord p I j c ε y) s).localField (semiNest 1) p.q (N79Transfer.shift p.q (-y) (pathAngle p j) g) := by
  have hs' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
  have hle : halfDisc c ε ≤ hWin := by rw [halfDisc_eq]; exact fun z hz => (mem_half.1 hz).2
  have d1 : ∀ S, DifferentiableOn ℂ (fun z : ℂ => (s : ℂ) * z) S := fun S => (differentiable_id.const_mul _).differentiableOn
  have d2 : ∀ S, DifferentiableOn ℂ (fun z : ℂ => (s : ℂ) * z + ((-y : ℝ) : ℂ)) S := fun S => (d1 S).add_const _
  have i1 : Function.Injective fun z : ℂ => (s : ℂ) * z := fun a b h => mul_left_cancel₀ hs' h
  have hm : MapsTo (fun z : ℂ => (s : ℂ) * z) (points Dw) (points hWin) := by
    rw [middle_points]
    intro z hz
    show 0 < ((s : ℂ) * z).im
    rw [Complex.im_ofReal_mul]; exact mul_pos hs hz.1
  rw [← N27_5.pullAdd_id_gen hle (fun _ => 0) (fun _ => rfl) g]
  show pullAdd Dw _ _ (pullAdd (halfDisc c ε) _ _ g) = pullAdd Dw (fun z : ℂ => (s : ℂ) * z) (fun z => -chi p.q * 0) (pullAdd hWin _ _ g)
  rw [N4_6FieldCompose.pullAdd_comp (f := fun z => z) differentiableOn_id (injOn_id _) (fun z hz => hle hz) continuousOn_const (d2 _)
      (fun a _ b _ h => i1 (add_right_cancel h)) (by rw [middle_points, halfDisc_eq]; exact hD) continuousOn_const,
    N4_6FieldCompose.pullAdd_comp (f := fun z => z + ((-y : ℝ) : ℂ)) (g := fun z => (s : ℂ) * z) (differentiable_id.add_const _).differentiableOn (add_left_injective _).injOn (N79Transfer.mapsTo_shift _)
      continuousOn_const (d1 _) i1.injOn hm continuousOn_const]
  refine pull_congr (fun z _ => rfl) (fun z _ => ?_) g
  show 0 + turn p j = pathAngle p j * chi p.q + -chi p.q * 0
  rw [angle_turn hp]; ring

/-- **For the field of the strip both readings agree.** -/
theorem strip_field (hI : I.marked) (hη : 0 < η) (hR : N80_3Fin.RibbonFits I m η) (hs : 0 < s) (hε : 0 < ε) (hε' : 2 * ε < min π I.modulus)
    (hin' : ∀ z ∈ halfDisk 2, spin s y z ∈ N79_1Pos.band I m j (3 / 2 * η))
    (hD : ∀ z ∈ halfDisk 2, (s : ℂ) * z + ((-y : ℝ) : ℂ) ∈ points (halfBall (-c) ε)) (h : Fld I.window) :
    bandTo p s y (stripRead p I j (bandWin I m η j) h) = edgeTo p j s y (I.edgeField p h c ε) := by
  have hm : 2 * ε < I.modulus := hε'.trans_le (min_le_right _ _)
  have hs' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
  have hang : ContinuousOn (fun w => -γ p*(I.diskLift w).im-chi p.q*I.diskTurn w) I.openStrip := fun w hw =>
    ((I.angle_of_harmonic p (turn_facts hI).2.1 (turn_facts hI).2.2.1) w hw).1.continuousAt.continuousWithinAt
  have hbs : N79_1Pos.band I m j (3 / 2 * η) ⊆ I.openStrip := fun w hw => hw.1
  have hball : points (halfBall (-c) ε) ⊆ points (halfBall (-c) (2 * ε)) := fun z hz => by
    rw [mem_half] at hz ⊢
    exact ⟨by linarith [hz.1], hz.2⟩
  have hEd := (map_facts hI).1
  have hVd : DifferentiableOn ℂ (E I) (points (bandWin I m η j)) := by rw [points_band]; exact hEd.mono hbs
  have hVi : InjOn (E I) (points (bandWin I m η j)) := by rw [points_band]; exact band_inj hI hη hR
  have hVm : MapsTo (E I) (points (bandWin I m η j)) (points I.window) := by rw [points_band]; exact (maps_window hI).mono_left hbs
  have hVc : ContinuousOn (fun w => -γ p*(I.diskLift w).im-chi p.q*I.diskTurn w) (points (bandWin I m η j)) := by
    rw [points_band]; exact hang.mono hbs
  have hcoe : points (halfDisc c ε) = points (halfBall (-c) ε) := by rw [halfDisc_eq]
  unfold bandTo edgeTo stripRead angularField edgeField
  rw [show localCoord (I.logPoint ∘ value) = E I from rfl, pull_shift hVd hVi hVm hVc,
    N4_6FieldCompose.pullAdd_comp (a := fun w => -γ p*(I.diskLift w).im-chi p.q*I.diskTurn w + turn p j) hVd hVi hVm
      (hVc.add continuousOn_const) (spin_diff _ _).differentiableOn (spin_inj hs.ne' _).injOn
      (by rw [points_band, middle_points]; exact hin') continuousOn_const,
    N4_6FieldCompose.pullAdd_comp (f := fun ζ => E I (-Complex.I*ζ))
      (a := fun ζ => -γ p*(I.diskLift (-Complex.I*ζ)).im-chi p.q*I.diskTurn (-Complex.I*ζ)+π*chi p.q/2)
      (g := fun z => (s : ℂ) * z + ((-y : ℝ) : ℂ)) (by rw [hcoe]; exact (edge_diff hI hm).mono hball) (by rw [hcoe]; exact (edge_inj hI hε').mono hball)
      (by rw [hcoe]; exact fun ζ hζ => maps_window hI (in_strip hm (hball hζ)))
      (by
        rw [hcoe]
        exact (hang.comp (by fun_prop) fun ζ hζ => in_strip hm (hball hζ)).add continuousOn_const)
      ((differentiable_id.const_mul _).add_const _).differentiableOn (fun a _ b _ h => mul_left_cancel₀ hs' (add_right_cancel h))
      (by rw [hcoe, middle_points]; exact hD) continuousOn_const]
  have e : ∀ z : ℂ, -Complex.I * ((s : ℂ) * z + ((-y : ℝ) : ℂ)) = spin s y z := fun z => by unfold spin; push_cast; ring
  refine pull_congr (fun z _ => ?_) (fun z _ => ?_) h
  · show E I (spin s y z) = E I (-Complex.I * ((s : ℂ) * z + ((-y : ℝ) : ℂ)))
    rw [e]
  · simp only [e]; ring

end IGBlueprint.Lib.N79_1PosSta
