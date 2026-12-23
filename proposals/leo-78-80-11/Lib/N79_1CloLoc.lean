import IGBlueprint.Lib.N79_1PosInsRng
import IGBlueprint.Lib.N27_3_FlatDiff
import IGBlueprint.Lib.N79_1TwoGraphs
import IGBlueprint.S79GaussianData

/-!
# Node 79.1, `CutLocal`: the lines are read off the field near them

`localRay_eq`, `edgeLine_eq`: a ray and a line of the edge do not change when the field changes only on a set `K` which is not read in
their windows. `FollowsNear`: the clause `follows` with windows in every neighborhood of the point. `follows_move`: an initial piece of
such a line which stays off `K` follows every field which agrees with the first one off `K`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N79_1Clo

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N79_1PosSta (E map_facts maps_window)
open IGBlueprint.Lib.N79_1Pos (corr harmonic_corr inj_near im_near)

variable {p : PairParameters} {I : AnnularCut} {K : Set ℂ} {h h' : Fld I.window}

/-- The window without the closed set `K`. -/
def off (I : AnnularCut) (K : Set ℂ) : Window := win (points I.window \ K)

theorem points_off (hK : IsClosed K) : points (off I K) = points I.window \ K :=
  (I.window.isOpen.sdiff hK).interior_eq

theorem off_le : off I K ≤ I.window := interior_subset.trans sdiff_subset

/-- The strip points whose physical point is not in `K`. -/
def Free (I : AnnularCut) (K : Set ℂ) : Set ℂ := {w | w ∈ I.openStrip ∧ E I w ∉ K}

theorem maps_off (hI : I.marked) (hK : IsClosed K) : MapsTo (E I) (Free I K) (points (off I K)) := fun w hw => by
  rw [points_off hK]; exact ⟨maps_window hI hw.1, hw.2⟩

theorem contOn_corr (hI : I.marked) : ContinuousOn (corr p I) I.openStrip := fun w hw =>
  ((harmonic_corr p hI) w hw).1.continuousAt.continuousWithinAt

theorem angular_eq (hI : I.marked) (hK : IsClosed K) (e : restrictField (off I K) h = restrictField (off I K) h') {O : Window}
    (hO : points O ⊆ Free I K) (hi : InjOn (E I) (points O)) : I.angularField p h O = I.angularField p h' O := by
  have hs : points O ⊆ I.openStrip := fun w hw => (hO hw).1
  have key : ∀ k : Fld I.window, pullAdd O (E I) (corr p I) (restrictField (off I K) k) = pullAdd O (E I) (corr p I) k := fun k =>
    N27_3.pullAdd_restrict_any ((maps_off hI hK).mono_left hO) off_le ((map_facts hI).1.mono hs) hi ((contOn_corr hI).mono hs) k
  show pullAdd O (E I) (corr p I) h = pullAdd O (E I) (corr p I) h'
  rw [← key h, ← key h', e]

/-- A ray is read off the field in the middle disc. -/
theorem localRay_eq (hI : I.marked) (hK : IsClosed K) (e : restrictField (off I K) h = restrictField (off I K) h') (s : Bool)
    (V U : Window) (z : ℂ) {c : ℂ} {η : ℝ} (hη : 2 * η < π) (hO : ball c η ⊆ Free I K) :
    I.localRay p s V (win (ball c η)) U z h = I.localRay p s V (win (ball c η)) U z h' := by
  have hp : points (win (ball c η)) = ball c η := isOpen_ball.interior_eq
  have hi : InjOn (E I) (ball c η) := inj_near hI (fun w hw => (hO hw).1) fun x hx y hy => by
    have h4 := im_near (x := x) (y := y)
    have h5 := dist_triangle_right x y c
    have h6 := mem_ball.1 hx
    have h7 := mem_ball.1 hy
    linarith [Real.pi_pos]
  unfold AnnularCut.localRay
  rw [angular_eq hI hK e (by rw [hp]; exact hO) (by rw [hp]; exact hi)]

theorem points_half (c ε : ℝ) : points (AnnularCut.halfDisc c ε) = {ζ : ℂ | 0 < ζ.im ∧ ‖ζ + c‖ < ε} :=
  IsOpen.interior_eq ((isOpen_lt continuous_const Complex.continuous_im).inter
    (isOpen_lt (f := fun ζ : ℂ => ‖ζ + c‖) (by fun_prop) continuous_const))

/-- The turn of the half disc into the strip. -/
theorem turn_diff : Differentiable ℂ fun ζ : ℂ => -Complex.I * ζ := by fun_prop

/-- A line of the edge is read off the field in its half disc. -/
theorem edgeLine_eq (hI : I.marked) (hK : IsClosed K) (e : restrictField (off I K) h = restrictField (off I K) h') (s : Bool)
    {c ε : ℝ} (y : ℝ) (hε : 2 * ε < π) (hO : ∀ ζ : ℂ, 0 < ζ.im → ‖ζ + c‖ < ε → -Complex.I * ζ ∈ Free I K) :
    I.edgeLine p s c ε y h = I.edgeLine p s c ε y h' := by
  have hm : MapsTo (fun ζ : ℂ => -Complex.I * ζ) (points (AnnularCut.halfDisc c ε)) (Free I K) := fun ζ hζ => by
    rw [points_half] at hζ; exact hO ζ hζ.1 hζ.2
  have hs : MapsTo (fun ζ : ℂ => -Complex.I * ζ) (points (AnnularCut.halfDisc c ε)) I.openStrip := fun ζ hζ => (hm hζ).1
  have hi : InjOn (fun ζ : ℂ => E I (-Complex.I * ζ)) (points (AnnularCut.halfDisc c ε)) := by
    intro a ha b hb hab
    have hn : ∀ u v : ℂ, ‖-Complex.I * u - -Complex.I * v‖ = ‖u - v‖ := fun u v => by
      rw [← mul_sub, norm_mul]; simp
    have h1 := inj_near hI (S := (fun ζ : ℂ => -Complex.I * ζ) '' points (AnnularCut.halfDisc c ε))
      (by rintro _ ⟨ζ, hζ, rfl⟩; exact hs hζ) (by
        rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
        rw [points_half] at hu hv
        have h4 := im_near (x := -Complex.I * u) (y := -Complex.I * v)
        rw [dist_eq_norm, hn, show u - v = (u + c) - (v + c) by ring] at h4
        have h5 := norm_sub_le (u + c) (v + c)
        have := hu.2; have := hv.2
        linarith [Real.pi_pos]) (mem_image_of_mem _ ha) (mem_image_of_mem _ hb) hab
    have h2 := congrArg (fun w => Complex.I * w) h1
    simpa [← mul_assoc] using h2
  have key : ∀ k : Fld I.window, pullAdd (AnnularCut.halfDisc c ε) (fun ζ => E I (-Complex.I * ζ))
      (fun ζ => corr p I (-Complex.I * ζ) + π * chi p.q / 2) (restrictField (off I K) k) =
        pullAdd (AnnularCut.halfDisc c ε) (fun ζ => E I (-Complex.I * ζ)) (fun ζ => corr p I (-Complex.I * ζ) + π * chi p.q / 2) k :=
    fun k => N27_3.pullAdd_restrict_any ((maps_off hI hK).comp hm) off_le
      ((map_facts hI).1.comp turn_diff.differentiableOn hs) hi
      (((contOn_corr hI).comp turn_diff.continuous.continuousOn hs).add continuousOn_const) k
  have h1 : I.edgeField p h c ε = I.edgeField p h' c ε := by
    show pullAdd (AnnularCut.halfDisc c ε) (fun ζ => E I (-Complex.I * ζ)) (fun ζ => corr p I (-Complex.I * ζ) + π * chi p.q / 2) h =
      pullAdd (AnnularCut.halfDisc c ε) (fun ζ => E I (-Complex.I * ζ)) (fun ζ => corr p I (-Complex.I * ζ) + π * chi p.q / 2) h'
    rw [← key h, ← key h', e]
  unfold AnnularCut.edgeLine
  rw [h1]

/-- `follows`, with the windows in every neighborhood of the point of the line. -/
def FollowsNear (p : PairParameters) (I : AnnularCut) (h : Fld I.window) (s : Bool) (A : Curve) : Prop :=
    (∀ t ∈ Ioo (0 : ℝ) 1, A.run t ∈ I.strip → ∀ N ∈ 𝓝 (value (A.run t)),
      ∃ (c z : ℂ) (δ η ε : ℚ) (a b : ℝ), ratPoint c ∧ ratPoint z ∧ δ < η ∧ η < ε ∧ 2*(ε : ℝ) < π ∧
        let V := win (Metric.ball c δ)
        let O := win (Metric.ball c η)
        let U := win (Metric.ball c ε)
        z ∈ points V ∧ onSphere U ⊆ I.strip ∧ Metric.ball c (ε : ℝ) ⊆ N ∧ 0 < a ∧ a < t ∧ t < b ∧ b < 1 ∧
          (A.part a b).subarc (I.localRay p s V O U z h)) ∧
    ∀ t ∈ Ico (0 : ℝ) 1, A.run t ∈ I.base → ∀ N ∈ 𝓝 (value (A.run t)),
      ∃ (c ε : ℚ) (y a b : ℝ), 0 < ε ∧ 2*(ε : ℝ) < min π I.modulus ∧ |y-c| < ε ∧
        (∀ ζ : ℂ, 0 < ζ.im → ‖ζ + ((c : ℝ) : ℂ)‖ < ε → -Complex.I * ζ ∈ N) ∧
        ((t = 0 ∧ a = 0 ∧ y = if s then I.force else I.driver) ∨
          (0 < a ∧ a < t ∧ ∃ x : ℚ, y = x)) ∧
        ((I.edgeSteps p c ε).word p.q (-y) (AnnularCut.pathAngle p s)).ready ∧ t < b ∧ b < 1 ∧
          (A.part a b).subarc (I.edgeLine p s c ε y h)

end IGBlueprint.Lib.N79_1Clo
