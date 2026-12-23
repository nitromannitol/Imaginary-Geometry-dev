import IGBlueprint.Lib.N79_1PosInsDsk
import IGBlueprint.Lib.N79_1PosInsLoc
import IGBlueprint.Lib.N79_1PosStaCut

/-!
# `InsideStep`: two rays of the strip field do not branch

`ae_apart`: two rays `I.localRay` of one line `j`, in two small discs of the strip, for the field of the marked cut `I`.
No band here.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N79_1Pos

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N79_1PosSta (map_facts maps_window turn_facts greenian_window harmonic_mean E)

variable {p : PairParameters} {I : AnnularCut}

/-- The correction of the angle in the strip. -/
def corr (p : PairParameters) (I : AnnularCut) (w : ℂ) : ℝ := -AnnularCut.γ p * (I.diskLift w).im - chi p.q * I.diskTurn w

theorem harmonic_corr (p : PairParameters) (hI : I.marked) : Harmonic I.openStrip (corr p I) := by
  obtain ⟨-, h2, h3, -⟩ := turn_facts hI
  exact (h2.const_smul (c := -AnnularCut.γ p)).sub (h3.const_smul (c := chi p.q))

/-- Points of the strip at distance less than one turn have different physical points. -/
theorem inj_near (hI : I.marked) {S : Set ℂ} (hS : S ⊆ I.openStrip) (hd : ∀ x ∈ S, ∀ y ∈ S, |x.im - y.im| < 2 * π) : InjOn (E I) S := by
  intro x hx y hy h
  obtain ⟨j, hj⟩ := (map_facts hI).2.1 x (hS hx) y (hS hy) h
  have h1 := hd y hy x hx
  have h2 : y.im - x.im = j * (2 * π) := by rw [hj]; simp
  rw [h2, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * π)] at h1
  have h3 : |(j:ℝ)| < 1 := by
    by_contra h
    exact absurd h1 (not_lt.2 (le_mul_of_one_le_left (by positivity) (not_lt.1 h)))
  have h4 : j = 0 := by
    have h5 : |j| < 1 := by exact_mod_cast h3
    exact Int.abs_lt_one_iff.1 h5
  rw [hj, h4]; simp

theorem im_near {x y : ℂ} : |x.im - y.im| ≤ dist x y := by
  rw [← Complex.sub_im, dist_eq_norm]; exact Complex.abs_im_le_norm _

/-- **Two rays of one line.** -/
theorem ae_apart (hp : p.good) (hI : I.marked) (j : Bool) {c z c' z' : ℂ} {δ η ε δ' η' ε' : ℝ} (hz : z ∈ ball c δ) (h1 : δ < η)
    (h2 : η < ε) (h3 : 2 * ε < π) (hU : ball c ε ⊆ I.openStrip) (hz' : z' ∈ ball c' δ') (h1' : δ' < η') (h2' : η' < ε') (h3' : 2 * ε' < π)
    (hU' : ball c' ε' ⊆ I.openStrip) :
    ∀ᵐ h ∂I.gaussian p, ApartRays (I.localRay p j (win (ball c δ)) (win (ball c η)) (win (ball c ε)) z h)
      (I.localRay p j (win (ball c' δ')) (win (ball c' η')) (win (ball c' ε')) z' h) := by
  have hq : flowing p.q := hp.1
  have hball : ∀ (c : ℂ) (r : ℝ), 2 * r < π → ∀ x ∈ ball c r, ∀ y ∈ ball c r, |x.im - y.im| < 2 * π := fun c r hr x hx y hy => by
    have h4 := im_near (x := x) (y := y)
    have h5 := dist_triangle_right x y c
    have h6 := mem_ball.1 hx
    have h7 := mem_ball.1 hy
    linarith [Real.pi_pos]
  refine N79_1Angle.ae_noBranch_annulus hq (AnnularCut.pathAngle p j * chi p.q) (greenian_window hI).2 (β := corr p I) (φ := E I)
    (harmonic_mean p hI) hz h1 h2 hz' h1' h2' ((map_facts hI).1.mono hU) ((map_facts hI).1.mono hU')
    (inj_near hI hU (hball c ε h3)) (inj_near hI hU' (hball c' ε' h3')) ?_ ((maps_window hI).mono_left hU)
    ((maps_window hI).mono_left hU') (fun x hx => harmonic_corr p hI x (hU hx)) (fun x hx => harmonic_corr p hI x (hU' hx))
    (reads_epsilon hq hz h1 h2) (reads_epsilon hq hz' h1' h2')
  rintro ⟨u, hu, hu'⟩
  refine inj_near hI (union_subset hU hU') ?_
  have hu := mem_closedBall.1 hu
  have hu' := mem_closedBall.1 hu'
  have hx : ∀ x ∈ ball c ε ∪ ball c' ε', dist x u < π := by
    rintro x (hx | hx)
    · have h5 := dist_triangle_right x u c
      have h6 := mem_ball.1 hx
      linarith
    · have h5 := dist_triangle_right x u c'
      have h6 := mem_ball.1 hx
      linarith
  intro x hx1 y hy1
  have h4 := im_near (x := x) (y := y)
  have h5 := dist_triangle_right x y u
  linarith [hx x hx1, hx y hy1]

/-- **The disc ray of the field read in a window is the ray of the strip.** -/
theorem disc_strip (hq : flowing p.q) (hI : I.marked) (j : Bool) {V : Window} (hV : points V ⊆ I.openStrip) (hVi : InjOn (E I) (points V))
    {c z : ℂ} {δ η ε : ℝ} (hO : ball c η ⊆ points V) (h : Fld I.window) :
    discRay p.q c z δ η ε (stripRead p I j V h) =
      I.localRay p j (win (ball c δ)) (win (ball c η)) (win (ball c ε)) z h := by
  have hOV : win (ball c η) ≤ V := by
    change points _ ⊆ points _
    rw [N79_1.points_disc]; exact hO
  have hχ : chi p.q ≠ 0 := (N43_1Fin.chi_pos hq).ne'
  have e1 : AnnularCut.pathAngle p j * chi p.q = turn p j := by
    unfold AnnularCut.pathAngle turn
    split_ifs
    · field_simp
    · ring
  have e2 : restrictField (win (ball c η)) (stripRead p I j V h) = shift (I.angularField p h (win (ball c η))) (turn p j) := by
    unfold stripRead
    rw [N29_12Fin.restrict_shift hOV]
    congr 1
    exact N21_2.restrictField_pullAdd hOV ((map_facts hI).1.mono hV) hVi ((maps_window hI).mono_left hV)
      ((N25_2.continuousOn_of_harmonic (harmonic_corr p hI)).mono hV) h
  unfold discRay AnnularCut.localRay
  rw [e2, e1, N43_1Fin.move_const (fun v hv => N25_1Fin.mem_around.1 hv) _ (turn p j)]
  rfl

end IGBlueprint.Lib.N79_1Pos
