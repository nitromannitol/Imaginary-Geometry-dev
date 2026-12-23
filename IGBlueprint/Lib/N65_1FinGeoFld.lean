import IGBlueprint.Lib.N65_1FinFol
import IGBlueprint.Lib.N59_1FinFld
import IGBlueprint.Lib.N63_6FinFld

/-!
# Node 65.1, `GeoStep`: the fields in the two charts agree up to a constant (`chart_field`)
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N65_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N27_4Fin (Plate zipMap zipArg)
open IGBlueprint.Lib.N42_1Fin (Reg Conf)
open IGBlueprint.Lib.N63_6Fin (Sym)

/-- **The fields in two charts with the same image agree up to a constant**, which does not depend on the field. -/
theorem chart_field {fA fB : ℂ → ℂ} {θA θB : ℂ → ℝ} (hA : Conf fA) (hAl : Lift H fA θA) (hB : Plate fB θB) {E θ₀ : ℂ → ℂ} (S : Sym E θ₀)
    {y₀ ρ₁ p₀ : ℝ} (hρ : 0 < ρ₁) (he : ∀ z ∈ ball (0:ℂ) 1, 0 ≤ z.im → fA (y₀ + ρ₁ * z) = fB (p₀ + E z)) (χ : ℝ) (g : HField) (c : ℝ) :
    ∃ e : ℝ, coordField (hCap 1) (fun z => (y₀:ℂ) + ρ₁ * z) (fun _ => 0) χ (coordField hWin fA θA χ (shift g c)) =
      coordField (hCap 1) (fun z => (p₀:ℂ) + E z) (fun z => (θ₀ z).im) χ (shift (coordField hWin fB θB χ g) e) := by
  have hpt : points (hCap 1) = halfDisk 1 := N6_3Arg.points_hCap 1
  have hHb : ∀ z ∈ points (hCap 1), z ∈ ball (0:ℂ) 1 ∧ 0 < z.im := fun z hz => by rw [hpt] at hz; exact ⟨hz.2, hz.1⟩
  have hr : (ρ₁:ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  -- the affine map
  have a1 : DifferentiableOn ℂ (fun z => (y₀:ℂ) + ρ₁ * z) (points (hCap 1)) := by fun_prop
  have a2 : InjOn (fun z => (y₀:ℂ) + ρ₁ * z) (points (hCap 1)) := fun z _ w _ e => mul_left_cancel₀ hr (add_left_cancel e)
  have a3 : MapsTo (fun z => (y₀:ℂ) + ρ₁ * z) (points (hCap 1)) (points hWin) := fun z hz => by
    show 0 < ((y₀:ℂ) + ρ₁ * z).im
    rw [Complex.add_im, Complex.ofReal_im, zero_add, Complex.im_ofReal_mul]; exact mul_pos hρ (hHb z hz).2
  -- the chart
  have b1 : DifferentiableOn ℂ (fun z => (p₀:ℂ) + E z) (points (hCap 1)) := (S.hol.mono (t := ball 0 1) (s := points (hCap 1)) fun z hz => (hHb z hz).1).const_add _
  have b2 : InjOn (fun z => (p₀:ℂ) + E z) (points (hCap 1)) := fun z hz w hw e => S.inj (hHb z hz).1 (hHb w hw).1 (add_left_cancel e)
  have b3 : MapsTo (fun z => (p₀:ℂ) + E z) (points (hCap 1)) (points hWin) := fun z hz => by
    show 0 < ((p₀:ℂ) + E z).im
    rw [Complex.add_im, Complex.ofReal_im, zero_add]; exact S.maps ⟨(hHb z hz).2, (hHb z hz).1⟩
  have b4 : Lift (points (hCap 1)) E fun z => (θ₀ z).im := hpt ▸ S.lift
  -- the two lifts of the common map
  have hB' : Conf fB := ⟨hB.hol, hB.inj, hB.up⟩
  have q1 : DifferentiableOn ℂ (fun z => fA (y₀ + ρ₁ * z)) (points (hCap 1)) := hA.hol.comp a1 a3
  have q2 : InjOn (fun z => fA (y₀ + ρ₁ * z)) (points (hCap 1)) := hA.inj.comp a2 a3
  have q3 : MapsTo (fun z => fA (y₀ + ρ₁ * z)) (points (hCap 1)) (points hWin) := hA.maps.comp a3
  have heq : EqOn (fB ∘ fun z => (p₀:ℂ) + E z) (fun z => fA (y₀ + ρ₁ * z)) (points (hCap 1)) := fun z hz =>
    (he z (hHb z hz).1 (hHb z hz).2.le).symm
  have hop : IsOpen (points (hCap 1)) := (hCap 1).isOpen
  have l1 : Lift (points (hCap 1)) (fun z => fA (y₀ + ρ₁ * z)) fun z => θA (y₀ + ρ₁ * z) + 0 := by
    refine ⟨((hAl.1.comp a1.continuousOn a3)).add continuousOn_const, fun z hz => ?_⟩
    have h1 : HasDerivAt (fun z : ℂ => (y₀:ℂ) + ρ₁ * z) (ρ₁:ℂ) z := by
      simpa using ((hasDerivAt_id z).const_mul (ρ₁:ℂ)).const_add (y₀:ℂ)
    have h2 := (hA.hol.differentiableAt (N59_2Fin.isOpen_uh.mem_nhds (a3 hz))).hasDerivAt.comp z h1
    rw [show (fun z => fA (y₀ + ρ₁ * z)) = fA ∘ fun z => (y₀:ℂ) + ρ₁ * z from rfl, h2.deriv]
    show ArgOf (θA (y₀ + ρ₁ * z) + 0) (deriv fA (y₀ + ρ₁ * z) * ρ₁)
    rw [add_zero]
    obtain ⟨h3, h4⟩ := hAl.2 _ (a3 hz)
    refine ⟨mul_ne_zero h3 hr, ?_⟩
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ]
    push_cast
    rw [mul_right_comm, ← h4]
  have l2 : Lift (points (hCap 1)) (fun z => fA (y₀ + ρ₁ * z)) fun z => θB (p₀ + E z) + (θ₀ z).im := by
    refine ⟨(hB.lift.1.comp b1.continuousOn b3).add b4.1, fun z hz => ?_⟩
    have h1 := ((S.hol.differentiableAt (isOpen_ball.mem_nhds (hHb z hz).1)).hasDerivAt).const_add (p₀:ℂ)
    have h2 := (hB.hol.differentiableAt (N59_2Fin.isOpen_uh.mem_nhds (b3 hz))).hasDerivAt.comp z h1
    have h3 : deriv (fun z => fA (y₀ + ρ₁ * z)) z = deriv fB (p₀ + E z) * deriv E z := by
      rw [← h2.deriv]; exact ((heq.eventuallyEq_of_mem (hop.mem_nhds hz)).deriv_eq).symm
    rw [h3]
    show ArgOf (θB (p₀ + E z) + (θ₀ z).im) (deriv fB (p₀ + E z) * deriv E z)
    obtain ⟨h4, h5⟩ := hB.lift.2 _ (b3 hz)
    obtain ⟨h6, h7⟩ := b4.2 z hz
    refine ⟨mul_ne_zero h4 h6, ?_⟩
    have h8 : cis (θB (p₀ + E z) + (θ₀ z).im) = cis (θB (p₀ + E z)) * cis ((θ₀ z).im) := by
      unfold cis; rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [norm_mul, h8]
    push_cast
    calc deriv fB (p₀ + E z) * deriv E z = ((‖deriv fB (p₀ + E z)‖ : ℂ) * cis (θB (p₀ + E z))) * ((‖deriv E z‖ : ℂ) * cis ((θ₀ z).im)) := by
          rw [← h5, ← h7]
      _ = _ := by ring
  have hpre : IsPreconnected (points (hCap 1)) := hpt ▸
    ((convex_halfSpace_im_gt 0).inter (convex_ball (0:ℂ) 1)).isPreconnected
  have hne : (points (hCap 1)).Nonempty := ⟨Complex.I / 2, by
    rw [hpt]
    refine ⟨?_, ?_⟩
    · show 0 < (Complex.I / 2).im; simp
    · rw [mem_ball_zero_iff]; norm_num⟩
  obtain ⟨κ, hκ⟩ := two_lift (U := hWin) hpre hne q1 q2 q3 l1 l2 χ
  obtain ⟨κ', hκ'⟩ := two_lift (U := hWin) hpre hne q1 q2 q3 l2 l2 χ
  refine ⟨c - κ + κ', ?_⟩
  have r1 := N14_1.coordField_comp_on (U := hWin) (V := hWin) (W := hCap 1) χ hA.hol hA.inj hA.maps hAl.1 a1 a2 a3 (continuousOn_const (c := (0:ℝ)))
    (j := fun z => fA (y₀ + ρ₁ * z)) (c := fun z => θA (y₀ + ρ₁ * z) + 0) (fun _ _ => rfl) (fun _ _ => rfl) (shift g c)
  have r2 := N14_1.coordField_comp_on (U := hWin) (V := hWin) (W := hCap 1) χ hB.hol hB.inj hB.up hB.lift.1 b1 b2 b3 b4.1
    (c := fun z => θB (p₀ + E z) + (θ₀ z).im) heq (fun _ _ => rfl) (shift g (c - κ + κ'))
  have r3 : coordField hWin fB θB χ (shift g (c - κ + κ')) = shift (coordField hWin fB θB χ g) (c - κ + κ') :=
    hB'.pull_shift (continuousOn_const.mul hB.lift.1) _ _
  rw [r1, ← r3, r2, hκ, hκ']
  congr 1; ring

/-- **The active field of a line** in terms of its extended zipper, composed with the chart before. -/
theorem active_field {w : Word} {a : Stage} (h : Reg w a) {t : ℝ≥0} (ht0 : 0 < t) (ht : (t : ℝ≥0∞) ≤ a.life) {f : ℂ → ℂ} {θ : ℂ → ℝ} (hp : Plate f θ)
    (k : ℝ) (g : HField) : coordField hWin (f ∘ zipMap a t) (fun z => θ (zipMap a t z) + zipArg a t z) (chi k) g =
      a.active k (coordField hWin f θ (chi k) g) t := by
  have h1 : ∀ g, coordField hWin (zipMap a t) (zipArg a t) (chi k) g = a.active k g t := fun g => by
    refine N4_6FieldRead.pullAdd_congr_on g (fun z hz => N27_4Fin.zip_eq h ht hz) fun z _ => ?_
    simp only [zipArg]; ring
  have hz := N27_4Fin.zip_plate h ht0 ht
  rw [← h1]
  exact (N14_1.coordField_comp_on (U := hWin) (V := hWin) (W := hWin) (chi k) hp.hol hp.inj hp.up hp.lift.1 hz.hol hz.inj hz.up hz.lift.1
    (fun _ _ => rfl) (fun _ _ => rfl) g).symm

end IGBlueprint.Lib.N65_1Fin
