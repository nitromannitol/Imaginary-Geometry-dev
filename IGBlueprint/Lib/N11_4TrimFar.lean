import IGBlueprint.Lib.N11_4TrimAlt
import IGBlueprint.Lib.N11_4TrimWord
import IGBlueprint.Lib.N11_4TrimCut
import IGBlueprint.Lib.N27_4_ArcRead
import IGBlueprint.Lib.N62_6FinGlu

/-!
# Node 11.4: the alternative chord with the far weights at the trimmed record

`farAlt` on the chart of the closed-up trimmed record is a good chord, it starts where the chord of
the path starts and it aims where the gates of the far end are.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Complex Function

namespace IGBlueprint.Lib.N11_4

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4F
  IGBlueprint.Lib.N11_4BorelChart

variable {J₀ J₁ : Junction} {κ : Shape} {ρ : Side → Sph → ℝ} {q₀ r₁ : Side → ℝ} {N : ℕ}
  {Φ : MidRec → SphereMap} {x₀ : MidChord} {R : Curve} {z : MidRec}

theorem farAlt_good
    (h : Normal (trimU J₀ J₁ κ x₀ R z) (midTip J₀ J₁ κ z) (J₀.e.turn (pt 0)) (J₁.e.turn (pt 0))
      (Φ z))
    (hV : IsRegion (dilation (Real.exp (-midS J₁ κ z)) '' trimU J₀ J₁ κ x₀ R z))
    (hw : (farAlt J₀ J₁ κ ρ q₀ r₁ N Φ z).w.ready) :
    (farAlt J₀ J₁ κ ρ q₀ r₁ N Φ z).good ∧
      (farAlt J₀ J₁ κ ρ q₀ r₁ N Φ z).region =
        dilation (Real.exp (-midS J₁ κ z)) '' trimU J₀ J₁ κ x₀ R z := by
  have hU := trimU_subset J₀ J₁ κ x₀ R z
  have hE : Extended (farAlt J₀ J₁ κ ρ q₀ r₁ N Φ z).f half
      (dilation (Real.exp (-midS J₁ κ z)) '' trimU J₀ J₁ κ x₀ R z) :=
    extended_dilation (Real.exp_pos _) hU h.1 hV
  have e : (farAlt J₀ J₁ κ ρ q₀ r₁ N Φ z).region =
      dilation (Real.exp (-midS J₁ κ z)) '' trimU J₀ J₁ κ x₀ R z := hE.1.2.2.1.image_eq
  refine ⟨⟨hw, e ▸ hE, ?_⟩, e⟩
  rw [e]
  rintro _ ⟨p, hp, rfl⟩
  exact (dilation_exp_mem_half _ _).2 (hU hp)

theorem dilation_dilation (a b : ℝ) (p : Sph) :
    dilation a (dilation b p) = dilation (a * b) p := by
  induction p using OnePoint.rec with
  | infty => rfl
  | coe v =>
    show (((a : ℂ) * ((b : ℂ) * v) : ℂ) : Sph) = ((((a * b : ℝ) : ℂ) * v : ℂ) : Sph)
    push_cast
    rw [mul_assoc]

theorem dilation_turn_zero (a : ℝ) (e : End) : dilation a (e.turn (pt 0)) = e.turn (pt 0) := by
  cases e
  · show (((a : ℂ) * 0 : ℂ) : Sph) = ((0 : ℂ) : Sph)
    rw [mul_zero]
  · have h : exchange (pt 0) = pole := N6_3.exchange_zero
    show dilation a (exchange (pt 0)) = exchange (pt 0)
    rw [h]
    rfl

/-- The crossing of the box ends where the chord ends. -/
theorem finish_crossing (B : EndBox) (c : Curve) : (B.crossing c).finish = (B.toW c).finish := by
  show ((B.toW c).rev.through B.v).rev.finish = _
  have h1 : ∀ a : Curve, a.rev.finish = a.start := fun a => N1_1J.part_finish a 1 0
  have h2 : ∀ a : Curve, a.rev.start = a.finish := fun a => N1_1J.part_start a 1 0
  rw [h1, N27_4.start_through_eq, h2]

/-- The recorded tip, read at the far end, is the point at which the chord of the path starts. -/
theorem launch_trim {x : MidChord} {r₀ r₁' : Side → ℝ} {N₀ : ℕ} {B₀ : ℝ} {ρ' : Side → Sph → ℝ}
    (ok : x.OK J₀ J₁ κ r₀ r₁' ρ' N₀ B₀) :
    dilation (Real.exp (-midS J₁ κ (trim J₀ J₁ κ x))) (midTip J₀ J₁ κ (trim J₀ J₁ κ x))
      = x.d.launch := by
  have hc : (x.cross J₀ κ).finish = (x.past J₀ κ).finish := by
    show ((J₀.box κ).F.box.crossing (x.past J₀ κ)).finish = _
    rw [finish_crossing]
    exact congrArg Curve.finish ok.front.1.symm
  have hp : (x.past J₀ κ).finish
      = dilation (Real.exp (-(J₀.e.sign * x.height₀ J₀ κ))) x.P.finish :=
    N62_6Fin.finish_map' (N17_2Rev.continuous_dilation (Real.exp_pos _)).continuousOn
  have he : Real.exp (-midS J₁ κ (trim J₀ J₁ κ x))
      * Real.exp (midT J₀ J₁ κ (trim J₀ J₁ κ x)) = Real.exp (J₀.e.sign * x.height₀ J₀ κ) := by
    rw [← Real.exp_add]
    congr 1
    show -midS J₁ κ (trim J₀ J₁ κ x)
      + (J₀.e.sign * (x.D₀ + (J₀.box κ).off) + midS J₁ κ (trim J₀ J₁ κ x))
        = J₀.e.sign * (x.D₀ + (J₀.box κ).off)
    ring
  show dilation _ (dilation (Real.exp (midT J₀ J₁ κ (trim J₀ J₁ κ x))) (x.cross J₀ κ).finish) = _
  rw [hc, hp, dilation_dilation, dilation_dilation, he, ← Real.exp_add, add_neg_cancel,
    Real.exp_zero, ok.tip]
  induction x.P.finish using OnePoint.rec with
  | infty => rfl
  | coe v =>
    show (((1 : ℝ) : ℂ) * v : Sph) = ((v : ℂ) : Sph)
    rw [Complex.ofReal_one, one_mul]

/-- `start₁` and `goal₁` of the corrected first gates. -/
theorem farAlt_start_goal {x : MidChord} {r₀ r₁' : Side → ℝ} {N₀ : ℕ} {B₀ : ℝ}
    {ρ' : Side → Sph → ℝ} (ok : x.OK J₀ J₁ κ r₀ r₁' ρ' N₀ B₀)
    (h : Normal (trimU J₀ J₁ κ x₀ R (trim J₀ J₁ κ x)) (midTip J₀ J₁ κ (trim J₀ J₁ κ x))
      (J₀.e.turn (pt 0)) (J₁.e.turn (pt 0)) (Φ (trim J₀ J₁ κ x))) :
    (farAlt J₀ J₁ κ ρ q₀ r₁ N Φ (trim J₀ J₁ κ x)).launch = x.d.launch ∧
      (farAlt J₀ J₁ κ ρ q₀ r₁ N Φ (trim J₀ J₁ κ x)).goal = J₁.e.turn (pt 0) := by
  refine ⟨?_, ?_⟩
  · show dilation _ (Φ (trim J₀ J₁ κ x) (pt 0)) = _
    rw [h.2.1]
    exact launch_trim ok
  · show dilation _ (Φ (trim J₀ J₁ κ x) pole) = _
    rw [h.2.2.2]
    exact dilation_turn_zero _ _

end IGBlueprint.Lib.N11_4
