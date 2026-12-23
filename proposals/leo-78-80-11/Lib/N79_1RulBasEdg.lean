import IGBlueprint.Lib.N79_1RulBasShf
import IGBlueprint.Lib.N79_1RulBasRep
import IGBlueprint.Lib.N79_1RulOrdDck
import IGBlueprint.Lib.N78_ReadAngle

/-!
# Step 1b of 79.1, `BaseStep`: the field of the edge one or more turns higher

`edgeField_turn`: the field in the half disc at the height `c + 2πm` is the field at the height `c`, shifted and lowered by `m r`. `edge_order`: so two lines
of the edge at heights which differ by turns are two lines of one half-plane field, and Theorem 1.5 (i) orders them.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N79_1RulBas

open IGBlueprint IGBlueprint.Lib IGBlueprint.AnnularCut InteractingSLE
open IGBlueprint.Lib.N79_1PosSta (edgeWord edgeSteps_spec halfDisc_eq mem_half E map_facts turn_facts edge_diff edge_inj in_strip angle_turn maps_window)
open IGBlueprint.Lib.N79_1Edge (halfBall rot halfD)
open IGBlueprint.Lib.N79_1Pos (turn)
open IGBlueprint.Lib.N79_1Clo (lineIn lineIn_spec ae_lineIn edge_transfer edgeLine_rot InHalf halfDisc_le line_geom)

attribute [-instance] curveTopology

variable {p : PairParameters} {I : AnnularCut} {c ε : ℝ}

theorem leftHeight_turn (p : PairParameters) (I : AnnularCut) (y : ℝ) (m : ℤ) : I.leftHeight p (y + fullTurn * m) = I.leftHeight p y - m * p.r := by
  have h2 : (0 : ℝ) < fullTurn := Real.two_pi_pos
  have hn : ⌊(y + fullTurn * m - I.driver) / fullTurn⌋ = ⌊(y - I.driver) / fullTurn⌋ + m := by
    rw [show (y + fullTurn * m - I.driver) / fullTurn = (y - I.driver) / fullTurn + m by field_simp; ring, Int.floor_add_intCast]
  unfold AnnularCut.leftHeight
  simp only [hn]
  have e : y + fullTurn * m - fullTurn * ((⌊(y - I.driver) / fullTurn⌋ + m : ℤ) : ℝ) = y - fullTurn * (⌊(y - I.driver) / fullTurn⌋ : ℝ) := by
    push_cast; ring
  rw [e]; push_cast; ring

/-- The data at a height which is `m` turns higher. -/
theorem steps_shifted (p : PairParameters) (I : AnnularCut) (c ε : ℝ) (m : ℤ) :
    Shifted (I.edgeSteps p c ε) (I.edgeSteps p (c + fullTurn * m) ε) (fullTurn * m) (-(m * p.r)) := by
  intro x h1 h2
  rw [(edgeSteps_spec p I _ ε).2 x h1, (edgeSteps_spec p I c ε).2 _ h2]
  have e : max (c + fullTurn * m - 2 * ε) (min (c + fullTurn * m + 2 * ε) (-x)) =
      max (c - 2 * ε) (min (c + 2 * ε) (-(x + fullTurn * m))) + fullTurn * m := by
    rw [← max_add_add_right, ← min_add_add_right]
    congr 1
    · ring
    · congr 1 <;> ring
  rw [e, leftHeight_turn]; ring

theorem lift_turn (hI : I.marked) (n : ℤ) {w : ℂ} (hw : w ∈ I.openStrip) : (I.diskLift (deck n w)).im = (I.diskLift w).im + fullTurn * n ∧
    I.diskTurn (deck n w) = I.diskTurn w := by
  obtain ⟨t1, -, -, t4⟩ := turn_facts hI
  have h0 : ∀ v : ℂ, ∀ k : ℤ, (deck k v).im = v.im + fullTurn * k := fun v k => by simp [deck]
  have h1 := I.periodic_deck (f := fun v => (I.diskLift v).im - v.im) (fun z hz => by
    simp only [t1 z hz, h0]; ring) n hw
  refine ⟨?_, I.periodic_deck (f := I.diskTurn) t4 n hw⟩
  have h2 : (I.diskLift (deck n w)).im - (deck n w).im = (I.diskLift w).im - w.im := h1
  rw [h0] at h2; linarith

theorem disc_maps (c ε t : ℝ) : MapsTo (fun z : ℂ => z + (t : ℂ)) (points (halfDisc (c + t) ε)) (points (halfDisc c ε)) := fun z hz => by
  rw [halfDisc_eq, mem_half] at hz ⊢
  refine ⟨?_, by simpa using hz.2⟩
  have e : z + (t : ℂ) - ((-c : ℝ) : ℂ) = z - ((-(c + t) : ℝ) : ℂ) := by push_cast; ring
  rw [e]; exact hz.1

/-- The field in the half disc, read `t` higher. -/
def turnDisc (c ε t e : ℝ) : Fld (halfDisc c ε) → Fld (halfDisc (c + t) ε) := pullAdd (halfDisc (c + t) ε) (fun z => z + (t : ℂ)) fun _ => e

/-- **The field of the edge `m` turns higher.** -/
theorem edgeField_turn (hI : I.marked) (hε : 2 * ε < min π I.modulus) (h0 : 0 < ε) (m : ℤ) (h : Fld I.window) :
    I.edgeField p h (c + fullTurn * m) ε = turnDisc c ε (fullTurn * m) (-(m * p.r)) (I.edgeField p h c ε) := by
  have hm : 2 * ε < I.modulus := hε.trans_le (min_le_right _ _)
  have hball : points (halfDisc c ε) ⊆ points (halfBall (-c) (2 * ε)) := fun z hz => by
    rw [halfDisc_eq] at hz
    rw [mem_half] at hz ⊢
    exact ⟨by linarith [hz.1], hz.2⟩
  have hang : ContinuousOn (fun w => -γ p*(I.diskLift w).im-chi p.q*I.diskTurn w) I.openStrip := fun w hw =>
    ((I.angle_of_harmonic p (turn_facts hI).2.1 (turn_facts hI).2.2.1) w hw).1.continuousAt.continuousWithinAt
  have hst : ∀ z ∈ points (halfDisc (c + fullTurn * m) ε), -Complex.I * (z + ((fullTurn * m : ℝ) : ℂ)) ∈ I.openStrip := fun z hz =>
    in_strip hm (hball (disc_maps c ε _ hz))
  have hdk : ∀ z : ℂ, deck m (-Complex.I * (z + ((fullTurn * m : ℝ) : ℂ))) = -Complex.I * z := fun z => by
    unfold deck; push_cast; ring
  symm
  unfold turnDisc
  refine (N4_6FieldCompose.pullAdd_comp (U := I.window) (f := fun ζ => E I (-Complex.I*ζ))
    (a := fun ζ => -γ p*(I.diskLift (-Complex.I*ζ)).im-chi p.q*I.diskTurn (-Complex.I*ζ)+π*chi p.q/2)
    ((edge_diff hI hm).mono hball) ((edge_inj hI hε).mono hball)
    (fun ζ hζ => maps_window hI (in_strip hm (hball hζ)))
    ((hang.comp (by fun_prop) fun ζ hζ => in_strip hm (hball hζ)).add continuousOn_const) (add_diff _ _) (add_inj _ _) (disc_maps c ε _) continuousOn_const h).trans ?_
  refine N79_1PosSta.pull_congr (fun z hz => ?_) (fun z hz => ?_) h
  · show value (I.logPoint (-Complex.I * (z + ((fullTurn * m : ℝ) : ℂ)))) = value (I.logPoint (-Complex.I * z))
    rw [← I.logPoint_deck m (-Complex.I * (z + ((fullTurn * m : ℝ) : ℂ))), hdk]
  · obtain ⟨a1, a2⟩ := lift_turn hI m (hst z hz)
    rw [hdk] at a1 a2
    show -γ p*(I.diskLift (-Complex.I * (z + ((fullTurn * m : ℝ) : ℂ)))).im-chi p.q*I.diskTurn (-Complex.I * (z + ((fullTurn * m : ℝ) : ℂ)))+π*chi p.q/2 + -(m * p.r) =
      -γ p*(I.diskLift (-Complex.I*z)).im-chi p.q*I.diskTurn (-Complex.I*z)+π*chi p.q/2
    rw [a1, a2]
    have h2 : fullTurn ≠ 0 := Real.two_pi_pos.ne'
    have : γ p * (fullTurn * m) = m * p.r := by unfold γ; field_simp
    linear_combination this

/-- The same for a field of the half-plane. -/
theorem restrict_turn (c ε t e : ℝ) (g : HField) :
    restrictField (halfDisc (c + t) ε) (shiftField t e g) = turnDisc c ε t e (restrictField (halfDisc c ε) g) := by
  have hle : MapsTo (fun z : ℂ => z) (points (halfDisc (c + t) ε)) (points hWin) := halfDisc_le (c + t) ε
  have h1 : turnDisc c ε t e (restrictField (halfDisc c ε) g) = pullAdd (halfDisc (c + t) ε) (fun z => z + (t : ℂ)) (fun _ => e) g :=
    N27_3.pullAdd_restrict_any (disc_maps c ε t) (halfDisc_le c ε) (add_diff t _) (add_inj t _) continuousOn_const g
  rw [h1, ← N21_2.pullAdd_id_restrict (halfDisc_le (c + t) ε)]
  unfold shiftField
  refine (N4_6FieldCompose.pullAdd_comp (add_diff t _) (add_inj t _) (add_maps t) continuousOn_const differentiableOn_id (injOn_id _) hle
    continuousOn_const g).trans ?_
  exact N79_1PosSta.pull_congr (fun z _ => rfl) (fun z _ => add_zero _) g

end IGBlueprint.Lib.N79_1RulBas
