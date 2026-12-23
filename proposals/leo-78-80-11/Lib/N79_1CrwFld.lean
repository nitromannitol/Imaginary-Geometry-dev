import IGBlueprint.Lib.N79_1FedCrtFld
import IGBlueprint.Lib.N79_1StyCpl
import IGBlueprint.Lib.N79_1FedSnfSft

/-!
# Second line of node 79.1, `CopyRootAt`: the almost sure facts for the half-plane field

The facts of `N79_1FedCrtFld` for the data `stepsAt s₀`, the data of the edge plus the angle of the line `s₀`. `line_shiftS`: a line of these data is a line of the edge with the
angle `pathAngle p s₀` more. `bare`: the field of the edge, without this constant. `turned_lineS`: the line of the edge some turns higher. `Facts`, `ae_facts`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N79_1Crw

open IGBlueprint IGBlueprint.Lib IGBlueprint.AnnularCut IGBlueprint.Lib.N79_1Fed InteractingSLE InteractingSLE.Supp9B
open IGBlueprint.Lib.N79_1PosSta (edgeWord edgeSteps_spec)
open IGBlueprint.Lib.N79_1Edge (halfD)
open IGBlueprint.Lib.N79_1Clo (lineIn InHalf lineIn_spec ae_lineIn line_geom markHalf)
open IGBlueprint.Lib.N79_1RulBas (Fits lowAngle turnDisc shift_law steps_shifted shift_ready shift_line restrict_turn ae_order ae_single)
open IGBlueprint.Lib.N79_1FedSnf (word_shift shift_neg meas_shift)
open IGBlueprint.Lib.N79_1Sty (stepsAt stepsAt_valid)
open IGBlueprint.Lib.N79_1FedCrt (low_anti)

attribute [-instance] curveTopology

variable {s₀ : Bool} {p : PairParameters} {I : AnnularCut}

/-- The line of the shifted steps, with any angle. -/
theorem line_shiftS {b : Steps} (hb : b.valid) (k x : ℝ) {θ θ' u : ℝ} (hu : u + θ * chi k = θ' * chi k) (h : HField) :
    (b.withHeight u).line k x θ (shift h u) = b.line k x θ' h := by
  unfold Steps.line
  rw [word_shift hb k x hu]
  have e : pullAdd hWin (fun z => z + (x : ℂ)) (fun _ => θ * chi k) (shift h u) = pullAdd hWin (fun z => z + (x : ℂ)) (fun _ => θ' * chi k) h := by
    have h1 := N21_2Fin.pullAdd_shift (V := hWin) (U := hWin) (f := fun z => z + (x : ℂ)) (differentiable_id.add_const _).differentiableOn (add_left_injective _).injOn
      (N79Transfer.mapsTo_shift x) (g := fun _ => θ' * chi k) continuousOn_const (g' := fun _ => θ * chi k) u u (fun v _ => by show θ * chi k = θ' * chi k - u; linarith) h
    rw [h1, sub_self, N25_2Pin.shift_zero]
  simp only [e]

/-- The field in the half disc without the constant of the line `s₀`. -/
def bare (s₀ : Bool) (p : PairParameters) (c ε : ℝ) (g : HField) : Fld (halfDisc c ε) := shift (restrictField (halfDisc c ε) g) (-(pathAngle p s₀ * chi p.q))

theorem shift_neg' {U : Window} (g : Fld U) (u : ℝ) : shift (shift g (-u)) u = g := by
  have := shift_neg g (-u); rwa [neg_neg] at this

/-- An almost sure property of the field of the edge. -/
theorem ae_back (s₀ : Bool) (p : PairParameters) (I : AnnularCut) (c ε : ℝ) {P : HField → Prop} (h : ∀ᵐ g ∂(I.edgeSteps p c ε).law, P g) :
    ∀ᵐ g ∂(stepsAt s₀ p I c ε).law, P (shift g (-(pathAngle p s₀ * chi p.q))) := by
  set u := pathAngle p s₀ * chi p.q with hu
  have h1 : (stepsAt s₀ p I c ε).law.map (fun g => shift g (-u)) = (I.edgeSteps p c ε).law := by
    unfold stepsAt
    rw [← N63_3Fin.law_shift (edgeSteps_spec p I c ε).1, Measure.map_map (meas_shift _) (meas_shift _)]
    have e : ((fun g : HField => shift g (-u)) ∘ fun g : HField => shift g (pathAngle p s₀ * chi p.q)) = id := funext fun g => shift_neg g _
    rw [e, Measure.map_id]
  rw [← h1] at h
  exact ae_of_ae_map (meas_shift _).aemeasurable h

theorem low_split (s₀ : Bool) (p : PairParameters) (m : ℤ) : pathAngle p s₀ * chi p.q + lowAngle p false m * chi p.q = lowAngle p s₀ m * chi p.q := by
  have h : pathAngle p false = 0 := by simp [pathAngle]
  unfold lowAngle; rw [h]; ring

/-- **The line of the edge, `m` turns higher**, as a line of the half-plane field at the height `c`. -/
theorem turned_lineS (hp : p.good) {c ε y : ℝ} (m : ℤ) (hy : |y - c| < ε) (hW : (edgeWord p I s₀ (c + fullTurn * m) ε (y + fullTurn * m)).ready) :
    ((stepsAt s₀ p I c ε).word p.q (-y) (lowAngle p false m)).ready ∧ ∀ᵐ g ∂(stepsAt s₀ p I c ε).law,
      lineIn p I s₀ (c + fullTurn * m) ε (y + fullTurn * m) (turnDisc c ε (fullTurn * m) (-(m * p.r)) (bare s₀ p c ε g)) =
        (((stepsAt s₀ p I c ε).line p.q (-y) (lowAngle p false m) g).map (translate ((-(fullTurn * m) : ℝ) : ℂ))).through (halfD (c + fullTurn * m) ε)ᶜ ∧
      InHalf (c + fullTurn * m) ε (y + fullTurn * m) (lineIn p I s₀ (c + fullTurn * m) ε (y + fullTurn * m)
        (turnDisc c ε (fullTurn * m) (-(m * p.r)) (bare s₀ p c ε g))) := by
  have hb := (edgeSteps_spec p I c ε).1
  have hb' := (edgeSteps_spec p I (c + fullTurn * m) ε).1
  have hS := steps_shifted p I c ε m
  have hy' : |y + fullTurn * m - (c + fullTurn * m)| < ε := by rwa [add_sub_add_right_eq_sub]
  have ex : -(y + fullTurn * m) + fullTurn * m = -y := by ring
  have hr := (shift_ready hp.1 hb hb' hS).1 hW
  rw [ex] at hr
  refine ⟨by unfold stepsAt; rw [word_shift hb p.q (-y) (low_split s₀ p m)]; exact hr, ?_⟩
  have hl := shift_law hb hb' hS
  have h1 := (lineIn_spec hp hy' hW).2.and (ae_lineIn hp hy' hW)
  rw [← hl.2] at h1
  have h2 := shift_line hp.1 hb hb' hS hW
  rw [ex] at h2
  filter_upwards [ae_back s₀ p I c ε ((ae_of_ae_map hl.1 h1).and h2)] with g ⟨⟨g4, g5⟩, g2⟩
  have e1 : restrictField (halfDisc c ε) (shift g (-(pathAngle p s₀ * chi p.q))) = bare s₀ p c ε g := N14_1.restrictField_shift_H (N79_1Clo.halfDisc_le c ε) g _
  have e2 : (stepsAt s₀ p I c ε).line p.q (-y) (lowAngle p false m) g = (I.edgeSteps p c ε).line p.q (-y) (lowAngle p s₀ m) (shift g (-(pathAngle p s₀ * chi p.q))) := by
    have := line_shiftS hb p.q (-y) (low_split s₀ p m) (shift g (-(pathAngle p s₀ * chi p.q)))
    rwa [shift_neg'] at this
  rw [restrict_turn, e1] at g4 g5
  rw [g2] at g4
  rw [e2]
  exact ⟨g4, g5⟩

/-- The line from the height `y`, turned by `k` turns. -/
def ln (s₀ : Bool) (p : PairParameters) (I : AnnularCut) (c ε y : ℝ) (k : ℤ) (g : HField) : Curve := (stepsAt s₀ p I c ε).line p.q (-y) (lowAngle p false k) g

/-- The word of this line is ready. -/
def Rdy (s₀ : Bool) (p : PairParameters) (I : AnnularCut) (c ε y : ℝ) (k : ℤ) : Prop := ((stepsAt s₀ p I c ε).word p.q (-y) (lowAngle p false k)).ready

/-- What one half-plane field must have. -/
structure Facts (s₀ : Bool) (p : PairParameters) (I : AnnularCut) (c ε : ℚ) (g : HField) : Prop where
  simple : ∀ (y : ℚ) (k : ℤ), Rdy s₀ p I c ε y k → (ln s₀ p I c ε y k g).Simple
  single : ∀ (y : ℚ) (k : ℤ), Rdy s₀ p I c ε y k → ∀ a ∈ Ico (0:ℝ) 1, ∃ γ, Fits (ln s₀ p I c ε y k g) (-(y:ℝ)) a γ
  order : ∀ (y₁ y₂ : ℚ) (k₁ k₂ : ℤ), (y₁:ℝ) ≤ y₂ → k₂ < k₁ → Rdy s₀ p I c ε y₁ k₁ → Rdy s₀ p I c ε y₂ k₂ → ∀ a ∈ Ico (0:ℝ) 1, ∃ γ₁ γ₂,
    Fits (ln s₀ p I c ε y₁ k₁ g) (-(y₁:ℝ)) a γ₁ ∧ Fits (ln s₀ p I c ε y₂ k₂ g) (-(y₂:ℝ)) a γ₂ ∧ range γ₂ ⊆ closedLeftSide γ₁
  turned : ∀ (v : ℚ) (m : ℤ), |(v:ℝ) - fullTurn * m - c| < ε → (edgeWord p I s₀ (c + fullTurn * m) ε v).ready →
    (ln s₀ p I c ε (v - fullTurn * m) m g).Simple ∧
    lineIn p I s₀ (c + fullTurn * m) ε v (turnDisc c ε (fullTurn * m) (-(m * p.r)) (bare s₀ p c ε g)) =
      ((ln s₀ p I c ε (v - fullTurn * m) m g).map (translate ((-(fullTurn * m) : ℝ) : ℂ))).through (halfD (c + fullTurn * m) ε)ᶜ ∧
    InHalf (c + fullTurn * m) ε v (lineIn p I s₀ (c + fullTurn * m) ε v (turnDisc c ε (fullTurn * m) (-(m * p.r)) (bare s₀ p c ε g))) ∧
    ∀ τ ∈ Ioo (0:ℝ) 1, ∀ y₀ : ℝ, (ln s₀ p I c ε (v - fullTurn * m) m g).run τ = realPt y₀ → ∀ r : ℝ, 0 < r → ∃ y : ℚ, |-(y:ℝ) - y₀| < r ∧ Rdy s₀ p I c ε y m ∧
      ∃ a a' : ℝ, 0 ≤ a ∧ a < τ ∧ τ < a' ∧ a' ≤ 1 ∧ ∃ S : Set Sph, ((ln s₀ p I c ε (v - fullTurn * m) m g).part a a').subarc ((ln s₀ p I c ε y m g).through S)

theorem ae_facts (s₀ : Bool) (hp : p.good) (c ε : ℚ) : ∀ᵐ g ∂(stepsAt s₀ p I c ε).law, Facts s₀ p I c ε g := by
  have hb := stepsAt_valid s₀ p I (c:ℝ) ε
  have h1 : ∀ᵐ g ∂(stepsAt s₀ p I c ε).law, ∀ (y : ℚ) (k : ℤ), Rdy s₀ p I c ε y k → (ln s₀ p I c ε y k g).Simple := by
    simp only [ae_all_iff (ι := ℚ), ae_all_iff (ι := ℤ), Filter.eventually_imp_distrib_left]
    exact fun y k h => (line_geom hp.1 hb h).mono fun g hg => hg.1
  have h2 : ∀ᵐ g ∂(stepsAt s₀ p I c ε).law, ∀ (y : ℚ) (k : ℤ), Rdy s₀ p I c ε y k → ∀ a ∈ Ico (0:ℝ) 1, ∃ γ, Fits (ln s₀ p I c ε y k g) (-(y:ℝ)) a γ := by
    simp only [ae_all_iff (ι := ℚ), ae_all_iff (ι := ℤ), Filter.eventually_imp_distrib_left]
    exact fun y k h => ae_single hp.1 hb h
  have h3 : ∀ᵐ g ∂(stepsAt s₀ p I c ε).law, ∀ (y₁ y₂ : ℚ) (k₁ k₂ : ℤ), (y₁:ℝ) ≤ y₂ → k₂ < k₁ → Rdy s₀ p I c ε y₁ k₁ → Rdy s₀ p I c ε y₂ k₂ → ∀ a ∈ Ico (0:ℝ) 1, ∃ γ₁ γ₂,
      Fits (ln s₀ p I c ε y₁ k₁ g) (-(y₁:ℝ)) a γ₁ ∧ Fits (ln s₀ p I c ε y₂ k₂ g) (-(y₂:ℝ)) a γ₂ ∧ range γ₂ ⊆ closedLeftSide γ₁ := by
    simp only [ae_all_iff (ι := ℚ), ae_all_iff (ι := ℤ), Filter.eventually_imp_distrib_left]
    exact fun y₁ y₂ k₁ k₂ e1 e2 e3 e4 => ae_order hp.1 hb (neg_le_neg e1) (low_anti hp e2) e3 e4
  have h4 : ∀ᵐ g ∂(stepsAt s₀ p I c ε).law, ∀ (v : ℚ) (m : ℤ), |(v:ℝ) - fullTurn * m - c| < ε → (edgeWord p I s₀ (c + fullTurn * m) ε v).ready →
    (ln s₀ p I c ε (v - fullTurn * m) m g).Simple ∧
    lineIn p I s₀ (c + fullTurn * m) ε v (turnDisc c ε (fullTurn * m) (-(m * p.r)) (bare s₀ p c ε g)) =
      ((ln s₀ p I c ε (v - fullTurn * m) m g).map (translate ((-(fullTurn * m) : ℝ) : ℂ))).through (halfD (c + fullTurn * m) ε)ᶜ ∧
    InHalf (c + fullTurn * m) ε v (lineIn p I s₀ (c + fullTurn * m) ε v (turnDisc c ε (fullTurn * m) (-(m * p.r)) (bare s₀ p c ε g))) ∧
    ∀ τ ∈ Ioo (0:ℝ) 1, ∀ y₀ : ℝ, (ln s₀ p I c ε (v - fullTurn * m) m g).run τ = realPt y₀ → ∀ r : ℝ, 0 < r → ∃ y : ℚ, |-(y:ℝ) - y₀| < r ∧ Rdy s₀ p I c ε y m ∧
      ∃ a a' : ℝ, 0 ≤ a ∧ a < τ ∧ τ < a' ∧ a' ≤ 1 ∧ ∃ S : Set Sph, ((ln s₀ p I c ε (v - fullTurn * m) m g).part a a').subarc ((ln s₀ p I c ε y m g).through S) := by
    simp only [ae_all_iff (ι := ℚ), ae_all_iff (ι := ℤ), Filter.eventually_imp_distrib_left]
    intro v m e1 e2
    have h5 := turned_lineS (s₀ := s₀) hp (y := (v:ℝ) - fullTurn * m) m e1 (by rwa [sub_add_cancel])
    simp only [sub_add_cancel] at h5
    obtain ⟨h6, h7⟩ := h5
    filter_upwards [h7, line_geom hp.1 hb h6, N79_1Cov.coverHalf p.q hp.1 _ hb _ _ h6, markHalf p.q hp.1 _ hb _ _ h6] with g g1 g2 g3 g4
    refine ⟨g2.1, g1.1, g1.2, fun τ hτ y₀ e r hr => ?_⟩
    obtain ⟨x', k1, k2, a, a', k3, k4, k5, k6, k7⟩ := g3.2 τ hτ y₀ e (g4 τ hτ y₀ e) r hr
    have ex : (-((-x' : ℚ) : ℝ)) = x' := by push_cast; ring
    refine ⟨-x', by rw [ex]; exact k1, ?_, a, a', k3, k4, k5, k6, N79_1Cov.discOut (x' : ℝ) r, ?_⟩
    · unfold Rdy; rw [ex]; exact k2
    · unfold ln; rw [ex]; exact k7
  filter_upwards [h1, h2, h3, h4] with g g1 g2 g3 g4 using ⟨g1, g2, g3, g4⟩

end IGBlueprint.Lib.N79_1Crw
