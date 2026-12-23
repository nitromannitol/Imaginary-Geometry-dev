import IGBlueprint.Lib.N79_1FedCrtTop
import IGBlueprint.Lib.N79_1CovHlf
import IGBlueprint.Lib.N79_1CloMrk

/-!
# `CopyRoot` of node 79.1: the almost sure facts for the half-plane field

`Facts p I c ε g`: what one half-plane field must have, for all rational roots and all turns. `ae_facts`. `turned_line`: the line of the edge `j` turns higher is a
line of the half-plane field at the height `c`, with the angle `lowAngle p false j`. `copies_of`: the path runs along this line.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N79_1FedCrt

open IGBlueprint IGBlueprint.Lib IGBlueprint.AnnularCut IGBlueprint.Lib.N79_1Fed InteractingSLE InteractingSLE.Supp9B
open IGBlueprint.Lib.N79_1Cross (ext)
open IGBlueprint.Lib.N79_1PosSta (edgeWord edgeSteps_spec)
open IGBlueprint.Lib.N79_1Edge (rot halfD continuous_rot injective_rot)
open IGBlueprint.Lib.N79_1Clo (lineIn InHalf lineIn_spec ae_lineIn line_geom markHalf)
open IGBlueprint.Lib.N79_1RulBas (Fits lowAngle turnDisc shift_law steps_shifted shift_ready shift_line restrict_turn ae_order ae_single)
open IGBlueprint.Lib.N79_1RulOrd (Graph)

attribute [-instance] curveTopology

variable {p : PairParameters} {I : AnnularCut}

/-- The turn of the plane which brings the line of the half-plane to the edge, `d` higher. -/
def trn (d : ℝ) : SphereMap := rot ∘ translate ((-d : ℝ) : ℂ)

theorem trn_cont (d : ℝ) : Continuous (trn d) := continuous_rot.comp (N30_2Trace.continuous_translate _)
theorem trn_inj (d : ℝ) : Function.Injective (trn d) := injective_rot.comp (HalfDiscLine.translate_injective _)

theorem trn_pt (j : ℤ) (ζ : ℂ) : trn (fullTurn * j) (pt ζ) = N79_1FedPsd.lift j ζ := by
  show rot (pt (ζ + ((-(fullTurn * j) : ℝ) : ℂ))) = _
  rw [N79_1Edge.rot_pt]
  unfold N79_1FedPsd.lift fullTurn
  refine congrArg pt ?_
  push_cast; ring

/-- The path along the turned line runs, turned back, along the line. -/
theorem copies_of {A M : Curve} {R : ℝ} {W : ℂ} {j : ℤ} {t a b : ℝ} (g : Graph R A W) (hA : A.Simple) (hM : M.Simple) (ha : 0 < a) (hat : a < t) (htb : t < b)
    (hb : b < 1) (hs : (A.part a b).subarc (M.map (trn (fullTurn * j)))) : ∃ τ ∈ Ioo (0:ℝ) 1, Copies A M j t τ := by
  set f := trn (fullTurn * j) with hf
  obtain ⟨h1, h2, -⟩ := ExtWangWuLevel.map_simple hM (trn_cont (fullTurn * j)) (trn_inj (fullTurn * j))
  obtain ⟨σ, s0, s1, sc, sm, st, sr, -⟩ := N79_1Nest.change_of_time (F := (M.map f).run) (G := f ∘ M.run) zero_le_one zero_le_one
    (N79_1Nest.continuousOn_run _ _) h1 ((trn_cont _).comp_continuousOn (N79_1Nest.continuousOn_run M _)) (fun x hx y hy e => hM hx hy (trn_inj _ e))
    (by rw [image_comp]; exact N30_2Trace.trace_map M (trn_cont _)) h2
  obtain ⟨p', q', hp, hpq, hq, -, φ, k1, k2, kc, km, kt, kr, -⟩ := N79_1Nest.piece_change hA h1 ha.le (hat.trans htb) hb.le hs
  have hI : MapsTo φ (Icc a b) (Icc 0 1) := fun u hu => ⟨hp.trans (kt hu).1, (kt hu).2.trans hq⟩
  have mt : t ∈ Icc a b := ⟨hat.le, htb.le⟩
  have l1 : 0 < φ t := hp.trans_lt (k1 ▸ km ⟨le_rfl, (hat.trans htb).le⟩ mt hat)
  have l2 : φ t < 1 := lt_of_lt_of_le (k2 ▸ km mt ⟨(hat.trans htb).le, le_rfl⟩ htb) hq
  refine ⟨σ (φ t), ⟨?_, ?_⟩, a, b, σ ∘ φ, ha, hat, htb, hb, sc.comp kc hI, sm.comp km hI, rfl, st.comp hI, fun u hu => trn_inj (fullTurn * j) ?_⟩
  · have := sm ⟨le_rfl, zero_le_one⟩ (hI mt) l1; rwa [s0] at this
  · have := sm (hI mt) ⟨zero_le_one, le_rfl⟩ l2; rwa [s1] at this
  · have hu1 : u ∈ Icc (0:ℝ) 1 := ⟨ha.le.trans hu.1, hu.2.trans hb.le⟩
    rw [trn_pt, ← (low_lift (ζ := low A j u) (j := j) g hu1).2 rfl, ← kr u hu]
    exact sr (φ u) (hI hu)

/-- **The line of the edge, `m` turns higher**, as a line of the half-plane field at the height `c`. -/
theorem turned_line (hp : p.good) {c ε y : ℝ} (m : ℤ) (hy : |y - c| < ε) (hW : (edgeWord p I false (c + fullTurn * m) ε (y + fullTurn * m)).ready) :
    ((I.edgeSteps p c ε).word p.q (-y) (lowAngle p false m)).ready ∧ ∀ᵐ g ∂(I.edgeSteps p c ε).law,
      lineIn p I false (c + fullTurn * m) ε (y + fullTurn * m) (turnDisc c ε (fullTurn * m) (-(m * p.r)) (restrictField (halfDisc c ε) g)) =
        (((I.edgeSteps p c ε).line p.q (-y) (lowAngle p false m) g).map (translate ((-(fullTurn * m) : ℝ) : ℂ))).through (halfD (c + fullTurn * m) ε)ᶜ ∧
      InHalf (c + fullTurn * m) ε (y + fullTurn * m) (lineIn p I false (c + fullTurn * m) ε (y + fullTurn * m)
        (turnDisc c ε (fullTurn * m) (-(m * p.r)) (restrictField (halfDisc c ε) g))) := by
  have hb := (edgeSteps_spec p I c ε).1
  have hb' := (edgeSteps_spec p I (c + fullTurn * m) ε).1
  have hS := steps_shifted p I c ε m
  have hy' : |y + fullTurn * m - (c + fullTurn * m)| < ε := by rwa [add_sub_add_right_eq_sub]
  have ex : -(y + fullTurn * m) + fullTurn * m = -y := by ring
  have hr := (shift_ready hp.1 hb hb' hS).1 hW
  rw [ex] at hr
  refine ⟨hr, ?_⟩
  have hl := shift_law hb hb' hS
  have h1 := (lineIn_spec hp hy' hW).2.and (ae_lineIn hp hy' hW)
  rw [← hl.2] at h1
  have h2 := shift_line hp.1 hb hb' hS hW
  rw [ex] at h2
  filter_upwards [ae_of_ae_map hl.1 h1, h2] with g g1 g2
  obtain ⟨g4, g5⟩ := g1
  rw [restrict_turn] at g4 g5
  rw [g2] at g4
  exact ⟨g4, g5⟩

theorem low_zero (p : PairParameters) : lowAngle p false 0 = 0 := by
  unfold lowAngle; show (0:ℝ) + _ = 0; simp

theorem low_anti (hp : p.good) {k₁ k₂ : ℤ} (h : k₂ < k₁) : lowAngle p false k₁ < lowAngle p false k₂ := by
  have hr : 0 < p.r := hp.2.1.trans hp.2.2
  have hχ : 0 < chi p.q := N43_1Fin.chi_pos hp.1
  have h' : (k₂:ℝ) < k₁ := by exact_mod_cast h
  unfold lowAngle
  gcongr

/-- The line from the height `y`, turned by `k` turns. -/
def ln (p : PairParameters) (I : AnnularCut) (c ε y : ℝ) (k : ℤ) (g : HField) : Curve := (I.edgeSteps p c ε).line p.q (-y) (lowAngle p false k) g

/-- The word of this line is ready. -/
def Rdy (p : PairParameters) (I : AnnularCut) (c ε y : ℝ) (k : ℤ) : Prop := ((I.edgeSteps p c ε).word p.q (-y) (lowAngle p false k)).ready

/-- What one half-plane field must have. -/
structure Facts (p : PairParameters) (I : AnnularCut) (c ε : ℚ) (g : HField) : Prop where
  simple : ∀ (y : ℚ) (k : ℤ), Rdy p I c ε y k → (ln p I c ε y k g).Simple
  single : ∀ (y : ℚ) (k : ℤ), Rdy p I c ε y k → ∀ a ∈ Ico (0:ℝ) 1, ∃ γ, Fits (ln p I c ε y k g) (-(y:ℝ)) a γ
  order : ∀ (y₁ y₂ : ℚ) (k₁ k₂ : ℤ), (y₁:ℝ) ≤ y₂ → k₂ < k₁ → Rdy p I c ε y₁ k₁ → Rdy p I c ε y₂ k₂ → ∀ a ∈ Ico (0:ℝ) 1, ∃ γ₁ γ₂,
    Fits (ln p I c ε y₁ k₁ g) (-(y₁:ℝ)) a γ₁ ∧ Fits (ln p I c ε y₂ k₂ g) (-(y₂:ℝ)) a γ₂ ∧ range γ₂ ⊆ closedLeftSide γ₁
  turned : ∀ (v : ℚ) (m : ℤ), |(v:ℝ) - fullTurn * m - c| < ε → (edgeWord p I false (c + fullTurn * m) ε v).ready →
    (ln p I c ε (v - fullTurn * m) m g).Simple ∧
    lineIn p I false (c + fullTurn * m) ε v (turnDisc c ε (fullTurn * m) (-(m * p.r)) (restrictField (halfDisc c ε) g)) =
      ((ln p I c ε (v - fullTurn * m) m g).map (translate ((-(fullTurn * m) : ℝ) : ℂ))).through (halfD (c + fullTurn * m) ε)ᶜ ∧
    InHalf (c + fullTurn * m) ε v (lineIn p I false (c + fullTurn * m) ε v (turnDisc c ε (fullTurn * m) (-(m * p.r)) (restrictField (halfDisc c ε) g))) ∧
    ∀ τ ∈ Ioo (0:ℝ) 1, ∀ y₀ : ℝ, (ln p I c ε (v - fullTurn * m) m g).run τ = realPt y₀ → ∀ r : ℝ, 0 < r → ∃ y : ℚ, |-(y:ℝ) - y₀| < r ∧ Rdy p I c ε y m ∧
      ∃ a a' : ℝ, 0 ≤ a ∧ a < τ ∧ τ < a' ∧ a' ≤ 1 ∧ ∃ S : Set Sph, ((ln p I c ε (v - fullTurn * m) m g).part a a').subarc ((ln p I c ε y m g).through S)

theorem ae_facts (hp : p.good) (c ε : ℚ) : ∀ᵐ g ∂(I.edgeSteps p c ε).law, Facts p I c ε g := by
  have hb := (edgeSteps_spec p I (c:ℝ) ε).1
  have h1 : ∀ᵐ g ∂(I.edgeSteps p c ε).law, ∀ (y : ℚ) (k : ℤ), Rdy p I c ε y k → (ln p I c ε y k g).Simple := by
    simp only [ae_all_iff (ι := ℚ), ae_all_iff (ι := ℤ), Filter.eventually_imp_distrib_left]
    exact fun y k h => (line_geom hp.1 hb h).mono fun g hg => hg.1
  have h2 : ∀ᵐ g ∂(I.edgeSteps p c ε).law, ∀ (y : ℚ) (k : ℤ), Rdy p I c ε y k → ∀ a ∈ Ico (0:ℝ) 1, ∃ γ, Fits (ln p I c ε y k g) (-(y:ℝ)) a γ := by
    simp only [ae_all_iff (ι := ℚ), ae_all_iff (ι := ℤ), Filter.eventually_imp_distrib_left]
    exact fun y k h => ae_single hp.1 hb h
  have h3 : ∀ᵐ g ∂(I.edgeSteps p c ε).law, ∀ (y₁ y₂ : ℚ) (k₁ k₂ : ℤ), (y₁:ℝ) ≤ y₂ → k₂ < k₁ → Rdy p I c ε y₁ k₁ → Rdy p I c ε y₂ k₂ → ∀ a ∈ Ico (0:ℝ) 1, ∃ γ₁ γ₂,
      Fits (ln p I c ε y₁ k₁ g) (-(y₁:ℝ)) a γ₁ ∧ Fits (ln p I c ε y₂ k₂ g) (-(y₂:ℝ)) a γ₂ ∧ range γ₂ ⊆ closedLeftSide γ₁ := by
    simp only [ae_all_iff (ι := ℚ), ae_all_iff (ι := ℤ), Filter.eventually_imp_distrib_left]
    exact fun y₁ y₂ k₁ k₂ e1 e2 e3 e4 => ae_order hp.1 hb (neg_le_neg e1) (low_anti hp e2) e3 e4
  have h4 : ∀ᵐ g ∂(I.edgeSteps p c ε).law, ∀ (v : ℚ) (m : ℤ), |(v:ℝ) - fullTurn * m - c| < ε → (edgeWord p I false (c + fullTurn * m) ε v).ready →
    (ln p I c ε (v - fullTurn * m) m g).Simple ∧
    lineIn p I false (c + fullTurn * m) ε v (turnDisc c ε (fullTurn * m) (-(m * p.r)) (restrictField (halfDisc c ε) g)) =
      ((ln p I c ε (v - fullTurn * m) m g).map (translate ((-(fullTurn * m) : ℝ) : ℂ))).through (halfD (c + fullTurn * m) ε)ᶜ ∧
    InHalf (c + fullTurn * m) ε v (lineIn p I false (c + fullTurn * m) ε v (turnDisc c ε (fullTurn * m) (-(m * p.r)) (restrictField (halfDisc c ε) g))) ∧
    ∀ τ ∈ Ioo (0:ℝ) 1, ∀ y₀ : ℝ, (ln p I c ε (v - fullTurn * m) m g).run τ = realPt y₀ → ∀ r : ℝ, 0 < r → ∃ y : ℚ, |-(y:ℝ) - y₀| < r ∧ Rdy p I c ε y m ∧
      ∃ a a' : ℝ, 0 ≤ a ∧ a < τ ∧ τ < a' ∧ a' ≤ 1 ∧ ∃ S : Set Sph, ((ln p I c ε (v - fullTurn * m) m g).part a a').subarc ((ln p I c ε y m g).through S) := by
    simp only [ae_all_iff (ι := ℚ), ae_all_iff (ι := ℤ), Filter.eventually_imp_distrib_left]
    intro v m e1 e2
    have h5 := turned_line hp (y := (v:ℝ) - fullTurn * m) m e1 (by rwa [sub_add_cancel])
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

end IGBlueprint.Lib.N79_1FedCrt
