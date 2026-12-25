import IGBlueprint.Lib.PrintedIV19ConeApex
import IGBlueprint.Lib.N4_1CorrA

/-!
# Theorem 1.9, cone point outside the domain: the two lines from points of the domain

`h` is the field `h_{αβ}` itself. Its mean is `m - α arg(· - z₁) - β log|· - z₁|`, with `m` any
harmonic function and `z₁` any point not in `U`; a point of the boundary of `U` is such a point.
Both lines start inside `U`. No line from `z₁` occurs here.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical Real NNReal ENNReal

namespace IGBlueprint.PrintedIV.Domain

/-- The mean of `h_{αβ}`: `a` is a branch of `arg(· - z₁)` on the domain. -/
def coneMean (m a : ℂ → ℝ) (z₁ : ℂ) (α β : ℝ) (w : ℂ) : ℝ :=
  m w - α * a w - β * Real.log ‖w - z₁‖

/-- The bound of one crossing for two lines of one field, in the form used below. -/
private theorem two_rays (k : ℝ) (hk : flowing k) (b : Background) (hb : b.fits (.flow k 0 0))
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → Fld b.U)
    (hlaw : HasLawOn P h b.law) (x y : ℂ) (s t : ℝ) (e f : Ω → Ray)
    (he : RaySample b (.flow k 0 0) P x s h e) (hf : RaySample b (.flow k 0 0) P y t h f) :
    ∀ᵐ ω ∂P, ((Passage.ray b.U x (e ω) k s).crossPairs
      (Passage.ray b.U y (f ω) k t)).encard ≤ 1 := by
  have hS : SameField b k P ![x, y] ![s, t] h (fun ω => ![e ω, f ω]) :=
    ⟨hk, hb, inferInstance, hlaw, fun i => by fin_cases i; exacts [he, hf]⟩
  exact n29_11 b k P ![x, y] ![s, t] h (fun ω => ![e ω, f ω]) hS

/-- With the cone point outside the domain, a line from a point of the domain does not cross
itself, and two such lines cross at most once, in both orders and for every pair of angles. -/
theorem theorem_1_9_apex_outside_interior (k α β : ℝ) (hk : flowing k)
    (U : Window) (hU : Greenian U) (hUt : U ≠ ⊤) (hUc : IsConnected (points U))
    (m : ℂ → ℝ) (hm : Harmonic (points U) m)
    (z₁ : ℂ) (hz₁ : z₁ ∉ points U) (a : ℂ → ℝ) (ha : ContinuousOn a (points U))
    (harg : ∀ w ∈ points U, ArgOf (a w) (w - z₁))
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → Fld U) (hlaw : HasLawOn P h (gffLaw U (coneMean m a z₁ α β)))
    (z w : ℂ) (θ φ : ℝ) (γ δ : Ω → Ray)
    (hγ : RaySample (.proper U (coneMean m a z₁ α β)) (.flow k 0 0) P z θ h γ)
    (hδ : RaySample (.proper U (coneMean m a z₁ α β)) (.flow k 0 0) P w φ h δ) :
    Harmonic (points U) (coneMean m a z₁ α β) ∧
    ∀ᵐ ω ∂P,
      let A := Passage.ray U z (γ ω) k θ
      let B := Passage.ray U w (δ ω) k φ
      A.selfCrossings = ∅ ∧ B.selfCrossings = ∅ ∧
        (A.crossPairs B).encard ≤ 1 ∧ (B.crossPairs A).encard ≤ 1 := by
  have hharm : Harmonic (points U) (coneMean m a z₁ α β) := by
    intro v hv
    have hderiv : ∀ u : ℂ, HasDerivAt (fun x => (x - z₁) ^ 2 / 2) (u - z₁) u := fun u => by
      have h1 := (((hasDerivAt_id u).sub_const z₁).pow 2).div_const 2
      refine h1.congr_deriv ?_
      simp only [id_eq]
      push_cast
      ring
    have hlift : Lift (points U) (fun x => (x - z₁) ^ 2 / 2) a :=
      ⟨ha, fun u hu => by rw [(hderiv u).deriv]; exact harg u hu⟩
    have h2 := Lib.N4_1.harmonicOnNhd_lift U.isOpen
      (fun u _ => (hderiv u).differentiableAt.differentiableWithinAt) hlift v hv
    have h3 : InnerProductSpace.HarmonicAt (fun x => Real.log ‖x - z₁‖) v :=
      AnalyticAt.harmonicAt_log_norm (f := fun x => x - z₁) (by fun_prop)
        (sub_ne_zero.2 fun e => hz₁ (e ▸ hv))
    exact ((hm v hv).sub (h2.const_smul (c := α))).sub (h3.const_smul (c := β))
  have hfit : (Background.proper U (coneMean m a z₁ α β)).fits (.flow k 0 0) :=
    ⟨Or.inl ⟨hU, hUt, hharm, rfl⟩, hUc, fun e => absurd e hUt⟩
  have hl : HasLawOn P h (Background.proper U (coneMean m a z₁ α β)).law := by
    unfold Background.law
    rw [ite_eq_right (show (Background.proper U (coneMean m a z₁ α β)).U ≠ ⊤ from hUt)]
    exact hlaw
  have s1 := ray_selfCrossings k hk (Background.proper U (coneMean m a z₁ α β)) P z θ h γ
    hfit hl hγ
  have s2 := ray_selfCrossings k hk (Background.proper U (coneMean m a z₁ α β)) P w φ h δ
    hfit hl hδ
  have c1 := two_rays k hk (Background.proper U (coneMean m a z₁ α β)) hfit P h hl
    z w θ φ γ δ hγ hδ
  have c2 := two_rays k hk (Background.proper U (coneMean m a z₁ α β)) hfit P h hl
    w z φ θ δ γ hδ hγ
  refine ⟨hharm, ?_⟩
  filter_upwards [s1, s2, c1, c2] with ω h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

end IGBlueprint.PrintedIV.Domain
