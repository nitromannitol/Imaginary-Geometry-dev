import IGBlueprint.Lib.N72_3FinDefs
import IGBlueprint.Lib.N56_1FinDefs
import IGBlueprint.Lib.N56_4FinDefs

/-!
# Node 72.3: the band of the path from the root (`RootStep`): the steps

The input `StripLaw` consists of the first clause of 46.3 (`8 ≤ K`) and the clause `inwardGraph` of 53.4 (`K < 8`): the strip path between the two
walls is the lift of the inverted plane ray. At a collision of the plane ray with its force the rest of the ray, seen in the domain of the past, is a radial path
from the root. Its band is what is left of the band between the walls.

* `RayStep`: the plane ray has the lift between the walls (`Sf`).
* `NearStep`: the path from the root near its start (`Nr`): it meets both sides of the line at once.
* `CfgStep` (deterministic): the band of the rest at a collision.
* `RestStep`: from the plane ray to the path from the root.
* `FootStep`: the foot is a measurable function of the path and its law has no null set.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_3Fin.Roo

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N72_3Fin
open IGBlueprint.Lib.N29_1 (upSet downSet)
open IGBlueprint.Lib.N55_1Fin (Bd Wl)
open IGBlueprint.Lib.N23_1 (radialCoverTip)
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N45_1Fin (drv)
open IGBlueprint.Lib.N56_4Fin (Dr)

/-- **The input**: the first clause of 46.3 and the clause `inwardGraph` of 53.4. -/
def StripLaw : Prop := N56_1Fin.Inw ∧ N56_4Fin.Inw

/-- The path has a band from the root. -/
def Has (K c : ℝ) (r : Radial) : Prop := ∃ Y Z V q, Root K (c = crit K) r Y Z q V

/-- The path in the cover, in turns. -/
def cv (r : Radial) (t : ℝ≥0) : ℂ := (radialCoverTip r.W t - r.W 0) / fullTurn

/-- **The path near its root.** -/
structure Nr (r : Radial) : Prop where
  gen : AllGen r.W
  lim : Tendsto r.tip atTop (𝓝 0)
  ret : ∀ t, 0 < t → r.tip t ≠ cis (r.W 0)
  neg : ∀ ε > 0, ∃ t, 0 < t ∧ t < ε ∧ (cv r t).im = 0 ∧ (cv r t).re < 0
  pos : ∀ ε > 0, ¬ {x : ℝ | 0 < x ∧ ∃ t, 0 < t ∧ t < ε ∧ cv r t = x}.Countable

/-- **The lifted ray between the walls**, for every `K > 4`. `e` says that the upper wall is the next lower wall. -/
structure Sf (e : Prop) (a c : Passage) (T : Set Lens) (d : InwardLift) : Prop where
  str : N48_4Fin.Str a c
  inc : ∀ l ∈ T, l.incident a c
  all : ∀ l : Lens, l.incident a c → ∃ l' ∈ T, points l'.dom = points l.dom
  one : ∀ l ∈ T, ∀ l' ∈ T, points l.dom = points l'.dom → l = l'
  band : ∀ t, d.L t ∈ Bd a c
  wall : ∀ u ∈ Wl a c, ∃ t, d.L t = u
  con : ∀ u ∈ range a.pos ∩ range c.pos, ∀ (n : ℤ) (s t : ℝ), d.L s = deck n u → d.L t = deck n u → s = t
  two : ∀ s t u, s < t → t < u → d.L s = d.L t → d.L t = d.L u → d.L t ∉ Wl a c
  cnt : {u ∈ Wl a c | ∃ s t, s < t ∧ d.L s = u ∧ d.L t = u}.Countable
  off : ∀ s t, s < t → ∃ q ∈ Ioo s t, d.L q ∈ upSet a.pos ∩ downSet c.pos
  bka : ∀ x y, x < y → ∀ t, d.L t = a.pos x → ∃ s < t, d.L s = a.pos y
  bkc : ∀ x y, x < y → ∀ t, d.L t = c.pos x → ∃ s < t, d.L s = c.pos y
  seg : ∀ l ∈ T, ∀ s t u, s < t → t < u → d.L s ∈ points l.dom → d.L u ∈ points l.dom → packed (d.L t) ∈ closure l.room
  line : e → range c.pos = range (deck 1 ∘ a.pos)
  once : ¬ e → ∀ u, deck 1 u ∈ Bd a c → u ∈ Bd a c → ∀ s t, (d.L s = u → d.L t = u → s = t) ∧ (d.L s = deck 1 u → d.L t = deck 1 u → s = t)
  gap : (range c.pos ∩ range (deck 1 ∘ a.pos)).Nonempty

/-- A collision at which the gap from the driver to the force tends to zero from above. -/
def Cl (r : Radial) (t : ℝ≥0) : Prop :=
  cis (r.V 0 t) = cis (r.W t) ∧ ∃ s < t, ∀ u ∈ Ioo s t, 0 < (cis (r.V 0 u - r.W u)).im

/-! ### The steps -/

/-- **Step 1.** -/
def RayStep : Prop := StripLaw → ∀ K ρ μ : ℝ, 4 < K → crit K ≤ ρ → ρ < avoid K → ∀ᵐ e ∂wpLaw K ρ μ,
  ∃ (a c : Passage) (T : Set Lens) (j : ℤ), Sf (ρ = crit K) a c T (e.logInward j) ∧ (K < 8 → ∀ x : ℝ, ∃ y < x, a.pos y ∈ range c.pos) ∧
    Dr (e.logInward j) (fun s => -e.U s + j*fullTurn) ∧
    (e.logInward j).separator (fun s => -e.U s + j*fullTurn) (fun s => -e.V s + j*fullTurn)

/-- **Step 2.** -/
def NearStep : Prop := ∀ K c μ w : ℝ, 4 < K → crit K ≤ c → c < avoid K → ∀ᵐ r ∂OneRadial K c μ w 0, Nr r

/-- **Step 3.** The band of the rest at a collision. -/
def CfgStep : Prop := ∀ (K c : ℝ) (a b : Passage) (T : Set Lens) (d : InwardLift) (w v : ℝ → ℝ) (s : ℝ) (r : Radial), 4 < K →
  Sf (c = crit K) a b T d → (K < 8 → ∀ x : ℝ, ∃ y < x, a.pos y ∈ range b.pos) → Dr d w → d.separator w v → w s - v s = fullTurn →
  (∃ n : ℤ, r.W = fun t => drv w s t + fullTurn * n) → Nr r → Has K c r

/-- **Step 4.** -/
def RestStep : Prop := ∀ K c μ : ℝ, 4 < K → crit K ≤ c → c < avoid K →
  (∀ᵐ e ∂wpLaw K c (-μ), ∀ t, Cl (e.inward 0) t → Nr ((e.inward 0).rest t) → Has K c ((e.inward 0).rest t)) →
  (∀ w, ∀ᵐ r ∂OneRadial K c μ w 0, Nr r) → ∀ᵐ r ∂radial K μ (.one 0 0 c), Has K c r

/-- **Step 5.** -/
def FootStep : Prop := ∀ K c μ : ℝ, 4 < K → crit K ≤ c → c < avoid K → (∀ᵐ r ∂radial K μ (.one 0 0 c), Has K c r) →
  ∃ Q : Radial → ℝ, Measurable Q ∧ (radial K μ (.one 0 0 c)).map Q ≪ volume ∧
    ∀ᵐ r ∂radial K μ (.one 0 0 c), ∀ Y Z V q, Root K (c = crit K) r Y Z q V → q = Q r

/-! ### The assembly -/

/-- The collision of the reciprocal path is a collision of the ray at which the gap is a full turn. -/
def GapStep : Prop := ∀ (e : PlaneRay) (j : ℤ) (t : ℝ≥0),
  (e.logInward j).separator (fun s => -e.U s + j*fullTurn) (fun s => -e.V s + j*fullTurn) → Cl (e.inward 0) t →
    e.X t = fullTurn ∧ ∃ n : ℤ, ((e.inward 0).rest t).W = fun u => drv (fun s => -e.U s + j*fullTurn) t u + fullTurn * n

/-- **`RootStep` from the steps.** -/
theorem rootStep_of_steps (h : StripLaw) (s1 : RayStep) (s2 : NearStep) (s3 : CfgStep) (s4 : RestStep) (s5 : FootStep) (s6 : GapStep) : RootStep := by
  intro K c μ hK h1 h2
  have h3 : ∀ᵐ r ∂radial K μ (.one 0 0 c), Has K c r := by
    refine s4 K c μ hK h1 h2 ?_ fun w => s2 K c μ w hK h1 h2
    filter_upwards [s1 h K c (-μ) hK h1 h2] with e ⟨a, b, T, j, h4, h5, h6, h7⟩ t ht hn
    obtain ⟨h8, n, h9⟩ := s6 e j t h7 ht
    exact s3 K c a b T _ _ _ t _ hK h4 h5 h6 h7 (by unfold PlaneRay.V; linarith) ⟨n, h9⟩ hn
  obtain ⟨Q, hQ, hQv, h4⟩ := s5 K c μ hK h1 h2 h3
  refine ⟨Q, hQ, hQv, ?_⟩
  filter_upwards [h3, h4] with r ⟨Y, Z, V, q, h5⟩ h6
  exact ⟨Y, Z, V, h6 Y Z V q h5 ▸ h5⟩

end IGBlueprint.Lib.N72_3Fin.Roo
