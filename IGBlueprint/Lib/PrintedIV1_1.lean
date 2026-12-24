import IGBlueprint.S23
import IGBlueprint.S28Loops
import IGBlueprint.Lib.N22_1Fin
import IGBlueprint.Lib.N23_1FinCode
import IGBlueprint.Lib.N23_1SimpleLift
import IGBlueprint.Lib.N23_1Fin

/-!
# Theorem 1.1: the path in a domain is simple or self-touching

Imaginary Geometry IV, Theorem 1.1, the sentence after the existence statement: the path is simple for
`κ ∈ (0, 8/3]` and self-touching for `κ ∈ (8/3, 4)`. "Self-touching" is used there for a curve which
is both self-intersecting and non-crossing.

Stated for every seed with `p.good` and `p.q < 4`, with the threshold `avoid p.q ≤ p.ρ`, for the start
point `0`, in the plane and in a proper domain up to the exit of each compact window.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology

namespace IGBlueprint.PrintedIV

/-- Up to time `t` the path has no double point and does not come back to its start `0`. -/
def simpleTo (e : PlaneRay) (t : ℝ) : Prop := InjOn e.η (Iic t) ∧ ∀ s ≤ t, e.η s ≠ 0

/-- Up to time `t` the path does not cross itself, and it meets itself before every time `T ≤ t`
(times run over all of `ℝ`, so there are double points arbitrarily close to the start). -/
def selfTouchingTo (e : PlaneRay) (t : ℝ) : Prop :=
  e.noCrossTo t ∧ ∀ T ≤ t, ¬InjOn e.η (Iic T)

/-- The two cases of the printed sentence. -/
def dichotomyTo (p : Seed) (e : PlaneRay) (t : ℝ) : Prop :=
  (avoid p.q ≤ p.ρ → simpleTo e t) ∧ (p.ρ < avoid p.q → selfTouchingTo e t)

/-- In the plane, at all times at once. -/
def DichotomyPlaneStmt : Prop :=
  ∀ p : Seed, p.good → p.q < 4 → ∀ᵐ e ∂p.rayLaw, ∀ t, dichotomyTo p e t

/-- In a proper domain `U`, up to the exit of one compact window `V`. -/
def DichotomyExitStmt : Prop :=
  ∀ (p : Seed) (U V : Window) (m : ℂ → ℝ), p.good → p.q < 4 → properData U m → exitWindow V U →
    ∀ᵐ x ∂exitJoint p m V U, dichotomyTo p x.1 (x.1.exitTime V)

/-- In a proper domain `U`, for the path run to the boundary: every window of an exhaustion. -/
def DichotomyMaximalStmt : Prop :=
  ∀ (p : Seed) (U : Window) (m : ℂ → ℝ), p.good → p.q < 4 → properData U m →
    ∀ V : ℕ → Window, Exhausts U V → ∀ J : Measure (MaxPair U), Maximal p U m V J →
      ∀ᵐ x ∂J, ∀ i, dichotomyTo p (x.1 i) ((x.1 i).exitTime (V i))

/-- For the seed of Theorem 1.1 with parameter `k` the threshold is `k ≤ 8/3`. -/
def FlowThresholdStmt : Prop :=
  ∀ k : ℝ, 0 < k → k < 4 →
    (Seed.flow k 0 0).good ∧ (Seed.flow k 0 0).q = k ∧
    (avoid (Seed.flow k 0 0).q ≤ (Seed.flow k 0 0).ρ ↔ k ≤ 8/3)

/-! ## Proofs -/

/-- The simple case reads the path only up to the time considered. -/
theorem simpleTo_congr {e e' : PlaneRay} {t : ℝ} (h : EqOn e.η e'.η (Iic t)) (hs : simpleTo e t) :
    simpleTo e' t :=
  ⟨hs.1.congr h, fun s hs' => by rw [← h (mem_Iic.2 hs')]; exact hs.2 s hs'⟩

/-- In the plane: nodes 23.1 and 28.1 and the simple lift at or above the threshold. -/
theorem dichotomyPlane : DichotomyPlaneStmt := by
  intro p hp hq
  by_cases hav : avoid p.q ≤ p.ρ
  · filter_upwards [Lib.N23_1.ae_simple_lift_of_avoid hp hq hav] with e he t
    exact ⟨fun _ => ⟨he.2.1.injOn, fun s _ => he.2.2.1 s⟩, fun h => absurd hav (not_le.2 h)⟩
  · have hc : p.ρ < avoid p.q := not_le.1 hav
    obtain ⟨⟨Z, _, hZ⟩, _⟩ := n28_1 p hp hq hc
    filter_upwards [(n23_1 p hp hq).1, hZ] with e ho hZe t
    refine ⟨fun h => absurd h hav, fun _ => ⟨(ho t).1, fun T _ hi => ?_⟩⟩
    obtain ⟨n, hn⟩ := (hZe.2.eventually_le_atBot T).exists
    obtain ⟨s, u, _, hcl, _⟩ := hZe.1 n
    exact hcl.1.ne (hi (mem_Iic.2 (hcl.1.le.trans hn)) (mem_Iic.2 hn) hcl.2.1)

/-- Up to the exit of a compact window: the stopped path is a stopped whole-plane path. -/
theorem dichotomyExit : DichotomyExitStmt := by
  intro p U V m hp hq hU hV
  have hJ : ExitPrescription p m V (exitJoint p m V U) :=
    Classical.epsilon_spec ((n22_1 p U m hp hU).1 V hV).1.exists
  have hm : Measurable fun x : ExitPair U => x.1.η :=
    (measurable_pi_iff.2 Lib.N24_5.measurable_rayη).comp measurable_fst
  have hc : ∀ᵐ x ∂exitJoint p m V U, Continuous x.1.η :=
    hJ.2.1.mono fun x hx => Lib.N23_1Fin.continuous_path_of_stopped hx.1 hx.2.1.1
  have hL := Lib.N24_5.planeLaw_rayLaw hp
  have := hL.1
  have hgood : ∀ᵐ e ∂p.rayLaw, e ∈ Lib.N24_5.Good := by
    filter_upwards [hL.2.1] with e he
    exact ⟨Lib.N24_5.continuous_U_of_generated he.1, Lib.N24_5.continuous_η_of_generated he.1, he.2.1⟩
  filter_upwards [Lib.N23_1Fin.ae_exists_stopped hgood V hm.aemeasurable hc
      (Lib.N22_1Fin.exit_tilt p U V m hp hq hU hV) (hL.2.1.and (dichotomyPlane p hp hq)),
    (n23_1 p hp hq).2.1 U V m hU hV] with x hx hox
  obtain ⟨e, heg, ⟨he, hd⟩, hex⟩ := hx
  have hT : x.1.exitTime V = e.exitTime V := by
    rw [← Lib.N23_1Fin.exitTime_exitRay heg.2.1 (he.1 0).1 hV.1]
    unfold PlaneRay.exitTime
    rw [← hex]
  have heq : EqOn e.η x.1.η (Iic (e.exitTime V)) := fun s hs => by
    rw [← hex]
    change e.η s = e.η (min (e.exitTime V) s)
    rw [min_eq_right (mem_Iic.1 hs)]
  have hd' := hd (e.exitTime V)
  refine ⟨fun h => hT ▸ simpleTo_congr heq (hd'.1 h), fun h => ⟨hox.1, fun T hTle hi => ?_⟩⟩
  rw [hT] at hTle
  exact (hd'.2 h).2 T hTle (hi.congr (heq.symm.mono (Iic_subset_Iic.2 hTle)))

/-- For the path run to the boundary: the marginals of the maximal law are the exit laws. -/
theorem dichotomyMaximal : DichotomyMaximalStmt := by
  intro p U m hp hq hU V hV J hJ
  refine ae_all_iff.2 fun i => ?_
  have h := hJ.2.2 i
  have hx := dichotomyExit p U (V i) m hp hq hU (hV.1 i).1
  rw [← h.2] at hx
  exact ae_of_ae_map h.1 hx

/-- The threshold of Theorem 1.1 is `8/3`. -/
theorem flowThreshold : FlowThresholdStmt := by
  intro k hk h4
  have hr : (Seed.flow k 0 0).ρ = 2 - k := by simp [Seed.flow]
  refine ⟨⟨hk, by rw [hr]; linarith⟩, rfl, ?_⟩
  rw [hr]
  change k / 2 - 2 ≤ 2 - k ↔ k ≤ 8 / 3
  constructor <;> intro h <;> linarith

end IGBlueprint.PrintedIV

#print axioms IGBlueprint.PrintedIV.dichotomyPlane
#print axioms IGBlueprint.PrintedIV.dichotomyExit
#print axioms IGBlueprint.PrintedIV.dichotomyMaximal
#print axioms IGBlueprint.PrintedIV.flowThreshold
