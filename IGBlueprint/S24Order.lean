import IGBlueprint.S22
import IGBlueprint.Lib.N24_5K
import IGBlueprint.Lib.N24_4PairMix
import IGBlueprint.Lib.N24_4Stationary

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
def Mixing {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (T : Ω → Ω) :=
  HasLawOn P T P ∧ ∀ A B : Set Ω, MeasurableSet A → MeasurableSet B →
    Tendsto (fun n : ℕ => P.real (A ∩ (T^[n]) ⁻¹' B)) atTop (𝓝 (P.real A * P.real B))

def dyadicField (p : Seed) (h : WPField p.r) :=
  h.inChart ⊤ (fun z => 2*z) (fun _ => -p.b * Real.log 2)

def dyadicRay (e : PlaneRay) := e.viewedAt (Real.log 2)

def dyadicJoint (p : Seed) (x : PlanePair p) := (dyadicRay x.1,dyadicField p x.2)

/-- 24.4. The shift is on the regular field. -/
theorem n24_4 (p : Seed) (hp : p.good) :
    Mixing (entrance p) (dyadicJoint p) := by
  have he : Lib.N24_4.rescale p (Real.log 2) = dyadicJoint p := by
    funext x
    simp only [Lib.N24_4.rescale, Real.exp_log (by norm_num : (0 : ℝ) < 2), Complex.ofReal_ofNat]
    rfl
  rw [← he]
  exact Lib.N24_4.pair_mix hp (Lib.N24_5.isEntrance hp) (Real.log_pos one_lt_two)
    (Lib.N24_4.stationary hp _)

def Curve.sameTail (c d : Curve) :=
  ∃ s ∈ Ioo (0 : ℝ) 1, ∃ t ∈ Ioo (0 : ℝ) 1, c.part s 1 = d.part t 1

abbrev TailOrder (p : Seed) := WPField p.r → PlaneRay → PlaneRay → Prop

def Ranks (p : Seed) (lt : TailOrder p) :=
  MeasurableSet {z : WPField p.r × PlaneRay × PlaneRay | lt z.1 z.2.1 z.2.2} ∧
  ∃ Q : WPField p.r → Measure PlaneRay, Given (entrance p) Prod.snd Prod.fst Q ∧
    ∀ᵐ h ∂wpField p.r,
      (∀ᵐ x ∂(Q h).prod (Q h),
        ¬ (lt h x.1 x.2 ∧ lt h x.2 x.1) ∧
        (¬ lt h x.1 x.2 → ¬ lt h x.2 x.1 → x.1.path.sameTail x.2.path) ∧
        (lt h x.1 x.2 ↔ lt (dyadicField p h) (dyadicRay x.1) (dyadicRay x.2))) ∧
      (∀ᵐ x ∂(Q h).prod ((Q h).prod (Q h)),
        lt h x.1 x.2.1 → lt h x.2.1 x.2.2 → lt h x.1 x.2.2)

/-- 24.5. The order and the null sets in trichotomy, invariance
and transitivity can depend on the field. -/
theorem n24_5 (p : Seed) (hp : p.good) (lt : TailOrder p) (hlt : Ranks p lt) :
    PlaneGraph p ∧ Recovers (entrance p) Prod.snd Prod.fst := by
  obtain ⟨hm, Q, hQ, hcl⟩ := hlt
  exact Lib.N24_5.main' p hp hm hQ hcl (n24_4 p hp)

end IGBlueprint
