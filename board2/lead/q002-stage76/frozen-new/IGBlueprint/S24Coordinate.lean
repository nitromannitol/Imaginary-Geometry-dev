import IGBlueprint.S22

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
def scDomain (U : Window) :=
  ∃ f, IsUniformization f disc (onSphere U)

/-- Coordinates at fixed interior seeds. Translate source and image
to place each seed at zero. The argument is for the inverse. -/
structure InteriorChart where
  U : Window
  V : Window
  f : ℂ → ℂ
  g : ℂ → ℂ
  a : ℂ → ℝ

namespace InteriorChart

def good (c : InteriorChart) :=
  scDomain c.U ∧ scDomain c.V ∧ c.f 0 = 0 ∧
  DifferentiableOn ℂ c.f (points c.U) ∧ BijOn c.f (points c.U) (points c.V) ∧
  InvOn c.g c.f (points c.U) (points c.V) ∧ Lift (points c.V) c.g c.a

def image (c : InteriorChart) (O : Window) := win (c.f '' points O)

def imageMean (c : InteriorChart) (k : ℝ) (m : ℂ → ℝ) (z : ℂ) :=
  m (c.g z) - chi k * c.a z

def write (c : InteriorChart) (k : ℝ) (h : Fld c.U) :=
  coordField c.V c.g c.a (chi k) h

def pair (c : InteriorChart) (k : ℝ) (m : ℂ → ℝ) (B : Window) :=
  let p := Seed.flow k 0 0
  let J := exitJoint p m B c.U
  let L := exitJoint p (c.imageMean k m) (c.image B) c.V
  ∃ P : Measure (ExitPair c.U × ExitPair c.V), Coupling P J L ∧
    (∀ᵐ x ∂P, x.2.2 = c.write k x.1.2 ∧
      x.2.1.exitPath (c.image B) = (x.1.1.exitPath B).map (atInfinity c.f)) ∧
    Recovers P (fun x => x.1.1) (fun x => x.2.1) ∧
    Recovers P (fun x => x.2.1) (fun x => x.1.1)

/-- One and the same conditional kernel after change of chart. -/
def localKernel (c : InteriorChart) (k : ℝ) (m : ℂ → ℝ) (B O : Window) :=
  let p := Seed.flow k 0 0
  let J := exitJoint p m B c.U
  let L := exitJoint p (c.imageMean k m) (c.image B) c.V
  ∃ K : ModField (c.image O) (period k) → Measure Curve,
    Given J (fun x => (reduceField (period k) (restrictField O x.2)).inChart
        (c.image O) c.g (fun z => -chi k * c.a z))
      (fun x => (x.1.exitPath B).map (atInfinity c.f)) K ∧
    Given L (fun x => reduceField (period k) (restrictField (c.image O) x.2))
      (fun x => x.1.exitPath (c.image B)) K

end InteriorChart

/-- 24.3. Includes absolute marked-law correspondence and the
disintegration by just the quotient on a local neighborhood. -/
theorem n24_3 (c : InteriorChart) (k : ℝ) (m : ℂ → ℝ) (hk : flowing k)
    (hc : c.good) (hm : properData c.U m) :
    ∀ B, exitWindow B c.U → c.pair k m B ∧
      ∀ O, exitWindow O c.U → insideCompactly B O → c.localKernel k m B O := by
  sorry

end IGBlueprint
