import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.RayFamilies

/-! Copies from `IGBlueprint/Traversals.lean`: the declarations which the statement uses. -/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

def deck (j : ℤ) (w : ℂ) := w + fullTurn * j * Complex.I

def PlaneRay.tipLog (e : PlaneRay) (t : ℝ) :=
  let ξ := cis (-e.U t)
  let B := fun z => if z = 0 then (1 : ℂ) else
    (Real.exp (-t) : ℂ) * z * localCoord (e.inv t) z
  (t : ℂ) + limUnder (𝓝[D] ξ) (logAt D B 0 0) + e.U t * Complex.I

def Ray.logPath (U : Window) (γ : Ray) (t : ℝ) := (atClock U γ t).tipLog t

def secantDomain (I : Set ℝ) := {p : ℝ × ℝ | p.1 ∈ I ∧ p.2 ∈ I ∧ p.1 < p.2}

def liftedSecants (I : Set ℝ) (v : ℝ → ℂ) (a : ℝ → ℝ → ℝ) :=
  ContinuousOn (Function.uncurry a) (secantDomain I) ∧
    ∀ p ∈ secantDomain I, ArgOf (a p.1 p.2) (v p.2 - v p.1)

/-- Normalization on a simple log-plane traversal. -/
def logSecants (I : Set ℝ) (v : ℝ → ℂ) :=
  Classical.epsilon fun a => liftedSecants I v a ∧
    ∀ t ∈ I, ∀ᶠ s in atBot, a s t = (v t - v s).arg

/-- Imaginary part of the divided-difference logarithm on a
horizontal strip of width less than π. -/
def expTurn (u v : ℂ) :=
  u.im + (if u = v then 0 else ((Complex.exp (v-u)-1)/(v-u)).arg)

structure Passage where
  I : Set ℝ
  pos : ℝ → ℂ
  arg : ℝ → ℝ → ℝ
  offset : ℝ

namespace Passage

def piece (a : Passage) (s t : ℝ) :=
  Curve.ofFun fun u => pt (a.pos (s+(t-s)*u))

def logLine (U : Window) (γ : Ray) (p : Seed) (θ : ℝ) (j : ℤ) : Passage :=
  let I := {t | Ray.live U γ t}
  let v := deck j ∘ Ray.logPath U γ
  ⟨I,v,logSecants I v,-θ*p.σ - j*p.r⟩

def project (v : Passage) (z : ℂ) : Passage :=
  ⟨v.I,fun t => Complex.exp (v.pos t)+z,
    fun s t => v.arg s t + expTurn (v.pos s) (v.pos t),v.offset⟩

def fromRay (U : Window) (z : ℂ) (γ : Ray) (p : Seed) (θ : ℝ) (j : ℤ := 0) :=
  (logLine (around U z) γ p θ j).project z

def ray (U : Window) (z : ℂ) (γ : Ray) (k θ : ℝ) :=
  fromRay U z γ (.flow k 0 0) θ 0

end Passage

end IGBlueprint

end

end
