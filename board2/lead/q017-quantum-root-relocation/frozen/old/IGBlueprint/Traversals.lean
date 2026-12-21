import IGBlueprint.RayFamilies

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-! A traversal remembers its own positive time interval. The lifted
argument of a short directed secant and its additive height offset
are separate data. The offset is constant on the indicated sheet. -/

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

def localArc (a : Passage) (s : ℝ) :=
  ∃ d : ℝ, 0 < d ∧ Icc (s-d) (s+d) ⊆ a.I ∧
    ContinuousOn a.pos (Icc (s-d) (s+d)) ∧ InjOn a.pos (Icc (s-d) (s+d)) ∧
    liftedSecants (Icc (s-d) (s+d)) a.pos a.arg

/-- Fresh in the history up to just past s. Later returns need not
be fresh. For a specified longer traversal use isolatedIn. -/
def isolatedIn (a : Passage) (J : Set ℝ) (s : ℝ) :=
  a.localArc s ∧ s ∈ J ∧
  ∀ N ∈ 𝓝 s, a.pos s ∉ closure (a.pos '' (J \ N))

def fresh (a : Passage) (s : ℝ) := a.isolatedIn (a.I ∩ Iic s) s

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

def sameOut (a b : Passage) (s t : ℝ) :=
  ∃ u ∈ a.I, ∃ v ∈ b.I, s < u ∧ t < v ∧ a.piece s u = b.piece t v

def sameIn (a b : Passage) (s t : ℝ) :=
  ∃ u ∈ a.I, ∃ v ∈ b.I, u < s ∧ v < t ∧ a.piece u s = b.piece v t

def pairedAt (a b : Passage) (s t : ℝ) :=
  a.localArc s ∧ b.localArc t ∧ a.pos s = b.pos t

def freshAt (a b : Passage) (s t : ℝ) :=
  a.fresh s ∧ b.fresh t ∧ a.pos s = b.pos t

def shared (a b : Passage) :=
  ∃ s ∈ a.I, ∃ t ∈ b.I, a.sameOut b s t

def sharedAny (a b : Passage) :=
  ∃ s ∈ a.I, ∃ u ∈ a.I, ∃ t ∈ b.I, ∃ v ∈ b.I, s < u ∧ t ≠ v ∧
    a.piece s u = b.piece t v

def agreesOn (a b : Passage) (k s u t v : ℝ) :=
  a.piece s u = b.piece t v ∧
  ∀ x ∈ Icc s u, ∀ y ∈ Icc t v, a.pos x = b.pos y →
    ∀ᶠ z in 𝓝 ((x,y),(x,y)),
      let p := z.1; let q := z.2;
      p.1 ∈ Icc s u → p.2 ∈ Icc t v → q.1 ∈ Icc s u → q.2 ∈ Icc t v →
      p.1 < q.1 → p.2 < q.2 → a.pos p.1 = b.pos p.2 → a.pos q.1 = b.pos q.2 →
      a.offset + chi k * a.arg p.1 q.1 = b.offset + chi k * b.arg p.2 q.2

end Passage

end IGBlueprint
