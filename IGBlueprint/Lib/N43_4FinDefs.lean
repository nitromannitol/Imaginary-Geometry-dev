import IGBlueprint.Lib.N43_3FinDefs

/-!
# Node 43.4: the statement in the repaired wording, and the steps

`Statement` is the text of 43.4 of the other group: their `flipField` is `N43_3Fin.flip`, and `N43_3Fin.arm flip` is their
`ArmInput.arm`. (With our frozen constant `flipField` the node is false.)

The proof does not hold a full arm fixed. It uses countably many *relays*: for a rational point `y` of the wrong shore of the
colour `s`, `relay K w s y h` is the boundary chord of angle `s.θ` from `y` in the original field, up to its first point on the
matching shore. After each contact with the wrong shore a full arm runs into the relays from the rational points next to the
contact, so two arms which reach the same contact go on together.

Steps, each of which stands alone (`k ≤ 2` is `8 ≤ K`):
* `RayStep`, `PolarStep`, `SameStep`, `OppStep`: one or two rays from interior seeds;
* `HelpStep`, `RelayStep`: every open excursion of a full arm or of a relay is followed to its end by a ray of a dense list;
* `TurnStep`: the full arm and the relays next to a contact;
* `PairStep`: two rays which end at the same point of the wrong shore of one of them have met before;
* `ChordStep`: a ray which ends at a point of a relay has met the relay before.

Neither 27.6 nor harmonic measure occurs in the assembly (`N43_4FinAsm`). Of 43.3 only the shape of the full arm is used.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N43_4Fin

open IGBlueprint
open IGBlueprint.Lib.N43_3Fin (arm flip inp)

/-- **Node 43.4** in the wording of the other group. -/
def Statement : Prop :=
  ∀ (K : ℝ) (w : Word) (z u : ℂ) (_hK : 8 ≤ K) (_hw : w.twoEnded K) (_hz : z ∈ H) (_hu : u ∈ H),
    ∀ᵐ g ∂w.field K, ∀ s : Side,
      let a := (arm flip (atLabel K w z g) s).path
      let b := (arm flip (atLabel K w u g) s).path
      let c := (arm flip (atLabel K w u g) s.opp).path
      a.trace ∩ c.trace = (if z = u then {pt z} else ∅) ∧
        a.meetsLikeTree b s

/-! ### The curves -/

/-- The ray of colour `s` from the interior point `v`, with its end. -/
def ray (K : ℝ) (w : Word) (s : Side) (v : ℂ) (h : HField) : Curve := halfPath (dual K) s.θ (w.unsigned K) v h

/-- The full arm of colour `s` from `v`. -/
def full (K : ℝ) (w : Word) (s : Side) (v : ℂ) (h : HField) : Curve := (arm flip (inp K w v h) s).path

/-- The closed matching shore of the colour `s`, with both ends. -/
def shore (s : Side) : Set Sph := insert pole (realPt '' {x : ℝ | 0 ≤ s.sign * x})

/-- The boundary chord of colour `s` from the real point `y`, up to the closed matching shore. -/
def relay (K : ℝ) (w : Word) (s : Side) (y : ℝ) (h : HField) : Curve :=
  ((w.unsigned K).line (dual K) y s.θ h).through (shore s)

/-! ### Relations between simple curves, by their traces -/

/-- From the times `t` and `t'` on the curves are the same. -/
def Joins (c : Curve) (t : ℝ) (d : Curve) (t' : ℝ) : Prop :=
  c.run t = d.run t' ∧ c.run '' Icc t 1 = d.run '' Icc t' 1

/-- Just before the time `t` the curve is in the half-plane. -/
def Lands (c : Curve) (t : ℝ) : Prop := ∃ r ∈ Ico 0 t, c.run '' Ioo r t ⊆ half

/-- Every piece of `c` in the half-plane is followed, up to the end `e` of its excursion, by one of the curves `R i`, whose
seed is near a given earlier point. -/
def Helped (c : Curve) (d : ℕ → ℂ) (R : ℕ → Curve) : Prop :=
  ∀ r t : ℝ, 0 ≤ r → r < t → t < 1 → c.run '' Ioc r t ⊆ half → ∀ O ∈ 𝓝 (c.run r),
    ∃ i, ∃ t' ∈ Ioo r t, ∃ q ∈ Ico (0 : ℝ) 1, ∃ e ∈ Ioc t 1, pt (d i) ∈ O ∧ c.run '' Ico t' e ⊆ half ∧ c.run e ∉ half ∧
      c.run t' = (R i).run q ∧ c.run '' Icc t' e = (R i).run '' Icc q 1

/-! ### Rays from interior seeds -/

/-- The shape of a ray. -/
def RayStep : Prop :=
  ∀ (k θ : ℝ) (b : Steps) (v : ℂ), 0 < k → k ≤ 2 → b.valid → v ∈ H →
    ∀ᵐ h ∂b.law, let c := halfPath k θ b v h
      c.Simple ∧ c.start = pt v ∧ c.openTrace ⊆ half ∧ c.finish ∉ half

/-- A ray misses a given point. -/
def PolarStep : Prop :=
  ∀ (k θ : ℝ) (b : Steps) (v v' : ℂ), 0 < k → k ≤ 2 → b.valid → v ∈ H → v' ∈ H → v ≠ v' →
    ∀ᵐ h ∂b.law, pt v' ∉ (halfPath k θ b v h).trace

/-- **Rays of the same angle** go on together after a common interior point. -/
def SameStep : Prop :=
  ∀ (k θ : ℝ) (b : Steps) (v v' : ℂ), 0 < k → k ≤ 2 → b.valid → v ∈ H → v' ∈ H → v ≠ v' →
    ∀ᵐ h ∂b.law, let c := halfPath k θ b v h
      let d := halfPath k θ b v' h
      ∀ p ∈ unitInterval, ∀ q ∈ unitInterval, c.run p = d.run q → c.run p ∈ half → Joins c p d q

/-- **Rays of opposite angles** have no common interior point. -/
def OppStep : Prop :=
  ∀ (k θ : ℝ) (b : Steps) (v v' : ℂ), 0 < k → k ≤ 2 → b.valid → v ∈ H → v' ∈ H → v ≠ v' →
    ∀ᵐ h ∂b.law, Disjoint ((halfPath k θ b v h).trace ∩ half) (halfPath k (θ + π) b v' h).trace

/-! ### The full arms and the relays -/

/-- **Rays follow the excursions of a full arm.** -/
def HelpStep : Prop :=
  ∀ (K : ℝ) (w : Word) (s : Side) (z : ℂ) (d : ℕ → ℂ), 8 ≤ K → w.twoEnded K → z ∈ H → denseList hWin d →
    ∀ᵐ h ∂(w.unsigned K).law, Helped (full K w s z h) d fun i => ray K w s (d i) h

/-- **The shape of a relay**, and the rays which follow its excursions. -/
def RelayStep : Prop :=
  ∀ (K : ℝ) (w : Word) (s : Side) (y : ℝ) (d : ℕ → ℂ), 8 ≤ K → w.twoEnded K → y ∈ s.opp.ray → y ∉ w.breaks → denseList hWin d →
    ∀ᵐ h ∂(w.unsigned K).law, let c := relay K w s y h
      c.Simple ∧ c.start = realPt y ∧ c.openTrace ⊆ half ∪ s.opp.physicalRay ∧ c.finish ∉ half ∧
        Helped c d fun i => ray K w s (d i) h

/-- The side of the wrong shore to which the arm of colour `s` turns at `x`: toward the opening if the cumulative there is
negative, toward the closing otherwise. -/
def ahead (w : Word) (s : Side) (x : ℝ) : Set ℝ := if w.cum s.opp |x| < 0 then {y | |y| < |x|} else {y | |x| < |y|}

/-- The other side. -/
def behind (w : Word) (s : Side) (x : ℝ) : Set ℝ := if w.cum s.opp |x| < 0 then {y | |x| < |y|} else {y | |y| < |x|}

/-- **The full arm after and before a contact.** At the end of an excursion it runs, soon after, into the relays from the
points just ahead. At a contact which is not the end of an excursion it has run, just before, into the relays from the points just
behind. It stays on the relay to its own end. -/
def TurnStep : Prop :=
  ∀ (K : ℝ) (w : Word) (s : Side) (z : ℂ), 8 ≤ K → w.twoEnded K → z ∈ H →
    ∀ᵐ h ∂(w.unsigned K).law, let a := full K w s z h
      ∀ t₀ ∈ Ioo (0 : ℝ) 1, ∀ x ∈ s.opp.ray, a.run t₀ = realPt x → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ q : ℚ, |(q : ℝ) - x| < δ →
        (Lands a t₀ → (q : ℝ) ∈ ahead w s x → ∃ t ∈ Ioo t₀ (t₀ + ε), ∃ v ∈ Ico (0 : ℝ) 1,
          a.run t ∈ half ∧ Joins a t (relay K w s q h) v) ∧
        (¬ Lands a t₀ → (q : ℝ) ∈ behind w s x → ∃ t ∈ Ioo (t₀ - ε) t₀, ∃ v ∈ Ico (0 : ℝ) 1,
          a.run t ∈ half ∧ Joins a t (relay K w s q h) v)

/-- **Two rays with the same end** on the wrong shore of the first. The second one may have either colour. -/
def PairStep : Prop :=
  ∀ (K : ℝ) (w : Word) (s c : Side) (v v' : ℂ), 8 ≤ K → w.twoEnded K → v ∈ H → v' ∈ H → v ≠ v' →
    ∀ᵐ h ∂(w.unsigned K).law, ∀ x ∈ s.opp.ray, (ray K w s v h).finish = realPt x → (ray K w c v' h).finish = realPt x →
      ((ray K w s v h).trace ∩ (ray K w c v' h).trace ∩ half).Nonempty

/-- **A ray which ends on a relay** has met it before. The ray may have either colour. -/
def ChordStep : Prop :=
  ∀ (K : ℝ) (w : Word) (s c : Side) (v : ℂ) (y : ℝ), 8 ≤ K → w.twoEnded K → v ∈ H → y ∈ s.opp.ray → y ∉ w.breaks →
    ∀ᵐ h ∂(w.unsigned K).law, ∀ x ∈ s.opp.ray, (ray K w c v h).finish = realPt x → realPt x ∈ (relay K w s y h).trace →
      ((ray K w c v h).trace ∩ (relay K w s y h).trace ∩ half).Nonempty

/-- What 43.3 says about the shape of a full arm. -/
def ShapeStep : Prop :=
  ∀ (K : ℝ) (w : Word) (s : Side) (z : ℂ), 8 ≤ K → w.twoEnded K → z ∈ H →
    ∀ᵐ h ∂(w.unsigned K).law, let a := full K w s z h
      a.Simple ∧ a.start = pt z ∧ a.finish ∈ s.physicalRay ∧ a.openTrace ⊆ half ∪ s.opp.physicalRay

end IGBlueprint.Lib.N43_4Fin
