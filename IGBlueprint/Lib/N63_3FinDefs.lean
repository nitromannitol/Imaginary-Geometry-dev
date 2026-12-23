import IGBlueprint.S63GraphsData
import IGBlueprint.Lib.N63_3FinCmp
import IGBlueprint.Lib.N63_1FinStp
import IGBlueprint.Lib.N62_7FinAll
import IGBlueprint.Lib.N62_6FinDefs

/-!
# Node 63.3: the statement, and the steps

For a clean host `d` (disk of the label `i`, target the label `j`), a point `u` of the half-plane and a side `s`:
* `zr a`: the completion of the arrival `a` of `u` as a function on `[0, turns + 2]`: the stem, then the copies. Each copy is `nmap a j` of the path
  `nrun a j`; for a launch from the left corner chart and path are reflected, so that `nmap a j` is conformal.
* `qr d s`: the bank of the target of the host on `[0, qe d s]`: the plane ray up to the switch (time `1`), then the arc of the common disk.
* `Agn a t`: at the time `t` the completion is at a genuine point against the direction of the wall, or it lands there with no way to go on.
* `Follows`: a plane ray which arrives with the curve goes on with it. `Onw`: after its visit the ray runs along a wall.

The steps are almost sure statements for each clean host (`Every`), each stands alone. `HostStep` is the comparison in one host; `N63_3FinAsm` has
the assembly.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N63_3Fin

open IGBlueprint IGBlueprint.Lib
export IGBlueprint (byReturns)
export IGBlueprint.Lib.N56_9Fin (geometricBanks liftedGeometry)
export IGBlueprint (earlyBanks markedMerge sameReturnTails readsArms)
export IGBlueprint.Lib.N50_2Fin (Dev49_5 Inp Every Cln Rays lst hst)
export IGBlueprint.Host (depth foot fresh old common outD active finalArc oldSide follows)

/-! ### The statement -/

section Stmt

/-- `returnLaw`. -/
abbrev returnLaw := N62_7Fin.returnLaw N43_3Fin.flip N47_2Fin.jointGraph
/-- `Arrival.pieces`. -/
abbrev pieces := N62_7Fin.pieces N43_3Fin.flip N47_2Fin.jointGraph
/-- `Arrival.completed`. -/
abbrev completed := N62_7Fin.completed N43_3Fin.flip N47_2Fin.jointGraph

/-- **63.3**. -/
def Goal : Prop := ∀ (K : ℝ) (u : ℂ) (_hK : narrow K) (_hu : u ∈ H),
    liftedGeometry K .bare u ∧ ∀ s, byReturns K .bare u s ∧
    (6 ≤ K → ∀ᵐ g ∂Word.bare.field K,
      (outwardArrival K .bare u (s.θ+π) g).index = s.select 1 0)

end Stmt

/-! ### The objects -/

/-- The arrival of `u` with the field of the host. -/
abbrev arr (d : Host) (u : ℂ) (s : Side) : Arrival := outwardArrival d.K .bare u (s.θ+π) d.g

/-- The chart of the copy `j`, conformal for both launches. -/
def nmap (a : Arrival) (j : ℕ) : SphereMap :=
  a.stem.hydroChart ∘ translate (a.port a.chosen) ∘ (if j < a.turns then targetMap (-(a.chosen.sign*a.width)) else id)

/-- The path of the copy `j` in the chart `nmap a j`. -/
def nrun (a : Arrival) (j : ℕ) : Curve := (N62_7Fin.chord N43_3Fin.flip N47_2Fin.jointGraph a j).map a.chosen.toRight

/-- The number of the copy at the time `t`. -/
def num (t : ℝ) : ℕ := ⌈t⌉₊ - 2

/-- **The completion** as a function on `[0, turns + 2]`. -/
def zr (a : Arrival) (t : ℝ) : Sph := if t ≤ 1 then a.stem.run t else nmap a (num t) ((nrun a (num t)).run (t - 1 - num t))

/-- The end of the completion. -/
def ze (a : Arrival) : ℝ := a.turns + 2

/-- Genuine contacts against the wall. -/
def Agn (a : Arrival) (t : ℝ) : Prop :=
  (t = 1 ∧ 0 < a.chosen.sign*a.x) ∨ ∃ r ∈ Ioo (0 : ℝ) 1, t = a.turns + 1 + r ∧
    ∃ x p : ℝ, (nrun a a.turns).run r = realPt x ∧ nmap a a.turns (realPt x) = realPt p ∧ 0 < x*p

/-- The plane ray of the label `l`. -/
def ray (d : Host) (l : ℕ) (s : Side) : Passage := Passage.ray ⊤ (d.b.label l) (d.b.ray l s) d.k s.opp.θ

/-- The points of a passage. -/
def Ps (Y : Passage) (r : ℝ) : Sph := pt (Y.pos r)

/-- A plane ray which arrives with the curve `g` at the time `t`. -/
def Arr (d : Host) (s : Side) (g : ℝ → Sph) (t : ℝ) (l : ℕ) (v : ℝ) : Prop :=
  (ray d l s).localArc v ∧ Inc (d.outC ∘ g) (Ps (ray d l s)) t v

/-- Each plane ray which arrives with `g` goes on with `g`. -/
def Follows (d : Host) (s : Side) (g : ℝ → Sph) (t : ℝ) : Prop :=
  ∀ l v, Arr d s g t l v → Out (d.outC ∘ g) (Ps (ray d l s)) t v

/-- After the time `v` the passage runs along the walls. -/
def Onw (d : Host) (Y : Passage) (v : ℝ) : Prop := ∃ v' > v, ∀ r ∈ Icc v v', ∃ x : ℝ, Ps Y r = d.outC (realPt x)

/-- Each plane ray which arrives with `g` runs along a wall afterwards. -/
def Merges (d : Host) (s : Side) (g : ℝ → Sph) (t : ℝ) : Prop := ∀ l v, Arr d s g t l v → Onw d (ray d l s) v

/-- Near the time `T` the curve `f` is a plane ray. -/
def Plane (d : Host) (s : Side) (f : ℝ → Sph) (T : ℝ) : Prop :=
  ∃ l v, Arr d s f T l v ∧ Out (d.outC ∘ f) (Ps (ray d l s)) T v

/-- The curve runs along the line on no interval. -/
def Opens (f : ℝ → Sph) (R : ℝ) : Prop := ∀ T ∈ Ico 0 R, ∀ T' > T, ∃ r ∈ Ioo T T', f r ∈ half

/-- The part of the plane ray of the host up to the switch, with the first shore. -/
def pre (d : Host) (s : Side) : Curve := (Classical.epsilon (follows d s)).join ((oldSide d s).map (outD d))

/-- **The bank of the target of the host** as a function on `[0, qe d s]`. -/
def qr (d : Host) (s : Side) (T : ℝ) : Sph := if T ≤ 1 then d.invC ((pre d s).run T) else common d ((finalArc d s).run (T-1))

/-- The end of the bank. -/
def qe (d : Host) (s : Side) : ℝ := if active d s then 2 else 1

/-- At the time `T` the bank is on a fresh shore. -/
def Fre (d : Host) (s : Side) (T : ℝ) : Prop :=
  active d s ∧ ∃ r ∈ Ioo (0 : ℝ) 1, T = 1+r ∧ ∃ e, (finalArc d s).run r ∈ fresh d e

/-! ### The steps for the bank of the host -/

/-- `f` on `[0, R]` is a parametrization of the curve `C`, and it is at the end of `C` only at the end. -/
structure Par (f : ℝ → Sph) (R : ℝ) (C : Curve) : Prop where
  pos : 0 < R
  cont : ContinuousOn f (Icc 0 R)
  sub : ∀ t ∈ Icc 0 R, f t ∈ closure half
  eq : C = Curve.ofFun fun x => f (R*x)
  last : f R = pole
  only : ∀ t ∈ Icc 0 R, f t = pole → t = R

/-- **The bank as a function.** It visits the line for the first time at a time `T₀`, at the latest at the switch. -/
def BankStep : Prop := Inp → N63_1Fin.Statement → Every fun d => ∀ s, Par (qr d s) (qe d s) ((geometricBanks d.K .bare d.q d.g s).map (coverOut d.q)) ∧
  Opens (qr d s) (qe d s) ∧ ∃ T₀ ∈ Ioc (0 : ℝ) 1, (∀ T ∈ Ico 0 T₀, qr d s T ∈ half) ∧ qr d s T₀ ∉ half ∧ (T₀ = 1 → active d s)

/-- **The stem of the target is the first part of its bank**, for almost every field, with the target held fixed. (A half-plane ray is chosen for each start
point apart, so this is not a statement about the random target `d.q` and the field `d.g` of one host.) For the assembly only. -/
def StemForm : Prop := Inp → Every fun d => ∀ᵐ g ∂Word.bare.field d.K, N50_2Fin.Stems d.K d.q g

/-- **The bank is a plane ray off the fresh shores and the switch.** -/
def PlaneStep : Prop := Inp → N63_1Fin.Statement → Every fun d => ∀ s, (∀ T ∈ Ioo (0 : ℝ) 1, Plane d s (qr d s) T) ∧
  ∀ T ∈ Ioo 1 (qe d s), Plane d s (qr d s) T ∨ Fre d s T

/-- **At the switch the plane ray runs into the wall.** -/
def SwitchStep : Prop := Inp → N63_1Fin.Statement → Every fun d => ∀ s, active d s → ∃ l v, Arr d s (qr d s) 1 l v ∧ Onw d (ray d l s) v

/-- **The visits to the fresh shores are records.** -/
def RecordStep : Prop := Inp → N63_1Fin.Statement → Every fun d => ∀ s T, Fre d s T →
  ∃ e : Side, ∃ p ∈ e.ray, ∃ p₁ : ℝ, qr d s T = realPt p ∧ qr d s 1 = realPt p₁ ∧ e.sign*p₁ < e.sign*p

/-! ### The steps for the completion -/

/-- **The completion as a function.** -/
def ReturnStep : Prop := Inp → ∀ u ∈ H, Every fun d => ∀ s, let a := arr d u s
  a.regularHit ∧ Par (zr a) (ze a) (completed a) ∧ Opens (zr a) (ze a) ∧ (∀ t ∈ Ioo (0 : ℝ) 1, zr a t ∈ half) ∧
    ∀ t ∈ Ico 1 (ze a), Agn a t → ∀ r < t, (∀ q ∈ Ioo r t, ¬ Agn a q) → ∃ r' ∈ Ico r t, ∀ q ∈ Ioo r' t, zr a q ∈ half

/-- **A plane ray follows a copy** at the points of the slit which are not against the wall. -/
def CopyStep : Prop := Inp → ∀ u ∈ H, Every fun d => ∀ s, let a := arr d u s
  ∀ j ≤ a.turns, ∀ t ∈ Ioo (j + 1 : ℝ) (j + 2), ¬ Agn a t → Follows d s (zr a) t

/-- **A plane ray follows the completion at its later returns to the landing point.** -/
def JointStep : Prop := Inp → N62_6Fin.Goal62_6 → ∀ u ∈ H, Every fun d => ∀ s, let a := arr d u s
  ∀ j : ℕ, 1 ≤ j → j ≤ a.turns → Follows d s (zr a) (j + 1)

/-- **A plane ray follows the first copy at the landing**, when the launch is not against the wall. -/
def LandStep : Prop := Inp → ∀ u ∈ H, Every fun d => ∀ s, let a := arr d u s
  ¬ Agn a 1 → Follows d s (zr a) 1

/-- **Against the wall** a plane ray runs into the wall. -/
def AgainstStep : Prop := Inp → ∀ u ∈ H, Every fun d => ∀ s, let a := arr d u s
  ∀ t ∈ Ico 1 (ze a), Agn a t → Merges d s (zr a) t

/-- **The order of the genuine points.** -/
def OrderStep : Prop := Inp → ∀ u ∈ H, Every fun d => ∀ s, let a := arr d u s
  ∀ r ∈ Ico 1 (ze a), ∀ t ∈ Ioo r (ze a), Agn a r → ¬ Agn a t → ∀ e : Side, ∀ p ∈ e.ray, ∀ p₁ : ℝ,
    zr a t = realPt p → zr a r = realPt p₁ → ¬ e.sign*p₁ < e.sign*p

/-! ### The steps for both -/

/-- **At the switch** the arc of the common disk and the completion are the same launch. -/
def LaunchStep : Prop := Inp → N63_1Fin.Statement → ∀ u ∈ H, Every fun d => ∀ s, let a := arr d u s
  active d s → ∀ t ∈ Ico 1 (ze a), Agn a t → (∃ r < t, ∀ q ∈ Ioo r t, zr a q ∈ half) → Inc (qr d s) (zr a) 1 t → Out (qr d s) (zr a) 1 t

/-- **On a fresh shore** the arc of the common disk and the completion go on together. -/
def FreshStep : Prop := Inp → N63_1Fin.Statement → ∀ u ∈ H, Every fun d => ∀ s, let a := arr d u s
  ∀ T t, Fre d s T → t ∈ Ico 1 (ze a) → Agn a t → Inc (qr d s) (zr a) T t → Out (qr d s) (zr a) T t

/-! ### One host, and all targets -/

/-- **The comparison in one host**: when the stem of `u` joins the stem of the target of the host, the bank of the target is the completion of `u`
from there on. -/
def HostStep : Prop := Inp → N63_1Fin.Statement → N62_6Fin.Goal62_6 → ∀ u ∈ H, Every fun d => ∀ s, let a := arr d u s
  ∀ p ∈ Ico (0 : ℝ) 1, ∀ T₀ T₁ φ, T₁ ∈ Ico 0 T₀ → T₀ ≤ 1 → qr d s T₀ ∉ half → (∀ T ∈ Ioo T₁ T₀, qr d s T ∈ half) →
    Agr (qr d s) (zr a) T₁ T₀ p 1 φ → ∃ ψ, Agr (qr d s) (zr a) T₁ (qe d s) p (ze a) ψ ∧ EqOn ψ φ (Icc T₁ T₀)

end IGBlueprint.Lib.N63_3Fin
