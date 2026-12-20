import IGBlueprint.Lib.N4_3Finish
import IGBlueprint.Lib.N4_4
import IGBlueprint.Pockets
import IGBlueprint.S02Path
import IGBlueprint.Lib.N4_2Bridge
import IGBlueprint.Lib.N4_7Reg
import IGBlueprint.Lib.N4_7Inv
import IGBlueprint.Lib.N4_7Meas
import IGBlueprint.Lib.N4_5ConditionalAll

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

/-! §4. Boundary turns, first contacts, excursions, and the negligible-slit
argument. Window comparisons and record restarts are in S04Local. -/

def UpperCollar (U : Set ℂ) (F : SphereMap) (x : ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ Metric.ball (x : ℂ) δ ∩ H ⊆ U ∧
    ContinuousOn F (pt '' (Metric.ball (x : ℂ) δ ∩ closure H)) ∧
    (∃ r : ℝ, 0 < r ∧ Metric.ball (value (F (realPt x))) r ∩ H ⊆
      localCoord F '' (Metric.ball (x : ℂ) δ ∩ H)) ∧
    (∀ t ∈ Ioo (x-δ) (x+δ), F (realPt t) = realPt (value (F (realPt t))).re) ∧
    StrictMonoOn (fun t => (value (F (realPt t))).re) (Ioo (x-δ) (x+δ))

/-- 4.2. The path is taken from p to q and the lift is pinned at q. -/
theorem n4_2 (U : Set ℂ) (F : SphereMap) (p q : ℝ) (c : Curve)
    (hU : IsRegion U) (hu : U ⊆ H) (hF : DifferentiableOn ℂ (localCoord F) U)
    (hI : InjOn F (pt '' U)) (hH : MapsTo F (pt '' U) half)
    (hp : UpperCollar U F p) (hq : UpperCollar U F q)
    (hc : Crosscut half c) (h0 : c.start = realPt p) (h1 : c.finish = realPt q)
    (hin : c.openTrace ⊆ pt '' U) (himage : Crosscut half (c.map F))
    (a : ℝ → ℝ) (ha : ContinuousOn a unitInterval) (hn : a 1 = 0)
    (hd : ∀ t ∈ Ioo 0 1, ArgOf (a t) (deriv (localCoord F) (value (c.run t)))) :
    let r := (q-p) * ((value (F (realPt q))).re - (value (F (realPt p))).re)
    (0 < r → a 0 = 0) ∧ (r < 0 → |a 0| = 2*π) := by
  exact IGBlueprint.Lib.N4_2.bridge U F p q c hU hu hF hI hH hp hq hc h0 h1 hin a ha hn hd

def heightsMinus (w : Word) (k x : ℝ) := limUnder (𝓝[<] x) (w.heights k)
def heightsPlus (w : Word) (k x : ℝ) := limUnder (𝓝[>] x) (w.heights k)

def jump (w : Word) (k x : ℝ) := (heightsPlus w k x - heightsMinus w k x) / lam k

def terminalLeft (w : Word) (k x : ℝ) :=
  -(heightsPlus w k x + if 0 < x then period k else 0) / lam k - 1

def terminalRight (w : Word) (k x : ℝ) :=
  (heightsMinus w k x - if x < 0 then period k else 0) / lam k - 1

def FreshLanding (c : Curve) (x : ℝ) : Prop :=
  ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧ c.run b = realPt x ∧
    realPt x ∉ c.run '' Ico 0 b ∧ (c.part a b).Simple ∧ c.run '' Ioo a b ⊆ half ∧
    Disjoint (c.run '' Ioo a b) (c.run '' Icc 0 a)

/-- 4.3. A prescribed finite point, fixed before sampling. The two terminal
readings use the pole chart with real launch derivative. -/
theorem n4_3 (k x : ℝ) (w : Word) (hk : ordinary k) (hw : w.ordered) :
    ∀ᵐ c ∂chordal k w, FreshLanding c x →
      jump w k x ≤ -2 ∧ avoid k ≤ terminalLeft w k x ∧ avoid k ≤ terminalRight w k x := by
  exact Lib.N4_3.reduce_chordal hk.1 hw (Lib.PathMeasurable.aemeasurable_path hk.1 hw)
    (Lib.N4_3.terminal hk hw)

/-- 4.4. No legality restriction on earlier separated cumulatives. -/
theorem n4_4 (k : ℝ) (w : Word) (s : Side) (x : ℝ) (hk : ordinary k)
    (hw : w.ready) (hx : x ∈ w.sites s) (hs : x ∈ s.ray) (hc : crit k < w.cum s |x|) :
    ∀ᵐ a ∂stageLaw k w, ∀ t, a.toDrive.swallows x t → a.η t ≠ (x : ℂ) := by
  exact Lib.N4_4.n4_4 k w s x hk hw hx hs hc

/-- 4.5. Genuine boundary data, calibrated flank, conditionally fresh fields.
Terminal and threshold cases are selected by Pocket.eligible. -/
theorem n4_5 (k : ℝ) (w : Word) (hk : ordinary k) (hw : w.ready) :
    (∀ᵐ a ∂stageLaw k w, SimpleStage a) ∧
    Conditional (paired k w) Prod.fst Prod.snd (PocketFields k w) ∧
    (w.legal → ∀ᵐ c ∂chordal k w, ∀ A, IsComp (H \ c.finiteTrace) A →
      ∃ p : Pocket, p.ofChord c ∧ A = points p.dom) := by
  exact ⟨n2_8 k w hk hw, Lib.N4_5ConditionalAll.C2 hk hw, Lib.N4_5I.C3 k w hk hw⟩

/-- Squared inhomogeneous Sobolev norm of a test in Fourier coordinates, up
to an immaterial positive normalization of the duality bound. -/
def sobolevSq (s : ℝ) (φ : ℂ → ℝ) : ℝ :=
  ∫ ξ : ℂ, (1 + ‖ξ‖^2)^s *
    ‖∫ z : ℂ, (φ z : ℂ) * cis (-(ξ.re*z.re + ξ.im*z.im))‖^2

def NegSobolev {U : Window} (s : ℝ) (h : Fld U) : Prop :=
  ∀ K ⊆ points U, IsCompact K → ∃ C : ℝ, 0 < C ∧ ∀ φ : Test U, tsupport φ ⊆ K →
    (h φ)^2 ≤ C * sobolevSq s φ

def slitRecord {U : Window} (K : Set ℂ) (h : Fld U) : Patch :=
  let V := win (points U \ K)
  ⟨V, restrictField V h⟩

/-- 4.7. The inverse can use the observed domain of the restriction.
In particular equality of two such restrictions implies equality of fields. -/
theorem n4_7 :
    (∀ k : ℝ, ordinary k → ∀ w : Word, w.ready →
      (∀ᵐ c ∂chordal k w, dimH (H ∩ c.finiteTrace) ≤ ENNReal.ofReal (1+k/8)) ∧
      (∀ᵐ p ∂paired k w, ∀ s : ℝ, 0 < s → NegSobolev s p.2)) ∧
    (∀ (s : ℝ) (U : Window), 0 < s → s < 1 →
      ∃ R : Patch → Fld U, Measurable R ∧
        ∀ K ⊆ points U, IsOpen (points U \ K) → dimH K < ENNReal.ofReal (2-2*s) →
          ∀ h : Fld U, NegSobolev s h → R (slitRecord K h) = h) := by
  exact ⟨fun k hk w hw => ⟨Lib.N4_7Meas.conj1 k hk w hw, Lib.N4_7Reg.conj2 k hk w hw⟩,
    Lib.N4_7Inv.conj3⟩

end IGBlueprint
