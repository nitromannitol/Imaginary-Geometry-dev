import IGBlueprint.Lib.N1_3Bare
import IGBlueprint.Lib.N1_1Marked
import IGBlueprint.Lib.N1_2Tail
import IGBlueprint.Chordal
import IGBlueprint.Lib.SectorSeparation

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

/-! §1. The only chart freedom after fixing the marked side, seed and
target is positive scale. A left family is read after reflection. -/

/-- 1.4. Count in a *single* complementary domain. Include existence
of the boundary extension to avoid an empty chart quantifier. -/
theorem n1_4 (F U : Region) (h : IsContinuum F) (g : IsComp Fᶜ U) :
    (∃ f, Extended f disc U) ∧
    ∀ f, Extended f disc U →
      (∀ p ∈ F, (componentsOf (F \ {p})).Finite →
        (accesses f p).encard ≤ (componentsOf (F \ {p})).encard) ∧
      (∀ p q, p ≠ q → ¬ Interlaced (accesses f p) (accesses f q)) ∧
      {p | 3 ≤ (accesses f p).encard}.Countable := by
  refine ⟨Lib.SphereRiemann.exists_extended h.1 h.2.1 h.2.2.1 h.2.2.2 g, fun f hf => ?_⟩
  have h3 : ∀ p q, p ≠ q → ¬ Interlaced (accesses f p) (accesses f q) :=
    fun p q hpq => Lib.SectorSeparation.not_interlaced hf p q hpq
  exact ⟨fun p _ hfin => Lib.SectorSeparation.accesses_le h.1.isClosed g hf p hfin, h3,
    Lib.N1_4.countable_three_of_not_interlaced f h3⟩

def rayExtreme (c : Curve) (x : ℝ) : ℝ :=
  sSup (insert x (c.realTrace ∩ Ici 0))

/-- Approach the extreme from the unused ray, not from a different incident face. -/
def CarriesMark (f : SphereMap) (c : Curve) (x v : ℝ) : Prop :=
  let m := rayExtreme c x
  0 ≤ v ∧ f (realPt v) = realPt m ∧
  BijOn (f ∘ realPt) (Ioi v) (realPt '' Ioi m)

/-- The law in a slit domain is pushed down from its prime-end chart. -/
def RestartsAs (c : Curve) (μ : Measure Curve) (R : SphereMap → Measure Curve → Prop) : Prop :=
  ∃ U f ν, IsComp (half \ c.trace) U ∧ ChordChart f U c.finish pole ∧ R f ν ∧
    HasLawOn ν (fun d => d.map f) μ

def RestartProperty (μ : Measure Curve) (R : Curve → SphereMap → Measure Curve → Prop) : Prop :=
  IsProbabilityMeasure μ ∧
  (∀ᵐ c ∂μ, IsChord half (pt 0) pole c ∧ volume c.realTrace = 0) ∧
  ∀ S : PrefixStop, S.Valid →
    Conditional (μ.restrict S.live) S.cut S.tail (fun c ν => RestartsAs c ν (R c))

def RightFamily (F : ℝ → Measure Curve) : Prop :=
  ∀ x, 0 ≤ x →
    (∀ a, 0 < a → inChart (dilation a) (F x) = F (a*x)) ∧
    RestartProperty (F x) (fun c f ν => ∃ v, CarriesMark f c x v ∧ ν = F v)

def MarkedFamily (s : Side) (F : ℝ → Measure Curve) :=
  RightFamily fun x => inChart s.toRight (F x)

def TargetFamily (μ : Measure Curve) : Prop :=
  (∀ a, 0 < a → inChart (dilation a) μ = μ) ∧
  RestartProperty μ (fun _ _ ν => ν = μ)

def FirstAtEnd (μ : Measure Curve) : Prop :=
  ∀ᵐ c ∂μ, c.times pole = {1}

def QuadraticVariation (ν : Measure Stage) (q : ℝ) : Prop :=
  ∀ (T : ℝ≥0) (m : ℕ → ℕ) (u : ℕ → ℕ → ℝ≥0),
    (∀ n, Monotone (u n) ∧ u n 0 = 0 ∧ u n (m n) = T) →
    (∀ ε : ℝ≥0, 0 < ε → ∀ᶠ n in atTop, ∀ i < m n, u n (i+1) - u n i ≤ ε) →
    TendstoInMeasure ν (fun n a => ∑ i ∈ Finset.range (m n), (a.W (u n (i+1)) - a.W (u n i))^2)
      atTop (fun _ => q * T)

/-- The ordered pair in the original orientation. The integration using a dummy
Brownian motion when q=0 imposes no extra randomness on the trace. -/
def OneForceConclusion (s : Side) (F : ℝ → Measure Curve) (q ρ : ℝ) : Prop :=
  0 ≤ q ∧ -2 < ρ ∧ ∀ x, 0 ≤ x →
    ∃ ν, IsStageLaw q (.one s (s.sign*x) ρ) ν ∧ HasLawOn ν Stage.path (F x) ∧
      QuadraticVariation ν q ∧ (∀ᵐ a ∂ν, a.life = ⊤ ∧ a.toDrive.transports (.one s (s.sign*x) ρ)) ∧
      (q = 0 → Deterministic (F x) ∧
        ∀ᵐ a ∂ν, ∀ t : ℝ≥0, (a.V s 0 t - a.W t)^2 = x^2 + 2*(ρ+2)*(t : ℝ))

/-- 1.1. One pair for *all* finite distances on the chosen side, including zero. -/
theorem n1_1 (s : Side) (F : ℝ → Measure Curve) (h : MarkedFamily s F) :
    ∃ q ρ, OneForceConclusion s F q ρ := by
  let G := fun x => inChart s.toRight (F x)
  obtain ⟨q,ρ,hq⟩ := Lib.N1_1.GapCutoff.marked_right (G := G)
    (fun x hx => (h x hx).1) (fun x hx => (h x hx).2)
  exact ⟨q,ρ,Lib.N1_1.oneBody_of_right s F q ρ hq⟩

def axis : Curve :=
  Curve.ofFun fun t => if t < 1 then north (t/(1-t)) else pole

def geodesic : Measure Curve := Measure.dirac axis

/-- 1.2. The conformally transported vertical geodesic gives a counterexample
to a strictly positive variance conclusion. -/
theorem n1_2 (s : Side) :
    MarkedFamily s (fun _ => geodesic) ∧
    OneForceConclusion s (fun _ => geodesic) 0 0 ∧
    (∀ x : ℝ, 0 ≤ x → ∃ ν, IsStageLaw 0 (.one s (s.sign*x) 0) ν ∧
      HasLawOn ν Stage.path geodesic ∧ (∀ᵐ a ∂ν, ∀ t, a.W t = 0)) ∧
    ¬ ∃ q ρ, 0 < q ∧ OneForceConclusion s (fun _ => geodesic) q ρ := by
  exact ⟨IGBlueprint.Lib.N1_2.clause1_of_chart s IGBlueprint.Lib.N1_2.chart_at,
    IGBlueprint.Lib.N1_2.clause2 s, IGBlueprint.Lib.N1_2.clause3 s,
    IGBlueprint.Lib.N1_2.clause4 s⟩

def TargetConclusion (μ : Measure Curve) (q : ℝ) : Prop :=
  0 ≤ q ∧ ∃ ν, IsStageLaw q .bare ν ∧ HasLawOn ν Stage.path μ ∧
    QuadraticVariation ν q ∧ ∀ᵐ a ∂ν, a.life = ⊤

/-- 1.3. The extra mark at infinity stays at infinity. It has a separate
variance. Ordinary SLE₂ and the geodesic witness distinct choices. -/
theorem n1_3 (s : Side) :
    (∀ μ, TargetFamily μ → FirstAtEnd μ ∧ ∃ q, TargetConclusion μ q) ∧
    (∀ F, MarkedFamily s F → ∀ x, 0 ≤ x → FirstAtEnd (F x)) ∧
    (let G := fun _ : ℝ => chordal 2 .bare
     MarkedFamily s G ∧ OneForceConclusion s G 2 0 ∧
       TargetFamily geodesic ∧ TargetConclusion geodesic 0) := by
  refine ⟨fun μ h => ⟨?_,Lib.N1_3.target_conclusion h.1 h.2⟩,?_,?_,
    Lib.N1_3.oneBody_bare s (by norm_num),Lib.N1_3.targetFamily_geodesic,
    Lib.N1_3.targetConclusion_geodesic⟩
  · exact Lib.N1_3.firstAtEnd_restart h.2.2.1 h.2.2.2
  · intro F h x hx
    exact Lib.N1_3.firstAtEnd_marked s (F x) (h x hx).2.2.1 (h x hx).2.2.2
  · intro x hx
    simp only [Lib.N1_3.inChart_toRight_bare (show (0 : ℝ) < 2 by norm_num) s]
    exact ⟨fun _ ha => Lib.N1_3.inChart_dil_bare (by norm_num) ha, Lib.N1_3.bare_mark hx⟩

end IGBlueprint
