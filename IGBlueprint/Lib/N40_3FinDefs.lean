import IGBlueprint.Lib.N40_2RepDefs
import IGBlueprint.Lib.N29_12FinFlow
import IGBlueprint.S40ProgramsData

/-!
# Node 40.3: confinement through a switch at contact: the statement and its steps

`Repaired40_3` is the statement of node 40.3: `run` reads the radial path from
`jointDisk` (`Lib/N40_2RepDefs.lean`).

The steps; each of them stands alone:
* `StrandPart`: after its last switch the switched ray is at every time, also at returns to its own past, locally an
  ordinary flow line of the conical field on its sheet (node 28.2 for switched rays). It follows (`N40_3FinStr`) from
  `RecruitPart` (such times exist arbitrarily soon after the switch) and `PersistPart` (a fresh helper is never left).
* The switch itself, in one of two forms. Either `JoinPart`: every ray whose last switch is delayed by a small rational time
  comes near every given later point of the ray. Or `NearPart` and `TipPart`: this for one sequence of delays, for which
  the tip after the delay is not on a wall. `DelayPart` (convergence in probability) implies `NearPart`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N40_3Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N29_12Fin
open IGBlueprint.Lib.N40_2Rep (run)

/-- The shared statement of node 40.3. -/
def Repaired40_3 : Prop :=
  ∀ (K : ℝ) (p : Seed) (C : Set StrictPlan), p.sector K → C.Countable → (∀ u ∈ C, u.valid) →
    ∀ᵐ h ∂wpField p.r, ∀ u ∈ C,
      (lowLine p h.rep).between ((run u p h.rep).lifted p u.first) (highLine p h.rep)

/-- **The switched ray is a strand.** At every time after the last switch the logarithm of the ray follows an ordinary flow
line, of the present angle, of the conical field on the sheet of the logarithm. -/
def StrandPart : Prop :=
  ∀ (K : ℝ) (p : Seed) (u : StrictPlan), p.sector K → u.valid →
    ∀ (hk : flowing p.q) (hG : PlaneGraph (sd p.q)) (F : WPField (sd p.q).r → PlaneRay),
      PlaneVersion (sd p.q) F → ∀ w : ℂ, ∀ᵐ h ∂wpField p.r,
        (run u p h.rep).stages ≠ [] → ∀ t, (∀ i ∈ (run u p h.rep).stages, i.2 < t) →
          Fl (U := ⊤) hk hG F (run u p h.rep).angle w p h.rep (run u p h.rep).e.tipLog t

/-- **Helpers right after the last switch.** At some times arbitrarily soon after the last switch the ray follows an ordinary
flow line. -/
def RecruitPart : Prop :=
  ∀ (K : ℝ) (p : Seed) (u : StrictPlan), p.sector K → u.valid →
    ∀ (hk : flowing p.q) (hG : PlaneGraph (sd p.q)) (F : WPField (sd p.q).r → PlaneRay),
      PlaneVersion (sd p.q) F → ∀ w : ℂ, ∀ᵐ h ∂wpField p.r,
        ∀ a, (∃ i ∈ (run u p h.rep).stages, i.2 = a) → (∀ i ∈ (run u p h.rep).stages, i.2 ≤ a) →
          ∀ ε > 0, ∃ t ∈ Ioo a (a + ε),
            Fl (U := ⊤) hk hG F (run u p h.rep).angle w p h.rep (run u p h.rep).e.tipLog t

/-- **Fresh ordinary rays are not left** at the time `t`: if `exp ∘ u` came into the point along a fresh ordinary ray of the
field on the sheet of `u`, then it goes out along this ray. -/
def Stick {p : Seed} (hk : flowing p.q) (hG : PlaneGraph (sd p.q)) (F : WPField (sd p.q).r → PlaneRay) (φ : ℝ) (w : ℂ)
    (h : PlaneField) (u : ℝ → ℂ) (t : ℝ) : Prop :=
  ∀ (L : Lab) (g : PlaneField) (j : ℕ) (s s' : ℝ), L.ok ⊤ → Gd hk hG F φ w g → Fits (U := ⊤) p.q p h L g →
    Complex.exp (u t) ∈ points L.win → L.sh.log (Complex.exp (u t)) = u t → s < s' →
    (∀ q ≤ s', ln F φ (rs j) g q ∈ points L.win) → Fr (ln F φ (rs j) g) s →
    Complex.exp (u t) = ln F φ (rs j) g s →
    Co (neg fun r => Complex.exp (u r)) (neg (ln F φ (rs j) g)) (-t) (-s) →
      Co (fun r => Complex.exp (u r)) (ln F φ (rs j) g) t s

/-- **Persistence after the last switch**, also at returns to the past. -/
def PersistPart : Prop :=
  ∀ (K : ℝ) (p : Seed) (u : StrictPlan), p.sector K → u.valid →
    ∀ (hk : flowing p.q) (hG : PlaneGraph (sd p.q)) (F : WPField (sd p.q).r → PlaneRay),
      PlaneVersion (sd p.q) F → ∀ w : ℂ, ∀ᵐ h ∂wpField p.r,
        (run u p h.rep).stages ≠ [] → ∀ t, (∀ i ∈ (run u p h.rep).stages, i.2 < t) →
          Stick hk hG F (run u p h.rep).angle w h.rep (run u p h.rep).e.tipLog t

/-- The stop `T`, delayed by the time `q`. -/
def delay (T : PlaneStop) (q : ℝ) : PlaneStop := fun r e => (T r e).map (· + q)

/-- The plan with the changes `v` and one more change. -/
def snoc (θ₀ : ℝ) (v : List (PlaneStop × ℝ)) (T : PlaneStop) (θ : ℝ) : StrictPlan := ⟨θ₀, v ++ [(T, θ)]⟩

/-- **Small delays of the last switch.** At every fixed time the logarithm of the ray with the delayed switch converges in
probability to that of the ray with the switch. -/
def DelayPart : Prop :=
  ∀ (K : ℝ) (p : Seed) (θ₀ : ℝ) (v : List (PlaneStop × ℝ)) (T : PlaneStop) (θ : ℝ), p.sector K → (snoc θ₀ v T θ).valid →
    ∀ q : ℕ → ℝ, (∀ n, 0 < q n) → Tendsto q atTop (𝓝 0) → ∀ t : ℝ,
      TendstoInMeasure (wpField p.r) (fun n h => (run (snoc θ₀ v (delay T (q n)) θ) p h.rep).e.tipLog t) atTop
        fun h => (run (snoc θ₀ v T θ) p h.rep).e.tipLog t

/-- **A sequence of delays, soon after the switch.** The points of the ray soon after the switch are limits of points of the
rays with delayed switch. -/
def NearPart : Prop :=
  ∀ (K : ℝ) (p : Seed) (θ₀ : ℝ) (v : List (PlaneStop × ℝ)) (T : PlaneStop) (θ : ℝ), p.sector K → (snoc θ₀ v T θ).valid →
    ∀ q : ℕ → ℝ, (∀ n, 0 < q n) → Tendsto q atTop (𝓝 0) → ∀ᵐ h ∂wpField p.r,
      let c := run ⟨θ₀, v⟩ p h.rep
      c.done = false → ∀ s, T c.stages c.e = some s → ∃ b > s, ∀ t ∈ Ioo s b,
        (run (snoc θ₀ v T θ) p h.rep).e.tipLog t ∈
          closure (⋃ n, range (run (snoc θ₀ v (delay T (q n)) θ) p h.rep).e.tipLog)

/-- **All small rational delays, soon after the switch.** Every ray with a sufficiently small rational delay of the last switch
comes near a given point of the ray soon after the switch. -/
def JoinPart : Prop :=
  ∀ (K : ℝ) (p : Seed) (θ₀ : ℝ) (v : List (PlaneStop × ℝ)) (T : PlaneStop) (θ : ℝ), p.sector K → (snoc θ₀ v T θ).valid →
    ∀ᵐ h ∂wpField p.r,
      let c := run ⟨θ₀, v⟩ p h.rep
      c.done = false → ∀ s, T c.stages c.e = some s → ∃ b > s, ∀ t ∈ Ioo s b, ∀ ε > 0, ∃ δ > 0,
        ∀ q : ℚ, 0 < q → (q : ℝ) < δ → ∃ r, dist ((run (snoc θ₀ v (delay T q) θ) p h.rep).e.tipLog r)
          ((run (snoc θ₀ v T θ) p h.rep).e.tipLog t) < ε

/-- **The tip is not on a wall** at suitable arbitrarily short times after a stop of the ray. -/
def TipPart : Prop :=
  ∀ (K : ℝ) (p : Seed) (θ₀ : ℝ) (v : List (PlaneStop × ℝ)) (T : PlaneStop) (θ : ℝ), p.sector K → (snoc θ₀ v T θ).valid →
    ∃ q : ℕ → ℝ, (∀ n, 0 < q n) ∧ Tendsto q atTop (𝓝 0) ∧ ∀ n, ∀ᵐ h ∂wpField p.r,
      let c := run ⟨θ₀, v⟩ p h.rep
      c.done = false → ∀ s, T c.stages c.e = some s →
        c.e.tipLog (s + q n) ∉ range (lowLine p h.rep).pos ∧ c.e.tipLog (s + q n) ∉ range (highLine p h.rep).pos

end IGBlueprint.Lib.N40_3Fin
