import IGBlueprint.Lib.N69_3FinJto
import IGBlueprint.Lib.N69_3FinJcu
import IGBlueprint.Lib.N69_3FinJmr
import IGBlueprint.Lib.N69_3FinJdi
import IGBlueprint.Lib.N69_3FinPth

/-!
# Node 69.3, `JunctStep`: the stages of the copies as held stages

**`stage_held`**: the strand of a stage of a program in a copy is a held stage. **`held_back`**: held stages on another space with the same law.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N69_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N69_2Fin (cpyN Reg gap_ne stp_valid stp_permits low_window)

attribute [-instance] curveTopology

/-- The stage `m` of the program `q` in the copy `i`. -/
def sta (D : HitBook) (K : ℝ) (u : ℂ) (a : Arrival) (i : ℕ) (q : HitProgram) (m : ℕ) : Outward :=
  Outward.atStage (dual K) (dat K a i) (pln D u a i q) (fldO K a i) m

/-- The strand of a stage with the angle `ψ`, as a held stage. -/
def hst (k ψ : ℝ) (pr : SphereMap → ℕ → ℝ) (x : Outward) : HeldStage := heldS k (x.state.turn k ψ, pr (chf x)) (shift x.state.h (ψ * chi k))

variable {K : ℝ} {w : Word} {u : ℂ} {q : HitProgram}

/-- **The strand of a stage in a copy is a held stage.** -/
theorem stage_held (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) (D : HitBook) (hq : Able q) (i m j : ℕ) (ψ : ℝ) {pr : SphereMap → ℕ → ℝ} (hpr : Measurable pr) :
    ∃ A : HField × HField → HeldStage, heldLaw (dual K) ((w.field K).prod ((⟨[], []⟩ : Word).field (dual K))) A ∧ ∀ᵐ g ∂w.field K, g ∈ Reg K w u →
      ∀ y, (sta D K u (low K w u g) (cpyN (low K w u g) i) q m).state.done = false → (sta D K u (low K w u g) (cpyN (low K w u g) i) q m).index = j →
        ((sta D K u (low K w u g) (cpyN (low K w u g) i) q m).state.turn (dual K) ψ).ready →
          A (g, y) = hst (dual K) ψ pr (sta D K u (low K w u g) (cpyN (low K w u g) i) q m) := by
  have hprob : IsProbabilityMeasure (w.field K) := N7_1F.isProb_word K w
  have hK4 : 4 < K := hK.1
  have hb : (w.outerSteps K).valid := N47_2Fin.outerSteps_valid K w
  obtain ⟨h1, h2, κ, h⟩ := low_rdmL (w := w) hK hu i
  obtain ⟨F, hF, hFe⟩ := exists_charts hu i
  have hG : ∀ᵐ g ∂(w.field K).restrict (Reg K w u), (dat K (low K w u g) (cpyN (low K w u g) i)).permits (dual K) (planR q D F) :=
    h2.mono fun g e => by
      have hg := gap_ne (i := cpyN (low K w u g) i) e.slit.mid
      exact dat_permits hK4 (stp_valid e.slit hb hg)
        (stp_permits hK rfl (by show Side.right.θ + π - π = _; ring) e.slit (min_le_right _ _) hg (low_window hK hw g)) (planR_angles hq)
  obtain ⟨A, hA, hAe⟩ := h.held h1 (N56_9Fin.flowing_dual hK4) (planR_valid hF hq) hG m j ψ hpr
  refine ⟨A, hA, ?_⟩
  filter_upwards [(ae_restrict_iff'₀ h1).1 h2] with g e2 hreg y
  have e2 := e2 hreg
  have e3 : N47_3Fin.planOf q D (F (code (low K w u g))) = pln D u (low K w u g) (cpyN (low K w u g) i) q := by
    unfold pln N47_3Fin.planOf N47_3Fin.hitTurn
    have e : N47_3Fin.logG (F (code (low K w u g))) = N47_3Fin.logG (toD u (low K w u g) (cpyN (low K w u g) i)) := by
      funext l z; exact hFe _ e2.slit ⟨_, (N47_3Fin.mv l z).2, rfl⟩
    rw [e]
  have h3 := hAe (g, y) hreg
  unfold stR at h3
  rw [after_planR, e3] at h3
  exact h3

variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'} {k : ℝ}

/-- **Held stages on another space.** -/
theorem held_back {φ : Ω → Ω'} (hφ : AEMeasurable φ P) (hQ : P.map φ = Q) {A : Ω' → HeldStage} (h : heldLaw k Q A) : heldLaw k P (A ∘ φ) := by
  obtain ⟨κ, h1, h2⟩ := h
  refine ⟨κ, given_back hφ hQ h1, ?_⟩
  have e : P.map (fun x => (((A ∘ φ) x).w, ((A ∘ φ) x).probes)) = Q.map fun x => ((A x).w, (A x).probes) := by
    subst hQ
    exact (AEMeasurable.map_map_of_aemeasurable h1.1 hφ).symm
  rw [e]; exact h2

/-- A held stage, seen from the side `s`. -/
def miS (s : Side) (A : HeldStage) : HeldStage := s.select (miH A) A

theorem held_miS (hk : 0 < k) (s : Side) {A : Ω → HeldStage} (h : heldLaw k P A) : heldLaw k P fun x => miS s (A x) := by
  cases s
  exacts [held_mir hk h, h]

/-- The path of the stage, seen from the side `s`. -/
theorem miS_path (hk : 0 < k) (s : Side) {A : Ω → HeldStage} (h : heldLaw k P A) :
    ∀ᵐ x ∂P, (miS s (A x)).X.path = (A x).X.path.map s.toRight ∧ (miS s (A x)).X.life = (A x).X.life := by
  cases s
  · exact mir_path hk h
  · exact ae_of_all _ fun x => ⟨(N1_1.map_id _).symm, rfl⟩

theorem miS_seen (s : Side) (ψ : ℝ) (pr : SphereMap → ℕ → ℝ) (x : Outward) :
    Seen s (miS s (hst k ψ pr x)) (x.state.turn k ψ) (shift x.state.h (ψ * chi k)) := by
  cases s
  exacts [⟨rfl, rfl⟩, ⟨rfl, rfl⟩]

theorem miS_probes (s : Side) (A : HeldStage) : (miS s A).probes = A.probes := by cases s <;> rfl

end IGBlueprint.Lib.N69_3Fin
