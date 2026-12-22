import IGBlueprint.Lib.N27_1RayLog
import IGBlueprint.Lib.N27_1WallGap
import IGBlueprint.Lib.N29_1Fresh
import IGBlueprint.Lib.N29_1Deck

/-! Node 27.1 (igc-c2), interface e4 (b): **turn translation of the wall index**
(better/27.1 step 2: "Translating by `e − l` retains the geometry and sets the wall turn to `e`
by the launch formula").

`Ray.addIndex γ i` adds `i` full turns to every stage driver and changes nothing else.
* The live set, the points, the fronts, the decoded geometries, the range, freshness and landing
  all read only `η`, so they are unchanged (`rangeAt_addIndex`, `fresh_addIndex`,
  `lands_addIndex`; all definitional).
* The log path moves by the deck `i` (`logPath_addIndex`, from Lib `N29_1.tipLog_addIndex`).
* So `Passage.ray` keeps its live set and positions. Its secant arguments gain `i·fullTurn`
  (`N29_1.logSecants_deck`, `N29_1.expTurn_deck`).
* Its terminal index moves by `i` (`terminalIndex_addIndex`).
* With `WallGap.ray_wallGap_iff`, a wall-trial ray with terminal index `l` becomes, after
  translation by `e.select 0 1 − l`, a ray with the wall gap of side `e`
  (`wallGap_addIndex`).

The measure half of step 2 is not here: positivity of the translated event. It is **false** for
the full maximal law, where the indices are a.s. a measurable function of the geometry
(H26 clause 2, `Law.exists_index_decoder`), so the translate is singular. The paper translates
only the *stopped marginal through first radius 1/2* (an S04 Cameron–Martin shift of the field
near `I` by a multiple of the period). The continuation is then compared on the tube
(step 3). -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

namespace TurnShift

theorem rangeAt_addIndex (U : Window) (z : ℂ) (γ : Ray) (i : ℤ) :
    Ray.rangeAt U z (γ.addIndex i) = Ray.rangeAt U z γ := rfl

theorem fresh_addIndex (U : Window) (z : ℂ) (γ : Ray) (i : ℤ) (s : ℝ) :
    Ray.fresh U z (γ.addIndex i) s ↔ Ray.fresh U z γ s := Iff.rfl

theorem lands_addIndex (U : Window) (z : ℂ) (γ : Ray) (i : ℤ) (w : Sph) :
    Ray.lands U z (γ.addIndex i) w ↔ Ray.lands U z γ w := Iff.rfl

theorem logPath_addIndex (U : Window) (γ : Ray) (i : ℤ) (t : ℝ) :
    Ray.logPath U (γ.addIndex i) t = deck i (Ray.logPath U γ t) :=
  N29_1.tipLog_addIndex (e := Ray.atClock U γ t) i t

theorem logLine_addIndex (U : Window) (γ : Ray) (i : ℤ) :
    deck 0 ∘ Ray.logPath U (γ.addIndex i) = deck i ∘ (deck 0 ∘ Ray.logPath U γ) := by
  funext t
  simp only [Function.comp, logPath_addIndex, RayLog.deck_zero]

theorem ray_pos (U : Window) (z : ℂ) (γ : Ray) (k θ : ℝ) (i : ℤ) :
    (Passage.ray U z (γ.addIndex i) k θ).pos = (Passage.ray U z γ k θ).pos := by
  funext t
  show Complex.exp ((deck 0 ∘ Ray.logPath (around U z) (γ.addIndex i)) t) + z =
    Complex.exp ((deck 0 ∘ Ray.logPath (around U z) γ) t) + z
  rw [logLine_addIndex, Function.comp_apply, N29_1.exp_deck]

theorem ray_arg (U : Window) (z : ℂ) (γ : Ray) (k θ : ℝ) (i : ℤ) (u t : ℝ) :
    (Passage.ray U z (γ.addIndex i) k θ).arg u t =
      (Passage.ray U z γ k θ).arg u t + i * fullTurn := by
  show logSecants {t | Ray.live (around U z) γ t}
      (deck 0 ∘ Ray.logPath (around U z) (γ.addIndex i)) u t +
      expTurn ((deck 0 ∘ Ray.logPath (around U z) (γ.addIndex i)) u)
        ((deck 0 ∘ Ray.logPath (around U z) (γ.addIndex i)) t) =
    logSecants {t | Ray.live (around U z) γ t} (deck 0 ∘ Ray.logPath (around U z) γ) u t +
      expTurn ((deck 0 ∘ Ray.logPath (around U z) γ) u)
        ((deck 0 ∘ Ray.logPath (around U z) γ) t) + i * fullTurn
  rw [logLine_addIndex, N29_1.logSecants_deck]
  simp only [Function.comp_apply]
  rw [N29_1.expTurn_deck i]
  ring

theorem tendsto_add_const_iff' {α : Type*} {l : Filter α} {f : α → ℝ} {a c : ℝ} :
    Tendsto (fun t => f t + c) l (𝓝 (a + c)) ↔ Tendsto f l (𝓝 a) := by
  constructor
  · intro h
    have := h.sub_const c
    simpa using this
  · intro h
    exact h.add_const c

/-- **The terminal index moves with the turn.** -/
theorem terminalIndex_addIndex (U : Window) (z : ℂ) (γ : Ray) (k θ x : ℝ) (i j : ℤ) :
    (Passage.ray U z (γ.addIndex i) k θ).terminalIndex x (j + i) ↔
      (Passage.ray U z γ k θ).terminalIndex x j := by
  have hpos := ray_pos U z γ k θ i
  have harg : ∀ u, (Passage.ray U z (γ.addIndex i) k θ).arg u =
      fun t => (Passage.ray U z γ k θ).arg u t + i * fullTurn :=
    fun u => funext fun t => ray_arg U z γ k θ i u t
  have hI : (Passage.ray U z (γ.addIndex i) k θ).I = (Passage.ray U z γ k θ).I := rfl
  have key : ∀ u, Tendsto (fun t => (Passage.ray U z γ k θ).arg u t + i * fullTurn)
      (late (Passage.ray U z γ k θ).I)
      (𝓝 ((((x : ℂ) - (Passage.ray U z γ k θ).pos u).arg + ((j + i : ℤ) : ℝ) * fullTurn))) ↔
      Tendsto ((Passage.ray U z γ k θ).arg u) (late (Passage.ray U z γ k θ).I)
        (𝓝 ((((x : ℂ) - (Passage.ray U z γ k θ).pos u).arg + j * fullTurn))) := by
    intro u
    rw [show (((x : ℂ) - (Passage.ray U z γ k θ).pos u).arg + ((j + i : ℤ) : ℝ) * fullTurn) =
      (((x : ℂ) - (Passage.ray U z γ k θ).pos u).arg + j * fullTurn) + i * fullTurn by
        push_cast; ring]
    exact tendsto_add_const_iff'
  unfold Passage.terminalIndex
  rw [hI, hpos]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, h2.mono fun u hu => ⟨hu.1, ?_⟩⟩
    have h := hu.2
    rw [harg u] at h
    exact (key u).1 h
  · rintro ⟨h1, h2⟩
    refine ⟨h1, h2.mono fun u hu => ⟨hu.1, ?_⟩⟩
    rw [harg u]
    exact (key u).2 hu.2

/-- **Translating a wall-trial ray with terminal index `l` by `e.select 0 1 − l` gives the wall
gap of side `e`.** -/
theorem wallGap_addIndex {k : ℝ} (hk : flowing k) {γ : Ray} {x : ℝ} (e : Side) {l : ℤ}
    (hl : (Passage.ray hWin Complex.I γ k 0).terminalIndex x l) :
    (Passage.ray hWin Complex.I (γ.addIndex (e.select 0 1 - l)) k 0).wallGap k x
      (e.sign * lam k) e 0 := by
  rw [ray_wallGap_iff hk]
  have h := (terminalIndex_addIndex hWin Complex.I γ k 0 x (e.select 0 1 - l) l).2 hl
  rwa [show l + (e.select 0 1 - l) = e.select (0 : ℤ) 1 by ring] at h

end TurnShift

end IGBlueprint.Lib.N27_1
