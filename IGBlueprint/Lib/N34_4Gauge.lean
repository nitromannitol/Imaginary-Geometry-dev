import IGBlueprint.Lib.N34_4RuleTwin
import IGBlueprint.Lib.N34_4CofinalPair

/-! Node 34.4: the lift index of `Passage.fromRay` does not enter the meeting rule of a flow seed.
The projection shifts the argument of the passage of index `j` by `j` full turns and its offset by
`-j` periods, so all heights are unchanged. A rule given for one pair of indices holds for all. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N34_4

open IGBlueprint.Lib.N28_4 (Tame)

private theorem secants_deck (I : Set ℝ) (v : ℝ → ℂ) (j : ℤ) :
    logSecants I (deck j ∘ v) = logSecants I v := by
  have h : ∀ s t, (deck j ∘ v) t - (deck j ∘ v) s = v t - v s := by
    intro s t; simp [deck]
  unfold logSecants liftedSecants
  simp only [h]

private theorem exp_deck (j : ℤ) (w : ℂ) : Complex.exp (deck j w) = Complex.exp w := by
  refine Complex.exp_eq_exp_iff_exists_int.2 ⟨j, ?_⟩
  unfold deck fullTurn
  push_cast
  ring

private theorem expTurn_deck (j : ℤ) (u v : ℂ) :
    expTurn (deck j u) (deck j v) = expTurn u v + fullTurn * j := by
  have h : deck j v - deck j u = v - u := by simp [deck]
  have h' : deck j u = deck j v ↔ u = v := by simp [deck]
  unfold expTurn
  simp only [h, h']
  have him : (deck j u).im = u.im + fullTurn * j := by simp [deck]
  rw [him]; ring

private theorem pos_gauge (U : Window) (z : ℂ) (y : Ray) (p : Seed) (θ : ℝ) (i j : ℤ) :
    (Passage.fromRay U z y p θ i).pos = (Passage.fromRay U z y p θ j).pos := by
  funext r
  change Complex.exp (deck i (Ray.logPath (around U z) y r)) + z =
    Complex.exp (deck j (Ray.logPath (around U z) y r)) + z
  rw [exp_deck, exp_deck]

private theorem arg_gauge (U : Window) (z : ℂ) (y : Ray) (p : Seed) (θ : ℝ) (i j : ℤ) (a b : ℝ) :
    (Passage.fromRay U z y p θ i).arg a b =
      (Passage.fromRay U z y p θ j).arg a b + fullTurn * ((i - j : ℤ) : ℝ) := by
  change logSecants _ (deck i ∘ Ray.logPath (around U z) y) a b +
      expTurn (deck i (Ray.logPath (around U z) y a)) (deck i (Ray.logPath (around U z) y b)) =
    logSecants _ (deck j ∘ Ray.logPath (around U z) y) a b +
      expTurn (deck j (Ray.logPath (around U z) y a))
        (deck j (Ray.logPath (around U z) y b)) + fullTurn * ((i - j : ℤ) : ℝ)
  rw [secants_deck, secants_deck, expTurn_deck, expTurn_deck]
  push_cast; ring

/-- The passages of two indices are twins. -/
theorem fromRay_twin (U : Window) (z : ℂ) (y : Ray) (p : Seed) (θ : ℝ) (i j : ℤ) (s : ℝ) :
    Twin (Passage.fromRay U z y p θ i) (Passage.fromRay U z y p θ j) s (i - j)
      (OrderIso.refl ℝ) :=
  ⟨Eventually.of_forall fun r => congrFun (pos_gauge U z y p θ i j) r,
    Eventually.of_forall fun q _ => arg_gauge U z y p θ i j q.1 q.2⟩

/-- The passage of any index of a tame passage is tame. -/
theorem tame_gauge (U : Window) (z : ℂ) (y : Ray) (p : Seed) (θ : ℝ) (i j : ℤ)
    (h : Tame (Passage.fromRay U z y p θ j)) : Tame (Passage.fromRay U z y p θ i) := by
  have hp := pos_gauge U z y p θ i j
  refine ⟨h.all, hp ▸ h.cont, fun s => ?_, ?_⟩
  · obtain ⟨d, hd, hI, hc, hi, ha, ha'⟩ := h.arcs s
    refine ⟨d, hd, hI, hp ▸ hc, hp ▸ hi, ?_, fun q hq => ?_⟩
    · have : Function.uncurry (Passage.fromRay U z y p θ i).arg =
          fun q => Function.uncurry (Passage.fromRay U z y p θ j).arg q +
            fullTurn * ((i - j : ℤ) : ℝ) := by
        funext q; exact arg_gauge U z y p θ i j q.1 q.2
      rw [this]; exact ha.add continuousOn_const
    · rw [arg_gauge U z y p θ i j, hp]
      have := ha' q hq
      unfold ArgOf at this ⊢
      have hc : cis ((Passage.fromRay U z y p θ j).arg q.1 q.2 + fullTurn * ((i - j : ℤ) : ℝ)) =
          cis ((Passage.fromRay U z y p θ j).arg q.1 q.2) := by
        have h1 : cis (fullTurn * ((i - j : ℤ) : ℝ)) = 1 := by
          unfold cis fullTurn
          exact Complex.exp_eq_one_iff.2 ⟨i - j, by push_cast; ring⟩
        unfold cis at h1 ⊢
        rw [Complex.ofReal_add, add_mul, Complex.exp_add, h1, mul_one]
      rw [hc]
      exact this
  · have := h.proper
    rwa [hp]

/-- **The lift index does not enter the rule of a meeting.** -/
theorem rule_gauge {k θ φ : ℝ} (hk : 0 < k) (U V : Window) (z w : ℂ) (y y' : Ray)
    (m n m' n' : ℤ) (s t : ℝ) (ha : Tame (Passage.fromRay U w y (.flow k 0 0) φ 0))
    (hb : Tame (Passage.fromRay V z y' (.flow k 0 0) θ 0))
    (h : let a := Passage.fromRay U w y (.flow k 0 0) φ m'
      let b := Passage.fromRay V z y' (.flow k 0 0) θ n'
      (a.sameIn b s t → a.matchedIn b k s t ∧ a.matchedOut b k s t) ∧
        (¬ a.sameIn b s t → a.rule b k s t)) :
    let a := Passage.fromRay U w y (.flow k 0 0) φ m
    let b := Passage.fromRay V z y' (.flow k 0 0) θ n
    (a.sameIn b s t → a.matchedIn b k s t ∧ a.matchedOut b k s t) ∧
      (¬ a.sameIn b s t → a.rule b k s t) := by
  have hr : (Seed.flow k 0 0).r = period k := flow_r_period hk
  have off : ∀ (W : Window) (u : ℂ) (x : Ray) (ψ : ℝ) (j : ℤ),
      (Passage.fromRay W u x (.flow k 0 0) ψ j).offset =
        -ψ * (Seed.flow k 0 0).σ - (j : ℝ) * period k := by
    intro W u x ψ j
    change -ψ * (Seed.flow k 0 0).σ - (j : ℝ) * (Seed.flow k 0 0).r = _
    rw [hr]
  intro a b
  refine meet_twin (tame_gauge _ _ _ _ _ m 0 ha) (tame_gauge _ _ _ _ _ n 0 hb)
    (tame_gauge _ _ _ _ _ m' 0 ha) (tame_gauge _ _ _ _ _ n' 0 hb)
    (fromRay_twin U w y _ φ m m' s) (fromRay_twin V z y' _ θ n n' t) ?_ h.1 h.2
  rw [off U w y φ m, off V z y' θ n, off U w y φ m', off V z y' θ n']
  push_cast; ring

/-- **The tied form.** Suppose that at the time `s` of a ray from `w`, some lift of it obeys the rule
with every meeting of a ray from `z`, some index being chosen for the ray from `z` at each meeting.
Then every lift obeys it with every sheet of the ray from `z`, in particular with the sheet
which passes a prescribed point `ζ` of the log plane about `z`. -/
theorem tied_of_every {k θ φ : ℝ} (hk : 0 < k) (z w : ℂ) (y y' : Ray) (s : ℝ) (m : ℤ)
    (ha : Tame (Passage.fromRay ⊤ w y (.flow k 0 0) φ 0))
    (hb : Tame (Passage.fromRay ⊤ z y' (.flow k 0 0) θ 0))
    (h : ∀ t, Ray.live (around ⊤ z) y' t →
      (Passage.fromRay ⊤ z y' (.flow k 0 0) θ 0).pos t =
        (Passage.fromRay ⊤ w y (.flow k 0 0) φ 0).pos s →
      ∃ n : ℤ, let a := Passage.fromRay ⊤ w y (.flow k 0 0) φ m
        let b := Passage.fromRay ⊤ z y' (.flow k 0 0) θ n
        (a.sameIn b s t → a.matchedIn b k s t ∧ a.matchedOut b k s t) ∧
          (¬ a.sameIn b s t → a.rule b k s t))
    (ζ : ℂ) (hζ : Complex.exp ζ + z = (Passage.fromRay ⊤ w y (.flow k 0 0) φ 0).pos s)
    (m' n : ℤ) (t : ℝ) (hlive : Ray.live (around ⊤ z) y' t)
    (hn : (Passage.logLine (around ⊤ z) y' (.flow k 0 0) θ n).pos t = ζ) :
    let a := Passage.fromRay ⊤ w y (.flow k 0 0) φ m'
    let b := Passage.fromRay ⊤ z y' (.flow k 0 0) θ n
    (a.sameIn b s t → a.matchedIn b k s t ∧ a.matchedOut b k s t) ∧
      (¬ a.sameIn b s t → a.rule b k s t) := by
  have hpos : (Passage.fromRay ⊤ z y' (.flow k 0 0) θ n).pos t =
      (Passage.fromRay ⊤ w y (.flow k 0 0) φ 0).pos s := by
    rw [← hζ, ← hn]; rfl
  rw [congrFun (pos_gauge ⊤ z y' (.flow k 0 0) θ n 0) t] at hpos
  obtain ⟨n', h'⟩ := h t hlive hpos
  exact rule_gauge hk ⊤ ⊤ z w y y' m' n m n' s t ha hb h'

end IGBlueprint.Lib.N34_4
