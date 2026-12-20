import IGBlueprint.Lib.N29_1Dir

/-!
# Node 29.1: projected crossings do not see the deck index

The projections of the log lines `logLine U γ p θ j` have one position for every `j`. Their
secant arguments differ by the constant `fullTurn * j`, which `ArgOf` ignores. Crossings use the
argument only through `localArc`, so the projected crossings of `a i` and `b j` are those of
`a 0` and `b 0` (`crossesAt_project_iff`). The node's clause `A.crossPairs B = ∅` therefore
gives the crossing hypothesis of `ae_between_of_rule` for all deck indices.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N29_1

open IGBlueprint

theorem argOf_add_int_mul {x : ℝ} {z : ℂ} (n : ℤ) : ArgOf (x + n * fullTurn) z ↔ ArgOf x z := by
  have : cis (x + n * fullTurn) = cis x := by
    have := cis_sub_int_mul (x + n * fullTurn) n
    rw [add_sub_cancel_right] at this
    exact this.symm
  simp only [ArgOf, this]

theorem localArc_congr {a a' : Passage} (hI : a.I = a'.I) (hpos : a.pos = a'.pos) {n : ℤ}
    (harg : ∀ s t, a.arg s t = a'.arg s t + n * fullTurn) (s : ℝ) :
    a.localArc s ↔ a'.localArc s := by
  have hfun : Function.uncurry a.arg = fun q => Function.uncurry a'.arg q + n * fullTurn := by
    funext q
    exact harg q.1 q.2
  unfold Passage.localArc liftedSecants
  rw [hI, hpos, hfun]
  constructor
  · rintro ⟨d, hd, hsub, hc, hi, hcont, hargs⟩
    refine ⟨d, hd, hsub, hc, hi, ?_, fun q hq => ?_⟩
    · exact (hcont.sub (continuousOn_const (c := (n : ℝ) * fullTurn))).congr
        (fun q _ => by simp)
    · have := hargs q hq
      rw [harg] at this
      exact (argOf_add_int_mul n).1 this
  · rintro ⟨d, hd, hsub, hc, hi, hcont, hargs⟩
    refine ⟨d, hd, hsub, hc, hi, hcont.add continuousOn_const, fun q hq => ?_⟩
    rw [harg]
    exact (argOf_add_int_mul n).2 (hargs q hq)

theorem crossesAt_congr {a a' b b' : Passage} {s t : ℝ} {e : Side}
    (ha : ∀ s, a.localArc s ↔ a'.localArc s) (hb : ∀ t, b.localArc t ↔ b'.localArc t)
    (hap : a.pos = a'.pos) (hbp : b.pos = b'.pos) :
    a.crossesAt b s t e ↔ a'.crossesAt b' s t e := by
  unfold Passage.crossesAt Passage.pairedAt Flattening.straight Flattening.switched
    Flattening.height
  rw [ha, hb, hap, hbp]

theorem logSecants_deck (I : Set ℝ) (v : ℝ → ℂ) (j : ℤ) :
    logSecants I (deck j ∘ v) = logSecants I v := by
  have hd : ∀ s t, (deck j ∘ v) t - (deck j ∘ v) s = v t - v s := by
    intro s t
    simp only [Function.comp, deck]
    ring
  unfold logSecants liftedSecants
  simp only [hd]

theorem expTurn_deck (j : ℤ) (u v : ℂ) :
    expTurn (deck j u) (deck j v) = expTurn u v + j * fullTurn := by
  have hsub : deck j v - deck j u = v - u := by simp only [deck]; ring
  have heq : deck j u = deck j v ↔ u = v := by
    constructor
    · intro h
      have := congrArg (fun w => w - fullTurn * j * Complex.I) h
      simpa [deck] using this
    · intro h
      rw [h]
  have him : (deck j u).im = u.im + j * fullTurn := by
    simp [deck]
    ring
  unfold expTurn
  rw [hsub, him]
  by_cases h : u = v
  · rw [if_pos (heq.2 h), if_pos h]
    ring
  · rw [if_neg (fun h' => h (heq.1 h')), if_neg h]
    ring

theorem project_logLine_pos (U : Window) (γ : Ray) (p : Seed) (θ : ℝ) (j : ℤ) :
    ((Passage.logLine U γ p θ j).project 0).pos = ((Passage.logLine U γ p θ 0).project 0).pos := by
  funext t
  show Complex.exp (deck j (Ray.logPath U γ t)) + 0 = Complex.exp (deck 0 (Ray.logPath U γ t)) + 0
  rw [exp_deck, exp_deck]

theorem project_logLine_localArc (U : Window) (γ : Ray) (p : Seed) (θ : ℝ) (j : ℤ) (s : ℝ) :
    ((Passage.logLine U γ p θ j).project 0).localArc s ↔
      ((Passage.logLine U γ p θ 0).project 0).localArc s := by
  refine localArc_congr (a := (Passage.logLine U γ p θ j).project 0)
    (a' := (Passage.logLine U γ p θ 0).project 0) rfl (project_logLine_pos U γ p θ j)
    (n := j) ?_ s
  intro s t
  show logSecants _ (deck j ∘ Ray.logPath U γ) s t +
      expTurn (deck j (Ray.logPath U γ s)) (deck j (Ray.logPath U γ t)) =
    logSecants _ (deck 0 ∘ Ray.logPath U γ) s t +
      expTurn (deck 0 (Ray.logPath U γ s)) (deck 0 (Ray.logPath U γ t)) + j * fullTurn
  rw [logSecants_deck, logSecants_deck, expTurn_deck, expTurn_deck]
  push_cast
  ring

/-- **Projected crossings do not see the deck index.** -/
theorem crossesAt_project_iff (U V : Window) (γ δ : Ray) (p : Seed) (θ φ : ℝ) (i j : ℤ)
    (s t : ℝ) (e : Side) :
    ((Passage.logLine U γ p θ i).project 0).crossesAt ((Passage.logLine V δ p φ j).project 0)
        s t e ↔
      ((Passage.logLine U γ p θ 0).project 0).crossesAt ((Passage.logLine V δ p φ 0).project 0)
        s t e :=
  crossesAt_congr (project_logLine_localArc U γ p θ i) (project_logLine_localArc V δ p φ j)
    (project_logLine_pos U γ p θ i) (project_logLine_pos V δ p φ j)

/-- The node's first clause gives no projected crossing for any deck indices. -/
theorem not_crossesAt_of_crossPairs {U V : Window} {γ δ : Ray} {p : Seed} {θ φ : ℝ}
    (h : ((Passage.logLine U γ p θ 0).project 0).crossPairs
      ((Passage.logLine V δ p φ 0).project 0) = ∅) (i j : ℤ) (s t : ℝ) (e : Side) :
    ¬ ((Passage.logLine U γ p θ i).project 0).crossesAt
      ((Passage.logLine V δ p φ j).project 0) s t e := by
  rw [crossesAt_project_iff]
  intro hc
  have : ((s, t) : ℝ × ℝ) ∈ ((Passage.logLine U γ p θ 0).project 0).crossPairs
      ((Passage.logLine V δ p φ 0).project 0) := ⟨e, hc⟩
  rw [h] at this
  exact this

/-- **Betweenness**, with the crossing hypothesis in the node's own form. -/
theorem ae_between_of_rule' {Ω : Type} [MeasurableSpace Ω] {p : Seed} {P : Measure Ω}
    {θ : Fin 2 → ℝ} {h : Ω → Fld (Background.plane p.r).U} {γ : Ω → Fin 2 → Ray}
    (hp : p.good) (hq : p.q < 4)
    (hg : RayFamily (Background.plane p.r) p P (fun _ => 0) θ h γ)
    (hnf : ∀ᵐ x ∂P, ∀ i j : ℤ, ∀ s t : ℝ,
      (Passage.logLine ⊤ (γ x 0) p (θ 0) i).pos s = (Passage.logLine ⊤ (γ x 1) p (θ 1) j).pos t →
      (¬ ((Passage.logLine ⊤ (γ x 0) p (θ 0) i).project 0).fresh s ∨
        ¬ ((Passage.logLine ⊤ (γ x 1) p (θ 1) j).project 0).fresh t) →
      ∃ e, ((Passage.logLine ⊤ (γ x 0) p (θ 0) i).project 0).onSide
        ((Passage.logLine ⊤ (γ x 1) p (θ 1) j).project 0) s t e)
    (hcr : ∀ᵐ x ∂P, ((Passage.logLine ⊤ (γ x 0) p (θ 0) 0).project 0).crossPairs
      ((Passage.logLine ⊤ (γ x 1) p (θ 1) 0).project 0) = ∅)
    (hmo : ∀ᵐ x ∂P, ∀ i j : ℤ, ∀ s t : ℝ,
      ¬ ((Passage.logLine ⊤ (γ x 0) p (θ 0) i).project 0).matchedOut
        ((Passage.logLine ⊤ (γ x 1) p (θ 1) j).project 0) p.q s t)
    (harc : ∀ᵐ x ∂P, ∀ i j : ℤ, ∀ t₁ t₂ : ℝ, t₁ < t₂ →
      ¬ (Passage.logLine ⊤ (γ x 1) p (θ 1) j).pos '' Icc t₁ t₂ ⊆
        range (Passage.logLine ⊤ (γ x 0) p (θ 0) i).pos) :
    ∀ᵐ x ∂P, ∀ j : ℤ, ∃ i : ℤ,
      range (Passage.logLine ⊤ (γ x 1) p (θ 1) j).pos ⊆
        closure (upSet (Passage.logLine ⊤ (γ x 0) p (θ 0) i).pos) ∩
          closure (downSet (Passage.logLine ⊤ (γ x 0) p (θ 0) (i + 1)).pos) :=
  ae_between_of_rule hp hq hg hnf
    (by filter_upwards [hcr] with x hx using not_crossesAt_of_crossPairs hx) hmo harc

end IGBlueprint.Lib.N29_1
