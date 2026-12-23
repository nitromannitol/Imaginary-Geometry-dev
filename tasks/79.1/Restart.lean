import SelfRoot

/-!
# `RestartCut`: the level of the intermediate cut

`J` is grown along line 1 `A` of `I` at time `T`; `J''` is the cut at an earlier time `T''`. A cut `J₁` of a level `s₁`
between the two levels, grown along any line 1 of `I`, is grown along `A` at a time between `T''` and `T`. So a rational
level puts the intermediate cut after any given visit of line 1.
-/

noncomputable section

namespace IGBlueprint.Root79Line2

open IGBlueprint AnnularCut IGBlueprint.Root79Transport IGBlueprint.Lib.N79_1Nest MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint.Lib IGBlueprint.Lib.N62_7Fin IGBlueprint.Lib.N62_4 InteractingSLE IGBlueprint.Lib.N79_1 IGBlueprint.StartFree
open IGBlueprint.Root79Tail
open scoped NNReal ENNReal Real Classical

/- `le_modulus`, `same_modulus`, `shorten`: from the root of `Transport` (general/realall/TransportRoot.lean), which this
import chain does not contain. -/

open Metric in
open IGBlueprint.Lib.N30_1FinKoebe (Ann) in
open IGBlueprint.QGrow IGBlueprint.Lib.RingGrowth IGBlueprint.Lib.N79_1RingEdge in
theorem le_modulus {A B : Set ℂ} {a b : ℝ} {f g : ℂ → ℂ} (hf : RingMap A a f) (hg : RingMap B b g)
    (hAB : A ⊆ B) : b ≤ a := by
  set U := Ann (Real.exp (-a)) 1 with hU
  set V := Ann (Real.exp (-b)) 1 with hV
  set h : ℂ → ℂ := Function.invFunOn f U ∘ g with hh
  have hsub : ball (0 : ℂ) 1 \ B ⊆ ball 0 1 \ A := sdiff_subset_sdiff_right hAB
  have hmem : ∀ z ∈ V, g z ∈ ball (0 : ℂ) 1 \ A := fun z hz => hsub (hg.bij.mapsTo hz)
  have hfh : ∀ z ∈ V, f (h z) = g z := fun z hz => hf.bij.surjOn.rightInvOn_invFunOn (hmem z hz)
  have hmaps : MapsTo h V U := fun z hz => hf.bij.surjOn.mapsTo_invFunOn (hmem z hz)
  have hdiff : DifferentiableOn ℂ h V :=
    (differentiableOn_inv (isOpen_ann _ _) hf.diff hf.bij).comp hg.diff hmem
  have hout : ∀ ε > 0, ∃ ρ < 1, ∀ z ∈ V, ρ < ‖z‖ → 1 - ε < ‖h z‖ := by
    intro ε hε
    obtain ⟨r, hr, hr'⟩ := hf.back (1 - ε) (by linarith)
    obtain ⟨ρ, hρ, hρ'⟩ := hg.out (1 - r) (by linarith)
    refine ⟨ρ, hρ, fun z hz hzρ => hr' _ (hmaps hz) ?_⟩
    rw [hfh z hz]
    have := hρ' z hz hzρ
    linarith
  have hexp : ∀ c : ℝ, 0 < c → Real.exp (-c) < 1 := fun c hc => Real.exp_lt_one_iff.2 (by linarith)
  obtain ⟨hle, heq⟩ := goalGrow _ _ h (Real.exp_pos (-b)) (hexp b hg.pos) (Real.exp_pos (-a)) hdiff hmaps hout
  have := Real.exp_le_exp.1 hle
  linarith

open Metric IGBlueprint.QGrow IGBlueprint.Lib.RingGrowth in
theorem same_modulus {J J' : AnnularCut} (hJ : J.marked) (hJ' : J'.marked) (ho : J.outer = J'.outer)
    (hs : J.stub = J'.stub) : J.modulus = J'.modulus := by
  obtain ⟨F, hF, -⟩ := IGBlueprint.QGrow.cut_ringMap J hJ
  obtain ⟨F', hF', -⟩ := IGBlueprint.QGrow.cut_ringMap J' hJ'
  have hfill : J.fill = J'.fill := by unfold AnnularCut.fill; rw [hs]
  rw [← ho, ← hfill] at hF'
  exact le_antisymm (le_modulus hF' hF subset_rfl) (le_modulus hF hF' subset_rfl)

/-- A time on a stopped line is a time on every longer one. -/
theorem shorten (I : AnnularCut) (A A' : Curve) (hA : IGBlueprint.QGrow.LineData I A)
    (hA' : IGBlueprint.QGrow.LineData I A') (hc : A.Prefix A') (T : ℝ) (hT : T ∈ Ioo (0 : ℝ) 1) :
    ∃ T₂ ∈ Ioo (0 : ℝ) 1, A.part 0 T = A'.part 0 T₂ := by
  obtain ⟨τ, hτ, he⟩ := hc
  have hτ0 : 0 < τ := by
    refine hτ.1.lt_of_ne fun h => ?_
    have h1 : A.finish = A'.start := by
      rw [← he, IGBlueprint.Lib.N47_3Fin.run_part_one, ← h]
      rfl
    obtain ⟨w, hw, e⟩ := hA.2.2.1
    rw [h1, hA'.2.1] at e
    have : w = (I.driver : ℂ) * Complex.I := OnePoint.coe_injective e
    rw [this] at hw
    simp [AnnularCut.openStrip] at hw
  refine ⟨τ * T, ⟨mul_pos hτ0 hT.1, by nlinarith [hτ.2, hT.2, hT.1]⟩, ?_⟩
  rw [← he]
  exact IGBlueprint.Lib.N1_1.part_part A' hτ ⟨hT.1.le, hT.2.le⟩

/-- On one line 1, a cut of a smaller level is at a later time. -/
theorem time_of_level (I J J' : AnnularCut) (A : Curve) (T T' : ℝ) (hI : I.marked) (hA : IGBlueprint.QGrow.LineData I A)
    (hD : IGBlueprint.QGrow.Driven I A) (hJ : J.marked) (hJ' : J'.marked) (ho : J.outer = I.outer) (ho' : J'.outer = I.outer)
    (g : GrownAt I A T J) (g' : GrownAt I A T' J') (h : J'.modulus < J.modulus) : T < T' := by
  rcases lt_trichotomy T' T with c | c | c
  · have := IGBlueprint.QGrow.modulus_falls I J' J A T' T hI hA hD g'.1.1 c g.1.2 hJ' hJ ho' ho g'.2.1 g.2.1
    exact absurd this (not_lt.2 h.le)
  · have hs : J.stub = J'.stub := by rw [g.2.1, g'.2.1, c]
    have := same_modulus hJ hJ' (ho.trans ho'.symm) hs
    exact absurd this h.ne'
  · exact c

/-- **The level step.** -/
theorem restart_level (p : PairParameters) (I J J'' J₁ : AnnularCut) (h : Fld I.window) (A : Curve) (T T'' s₁ : ℝ)
    (hI : I.marked)
    (nest : ∀ A A', I.lineBefore p h false A → I.lineBefore p h false A' → A.Prefix A' ∨ A'.Prefix A)
    (drive : ∀ A, I.lineBefore p h false A → IGBlueprint.QGrow.Driven I A)
    (hA : I.lineBefore p h false A)
    (hJ : J.marked) (ho : J.outer = I.outer) (g : GrownAt I A T J)
    (hJ'' : J''.marked) (ho'' : J''.outer = I.outer) (g'' : GrownAt I A T'' J'')
    (hin : I.grownIn p h s₁ J₁) (h1 : J.modulus < s₁) (h2 : s₁ < J''.modulus) :
    J₁.marked ∧ J₁.outer = I.outer ∧ J₁.modulus = s₁ ∧ ∃ T₁ ∈ Ioo T'' T, GrownAt I A T₁ J₁ := by
  have ld : ∀ A, I.lineBefore p h false A → IGBlueprint.QGrow.LineData I A :=
    fun A hA => ⟨hA.1, hA.2.1, hA.2.2.1, hA.2.2.2.1⟩
  obtain ⟨A₀, hA₀, o1, m1, md1, -, -, T₀, hT₀, st, hg⟩ := hin
  have g₀ : GrownAt I A₀ T₀ J₁ := ⟨hT₀, st, hg⟩
  have key : ∃ T₁, GrownAt I A T₁ J₁ := by
    rcases nest A₀ A hA₀ hA with c | c
    · obtain ⟨T₁, hT₁, e⟩ := shorten I A₀ A (ld _ hA₀) (ld _ hA) c T₀ hT₀
      exact ⟨T₁, hT₁, by rw [← e]; exact st, by rw [← e]; exact hg⟩
    · obtain ⟨τ, hτ, e⟩ := c
      have hτ0 : 0 < τ := by
        refine hτ.1.lt_of_ne fun h0 => ?_
        have f : A.finish = A₀.start := by
          rw [← e, IGBlueprint.Lib.N47_3Fin.run_part_one, ← h0]
          rfl
        obtain ⟨w, hw, ew⟩ := hA.2.2.1
        rw [f, hA₀.2.1] at ew
        have : w = (I.driver : ℂ) * Complex.I := OnePoint.coe_injective ew
        rw [this] at hw
        simp [AnnularCut.openStrip] at hw
      have part : ∀ t ∈ Icc (0 : ℝ) 1, A.part 0 t = A₀.part 0 (τ * t) := fun t ht => by
        rw [← e]
        exact IGBlueprint.Lib.N1_1.part_part A₀ hτ ht
      have hTI : T ∈ Icc (0 : ℝ) 1 := ⟨g.1.1.le, g.1.2.le⟩
      have gJ : GrownAt I A₀ (τ * T) J := by
        refine ⟨⟨mul_pos hτ0 g.1.1, by nlinarith [hτ.2, g.1.1, g.1.2]⟩, ?_, ?_⟩
        · rw [← part T hTI]; exact g.2.1
        · rw [← part T hTI]; exact g.2.2
      have lt : T₀ < τ * T := time_of_level I J₁ J A₀ T₀ (τ * T) hI (ld _ hA₀) (drive _ hA₀) m1 hJ o1 ho g₀ gJ
        (by rw [md1]; exact h1)
      have hlt : T₀ / τ < 1 := (div_lt_one hτ0).2 (lt.trans_le (by nlinarith [g.1.2]))
      have h0 : 0 < T₀ / τ := div_pos hT₀.1 hτ0
      have eq : τ * (T₀ / τ) = T₀ := by field_simp
      have e1 := part (T₀ / τ) ⟨h0.le, hlt.le⟩
      rw [eq] at e1
      exact ⟨T₀ / τ, ⟨h0, hlt⟩, by rw [e1]; exact st, by rw [e1]; exact hg⟩
  obtain ⟨T₁, g₁⟩ := key
  refine ⟨m1, o1, md1, T₁, ⟨?_, ?_⟩, g₁⟩
  · exact time_of_level I J'' J₁ A T'' T₁ hI (ld _ hA) (drive _ hA) hJ'' m1 ho'' o1 g'' g₁ (by rw [md1]; exact h2)
  · exact time_of_level I J₁ J A T₁ T hI (ld _ hA) (drive _ hA) m1 hJ o1 ho g₁ g (by rw [md1]; exact h1)

/-! ### `RestartCut` from the level step -/

/-- **Stated lemma**: in every interval of levels there is one at which the grown cut is separated. -/
def SepLevels (p : PairParameters) : Prop :=
  ∀ I : AnnularCut, Good p I → ∀ a b : ℝ, 0 < a → a < b → b < I.modulus →
    ∃ s ∈ Ioo a b, ∀ᵐ h ∂I.gaussian p, (I.unselectedGrowth p s h).separated

/-- **Stated lemma**: in every interval of times line 1 gives a cut, of a smaller modulus. -/
def CutAtTime (p : PairParameters) : Prop :=
  ∀ I : AnnularCut, Good p I → ∀ᵐ h ∂I.gaussian p, ∀ A, I.lineBefore p h false A → ∀ a b : ℝ, 0 < a → a < b → b < 1 →
    ∃ T ∈ Ioo a b, ∃ J : AnnularCut, J.marked ∧ J.outer = I.outer ∧ J.modulus < I.modulus ∧ GrownAt I A T J

/-- **Stated lemma** (topology of line 1): there is a time window, after the last earlier visit of the point where line 1
closed the force mark and before it closed it, in which every cut sees that mark as a first-turn contact. -/
def LastVisit (p : PairParameters) : Prop :=
  ∀ I : AnnularCut, Good p I → ∀ s ∈ Ioo 0 I.modulus,
    ∀ᵐ h ∂I.gaussian p, ∀ J : AnnularCut, J.marked → J.outer = I.outer → J.modulus = s → J.separated →
      ∀ A T, I.lineBefore p h false A → GrownAt I A T J → ∀ Φ, Reads I (A.part 0 T) J Φ →
        Lands p I h false → Lands p J (restrictField J.window h) false →
        ∀ Φc, Closes I J Φ Φc → ((Φc ((J.force:ℂ)*Complex.I)).re ≠ 0 ∨ ¬ FirstTurn I J Φc) →
          ∃ a b : ℝ, 0 < a ∧ a < b ∧ b ≤ T ∧ ∀ J₁ : AnnularCut, Good p J₁ → J₁.outer = I.outer →
            ∀ T₁ ∈ Ioo a b, GrownAt I A T₁ J₁ →
              ∀ A₁ T₁' Φ₁ Φ₁c, J₁.lineBefore p (restrictField J₁.window h) false A₁ → GrownAt J₁ A₁ T₁' J →
                Reads J₁ (A₁.part 0 T₁') J Φ₁ → Closes J₁ J Φ₁ Φ₁c → FirstContact J₁ J Φ₁c

/-- **Stated lemma** (the lines of the intermediate cut): line 1 of `J₁` goes on to `J`, and line 2 of `J₁` has the stopped
tail of line 2 of `I`. The second part is node 79.1 at `(I, J₁)`: it needs `SelfSampleB` at a shorter chain of visits. -/
def CutLines (p : PairParameters) : Prop :=
  ∀ I : AnnularCut, Good p I → ∀ s ∈ Ioo 0 I.modulus, ∀ s₁ ∈ Ioo s I.modulus,
    ∀ᵐ h ∂I.gaussian p, ∀ J : AnnularCut, J.marked → J.outer = I.outer → J.modulus = s → J.separated →
      ∀ A T, I.lineBefore p h false A → GrownAt I A T J → ∀ Φ, Reads I (A.part 0 T) J Φ →
        Lands p I h false → Lands p J (restrictField J.window h) false → ∀ Φc, Closes I J Φ Φc →
        ∀ J₁ : AnnularCut, J₁ = I.unselectedGrowth p s₁ h → Good p J₁ → J₁.outer = I.outer → J₁.modulus = s₁ →
          ∀ T₁ ∈ Ioo 0 T, GrownAt I A T₁ J₁ →
            restrictField J.window (restrictField J₁.window h) = restrictField J.window h ∧
            ∃ A₁ T₁' Φ₁ Φ₁c B₁, J₁.lineBefore p (restrictField J₁.window h) false A₁ ∧ GrownAt J₁ A₁ T₁' J ∧
              Reads J₁ (A₁.part 0 T₁') J Φ₁ ∧ Lands p J₁ (restrictField J₁.window h) false ∧ Closes J₁ J Φ₁ Φ₁c ∧
              J₁.lineBefore p (restrictField J₁.window h) true B₁ ∧
              ∀ B C, I.lineBefore p h true B → IsStoppedTail I J Φc B C → IsStoppedTail J₁ J Φ₁c B₁ C

/-- **The reduction.** -/
theorem restartCut_of (p : PairParameters) (hn : Nested p) (hd : DrivenLines p) (hg : GrowSome p)
    (hS : SepLevels p) (hT : CutAtTime p) (hV : LastVisit p) (hL : CutLines p) : RestartCut p := by
  intro I good s hs
  have pick : ∀ q : ℚ × ℚ, ∃ x : ℝ, (0 < (q.1:ℝ) → (q.1:ℝ) < q.2 → (q.2:ℝ) < I.modulus →
      x ∈ Ioo (q.1:ℝ) q.2 ∧ ∀ᵐ h ∂I.gaussian p, (I.unselectedGrowth p x h).separated) := by
    intro q
    by_cases c : 0 < (q.1:ℝ) ∧ (q.1:ℝ) < q.2 ∧ (q.2:ℝ) < I.modulus
    · obtain ⟨x, hx, e⟩ := hS I good _ _ c.1 c.2.1 c.2.2
      exact ⟨x, fun _ _ _ => ⟨hx, e⟩⟩
    · exact ⟨0, fun a b d => absurd ⟨a, b, d⟩ c⟩
  choose f hf using pick
  set S : Set ℝ := f '' {q | 0 < (q.1:ℝ) ∧ (q.1:ℝ) < q.2 ∧ (q.2:ℝ) < I.modulus} with hSdef
  have hSc : S.Countable := (Set.to_countable _).image _
  refine ⟨S, hSc, ?_⟩
  have facts : ∀ᵐ h ∂I.gaussian p, ∀ x ∈ S, x ∈ Ioo 0 I.modulus →
      I.grownIn p h x (I.unselectedGrowth p x h) ∧ (I.unselectedGrowth p x h).separated := by
    refine (ae_ball_iff hSc).2 fun x hx => ?_
    obtain ⟨q, hq, rfl⟩ := hx
    by_cases c : f q ∈ Ioo 0 I.modulus
    · have grows : I.grows p (f q) (I.unselectedGrowth p (f q)) := by
        letI : Nonempty AnnularCut := ⟨I⟩
        exact Classical.epsilon_spec (hg I good.1 good.2.1 (f q) c)
      filter_upwards [grows.2.1, (hf q hq.1 hq.2.1 hq.2.2).2] with h a b
      exact fun _ => ⟨a, b⟩
    · exact ae_of_all _ fun _ h => absurd h c
  have lines : ∀ᵐ h ∂I.gaussian p, ∀ x ∈ S, x ∈ Ioo s I.modulus →
      ∀ J : AnnularCut, J.marked → J.outer = I.outer → J.modulus = s → J.separated →
      ∀ A T, I.lineBefore p h false A → GrownAt I A T J → ∀ Φ, Reads I (A.part 0 T) J Φ →
        Lands p I h false → Lands p J (restrictField J.window h) false → ∀ Φc, Closes I J Φ Φc →
        ∀ J₁ : AnnularCut, J₁ = I.unselectedGrowth p x h → Good p J₁ → J₁.outer = I.outer → J₁.modulus = x →
          ∀ T₁ ∈ Ioo 0 T, GrownAt I A T₁ J₁ →
            restrictField J.window (restrictField J₁.window h) = restrictField J.window h ∧
            ∃ A₁ T₁' Φ₁ Φ₁c B₁, J₁.lineBefore p (restrictField J₁.window h) false A₁ ∧ GrownAt J₁ A₁ T₁' J ∧
              Reads J₁ (A₁.part 0 T₁') J Φ₁ ∧ Lands p J₁ (restrictField J₁.window h) false ∧ Closes J₁ J Φ₁ Φ₁c ∧
              J₁.lineBefore p (restrictField J₁.window h) true B₁ ∧
              ∀ B C, I.lineBefore p h true B → IsStoppedTail I J Φc B C → IsStoppedTail J₁ J Φ₁c B₁ C := by
    refine (ae_ball_iff hSc).2 fun x _ => ?_
    by_cases c : x ∈ Ioo s I.modulus
    · filter_upwards [hL I good s hs x c] with h hh
      exact fun _ => hh
    · exact ae_of_all _ fun _ h => absurd h c
  filter_upwards [facts, lines, hV I good s hs, hT I good, hn I good.1 good.2.1, hd I good.1 good.2.1]
    with h hfa hli hvi hti nest drive
  intro J hm ho hs' hsep A T hA hG Φ hΦ hl hlJ Φc hΦc hself B hB C hC
  obtain ⟨u, v, hu, huv, hvT, visit⟩ := hvi J hm ho hs' hsep A T hA hG Φ hΦ hl hlJ Φc hΦc hself
  have hv1 : v < 1 := hvT.trans_lt hG.1.2
  have um : u < (u+v)/2 := by linarith
  have mv : (u+v)/2 < v := by linarith
  obtain ⟨T2, hT2, J2, m2, o2, -, g2⟩ := hti A hA u ((u+v)/2) hu um (mv.trans hv1)
  obtain ⟨T3, hT3, J3, m3, o3, l3, g3⟩ := hti A hA ((u+v)/2) v (hu.trans um) mv hv1
  have ld : IGBlueprint.QGrow.LineData I A := ⟨hA.1, hA.2.1, hA.2.2.1, hA.2.2.2.1⟩
  have h23 : J3.modulus < J2.modulus := IGBlueprint.QGrow.modulus_falls I J2 J3 A T2 T3 good.1 ld (drive A hA)
    (hu.trans hT2.1) (hT2.2.trans hT3.1) g3.1.2 m2 m3 o2 o3 g2.2.1 g3.2.1
  have h3s : s < J3.modulus := hs' ▸ IGBlueprint.QGrow.modulus_falls I J3 J A T3 T good.1 ld (drive A hA)
    g3.1.1 (hT3.2.trans_le hvT) hG.1.2 m3 hm o3 ho g3.2.1 hG.2.1
  obtain ⟨a, ha, ha'⟩ := exists_rat_btwn (lt_min h23 l3)
  obtain ⟨b, hb, hb'⟩ := exists_rat_btwn ha'
  have hq : 0 < (a:ℝ) ∧ (a:ℝ) < b ∧ (b:ℝ) < I.modulus :=
    ⟨hs.1.trans (h3s.trans ha), hb, hb'.trans_le (min_le_right _ _)⟩
  have hx := (hf (a, b) hq.1 hq.2.1 hq.2.2).1
  have hxS : f (a, b) ∈ S := ⟨(a, b), hq, rfl⟩
  have h1 : J3.modulus < f (a, b) := ha.trans hx.1
  have h2 : f (a, b) < J2.modulus := hx.2.trans (hb'.trans_le (min_le_left _ _))
  have h3 : f (a, b) < I.modulus := hx.2.trans hq.2.2
  have h1s : s < f (a, b) := h3s.trans h1
  refine ⟨f (a, b), hxS, ⟨h1s, h3⟩, fun J₁ e => ?_⟩
  obtain ⟨gin, sep1⟩ := hfa _ hxS ⟨hs.1.trans h1s, h3⟩
  rw [← e] at gin sep1
  obtain ⟨m1, o1, md1, T₁, hT₁, g₁⟩ := restart_level p I J3 J2 J₁ h A T3 T2 _ good.1 nest drive hA m3 o3 g3 m2 o2 g2 gin
    h1 h2
  have good1 : Good p J₁ := ⟨m1, sep1, by rw [o1]; exact good.2.2⟩
  have hT₁uv : T₁ ∈ Ioo u v := ⟨hT2.1.trans hT₁.1, hT₁.2.trans hT3.2⟩
  obtain ⟨hres, A₁, T₁', Φ₁, Φ₁c, B₁, hA₁, hG₁, hR₁, hL₁, hC₁, hB₁, htail⟩ :=
    hli _ hxS ⟨h1s, h3⟩ J hm ho hs' hsep A T hA hG Φ hΦ hl hlJ Φc hΦc J₁ e good1 o1 md1
      T₁ ⟨hu.trans hT₁uv.1, hT₁uv.2.trans_le hvT⟩ g₁
  exact ⟨good1, md1, hres, A₁, T₁', Φ₁, Φ₁c, B₁, hA₁, hG₁, hR₁, hL₁, hC₁,
    visit J₁ good1 o1 T₁ hT₁uv g₁ A₁ T₁' Φ₁ Φ₁c hA₁ hG₁ hR₁ hC₁, hB₁, htail B C hB hC⟩

end IGBlueprint.Root79Line2

#print axioms IGBlueprint.Root79Line2.restartCut_of

#print axioms IGBlueprint.Root79Line2.restart_level
