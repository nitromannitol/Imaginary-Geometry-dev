import IGBlueprint.Lib.N47_3FinCmp

/-!
# Node 47.3, `ContStep`: the tails of two good paths
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N47_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N47_2Fin (runOf)
open IGBlueprint.Lib.N62_8Fin (Sample)
open IGBlueprint.Lib.N59_1Fin (Meet Ahead Loaded)
open IGBlueprint.Lib.N62_4 (DiskRadii diskRadiiNest)

variable {k : ℝ} {C : Set Sample} {b b' : Steps} {r r' : ℝ} {V V' : BoundaryPlan} {c c' : Outward} {ω : HField} {j N N' : ℕ} {z : ℕ → ℂ}
  {aim : ℕ → Set Sph}

/-- The marks at the start of a letter: they depend on the angle of the last letter which moved the path. -/
theorem Good.words (G : Good k C b b' V r c ω z N aim) (G' : Good k C b b' V' r' c' ω z N' aim) (hlen : V'.length = V.length)
    (hang : ∀ (j : ℕ) (i i' : BoundaryTurn), V[j]? = some i → V'[j]? = some i' → i'.θ = i.θ) {T T' : ℕ → ℝ}
    (hL : Legs (hpth k r V c N) T aim (after V c.log).length) (hT : ∀ j ≤ (after V c.log).length, Time k r (after V c.log) c N (fsg k V c j) (T j))
    (hL' : Legs (hpth k r' V' c' N') T' aim (after V' c'.log).length)
    (hT' : ∀ j ≤ (after V' c'.log).length, Time k r' (after V' c'.log) c' N' (fsg k V' c' j) (T' j))
    (hj : j < V.length) (h0 : 0 < T j) (h0' : 0 < T' j) (hsame : ∀ i, 1 ≤ i → i ≤ j → (T i = T j ↔ T' i = T' j))
    (hd : (runOf k (after V c.log) c (fsg k V c j)).state.done = false) (hd' : (runOf k (after V' c'.log) c' (fsg k V' c' j)).state.done = false)
    (hh : (hpth k r V c N).run (T j) ∈ half) (hh' : (hpth k r' V' c' N').run (T' j) ∈ half) (α : ℝ) (s : Side) :
    (turnW k (runOf k (after V c.log) c (fsg k V c j)).state.w (α - (runOf k (after V c.log) c (fsg k V c j)).state.last)).cum s 0 =
      (turnW k (runOf k (after V' c'.log) c' (fsg k V' c' j)).state.w (α - (runOf k (after V' c'.log) c' (fsg k V' c' j)).state.last)).cum s 0 := by
  have e : (after V c.log).length = V.length := after_length
  have e' : (after V' c'.log).length = V.length := after_length.trans hlen
  have key : ∀ {V : BoundaryPlan} {r : ℝ} {c : Outward} {N : ℕ} {T : ℕ → ℝ}, Good k C b b' V r c ω z N aim → j < V.length →
      Legs (hpth k r V c N) T aim (after V c.log).length → (∀ j ≤ (after V c.log).length, Time k r (after V c.log) c N (fsg k V c j) (T j)) → 0 < T j →
      (runOf k (after V c.log) c (fsg k V c j)).state.done = false → (hpth k r V c N).run (T j) ∈ half → ∃ j₀ < j, ∃ i₀, V[j₀]? = some i₀ ∧ T j₀ < T j ∧
        T (j₀ + 1) = T j ∧ ∀ (σ : Side) (α : ℝ), (turnW k (runOf k (after V c.log) c (fsg k V c j)).state.w
          (α - (runOf k (after V c.log) c (fsg k V c j)).state.last)).cum σ 0 = σ.sign * ((α - i₀.θ) * chi k / lam k) := by
    intro V r c N T G hj hL hT h0 hd hh
    have hj' : j ≤ (after V c.log).length := by rw [after_length]; exact hj.le
    rw [cha_tip (hT j hj') G.prg hd] at hh
    obtain ⟨j₀, h1, i₀, h2, h3, h4, h5⟩ := last_leg G.prg hL.simple G.ended hL hT hj' h0 hd ((N47_2Fin.Pie.tr_half _).1 hh)
    rw [after_get] at h2
    obtain ⟨i₁, h6, rfl⟩ := Option.map_eq_some_iff.1 h2
    exact ⟨j₀, h1, i₁, h6, h3, h4, h5⟩
  obtain ⟨j₀, h1, i₀, h2, h3, h4, h5⟩ := key G hj hL hT h0 hd hh
  obtain ⟨j₁, m1, i₁, m2, m3, m4, m5⟩ := key G' (hlen ▸ hj) hL' hT' h0' hd' hh'
  have hjj : j₀ = j₁ := by
    rcases lt_trichotomy j₀ j₁ with h | h | h
    · have := (hsame (j₀ + 1) (by omega) (by omega)).1 h4
      have h6 := hL'.mono (show j₀ + 1 ≤ j₁ from h)
      linarith
    · exact h
    · have := (hsame (j₁ + 1) (by omega) (by omega)).2 m4
      have h6 := hL.mono (show j₁ + 1 ≤ j₀ from h)
      linarith
  subst hjj
  rw [h5, m5, hang j₀ i₀ i₁ h2 m2]

/-- **Two good paths with a common piece before the first test.** -/
theorem Good.tail {C₀ : Set Sample} {F : ∀ i : DiskRadii, Word × Fld (diskRadiiNest i).middle.inside → Curve}
    {Q : DiskRadii → (ℕ → ℝ) × Curve → Curve} {E : ∀ i : DiskRadii, (ℕ → ℝ) × HField → Fld (diskRadiiNest i).middle.inside}
    (hLd : Loaded k C₀ F Q E) (hC : C ⊆ C₀) (hF : FlowOn C k) (hbv : b.valid) (hb : ∀ y c, (∀ᶠ z in 𝓝[≠] y, b.value z = c) → y ∉ b.changes)
    (G : Good k C b b' V r c ω z N aim) (G' : Good k C b b' V' r' c' ω z N' aim) (hV : 0 < V.length) (hlen : V'.length = V.length)
    (hang : ∀ (j : ℕ) (i i' : BoundaryTurn), V[j]? = some i → V'[j]? = some i' → i'.θ = i.θ) (hK : ∀ i ∈ V, Keeps k i.θ b' z ω)
    {s s' q q' : ℝ} (hs : 0 < s) (hss : s < s') (hs' : s' ≤ 1) (hq : 0 < q) (hqq : q < q') (hq' : q' ≤ 1)
    (hmiss : ∀ t ∈ Icc 0 s', (hpth k r V c N).run t ∉ aim 0 ∧ (hpth k r V c N).run t ≠ pole)
    (hmiss' : ∀ t ∈ Icc 0 q', (hpth k r' V' c' N').run t ∉ aim 0 ∧ (hpth k r' V' c' N').run t ≠ pole)
    (h : (hpth k r V c N).part s s' = (hpth k r' V' c' N').part q q') : (hpth k r V c N).part s 1 = (hpth k r' V' c' N').part q 1 := by
  have hk := G.prg.hk
  obtain ⟨T, hL, hT⟩ := G.prg.legs (r := r) G.aimed G.ended G.move
  obtain ⟨T', hL', hT'⟩ := G'.prg.legs (r := r') G'.aimed G'.ended G'.move
  have e : (after V c.log).length = V.length := after_length
  have e' : (after V' c'.log).length = V.length := after_length.trans hlen
  have hP := hL.simple
  have hQ := hL'.simple
  -- the letters
  have let1 : ∀ j < V.length, T j < T (j + 1) → ∃ i ∈ V, V[j]? = some i ∧ ∃ M σ υ, Letter k C b b' V r c ω z N j i (T j) (T (j + 1)) M σ υ := by
    intro j hj hlt
    have h1 : V[j]? = some V[j] := List.getElem?_eq_getElem hj
    exact ⟨V[j], List.getElem_mem hj, h1, G.letter hbv hb h1 (hT j (by omega)) (hT (j + 1) (by omega)) hlt⟩
  have let2 : ∀ j < V.length, T' j < T' (j + 1) → ∃ i, V'[j]? = some i ∧ ∃ M σ υ, Letter k C b b' V' r' c' ω z N' j i (T' j) (T' (j + 1)) M σ υ := by
    intro j hj hlt
    have h1 : V'[j]? = some (V'[j]'(hlen ▸ hj)) := List.getElem?_eq_getElem (hlen ▸ hj)
    exact ⟨_, h1, G'.letter hbv hb h1 (hT' j (by omega)) (hT' (j + 1) (by omega)) hlt⟩
  have first : ∀ {P : Curve} {T : ℕ → ℝ} {s : ℝ}, Legs P T aim V.length → s ≤ 1 → (∀ t ∈ Icc 0 s, P.run t ∉ aim 0 ∧ P.run t ≠ pole) → s ≤ T 1 := by
    intro P T s hL hs h
    by_contra hc
    have h1 := h (T 1) ⟨hL.nonneg 1, (not_le.1 hc).le⟩
    rcases hL.hit 0 hV with h2 | ⟨h2, -⟩
    · exact h1.1 h2
    · exact hc (by rw [show T 1 = 1 from h2]; exact hs)
  rw [e] at hL
  rw [e'] at hL'
  refine legs_tail hL hL' hV (Comp := Sided r r') ?_ ?_ ?_ hs hss (first hL hs' hmiss) hq hqq (first hL' hq' hmiss') h
  · intro j hj t ht v hv hm
    obtain ⟨i, hi, h1, M, σ, υ, L⟩ := let1 j hj (ht.1.trans ht.2)
    obtain ⟨i', h1', M', σ', υ', L'⟩ := let2 j hj (hv.1.trans hv.2)
    exact letters_inner hk hF hP hQ L L' (hang j i i' h1 h1') (hK i hi) ht hv hm
  · intro j hj t ht v hv hm
    obtain ⟨i, hi, h1, M, σ, υ, L⟩ := let1 j hj (ht.1.trans_le ht.2)
    obtain ⟨i', h1', M', σ', υ', L'⟩ := let2 j hj (hv.1.trans_le hv.2)
    exact letters_side hk hP hQ L L' (hang j i i' h1 h1') ht hv hm
  · intro j hj h0 h0' hlt hlt' hm hcomp hsame
    obtain ⟨i, hi, h1, M, σ, υ, L⟩ := let1 j hj hlt
    obtain ⟨i', h1', M', σ', υ', L'⟩ := let2 j hj hlt'
    refine letters_start hLd hC hF hP hQ L L' (hang j i i' h1 h1') h0 h0' hlt hlt' hm hcomp fun hh s => ?_
    refine G.words G' hlen hang (e.symm ▸ hL) hT (e'.symm ▸ hL') hT' hj h0 h0' hsame ?_ ?_ hh (hm.run ▸ hh) _ s
    · rw [← L.same]; exact L.live
    · rw [← L'.same]; exact L'.live

end IGBlueprint.Lib.N47_3Fin
