import IGBlueprint.Lib.N11_4SqgDefs
import IGBlueprint.Lib.N11_4SqiCor

/-! # Node 11.4, the middle of a walk: `ChartStep`

**R1 of `GateStep`**, in the words of `N11_4SqgDefs`. -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Sqi
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4
open IGBlueprint.Lib.N11_4Sqg (Pair Str Face Split Quad turns cutOf)

variable {N C : Set Sph} {a b : Curve}

theorem cfg (P : Pair N C) (F : Face N C a b) : Cfg N C a.run b.run where
  nCl := P.nClosed
  cCl := P.cClosed
  nCo := P.nConn
  cCo := P.cConn
  nSub := P.nSub
  cSub := P.cSub
  disj := P.disj
  nL := P.nLine
  cL := P.cLine
  ac := N1_2.continuousOn_run a
  bc := N1_2.continuousOn_run b
  ai := F.arc₁.simple
  bi := F.arc₂.simple
  aSub t ht := F.arc₁.sub ⟨t, ht, rfl⟩
  bSub t ht := F.arc₂.sub ⟨t, ht, rfl⟩
  a0 := F.arc₁.start
  a1 := F.arc₁.finish
  b0 := F.arc₂.start
  b1 := F.arc₂.finish
  meet s hs t ht e := Or.inr (F.meet ⟨⟨s, hs, rfl⟩, t, ht, e.symm⟩)

theorem toSt {a : Curve} {s₀ s₁ : ℝ} (h : Str N C a s₀ s₁) : St N C a.run s₀ s₁ := ⟨h.lo, h.lt, h.hi, h.inN, h.inC, h.off⟩

/-- **R1. The chart of a face.** -/
theorem chartStep : N11_4Sqg.ChartStep := by
  intro N C a b P F S
  have G := cfg P F
  obtain ⟨O, hO, f, s₀, s₁, t₀, t₁, u, v, u', v', α, β, hf, Sa, Sb, huv, huv', -, a2, a3, b1, b2, b3⟩ := F.join
  have hO' : IsComp (cut N C a.run b.run)ᶜ O := hO
  have ha := toSt Sa
  have hb := toSt Sb
  obtain ⟨X, hX⟩ := exists_between huv
  obtain ⟨Y, hY⟩ := exists_between huv'
  obtain ⟨Y₀, hY₀⟩ := exists_between hY.2
  have mY : Y ∈ Ioo u' v' := hY
  have mY₀ : Y₀ ∈ Ioo u' v' := ⟨hY.1.trans hY₀.1, hY₀.2⟩
  have hoff : X ∉ Ioo u' v' := fun h => by
    have e := (a3 X hX).symm.trans (b3 X h)
    have ia := a2 hX
    have ib := b2 h
    exact ha.off _ ia (G.meet _ ⟨ha.lo.trans ia.1.le, ia.2.le.trans ha.hi⟩ _ ⟨hb.lo.trans ib.1.le, ib.2.le.trans hb.hi⟩ e)
  -- a chart in which the points lie in the right order
  obtain ⟨g, Y', Y₀', X', hg, o1, o2, e1, e2, e3⟩ : ∃ (g : SphereMap) (y y₀ x : ℝ), Extended g half O ∧ y < y₀ ∧ y₀ < x ∧
      g (realPt y) = b.run (β Y) ∧ g (realPt y₀) = b.run (β Y₀) ∧ g (realPt x) = a.run (α X) := by
    rcases lt_or_ge Y₀ X with h | h
    · exact ⟨f, Y, Y₀, X, hf, hY₀.1, h, b3 Y mY, b3 Y₀ mY₀, a3 X hX⟩
    · have h1 : X ≤ u' := not_lt.1 fun k => hoff ⟨k, h.trans_lt hY₀.2⟩
      obtain ⟨m, hm1, hm2⟩ := exists_between (h1.trans_lt hY.1)
      obtain ⟨k, hk, -, hkr⟩ := piv hf m
      have d1 : 0 < Y - m := by linarith
      have d2 : Y - m < Y₀ - m := by linarith [hY₀.1]
      refine ⟨k, (m - Y)⁻¹, (m - Y₀)⁻¹, (m - X)⁻¹, hk, ?_, ?_, ?_, ?_, ?_⟩
      · rw [← neg_sub Y m, ← neg_sub Y₀ m, inv_neg, inv_neg]; exact neg_lt_neg (inv_strictAnti₀ d1 d2)
      · rw [← neg_sub Y₀ m, inv_neg]
        exact (neg_lt_zero.2 (inv_pos.2 (d1.trans d2))).trans (inv_pos.2 (by linarith))
      · rw [piv_at hkr hm2.ne', b3 Y mY]
      · rw [piv_at hkr (hm2.trans hY₀.1).ne', b3 Y₀ mY₀]
      · rw [piv_at hkr hm1.ne, a3 X hX]
  obtain ⟨k, p₁, q₁, q₂, p₂, hk, c1, c2, c3, c4, c5, c6, ⟨α', l1, l2, l3⟩, β', r1, r2, r3⟩ :=
    G.core hO' hg ha hb (a2 hX) (b2 mY) ⟨b1 mY mY₀ hY₀.1, (b2 mY₀).2⟩ (S _ _ _ _ Sa Sb) o1 o2 e1 e2 e3
  exact ⟨O, hO, k, p₁, q₁, q₂, p₂, hk, ⟨c1, c2, c3, c4, c5, c6, ⟨s₀, s₁, Sa, α', l1, l2, l3⟩, t₀, t₁, Sb, β', r1, r2, r3⟩⟩

end IGBlueprint.Lib.N11_4Sqi
