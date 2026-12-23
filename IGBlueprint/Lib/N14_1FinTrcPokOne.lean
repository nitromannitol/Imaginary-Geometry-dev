import IGBlueprint.Lib.N14_1FinTrcPokStp
import IGBlueprint.Lib.N14_1FinTrcPokOut
import IGBlueprint.Lib.N14_1FinTrcTrfUpp

/-!
# The cut in front of a pocket

`One.link`: the data `d` and the data `y` without the pocket differ behind one cut, with the function `ψ ∘ u` in place of `u`; its energy is larger
by an absolute factor.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N14_1FinTrcPok
open IGBlueprint IGBlueprint.Lib.N14_1FinTrc IGBlueprint.Lib.N14_1FinTrcFwd
open IGBlueprint.Lib.N9_3Fin (Cht ext)

attribute [-instance] curveTopology

local notation "I" => unitInterval

variable {j : Side} {κ κ' : ℝ → ℂ} {b c b' c' : ℝ} {d y : ChordData} {φ : SphereMap} {u v : ℂ → ℝ}

/-- **One pocket, one cut.** -/
theorem One.cut {N : ℕ} {B E E' B₁ ρ : ℝ} {u' : ℂ → ℝ} (O : One j κ κ' b c b' c' d y φ u v) (hb : d.bounded N B) (hb' : y.bounded N B) (hu : Tfn u E)
    (tu : Tfn u' E') (hu' : ∀ p, ext u p < 1 / 3 → ext u' p = 0) (h1u : ∀ p, ext u p = 1 → ext u' p = 1) (tv : Tfn v E')
    (v1 : ∀ z, ‖fderiv ℝ v z‖ ≤ B₁) (v2 : ∀ z ∈ tsupport v, ‖z‖ ≤ ρ) : ∃ h e e' U σ, CutU N B E' B₁ ρ d y h e e' u' U v σ := by
  obtain ⟨m, σ, hσ, hm, h0, hct, ⟨z, hz⟩, hl, hh⟩ := outer O.sct
  have dis := out_dis O.sct' O.inn O.out O.off hσ hm h0 hct hl hh
  obtain ⟨e', he', fe⟩ := O.och.facto hm.cht (fun p hp => dis p (subset_closure hp)) ⟨pole, N17_2Chart.pole_mem, h0⟩
  obtain ⟨U, hU, U1, J1, J2⟩ := gateU O hu hu' tu.cont h1u hm h0 hct
  have cf := O.good.2.1.2
  have val : ∀ x : ℝ, 1 ≤ |x| → m (realPt x) = pole ∨ ∃ r, m (realPt x) = realPt r ∧ (r ∈ j.opp.ray ∨ (r ∈ j.ray ∧ (|b| ≤ |r| ∨ |r| ≤ |c|))) := fun x hx => by
    have : ∃ t : ℝ, 1 ≤ t ∧ (x = σ * t ∨ x = -(σ * t)) := by
      rcases le_total 0 x with h | h
      · rw [abs_of_nonneg h] at hx
        rcases hσ with rfl | rfl
        · exact ⟨x, hx, .inl (by ring)⟩
        · exact ⟨x, hx, .inr (by ring)⟩
      · rw [abs_of_nonpos h] at hx
        rcases hσ with rfl | rfl
        · exact ⟨-x, hx, .inr (by ring)⟩
        · exact ⟨-x, hx, .inl (by ring)⟩
    obtain ⟨t, ht, rfl | rfl⟩ := this
    · rcases hl t ht with h | ⟨r, e, h | ⟨h, h'⟩⟩
      · exact .inl h
      · exact .inr ⟨r, e, .inl h⟩
      · exact .inr ⟨r, e, .inr ⟨h, .inl h'⟩⟩
    · obtain ⟨r, h, e, h'⟩ := hh t ht
      exact .inr ⟨r, e, .inr ⟨h, .inr h'⟩⟩
  have jo : ∀ x r : ℝ, m (realPt x) = realPt r → (r = 0 ∨ r ∈ j.opp.ray) → JoinedU U (realPt x) := fun x r e h => by
    refine J1 _ (real_closed x) ?_
    rw [e]
    rcases h with rfl | h
    · rw [realPt_zero]; exact mem_insert _ _
    · exact .inr (.inr ⟨r, ⟨h, abs_nonneg _⟩, rfl⟩)
  have jp : ∀ x : ℝ, m (realPt x) = pole → JoinedU U (realPt x) := fun x e => J1 _ (real_closed x) (by rw [e]; exact .inr (.inl rfl))
  have top : ∀ p ∈ closure half, (e' p = pole ↔ m p = pole) := fun p hp => by
    rw [← fe p hp]
    exact ⟨fun h => by rw [h, O.och.top], fun h => O.och.cht.inj (he'.maps hp) N17_2Chart.pole_mem (h.trans O.och.top.symm)⟩
  have hf : ∀ p ∈ closure half, (e' p ∈ half ↔ m p ∈ half) := fun p hp => by
    have := O.och.hiff (he'.maps hp) (by rw [fe p hp]; exact dis p hp)
    rw [← this, fe p hp]
  refine ⟨d.f ∘ m, m, e', U, σ, ?_⟩
  refine
    { fst := ⟨O.good, O.legal, ⟨hm.cht.cont, hm.cht.inj.mono subset_closure, hm.cht.up, hm.cht.diff⟩, hm.cht.inj, fun _ _ => rfl, h0, hm.cut, hm.bank⟩
      snd := ⟨O.good', O.legal', ⟨he'.cont, he'.inj.mono subset_closure, he'.up, he'.diff⟩, he'.inj, fun p hp => ?_, ?_,
        fun x hx => (hf _ (real_closed x)).2 (hm.cut x hx), fun x hx h => hm.bank x hx ((hf _ (real_closed x)).1 h)⟩
      bdd := hb
      bdd' := hb'
      tu := tu
      rdg := hU
      one := U1
      tv := tv
      grad := v1
      supp := v2
      sgn := hσ
      low := fun x hx => ?_
      high := fun x hx => ?_
      mark := fun x hx h => ?_
      mark' := fun x hx h => ?_
      read := fun x hx => ?_
      goal := .inl ⟨realPt z, real_closed z, hz, (top _ (real_closed z)).2 hz⟩ }
  · rw [O.eq _ (he'.maps hp), fe p hp]; rfl
  · refine O.och.cht.inj (he'.maps N17_2Chart.pole_mem) (closed_pt (z := 0) le_rfl) ?_
    rw [fe _ N17_2Chart.pole_mem, h0, O.och.zero]
  · rcases hl x hx.le with h | ⟨r, e, h | ⟨h, h'⟩⟩
    · exact .inr (jp _ h)
    · exact .inr (jo _ r e (.inr h))
    · left; show ext v (d.f (m _)) = 0; rw [e]; exact O.low r h h'
  · obtain ⟨r, h, e, h'⟩ := hh x hx.le
    left; show ext v (d.f (m _)) = 1; rw [e]; exact O.high r h h'
  · rcases h with h | ⟨t, ht, e⟩
    · exact jp x h
    rcases mark_cases ht with rfl | ⟨i, q, hq, rfl⟩
    · exact jo x 0 e (.inl rfl)
    rcases mark_ray O.legal.1 hq with h1 | h1
    · exact jo x _ e (.inl h1)
    rcases side_or i j with rfl | rfl
    · rcases O.mark q hq with ⟨a1, a2⟩ | ⟨a1, a2⟩
      · exfalso
        rcases val x hx with h2 | ⟨r, e2, h2⟩
        · rw [e] at h2; exact OnePoint.coe_ne_infty _ h2
        have := realPt_inj (e.symm.trans e2)
        subst this
        rcases h2 with h2 | ⟨-, h2 | h2⟩
        · exact ray_opp_not h1 (.inr h2)
        · linarith [O.out]
        · linarith [O.inn]
      · exact J2 _ h1 a1 a2 _ (real_closed x) e
    · exact jo x _ e (.inr h1)
  · rcases h with h | ⟨t, ht, e⟩
    · exact jp x ((top _ (real_closed x)).1 h)
    have e1 : φ (realPt t) = m (realPt x) := by rw [← e, fe _ (real_closed x)]
    rcases mark_cases ht with rfl | ⟨i, q, hq, rfl⟩
    · exact jo x 0 (by rw [← e1]; exact O.och.zero') (.inl rfl)
    rcases mark_ray O.legal'.1 hq with h1 | h1
    · exact jo x 0 (by rw [← e1, h1]; exact O.och.zero') (.inl rfl)
    rcases side_or i j with rfl | rfl
    · rcases O.mark' q hq with a | ⟨r, a1, a2, a3, a4⟩
      · exact absurd (e1 ▸ a) (dis _ (real_closed x))
      · exact J2 r a1 a2 a4 _ (real_closed x) (e1.symm.trans a3)
    · rcases val x hx with h2 | ⟨r, e2, -⟩
      · exact jp x h2
      · exact jo x r e2 (.inr (O.och.sign h1 (e1.trans e2)))
  · rcases val x hx with h | ⟨r, e, h⟩
    · exact .inl ⟨h, (top _ (real_closed x)).2 h⟩
    have key : ∀ i : Side, r ∈ i.ray → (i = j → |r| < |c'| ∨ |b'| < |r|) → d.sameReading y (m (realPt x)) (e' (realPt x)) := fun i hr h1 => by
      obtain ⟨r', a1, a2, a3⟩ := O.read i r hr h1
      refine .inr (.inr ⟨i, r, hr, r', a1, e, ?_, a3.symm⟩)
      exact O.och.cht.inj (he'.maps (real_closed x)) (real_closed r') (by rw [fe _ (real_closed x), e, a2])
    rcases h with h | ⟨h, h'⟩
    · exact key _ h fun e => by cases j <;> simp [Side.opp] at e
    · refine key j h fun _ => ?_
      rcases h' with h' | h'
      · exact .inr (O.out.trans_le h')
      · exact .inl (h'.trans_lt O.inn)

end IGBlueprint.Lib.N14_1FinTrcPok
