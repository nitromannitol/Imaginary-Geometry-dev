import IGBlueprint.Lib.N34_4CofinalPair
import IGBlueprint.Lib.N29_5Link
import IGBlueprint.Lib.N27_1TurnShift

/-! Piece cofinalBanks of node 34.4: the reduction of cofinal contacts of the two walls to two
statements about one conic pair, self pinches of the first wall for `8/3 < k` and direct
contacts for `k ≤ 8/3`. The rest is deterministic: every common point of the first wall and its
next deck copy lies on the second wall, and a contact seen on the clock of one proper line is
seen on the clock of the other. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_4

open IGBlueprint.Lib.N29_1 (ProperLine)
open IGBlueprint.Lib.N29_5

variable {Ω : Type} [MeasurableSpace Ω]

/-- The line `f` meets the line `g` at times of `f` arbitrarily far back and ahead. -/
def Cof (f g : ℝ → ℂ) : Prop :=
  ∀ t : ℝ, (∃ u < t, f u ∈ range g) ∧ (∃ u > t, f u ∈ range g)

/-- Contacts cofinal on the clock of one proper line are cofinal on the clock of the other. -/
theorem Cof.symm {f g : ℝ → ℂ} (hf : ProperLine f) (hg : ProperLine g) (H : Cof f g) :
    Cof g f := by
  intro t
  constructor
  · obtain ⟨T, hT⟩ := eventually_atTop.1 (hg.hi.eventually_ge_atTop (0 : ℝ))
    obtain ⟨m, hm⟩ := (isCompact_Icc (a := t) (b := max t T)).bddBelow_image
      (continuous_re.comp hg.cont).continuousOn
    have hbd : ∀ v, t ≤ v → min 0 m ≤ (g v).re := by
      intro v hv
      rcases le_or_gt v (max t T) with h | h
      · exact (min_le_right _ _).trans (hm (mem_image_of_mem _ ⟨hv, h⟩))
      · exact (min_le_left _ _).trans (hT v ((le_max_right _ _).trans h.le))
    obtain ⟨t', ht'⟩ := eventually_atBot.1 (hf.lo.eventually_lt_atBot (min 0 m))
    obtain ⟨u, hu, v, hv⟩ := (H t').1
    refine ⟨v, lt_of_not_ge fun h => ?_, u, hv.symm⟩
    have h1 := hbd v h
    rw [hv] at h1
    exact absurd (ht' u hu.le) (not_lt.2 h1)
  · obtain ⟨T, hT⟩ := eventually_atBot.1 (hg.lo.eventually_le_atBot (0 : ℝ))
    obtain ⟨m, hm⟩ := (isCompact_Icc (a := min t T) (b := t)).bddAbove_image
      (continuous_re.comp hg.cont).continuousOn
    have hbd : ∀ v, v ≤ t → (g v).re ≤ max 0 m := by
      intro v hv
      rcases le_or_gt (min t T) v with h | h
      · exact (hm (mem_image_of_mem _ ⟨h, hv⟩)).trans (le_max_right _ _)
      · exact (hT v (h.trans_le (min_le_right _ _)).le).trans (le_max_left _ _)
    obtain ⟨t', ht'⟩ := eventually_atTop.1 (hf.hi.eventually_gt_atTop (max 0 m))
    obtain ⟨u, hu, v, hv⟩ := (H t').2
    refine ⟨v, lt_of_not_ge fun h => ?_, u, hv.symm⟩
    have h1 := hbd v h
    rw [hv] at h1
    exact absurd (ht' u hu.le) (not_lt.2 h1)

theorem Cof.deck {f g : ℝ → ℂ} (H : Cof f g) (j : ℤ) :
    Cof (IGBlueprint.deck j ∘ f) (IGBlueprint.deck j ∘ g) := by
  intro t
  obtain ⟨⟨u, hu, v, hv⟩, ⟨u', hu', v', hv'⟩⟩ := H t
  exact ⟨⟨u, hu, v, congrArg (IGBlueprint.deck j) hv⟩,
    ⟨u', hu', v', congrArg (IGBlueprint.deck j) hv'⟩⟩

/-- A common point of the two outer walls of a strip lies on the middle wall. -/
theorem pins_mem {a b c : Passage} (hs : StripData a b c) {u u' : ℝ} (h : a.pos u = c.pos u') :
    a.pos u ∈ range b.pos := by
  have ho := pinOrder hs
  have ha := properLine_of_line hs.1
  have hb := properLine_of_line hs.2.1
  have hc := properLine_of_line hs.2.2.1
  have tr : ∀ d : Passage, ProperLine d.pos →
      d.packedLine.trace = packedPath d.pos '' Icc 0 1 := fun d hd => by
    rw [packedLine_eq]
    exact (curve_facts (line_facts hd).1 (line_facts hd).2).2.1
  have hmem : ∀ d : Passage, ProperLine d.pos → ∀ w, packed (d.pos w) ∈ d.packedLine.trace := by
    intro d hd w
    rw [tr d hd]
    refine ⟨logistic w, Ioo_subset_Icc_self (logistic_mem w), ?_⟩
    rw [packedPath, phi_logistic, packed_eq]
  have hx : packed (a.pos u) ∈ Pins a c :=
    ⟨hmem a ha u, by rw [h]; exact hmem c hc u'⟩
  have hp : a.packedLine.precedes (packed (a.pos u)) (packed (a.pos u)) := ⟨hx.1, hx.1, le_rfl⟩
  have hxb := (ho.2.2.2 _ hx _ hx hp).2.1
  rw [tr b hb] at hxb
  obtain ⟨v, hv, hve⟩ := hxb
  rw [packed_eq, packedPath] at hve
  have hve' : phi b.pos v = dia (a.pos u) := OnePoint.coe_injective hve
  have hd : |(dia (a.pos u)).re| + |(dia (a.pos u)).im| < 1 := dia_mem (a.pos u)
  rcases phi_cases b.pos hv with ⟨_, h1⟩ | ⟨_, h1⟩ | ⟨_, h1⟩
  · rw [h1] at hve'
    rw [← hve'] at hd
    norm_num at hd
  · rw [h1] at hve'
    rw [← hve'] at hd
    norm_num at hd
  · rw [h1] at hve'
    exact ⟨logit v, dia_injective hve'⟩

/-- Self pinches of the first wall, for `8/3 < k`. -/
def SelfPinches (k : ℝ) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (γ : Ω → Fin 2 → Ray),
    IsProbabilityMeasure P → conicPair (Seed.flow k 0 0) P ![π/2,3*π/2] h γ →
    ∀ᵐ x ∂P, Cof (sheets (Seed.flow k 0 0) (π/2) (γ x 0) 0).pos
      (sheets (Seed.flow k 0 0) (π/2) (γ x 0) 1).pos

/-- Direct contacts of the second wall with the two sheets of the first around it,
for `k ≤ 8/3`. -/
def WallContacts (k : ℝ) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (γ : Ω → Fin 2 → Ray),
    IsProbabilityMeasure P → conicPair (Seed.flow k 0 0) P ![π/2,3*π/2] h γ →
    ∀ᵐ x ∂P,
      Cof (sheets (Seed.flow k 0 0) (π/2) (γ x 0) 0).pos
        (sheets (Seed.flow k 0 0) (3*π/2) (γ x 1) 0).pos ∧
      Cof (sheets (Seed.flow k 0 0) (π/2) (γ x 0) 1).pos
        (sheets (Seed.flow k 0 0) (3*π/2) (γ x 1) 0).pos

/-- The two contacts needed by the banks, for one conic pair. -/
theorem pair_contacts {k : ℝ} (hk : 2 < k) (hu : k < 4)
    (hself : 8/3 < k → SelfPinches k) (hwall : k ≤ 8/3 → WallContacts k)
    (P : Measure Ω) (h : Ω → PlaneField) (γ : Ω → Fin 2 → Ray) (hp : IsProbabilityMeasure P)
    (hg : conicPair (Seed.flow k 0 0) P ![π/2,3*π/2] h γ) :
    ∀ᵐ x ∂P,
      let a := sheets (Seed.flow k 0 0) (π/2) (γ x 0)
      let b := sheets (Seed.flow k 0 0) (3*π/2) (γ x 1)
      Cof (a 0).pos (b 0).pos ∧ Cof (b 0).pos (a 1).pos := by
  have hk0 : 0 < k := by linarith
  have hflow : flowing k := ⟨hk0, hu⟩
  have hgood : (Seed.flow k 0 0).good := PlaneTurn.flow_good hflow
  have hchi := chi_pos_of_lt hk0 hu
  have hper := flow_r_period hk0
  have hd : ![π/2,3*π/2] 1 - ![π/2,3*π/2] 0 ∈
      Ioo 0 ((Seed.flow k 0 0).r / (Seed.flow k 0 0).σ) := by
    have hσ : (Seed.flow k 0 0).σ = chi k := rfl
    have e1 : ![π/2,3*π/2] 1 - ![π/2,3*π/2] 0 = π := by
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_fin_one]
      ring
    rw [e1, hper, hσ, period, mul_div_cancel_right₀ _ hchi.ne']
    exact ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩
  have hstrip := sampled (p := Seed.flow k 0 0) hgood hu hg hd
  by_cases h83 : 8/3 < k
  · filter_upwards [hstrip, hself h83 P h γ hp hg] with x hs hc
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_fin_one] at hs
    have ha0 := properLine_of_line hs.1
    have hb := properLine_of_line hs.2.1
    have ha1 := properLine_of_line hs.2.2.1
    have h0 : Cof (sheets (Seed.flow k 0 0) (π/2) (γ x 0) 0).pos
        (sheets (Seed.flow k 0 0) (3*π/2) (γ x 1) 0).pos := by
      intro t
      obtain ⟨⟨u, hu1, v, hv⟩, ⟨u', hu2, v', hv'⟩⟩ := hc t
      exact ⟨⟨u, hu1, pins_mem hs hv.symm⟩, ⟨u', hu2, pins_mem hs hv'.symm⟩⟩
    have h1 : Cof (sheets (Seed.flow k 0 0) (π/2) (γ x 0) 1).pos
        (sheets (Seed.flow k 0 0) (3*π/2) (γ x 1) 0).pos := by
      intro t
      obtain ⟨⟨u, hu1, v, hv⟩, ⟨u', hu2, v', hv'⟩⟩ := Cof.symm ha0 ha1 hc t
      refine ⟨⟨u, hu1, ?_⟩, ⟨u', hu2, ?_⟩⟩
      · rw [← hv]; exact pins_mem hs hv
      · rw [← hv']; exact pins_mem hs hv'
    exact ⟨h0, Cof.symm ha1 hb h1⟩
  · filter_upwards [hstrip, hwall (not_lt.1 h83) P h γ hp hg] with x hs hc
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_fin_one] at hs
    exact ⟨hc.1, Cof.symm (properLine_of_line hs.2.2.1) (properLine_of_line hs.2.1) hc.2⟩

/-- Both walls of one side meet cofinally (words of the root of node 34.4). -/
def CofinalBanks (k : ℝ) (d : Walls) (e : Side) :=
  let b := incidentPair k d e
  ∀ t : ℝ, (∃ u < t, b.1.pos u ∈ range b.2.pos) ∧
    (∃ u > t, b.1.pos u ∈ range b.2.pos)

theorem deck_deck (i j : ℤ) (w : ℂ) : deck i (deck j w) = deck (i + j) w := by
  unfold IGBlueprint.deck
  push_cast
  ring

/-- Cofinal banks, from the two statements about one conic pair. -/
theorem cofinalBanks_of (k : ℝ) (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
    (h28_3 : ∀ (k α β : ℝ), flowing k → -chi k < α →
      let p := Seed.flow k α β
      p.good ∧ p.r = fullTurn*(chi k+α) ∧ PlaneGraph p ∧ (∃ F, PlaneVersion p F) ∧
      ∀ U m, properData U m → ProperGraph p U m ∧
        ∀ V O, exitWindow V U → exitWindow O U → insideCompactly V O → ExitGraph p m V O U)
    (hk : 2 < k) (hu : k < 4) (hp : IsProbabilityMeasure P)
    (hl : ordinarySample P (.plane (period k)) k z (π/2) h L)
    (hr : ordinarySample P (.plane (period k)) k z (-π/2) h R)
    (hself : 8/3 < k → SelfPinches k) (hwall : k ≤ 8/3 → WallContacts k) :
    ∀ᵐ x ∂P, ∀ e, CofinalBanks k (wallData L R x) e := by
  have hk0 : 0 < k := by linarith
  obtain ⟨H, γ, hg, hid⟩ := pair_of_samples k P z h L R h28_3 hk0 hu hp hl hr
  filter_upwards [hid, pair_contacts hk hu hself hwall P H γ hp hg] with x hx hc e
  obtain ⟨hA, hB, _⟩ := hx
  obtain ⟨h0, h1⟩ := hc
  set p := Seed.flow k 0 0 with hpdef
  set g := Ray.groundIndex (γ x 0) with hgdef
  set C := (L x).companion (R x) with hCdef
  set f0 : ℝ → ℂ := IGBlueprint.deck 0 ∘ Ray.logPath ⊤ (γ x 0) with hf0
  set f1 : ℝ → ℂ := IGBlueprint.deck 0 ∘ Ray.logPath ⊤ (γ x 1) with hf1
  have hC : C.addIndex 1 = (γ x 1).addIndex g := hB.symm
  have hA' : (L x).ground = (γ x 0).addIndex g := hA.symm
  have logA : ∀ t, Ray.logPath ⊤ (L x).ground t =
      IGBlueprint.deck g (Ray.logPath ⊤ (γ x 0) t) := fun t => by
    rw [hA', N27_1.TurnShift.logPath_addIndex]
  have logC : ∀ t, Ray.logPath ⊤ C t =
      IGBlueprint.deck (-1 + g) (Ray.logPath ⊤ (γ x 1) t) := fun t => by
    have e1 : C = (C.addIndex 1).addIndex (-1) := by
      rw [N34_3.ray_addIndex_addIndex]
      funext m
      have h0 : (fun s => (C m).U s + ((1 + -1 : ℤ) : ℝ) * fullTurn) = (C m).U :=
        funext fun s => by simp
      exact (congrArg (fun U => PlaneRay.mk U (C m).X (C m).η) h0).symm
    conv_lhs => rw [e1, N27_1.TurnShift.logPath_addIndex, hC, N27_1.TurnShift.logPath_addIndex, deck_deck]
  have eA0 : (sheets p (π/2) (L x).ground 0).pos = IGBlueprint.deck g ∘ f0 := by
    funext t
    change IGBlueprint.deck 0 (Ray.logPath ⊤ (L x).ground t) =
      IGBlueprint.deck g (IGBlueprint.deck 0 (Ray.logPath ⊤ (γ x 0) t))
    rw [logA, deck_deck, deck_deck, zero_add, add_zero]
  have eB1 : (sheets p (-π/2) C 1).pos = IGBlueprint.deck g ∘ f1 := by
    funext t
    change IGBlueprint.deck 1 (Ray.logPath ⊤ C t) =
      IGBlueprint.deck g (IGBlueprint.deck 0 (Ray.logPath ⊤ (γ x 1) t))
    rw [logC, deck_deck, deck_deck]
    congr 1
    ring
  have eB0 : (sheets p (-π/2) C 0).pos = IGBlueprint.deck (-1 + g) ∘ f1 := by
    funext t
    change IGBlueprint.deck 0 (Ray.logPath ⊤ C t) =
      IGBlueprint.deck (-1 + g) (IGBlueprint.deck 0 (Ray.logPath ⊤ (γ x 1) t))
    rw [logC, deck_deck, deck_deck, zero_add, add_zero]
  have eA0' : (sheets p (π/2) (L x).ground 0).pos =
      IGBlueprint.deck (-1 + g) ∘ (sheets p (π/2) (γ x 0) 1).pos := by
    rw [eA0]
    funext t
    change IGBlueprint.deck g (IGBlueprint.deck 0 (Ray.logPath ⊤ (γ x 0) t)) =
      IGBlueprint.deck (-1 + g) (IGBlueprint.deck 1 (Ray.logPath ⊤ (γ x 0) t))
    rw [deck_deck, deck_deck]
    congr 1
    ring
  have key : Cof (incidentPair k (wallData L R x) e).1.pos
      (incidentPair k (wallData L R x) e).2.pos := by
    unfold incidentPair Side.select
    change Cof (ite _ (sheets p (π/2) (L x).ground 0, sheets p (-π/2) C 1)
        (sheets p (-π/2) C 0, sheets p (π/2) (L x).ground 0)).1.pos
      (ite _ (sheets p (π/2) (L x).ground 0, sheets p (-π/2) C 1)
        (sheets p (-π/2) C 0, sheets p (π/2) (L x).ground 0)).2.pos
    split_ifs
    · change Cof (sheets p (π/2) (L x).ground 0).pos (sheets p (-π/2) C 1).pos
      rw [eA0, eB1]
      exact h0.deck g
    · change Cof (sheets p (-π/2) C 0).pos (sheets p (π/2) (L x).ground 0).pos
      rw [eB0, eA0']
      exact h1.deck (-1 + g)
  exact key

end IGBlueprint.Lib.N34_4
