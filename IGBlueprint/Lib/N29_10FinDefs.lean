import IGBlueprint.Lib.N29_15FinPath
import IGBlueprint.Lib.N29_7FinScale
import IGBlueprint.Lib.N29_8FinSmp
import IGBlueprint.Lib.N29_5FinPack
import IGBlueprint.Lib.N29_5FinProb
import IGBlueprint.Lib.N29_5FinPart
import IGBlueprint.Lib.N29_5FinCross
import IGBlueprint.Lib.N29_2LineDeck
import IGBlueprint.S29Lifts

/-!
# Node 29.10: the typed steps and the assembly

`Laced η u s v t`: the loop `[u,v]` of the path is clean, its base is visited at `u` and `v` only, and a point of the open
loop is visited again at a later time `t`. For the lens with the point of time `v` on its wall the first physical boundary
point is not the opening; for the lens with the point of time `s` on its other wall the last one is not the closing.
Neither the reversal (node 76.6) nor the law of the second ray (node 29.8) is needed.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N29_10Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N29_7Fin
  IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_8Fin IGBlueprint.Lib.N29_15Fin

/-- The frozen definition `Lens.physicalError`, word for word (its file states the node itself). -/
def physicalError (l : Lens) (c : Curve) (s : Side) : Prop :=
  let A := pt '' frontier l.physical
  let y := s.select c c.rev
  let t := y.firstTime A
  y.run t ∈ A ∧ y.run t ≠ expPacked (s.select l.entry l.exit)

/-- The words of node 29.10. -/
def Goal : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (γ : Ω → Fin 2 → Ray),
    conicPair (.flow 3 0 0) P ![0,π] h γ →
    ∀ e : Side, Positive P {x |
      let a := γ x 0
      ∃ l : Lens, l.based (.flow 3 0 0) 0 a ∧
        physicalError l (Ray.limitPath ⊤ 0 a) e ∧
        l.crosses (sheets (.flow 3 0 0) π (γ x 1) 0).packedLine}

/-- Two interlaced double points, the first one a clean loop with a base of two visits. -/
structure Laced (η : ℝ → ℂ) (u s v t : ℝ) : Prop where
  us : u < s
  sv : s < v
  vt : v < t
  loop : η u = η v
  back : η s = η t
  inj : InjOn η (Ico u v)
  fresh : ∀ w ≤ u, ∀ r ∈ Ioo u v, η w ≠ η r
  base : ∀ w, η w = η v → w = u ∨ w = v

/-- Step 1: the configuration occurs almost surely. -/
def StepLaced : Prop :=
  ∀ p : Seed, p.good → p.q < 4 → p.ρ < avoid p.q → ∀ᵐ e ∂p.rayLaw, ∃ u s v t, Laced e.η u s v t

/-- The point of time `a` on the lower wall is the point of time `b` on the upper wall. -/
def Contact (f : ℝ → ℂ) (a b : ℝ) : Prop := f a = deck 1 (f b)

/-- Step 2: the two double points are contacts of the same sign. -/
def StepContact : Prop :=
  ∀ (f : ℝ → ℂ) (η : ℝ → ℂ) (u s v t : ℝ), ProperLine f → Below f (deck 1 ∘ f) →
    (∀ x, Complex.exp (f x) = η x) → Laced η u s v t →
    (Contact f u v ∧ ∃ t' > v, Contact f s t') ∨ (Contact f v u ∧ ∃ t' > v, Contact f t' s)

/-- The boundary contains a point which is visited before the opening is. -/
def Early (l : Lens) (η : ℝ → ℂ) : Prop :=
  ∃ u z, l.entry = pt (pk z) ∧ η u ∈ frontier l.physical ∧ ∀ w ≤ u, η w ≠ Complex.exp z

/-- The boundary contains a point which is visited after the last visit of the closing. -/
def Late (l : Lens) (η : ℝ → ℂ) : Prop :=
  ∃ t z, l.exit = pt (pk z) ∧ η t ∈ frontier l.physical ∧ Bornology.IsBounded l.physical ∧
    ∀ w ≥ t, η w ≠ Complex.exp z

/-- Step 3: the two lenses. -/
def StepLens : Prop :=
  ∀ (a c : Passage) (η : ℝ → ℂ) (u s v t : ℝ), ProperLine a.pos → c.pos = deck 1 ∘ a.pos →
    Below a.pos c.pos → (∀ x, Complex.exp (a.pos x) = η x) → Laced η u s v t →
    ((Contact a.pos u v ∧ ∃ t' > v, Contact a.pos s t') ∨ (Contact a.pos v u ∧ ∃ t' > v, Contact a.pos t' s)) →
    (∃ l : Lens, l.incident a c ∧ Early l η) ∧ ∃ l : Lens, l.incident a c ∧ Late l η

/-- Step 4: early and late points are physical errors of the whole path. -/
def StepPath : Prop :=
  ∀ (e : PlaneRay) (l : Lens), Nice e → Fine e →
    (Early l e.η → physicalError l (N29_15Fin.whole e) .left) ∧ (Late l e.η → physicalError l (N29_15Fin.whole e) .right)

variable {Ω : Type} [MeasurableSpace Ω] {p : Seed} {P : Measure Ω} {θ : Fin 2 → ℝ} {h : Ω → PlaneField}
  {γ : Ω → Fin 2 → Ray}

/-- **Both errors occur almost surely**, for every conical pair of rays which touch themselves. -/
theorem ae_errors (h1 : StepLaced) (h2 : StepContact) (h3 : StepLens) (h4 : StepPath)
    (h292 : type_of% @IGBlueprint.n29_2)
    (h295 : ∀ {Ω : Type} [MeasurableSpace Ω] (p : Seed) (P : Measure Ω) (θ : Fin 2 → ℝ) (h : Ω → PlaneField)
      (γ : Ω → Fin 2 → Ray), p.good → p.q < 4 → conicPair p P θ h γ → θ 1 - θ 0 ∈ Ioo 0 (p.r/p.σ) →
      ∀ᵐ x ∂P, logPartition (sheets p (θ 0) (γ x 0) 0) (sheets p (θ 1) (γ x 1) 0) (sheets p (θ 0) (γ x 0) 1))
    (hp : p.good) (hk : p.q < 4) (hc : p.ρ < avoid p.q) (hg : conicPair p P θ h γ)
    (hd : θ 1 - θ 0 ∈ Ioo 0 (p.r/p.σ)) :
    ∀ᵐ x ∂P, ∀ e : Side, ∃ l : Lens, l.based p (θ 0) (γ x 0) ∧
      physicalError l (Ray.limitPath ⊤ 0 (γ x 0)) e ∧ l.crosses (sheets p (θ 1) (γ x 1) 0).packedLine := by
  obtain ⟨e, j, S⟩ := exists_smp hp hk hg
  have hm : P.map (fun x => e x 0) = p.rayLaw := by
    rw [← N24_5.Closed.map_fst_entrance S.good, ← (S.law 0).2,
      AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable (S.law 0).1]
    rfl
  have hl := h1 p hp hk hc
  rw [← hm] at hl
  filter_upwards [ae_of_ae_map (S.meas_e 0) hl, S.nice, S.seq, h292 p P θ h γ hp hk hg hd,
    h295 p P θ h γ hp hk hg hd] with x b1 b2 b3 b4 b5
  obtain ⟨u, s, v, t, L⟩ := b1
  have hf := (b2 0).2.addIndex (j x 0)
  have hb := properLine_of_isLine (isLine_logLine (b2 1).2.log (b2 1).2.cont (j x 1) 0 p (θ 1))
  have b4' : (sheets p (θ 0) (γ x 0) 0).between (sheets p (θ 1) (γ x 1) 0) (sheets p (θ 0) (γ x 0) 1) := b4
  have hw : Ray.limitPath ⊤ 0 (γ x 0) = N29_15Fin.whole (e x 0) := by rw [b3 0]; exact limit_whole (b2 0).1 _
  rw [hw]
  rw [b3 0] at b4' b5 ⊢
  rw [b3 1] at b4' b5 ⊢
  set a := sheets p (θ 0) ((e x 0).addIndex (j x 0)).sequence with ha
  have ea := sheet_zero hf p (θ 0)
  have a0 : ProperLine (a 0).pos := by rw [ha, ea]; exact hf.line
  have hc1 : (a 1).pos = deck 1 ∘ (a 0).pos := sheets_one p _ _
  have a1 : ProperLine (a 1).pos := by rw [hc1, ha, ea]; exact N29_7Fin.properLine_deck hf
  have hB : Below (a 0).pos (a 1).pos := (below_of_up a0 hb fun z hz => (b4' hz).1).trans
    (below_of_down hb a1 fun z hz => (b4' hz).2)
  have hη : ∀ y, Complex.exp ((a 0).pos y) = (e x 0).η y := fun y => by rw [ha, ea]; exact hf.exp y
  obtain ⟨⟨l, i1, i2⟩, l', i3, i4⟩ := h3 _ _ _ u s v t a0 hc1 hB hη L (h2 _ _ u s v t a0 (hc1 ▸ hB) hη L)
  have h5 := h4 (e x 0)
  have hcr := b5.2.2.2.2.2.1
  have key : ∀ (l : Lens) (k : Side), l.incident (a 0) (a 1) → physicalError l (N29_15Fin.whole (e x 0)) k →
      ∃ l : Lens, l.based p (θ 0) ((e x 0).addIndex (j x 0)).sequence ∧ physicalError l (N29_15Fin.whole (e x 0)) k ∧
        l.crosses (sheets p (θ 1) ((e x 1).addIndex (j x 1)).sequence 0).packedLine := fun l k i q => by
    obtain ⟨n, hn⟩ := exists_based hf p (θ 0) b5 i
    exact ⟨N29_7Fin.turnBy l n, hn, q, hcr _ (incident_turnBy i n)⟩
  rintro (_ | _)
  · exact key l _ i1 ((h5 l (b2 0).1 (b2 0).2).1 i2)
  · exact key l' _ i3 ((h5 l' (b2 0).1 (b2 0).2).2 i4)

/-- The constants of the node. -/
theorem constants : (Seed.flow 3 0 0).good ∧ (Seed.flow 3 0 0).q < 4 ∧
    (Seed.flow 3 0 0).ρ < avoid (Seed.flow 3 0 0).q ∧
    π - 0 ∈ Ioo 0 ((Seed.flow 3 0 0).r/(Seed.flow 3 0 0).σ) := by
  have h3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hρ : (Seed.flow 3 0 0).ρ = -1 := by simp only [Seed.flow]; ring
  have hpi := Real.pi_pos
  have hr : (Seed.flow 3 0 0).r = π / Real.sqrt 3 := by
    unfold Seed.r; rw [hρ]; show (-1+2) * (π / Real.sqrt 3) = _; ring
  have hσ : (Seed.flow 3 0 0).σ = 1 / (2 * Real.sqrt 3) := by
    show 2 / Real.sqrt 3 - Real.sqrt 3 / 2 = _
    field_simp; nlinarith
  refine ⟨⟨by show (0 : ℝ) < 3; norm_num, by rw [hρ]; norm_num⟩, by show (3 : ℝ) < 4; norm_num, ?_, ?_⟩
  · rw [hρ]; show (-1 : ℝ) < 3/2-2; norm_num
  · have : π / Real.sqrt 3 / (1 / (2 * Real.sqrt 3)) = 2 * π := by field_simp
    rw [hr, hσ, this]; constructor <;> linarith

/-- An almost sure property of a probability is a positive event. -/
theorem positive_of_ae [IsProbabilityMeasure P] {A : Set Ω} (hA : ∀ᵐ x ∂P, x ∈ A) : Positive P A := by
  obtain ⟨B, hB, hm, h0⟩ := exists_measurable_superset_of_null (show P Aᶜ = 0 from hA)
  refine ⟨Bᶜ, hm.compl, compl_subset_comm.1 hB, ?_⟩
  rw [prob_compl_eq_one_sub hm, h0]; simp

/-- **Node 29.10 from its steps.** -/
theorem assembly (h1 : StepLaced) (h2 : StepContact) (h3 : StepLens) (h4 : StepPath)
    (h292 : type_of% @IGBlueprint.n29_2)
    (h295 : ∀ {Ω : Type} [MeasurableSpace Ω] (p : Seed) (P : Measure Ω) (θ : Fin 2 → ℝ) (h : Ω → PlaneField)
      (γ : Ω → Fin 2 → Ray), p.good → p.q < 4 → conicPair p P θ h γ → θ 1 - θ 0 ∈ Ioo 0 (p.r/p.σ) →
      ∀ᵐ x ∂P, logPartition (sheets p (θ 0) (γ x 0) 0) (sheets p (θ 1) (γ x 1) 0) (sheets p (θ 0) (γ x 0) 1)) :
    Goal := by
  intro Ω _ P h γ hg e
  obtain ⟨c1, c2, c3, c4⟩ := constants
  have := hg.2.1
  exact positive_of_ae ((ae_errors h1 h2 h3 h4 h292 @h295 c1 c2 c3 hg c4).mono fun x hx => hx e)

end IGBlueprint.Lib.N29_10Fin
