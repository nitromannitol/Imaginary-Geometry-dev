import IGBlueprint.Lib.N62_8FinDetDefs

/-!
# Node 62.8: the steps with the contact off the marks of the word

A word may have a mark of weight zero inside an interval of constant weight. `Stage.landingEnd` excludes all marks, so
`StageGood.landing` says nothing about a landing at such a mark. `StageGoodC` adds that the path does not visit the marks
inside the intervals of constant weight. Nothing is asked at marks where the weight changes: the path may end at one.
`n62_8_of_stepsC` is the frozen statement from `RigidStep`, `StageStepC`, `PairStepB`, `TestStep`, `HeightStep`, `MergeStepC`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N62_8Fin

open IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N27_3Fin

/-- `StageGood`, and the marks inside the intervals of constant weight are not visited. -/
structure StageGoodC (k : ℝ) (S : Set Sample) (w : Word) (X : Stage) (g : HField) : Prop extends
    StageGood k S w X g where
  passive : ∀ s J q, OpenReading w s J q → ∀ x ∈ J, x ∈ w.marks → ∀ t ∈ Ioo (0 : ℝ) 1, X.path.run t ≠ realPt x

/-- **Step 2, corrected.** -/
def StageStepC (k : ℝ) : Prop :=
  ∀ S : Set Sample, Carrier k S → ∃ E : Set (Word × (Stage × HField)), MeasurableSet E ∧
    (∀ w : Word, w.ready → ∀ᵐ p ∂coupled k w, (w, p) ∈ E) ∧
    ∀ p ∈ E, StageGoodC k S p.1 p.2.1 p.2.2

variable {k : ℝ}

/-- The good samples of the held stage. -/
theorem stage_aeC (hS : StageStepC k) {S : Set Sample} (hc : Carrier k S) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → HeldStage} (hy : heldLaw k P Y) :
    ∀ᵐ x ∂P, StageGoodC k S (Y x).w (Y x).X (Y x).h := by
  obtain ⟨E, hE, h1, h2⟩ := hS S hc
  have : Nonempty (Stage × HField) := by
    by_contra h
    rw [not_nonempty_iff] at h
    obtain ⟨x⟩ : Nonempty Ω := by
      by_contra h'
      rw [not_nonempty_iff] at h'
      have := measure_univ (μ := P)
      rw [Set.eq_empty_of_isEmpty (univ : Set Ω), measure_empty] at this
      exact zero_ne_one this
    exact h.false ((Y x).X, (Y x).h)
  have h3 : MeasurableSet {p : (Word × (ℕ → ℝ)) × (Stage × HField) | (p.1.1, p.2) ∈ E} :=
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd) hE
  filter_upwards [N1_1.ae_of_conditional hy h3 fun b J hJ => hJ.2.ae_le (h1 b.1 hJ.1)] with x hx
  exact h2 _ hx

/-- **The assembly from the corrected steps.** -/
theorem n62_8_of_stepsC (h1 : ∀ k, flowing k → RigidStep k) (h2 : ∀ k, flowing k → StageStepC k)
    (h3 : ∀ k, flowing k → PairStepB k) (h4 : ∀ k, flowing k → TestStep k)
    (h5 : ∀ k, flowing k → HeightStep k) (h6 : ∀ k, flowing k → MergeStepC k)
    {Ω ι : Type} [MeasurableSpace Ω] [Countable ι]
    (B : Background) (k : ℝ) (P : Measure Ω) (z : ι → ℂ) (θ : ι → ℝ)
    (h : Ω → Fld B.U) (γ : Ω → ι → Ray) (Y : Ω → HeldStage)
    (hf : SameField B k P z θ h γ) (hy : heldLaw k P Y) :
    ∀ᵐ x ∂P, ∀ i j,
      let a := Passage.ray B.U (z i) (γ x i) k (θ i)
      let b := Passage.ray B.U (z j) (γ x j) k (θ j)
      let X := (Y x).X.path
      ∀ d : Receiver, ∀ q, -2 < q → d.meets a (Y x).w q →
        d.transports k (θ j) (h x) (Y x) →
        ∀ t ∈ Ioo (0 : ℝ) 1, X.run t ∈ realPt '' d.base →
          q < avoid k ∧ ∀ u ∈ b.I, b.localArc u →
            d.F (X.run t) = pt (b.pos u) → d.continues X b t u := by
  have hk := hf.1
  have := hf.2.2.1
  obtain ⟨S, hS, hR, hRd⟩ := h1 k hk
  filter_upwards [stage_aeC (h2 k hk) hS hy, h3 k hk B P z θ h γ hf (testOf S) (h4 k hk S hS)]
    with x hGC hP
  have hG := hGC.toStageGood
  intro i j
  dsimp only
  intro d q hq hm ht t ht01 hxt
  obtain ⟨m0, m1, m2, m3, m4, m5, m6⟩ := hm
  obtain ⟨x₀, hx₀, hx₀'⟩ := hxt
  refine ⟨lt_of_not_ge fun hle => hG.misses d.s d.base q m1 hle t ht01 ⟨x₀, hx₀, hx₀'⟩, ?_⟩
  intro u hu _ hut s hs v hv hvu htr hpc
  obtain ⟨pa, pb, hP⟩ := hP i j
  set a := Passage.ray B.U (z i) (γ x i) k (θ i) with had
  set b := Passage.ray B.U (z j) (γ x j) k (θ j) with hbd
  obtain ⟨ρ, r1, r2, r3⟩ := exists_wall m0 m2 m3 ht.1 pa m6
  obtain ⟨s₁, hs₁, σ, rfl, hσ⟩ := exists_incoming m0 m2 m3 ht.1 hG.upper hG.inj ht01 hx₀ hx₀'.symm pb hu hv
    hvu hs htr hpc
  have hns := not_sameIn m2 m0 m3 hG.leaves pa pb ht01 hx₀ r1 r2 r3 hs₁ hσ
  have hab : a.pos (ρ x₀) = b.pos (σ t) := pt_inj (by rw [← (r3 x₀ hx₀).2, hx₀', hut])
  obtain ⟨A, C, s', t', O, hO, haO, tA, tC, hfr, hrl, bA, bC, hat⟩ :=
    hP (ρ x₀) (r3 x₀ hx₀).1 (σ t) hu hab hns
  have hpic : Picture k (θ j) (h x) (Y x).w (Y x).X (Y x).h d q A C t x₀ s' t' :=
    { pos := m0, read := m1, cont := m2, inj := m3, diff := m4, lift := m5, maps := ht.1, field := ht.2,
      time := ht01, base := hx₀, at_ := hx₀'.symm, wall := wall_push hx₀ r1 r2 r3 tA,
      incoming := in_push hs₁ hσ tC, pathA := tA.pb, pathC := tC.pb, fresh := hfr
      offset := by
        rw [← tC.fwd.1, hbd]
        show -(θ j) * chi k - ((0 : ℤ) : ℝ) * _ = _
        push_cast; ring }
  obtain ⟨D, hD, hDv⟩ := h5 k hk S (θ j) q t x₀ s' t' (h x) (Y x).w (Y x).X (Y x).h d A C hG hpic hrl bA bC
  have hlam : 0 < lam k := N18_1Fin.lam_pos hk.1
  have hpos : 0 < d.s.opp.sign * D := by rw [hDv]; exact mul_pos hlam (by linarith)
  have hopp : d.s.opp.opp = d.s := by cases d.s <;> rfl
  have hwt : d.s.opp.sign * D / lam k - 2 = q := by rw [hDv]; field_simp; ring
  obtain ⟨r, hr, τ, hτ, hCr⟩ := h6 k hk S (θ j) q t x₀ s' t' (h x) (Y x).w (Y x).X (Y x).h d A C hR hRd hG
    hpic (fun hmk => hGC.passive d.s d.base q m1 x₀ hx₀ hmk t ht01 hx₀'.symm) hq hO (tA.pos ▸ haO) ⟨D, hD⟩
    fun V hV hc => by
      have := hat _ D hD hpos V hV hc
      rwa [hopp, hwt] at this
  subst hτ
  obtain ⟨r', hr', τ', hτ', hCb⟩ := out_push hr hCr tC.symm
  obtain ⟨c1, c2, c3, c4⟩ := out_of_carried m2 ht.1 pb ht01.1.le hr' hCb
  rw [hτ'] at c2 c4
  exact ⟨r', hr', τ' r', c1, c2, c3, c4⟩

end IGBlueprint.Lib.N62_8Fin
