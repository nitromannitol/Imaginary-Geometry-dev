import IGBlueprint.Lib.N62_8FinTop

/-!
# Node 62.8: corrected forms of `PairStep` and `MergeStep`

`MergeStep` compares the boundary graph of 36.1, which starts at the time `R.incoming` of the ray, with the stage restarted at
the same visit. The stage restarts well only at landings (`StageGood.landing`), but the frozen 36.1 does not say that
`R.incoming` is one: earlier contacts could accumulate there. The caps built in the proof of 36.1 all start at a landing, so
this is asked for (`Lands`) in `PairStepB` and given to `MergeStepB`. `MergeStepB` also gets the flattening of the contact.
`n62_8_of_stepsB` is the frozen statement from the corrected list.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N62_8Fin

open IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N27_3Fin

/-- Just before its start the incoming ray is off the receiving wall. -/
def Lands (R : RecordCap) (a b : Passage) : Prop :=
  ∃ v < R.incoming, ∃ N ∈ 𝓝 R.old, ∀ r ∈ Ioo v R.incoming, ∀ y ∈ N, b.pos r ≠ a.pos y

/-- The boundary graphs at a contact of positive height, in every window which is clear on the side `e`,
started at a landing. -/
def LandBank (k : ℝ) (T : GraphTest) {O : Window} (h : Fld O) (a b : Passage) (s t : ℝ) : Prop :=
  ∀ e D, a.signed b k s t e D → 0 < e.sign * D → ∀ V ≤ O, a.clearSide s e V →
    ∃ R : RecordCap, R.incident V a b s t e ∧ Lands R a b ∧
      (R.segment b, R.incidentField k b (restrictField V h)) ∈ T (Word.one e.opp 0 (e.sign * D / lam k - 2))

/-- **Step 3, corrected.** -/
def PairStepB (k : ℝ) : Prop :=
  ∀ {Ω ι : Type} [MeasurableSpace Ω] [Countable ι] (B : Background) (P : Measure Ω) (z : ι → ℂ) (θ : ι → ℝ)
    (h : Ω → Fld B.U) (γ : Ω → ι → Ray), SameField B k P z θ h γ → ∀ T : GraphTest, usualGraph k T →
    ∀ᵐ x ∂P, ∀ i j,
      let a := Passage.ray B.U (z i) (γ x i) k (θ i)
      let b := Passage.ray B.U (z j) (γ x j) k (θ j)
      IsPath a ∧ IsPath b ∧ ∀ s ∈ a.I, ∀ t ∈ b.I, a.pos s = b.pos t → ¬ a.sameIn b s t →
        ∃ (A C : Passage) (s' t' : ℝ) (O : Window), O ≤ B.U ∧ a.pos s ∈ points O ∧
          Twin a A s s' ∧ Twin b C t t' ∧ A.freshAt C s' t' ∧ A.rule C k s' t' ∧
          Banked k (h x) A s' ∧ (∀ᶠ r in 𝓝 t', Banked k (h x) C r) ∧
          LandBank k T (restrictField O (h x)) A C s' t'

/-- **Step 6, corrected.** -/
def MergeStepB (k : ℝ) : Prop :=
  ∀ {U O : Window} (S : Set Sample) (θ q t x₀ s' t' : ℝ) (h : Fld U) (w : Word) (X : Stage) (g : HField)
    (d : Receiver) (A C : Passage), Rigid k S → (∀ p ∈ S, Reads k p.1 p.2.2) → StageGood k S w X g →
    Picture k θ h w X g d q A C t x₀ s' t' → -2 < q → O ≤ U → A.pos s' ∈ points O →
    (∃ D, A.signed C k s' t' d.s.opp D) →
    (∀ V ≤ O, A.clearSide s' d.s.opp V → ∃ R : RecordCap, R.incident V A C s' t' d.s.opp ∧ Lands R A C ∧
      (R.segment C, R.incidentField k C (restrictField V (restrictField O h))) ∈ testOf S (Word.one d.s 0 q)) →
    ∃ r ∈ Ioo t 1, ∃ σ, σ t = t' ∧ Carried d X.path C t r σ

/-- **The assembly from the corrected steps.** -/
theorem n62_8_of_stepsB (h1 : ∀ k, flowing k → RigidStep k) (h2 : ∀ k, flowing k → StageStep k)
    (h3 : ∀ k, flowing k → PairStepB k) (h4 : ∀ k, flowing k → TestStep k)
    (h5 : ∀ k, flowing k → HeightStep k) (h6 : ∀ k, flowing k → MergeStepB k)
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
  filter_upwards [stage_ae (h2 k hk) hS hy, h3 k hk B P z θ h γ hf (testOf S) (h4 k hk S hS)]
    with x hG hP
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
    hpic hq hO (tA.pos ▸ haO) ⟨D, hD⟩ fun V hV hc => by
      have := hat _ D hD hpos V hV hc
      rwa [hopp, hwt] at this
  subst hτ
  obtain ⟨r', hr', τ', hτ', hCb⟩ := out_push hr hCr tC.symm
  obtain ⟨c1, c2, c3, c4⟩ := out_of_carried m2 ht.1 pb ht01.1.le hr' hCb
  rw [hτ'] at c2 c4
  exact ⟨r', hr', τ' r', c1, c2, c3, c4⟩

end IGBlueprint.Lib.N62_8Fin
