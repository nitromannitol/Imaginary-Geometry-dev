import IGBlueprint.Lib.N62_8FinDetAsm

/-!
# Node 62.8: the wall of the cap is the wall at the contact

In `RecordCap.incident` the bank of the cap on the receiving side lies on `a.pos '' Ioc R.old u` for *some* later time `u` of the
receiver. A ray may return to the contact point at a later time, and then the bank may change to the later strand there,
in every window. The stage does not see that strand, so the cap cannot be compared with it. `WallIn` asks that the bank
lies on a given neighbourhood of the contact on the receiver. The caps of 36.1 have this: in `N36_1Fin.capMove` the
interval `[l, r]` of the receiver can be taken in any neighbourhood, and the bank lies on `a.pos '' Ioc o' r`.
`n62_8_of_stepsE` is the frozen statement from `RigidStep`, `StageStepD`, `PairStepE`, `TestStep`, `HeightStep`, `MergeStepE`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N62_8Fin

open IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N27_3Fin

/-- The bank of the cap on the receiver is traced in the set `N` of times. -/
def WallIn (R : RecordCap) (a : Passage) (e : Side) (N : Set ℝ) : Prop :=
  R.chart.f '' (Complex.ofReal '' (e.opp.ray ∩ Icc (-2) 2)) ⊆ a.pos '' N

/-- `LandBank`, with the bank on the receiver near the contact. -/
def LandBankE (k : ℝ) (T : GraphTest) {O : Window} (h : Fld O) (a b : Passage) (s t : ℝ) : Prop :=
  ∀ e D, a.signed b k s t e D → 0 < e.sign * D → ∀ V ≤ O, a.clearSide s e V → ∀ N ∈ 𝓝 s,
    ∃ R : RecordCap, R.incident V a b s t e ∧ Lands R a b ∧ WallIn R a e N ∧
      (R.segment b, R.incidentField k b (restrictField V h)) ∈ T (Word.one e.opp 0 (e.sign * D / lam k - 2))

/-- **Step 3, with the bank on the receiver near the contact.** -/
def PairStepE (k : ℝ) : Prop :=
  ∀ {Ω ι : Type} [MeasurableSpace Ω] [Countable ι] (B : Background) (P : Measure Ω) (z : ι → ℂ) (θ : ι → ℝ)
    (h : Ω → Fld B.U) (γ : Ω → ι → Ray), SameField B k P z θ h γ → ∀ T : GraphTest, usualGraph k T →
    ∀ᵐ x ∂P, ∀ i j,
      let a := Passage.ray B.U (z i) (γ x i) k (θ i)
      let b := Passage.ray B.U (z j) (γ x j) k (θ j)
      IsPath a ∧ IsPath b ∧ ∀ s ∈ a.I, ∀ t ∈ b.I, a.pos s = b.pos t → ¬ a.sameIn b s t →
        ∃ (A C : Passage) (s' t' : ℝ) (O : Window), O ≤ B.U ∧ a.pos s ∈ points O ∧
          Twin a A s s' ∧ Twin b C t t' ∧ A.freshAt C s' t' ∧ A.rule C k s' t' ∧
          Banked k (h x) A s' ∧ (∀ᶠ r in 𝓝 t', Banked k (h x) C r) ∧
          LandBankE k T (restrictField O (h x)) A C s' t'

/-- **Step 6, with the bank on the receiver near the contact.** -/
def MergeStepE (k : ℝ) : Prop :=
  ∀ {U O : Window} (S : Set Sample) (θ q t x₀ s' t' : ℝ) (h : Fld U) (w : Word) (X : Stage) (g : HField)
    (d : Receiver) (A C : Passage), Rigid k S → (∀ p ∈ S, Reads k p.1 p.2.2) → StageGood k S w X g → Moves w X →
    Picture k θ h w X g d q A C t x₀ s' t' → x₀ ∉ w.marks → -2 < q → O ≤ U → A.pos s' ∈ points O →
    (∃ D, A.signed C k s' t' d.s.opp D) →
    (∀ V ≤ O, A.clearSide s' d.s.opp V → ∀ N ∈ 𝓝 s', ∃ R : RecordCap, R.incident V A C s' t' d.s.opp ∧ Lands R A C ∧
      WallIn R A d.s.opp N ∧
      (R.segment C, R.incidentField k C (restrictField V (restrictField O h))) ∈ testOf S (Word.one d.s 0 q)) →
    ∃ r ∈ Ioo t 1, ∃ σ, σ t = t' ∧ Carried d X.path C t r σ

variable {k : ℝ}

theorem mergeStepE_of (h : MergeStepD k) : MergeStepE k :=
  fun S θ q t x₀ s' t' h' w X g d A C a b c m p x v o i sg hR => h S θ q t x₀ s' t' h' w X g d A C a b c m p x v o i sg
    fun V hV hc => (hR V hV hc univ univ_mem).imp fun _ hr => ⟨hr.1, hr.2.1, hr.2.2.2⟩

theorem pairStepB_of (h : PairStepE k) : PairStepB k := by
  intro Ω ι _ _ B P z θ g γ hf T hT
  filter_upwards [h B P z θ g γ hf T hT] with x hx i j
  obtain ⟨h1, h2, h3⟩ := hx i j
  refine ⟨h1, h2, fun s hs t ht hst hn => ?_⟩
  obtain ⟨A, C, s', t', O, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := h3 s hs t ht hst hn
  exact ⟨A, C, s', t', O, a1, a2, a3, a4, a5, a6, a7, a8, fun e D b1 b2 V b3 b4 =>
    (a9 e D b1 b2 V b3 b4 univ univ_mem).imp fun _ hr => ⟨hr.1, hr.2.1, hr.2.2.2⟩⟩

/-- **The assembly from the corrected steps.** -/
theorem n62_8_of_stepsE (h1 : ∀ k, flowing k → RigidStep k) (h2 : ∀ k, flowing k → StageStepD k)
    (h3 : ∀ k, flowing k → PairStepE k) (h4 : ∀ k, flowing k → TestStep k)
    (h5 : ∀ k, flowing k → HeightStep k) (h6 : ∀ k, flowing k → MergeStepE k)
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
  filter_upwards [stage_aeD (h2 k hk) hS hy, h3 k hk B P z θ h γ hf (testOf S) (h4 k hk S hS)]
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
    hGC.moves hpic (fun hmk => hGC.passive d.s d.base q m1 x₀ hx₀ hmk t ht01 hx₀'.symm) hq hO (tA.pos ▸ haO) ⟨D, hD⟩
    fun V hV hc N hN => by
      have := hat _ D hD hpos V hV hc N hN
      rwa [hopp, hwt] at this
  subst hτ
  obtain ⟨r', hr', τ', hτ', hCb⟩ := out_push hr hCr tC.symm
  obtain ⟨c1, c2, c3, c4⟩ := out_of_carried m2 ht.1 pb ht01.1.le hr' hCb
  rw [hτ'] at c2 c4
  exact ⟨r', hr', τ' r', c1, c2, c3, c4⟩

end IGBlueprint.Lib.N62_8Fin
