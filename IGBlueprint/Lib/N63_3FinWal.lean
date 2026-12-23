import IGBlueprint.Lib.N62_8Fin

/-!
# Node 63.3: the deterministic form of 62.8

`Meet k T h a b` collects what 62.8 uses about two rays of one field. `go_wall`: a good stage which arrives at a wall together with a ray goes on
together with this ray. The chart is chosen after the sample. This is the end of the proof of `n62_8_of_stepsE`, for one sample.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N63_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_8Fin
open IGBlueprint.Lib.N28_2Fin (IsPath Twin)

/-- What 62.8 uses about the rays `a` and `b` of the field `h`. -/
def Meet (k : ℝ) (T : GraphTest) {U : Window} (h : Fld U) (a b : Passage) : Prop :=
  ∀ s ∈ a.I, ∀ t ∈ b.I, a.pos s = b.pos t → ¬ a.sameIn b s t →
    ∃ (A C : Passage) (s' t' : ℝ) (O : Window), O ≤ U ∧ a.pos s ∈ points O ∧
      Twin a A s s' ∧ Twin b C t t' ∧ A.freshAt C s' t' ∧ A.rule C k s' t' ∧
      Banked k h A s' ∧ (∀ᶠ r in 𝓝 t', Banked k h C r) ∧ LandBankE k T (restrictField O h) A C s' t'

/-- All rays of one family, almost surely. -/
theorem meet_ae {k : ℝ} (hk : flowing k) {Ω ι : Type} [MeasurableSpace Ω] [Countable ι] {B : Background} {P : Measure Ω} {z : ι → ℂ} {θ : ι → ℝ}
    {h : Ω → Fld B.U} {γ : Ω → ι → Ray} (hf : SameField B k P z θ h γ) {T : GraphTest} (hT : usualGraph k T) :
    ∀ᵐ x ∂P, ∀ i j, IsPath (Passage.ray B.U (z i) (γ x i) k (θ i)) ∧
      Meet k T (h x) (Passage.ray B.U (z i) (γ x i) k (θ i)) (Passage.ray B.U (z j) (γ x j) k (θ j)) := by
  filter_upwards [pairStepE hk B P z θ h γ hf T hT] with x hx i j
  exact ⟨(hx i j).1, (hx i j).2.2⟩

variable {k θ q : ℝ} {S : Set Sample} {U : Window} {h : Fld U} {w : Word} {X : Stage} {g : HField} {a b : Passage} {d : Receiver}

/-- **62.8 for one sample.** -/
theorem go_wall (hk : flowing k) (hR : Rigid k S) (hRd : ∀ p ∈ S, Reads k p.1 p.2.2) (hGC : StageGoodD k S w X g)
    (pa : IsPath a) (pb : IsPath b) (hP : Meet k (testOf S) h a b) (hbo : b.offset = -(θ * chi k))
    (hq : -2 < q) (hm : d.meets a w q) (hF : MapsTo d.F d.rim (onSphere U))
    (hfd : restrictField d.cap g = coordField d.cap (localCoord d.F) d.arg (chi k) (shift h (θ * chi k)))
    {t x₀ : ℝ} (ht01 : t ∈ Ioo (0 : ℝ) 1) (hx₀ : x₀ ∈ d.base) (hxt : X.path.run t = realPt x₀)
    {s₁ : ℝ} (hs₁ : s₁ ∈ Ico 0 t) {σ : ℝ → ℝ} (hσ : Carried d X.path b s₁ t σ) :
    ∃ r ∈ Ioo t 1, ∃ τ, τ t = σ t ∧ Carried d X.path b t r τ := by
  have hG := hGC.toStageGood
  obtain ⟨m0, m1, m2, m3, m4, m5, m6⟩ := hm
  obtain ⟨ρ, r1, r2, r3⟩ := exists_wall m0 m2 m3 hF pa m6
  have hns := not_sameIn m2 m0 m3 hG.leaves pa pb ht01 hx₀ r1 r2 r3 hs₁ hσ
  have hct := hσ.mem t ⟨hs₁.2.le, le_rfl⟩
  have hab : a.pos (ρ x₀) = b.pos (σ t) := pt_inj (by rw [← (r3 x₀ hx₀).2, ← hxt, hct.2.2])
  obtain ⟨A, C, s', t', O, hO, haO, tA, tC, hfr, hrl, bA, bC, hat⟩ := hP (ρ x₀) (r3 x₀ hx₀).1 (σ t) hct.2.1 hab hns
  have hpic : Picture k θ h w X g d q A C t x₀ s' t' :=
    { pos := m0, read := m1, cont := m2, inj := m3, diff := m4, lift := m5, maps := hF, field := hfd,
      time := ht01, base := hx₀, at_ := hxt, wall := wall_push hx₀ r1 r2 r3 tA,
      incoming := in_push hs₁ hσ tC, pathA := tA.pb, pathC := tC.pb, fresh := hfr
      offset := by rw [← tC.fwd.1, hbo] }
  obtain ⟨D, hD, hDv⟩ := heightStep hk S θ q t x₀ s' t' h w X g d A C hG hpic hrl bA bC
  have hlam : 0 < lam k := N18_1Fin.lam_pos hk.1
  have hpos : 0 < d.s.opp.sign * D := by rw [hDv]; exact mul_pos hlam (by linarith)
  have hopp : d.s.opp.opp = d.s := by cases d.s <;> rfl
  have hwt : d.s.opp.sign * D / lam k - 2 = q := by rw [hDv]; field_simp; ring
  obtain ⟨r, hr, τ, hτ, hCr⟩ := mergeStepE hk S θ q t x₀ s' t' h w X g d A C hR hRd hG
    hGC.moves hpic (fun hmk => hGC.passive d.s d.base q m1 x₀ hx₀ hmk t ht01 hxt) hq hO (tA.pos ▸ haO) ⟨D, hD⟩
    fun V hV hc N hN => by
      have := hat _ D hD hpos V hV hc N hN
      rwa [hopp, hwt] at this
  subst hτ
  obtain ⟨r', hr', τ', hτ', hCb⟩ := out_push hr hCr tC.symm
  exact ⟨r', hr', τ', hτ', hCb⟩

end IGBlueprint.Lib.N63_3Fin
