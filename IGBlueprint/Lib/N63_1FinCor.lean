import IGBlueprint.Lib.N62_8Fin

/-!
# Node 63.1: one contact with the wall

`contact`: the deterministic part of 62.8 at one contact, with clocks instead of curves. A good stage which comes to the contact along a ray
goes on along this ray.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N63_1Fin

open IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N62_8Fin

variable {k : ℝ}

/-- What 62.8 uses of two rays of one field. -/
def PairOk (k : ℝ) (S : Set Sample) {U : Window} (h : Fld U) (a b : Passage) : Prop :=
  IsPath a ∧ IsPath b ∧ ∀ s ∈ a.I, ∀ t ∈ b.I, a.pos s = b.pos t → ¬ a.sameIn b s t →
    ∃ (A C : Passage) (s' t' : ℝ) (O : Window), O ≤ U ∧ a.pos s ∈ points O ∧
      Twin a A s s' ∧ Twin b C t t' ∧ A.freshAt C s' t' ∧ A.rule C k s' t' ∧
      Banked k h A s' ∧ (∀ᶠ r in 𝓝 t', Banked k h C r) ∧
      LandBankE k (testOf S) (restrictField O h) A C s' t'

theorem pair_ae (hk : flowing k) {S : Set Sample} (hS : Carrier k S) {Ω ι : Type} [MeasurableSpace Ω] [Countable ι] (B : Background) (P : Measure Ω)
    (z : ι → ℂ) (θ : ι → ℝ) (h : Ω → Fld B.U) (γ : Ω → ι → Ray) (hf : SameField B k P z θ h γ) :
    ∀ᵐ x ∂P, ∀ i j, PairOk k S (h x) (Passage.ray B.U (z i) (γ x i) k (θ i)) (Passage.ray B.U (z j) (γ x j) k (θ j)) :=
  pairStepE hk B P z θ h γ hf (testOf S) (testStep hk S hS)

/-- **One contact.** -/
theorem contact (hk : flowing k) {S : Set Sample} (hR : Rigid k S) (hRd : ∀ p ∈ S, Reads k p.1 p.2.2) {U : Window} {h : Fld U} {θ : ℝ}
    {a b : Passage} {w : Word} {X : Stage} {g : HField} (hGC : StageGoodD k S w X g) (hP : PairOk k S h a b) (hoff : b.offset = -θ * chi k)
    {d : Receiver} {q : ℝ} (hq : -2 < q) (hm : d.meets a w q) (ht : d.transports k θ h ⟨w, 0, g, X⟩) {t : ℝ} (ht01 : t ∈ Ioo (0 : ℝ) 1)
    (hxt : X.path.run t ∈ realPt '' d.base) {s : ℝ} (hs₁ : s ∈ Ico 0 t) {σ : ℝ → ℝ} (hσ : Carried d X.path b s t σ) :
    ∃ r ∈ Ioo t 1, ∃ τ, τ t = σ t ∧ Carried d X.path b t r τ := by
  have hG := hGC.toStageGood
  obtain ⟨m0, m1, m2, m3, m4, m5, m6⟩ := hm
  obtain ⟨x₀, hx₀, hx₀'⟩ := hxt
  obtain ⟨pa, pb, hP⟩ := hP
  obtain ⟨ρ, r1, r2, r3⟩ := exists_wall m0 m2 m3 ht.1 pa m6
  have hns := not_sameIn m2 m0 m3 hG.leaves pa pb ht01 hx₀ r1 r2 r3 hs₁ hσ
  obtain ⟨-, hu, hut⟩ := hσ.mem t ⟨hs₁.2.le, le_rfl⟩
  have hab : a.pos (ρ x₀) = b.pos (σ t) := pt_inj (by rw [← (r3 x₀ hx₀).2, hx₀', hut])
  obtain ⟨A, C, s', t', O, hO, haO, tA, tC, hfr, hrl, bA, bC, hat⟩ :=
    hP (ρ x₀) (r3 x₀ hx₀).1 (σ t) hu hab hns
  have hpic : Picture k θ h w X g d q A C t x₀ s' t' :=
    { pos := m0, read := m1, cont := m2, inj := m3, diff := m4, lift := m5, maps := ht.1, field := ht.2,
      time := ht01, base := hx₀, at_ := hx₀'.symm, wall := wall_push hx₀ r1 r2 r3 tA,
      incoming := in_push hs₁ hσ tC, pathA := tA.pb, pathC := tC.pb, fresh := hfr
      offset := by rw [← tC.fwd.1, hoff]; ring }
  obtain ⟨D, hD, hDv⟩ := heightStep hk S θ q t x₀ s' t' h w X g d A C hG hpic hrl bA bC
  have hlam : 0 < lam k := N18_1Fin.lam_pos hk.1
  have hpos : 0 < d.s.opp.sign * D := by rw [hDv]; exact mul_pos hlam (by linarith)
  have hopp : d.s.opp.opp = d.s := by cases d.s <;> rfl
  have hwt : d.s.opp.sign * D / lam k - 2 = q := by rw [hDv]; field_simp; ring
  obtain ⟨r, hr, τ, hτ, hCr⟩ := mergeStepE hk S θ q t x₀ s' t' h w X g d A C hR hRd hG
    hGC.moves hpic (fun hmk => hGC.passive d.s d.base q m1 x₀ hx₀ hmk t ht01 hx₀'.symm) hq hO (tA.pos ▸ haO) ⟨D, hD⟩
    fun V hV hc N hN => by
      have := hat _ D hD hpos V hV hc N hN
      rwa [hopp, hwt] at this
  subst hτ
  exact out_push hr hCr tC.symm

end IGBlueprint.Lib.N63_1Fin
