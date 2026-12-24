import IGBlueprint.Lib.N62_8Fin

/-!
# Node 79.1, a contact with line 1: the deterministic part of node 62.8

`PairGood`: the conclusion of `PairStepE` for two passages and a field on a window. `carried_on`: a good sample of the half-plane stage which meets the
image of `a` and has come there along the image of `b` goes on along `b`. The proof is that of `N62_8Fin.n62_8_of_stepsE`; the stage and the rays
may come from different fields. The wall and the incoming arc are given by their times.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N79_1Dlm

open IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N62_8Fin

/-- What is used about two passages of one field at their contacts in the window. -/
def PairGood (k : ℝ) (T : GraphTest) {U : Window} (h : Fld U) (a b : Passage) : Prop :=
  IsPath a ∧ IsPath b ∧ ∀ s ∈ a.I, ∀ t ∈ b.I, a.pos s = b.pos t → a.pos s ∈ points U → ¬ a.sameIn b s t →
    ∃ (A C : Passage) (s' t' : ℝ) (O : Window), O ≤ U ∧ a.pos s ∈ points O ∧
      Twin a A s s' ∧ Twin b C t t' ∧ A.freshAt C s' t' ∧ A.rule C k s' t' ∧
      Banked k h A s' ∧ (∀ᶠ r in 𝓝 t', Banked k h C r) ∧ LandBankE k T (restrictField O h) A C s' t'

/-- **The stage goes on along `b`.** `ρ x` is the time of the wall `a` at the real point `x`, `σ` the time of `b` on the incoming arc. -/
theorem carried_on {k : ℝ} (hk : flowing k) {S : Set Sample} (hR : Rigid k S) (hRd : ∀ p ∈ S, Reads k p.1 p.2.2)
    {U : Window} {h : Fld U} {θ : ℝ} {a b : Passage} (hP : PairGood k (testOf S) h a b)
    (hoff : b.offset = -(θ * chi k)) {w : Word} {X : Stage} {g : HField} (hGC : StageGoodD k S w X g)
    {d : Receiver} {q : ℝ} (hq : -2 < q) (m0 : 0 < d.radius) (m1 : OpenReading w d.s d.base q)
    (m2 : ContinuousOn d.F d.rim) (m3 : InjOn d.F d.rim) (m4 : DifferentiableOn ℂ (localCoord d.F) (points d.cap))
    (m5 : Lift (points d.cap) (localCoord d.F) d.arg) (hmaps : MapsTo d.F d.rim (onSphere U))
    (hfield : restrictField d.cap g =
      coordField d.cap (localCoord d.F) d.arg (chi k) (shift h (θ * chi k)))
    {ρ : ℝ → ℝ} (r1 : ContinuousOn ρ d.base) (r2 : StrictMonoOn (fun x => d.s.sign * ρ x) d.base)
    (r3 : ∀ x ∈ d.base, ρ x ∈ a.I ∧ d.F (realPt x) = pt (a.pos (ρ x)))
    {t x₀ : ℝ} (ht01 : t ∈ Ioo (0 : ℝ) 1) (hx₀ : x₀ ∈ d.base) (hx₀' : realPt x₀ = X.path.run t)
    {s₁ : ℝ} (hs₁ : s₁ ∈ Ico 0 t) {σ : ℝ → ℝ} (hσ : Carried d X.path b s₁ t σ) :
    ∃ r ∈ Ioo t 1, ∃ τ : ℝ → ℝ, τ t = σ t ∧ Carried d X.path b t r τ := by
  have hG := hGC.toStageGood
  obtain ⟨pa, pb, hP⟩ := hP
  have hns := not_sameIn m2 m0 m3 hG.leaves pa pb ht01 hx₀ r1 r2 r3 hs₁ hσ
  obtain ⟨hrt, hu, hut⟩ := hσ.mem t (right_mem_Icc.2 hs₁.2.le)
  have hab : a.pos (ρ x₀) = b.pos (σ t) := pt_inj (by rw [← (r3 x₀ hx₀).2, hx₀', hut])
  have hin : a.pos (ρ x₀) ∈ points U := by
    obtain ⟨z, hz, e⟩ := hmaps hrt
    rw [hab, ← pt_inj (e.trans hut)]
    exact hz
  obtain ⟨A, C, s', t', O, hO, haO, tA, tC, hfr, hrl, bA, bC, hat⟩ :=
    hP (ρ x₀) (r3 x₀ hx₀).1 (σ t) hu hab hin hns
  have hpic : Picture k θ h w X g d q A C t x₀ s' t' :=
    { pos := m0, read := m1, cont := m2, inj := m3, diff := m4, lift := m5, maps := hmaps, field := hfield,
      time := ht01, base := hx₀, at_ := hx₀'.symm, wall := wall_push hx₀ r1 r2 r3 tA,
      incoming := in_push hs₁ hσ tC, pathA := tA.pb, pathC := tC.pb, fresh := hfr
      offset := by rw [← tC.fwd.1, hoff] }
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
  obtain ⟨r', hr', τ', hτ', hCb⟩ := out_push hr hCr tC.symm
  exact ⟨r', hr', τ', hτ', hCb⟩

/-- The stage does not meet a real interval with the weight `q ≥ avoid k`. -/
theorem weight_low {k : ℝ} {S : Set Sample} {w : Word} {X : Stage} {g : HField} (hGC : StageGoodD k S w X g) {s : Side} {J : Set ℝ} {q : ℝ}
    (h : OpenReading w s J q) {t x₀ : ℝ} (ht01 : t ∈ Ioo (0 : ℝ) 1) (hx₀ : x₀ ∈ J) (hx₀' : realPt x₀ = X.path.run t) : q < avoid k :=
  lt_of_not_ge fun hle => hGC.toStageGood.misses s J q h hle t ht01 ⟨x₀, hx₀, hx₀'⟩

end IGBlueprint.Lib.N79_1Dlm
