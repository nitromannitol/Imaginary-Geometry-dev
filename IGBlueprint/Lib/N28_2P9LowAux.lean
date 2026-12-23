import IGBlueprint.Lib.N28_2P9LowLaw
import IGBlueprint.Lib.N5_3Fin
import IGBlueprint.Lib.N27_3K8Ref

/-!
# Node 28.2, piece P9c: the auxiliary third line

The chart behind the contact carries the field with the data `-λ - θ₂χ` and `λ - θ₁χ`. The first line has there the angle
`e.select θ₁ θ₂`. `aux_cond`: this line together with a line from the same root, at the height gap `λk/4` on the side `e`,
satisfies node 5.3. Hence (`low_pocket`) the field in the pocket on the side `e` of the first line is flat and independent
of this line. No line of the gate is used for this.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal
open IGBlueprint IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N28_2FinPer
open IGBlueprint.Lib.N27_4Fin IGBlueprint.Lib.N28_2P2 IGBlueprint.Lib.N5_2Fin
open InteractingSLE

namespace IGBlueprint.Lib.N28_2P9Low

/-- The angle of the auxiliary line. -/
def auxAng (k : ℝ) (e : Side) (θ₁ θ₂ : ℝ) : ℝ := e.select θ₁ θ₂ - e.sign * (lam k * (k / 4)) / chi k

/-- The word of the first line and the word of the auxiliary line. -/
def wordA (k : ℝ) (e : Side) (θ₁ θ₂ : ℝ) : Word := (commonSteps k θ₁ θ₂).word k 0 (e.select θ₁ θ₂)
def wordC (k : ℝ) (e : Side) (θ₁ θ₂ : ℝ) : Word := (commonSteps k θ₁ θ₂).word k 0 (auxAng k e θ₁ θ₂)

theorem gap_pi {k : ℝ} (hk : flowing k) : π * chi k = lam k * (2 - k / 2) := by
  have hs : 0 < Real.sqrt k := Real.sqrt_pos.2 hk.1
  have hss : Real.sqrt k * Real.sqrt k = k := Real.mul_self_sqrt hk.1.le
  rw [show lam k = π / Real.sqrt k from rfl, show chi k = 2 / Real.sqrt k - Real.sqrt k / 2 from rfl]
  field_simp
  linear_combination (-1 : ℝ) * hss

theorem aux_mul {k : ℝ} (hk : flowing k) (e : Side) (θ₁ θ₂ : ℝ) :
    auxAng k e θ₁ θ₂ * chi k = e.select θ₁ θ₂ * chi k - e.sign * (lam k * (k / 4)) := by
  have hχ : chi k ≠ 0 := (Sec4.chiC_pos hk.1 hk.2).ne'
  rw [auxAng, sub_mul, div_mul_cancel₀ _ hχ]

/-- The partial sums of the two words. -/
theorem low_words {k : ℝ} (hk : flowing k) (e : Side) (θ₁ θ₂ : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    (wordA k e θ₁ θ₂).cum e.opp r = 0 ∧ (wordA k e θ₁ θ₂).cum e r = (θ₂ - θ₁) * chi k / lam k ∧
      (wordC k e θ₁ θ₂).cum e.opp r = k / 4 ∧
      (wordC k e θ₁ θ₂).cum e r = (θ₂ - θ₁) * chi k / lam k - k / 4 := by
  have hl : lam k ≠ 0 := (N4_3.lam_pos hk.1).ne'
  obtain ⟨a1, a2⟩ := common_cum hk.1 θ₁ θ₂ (e.select θ₁ θ₂) hr
  obtain ⟨b1, b2⟩ := common_cum hk.1 θ₁ θ₂ (auxAng k e θ₁ θ₂) hr
  have ha := aux_mul hk e θ₁ θ₂
  refine ⟨mul_left_cancel₀ hl ?_, mul_left_cancel₀ hl ?_, mul_left_cancel₀ hl ?_, mul_left_cancel₀ hl ?_⟩
  · cases e
    · refine a2.trans ?_; show (θ₁ - θ₁) * _ = _; ring
    · refine a1.trans ?_; show (θ₂ - θ₂) * _ = _; ring
  · rw [mul_div_cancel₀ _ hl]
    cases e
    · exact a1
    · exact a2
  · cases e
    · refine b2.trans ?_
      rw [sub_mul, ha]; show θ₁ * _ - -1 * _ - _ = _; ring
    · refine b1.trans ?_
      rw [sub_mul, ha]; show _ - (θ₂ * _ - 1 * _) = _; ring
  · rw [mul_sub, mul_div_cancel₀ _ hl]
    cases e
    · refine b1.trans ?_
      rw [sub_mul, ha]; show _ - (θ₁ * _ - -1 * _) = _; ring
    · refine b2.trans ?_
      rw [sub_mul, ha]; show θ₂ * _ - 1 * _ - _ = _; ring

/-- Both words are legal, and the sums of the first are at least `avoid k`. -/
theorem low_legal {k : ℝ} (hk : flowing k) (e : Side) {θ₁ θ₂ : ℝ} (h1 : -(π * chi k) < (θ₂ - θ₁) * chi k) :
    (wordA k e θ₁ θ₂).legal ∧ (wordC k e θ₁ θ₂).legal ∧ ∀ s r, 0 ≤ r → avoid k ≤ (wordA k e θ₁ θ₂).cum s r := by
  have hl : 0 < lam k := N4_3.lam_pos hk.1
  have h2 : k / 2 - 2 < (θ₂ - θ₁) * chi k / lam k := by
    rw [lt_div_iff₀ hl]
    rw [gap_pi hk] at h1
    linarith
  have hk0 := hk.1
  have hk4 := hk.2
  have key : ∀ s r, 0 ≤ r → avoid k ≤ (wordA k e θ₁ θ₂).cum s r ∧ -2 < (wordC k e θ₁ θ₂).cum s r := fun s r hr => by
    obtain ⟨a1, a2, a3, a4⟩ := low_words hk e θ₁ θ₂ hr
    have hs : s = e ∨ s = e.opp := by cases s <;> cases e <;> simp [Side.opp]
    unfold avoid
    rcases hs with rfl | rfl
    · rw [a2, a4]; constructor <;> linarith
    · rw [a1, a3]; constructor <;> linarith
  refine ⟨⟨N5_2.word_ordered _ _ _ _, fun s r hr => ?_⟩, ⟨N5_2.word_ordered _ _ _ _, fun s r hr => (key s r hr).2⟩,
    fun s r hr => (key s r hr).1⟩
  have := (key s r hr).1
  unfold avoid at this
  linarith

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **Node 5.3 for the first line and the auxiliary line.** -/
theorem aux_cond {k : ℝ} (hk : flowing k) {e : Side} {θ₁ θ₂ : ℝ} (h1 : -(π * chi k) < (θ₂ - θ₁) * chi k)
    {G : Ω → HField} {A : Ω → Curve}
    (hA : PathOf k (wordA k e θ₁ θ₂) P (fun ω => shift (G ω) (e.select θ₁ θ₂ * chi k)) A) :
    ∃ B : Ω → Curve, Conditional P A (fun ω => (B ω, shift (G ω) (auxAng k e θ₁ θ₂ * chi k)))
      (ReadsSecond k e (wordC k e θ₁ θ₂) (k / 4 - 2)) := by
  have hl : 0 < lam k := N4_3.lam_pos hk.1
  obtain ⟨lA, lC, -⟩ := low_legal hk e h1
  have ha := aux_mul hk e θ₁ θ₂
  have hd : 0 < lam k * (k / 4) := mul_pos hl (by linarith [hk.1])
  have hdm : lam k * (k / 4) / lam k - 2 = k / 4 - 2 := by rw [mul_div_cancel_left₀ _ hl.ne']
  have hsh : ∀ ω, shift (G ω) (auxAng k e θ₁ θ₂ * chi k) =
      shift (shift (G ω) (e.select θ₁ θ₂ * chi k)) (-(e.sign * (lam k * (k / 4)))) := fun ω => by
    rw [N27_3K8.shift_shift, ha]; rfl
  -- the auxiliary line
  have hoff : N5_3Fin.Off k (-(e.sign * (lam k * (k / 4)))) (wordA k e θ₁ θ₂) (wordC k e θ₁ θ₂) := fun x hx => by
    have h2 := diffBy_angles hk.1 (common_valid k θ₁ θ₂) 0 (e.select θ₁ θ₂) (auxAng k e θ₁ θ₂) x hx
    show ((commonSteps k θ₁ θ₂).word k 0 (auxAng k e θ₁ θ₂)).heights k x =
      ((commonSteps k θ₁ θ₂).word k 0 (e.select θ₁ θ₂)).heights k x + _
    rw [h2, sub_mul, ha]; ring
  have hlaw : HasLawOn P (fun ω => shift (G ω) (auxAng k e θ₁ θ₂ * chi k)) ((wordC k e θ₁ θ₂).field k) := by
    have hs : Measurable fun u : HField => shift u (-(e.sign * (lam k * (k / 4)))) := N25_2.measurable_add_fld _
    have h2 : AEMeasurable (fun ω => shift (G ω) (e.select θ₁ θ₂ * chi k)) P := measurable_snd.comp_aemeasurable hA.1
    have h3 : P.map (fun ω => shift (G ω) (e.select θ₁ θ₂ * chi k)) = (wordA k e θ₁ θ₂).field k := by
      rw [← N37_3.paired_snd hk.1 lA.1, ← hA.2, AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hA.1]
      rfl
    have h4 : (fun ω => shift (G ω) (auxAng k e θ₁ θ₂ * chi k)) =
        (fun u : HField => shift u (-(e.sign * (lam k * (k / 4))))) ∘
          fun ω => shift (G ω) (e.select θ₁ θ₂ * chi k) := funext hsh
    refine ⟨by rw [h4]; exact hs.comp_aemeasurable h2, ?_⟩
    rw [h4, ← AEMeasurable.map_map_of_aemeasurable hs.aemeasurable h2, h3]
    exact N5_3Fin.field_shift hoff
  have hB := N14_1.pathOf_graphPath hk.1 lC.1 hlaw
  refine ⟨fun ω => graphPath k (wordC k e θ₁ θ₂) (shift (G ω) (auxAng k e θ₁ θ₂ * chi k)), ?_⟩
  rw [← hdm]
  cases e
  · -- the auxiliary line is on the left
    have e1 : (fun ω => shift (G ω) (Side.left.select θ₁ θ₂ * chi k)) = fun ω =>
        shift (shift (G ω) (auxAng k .left θ₁ θ₂ * chi k)) (-(lam k * (k / 4))) := funext fun ω => by
      rw [N27_3K8.shift_shift, ha]; congr 1; show _ = _ - -1 * _ + _; ring
    rw [e1] at hA
    refine (N5_3Fin.n5_3 P inferInstance k _ ⟨hk.1, hk.2.le⟩ hd _ _ lC lA (fun x hx => ?_)
      (fun h4 => absurd h4 hk.2.ne) _ _ A hB hA).2
    have h2 := hoff x (by rwa [union_comm] at hx)
    rw [h2]; show _ + -(-1 * _) = _ + _; ring
  · have e1 : (fun ω => shift (G ω) (auxAng k .right θ₁ θ₂ * chi k)) = fun ω =>
        shift (shift (G ω) (Side.right.select θ₁ θ₂ * chi k)) (-(lam k * (k / 4))) := funext fun ω => by
      rw [hsh]; congr 1; show -(1 * _) = _; ring
    have h5 := (N5_3Fin.n5_3 P inferInstance k _ ⟨hk.1, hk.2.le⟩ hd _ _ lA lC (fun x hx => by
      have h2 := hoff x hx
      rw [h2]; show _ = _ + -(1 * _) + _; ring)
      (fun h4 => absurd h4 hk.2.ne) _ A _ hA (by rw [← e1]; exact hB)).1
    convert h5 using 1
    funext ω
    exact Prod.ext rfl (congrFun e1 ω)

end IGBlueprint.Lib.N28_2P9Low
