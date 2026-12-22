import IGBlueprint.Lib.ExtMillerWuLp
import IGBlueprint.Lib.N27_4FinOrder
import IGBlueprint.Lib.N27_3FinSamp

/-!
# Miller–Wu, intersection dimension: the two lines as functions of the field
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open InteractingSLE
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtMillerWu

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N5_2 IGBlueprint.Lib.N5_2Fin

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {k θ : ℝ} {b : Steps} {h : Ω → HField}

/-- **A flow line from the origin is the line of its field.** -/
theorem line_ae (hk : 0 < k) {η : Ω → ℝ≥0 → ℂ} {ζ : Ω → ℝ≥0∞} (hF : IsFlowLine k b.value b.changes 0 θ P h η ζ) :
    ∀ᵐ ω ∂P, completedTrace (η ω) (ζ ω) = b.line k 0 θ (h ω) := by
  obtain ⟨h', hT, -, hP⟩ := flow_path hk hF (A := fun ω => completedTrace (η ω) (ζ ω)) (Eventually.of_forall fun _ => rfl)
  filter_upwards [N6_3Fin.ae_graph hk (word_ordered b k 0 θ) hP] with ω h1
  show _ = (graphPath k (b.word k 0 θ) (pullAdd hWin (fun z => z + ((0 : ℝ) : ℂ)) (fun _ => θ * chi k) (h ω))).map
    (translate (0 : ℝ))
  have h3 : pullAdd hWin (fun z => z + ((0 : ℝ) : ℂ)) (fun _ => θ * chi k) (h ω) = h' ω := N27_4Fin.translate_eq (hT ω)
  rw [h3, h1, N6_3Fin.map_translate_back]

/-- The law of the field. -/
theorem map_field (hk : flowing k) (hb : b.valid) (hh : IsGFFWithBoundaryData P h b.value b.changes) : P.map h = b.law := by
  obtain ⟨η, ζ, hF⟩ := N7_1L.exists_isFlowLine_pos hk.1 hb (x := 0) (θ := 0) hh
  obtain ⟨h', hT, -, hP⟩ := flow_path hk.1 hF (A := fun ω => completedTrace (η ω) (ζ ω)) (Eventually.of_forall fun _ => rfl)
  have e : h' = h := funext fun ω => DFunLike.ext _ _ fun φ => by
    have := hT ω φ φ (fun z => by simp)
    simpa using this
  rw [← N42_1Fin.field_word hk.1 hb, ← N37_3.paired_snd hk.1 (word_ordered b k 0 0), ← hP.2,
    AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hP.1, ← e]
  rfl

/-- The heights of the two words differ by the angle. -/
theorem cum_angle (hk : 0 < k) (hb : b.valid) {θ₁ θ₂ ρ : ℝ} (hθ : (θ₂ - θ₁) * QuantumZipper.chiC k = lam k * (ρ + 2)) (s : Side) {r : ℝ}
    (hr : 0 ≤ r) : (b.word k 0 θ₁).cum s r = (YuWays.tildeWord (b.word k 0 θ₂) ρ).cum s r := by
  have h1 := cum_out hk hb 0 θ₁ s hr
  have h2 := cum_out hk hb 0 θ₂ s hr
  have hl : 0 < lam k := Sec4.sleLambda_pos hk
  have hc : chi k = QuantumZipper.chiC k := rfl
  rw [hc] at h1 h2
  rw [ExtYu.cum_tilde _ _ _ hr, show s.select (ρ + 2) (-ρ - 2) = -s.sign * (ρ + 2) by
    cases s <;> simp [Side.sign, Side.select] <;> ring]
  refine mul_left_cancel₀ hl.ne' ?_
  cases s
  · simp only [Side.sign] at h1 h2 ⊢
    linear_combination -h1 + h2 + hθ
  · simp only [Side.sign] at h1 h2 ⊢
    linear_combination h1 - h2 - hθ

/-- The two angles determine a legal pair with the weight `ρ`. -/
structure Leg (k : ℝ) (b : Steps) (θ₁ θ₂ ρ : ℝ) : Prop where
  fl : flowing k
  val : b.valid
  lo : -2 < ρ
  hi : ρ < k / 2 - 2
  ang : (θ₂ - θ₁) * QuantumZipper.chiC k = lam k * (ρ + 2)
  l1 : (b.word k 0 θ₁).legal
  l2 : (b.word k 0 θ₂).legal

variable {θ₁ θ₂ ρ : ℝ}

theorem Leg.tilde (h : Leg k b θ₁ θ₂ ρ) : (YuWays.tildeWord (b.word k 0 θ₂) ρ).legal :=
  ⟨ExtYu.ordered_tilde h.l2.1 ρ, fun s r hr => by rw [← cum_angle h.fl.1 h.val h.ang s hr]; exact h.l1.2 s r hr⟩

theorem meas_line (hk : flowing k) (b : Steps) (θ : ℝ) : Measurable (b.line k 0 θ) := N27_3Fin.measurable_line hk b 0 θ

/-- **The upper bound for almost every field.** -/
theorem Leg.up (L : Leg k b θ₁ θ₂ ρ) : ∀ᵐ g ∂b.law, dimH ((b.line k 0 θ₂ g).finiteTrace ∩ (b.line k 0 θ₁ g).finiteTrace ∩
    QuantumZipper.H) ≤ ENNReal.ofReal (dI k ρ) := by
  have hp := N42_1Fin.prob_law L.fl L.val
  have hg := N27_4Fin.gff_law L.val
  obtain ⟨η₁, ζ₁, h₁⟩ := N7_1L.exists_isFlowLine_pos L.fl.1 L.val (x := 0) (θ := θ₁) hg
  obtain ⟨η₂, ζ₂, h₂⟩ := N7_1L.exists_isFlowLine_pos L.fl.1 L.val (x := 0) (θ := θ₂) hg
  have e₁ := line_ae L.fl.1 h₁
  have e₂ := line_ae L.fl.1 h₂
  filter_upwards [e₁, e₂, upper_legal L.fl.1 L.fl.2 L.val L.lo L.hi L.ang L.l2 L.tilde (fun _ _ _ => rfl)
    (fun s r hr => cum_angle L.fl.1 L.val L.ang s hr) hg h₁ h₂ ((meas_line L.fl b θ₂).aemeasurable.congr (e₂.mono fun _ h => h.symm))
    ((meas_line L.fl b θ₁).aemeasurable.congr (e₁.mono fun _ h => h.symm))] with g a₁ a₂ a₃
  rw [a₁, a₂] at a₃
  exact a₃

/-- **The lower bound with positive probability.** -/
theorem Leg.low (L : Leg k b θ₁ θ₂ ρ) {a' : ℝ} (ha : a' < dI k ρ) : ¬ ∀ᵐ g ∂b.law, dimH ((b.line k 0 θ₂ g).finiteTrace ∩
    (b.line k 0 θ₁ g).finiteTrace ∩ QuantumZipper.H) ≤ ENNReal.ofReal a' := by
  have hp := N42_1Fin.prob_law L.fl L.val
  have hg := N27_4Fin.gff_law L.val
  obtain ⟨η₁, ζ₁, h₁⟩ := N7_1L.exists_isFlowLine_pos L.fl.1 L.val (x := 0) (θ := θ₁) hg
  obtain ⟨η₂, ζ₂, h₂⟩ := N7_1L.exists_isFlowLine_pos L.fl.1 L.val (x := 0) (θ := θ₂) hg
  have e₁ := line_ae L.fl.1 h₁
  have e₂ := line_ae L.fl.1 h₂
  intro hcon
  refine low_legal L.fl.1 L.fl.2 L.val L.lo L.hi L.ang L.l2 L.tilde (fun _ _ _ => rfl)
    (fun s r hr => cum_angle L.fl.1 L.val L.ang s hr) hg h₁ h₂ ((meas_line L.fl b θ₂).aemeasurable.congr (e₂.mono fun _ h => h.symm))
    ((meas_line L.fl b θ₁).aemeasurable.congr (e₁.mono fun _ h => h.symm)) ha ?_
  filter_upwards [e₁, e₂, hcon] with g a₁ a₂ a₃
  rw [a₁, a₂]
  exact a₃

end IGBlueprint.Lib.ExtMillerWu
