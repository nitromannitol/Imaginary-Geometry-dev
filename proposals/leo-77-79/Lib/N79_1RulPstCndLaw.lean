import IGBlueprint.Lib.N79_1RulPstCndRed

/-!
# `CondStep`: the conditional law at one stop, for one held line

`Sit.law_at` has the three clauses of `StopLaw`: the driving value, the characters and the projection identity.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1RulPst.Sit

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1Rul LQGMetric N79_1RulPst
open IGBlueprint.Lib.N29_8Fin (bR)
open IGBlueprint.Lib.N44_2Fin (Fm data_congr)
open LQGMetric.MarkovZB (zsSub)
open InteractingSLE.LocalSets (lapTest)
open InteractingSLE.Coupling (projFactor)
open IGBlueprint.Lib.N79_1RulWst (runTo)
open IGBlueprint.Lib.N79_1RulMov

variable {p : PairParameters} {I : AnnularCut} {second : Bool} {A : Curve} {D : Chamber} {a : ℂ → ℝ} {w : Word} {Lv : Set Curve}
  {E : ℕ → Set (Curve × Curve)} {M : ℕ → Fld I.window → Fld I.window} {W : Curve → ℝ} {κ : Measure (Fld I.window)} {S : Fld I.window → Curve}

/-- **The conditional law at one stop, for one held line.** -/
theorem law_at (T : Sit p I second A D a w Lv E M W κ S) (hq : 0 < p.q) (hw : w.ordered) (hLv : MeasurableSet Lv) {L : Fld I.window → Curve}
    (hL : Measurable L) (hLe : L =ᵐ[κ] S) {X : Fld I.window → HalfPath} {τ : Fld I.window → ℝ≥0} (hX : ∀ h, (X h).valid ∧ Function.Injective (X h).η)
    (hτ : ∀ᵐ h ∂κ, L h ∈ Lv → onward D (L h) = (runTo (X h) (τ h)).map D.chart) :
    ∃ U : Fld I.window → ℝ, Measurable[readSigma κ L] U ∧
      (∀ᵐ h ∂κ, L h ∈ Lv → U h ∈ Icc ((X h).edge .left (τ h)) ((X h).edge .right (τ h)) ∧ ∀ d : ℝ≥0 → ℝ, (X h).driven d → U h = d (τ h)) ∧
      (∀ φ : HTest, ∀ᵐ h ∂κ, L h ∈ Lv → (X h).survives φ (τ h) →
        condExp (readSigma κ L) κ (fun h => cis (readDisk p I second D a h φ)) h =
          charGaussian (Fm (X h) p.q w (bR p.q w) (τ h) (U h) φ) (greenCov ((X h).exterior (τ h)) φ φ)) ∧
      ∀ (V : Window) (_ : (V : Set ℂ) ⊆ H) (g : zsSub (V : Set ℂ)) (Ξ : HTest) (S' : Set (Fld I.window)), MeasurableSet[readSigma κ L] S' →
        (∀ h ∈ S', L h ∈ Lv ∧ (V : Set ℂ) ⊆ (X h).exterior (τ h)) →
        ∫ h in S', cis (readDisk p I second D a h (lapTest V g + Ξ)) ∂κ = projFactor V g Ξ * ∫ h in S', cis (readDisk p I second D a h Ξ) ∂κ := by
  have hAt : ∀ᵐ h ∂κ, L h ∈ Lv → At D (L h) (X h) (τ h) := hτ.mono fun h h1 h2 => ⟨(hX h).1, (hX h).2, h1 h2⟩
  obtain ⟨G, Y, g, hG⟩ := T.exists_good hL hLe hLv (hAt.mono fun h h1 h2 => ⟨_, _, h1 h2⟩)
  obtain ⟨V₀, v1, v2⟩ := T.drive g hL hLe hq hw
  refine ⟨fun h => V₀ (L h), N21_3.measurable_readSigma κ v1 (v1.comp hL) fun _ => rfl, ?_, fun φ => ?_, fun V hV z Ξ S' hS' hS => ?_⟩
  · filter_upwards [hAt, hG, v2, hLe, T.val] with h b1 b2 b3 b4 b5 b6
    have h1 := b1 b6
    show V₀ (L h) ∈ _ ∧ ∀ d : ℝ≥0 → ℝ, _ → V₀ (L h) = _
    rw [b3 (b2 b6), b4]
    rw [b4] at b6 h1
    obtain ⟨-, -, c1, c2, -⟩ := b5 b6 _ _ h1
    exact ⟨c1, c2⟩
  · filter_upwards [hAt, hG, v2, T.char g hL hLe φ] with h b1 b2 b3 b4 b5 b6
    have h1 := g.same _ (b2 b5) _ _ (b1 b5)
    have h2 := (data_congr h1).1
    have h3 : tsupport (φ : ℂ → ℝ) ⊆ (X h).exterior (τ h) := b6
    rw [b4 (b2 b5) (by rw [h2]; exact h3), h2, b3 (b2 b5)]
    unfold Fm; rw [N48_3Fin.force_congr h1]
  · obtain ⟨-, _, ⟨v, hv, rfl⟩, hu⟩ := N42_1Fin.mem_readSigma.1 hS'
    have hsu : S' =ᵐ[κ] L ⁻¹' v := by filter_upwards [hu] with x hx; exact propext hx
    rw [setIntegral_congr_set hsu, setIntegral_congr_set hsu]
    refine T.proj hL hLe hv hV ?_ z Ξ
    filter_upwards [hAt, hu] with h b1 b2 b3
    obtain ⟨c1, c2⟩ := hS h (b2.2 b3)
    exact ⟨c1, _, _, b1 c1, c2⟩

end IGBlueprint.Lib.N79_1RulPst.Sit
