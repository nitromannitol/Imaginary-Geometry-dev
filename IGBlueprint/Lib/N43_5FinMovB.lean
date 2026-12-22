import IGBlueprint.Lib.N43_5FinMovA
import IGBlueprint.Lib.N43_3FinLaw
import IGBlueprint.Lib.N43_5FinPie

/-!
# Node 43.5: harmonic fields under the symmetries

`Mvh`: a symmetry `Mov` whose summand is given by a harmonic function `a`. A field which is harmonic on `A` becomes harmonic on `ρ(A)`, and
its values become `ε u(ρ w) + a w` (`move_rep`). `pieces_move`: Poisson words are carried over, given the rule for one chart.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N43_5Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N43_3Fin
open SupercriticalConformalCovariance (IsConformalBijection)

/-- A symmetry with a harmonic summand. -/
structure Mvh (E : HField → HField) (T : HTest → HTest) (c : HTest → ℝ) (ε : ℝ) (ρ : ℂ → ℂ) (a : ℂ → ℝ) : Prop extends Mov E T c ε ρ where
  harmA : Harmonic H a
  summand : ∀ φ : HTest, c φ = ∫ z, a z * φ z
  int : ∀ (g : ℂ → ℝ) (φ : HTest), ∫ z, g z * T φ z = ∫ z, g (ρ z) * φ z
  supp : ∀ V : Set ℂ, V ⊆ H → ∀ φ : HTest, tsupport (φ : ℂ → ℝ) ⊆ ρ '' V → tsupport (T φ : ℂ → ℝ) ⊆ V
  harm : ∀ V : Set ℂ, V ⊆ H → ∀ g : ℂ → ℝ, Harmonic V g → Harmonic (ρ '' V) (g ∘ ρ)

namespace Mvh

variable {E : HField → HField} {T : HTest → HTest} {c : HTest → ℝ} {ε : ℝ} {ρ : ℂ → ℂ} {a : ℂ → ℝ} (mv : Mvh E T c ε ρ a)
include mv

/-- **Harmonic fields are carried over**, with their values. -/
theorem move_rep {A : Set ℂ} (hA : IsOpen A) (hAH : A ⊆ H) {M : HField} (hM : HarmonicDist M A) :
    HarmonicDist (E M) (ρ '' A) ∧ ∀ w ∈ A, hvalue (E M) (ρ w) = ε * hvalue M w + a (ρ w) := by
  obtain ⟨g, h1, h2⟩ := hM
  have hO := mv.isOpen_image hA hAH
  have hOH := mv.image_sub hAH
  have h3 : Harmonic (ρ '' A) fun z => ε * g (ρ z) + a z :=
    (InteractingSLE.Impl.harmonicOnNhd_const_mul ε (mv.harm A hAH g h1)).add fun z hz => mv.harmA z (hOH hz)
  have hcA : ContinuousOn a H := fun w hw => (mv.harmA w hw).1.continuousAt.continuousWithinAt
  have h4 : Represents (E M) (ρ '' A) fun z => ε * g (ρ z) + a z := fun φ hφ => by
    rw [mv.val, mv.summand, h2 _ (mv.supp A hAH φ hφ), mv.int, ← integral_const_mul]
    have i1 : Integrable fun z => ε * (g (ρ z) * φ z) := by
      have hc : ContinuousOn (fun z => g (ρ z)) (ρ '' A) := fun z hz => (mv.harm A hAH g h1 z hz).1.continuousAt.continuousWithinAt
      have h5 : Continuous fun z => g (ρ z) * φ z := by
        rw [continuous_iff_continuousAt]
        intro z
        by_cases hz : z ∈ tsupport (φ : ℂ → ℝ)
        · exact ((hc.continuousAt (hO.mem_nhds (hφ hz)))).mul φ.continuous.continuousAt
        · have h6 : (fun z => g (ρ z) * φ z) =ᶠ[𝓝 z] fun _ => 0 := by
            filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hz] with y hy
            rw [image_eq_zero_of_notMem_tsupport hy, mul_zero]
          exact continuousAt_const.congr h6.symm
      exact (h5.integrable_of_hasCompactSupport φ.hasCompactSupport.mul_left).const_mul ε
    rw [← integral_add i1 (N25_2.integrable_mul_test hcA φ)]
    exact integral_congr_ae (Eventually.of_forall fun z => by show _ = (ε * g (ρ z) + a z) * φ z; ring)
  refine ⟨⟨_, h3, h4⟩, fun w hw => ?_⟩
  rw [N26_2.hvalue_eq (U := hWin) hO hOH h3 h4 ⟨w, hw, rfl⟩, N26_2.hvalue_eq (U := hWin) hA hAH h1 h2 hw, mv.back w (hAH hw)]

/-- The components of the image. -/
theorem comp_image {A V' : Set ℂ} (hAH : A ⊆ H) (h : IsComp (ρ '' A) V') : ∃ V, IsComp A V ∧ V' = ρ '' V := by
  obtain ⟨_, ⟨v, hv, rfl⟩, rfl⟩ := h
  refine ⟨connectedComponentIn A v, ⟨v, hv, rfl⟩, ?_⟩
  have hs := connectedComponentIn_subset A v
  have hs' := connectedComponentIn_subset (ρ '' A) (ρ v)
  have back : ∀ W ⊆ ρ '' A, ρ '' W ⊆ A := by
    rintro W hW _ ⟨w, hw, rfl⟩
    obtain ⟨u, hu, rfl⟩ := hW hw
    rw [mv.back u (hAH hu)]; exact hu
  refine Subset.antisymm (fun w hw => ?_) ?_
  · have h1 : ρ '' connectedComponentIn (ρ '' A) (ρ v) ⊆ connectedComponentIn A v :=
      (isPreconnected_connectedComponentIn.image _ (mv.cont.mono (hs'.trans (mv.image_sub hAH)))).subset_connectedComponentIn
        ⟨ρ v, mem_connectedComponentIn ⟨v, hv, rfl⟩, mv.back v (hAH hv)⟩ (back _ hs')
    exact ⟨ρ w, h1 ⟨w, hw, rfl⟩, mv.back w (mv.image_sub hAH (hs' hw))⟩
  · exact (isPreconnected_connectedComponentIn.image _ (mv.cont.mono (hs.trans hAH))).subset_connectedComponentIn
      ⟨v, mem_connectedComponentIn hv, rfl⟩ (image_mono hs)

end Mvh

/-- The word of a mean is the mean of the steps, in the half-plane. -/
theorem word_eq {A V : Set ℂ} {F : ℂ → ℂ} {α : ℂ → ℝ} {χ : ℝ} {M : HField} {b : Steps} (hA : IsOpen A) (hAH : A ⊆ H)
    (hM : HarmonicDist M A) (hV : V ⊆ A) (hF : IsConformalBijection F H V) (hα : Lift H F α) (hb : b.valid) :
    coordField hWin F α χ M = regular hWin b.mean ↔ ∀ w ∈ H, word F α χ M w = b.mean w := by
  have hbm := N25_6Fin.mean_spec hb
  constructor
  · intro he u hu
    have h1 : Represents (U := hWin) (regular hWin b.mean) H (word F α χ M) := fun φ _ => by
      rw [← he]; exact coord_apply hA hAH hM hV hF hα φ
    have h2 : Represents (U := hWin) (regular hWin b.mean) H b.mean := fun φ _ =>
      N25_2.regular_apply (N37_3Cy.locInt_harmH hbm.1) φ
    exact (N26_2.hvalue_eq (U := hWin) QuantumZipper.isOpen_H subset_rfl (word_harm hA hAH hM hV hF hα) h1 hu).symm.trans
      (N26_2.hvalue_eq (U := hWin) QuantumZipper.isOpen_H subset_rfl hbm.1 h2 hu)
  · intro he
    refine N25_2Pin.fld_ext fun φ => ?_
    rw [coord_apply hA hAH hM hV hF hα φ, N25_2.regular_apply (N37_3Cy.locInt_harmH hbm.1) φ]
    exact N7_1F.integral_congr_H he φ

/-- **Poisson words are carried over**, given the rule for one chart. -/
theorem Mvh.pieces_move {E : HField → HField} {T : HTest → HTest} {c : HTest → ℝ} {ε : ℝ} {ρ : ℂ → ℂ} {a : ℂ → ℝ} (mv : Mvh E T c ε ρ a)
    {k k' : ℝ} (rule : ∀ (V : Set ℂ) (f : SphereMap) (α : ℂ → ℝ) (b : Steps), V ⊆ H → IsOpen V → Extended f half (pt '' V) → Lift H (localCoord f) α →
      b.valid → ∃ (f' : SphereMap) (α' : ℂ → ℝ) (b' : Steps), Extended f' half (pt '' (ρ '' V)) ∧ Lift H (localCoord f') α' ∧ b'.valid ∧
        ∀ u u' : ℂ → ℝ, (∀ w ∈ V, u' (ρ w) = ε * u w + a (ρ w)) → (∀ w ∈ H, u (localCoord f w) - chi k * α w = b.mean w) →
          ∀ w ∈ H, u' (localCoord f' w) - chi k' * α' w = b'.mean w)
    {A : Set ℂ} (hA : IsOpen A) (hAH : A ⊆ H) {M : HField} (hM : poissonPieces k A M) : poissonPieces k' (ρ '' A) (E M) := by
  obtain ⟨h1, h2⟩ := hM
  obtain ⟨h3, h4⟩ := mv.move_rep hA hAH h1
  refine ⟨h3, fun V' hV' => ?_⟩
  obtain ⟨V, hV, rfl⟩ := mv.comp_image hAH hV'
  have hVA : V ⊆ A := SphereTopology.isComp_subset hV
  obtain ⟨f, α, b, e1, e2, e3, e4⟩ := h2 V hV
  have hVo : IsOpen V := by obtain ⟨v, -, rfl⟩ := hV; exact hA.connectedComponentIn
  obtain ⟨f', α', b', g1, g2, g3, g4⟩ := rule V f α b (hVA.trans hAH) hVo e1 e2 e3
  refine ⟨f', α', b', g1, g2, g3, ?_⟩
  refine (word_eq (mv.isOpen_image hA hAH) (mv.image_sub hAH) h3 (image_mono hVA) (conf_of_ext g1) g2 g3).2 ?_
  exact g4 (hvalue M) (hvalue (E M)) (fun w hw => h4 w (hVA hw)) ((word_eq hA hAH h1 hVA (conf_of_ext e1) e2 e3).1 e4)

end IGBlueprint.Lib.N43_5Fin
