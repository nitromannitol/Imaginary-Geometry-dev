import MoT.S11M2H
import MoT.S11M2YD

/-!
# 11.Y: the second access is a random variable, and the law of (field off the bump, access)
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S11M2

open Anc Sk11

theorem meas_bad (γ : ℝ) {A : Set (Fld offBump × ℝ)} (hA : MeasurableSet A) : MeasurableSet (Bad γ A) := by
  have h1 : Measurable fun h : HField => acc (qLenOn γ offTwo h) := meas_acc.comp (meas_len γ)
  have h2 : Measurable fun h : HField => (restrictField offBump h, acc (qLenOn γ offTwo h)) :=
    (Lib.N2_3R.measurable_restrictField offBump_le).prodMk h1
  exact (measurableSet_lt measurable_const h1).inter (h2 hA)

/-- **11.Y.** -/
theorem law_access' : ∀ {γ w : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {S : Ω → Stage} {G : Ω → HField} {σ : Test hWin} (hγ : γ ∈ Ioo 0 2) (hw : γ ^ 2 / 2 < w) (hS : SlitSample γ w P S G σ) {y : Ω → ℝ}
    (hy : ∀ᵐ ω ∂P, 0 < y ω ∧ bdry (slitMap (S ω)) (y ω) = 0),
    AEMeasurable y P ∧
    ∀ A : Set (Fld offBump × ℝ), MeasurableSet A →
      (∀ᵐ h ∂lawS γ w σ, ∀ᵐ u ∂(qLenOn γ offTwo h).restrict (Ioi 0), (restrictField offBump h, u) ∉ A) →
      ∀ᵐ ω ∂P, (restrictField offBump (fieldS γ w σ (S ω) (G ω)), y ω) ∉ A := by
  intro γ w Ω _ P S G σ hγ hw hS y hy
  have hSG : ∀ᵐ ω ∂P, ∃ y, SlitGeom (S ω) y := by
    have := MoT.S11S2.slit_geometry hγ hw
    rw [← hS.chord.2] at this
    exact ae_of_ae_map hS.chord.1 this
  have hL := MoT.S11S4.slit_len hγ hw hS
  have hH := (MoT.S11S1.prezip_law_aux hγ hw hS).2.2
  have hacc : ∀ᵐ ω ∂P, acc (qLenOn γ offTwo (fieldS γ w σ (S ω) (G ω))) = y ω := by
    filter_upwards [hSG, hL, equal_slit' hγ hw hS, hy] with ω ⟨y', hg⟩ hl hM hy
    have hb : bdry (slitMap (S ω)) (-1) = 0 := by
      obtain ⟨τ, -, -, h1, -, h2⟩ := hg.left
      rw [h2 (-1) mem_left, h1, hg.chord.1]
    refine acc_unique hy.1 (hM (-1) mem_left (y ω) hy.1.le (hb.trans hy.2.symm)) (hl.finH _ _) fun a b ha hab => ?_
    refine hl.diffH.2 _ (fun x hx => ?_) isOpen_Ioo (nonempty_Ioo.2 hab)
    rintro (rfl | rfl)
    · linarith [hx.1]
    · linarith [hx.1]
  refine ⟨((meas_acc.comp (meas_len γ)).comp_aemeasurable hH.1).congr hacc, fun A hA hN => ?_⟩
  have hN' : ∀ᵐ ω ∂P, ∀ᵐ u ∂(qLenOn γ offTwo (fieldS γ w σ (S ω) (G ω))).restrict (Ioi 0),
      (restrictField offBump (fieldS γ w σ (S ω) (G ω)), u) ∉ A := by
    rw [← hH.2] at hN
    exact ae_of_ae_map hH.1 hN
  have key := null_of_ae hH hS.mass hS.high (meas_bad γ hA) (by
    filter_upwards [hL, hN'] with ω hl hn using bad_null hγ.1 hl.ruleH hl.limH.1 hl.diffH hl.finH hn)
  filter_upwards [key, hacc, hy] with ω h1 h2 h3 h4
  exact h1 ⟨by rw [h2]; exact h3.1, by rw [h2]; exact h4⟩

end MoT.S11M2
