import MoT.S11S4A
import MoT.S04L6

/-!
# 11.S4, part B: finite length through a logarithmic insertion below `Q`

`root_fin`: `h` free on `ℍ` with any constant, `m` a function with the logarithm `-θ log|z-a|`, `θ < Q`, at the real point `a`: the length of `h + m`
near `a` is finite. By a translation and a change of the constant this is 4.L6 for the model `G - θ log|z|`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S11S4

open MoT.Anc MoT.Sk03

variable {γ : ℝ}

theorem zero_nmem {J : Set ℝ} (h0 : (0 : ℝ) ∉ J) {z : ℂ} (hz : z ∈ points hWin ∪ onLine J) : z ≠ 0 := by
  rintro rfl
  rcases hz with h | ⟨t, ht, h⟩
  · exact lt_irrefl _ (S03F1.mem_half.1 h)
  · exact h0 (by rwa [← Complex.ofReal_eq_zero.1 h])

/-- `c log|z + b|` is continuous on `ℍ` and at the points of an edge without `-b`. -/
theorem cont_log (c b : ℝ) {J : Set ℝ} (hb : -b ∉ J) : ContinuousOn (fun z : ℂ => c * Real.log ‖z + b‖) (points hWin ∪ onLine J) := by
  refine continuousOn_const.mul (ContinuousOn.log (by fun_prop) fun z hz => norm_ne_zero_iff.2 fun h => ?_)
  have hz' : z = ((-b : ℝ) : ℂ) := by rw [Complex.ofReal_neg]; exact eq_neg_of_add_eq_zero_left h
  subst hz'
  rcases hz with h1 | ⟨t, ht, h1⟩
  · have := S03F1.mem_half.1 h1
    rw [Complex.ofReal_im] at this
    exact lt_irrefl _ this
  · exact hb (by rwa [← Complex.ofReal_injective h1])

/-- The two banks and the point `0`. -/
theorem bank_fin {h : HField} (H : Good γ {0}ᶜ h) {R : ℝ} (hb : ∀ s, bankLen γ h s (Ioc 0 R) < ⊤) :
    edgeLen γ {0}ᶜ h (Icc (-R) R) < ⊤ := by
  have e : edgeLen γ {0}ᶜ h = qLen γ h := edgeLen_half _ _ _
  have h0 : edgeLen γ {0}ᶜ h {0} = 0 := H.supp.1 0
  have h1 : ∀ s : Side, edgeLen γ {0}ᶜ h {x | s.sign * x ∈ Ioc 0 R} < ⊤ := fun s => by
    have h2 := hb s
    have hm : Measurable fun x : ℝ => s.sign * x := measurable_const_mul _
    unfold bankLen at h2
    rwa [Measure.restrict_apply measurableSet_Ioc, inter_eq_left.2 (Ioc_subset_Ioi_self), Measure.map_apply hm measurableSet_Ioc, ← e] at h2
  have hsub : Icc (-R) R ⊆ {0} ∪ ({x | Side.left.sign * x ∈ Ioc 0 R} ∪ {x | Side.right.sign * x ∈ Ioc 0 R}) := fun x hx => by
    simp only [Side.sign, mem_union, mem_singleton_iff, mem_ofPred_eq, mem_Ioc]
    rcases lt_trichotomy x 0 with h | h | h
    · exact Or.inr (Or.inl ⟨by linarith, by linarith [hx.1]⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inr ⟨by linarith, by linarith [hx.2]⟩)
  refine (measure_mono hsub).trans_lt ((measure_union_le _ _).trans_lt (ENNReal.add_lt_top.2 ⟨by rw [h0]; exact ENNReal.zero_lt_top, ?_⟩))
  exact (measure_union_le _ _).trans_lt (ENNReal.add_lt_top.2 ⟨h1 _, h1 _⟩)

/-- A field pinned on the unit semicircle is free. -/
theorem free_semi {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {G : Ω → HField}
    (hG : S03F1.IsGauss hWin (S03F1.pinKer S03F1.kerH S03F1.semi) P G) : S03F1.IsFree hWin S03F1.kerH P G :=
  hG.free (S03F1.ker_kerH _) (S03F1.good_of_pin .half S03F1.semi_pin.1)

/-- A field pinned at a test is free. -/
theorem free_smooth {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {G : Ω → HField} {σ : Test hWin}
    (hG : S03F1.IsGauss hWin (S03F1.pinT S03F1.kerH σ) P G) : S03F1.IsFree hWin S03F1.kerH P G := by
  refine ⟨hG.prob, hG.meas, fun φ hφ => ?_⟩
  have e := S03F1.pair_pin (S03F1.ker_kerH hWin) φ (S03F1.pair S03F1.kerH σ σ) (S03F1.integrable_potT (S03F1.ker_kerH hWin) φ σ)
  rw [hφ] at e
  have e' : S03F1.pair (S03F1.pinT S03F1.kerH σ) φ φ = S03F1.pair S03F1.kerH φ φ := by
    refine Eq.trans e ?_; ring
  rw [hG.char φ, e']

theorem meas_add (g : HField) : Measurable fun h : HField => h + g :=
  Lib.N2_3R.measurable_fld_iff.2 fun φ => (S03F1.measurable_eval φ).add_const _

/-- The identity of the fields: in the translated chart `h + m` is the model field plus a continuous function. -/
theorem move_field (h : HField) (a c θ : ℝ) {m v : ℂ → ℝ} (hm : ContinuousOn m (points hWin))
    (hmv : ∀ z ∈ points hWin, m (z + a) = -θ * Real.log ‖z‖ + v z) (hv : ContinuousOn v (points hWin)) :
    chg γ hWin (fun z : ℂ => z + a) (h + regular hWin m) =
      shift (S03F1.comp hWin (fun z : ℂ => z + a) h) (-c) + regular hWin (fun z => -θ * Real.log ‖z‖) + regular hWin fun z => c + v z := by
  have hl : ContinuousOn (fun z : ℂ => -θ * Real.log ‖z‖) (points hWin) := by
    simpa using (cont_log (-θ) 0 (J := {0}ᶜ) (by simp)).mono subset_union_left
  have hcc : ∀ c : ℝ, LocallyIntegrableOn (fun _ : ℂ => c) (points hWin) := fun c => lint continuousOn_const
  have e0 : chg γ hWin (fun z : ℂ => z + a) h = S03F1.comp hWin (fun z : ℂ => z + a) h := by
    unfold chg S03F1.comp
    congr 1
    funext z
    simp [corr]
  have e1 : regular hWin (fun _ => -c) + regular hWin (fun _ => c) = 0 := by
    rw [← S03S2.reg_add (hcc _) (hcc _), ← Lib.N25_2.regular_zero]
    congr 1; funext z; ring
  rw [S03S2.chg_add γ (conf_add a) h hm, e0, S03S2.reg_congr hmv, S03S2.reg_add (lint hl) (lint hv), S03S2.reg_add (hcc c) (lint hv)]
  unfold shift
  rw [show ∀ A B C D E : HField, A + B + C + (D + E) = A + (B + D) + (C + E) by intros; abel, e1, add_zero]

/-- **Finite length through an insertion below `Q`.** -/
theorem root_fin (hγ : γ ∈ Ioo 0 2) {θ : ℝ} (hθ : θ < Q γ) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → HField}
    (hh : S03F1.IsFree hWin S03F1.kerH P h) (a : ℝ) {J : Set ℝ} (hJ : IsOpen J) (ha : a ∉ J) {m v : ℂ → ℝ}
    (hm : ContinuousOn m (points hWin ∪ onLine J)) (hmv : ∀ z ∈ points hWin, m (z + a) = -θ * Real.log ‖z‖ + v z)
    (hv : ContinuousOn v (points hWin ∪ onLine {x | x + a ∈ J})) {R M : ℝ} (hM : ∀ x : ℝ, |x| ≤ R → v x ≤ M) :
    ∀ᵐ ω ∂P, edgeLen γ J (h ω + regular hWin m) (Icc (a - R) (a + R)) < ⊤ := by
  have hT : S03F1.IsFree hWin S03F1.kerH P fun ω => S03F1.comp hWin (fun z : ℂ => z + a) (h ω) := by
    have := S03F1.free_half_half (a := 1) (b := a) (c := 0) (d := 1) (by norm_num) hh
    simpa using this
  obtain ⟨X, -, hX⟩ := (S03F1.free_pin .half S03F1.semi_pin.1 hT).2
  have hlaw : P.map (fun ω => shift (S03F1.comp hWin (fun z : ℂ => z + a) (h ω)) (-X ω) + regular hWin fun z => -θ * Real.log ‖z‖) = modelH θ := by
    unfold modelH
    rw [← hX.map_eq, AEMeasurable.map_map_of_aemeasurable (meas_add _).aemeasurable hX.meas]
    rfl
  have hfin := (MoT.S04L6.insertion hγ hθ).2.2.2.1
  rw [← hlaw] at hfin
  have hl : ContinuousOn (fun z : ℂ => -θ * Real.log ‖z‖) (points hWin ∪ onLine {0}ᶜ) := by
    simpa using cont_log (-θ) 0 (J := {0}ᶜ) (by simp)
  set I : Set ℝ := {x | x + a ∈ J} with hI
  have hIo : IsOpen I := hJ.preimage (continuous_id.add continuous_const)
  have hI0 : I ⊆ {0}ᶜ := fun x hx h0 => ha (by have h1 : x + a ∈ J := hx; rwa [mem_singleton_iff.1 h0, zero_add] at h1)
  filter_upwards [good_free hγ hh, good_free hγ (free_semi hX), ae_of_ae_map ((meas_add _).comp_aemeasurable hX.meas) hfin] with ω H1 H2 H3
  have HK := (((H2.sub hγ isOpen_compl_singleton (subset_univ ({0}ᶜ : Set ℝ))).1).add hγ hl).1
  have F1 := bank_fin HK (R := R) fun s => (H3 R).2 s
  have HH := (((H1.sub hγ hJ (subset_univ J)).1).add hγ hm).1
  obtain ⟨HI, e1⟩ := HK.sub hγ hIo hI0
  have hB : MeasurableSet (Icc (-R) R ∩ I) := measurableSet_Icc.inter hIo.measurableSet
  have F2 := HI.add_fin hγ (u := fun z => X ω + v z) (continuousOn_const.add hv) hB (M := X ω + M)
    (fun x hx => by have := hM x (abs_le.2 hx.1); linarith) (by
      rw [e1 _ inter_subset_right hB]
      exact (measure_mono inter_subset_left).trans_lt F1)
  rw [← move_field (γ := γ) (h ω) a (X ω) θ (hm.mono subset_union_left) hmv (hv.mono subset_union_left),
    (HH.move hγ a hIo fun x hx => hx).2 _ inter_subset_right hB] at F2
  have hsub : Icc (a - R) (a + R) ⊆ (fun x => x + a) '' (Icc (-R) R ∩ I) ∪ Jᶜ := fun x hx => by
    by_cases hxJ : x ∈ J
    · refine Or.inl ⟨x - a, ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, ?_⟩, by simp⟩
      show x - a + a ∈ J
      rwa [sub_add_cancel]
    · exact Or.inr hxJ
  refine (measure_mono hsub).trans_lt ((measure_union_le _ _).trans_lt ?_)
  rw [HH.good.lim.1, add_zero]
  exact F2

end MoT.S11S4
