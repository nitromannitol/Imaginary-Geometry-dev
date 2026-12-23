import IGBlueprint.Lib.N65_1FinPar
import IGBlueprint.Lib.N65_1FinTst
import IGBlueprint.Lib.N65_1FinKoe
import IGBlueprint.Lib.N14_1LocalField
import IGBlueprint.Lib.N47_2FinSliLaw
import IGBlueprint.Lib.N27_4FinExists
import IGBlueprint.Lib.N27_1FinCap
import IGBlueprint.Lib.N21_2FieldSequence

/-!
# Node 65.1: the reference field

`flat σ w`: the word without its marks on the side `σ`. If the cumulative of `w` on the side `σ` is `0` before `ρ`, then the field of `w` agrees on
every window `Vw σ ρ n` with a field of `flat σ w`, up to an equivalent change of law (`ref_world`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Classical

namespace IGBlueprint.Lib.N65_1Fin

open IGBlueprint IGBlueprint.Lib InteractingSLE

/-- The word without its marks on the side `σ`. -/
def flat (σ : Side) (w : Word) : Word := σ.select ⟨[], w.right⟩ ⟨w.left, []⟩

/-- Two fields agree on `V`. -/
def Agr (V : Set ℂ) (h h' : HField) : Prop := restrictField (win (IGBlueprint.H ∩ V)) h = restrictField (win (IGBlueprint.H ∩ V)) h'

section Flat

variable {σ : Side} {w : Word}

theorem flat_side : (flat σ w).atSide σ = [] := by cases σ <;> rfl

theorem flat_opp : (flat σ w).atSide σ.opp = w.atSide σ.opp := by cases σ <;> rfl

theorem flat_cum_opp (r : ℝ) : (flat σ w).cum σ.opp r = w.cum σ.opp r := by
  rw [N14_1.cum_list', N14_1.cum_list', flat_opp]

theorem flat_ordered (hw : w.ordered) : (flat σ w).ordered := by
  cases σ
  · exact ⟨fun i => i.elim0, fun i => i.elim0, hw.2.2⟩
  · exact ⟨hw.1, hw.2.1, fun i => i.elim0, fun i => i.elim0⟩

theorem flat_flat (hw : w.ordered) (h : ∀ r, 0 ≤ r → -2 < w.cum σ.opp r) : Flat σ (flat σ w) := by
  refine ⟨⟨flat_ordered hw, fun s r hr => ?_⟩, flat_side⟩
  rcases N6_5Fin.side_or s σ with rfl | rfl
  · rw [empty_cum flat_side]; norm_num
  · rw [flat_cum_opp]; exact h r hr

/-- The heights agree before `ρ`. -/
theorem flat_heights {k ρ : ℝ} (hw : w.ordered) (h0 : ∀ r ∈ Ico 0 ρ, w.cum σ r = 0) {x : ℝ} (hx : σ.sign*x < ρ) :
    w.heights k x = (flat σ w).heights k x := by
  rw [N7_1H.heights_eq, N7_1H.heights_eq]
  cases σ
  · have hx : -1*x < ρ := hx
    by_cases h : x < 0
    · rw [ite_eq_left h, ite_eq_left h]
      obtain ⟨r, h1, h2⟩ := ((N14_1.eventually_cum_left hw h).and (Ioo_mem_nhdsLT (show (0:ℝ) < -x by linarith))).exists
      rw [← h1, h0 r ⟨h2.1.le, by linarith [h2.2]⟩]
      rfl
    · rw [ite_eq_right h, ite_eq_right h]; rfl
  · have hx : 1*x < ρ := hx
    by_cases h : x < 0
    · rw [ite_eq_left h, ite_eq_left h]; rfl
    · rw [ite_eq_right h, ite_eq_right h]
      have h1 := h0 x ⟨not_lt.1 h, by linarith⟩
      rw [N14_1.cum_list'] at h1
      have h2 : (w.right.map fun m => if m.1 ≤ x then m.2 else 0).sum = 0 := by
        refine Eq.trans (congrArg List.sum (List.map_congr_left fun m hm => ?_)) h1
        rw [abs_of_nonneg (N14_1.right_nonneg hw hm)]
      rw [h2]
      simp [flat, Side.select]

end Flat

/-- The windows as open sets. -/
theorem points_hv {V : Set ℂ} (hV : IsOpen V) : points (win (IGBlueprint.H ∩ V)) = IGBlueprint.H ∩ V :=
  N27_1Fin.points_win (N1_1.isOpen_H.inter hV)

theorem hv_le {V : Set ℂ} (hV : IsOpen V) : win (IGBlueprint.H ∩ V) ≤ hWin := by
  show points _ ⊆ points hWin
  rw [points_hv hV]; exact inter_subset_left

theorem agr_of_zero {V : Set ℂ} (hV : IsOpen V) {T : HField} (hT : ∀ φ : HTest, tsupport φ ⊆ V → T φ = 0) (h : HField) : Agr V h (h + T) := by
  refine N25_2Pin.fld_ext fun φ => ?_
  rw [N2_3R.restrictField_apply (hv_le hV), N2_3R.restrictField_apply (hv_le hV)]
  have h1 : T (asTest hWin φ) = 0 := by
    refine hT _ ?_
    have e : (asTest hWin φ : ℂ → ℝ) = φ := funext fun z => N21_2.asTest_apply_of_le (hv_le hV) φ z
    rw [e]
    refine φ.tsupport_subset.trans ?_
    show points (win (IGBlueprint.H ∩ V)) ⊆ V
    rw [points_hv hV]; exact inter_subset_right
  show h _ = h _ + T _
  rw [h1, add_zero]

theorem Agr.symm {V : Set ℂ} {h h' : HField} (H : Agr V h h') : Agr V h' h := Eq.symm H

/-- **Fields which agree on a window are the same in its charts.** -/
theorem Agr.coord {V : Set ℂ} (hV : IsOpen V) {h h' : HField} (H : Agr V h h') {W : Window} {f : ℂ → ℂ} {a : ℂ → ℝ} (c : ℝ)
    (hd : DifferentiableOn ℂ f (points W)) (hi : InjOn f (points W)) (hm : MapsTo f (points W) (IGBlueprint.H ∩ V)) (ha : ContinuousOn a (points W)) :
    coordField W f a c h = coordField W f a c h' :=
  N14_1.coordField_eq_of_local_agreement (M := win (IGBlueprint.H ∩ V)) (hv_le hV) c hd hi (by rw [points_hv hV]; exact hm) ha H

/-- **The reference field.** -/
theorem ref_world {k ρ : ℝ} (hk : flowing k) {w : Word} {σ : Side} (hw : w.ordered) (hρ : 0 < ρ) (h0 : ∀ r ∈ Ico 0 ρ, w.cum σ r = 0) (n : ℕ)
    {G : HField → Prop} (hG : ∀ᵐ h ∂(flat σ w).field k, G h) : ∀ᵐ h ∂w.field k, ∃ h', Agr (Vw σ ρ n) h h' ∧ G h' := by
  have hP : IsProbabilityMeasure (w.field k) := N7_1F.isProb_word k w
  obtain ⟨hc1, hc2⟩ := Vw_closure hρ σ n
  obtain ⟨Q, T, hQ, h1, h2, h3, h4, -⟩ := N27_4Fin.exists_world hk.1 hk.2 (b := w.heights k) (bR := (flat σ w).heights k) (J := N7_1H.marksF w)
    (Ĵ := N7_1H.marksF (flat σ w)) (N7_1H.stepsOf_valid k w) (N7_1H.stepsOf_valid k (flat σ w)) (O := {x : ℝ | σ.sign*x < ρ})
    (isOpen_lt (continuous_const.mul continuous_id) continuous_const) (y₀ := 0) (by simpa using hρ) (fun x hx => flat_heights hw h0 hx) (Vw_open hρ σ n)
    (hc1.isBounded.subset subset_closure) (fun z hz hz0 => by
      by_contra h
      exact hc2 z hz ⟨hz0, not_lt.1 h⟩) (Q₀ := w.field k) (H₀ := id) (by rw [N7_1H.coe_marksF]; exact N7_1F.gff_word k w)
  have h5 : Q.map (fun h : HField => h + T) = (flat σ w).field k := by
    have h6 := N37_3.mean_spec k (flat σ w)
    have h7 : ContinuousOn ((flat σ w).mean k) (points hWin) := fun z hz => (h6.1 z hz).1.continuousAt.continuousWithinAt
    exact N9_5Fin.gff_eq N7_1F.hWin_adm (h7.locallyIntegrableOn hWin.isOpen.measurableSet) ⟨hQ, h4.1, h4.2 _ (by rw [N7_1H.coe_marksF]; exact h6)⟩
  rw [← h5] at hG
  filter_upwards [h2.ae_le (ae_of_ae_map h4.1.aemeasurable hG)] with h hh
  exact ⟨h + T, agr_of_zero (Vw_open hρ σ n) h3 h, hh⟩

end IGBlueprint.Lib.N65_1Fin
