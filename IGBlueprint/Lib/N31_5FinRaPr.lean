import IGBlueprint.Lib.N31_5FinRaCh
import IGBlueprint.Lib.N27_5FinHRVal
import IGBlueprint.Lib.N27_5FinHRTip
import IGBlueprint.Lib.N21_2FinGiven

/-!
# Node 31.5, step `ReadAll`: the boundary value in one fibre, and from the fibres to the joint law

`val_of_bank`: a free field in `W` with the mean `m` has almost surely the boundary value of `m` in a chart of the half-plane
which is a bank chart near the origin. `fib_const`: a quantity which is constant in almost every fibre has this
constant as its value almost surely.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N31_5Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N27_5FinHR (Val tst tst_near tst_mean tst_var)
open IGBlueprint.Lib.N21_2Fin (GivenL)

/-- **Almost surely the free field with a constant mean has this boundary value.** -/
theorem ae_val_const (v : ℝ) : ∀ᵐ g ∂gffLaw hWin (fun _ => v), ∀ j, Tendsto (fun n => g (tst j n)) atTop (𝓝 v) := by
  have hc : ContinuousOn (fun _ : ℂ => v) IGBlueprint.H := continuousOn_const
  have hG := N25_2.gff_gffLaw N37_3.hWin_adm (m := fun _ => v)
    (hc.locallyIntegrableOn hWin.isOpen.measurableSet)
  refine ae_all_iff.2 fun j => ?_
  obtain ⟨C, hC, hv⟩ := tst_var j
  filter_upwards [N28_3.ae_centered_gff_geometric hG (tst j) C hC (.of_forall hv)] with g hg
  have h2 := hg.add (tst_mean hc (c := v) (fun x _ => tendsto_const_nhds) j)
  rw [zero_add] at h2
  refine h2.congr fun n => ?_
  show g (tst j n) - _ + _ = _
  ring

open Classical in
/-- The tests in a half disc. -/
def ts (r : ℝ) (j n : ℕ) : Test (hCap r) :=
  if h : tsupport (tst j n) ⊆ points (hCap r) then ⟨tst j n, (tst j n).contDiff, (tst j n).hasCompactSupport, h⟩ else 0

theorem ts_apply {r : ℝ} {j n : ℕ} (h : tsupport (tst j n) ⊆ points (hCap r)) (hU : hCap r ≤ hWin)
    (g : HField) : restrictField (hCap r) g (ts r j n) = g (tst j n) := by
  rw [N2_3R.restrictField_apply hU]
  congr 1
  refine DFunLike.ext _ _ fun w => ?_
  rw [N4_7.asTest_apply hU]
  unfold ts
  rw [dite_eq_left h]
  rfl

/-- The fields in a half disc with the boundary value `v`. -/
def valSet (r v : ℝ) : Set (Fld (hCap r)) := {g | ∀ᶠ j in atTop, Tendsto (fun n => g (ts r j n)) atTop (𝓝 v)}

theorem meas_valSet (r v : ℝ) : MeasurableSet (valSet r v) := by
  have he : valSet r v = ⋃ J : ℕ, ⋂ j ≥ J, {g : Fld (hCap r) | Tendsto (fun n => g (ts r j n)) atTop (𝓝 v)} := by
    ext f
    simp only [valSet, mem_ofPred_eq, eventually_atTop, mem_iUnion, mem_iInter]
  rw [he]
  refine .iUnion fun J => .iInter fun j => .iInter fun _ => ?_
  exact measurableSet_tendsto (𝓝 v) fun n => LQGMetric.measurable_distOn_apply (ts r j n)

theorem mem_valSet {r v : ℝ} (hr : 0 < r) (g : HField) : restrictField (hCap r) g ∈ valSet r v ↔ Val g v := by
  have hpt : points (hCap r) = halfDisk r := N27_1Q3.points_hCap _
  have hU : hCap r ≤ hWin := fun w hw => ((hpt ▸ hw : w ∈ halfDisk r)).1
  have key : ∀ᶠ j in atTop, ((Tendsto (fun n => restrictField (hCap r) g (ts r j n)) atTop (𝓝 v)) ↔
      Tendsto (fun n => g (tst j n)) atTop (𝓝 v)) := by
    filter_upwards [tst_near hr] with j hj
    refine tendsto_congr' ?_
    filter_upwards [hj] with n hn
    exact ts_apply (by rw [hpt]; exact hn) hU g
  exact eventually_congr key

/-- **The boundary value of a free field in a chart.** -/
theorem val_of_bank {U W : Window} (hWU : W ≤ U) (hW : LQGMetric.ZBAdmissible W) {m : ℂ → ℝ}
    (hm : Harmonic (points W) m) {μ : Measure (Fld U)} (hμ : μ.map (restrictField W) = gffLaw W m) {f : ℂ → ℂ}
    {τ : ℂ → ℝ} (hd : DifferentiableOn ℂ f H) (hi : InjOn f H) (hf : MapsTo f H (points W)) (hτ : Lift H f τ)
    {σ δ v : ℝ} (hb : bankChart (points W) δ f)
    (hlim : ∀ t ∈ Ioo (-δ) δ, Tendsto (fun u => m (f u) - σ * τ u) (𝓝[halfDisk δ] (t : ℂ)) (𝓝 v)) :
    ∀ᵐ u ∂μ, Val (coordField hWin f τ σ u) v := by
  have hδ := hb.1
  have hr : 0 < δ / 2 := half_pos hδ
  have hsub : halfDisk δ ⊆ H := fun _ hu => hu.1
  have hpt : points (hCap (δ / 2)) = halfDisk (δ / 2) := N27_1Q3.points_hCap _
  have hU : hCap (δ / 2) ≤ hWin := fun w hw => ((hpt ▸ hw : w ∈ halfDisk (δ / 2))).1
  have hsub' : points (hCap (δ / 2)) ⊆ H := hU
  have h0 := N27_1Fin.bank_ac_shift hW hm hb ⟨hτ.1.mono hsub, fun w hw => hτ.2 w (hsub hw)⟩ (σ := σ) (θ := 0) (c := v)
    (fun t ht => (hlim t ht).congr fun u => by rw [sub_zero]) hr (half_lt_self hδ)
  have hb0 : ContinuousOn (fun w => τ w - 0) (points (hCap (δ / 2))) := (hτ.1.mono hsub').sub continuousOn_const
  have hmC : Measurable (coordField (hCap (δ / 2)) f (fun w => τ w - 0) σ : Fld W → Fld (hCap (δ / 2))) :=
    N27_1Fin.coord_meas σ (hd.mono hsub') (hi.mono hsub') (hf.mono_left hsub') hb0
  have h1 : ∀ᵐ g ∂(gffLaw hWin fun _ => v).map (restrictField (hCap (δ / 2))), g ∈ valSet (δ / 2) v := by
    refine (ae_map_iff (N25_2.measurable_restrictField hU).aemeasurable (meas_valSet _ _)).2 ?_
    exact (ae_val_const v).mono fun g hg => (mem_valSet hr g).2 (.of_forall hg)
  have h2 := h0.ae_le h1
  rw [← hμ] at h2
  have h3 := ae_of_ae_map (N25_2.measurable_restrictField hWU).aemeasurable
    (ae_of_ae_map hmC.aemeasurable h2)
  filter_upwards [h3] with u hu
  rw [← mem_valSet hr]
  have e : coordField (hCap (δ / 2)) f (fun w => τ w - 0) σ (restrictField W u) =
      restrictField (hCap (δ / 2)) (coordField hWin f τ σ u) := by
    rw [N27_1Fin.coord_cut hWU σ (hd.mono hsub') (hi.mono hsub') (hf.mono_left hsub') hb0]
    refine Eq.trans ?_ (N27_5FinHR.restrict_pull hU hd hi (fun w hw => hWU (hf hw))
      (continuousOn_const.mul hτ.1) u).symm
    exact N14_1.pullAdd_congrOn (fun _ _ => rfl) (fun _ _ => by simp) u
  rw [← e]; exact hu

/-! ### From the fibres to the joint law -/

section Fib

variable {Ω Y F : Type} [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace F] {P : Measure Ω}
  {y : Ω → Y} {h : Ω → F} {K : Kernel Y F} [IsMarkovKernel K]

/-- A measurable set which has full measure in the fibres. -/
theorem fib_ae (hK : GivenL P y h K) {S : Set (Y × F)} (hS : MeasurableSet S)
    (hx : ∀ᵐ x ∂P, ∀ᵐ u ∂K (y x), (y x, u) ∈ S) : ∀ᵐ x ∂P, (y x, h x) ∈ S := by
  have h1 := hK.test (Sᶜ.indicator 1) (measurable_one.indicator hS.compl)
  have h2 : ∫⁻ x, ∫⁻ u, Sᶜ.indicator (1 : Y × F → ℝ≥0∞) (y x, u) ∂K (y x) ∂P = 0 := by
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [hx] with x hx
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [hx] with u hu
    exact indicator_of_notMem (s := Sᶜ) (a := (y x, u)) (fun h => h hu) _
  rw [h2] at h1
  have h3 := (lintegral_eq_zero_iff' (f := fun x => Sᶜ.indicator (1 : Y × F → ℝ≥0∞) (y x, h x))
    ((measurable_one.indicator hS.compl).comp_aemeasurable (hK.mF.prodMk hK.mG))).1 h1
  filter_upwards [h3] with x hx
  by_contra hn
  rw [indicator_of_mem (show (y x, h x) ∈ Sᶜ from hn)] at hx
  exact one_ne_zero hx

/-- **A quantity which is constant in the fibres.** -/
theorem fib_const (hK : GivenL P y h K) {E : Y × F → ℝ} (hE : Measurable E) :
    ∀ᵐ x ∂P, ∀ c, (∀ᵐ u ∂K (y x), E (y x, u) = c) → E (y x, h x) = c := by
  let E' : Y × F → ℝ := fun p => Real.arctan (E p)
  have hE' : Measurable E' := Real.measurable_arctan.comp hE
  let g : Y → ℝ := fun v => ∫ u, E' (v, u) ∂K v
  have hg : Measurable g :=
    (StronglyMeasurable.integral_kernel_prod_right' (κ := K) hE'.stronglyMeasurable).measurable
  let B : Set (Y × F) := {p | E' p = g p.1}
  have hB : MeasurableSet B := measurableSet_eq_fun hE' (hg.comp measurable_fst)
  let A : Set Y := {v | K v (Prod.mk v ⁻¹' Bᶜ) = 0}
  have hA : MeasurableSet A := (Kernel.measurable_kernel_prodMk_left hB.compl) (measurableSet_singleton 0)
  have h1 := fib_ae hK (S := {p | p.1 ∈ A → p ∈ B}) (by
    have : {p : Y × F | p.1 ∈ A → p ∈ B} = (Prod.fst ⁻¹' A)ᶜ ∪ B := by
      ext p; simp only [mem_ofPred_eq, mem_union, mem_compl_iff, mem_preimage]; tauto
    rw [this]
    exact (measurable_fst hA).compl.union hB) (.of_forall fun x => by
      by_cases h : y x ∈ A
      · have h2 : ∀ᵐ u ∂K (y x), (y x, u) ∈ B := h
        exact h2.mono fun u hu _ => hu
      · exact .of_forall fun u h' => absurd h' h)
  filter_upwards [h1] with x hx c hc
  have h2 : g (y x) = Real.arctan c := by
    show ∫ u, E' (y x, u) ∂K (y x) = _
    rw [integral_congr_ae (g := fun _ => Real.arctan c) (hc.mono fun u hu => congrArg Real.arctan hu)]
    simp
  have h3 : y x ∈ A := by
    show ∀ᵐ u ∂K (y x), (y x, u) ∈ B
    exact hc.mono fun u hu => (congrArg Real.arctan hu).trans h2.symm
  exact Real.arctan_injective ((hx h3).trans h2)

/-- A property which holds in the fibres. -/
theorem fib_prop (hK : GivenL P y h K) {S : Set (Y × F)} (hS : MeasurableSet S) :
    ∀ᵐ x ∂P, (∀ᵐ u ∂K (y x), (y x, u) ∈ S) → (y x, h x) ∈ S := by
  classical
  have h1 := fib_const hK (E := S.indicator fun _ => (1 : ℝ)) (measurable_const.indicator hS)
  filter_upwards [h1] with x hx h2
  by_contra h3
  have h4 := hx 1 (h2.mono fun u hu => indicator_of_mem hu _)
  rw [indicator_of_notMem h3] at h4
  exact zero_ne_one h4

end Fib

end IGBlueprint.Lib.N31_5Fin
