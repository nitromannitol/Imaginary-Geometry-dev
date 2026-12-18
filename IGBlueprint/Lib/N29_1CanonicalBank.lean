import IGBlueprint.Lib.N29_2CanonicalPair
import IGBlueprint.Lib.N29_2FieldIndex

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N29_1
open IGBlueprint N29_2

/-- The bank sequence extends to a Borel real observation of the actual field
and normalized ray, wherever that ray is generated. -/
theorem exists_measurable_bankRead (p : Seed) :
    ∃ B : ℕ → PlaneRay × PlaneField → ℝ, (∀ n, Measurable (B n)) ∧
      ∀ n e (he : e.generated) H, B n (e,H) = selectedBankRead p n (⟨e,he⟩,H) := by
  let S := {y : PlaneRay × PlaneField // y.1.generated}
  let g := fun n (y : S) => selectedBankRead p n (⟨y.1.1,y.2⟩,y.1.2)
  have hg (n : ℕ) : Measurable (g n) :=
    (measurable_selectedBankRead p n).comp (((measurable_fst.comp measurable_subtype_coe).subtype_mk).prodMk
      (measurable_snd.comp measurable_subtype_coe))
  choose B hB he using fun n => (hg n).exists_eq_measurable_comp (f := (Subtype.val : S → PlaneRay × PlaneField))
  exact ⟨B,hB,fun n e hg H => (congrFun (he n) (⟨(e,H),hg⟩ : S)).symm⟩

/-- A single sampled alignment identifies the bank limit almost surely on the
canonical field law, without an assertion about alignments of exceptional fields. -/
theorem ae_canonicalBank_limit {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {p : Seed} {θ : ℝ} {h : Ω → PlaneField} {γ : Ω → Ray} (hp : p.good)
    (hs : RaySample (.plane p.r) p P 0 θ h γ) {F : WPField p.r → PlaneRay}
    (hF : PlaneVersion p F) (hreg : ∀ᵐ e ∂p.rayLaw, e.generated ∧ LogProps e)
    (J : WPField p.r → ℤ) (hJ : Measurable J) (L : WPField p.r → ℝ → ℂ)
    (hshape : ∀ y, (F y).generated → (∀ t, (F y).η t ≠ 0) → L y = deck (J y) ∘ (F y).tipLog)
    (hread : ∀ H : PlaneField, let y := reduceField p.r H
      let e := F y
      let m := ⌊H (unitTest ⊤) / p.r⌋
      e.generated → (∀ t, e.η t ≠ 0) → ∀ i : ℤ, (e.addIndex i).aligned p H →
        deck i ∘ e.tipLog = deck m ∘ L y)
    (B : ℕ → PlaneRay × PlaneField → ℝ) (hB : ∀ n, Measurable (B n))
    (hBe : ∀ n e (he : e.generated) H, B n (e,H) = selectedBankRead p n (⟨e,he⟩,H)) :
    ∀ᵐ y ∂wpField p.r, Tendsto (fun n => B n (F y,y.rep)) atTop (𝓝 ((J y : ℝ)*p.r)) := by
  let H := fun ω => moveField ⊤ 0 (θ*p.σ) (h ω)
  let Y := fun ω => reduceField p.r (H ω)
  have hY : HasLawOn P Y (wpField p.r) := RaySample.hasLaw_reduced hp hs
  have hregY : ∀ᵐ ω ∂P, (F (Y ω)).generated ∧ LogProps (F (Y ω)) := by
    refine ae_of_ae_map hY.1 (p := fun y => (F y).generated ∧ LogProps (F y)) ?_
    rw [hY.2]
    exact ae_planeVersion_of_property hp hF hreg
  let C := fun n (y : WPField p.r) => B n (F y,y.rep) - (J y : ℝ)*p.r
  have hC (n : ℕ) : Measurable (C n) :=
    ((hB n).comp (hF.1.prodMk (N21_2.measurable_rep (N21_2.seed_r_pos hp)))).sub
      (((measurable_of_countable (fun j : ℤ => (j : ℝ))).comp hJ).mul_const _)
  have hA : MeasurableSet {y | Tendsto (fun n => C n y) atTop (𝓝 0)} := measurableSet_tendsto _ hC
  have hAE : ∀ᵐ ω ∂P, Tendsto (fun n => C n (Y ω)) atTop (𝓝 0) := by
    filter_upwards [hregY,ae_sample_from_planeVersion hs hF] with ω hreg' ha
    obtain ⟨i,hi,_⟩ := ha
    let y := Y ω
    let e := F y
    let m := ⌊H ω (unitTest ⊤)/p.r⌋
    have he : e.generated := hreg'.1
    have hn : ∀ t, e.η t ≠ 0 := hreg'.2.ne
    have hr := hread (H ω) he hn i hi
    change deck i ∘ e.tipLog = deck m ∘ L y at hr
    rw [hshape y he hn] at hr
    have hh := congrArg Complex.im (congrFun hr 0)
    have hturn : 0 < fullTurn := by unfold fullTurn; positivity
    have hij : i = m+J y := by
      simp only [Function.comp_apply,deck,Complex.add_im,Complex.mul_re,Complex.mul_im,
        Complex.ofReal_re,Complex.ofReal_im,Complex.intCast_re,Complex.intCast_im,
        Complex.I_re,Complex.I_im,mul_zero,zero_mul,add_zero,zero_add] at hh
      have h' : (i : ℝ)*fullTurn = ((m : ℝ)+(J y : ℝ))*fullTurn := by nlinarith only [hh]
      exact_mod_cast mul_right_cancel₀ hturn.ne' h'
    have hrep : y.rep = shift (H ω) (((-m : ℤ) : ℝ)*p.r) := N21_2.rep_reduce (N21_2.seed_r_pos hp) _
    have hal := aligned_add_int (N24_5Ray.atTip_of_generated he 0).1 hi (-m)
    rw [← hrep,show i + -m = J y by omega] at hal
    have hl := selectedBankRead_limit_of_aligned hp (⟨e,he⟩,y.rep) (J y) hal
    have hc := hl.sub_const ((J y : ℝ)*p.r)
    change Tendsto (fun n => B n (e,y.rep)-(J y : ℝ)*p.r) atTop (𝓝 0)
    simp_rw [hBe _ e he y.rep]
    simpa only [sub_self] using hc
  have hAE' : ∀ᵐ y ∂wpField p.r, Tendsto (fun n => C n y) atTop (𝓝 0) := by
    rw [← hY.2]
    exact (ae_map_iff hY.1 hA).2 hAE
  filter_upwards [hAE'] with y hy
  have hh := hy.add tendsto_const_nhds (b := (J y : ℝ)*p.r)
  simpa only [C,sub_add_cancel,zero_add] using hh

end IGBlueprint.Lib.N29_1
