import IGBlueprint.Lib.N79_1CrossSets
import IGBlueprint.Lib.N79_1FieldCode
import IGBlueprint.Lib.N80_5FinJnExc2
import IGBlueprint.Lib.N80_5FinJnRay1
import IGBlueprint.Lib.N80_5FinLvlExt
import IGBlueprint.Lib.N80_5FinJnRay2
import IGBlueprint.Lib.N80_5FinJnStb
import IGBlueprint.S77OrderedData
import IGBlueprint.S77SupportData
import IGBlueprint.S78AnnulusData
import IGBlueprint.S79GaussianData
import IGBlueprint.S80ClockData
import IGBlueprint.S80EntranceData
import IGBlueprint.S81EndsData
import IGBlueprint.Lib.CurveBorel
import IGBlueprint.Lib.CurveMeas
import IGBlueprint.Lib.N5_4PrefixLanding
import IGBlueprint.Lib.N21_2Projective
import IGBlueprint.Lib.N27_1PrefixState
import QuantumZipper.Proofs.Probability.BMExistence
import QuantumZipper.Proofs.Probability.BrownianPathMeas
import IGBlueprint.S76LimitData
import IGBlueprint.S29ConesData
import IGBlueprint.S29BanksData
import IGBlueprint.S30AccessData
import IGBlueprint.S60ShoreData

/-! # Node 80.5: the assembly of node 80.5 from its pieces

Taken over from the other group, `80.5/Root80_5.lean`; names and statements unchanged. Declarations which other
modules of the tree have already are imported in place of repeated. -/

namespace IGBlueprint.Root80_5

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib

open scoped NNReal ENNReal Real Classical

/-- The cuts that the field code is asked for. -/
def GoodCut (p : PairParameters) (I : AnnularCut) := I.marked ∧ I.separated ∧ I.outer.matched p

/-- PIECE `GrowNull` (the Borel description of `grownIn`), under the law of the field. -/
def GrowNull (p : PairParameters) : Prop :=
  ∀ (R : Measure (AnnularCut × ℝ)) [IsFiniteMeasure R]
    (κ : Kernel (AnnularCut × ℝ) N79_1Field.Code) [IsFiniteKernel κ],
    (∀ᵐ z ∂ R, GoodCut p z.1 ∧ κ z = (z.1.gaussian p).map (N79_1Field.code z.1.window)) →
    ∀ B : Set AnnularCut, MeasurableSet B →
      ∃ T : Set ((AnnularCut × ℝ) × N79_1Field.Code), MeasurableSet T ∧
        ∀ᵐ z ∂ R, ∀ᵐ x ∂κ z, ((z, x) ∈ T ↔
          ∃ J ∈ B, z.1.grownIn p (N79_1Field.decode z.1.window x) z.2 J)

/-! ## The named pieces -/

theorem disint {Y : Type} [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y] (R : Measure Y)
    (F : Y → ℝ) (hF : Measurable F) [SigmaFinite (R.map F)] :
    ∃ L : Kernel ℝ Y, IsMarkovKernel L ∧ R = (R.map F).bind L ∧ ∀ᵐ c ∂ R.map F, ∀ᵐ x ∂L c, F x = c := by
  obtain ⟨ζ, hζ⟩ : ∃ ζ, ζ = R.map F := ⟨_, rfl⟩
  have : SigmaFinite ζ := by rw [hζ]; infer_instance
  obtain ⟨w, hwpos, hwm, hwint⟩ := exists_pos_lintegral_lt_of_sigmaFinite ζ (ε := 1) one_ne_zero
  have hWm : Measurable (fun c => (w c : ℝ≥0∞)) := hwm.coe_nnreal_ennreal
  have hW0 : ∀ c, (w c : ℝ≥0∞) ≠ 0 := fun c => by simpa using (hwpos c).ne'
  have hWF : Measurable (fun x => (w (F x) : ℝ≥0∞)) := hWm.comp hF
  set RW : Measure Y := R.withDensity (fun x => (w (F x) : ℝ≥0∞)) with hRW
  have lint_RW : ∀ g : Y → ℝ≥0∞, Measurable g → ∫⁻ x, g x ∂RW = ∫⁻ x, (w (F x) : ℝ≥0∞) * g x ∂ R := by
    intro g hg
    rw [hRW, lintegral_withDensity_eq_lintegral_mul _ hWF hg]
    rfl
  have hfin : IsFiniteMeasure RW := by
    refine ⟨?_⟩
    have := lint_RW (fun _ => 1) measurable_const
    rw [lintegral_one] at this
    rw [this]
    simp only [mul_one]
    rw [← lintegral_map hWm hF, ← hζ]
    exact hwint.trans ENNReal.one_lt_top
  set ρ : Measure (ℝ × Y) := RW.map (fun x => (F x, x)) with hρ
  have hpair : Measurable (fun x => (F x, x)) := hF.prodMk measurable_id
  have hfst : ρ.fst = ζ.withDensity (fun c => (w c : ℝ≥0∞)) := by
    have e : (RW.map (fun x => (F x, x))).fst = RW.map F := Measure.fst_map_prodMk hF measurable_id
    rw [hρ, e]
    refine Measure.ext_of_lintegral _ fun g hg => ?_
    have hgF : Measurable (fun x => g (F x)) := hg.comp hF
    have hm : Measurable (fun c => (w c : ℝ≥0∞) * g c) := hWm.mul hg
    rw [lintegral_map hg hF, lint_RW _ hgF, lintegral_withDensity_eq_lintegral_mul _ hWm hg, hζ,
      ← lintegral_map hm hF]
    rfl
  have hdis : ρ.fst ⊗ₘ ρ.condKernel = ρ := ρ.disintegrate ρ.condKernel
  have hFc : ∀ᵐ c ∂ρ.fst, ∀ᵐ x ∂ρ.condKernel c, F x = c := by
    have h1 : ∀ᵐ z ∂ρ, F z.2 = z.1 := by
      rw [hρ, ae_map_iff hpair.aemeasurable (show MeasurableSet {z : ℝ × Y | F z.2 = z.1} from
        measurableSet_eq_fun (hF.comp measurable_snd) measurable_fst)]
      exact ae_of_all _ fun x => rfl
    rw [← hdis] at h1
    exact Measure.ae_ae_of_ae_compProd h1
  have hac : ζ ≪ ρ.fst := by
    rw [hfst]
    exact withDensity_absolutelyContinuous' hWm.aemeasurable (ae_of_all _ hW0)
  refine ⟨ρ.condKernel, inferInstance, ?_, ?_⟩
  swap
  · rw [← hζ]; exact hac.ae_le hFc
  rw [← hζ]
  refine Measure.ext_of_lintegral _ fun g hg => ?_
  rw [Measure.lintegral_bind ρ.condKernel.aemeasurable hg.aemeasurable]
  have hinv : Measurable (fun z : ℝ × Y => g z.2 * (w z.1 : ℝ≥0∞)⁻¹) :=
    (hg.comp measurable_snd).mul (hWm.comp measurable_fst).inv
  have hcancel : ∀ (c : ℝ) (a : ℝ≥0∞), (w c : ℝ≥0∞) * (a * (w c : ℝ≥0∞)⁻¹) = a := by
    intro c a
    rw [mul_comm a, ← mul_assoc, ENNReal.mul_inv_cancel (hW0 c) ENNReal.coe_ne_top, one_mul]
  have h1 : ∫⁻ x, g x ∂ R = ∫⁻ z, g z.2 * (w z.1 : ℝ≥0∞)⁻¹ ∂ρ := by
    have hgi : Measurable (fun x => g x * (w (F x) : ℝ≥0∞)⁻¹) := hg.mul hWF.inv
    rw [hρ, lintegral_map hinv hpair, lint_RW _ hgi]
    simp only [hcancel]
  have hinner : Measurable (fun c => ∫⁻ x, g x ∂ρ.condKernel c) := hg.lintegral_kernel
  rw [h1]
  conv_lhs => rw [← hdis]
  rw [Measure.lintegral_compProd hinv]
  simp only [lintegral_mul_const _ hg]
  have hm2 : Measurable (fun c => (∫⁻ x, g x ∂ρ.condKernel c) * (w c : ℝ≥0∞)⁻¹) := hinner.mul hWm.inv
  rw [hfst, lintegral_withDensity_eq_lintegral_mul _ hWm hm2]
  refine lintegral_congr fun c => ?_
  exact hcancel c _

/-- A property almost sure for the image under `G` is almost sure on almost every fibre. -/
theorem ae_fiber {Y X : Type} [MeasurableSpace Y] [MeasurableSpace X] (R : Measure Y) (ζ : Measure ℝ)
    (L : Kernel ℝ Y) (hR : R = ζ.bind L) (G : Y → X) (hG : Measurable G) {P : X → Prop}
    (h : ∀ᵐ x ∂ R.map G, P x) : ∀ᵐ c ∂ζ, ∀ᵐ x ∂(L c).map G, P x := by
  obtain ⟨N, hsub, hN, h0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  rw [Measure.map_apply hG hN] at h0
  have h1 : ∀ᵐ y ∂ζ.bind L, G y ∉ N := by
    rw [← hR]
    exact measure_eq_zero_iff_ae_notMem.1 h0
  filter_upwards [ae_of_bind ζ L L.aemeasurable h1] with c hc
  refine ae_iff.2 (measure_mono_null hsub ?_)
  rw [Measure.map_apply hG hN]
  exact measure_eq_zero_iff_ae_notMem.2 hc

theorem map_pair_of_given {Y X Z : Type} [MeasurableSpace Y] [MeasurableSpace X] [MeasurableSpace Z]
    (R : Measure Y) (G : Y → X) (hG : Measurable G) (H : Y → Z) (hH : Measurable H)
    (κ : Kernel X Z) [IsMarkovKernel κ] [SigmaFinite (R.map G)]
    (hrect : ∀ (A : Set X) (B : Set Z), MeasurableSet A → MeasurableSet B →
      R {y | G y ∈ A ∧ H y ∈ B} = ∫⁻ x in A, κ x B ∂ R.map G) :
    R.map (fun y => (G y, H y)) = R.map G ⊗ₘ κ := by
  obtain ⟨ν, hν⟩ : ∃ ν, ν = R.map G := ⟨_, rfl⟩
  have : SigmaFinite ν := by rw [hν]; infer_instance
  have hGH : Measurable (fun y => (G y, H y)) := hG.prodMk hH
  rw [← hν] at hrect ⊢
  have hcover : ⋃ n, (spanningSets ν n ×ˢ (univ : Set Z)) = univ := by
    rw [← iUnion_prod_const, iUnion_spanningSets, univ_prod_univ]
  have key : ∀ n, (R.map (fun y => (G y, H y))).restrict (spanningSets ν n ×ˢ univ) =
      (ν ⊗ₘ κ).restrict (spanningSets ν n ×ˢ univ) := by
    intro n
    have hSm := measurableSet_spanningSets ν n
    have hval : ∀ (A : Set X) (B : Set Z), MeasurableSet A → MeasurableSet B →
        (R.map (fun y => (G y, H y))).restrict (spanningSets ν n ×ˢ univ) (A ×ˢ B) =
          (ν ⊗ₘ κ).restrict (spanningSets ν n ×ˢ univ) (A ×ˢ B) := by
      intro A B hA hB
      have hAS : MeasurableSet (A ∩ spanningSets ν n) := hA.inter hSm
      rw [Measure.restrict_apply (hA.prod hB), Measure.restrict_apply (hA.prod hB), prod_inter_prod,
        inter_univ, Measure.map_apply hGH (hAS.prod hB), Measure.compProd_apply_prod hAS hB]
      exact hrect _ B hAS hB
    have hfin : IsFiniteMeasure ((ν ⊗ₘ κ).restrict (spanningSets ν n ×ˢ univ)) := by
      refine ⟨?_⟩
      rw [Measure.restrict_apply_univ, Measure.compProd_apply_prod hSm MeasurableSet.univ]
      simp only [measure_univ, lintegral_const, Measure.restrict_apply_univ, one_mul]
      exact measure_spanningSets_lt_top ν n
    have hfin' : IsFiniteMeasure ((R.map (fun y => (G y, H y))).restrict (spanningSets ν n ×ˢ univ)) := by
      refine ⟨?_⟩
      have := hval univ univ MeasurableSet.univ MeasurableSet.univ
      rw [univ_prod_univ] at this
      rw [this]
      exact measure_lt_top _ _
    exact Measure.ext_prod fun {A B} hA hB => hval A B hA hB
  have h1 := (Measure.restrict_iUnion_congr (μ := R.map (fun y => (G y, H y))) (ν := ν ⊗ₘ κ)
    (s := fun n => spanningSets ν n ×ˢ (univ : Set Z))).2 key
  rwa [hcover, Measure.restrict_univ, Measure.restrict_univ] at h1

/-- A conditional law given `G` stays one on almost every fibre of a function of `G`. -/
theorem given_fiber {Y X Z : Type} [MeasurableSpace Y] [MeasurableSpace X] [MeasurableSpace Z]
    [StandardBorelSpace X] [StandardBorelSpace Z] [Nonempty Z]
    (R : Measure Y) (ζ : Measure ℝ) [SigmaFinite ζ] (L : Kernel ℝ Y) [IsMarkovKernel L] (hR : R = ζ.bind L)
    (F : Y → ℝ) (hF : Measurable F) (hFL : ∀ᵐ c ∂ζ, ∀ᵐ y ∂L c, F y = c)
    (G : Y → X) (hG : Measurable G) (g : X → ℝ) (hg : Measurable g) (hFg : ∀ᵐ y ∂ R, F y = g (G y))
    (H : Y → Z) (hH : Measurable H) [SigmaFinite (R.map G)] (K : X → Measure Z) (hK : Given R G H K) :
    ∃ κ : Kernel X Z, IsMarkovKernel κ ∧ (∀ᵐ x ∂ R.map G, κ x = K x) ∧ ∀ᵐ c ∂ζ, Given (L c) G H κ := by
  obtain ⟨κ, hκm, hκ⟩ := markov_version (R.map G) K hK.2.2.1 hK.2.2.2.1
  refine ⟨κ, hκm, hκ, ?_⟩
  have hGH : Measurable (fun y => (G y, H y)) := hG.prodMk hH
  have hpairR : R.map (fun y => (G y, H y)) = R.map G ⊗ₘ κ := by
    refine map_pair_of_given R G hG H hH κ fun A B hA hB => ?_
    have h1 := hK.2.2.2.2 A B hA hB
    have hKB : AEMeasurable (fun x => K x B) (R.map G) :=
      (Measure.measurable_coe hB).comp_aemeasurable hK.2.2.1
    rw [h1, ← setLintegral_law R G hG.aemeasurable _ hKB A hA]
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [hκ] with x hx
    rw [hx]
  obtain ⟨w, hwpos, hwm, hwint⟩ := exists_pos_lintegral_lt_of_sigmaFinite ζ (ε := 1) one_ne_zero
  have hWm : Measurable (fun c => (w c : ℝ≥0∞)) := hwm.coe_nnreal_ennreal
  have hW0 : ∀ c, (w c : ℝ≥0∞) ≠ 0 := fun c => by simpa using (hwpos c).ne'
  set ζ' : Measure ℝ := ζ.withDensity (fun c => (w c : ℝ≥0∞)) with hζ'
  have hζ'fin : IsFiniteMeasure ζ' :=
    isFiniteMeasure_withDensity (hwint.trans ENNReal.one_lt_top).ne
  have hac : ζ ≪ ζ' := withDensity_absolutelyContinuous' hWm.aemeasurable (ae_of_all _ hW0)
  set η₁ : Kernel ℝ (X × Z) := L.map (fun y => (G y, H y)) with hη₁
  set η₂ : Kernel ℝ (X × Z) := (L.map G) ⊗ₖ (Kernel.prodMkLeft ℝ κ) with hη₂
  have h1m : IsMarkovKernel η₁ := by rw [hη₁]; exact Kernel.IsMarkovKernel.map _ hGH
  have hLG : IsMarkovKernel (L.map G) := Kernel.IsMarkovKernel.map _ hG
  have h2m : IsMarkovKernel η₂ := by rw [hη₂]; infer_instance
  have lint_down : ∀ h : Y → ℝ≥0∞, Measurable h →
      ∫⁻ c, ∫⁻ y, h y ∂L c ∂ζ' = ∫⁻ y, (w (F y) : ℝ≥0∞) * h y ∂ R := by
    intro h hh
    have hm : Measurable (fun c => ∫⁻ y, h y ∂L c) := hh.lintegral_kernel
    have hwF : Measurable (fun y => (w (F y) : ℝ≥0∞) * h y) := (hWm.comp hF).mul hh
    rw [hζ', lintegral_withDensity_eq_lintegral_mul _ hWm hm]
    conv_rhs => rw [hR, Measure.lintegral_bind L.aemeasurable hwF.aemeasurable]
    refine lintegral_congr_ae ?_
    filter_upwards [hFL] with c hc
    simp only [Pi.mul_apply]
    rw [← lintegral_const_mul _ hh]
    refine lintegral_congr_ae ?_
    filter_upwards [hc] with y hy
    rw [hy]
  have heq : ζ' ⊗ₘ η₁ = ζ' ⊗ₘ η₂ := by
    refine Measure.ext_of_lintegral _ fun f hf => ?_
    rw [Measure.lintegral_compProd hf, Measure.lintegral_compProd hf]
    have hfGH : Measurable (fun a : ℝ × Y => f (a.1, (G a.2, H a.2))) :=
      hf.comp (measurable_fst.prodMk (hGH.comp measurable_snd))
    have e1 : ∫⁻ c, ∫⁻ z, f (c, z) ∂η₁ c ∂ζ' =
        ∫⁻ a, (w (g a.1) : ℝ≥0∞) * f (g a.1, a) ∂ R.map (fun y => (G y, H y)) := by
      have hk : Measurable (fun a : X × Z => (w (g a.1) : ℝ≥0∞) * f (g a.1, a)) :=
        (hWm.comp (hg.comp measurable_fst)).mul
          (hf.comp ((hg.comp measurable_fst).prodMk measurable_id))
      have hfy : Measurable (fun y => f (F y, (G y, H y))) := hf.comp (hF.prodMk hGH)
      have h3 : ∫⁻ c, ∫⁻ z, f (c, z) ∂η₁ c ∂ζ' = ∫⁻ c, ∫⁻ y, f (F y, (G y, H y)) ∂L c ∂ζ' := by
        refine lintegral_congr_ae ?_
        have hFL' : ∀ᵐ c ∂ζ', ∀ᵐ y ∂L c, F y = c :=
          (withDensity_absolutelyContinuous _ _).ae_le hFL
        filter_upwards [hFL'] with c hc
        have hfc : Measurable (fun z => f (c, z)) := hf.comp measurable_prodMk_left
        rw [hη₁, Kernel.map_apply _ hGH, lintegral_map hfc hGH]
        refine lintegral_congr_ae ?_
        filter_upwards [hc] with y hy
        rw [hy]
      rw [h3, lint_down _ hfy, lintegral_map hk hGH]
      refine lintegral_congr_ae ?_
      filter_upwards [hFg] with y hy
      simp only [hy]
    have e2 : ∫⁻ c, ∫⁻ z, f (c, z) ∂η₂ c ∂ζ' =
        ∫⁻ x, ∫⁻ z, (w (g x) : ℝ≥0∞) * f (g x, (x, z)) ∂κ x ∂ R.map G := by
      set Φ : ℝ × X → ℝ≥0∞ := fun a => ∫⁻ z, f (a.1, (a.2, z)) ∂κ a.2 with hΦ
      have hΦm : Measurable Φ := by
        have : Measurable (fun b : (ℝ × X) × Z => f (b.1.1, (b.1.2, b.2))) :=
          hf.comp ((measurable_fst.comp measurable_fst).prodMk
            ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
        exact this.lintegral_kernel_prod_right' (κ := κ.comap Prod.snd measurable_snd)
      have hΦg : Measurable (fun x => Φ (g x, x)) := hΦm.comp (hg.prodMk measurable_id)
      have hΦy : Measurable (fun y => Φ (F y, G y)) := hΦm.comp (hF.prodMk hG)
      have h3 : ∫⁻ c, ∫⁻ z, f (c, z) ∂η₂ c ∂ζ' = ∫⁻ c, ∫⁻ y, Φ (F y, G y) ∂L c ∂ζ' := by
        refine lintegral_congr_ae ?_
        have hFL' : ∀ᵐ c ∂ζ', ∀ᵐ y ∂L c, F y = c :=
          (withDensity_absolutelyContinuous _ _).ae_le hFL
        filter_upwards [hFL'] with c hc
        have hfc : Measurable (fun z => f (c, z)) := hf.comp measurable_prodMk_left
        have hΦc : Measurable (fun x => Φ (c, x)) := hΦm.comp measurable_prodMk_left
        rw [hη₂, Kernel.lintegral_compProd _ _ _ hfc, Kernel.map_apply _ hG]
        change ∫⁻ x, Φ (c, x) ∂(L c).map G = _
        rw [lintegral_map hΦc hG]
        refine lintegral_congr_ae ?_
        filter_upwards [hc] with y hy
        rw [hy]
      have hwΦ : Measurable (fun x => (w (g x) : ℝ≥0∞) * Φ (g x, x)) := (hWm.comp hg).mul hΦg
      have h4 : ∫⁻ y, (w (F y) : ℝ≥0∞) * Φ (F y, G y) ∂ R =
          ∫⁻ x, (w (g x) : ℝ≥0∞) * Φ (g x, x) ∂ R.map G := by
        rw [lintegral_map hwΦ hG]
        refine lintegral_congr_ae ?_
        filter_upwards [hFg] with y hy
        rw [hy]
      rw [h3, lint_down _ hΦy, h4]
      refine lintegral_congr fun x => ?_
      have : Measurable (fun z => f (g x, (x, z))) :=
        hf.comp (measurable_const.prodMk measurable_prodMk_left)
      rw [lintegral_const_mul _ this]
    have hk : Measurable (fun a : X × Z => (w (g a.1) : ℝ≥0∞) * f (g a.1, a)) :=
      (hWm.comp (hg.comp measurable_fst)).mul
        (hf.comp ((hg.comp measurable_fst).prodMk measurable_id))
    rw [e1, e2, hpairR, Measure.lintegral_compProd hk]
  have hη : ∀ᵐ c ∂ζ, η₁ c = η₂ c := hac.ae_le (Kernel.ae_eq_of_compProd_eq heq)
  have hKK := ae_fiber R ζ L hR G hG hκ
  filter_upwards [hη, hKK] with c hc hKc
  refine ⟨hG.aemeasurable, hH.aemeasurable, κ.aemeasurable,
    ae_of_all _ fun x => inferInstance, fun A B hA hB => ?_⟩
  have h1 := congrArg (fun m : Measure (X × Z) => m (A ×ˢ B)) hc
  simp only [hη₁, hη₂] at h1
  rw [Kernel.map_apply _ hGH, Measure.map_apply hGH (hA.prod hB),
    Kernel.compProd_apply (hA.prod hB), Kernel.map_apply _ hG] at h1
  have e3 : ∀ x, (Kernel.prodMkLeft ℝ κ) (c, x) (Prod.mk x ⁻¹' (A ×ˢ B)) =
      A.indicator (fun x => κ x B) x := by
    intro x
    change κ x (Prod.mk x ⁻¹' (A ×ˢ B)) = _
    by_cases hx : x ∈ A
    · rw [indicator_of_mem hx, mk_preimage_prod_right hx]
    · rw [indicator_of_notMem hx, mk_preimage_prod_right_eq_empty hx, measure_empty]
  simp only [e3] at h1
  rw [lintegral_indicator hA] at h1
  have hκB : AEMeasurable (fun x => κ x B) ((L c).map G) := (κ.measurable_coe hB).aemeasurable
  rw [setLintegral_law (L c) G hG.aemeasurable _ hκB A hA] at h1
  exact h1

/-! ## The root -/

/-- The root with `DriftRead` itself as a hypothesis: this is all that `GrowNull` was used for. -/
theorem n80_5_of_drift (p : PairParameters) (M : OuterObservation) (hp : p.good) (hM : M.good) (hm : M.matched p)
    (h79 : N79_1) (hEdge : EdgeAngleBorel) (hDrift : DriftRead p) (hDisk : DiskLimit p) (hRay : RayReading p)
    (hDom : Domination p)
    (s : ℕ → ℝ) (μ : ℕ → Measure AnnularCut) (hs : selectedTransitions p M s μ)
    (R : Measure (markedHistory M)) (h : unselectedEntrance p M s μ R)
    (ζ : Measure ℝ) (hζ : gaussianSteps p s ζ (R.map Prod.fst)) :
    let F := fun x : markedHistory M => annularLimit p x.1
    let V := win (D \ {0})
    ∃ L : ℝ → Measure (markedHistory M), AEMeasurable L ζ ∧ R = Measure.bind ζ L ∧
      ∀ᵐ c ∂ζ,
        IsProbabilityMeasure (L c) ∧
        HasLawOn (L c) (fun x => M.diskFieldAtZero p x.2)
          ((M.regularDisk p c).map (restrictField V)) ∧
        (∀ n, Conditional (L c) (fun x => x.1 n) id
          (fun I J => HasLawOn J (fun x => restrictField I.window x.2) (I.gaussian p))) ∧
        ∃ t₀ : ℝ, ∀ t ≤ t₀,
          durableInitial p M c t (L c) ∧
          durableInitial p M c t (normalize ((L c).withDensity
            (fun x => (x.1 0).successProbability p))) ∧
          (∀ᵐ x ∂L c, F x = c) := by
  intro F V
  have hSC : StandardBorelSpace AnnularCut := cut_standard
  have hSF : StandardBorelSpace (Fld (win (pt ⁻¹' (M.region \ {pt 0})))) :=
    LQGMetric.standardBorelSpace_distOn _
  have hNF : Nonempty (Fld (win (pt ⁻¹' (M.region \ {pt 0})))) := ⟨0⟩
  have hDr := hDrift M hM hm s μ hs R h ζ hζ
  have hRy := hRay M hM hm s μ hs R h
  have hDm := hDom M hM hm s μ hs R h ζ hζ
  have hDk := hDisk M hM hm s hs.1 hs.2.1
  obtain ⟨hsmono, hstop, hμ, htrans⟩ := hs
  obtain ⟨hu1, hu2, hu3, -⟩ := h
  have hμp : ∀ n, IsProbabilityMeasure (μ n) := fun n => (hμ n).1
  have hne : Nonempty AnnularCut := nonempty_of_isProbabilityMeasure (μ 0)
  have hμae : ∀ n, ∀ᵐ I ∂μ n, I.marked ∧ I.separated ∧ I.outer = M ∧ I.modulus = s n ∧
      0 < I.successProbability p := fun n =>
    (hμ n).2.mono fun I h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩
  have hReval : ∀ n, R.map (fun x : markedHistory M => x.1 n) = removeSelection p (μ n) :=
    fun n => (hu1 n).1
  have hνμ : ∀ n, removeSelection p (μ n) ≪ μ n := fun n => withDensity_absolutelyContinuous _ _
  have hνσ : ∀ n, SigmaFinite (removeSelection p (μ n)) := by
    intro n
    have := hμp n
    unfold removeSelection
    refine SigmaFinite.withDensity_of_ne_top ?_
    filter_upwards [hμae n] with I hI
    exact ENNReal.inv_ne_top.2 hI.2.2.2.2.ne'
  have hev : ∀ n, Measurable (fun x : markedHistory M => x.1 n) := fun n =>
    (measurable_pi_apply n).comp measurable_fst
  have hRσ : ∀ n, SigmaFinite (R.map (fun x : markedHistory M => x.1 n)) := fun n => by
    rw [hReval n]; exact hνσ n
  have hGood : ∀ n, ∀ᵐ x ∂ R, (x.1 n).marked ∧ (x.1 n).separated ∧ (x.1 n).outer = M ∧
      (x.1 n).modulus = s n := by
    intro n
    have h1 : ∀ᵐ I ∂removeSelection p (μ n), I.marked ∧ I.separated ∧ I.outer = M ∧ I.modulus = s n :=
      (hνμ n).ae_le ((hμae n).mono fun I h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩)
    rw [← hReval n] at h1
    exact ae_of_ae_map (hev n).aemeasurable h1
  have hsupp : ∀ᵐ x ∂ R, (∀ n, (x.1 n).marked ∧ (x.1 n).separated ∧ (x.1 n).outer = M ∧
      (x.1 n).modulus = s n) ∧ (⋃ n, (x.1 n).region) = M.region \ {pt 0} ∧
      ∀ i n, i < n → (x.1 n).stub.StrictPrefix (x.1 i).stub := by
    filter_upwards [ae_all_iff.2 hGood, hu3] with x h1 h2
    exact ⟨h1, h2.2.1, h2.2.2⟩
  -- the drift
  have hslμ : ∀ n, AEMeasurable (fun I : AnnularCut => I.slope p) (μ n) := fun n => by
    have := hμp n
    exact slope_aemeasurable hEdge p M (μ n) ((hμae n).mono fun I h => ⟨h.1, h.2.2.1⟩)
  have hslR : ∀ n, AEMeasurable (fun x : markedHistory M => (x.1 n).slope p) R := by
    intro n
    have h1 : AEMeasurable (fun I : AnnularCut => I.slope p) (R.map fun x : markedHistory M => x.1 n) := by
      rw [hReval n]; exact (hslμ n).mono_ac (hνμ n)
    exact h1.comp_aemeasurable (hev n).aemeasurable
  obtain ⟨hconv, hmapζ, hform⟩ := hζ
  have hconvR : ∀ᵐ x ∂ R, Tendsto (fun n => (x.1 n).slope p) atTop (𝓝 (F x)) :=
    ae_of_ae_map measurable_fst.aemeasurable hconv
  have hFm : AEMeasurable F R := aemeasurable_of_tendsto_metrizable_ae atTop hslR hconvR
  have hQeval : ∀ n, (R.map Prod.fst).map (fun I : ℕ → AnnularCut => I n) = removeSelection p (μ n) := by
    intro n
    rw [Measure.map_map (measurable_pi_apply n) measurable_fst]
    exact hReval n
  have hslQ : ∀ n, AEMeasurable (fun I : ℕ → AnnularCut => (I n).slope p) (R.map Prod.fst) := by
    intro n
    have h1 : AEMeasurable (fun J : AnnularCut => J.slope p)
        ((R.map Prod.fst).map fun I : ℕ → AnnularCut => I n) := by
      rw [hQeval n]; exact (hslμ n).mono_ac (hνμ n)
    exact h1.comp_aemeasurable (measurable_pi_apply n).aemeasurable
  have hcQ : AEMeasurable (fun I : ℕ → AnnularCut => limUnder atTop (fun n => (I n).slope p))
      (R.map Prod.fst) := aemeasurable_of_tendsto_metrizable_ae atTop hslQ hconv
  have hζF : ζ = R.map (hFm.mk F) := by
    rw [← hmapζ, AEMeasurable.map_map_of_aemeasurable hcQ measurable_fst.aemeasurable]
    exact Measure.map_congr hFm.ae_eq_mk
  -- the law of the drift is sigma finite
  have hζfin : ∀ a : ℝ, ζ (Icc (-a) a) < ⊤ := by
    intro a
    have hBM : ∃ P : Measure (ℝ≥0 → ℝ), ∃ (N : Experiment) (B : ℝ≥0 → N.space → ℝ),
        IsBrownianReal B N.law ∧ HasLawOn N.law (fun ω u => B u ω) P := by
      have key : ∀ (Ω : Type) [MeasurableSpace Ω] (Pm : Measure Ω) (B : ℝ≥0 → Ω → ℝ), IsBrownianReal B Pm →
          ∃ P : Measure (ℝ≥0 → ℝ), ∃ (N : Experiment) (B : ℝ≥0 → N.space → ℝ),
            IsBrownianReal B N.law ∧ HasLawOn N.law (fun ω u => B u ω) P := by
        intro Ω _ Pm B hB
        exact ⟨Pm.map (fun ω u => B u ω), ⟨Ω, ‹_›, Pm⟩, B, hB,
          QuantumZipper.IsBrownianReal.aemeasurable_pathOf hB, rfl⟩
      obtain ⟨B, hB⟩ := QuantumZipper.BMExist.exists_isBrownianReal_stdP
      exact key _ _ _ hB
    obtain ⟨P, hP⟩ : ∃ P, P = Classical.epsilon (fun P : Measure (ℝ≥0 → ℝ) =>
        ∃ (N : Experiment) (B : ℝ≥0 → N.space → ℝ),
          IsBrownianReal B N.law ∧ HasLawOn N.law (fun ω u => B u ω) P) := ⟨_, rfl⟩
    have hPs : ∃ (N : Experiment) (B : ℝ≥0 → N.space → ℝ),
        IsBrownianReal B N.law ∧ HasLawOn N.law (fun ω u => B u ω) P := by
      rw [hP]; exact Classical.epsilon_spec hBM
    have hPp : IsProbabilityMeasure P := by
      obtain ⟨N, B, hB, hlaw⟩ := hPs
      have : IsProbabilityMeasure N.law := hB.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
      rw [← hlaw.2]
      exact (Measure.isProbabilityMeasure_map_iff hlaw.1).2 this
    obtain ⟨u, hu⟩ : ∃ u : ℝ≥0, u = (s 0)⁻¹.toNNReal := ⟨_, rfl⟩
    have hK : ∃ K : ℕ, P {X | |X u| ≤ K} ≠ 0 := by
      by_contra hc
      have h0 : ∀ K : ℕ, P {X | |X u| ≤ K} = 0 := fun K => by
        by_contra h; exact hc ⟨K, h⟩
      have hcov : (⋃ K : ℕ, {X : ℝ≥0 → ℝ | |X u| ≤ K}) = univ := by
        refine eq_univ_of_forall fun X => ?_
        obtain ⟨K, hK⟩ := exists_nat_ge |X u|
        exact mem_iUnion.2 ⟨K, hK⟩
      have := measure_iUnion_null (μ := P) h0
      rw [hcov, measure_univ] at this
      exact one_ne_zero this
    obtain ⟨K, hK⟩ := hK
    have hBm : MeasurableSet {z : ℝ × (Fin (0+1) → ℝ) | |z.1| ≤ a ∧ |z.2 0 - z.1| ≤ K} := by
      refine (measurableSet_le (continuous_abs.measurable.comp measurable_fst) measurable_const).inter ?_
      exact measurableSet_le (continuous_abs.measurable.comp
        (((measurable_pi_apply (X := fun _ : Fin (0+1) => ℝ) (0 : Fin (0+1))).comp measurable_snd).sub
          measurable_fst)) measurable_const
    have h1 := hform 0 (({z : ℝ × (Fin (0+1) → ℝ) | |z.1| ≤ a ∧ |z.2 0 - z.1| ≤ K}).indicator
        (1 : ℝ × (Fin (0+1) → ℝ) → ℝ≥0∞))
      (measurable_one.indicator hBm)
    rw [← hP] at h1
    have hRHS : ∀ b : ℝ, ∫⁻ X, ({z : ℝ × (Fin (0+1) → ℝ) | |z.1| ≤ a ∧ |z.2 0 - z.1| ≤ K}).indicator 1
        (b, fun i : Fin (0+1) => b + X ((s i)⁻¹.toNNReal)) ∂P =
        (Icc (-a) a).indicator (fun _ => P {X | |X u| ≤ K}) b := by
      intro b
      have hS : MeasurableSet {X : ℝ≥0 → ℝ | |X u| ≤ K} :=
        measurableSet_le (continuous_abs.measurable.comp (measurable_pi_apply u)) measurable_const
      have e : ∀ X : ℝ≥0 → ℝ,
          ({z : ℝ × (Fin (0+1) → ℝ) | |z.1| ≤ a ∧ |z.2 0 - z.1| ≤ K}).indicator
            (1 : ℝ × (Fin (0+1) → ℝ) → ℝ≥0∞)
            (b, fun i : Fin (0+1) => b + X ((s i)⁻¹.toNNReal)) =
          (Icc (-a) a).indicator (fun _ => ({X : ℝ≥0 → ℝ | |X u| ≤ K}).indicator (1 : (ℝ≥0 → ℝ) → ℝ≥0∞) X) b := by
        intro X
        have e0 : b + X ((s ((0 : Fin (0+1)) : ℕ))⁻¹.toNNReal) - b = X u := by
          rw [hu]; simp
        by_cases hb : b ∈ Icc (-a) a
        · rw [indicator_of_mem hb]
          have hb' : |b| ≤ a := abs_le.2 hb
          simp only [indicator_apply, mem_setOf_eq, hb', true_and, e0, Pi.one_apply]
        · rw [indicator_of_notMem hb]
          exact indicator_of_notMem (fun h => hb (abs_le.1 h.1)) _
      simp only [e]
      by_cases hb : b ∈ Icc (-a) a
      · simp only [indicator_of_mem hb]
        exact lintegral_indicator_one hS
      · simp only [indicator_of_notMem hb, lintegral_zero]
    simp only [hRHS] at h1
    rw [lintegral_indicator_const measurableSet_Icc] at h1
    have hLHS : ∫⁻ I, ({z : ℝ × (Fin (0+1) → ℝ) | |z.1| ≤ a ∧ |z.2 0 - z.1| ≤ K}).indicator 1
        (limUnder atTop (fun n => (I n).slope p), fun i : Fin (0+1) => (I i).slope p)
          ∂(R.map Prod.fst) < ⊤ := by
      have hle : ∫⁻ I, ({z : ℝ × (Fin (0+1) → ℝ) | |z.1| ≤ a ∧ |z.2 0 - z.1| ≤ K}).indicator 1
          (limUnder atTop (fun n => (I n).slope p), fun i : Fin (0+1) => (I i).slope p)
            ∂(R.map Prod.fst) ≤
          (R.map Prod.fst) ((fun I : ℕ → AnnularCut => I 0) ⁻¹' {J : AnnularCut | |J.slope p| ≤ a+K}) := by
        refine le_trans (lintegral_mono fun I => ?_) (lintegral_indicator_one_le _)
        by_cases hI : (limUnder atTop (fun n => (I n).slope p), fun i : Fin (0+1) => (I i).slope p) ∈
            {z : ℝ × (Fin (0+1) → ℝ) | |z.1| ≤ a ∧ |z.2 0 - z.1| ≤ K}
        · have h2 : I ∈ (fun I : ℕ → AnnularCut => I 0) ⁻¹' {J : AnnularCut | |J.slope p| ≤ a+K} := by
            change |(I 0).slope p| ≤ a+K
            have h3 : |limUnder atTop (fun n => (I n).slope p)| ≤ a := hI.1
            have h4 : |(I 0).slope p - limUnder atTop (fun n => (I n).slope p)| ≤ K := hI.2
            have := abs_add_le ((I 0).slope p - limUnder atTop (fun n => (I n).slope p))
              (limUnder atTop (fun n => (I n).slope p))
            rw [sub_add_cancel] at this
            linarith
          rw [indicator_of_mem hI, indicator_of_mem h2]
          exact le_rfl
        · rw [indicator_of_notMem hI]
          exact zero_le
      refine hle.trans_lt ?_
      have h2 := Measure.le_map_apply (μ := R.map Prod.fst)
        (measurable_pi_apply (X := fun _ : ℕ => AnnularCut) 0).aemeasurable
        {J : AnnularCut | |J.slope p| ≤ a+K}
      rw [hQeval 0] at h2
      exact h2.trans_lt ((hu1 0).2.1 (a+K))
    rw [h1] at hLHS
    exact lt_top_iff_ne_top.2 fun htop => by
      rw [htop, ENNReal.mul_top hK] at hLHS
      exact lt_irrefl _ hLHS
  have hζσ : SigmaFinite ζ := by
    have : IsFiniteMeasureOnCompacts ζ := ⟨fun C hC => by
      obtain ⟨a, ha⟩ := hC.isBounded.subset_closedBall (0 : ℝ)
      rw [Real.closedBall_eq_Icc, zero_sub, zero_add] at ha
      exact (measure_mono ha).trans_lt (hζfin a)⟩
    infer_instance
  -- disintegration
  have hFmk : Measurable (hFm.mk F) := hFm.measurable_mk
  have hσ' : SigmaFinite (R.map (hFm.mk F)) := by rw [← hζF]; exact hζσ
  obtain ⟨L, hLm, hRL, hFL⟩ := disint R (hFm.mk F) hFmk
  rw [← hζF] at hRL hFL
  have hFg : ∀ n, ∃ g : AnnularCut → ℝ, Measurable g ∧ ∀ᵐ x ∂ R, hFm.mk F x = g (x.1 n) := by
    intro n
    obtain ⟨g, hg, h1⟩ := hDr n
    refine ⟨g, hg, ?_⟩
    filter_upwards [h1, hFm.ae_eq_mk] with x h2 h3
    rw [← h3]; exact h2
  choose g hgm hg using hFg
  -- conditional laws on the fibres
  have hfield : ∀ n, ∀ᵐ c ∂ζ, Conditional (L c) (fun x => x.1 n) id
      (fun I J => HasLawOn J (fun x => restrictField I.window x.2) (I.gaussian p)) := by
    intro n
    obtain ⟨K, hK, hKR⟩ := (hu1 n).2.2
    have := hRσ n
    have hidm : Measurable (id : markedHistory M → markedHistory M) := measurable_id
    obtain ⟨κ, -, hκ, hfib⟩ := given_fiber R ζ L hRL (hFm.mk F) hFmk hFL (fun x => x.1 n) (hev n)
      (g n) (hgm n) (hg n) id hidm K hK
    have h2 : ∀ᵐ I ∂ R.map (fun x : markedHistory M => x.1 n),
        HasLawOn (κ I) (fun x => restrictField I.window x.2) (I.gaussian p) := by
      filter_upwards [hκ, hKR] with I h3 h4
      rw [h3]; exact h4
    filter_upwards [hfib, ae_fiber R ζ L hRL _ (hev n) h2] with c h3 h4
    exact ⟨κ, h3, h4⟩
  have hgrow : ∀ i n, i < n → ∀ᵐ c ∂ζ,
      Given (L c) (fun x => x.1 n) (fun x => x.1 i) (fun J => J.growthLaw p (s i)) := by
    intro i n hin
    have := hRσ n
    have hK := hu2 i n hin
    obtain ⟨κ, hκm, hκ, hfib⟩ := given_fiber R ζ L hRL (hFm.mk F) hFmk hFL (fun x => x.1 n) (hev n)
      (g n) (hgm n) (hg n) (fun x => x.1 i) (hev i) _ hK
    filter_upwards [hfib, ae_fiber R ζ L hRL _ (hev n) hκ] with c h3 h4
    refine ⟨h3.1, h3.2.1, h3.2.2.1.congr h4, ?_, fun A B hA hB => ?_⟩
    · filter_upwards [h4] with I hI
      rw [← hI]
      have := hκm
      infer_instance
    rw [h3.2.2.2.2 A B hA hB]
    have h5 : ∀ᵐ x ∂L c, κ (x.1 n) B = (x.1 n).growthLaw p (s i) B := by
      filter_upwards [ae_of_ae_map (hev n).aemeasurable h4] with x hx
      rw [hx]
    exact lintegral_congr_ae (ae_restrict_of_ae h5)
  -- almost sure properties on the fibres
  have down : ∀ {P : markedHistory M → Prop}, (∀ᵐ x ∂ R, P x) → ∀ᵐ c ∂ζ, ∀ᵐ x ∂L c, P x := by
    intro P hP
    rw [hRL] at hP
    exact ae_of_bind ζ L L.aemeasurable hP
  have hlim : ∀ᵐ c ∂ζ, ∀ᵐ x ∂L c, Tendsto (fun n => (x.1 n).slope p) atTop (𝓝 c) ∧ F x = c := by
    have h1 : ∀ᵐ x ∂ R, Tendsto (fun n => (x.1 n).slope p) atTop (𝓝 (F x)) ∧ F x = hFm.mk F x :=
      hconvR.and hFm.ae_eq_mk
    filter_upwards [down h1, hFL] with c h2 h3
    filter_upwards [h2, h3] with x h4 h5
    have : F x = c := h4.2.trans h5
    exact ⟨this ▸ h4.1, this⟩
  have hfib : ∀ᵐ c ∂ζ, IsProbabilityMeasure (L c) ∧
      (∀ᵐ x ∂L c, Tendsto (fun n => (x.1 n).slope p) atTop (𝓝 c)) ∧
      (∀ n, Conditional (L c) (fun x => x.1 n) id
        (fun I J => HasLawOn J (fun x => restrictField I.window x.2) (I.gaussian p))) ∧
      (∀ i n, i < n → Given (L c) (fun x => x.1 n) (fun x => x.1 i) (fun J => J.growthLaw p (s i))) := by
    have h1 := ae_all_iff.2 hfield
    have h2 : ∀ᵐ c ∂ζ, ∀ i n, i < n →
        Given (L c) (fun x => x.1 n) (fun x => x.1 i) (fun J => J.growthLaw p (s i)) := by
      refine ae_all_iff.2 fun i => ae_all_iff.2 fun n => ?_
      by_cases hin : i < n
      · exact (hgrow i n hin).mono fun c hc _ => hc
      · exact ae_of_all _ fun c h' => absurd h' hin
    filter_upwards [h1, h2, hlim] with c h3 h4 h5
    exact ⟨inferInstance, h5.mono fun x hx => hx.1, h3, h4⟩
  have hdom := hDm L hLm hRL hfib
  obtain ⟨tr, htr⟩ := hRy
  refine ⟨L, L.aemeasurable, hRL, ?_⟩
  filter_upwards [hfib, hlim, hdom, down hsupp, down htr] with c h1 h2 h3 h4 h5
  obtain ⟨td, htd⟩ := h3
  refine ⟨h1.1, hDk c (L c) h1.1 h1.2.2.1 h4 h1.2.1, h1.2.2.1, min tr td, fun t ht => ?_⟩
  obtain ⟨hGm, hGac⟩ := htd t (ht.trans (min_le_right _ _))
  have hae : ∀ᵐ x ∂L c, Tendsto (fun n => (x.1 n).slope p) atTop (𝓝 c) ∧
      ∃ e : PlaneRay, e.geometricTo t ∧ e.prefixTo t = ((x.1 0).geometricRay).prefixTo t ∧
        ∀ n, (x.1 n).time ≤ t → (x.1 n).stub = e.prefixTo (x.1 n).time := by
    filter_upwards [h1.2.1, h5] with x hx1 hx2
    have h6 := hx2 t (ht.trans (min_le_left _ _))
    exact ⟨hx1, _, h6.1, rfl, h6.2⟩
  refine ⟨⟨hae, hGac⟩, ?_, h2.mono fun x hx => hx.2⟩
  have hac : normalize ((L c).withDensity (fun x => (x.1 0).successProbability p)) ≪ L c :=
    Measure.smul_absolutelyContinuous.trans (withDensity_absolutelyContinuous _ _)
  refine ⟨hac.ae_le hae, ?_⟩
  refine Measure.AbsolutelyContinuous.trans (Measure.AbsolutelyContinuous.mk fun S hS h0 => ?_) hGac
  rw [Measure.map_apply_of_aemeasurable hGm hS] at h0
  rw [Measure.map_apply_of_aemeasurable (hGm.mono_ac hac) hS]
  exact hac h0

theorem n80_5_of (p : PairParameters) (M : OuterObservation) (hp : p.good) (hM : M.good) (hm : M.matched p)
    (h79 : N79_1) (hEdge : EdgeAngleBorel) (hGrow : GrowNull p)
    (hDriftOf : p.good → N79_1 → EdgeAngleBorel → GrowNull p → DriftRead p) (hDisk : DiskLimit p) (hRay : RayReading p)
    (hDom : Domination p)
    (s : ℕ → ℝ) (μ : ℕ → Measure AnnularCut) (hs : selectedTransitions p M s μ)
    (R : Measure (markedHistory M)) (h : unselectedEntrance p M s μ R)
    (ζ : Measure ℝ) (hζ : gaussianSteps p s ζ (R.map Prod.fst)) :
    let F := fun x : markedHistory M => annularLimit p x.1
    let V := win (D \ {0})
    ∃ L : ℝ → Measure (markedHistory M), AEMeasurable L ζ ∧ R = Measure.bind ζ L ∧
      ∀ᵐ c ∂ζ,
        IsProbabilityMeasure (L c) ∧
        HasLawOn (L c) (fun x => M.diskFieldAtZero p x.2)
          ((M.regularDisk p c).map (restrictField V)) ∧
        (∀ n, Conditional (L c) (fun x => x.1 n) id
          (fun I J => HasLawOn J (fun x => restrictField I.window x.2) (I.gaussian p))) ∧
        ∃ t₀ : ℝ, ∀ t ≤ t₀,
          durableInitial p M c t (L c) ∧
          durableInitial p M c t (normalize ((L c).withDensity
            (fun x => (x.1 0).successProbability p))) ∧
          (∀ᵐ x ∂L c, F x = c) :=
  n80_5_of_drift p M hp hM hm h79 hEdge (hDriftOf hp h79 hEdge hGrow) hDisk hRay hDom s μ hs R h ζ hζ

end IGBlueprint.Root80_5

