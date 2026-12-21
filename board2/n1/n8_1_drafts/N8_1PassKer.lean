import IGBlueprint.Lib.N8_1PassScale
import InteractingSLE.Spec.Supplement.GW2NvMeas

/-!
# Node 8.1, Module 2b: Coded Markov Kernel `passKerPS`, Scaling Invariance, and Exact Step Continuity

Provides the complete Markov-kernel infrastructure imported by `N8_1PassLimit`:
1. `CodedPassState`, `initPS`, `connectPS`, `activePS`, `stepKer`, `passKer`, `upArcLaw`, `downShieldKer`.
2. `ZSpan`, `wallGens`, `PatIdx`, `PS_u` (`SigmaState` Polish metric space), `encodePS`, `decodePS`, `GoodState`.
3. Full Borel measurability of `encodePS`, `activePS`, `stepKerPS`, `passKerPS`, and `downShieldKer`.
4. Deterministic convergence lemmas (`tendsto_encodePS_initPS`, `tendsto_encodePS_connectPS`,
   `tendsto_dist_activePS_align` via monotone `GoodA N` + `AlignAt`).
5. Exact law identities (`passKerPS_eq_upPass`, `upArcLaw_scale`, `directWalkLaw_shield_eq_bind_passKerPS`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N8_1PassKer

open IGBlueprint InteractingSLE IGBlueprint.Lib
open IGBlueprint.Lib.N7_3Base IGBlueprint.Lib.N7_3ActiveStep IGBlueprint.Lib.N7_3Geometry
open IGBlueprint.Lib.N8_1StageAlign IGBlueprint.Lib.N8_1PassScale

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
local instance : CompactSpace N42_1ChartRead.K := isCompact_iff_compactSpace.1 isClosed_closure.isCompact
local instance : Nonempty N42_1ChartRead.K := ⟨⟨pole, N1_1.pole_mem_closure_half⟩⟩

/-! ### 0. Elementary chart-code, list-measurability, and curve-path helpers -/

theorem integral_bind_of_bounded {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} [IsProbabilityMeasure μ] {K : X → Measure Y} (hKm : Measurable K)
    (hKprob : ∀ᵐ x ∂μ, IsProbabilityMeasure (K x)) {f : Y → ℝ} (hfm : Measurable f)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ y, |f y| ≤ C) :
    ∫ y, f y ∂(μ.bind K) = ∫ x, (∫ y, f y ∂K x) ∂μ := by
  have hprob_bind : IsProbabilityMeasure (μ.bind K) := ⟨by
    rw [Measure.bind_apply MeasurableSet.univ hKm.aemeasurable]
    have hae : (fun x => K x univ) =ᵐ[μ] fun _ => (1 : ℝ≥0∞) :=
      hKprob.mono fun x hx => hx.measure_univ
    rw [lintegral_congr_ae hae, lintegral_const, one_mul, measure_univ]⟩
  haveI := hprob_bind
  let g : Y → ℝ := fun y => f y + C
  have hg_nn : ∀ y, 0 ≤ g y := fun y => by have := (abs_le.1 (hb y)).1; dsimp [g]; linarith
  have hg_le : ∀ y, g y ≤ 2 * C := fun y => by have := (abs_le.1 (hb y)).2; dsimp [g]; linarith
  have hgm : Measurable g := hfm.add measurable_const
  have hg_int : ∀ (ν : Measure Y) [IsProbabilityMeasure ν], Integrable g ν := fun ν _ =>
    Integrable.of_bound hgm.aestronglyMeasurable (2 * C)
      (Eventually.of_forall fun y => by rw [Real.norm_eq_abs, abs_of_nonneg (hg_nn y)]; exact hg_le y)
  have hinner_nn : ∀ x, 0 ≤ ∫ y, g y ∂K x := fun x => integral_nonneg hg_nn
  have hinner_eq : ∀ᵐ x ∂μ, ENNReal.ofReal (∫ y, g y ∂K x) = ∫⁻ y, ENNReal.ofReal (g y) ∂K x :=
    hKprob.mono fun x hx => by
      haveI := hx
      rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hg_nn) hgm.aestronglyMeasurable,
        ENNReal.ofReal_toReal]
      have hbd : ∫⁻ y, ENNReal.ofReal (g y) ∂K x ≤ ENNReal.ofReal (2 * C) := by
        calc ∫⁻ y, ENNReal.ofReal (g y) ∂K x ≤ ∫⁻ _, ENNReal.ofReal (2 * C) ∂K x :=
              lintegral_mono fun y => ENNReal.ofReal_le_ofReal (hg_le y)
          _ = ENNReal.ofReal (2 * C) := by simp
      exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hbd
  have hinner_m : Measurable fun x => ∫ y, g y ∂K x := by
    have h1 : (fun x => ∫ y, g y ∂K x) = fun x => (∫⁻ y, ENNReal.ofReal (g y) ∂K x).toReal :=
      funext fun x => integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hg_nn) hgm.aestronglyMeasurable
    rw [h1]
    exact ((ENNReal.measurable_ofReal.comp (hgm.comp measurable_snd)).lintegral_kernel_prod_right'
      (κ := ⟨K, hKm⟩)).ennreal_toReal
  have hg_bind : ∫ y, g y ∂(μ.bind K) = ∫ x, (∫ y, g y ∂K x) ∂μ := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hg_nn) hgm.aestronglyMeasurable,
      Measure.lintegral_bind hKm.aemeasurable (ENNReal.measurable_ofReal.comp hgm).aemeasurable,
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hinner_nn) hinner_m.aestronglyMeasurable]
    congr 1; exact lintegral_congr_ae (hinner_eq.mono fun _ h => h.symm)
  have hf_int : ∀ (ν : Measure Y) [IsProbabilityMeasure ν], Integrable f ν := fun ν _ =>
    Integrable.of_bound hfm.aestronglyMeasurable C
      (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hb y)
  have hL : ∫ y, g y ∂(μ.bind K) = (∫ y, f y ∂(μ.bind K)) + C := by
    simpa [g] using integral_add (hf_int (μ.bind K)) (integrable_const C)
  have hR_in : (fun x => ∫ y, g y ∂K x) =ᵐ[μ] fun x => (∫ y, f y ∂K x) + C :=
    hKprob.mono fun x hx => by
      haveI := hx; simpa [g] using integral_add (hf_int (K x)) (integrable_const C)
  have hf_in_ae : AEStronglyMeasurable (fun x => ∫ y, f y ∂K x) μ :=
    (hinner_m.sub measurable_const).aestronglyMeasurable.congr (hR_in.mono fun x hx => by linarith)
  have hf_in_int : Integrable (fun x => ∫ y, f y ∂K x) μ :=
    Integrable.of_bound hf_in_ae C (hKprob.mono fun x hx => by
      haveI := hx
      rw [Real.norm_eq_abs]
      exact (abs_integral_le_integral_abs).trans (by
        have := integral_mono (hf_int (K x)).abs (integrable_const C) hb; simpa using this))
  have hR : ∫ x, (∫ y, g y ∂K x) ∂μ = (∫ x, (∫ y, f y ∂K x) ∂μ) + C := by
    rw [integral_congr_ae hR_in]; simpa using integral_add hf_in_int (integrable_const C)
  linarith

theorem eval_at (F : C(N42_1ChartRead.K, Sph)) (z : N42_1ChartRead.K) :
    N42_1ChartRead.eval F z.1 = F z := dif_pos z.2

theorem eval_cont (F : C(N42_1ChartRead.K, Sph)) :
    ContinuousOn (N42_1ChartRead.eval F) (closure half) :=
  continuousOn_iff_continuous_restrict.2 (F.continuous.congr fun z => (dif_pos z.2).symm)

theorem mapCurve_eq_map {F : C(N42_1ChartRead.K, Sph)} {c : Curve} (hc : c.trace ⊆ closure half) :
    N42_1RecordOperations.mapCurve F c = c.map (N42_1ChartRead.eval F) :=
  N42_1RecordOperations.mapCurve_eq (eval_cont F) (fun z => eval_at F z) hc

theorem fillChart_apply (f : N7_3Pocket.BankMap) (z : N42_1ChartRead.K) :
    N7_3Pocket.fillChart f z.1 = f z := N7_3Pocket.fill_at f z.2

theorem compCode_maps {F G : C(N42_1ChartRead.K, Sph)}
    (hF : ∀ z : N42_1ChartRead.K, F z ∈ closure half)
    (hG : ∀ z : N42_1ChartRead.K, G z ∈ closure half)
    (z : N42_1ChartRead.K) : N42_1RecordOperations.compCode (F, G) z ∈ closure half := by
  rw [N42_1RecordOperations.compCode_eq hG z]; exact hF _

theorem mapsTo_dilation {c : ℝ} (hc : 0 < c) :
    MapsTo (dilation c) (closure half) (closure half) := by
  rw [N17_2Chart.dilation_eq]; exact N17_2Chart.mapsTo_aff hc 0

theorem mapsTo_translate (x : ℝ) :
    MapsTo (translate (x : ℂ)) (closure half) (closure half) := fun z hz =>
  N42_1RecordOperations.translateCode_maps x ⟨z, hz⟩

theorem measurable_of_fixed_length {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    {f : List A → B} (h : ∀ n : ℕ, Measurable fun l : {l : List A // l.length = n} => f l.1) :
    Measurable f := by
  intro S hS
  have heq : f ⁻¹' S = ⋃ n : ℕ, (Subtype.val : {l : List A // l.length = n} → List A) ''
      ((fun l : {l : List A // l.length = n} => f l.1) ⁻¹' S) := by
    ext l; simp only [mem_preimage, mem_iUnion, mem_image, Subtype.exists]
    exact ⟨fun hl => ⟨l.length, l, rfl, hl, rfl⟩, fun ⟨_, _, _, hl, rfl⟩ => hl⟩
  rw [heq]
  refine MeasurableSet.iUnion fun n => ?_
  have hSn : MeasurableSet {l : List A | l.length = n} :=
    measurableSet_eq_fun N42_1ListCode.measurable_length measurable_const
  exact (MeasurableEmbedding.subtype_coe hSn).measurableSet_image.2 (h n hS)

theorem start_path_of_gen {a : Stage} (hgen : a.generated) : a.path.start = pt 0 := by
  have hgood := PathMeasurable.good_of_generated hgen
  rw [PathMeasurable.path_eq_raw hgood, N4_3Rep.start_ofRaw, PathMeasurable.raw_apply, if_pos hgood]
  unfold Stage.fromTime; simp [hgen.1.1]

theorem exists_mem_H_of_mem_nhdsWithin_closure {x : ℂ} (hx : x ∈ closure QuantumZipper.H)
    {S : Set ℂ} (hS : S ∈ 𝓝[closure QuantumZipper.H] x) :
    ∃ u ∈ QuantumZipper.H, u ∈ S := by
  obtain ⟨U, hU, hxU, hUS⟩ := mem_nhdsWithin.1 hS
  obtain ⟨u, huU, huH⟩ := mem_closure_iff.1 hx U hU hxU
  exact ⟨u, huH, hUS ⟨huU, subset_closure huH⟩⟩

theorem conc_ofRaw_eq_join {p q : RawCurve} (hpq : p 1 = q 0) :
    Curve.ofRaw (N1_1J.conc (p, q)) = (Curve.ofRaw p).join (Curve.ofRaw q) := by
  have hinc : (Curve.ofRaw p).finish = (Curve.ofRaw q).start := by
    rw [N4_3Rep.finish_ofRaw, N4_3Rep.start_ofRaw, hpq]
  rw [← N1_1J.joinC_eq_join hinc]
  unfold N1_1J.joinC
  refine IGBlueprint.Lib.eq_of_fd_eq_zero (le_antisymm ?_ (IGBlueprint.Lib.fd_nonneg _ _))
  rw [CurveBorel.fd_ofRaw]
  refine le_of_forall_pos_le_add fun ε hε => by
    rw [zero_add]
    have hmp : matchCost p (Curve.ofRaw p).rep = 0 :=
      IGBlueprint.Lib.matchCost_eq_zero_of_ofRaw_eq (N17_2Chart.ofRaw_rep _).symm
    have hmq : matchCost q (Curve.ofRaw q).rep = 0 :=
      IGBlueprint.Lib.matchCost_eq_zero_of_ofRaw_eq (N17_2Chart.ofRaw_rep _).symm
    obtain ⟨e₁, he₁⟩ := CurveBorel.exists_mc_lt (hmp.trans_lt (half_pos hε))
    obtain ⟨e₂, he₂⟩ := CurveBorel.exists_mc_lt (hmq.trans_lt (half_pos hε))
    have he1_0 : e₁ 0 = 0 := e₁.map_bot
    have he2_0 : e₂ 0 = 0 := e₂.map_bot
    have he2s_0 : e₂.symm 0 = 0 := e₂.symm.map_bot
    let f : unitInterval → unitInterval := fun u =>
      if h : (u : ℝ) ≤ 1 / 2 then
        ⟨(e₁ ⟨2 * (u : ℝ), by linarith [u.2.1], by linarith⟩ : ℝ) / 2,
          div_nonneg (e₁ _).2.1 (by norm_num), by linarith [(e₁ _).2.2]⟩
      else
        ⟨1 / 2 + (e₂ ⟨2 * (u : ℝ) - 1, by linarith, by linarith [u.2.2]⟩ : ℝ) / 2,
          by linarith [(e₂ _).2.1], by linarith [(e₂ _).2.2]⟩
    let g : unitInterval → unitInterval := fun u =>
      if h : (u : ℝ) ≤ 1 / 2 then
        ⟨(e₁.symm ⟨2 * (u : ℝ), by linarith [u.2.1], by linarith⟩ : ℝ) / 2,
          div_nonneg (e₁.symm _).2.1 (by norm_num), by linarith [(e₁.symm _).2.2]⟩
      else
        ⟨1 / 2 + (e₂.symm ⟨2 * (u : ℝ) - 1, by linarith, by linarith [u.2.2]⟩ : ℝ) / 2,
          by linarith [(e₂.symm _).2.1], by linarith [(e₂.symm _).2.2]⟩
    have hfg : Function.LeftInverse g f := fun u => by
      by_cases hu : (u : ℝ) ≤ 1 / 2
      · have hfu : (f u : ℝ) ≤ 1 / 2 := by simp only [f, hu, ↓reduceDIte]; linarith [(e₁ _).2.2]
        apply Subtype.ext; simp only [g, hfu, ↓reduceDIte, f, hu]
        have : (⟨2 * ((e₁ ⟨2 * (u : ℝ), by linarith [u.2.1], by linarith⟩ : ℝ) / 2), _, _⟩ : unitInterval) =
            e₁ ⟨2 * (u : ℝ), by linarith [u.2.1], by linarith⟩ := Subtype.ext (by ring)
        rw [this, e₁.symm_apply_apply]; ring
      · have hpos : 0 < (e₂ ⟨2 * (u : ℝ) - 1, by linarith, by linarith [u.2.2]⟩ : ℝ) := by
          have hne : (⟨2 * (u : ℝ) - 1, by linarith, by linarith [u.2.2]⟩ : unitInterval) ≠ 0 := fun h => by
            have := congrArg Subtype.val h; simp at this; linarith
          exact lt_of_le_of_ne (e₂ _).2.1 fun h0 => hne (e₂.injective (Subtype.ext (by rw [← h0, he2_0]; rfl)))
        have hfu : ¬ (f u : ℝ) ≤ 1 / 2 := by simp only [f, hu, ↓reduceDIte]; linarith
        apply Subtype.ext; simp only [g, hfu, ↓reduceDIte, f, hu]
        have : (⟨2 * (1 / 2 + (e₂ ⟨2 * (u : ℝ) - 1, by linarith, by linarith [u.2.2]⟩ : ℝ) / 2) - 1, _, _⟩ : unitInterval) =
            e₂ ⟨2 * (u : ℝ) - 1, by linarith, by linarith [u.2.2]⟩ := Subtype.ext (by ring)
        rw [this, e₂.symm_apply_apply]; ring
    have hgf : Function.RightInverse g f := fun u => by
      by_cases hu : (u : ℝ) ≤ 1 / 2
      · have hgu : (g u : ℝ) ≤ 1 / 2 := by simp only [g, hu, ↓reduceDIte]; linarith [(e₁.symm _).2.2]
        apply Subtype.ext; simp only [f, hgu, ↓reduceDIte, g, hu]
        have : (⟨2 * ((e₁.symm ⟨2 * (u : ℝ), by linarith [u.2.1], by linarith⟩ : ℝ) / 2), _, _⟩ : unitInterval) =
            e₁.symm ⟨2 * (u : ℝ), by linarith [u.2.1], by linarith⟩ := Subtype.ext (by ring)
        rw [this, e₁.apply_symm_apply]; ring
      · have hpos : 0 < (e₂.symm ⟨2 * (u : ℝ) - 1, by linarith, by linarith [u.2.2]⟩ : ℝ) := by
          have hne : (⟨2 * (u : ℝ) - 1, by linarith, by linarith [u.2.2]⟩ : unitInterval) ≠ 0 := fun h => by
            have := congrArg Subtype.val h; simp at this; linarith
          exact lt_of_le_of_ne (e₂.symm _).2.1 fun h0 => hne (e₂.symm.injective (Subtype.ext (by rw [← h0, he2s_0]; rfl)))
        have hgu : ¬ (g u : ℝ) ≤ 1 / 2 := by simp only [g, hu, ↓reduceDIte]; linarith
        apply Subtype.ext; simp only [f, hgu, ↓reduceDIte, g, hu]
        have : (⟨2 * (1 / 2 + (e₂.symm ⟨2 * (u : ℝ) - 1, by linarith, by linarith [u.2.2]⟩ : ℝ) / 2) - 1, _, _⟩ : unitInterval) =
            e₂.symm ⟨2 * (u : ℝ) - 1, by linarith, by linarith [u.2.2]⟩ := Subtype.ext (by ring)
        rw [this, e₂.apply_symm_apply]; ring
    have hf_mono : Monotone f := fun u v huv => by
      change (f u : ℝ) ≤ (f v : ℝ)
      by_cases hu : (u : ℝ) ≤ 1 / 2 <;> by_cases hv : (v : ℝ) ≤ 1 / 2
      · simp only [f, hu, hv, ↓reduceDIte]
        have hle : (⟨2 * (u : ℝ), by linarith [u.2.1], by linarith⟩ : unitInterval) ≤
            ⟨2 * (v : ℝ), by linarith [v.2.1], by linarith⟩ := by show 2 * (u : ℝ) ≤ 2 * (v : ℝ); linarith [show (u : ℝ) ≤ v from huv]
        have := e₁.monotone hle; change (e₁ _ : ℝ) ≤ (e₁ _ : ℝ) at this; linarith
      · simp only [f, hu, hv, ↓reduceDIte]; linarith [(e₁ _).2.2, (e₂ _).2.1]
      · exact absurd ((show (u : ℝ) ≤ v from huv).trans hv) hu
      · simp only [f, hu, hv, ↓reduceDIte]
        have hle : (⟨2 * (u : ℝ) - 1, by linarith, by linarith [u.2.2]⟩ : unitInterval) ≤
            ⟨2 * (v : ℝ) - 1, by linarith, by linarith [v.2.2]⟩ := by show 2 * (u : ℝ) - 1 ≤ 2 * (v : ℝ) - 1; linarith [show (u : ℝ) ≤ v from huv]
        have := e₂.monotone hle; change (e₂ _ : ℝ) ≤ (e₂ _ : ℝ) at this; linarith
    have hg_mono : Monotone g := fun u v huv => by
      change (g u : ℝ) ≤ (g v : ℝ)
      by_cases hu : (u : ℝ) ≤ 1 / 2 <;> by_cases hv : (v : ℝ) ≤ 1 / 2
      · simp only [g, hu, hv, ↓reduceDIte]
        have hle : (⟨2 * (u : ℝ), by linarith [u.2.1], by linarith⟩ : unitInterval) ≤
            ⟨2 * (v : ℝ), by linarith [v.2.1], by linarith⟩ := by show 2 * (u : ℝ) ≤ 2 * (v : ℝ); linarith [show (u : ℝ) ≤ v from huv]
        have := e₁.symm.monotone hle; change (e₁.symm _ : ℝ) ≤ (e₁.symm _ : ℝ) at this; linarith
      · simp only [g, hu, hv, ↓reduceDIte]; linarith [(e₁.symm _).2.2, (e₂.symm _).2.1]
      · exact absurd ((show (u : ℝ) ≤ v from huv).trans hv) hu
      · simp only [g, hu, hv, ↓reduceDIte]
        have hle : (⟨2 * (u : ℝ) - 1, by linarith, by linarith [u.2.2]⟩ : unitInterval) ≤
            ⟨2 * (v : ℝ) - 1, by linarith, by linarith [v.2.2]⟩ := by show 2 * (u : ℝ) - 1 ≤ 2 * (v : ℝ) - 1; linarith [show (u : ℝ) ≤ v from huv]
        have := e₂.symm.monotone hle; change (e₂.symm _ : ℝ) ≤ (e₂.symm _ : ℝ) at this; linarith
    let e : unitInterval ≃o unitInterval :=
      { toFun := f, invFun := g, left_inv := hfg, right_inv := hgf,
        map_rel_iff' := fun {u v} => ⟨fun h => by simpa [hfg u, hfg v] using hg_mono h, fun h => hf_mono h⟩ }
    have hrep_m : (Curve.ofRaw p).rep 1 = (Curve.ofRaw q).rep 0 := by
      rw [← N1_2.run_eq_rep _ 1, ← N1_2.run_eq_rep _ 0]; exact hinc
    refine (CurveBorel.matchCost_le_mc _ _ e).trans ((CurveBorel.mc_le _ _ e (r := ε / 2) fun u => ?_).trans (half_lt_self hε).le)
    simp only [N1_1J.conc, dif_pos hpq, dif_pos hrep_m, ContinuousMap.coe_mk, N1_1J.concF]
    by_cases hu : (u : ℝ) ≤ 1 / 2
    · have heu : (e u : ℝ) ≤ 1 / 2 := by simp only [e, OrderIso.coe_mk, Equiv.coe_fn_mk, f, hu, ↓reduceDIte]; linarith [(e₁ _).2.2]
      simp only [hu, heu, ↓reduceIte]
      have h1 : projIcc (0 : ℝ) 1 zero_le_one (2 * (u : ℝ)) = ⟨2 * (u : ℝ), by linarith [u.2.1], by linarith⟩ :=
        Subtype.ext (projIcc_of_mem _ ⟨by linarith [u.2.1], by linarith⟩)
      have h2 : projIcc (0 : ℝ) 1 zero_le_one (2 * (e u : ℝ)) = e₁ ⟨2 * (u : ℝ), by linarith [u.2.1], by linarith⟩ :=
        Subtype.ext (by
          have : 2 * (e u : ℝ) = (e₁ ⟨2 * (u : ℝ), by linarith [u.2.1], by linarith⟩ : ℝ) := by
            simp only [e, OrderIso.coe_mk, Equiv.coe_fn_mk, f, hu, ↓reduceDIte]; ring
          rw [this, projIcc_of_mem _ (e₁ _).2])
      rw [h1, h2]
      exact (CurveBorel.le_mc _ _ e₁ _).trans he₁.le
    · have hpos : 0 < (e₂ ⟨2 * (u : ℝ) - 1, by linarith, by linarith [u.2.2]⟩ : ℝ) := by
        have hne : (⟨2 * (u : ℝ) - 1, by linarith, by linarith [u.2.2]⟩ : unitInterval) ≠ 0 := fun h => by
          have := congrArg Subtype.val h; simp at this; linarith
        exact lt_of_le_of_ne (e₂ _).2.1 fun h0 => hne (e₂.injective (Subtype.ext (by rw [← h0, he2_0]; rfl)))
      have heu : ¬ (e u : ℝ) ≤ 1 / 2 := by simp only [e, OrderIso.coe_mk, Equiv.coe_fn_mk, f, hu, ↓reduceDIte]; linarith
      simp only [hu, heu, ↓reduceIte]
      have h1 : projIcc (0 : ℝ) 1 zero_le_one (2 * (u : ℝ) - 1) = ⟨2 * (u : ℝ) - 1, by linarith, by linarith [u.2.2]⟩ :=
        Subtype.ext (projIcc_of_mem _ ⟨by linarith, by linarith [u.2.2]⟩)
      have h2 : projIcc (0 : ℝ) 1 zero_le_one (2 * (e u : ℝ) - 1) = e₂ ⟨2 * (u : ℝ) - 1, by linarith, by linarith [u.2.2]⟩ :=
        Subtype.ext (by
          have : 2 * (e u : ℝ) - 1 = (e₂ ⟨2 * (u : ℝ) - 1, by linarith, by linarith [u.2.2]⟩ : ℝ) := by
            simp only [e, OrderIso.coe_mk, Equiv.coe_fn_mk, f, hu, ↓reduceDIte]; ring
          rw [this, projIcc_of_mem _ (e₂ _).2])
      rw [h1, h2]
      exact (CurveBorel.le_mc _ _ e₂ _).trans he₂.le

theorem start_map_cl {c : Curve} {f : Sph → Sph} (hf : ContinuousOn f (closure half))
    (hc : c.trace ⊆ closure half) : (c.map f).start = f c.start :=
  curve_start_map isClosed_closure.isCompact hf hc

theorem trace_map_cl {c : Curve} {f : Sph → Sph} (hf : ContinuousOn f (closure half))
    (hc : c.trace ⊆ closure half) : (c.map f).trace = f '' c.trace :=
  curve_trace_map isClosed_closure.isCompact hf hc

theorem trace_map_univ {c : Curve} {f : Sph → Sph} (hf : ContinuousOn f univ)
    (hc : c.trace ⊆ univ) : (c.map f).trace = f '' c.trace :=
  curve_trace_map isCompact_univ hf hc

theorem map_map_cl {c : Curve} {g f : Sph → Sph} {K L : Set Sph}
    (hK : IsCompact K) (hL : IsCompact L) (hg : ContinuousOn g L) (hf : ContinuousOn f K)
    (hfg : (c.map f).trace ⊆ L) (hc : c.trace ⊆ K) : (c.map f).map g = c.map (g ∘ f) := by
  have hc_comp : IsCompact c.trace := by
    have : c.trace = c.rep '' univ := by
      rw [← N17_2Chart.ofRaw_rep c, N4_1.trace_ofRaw, image_univ]
    rw [this]; exact isCompact_univ.image c.rep.continuous
  have hmaps : MapsTo f c.trace L := fun z hz => hfg (by rw [curve_trace_map hK hf hc]; exact ⟨z, hz, rfl⟩)
  exact N17_2Chart.map_map hc_comp hL subset_rfl (hf.mono hc) hmaps hg

/-- Exact signature of `IGBlueprint.n7_3` passed as a clean hypothesis (strict via `N7_3.n7_3_strict`!). -/
abbrev N7_3Stmt (k : ℝ) : Prop :=
  ∀ (s : Side) (u : Wall), u.valid →
    let P := (passWord k s u).field k
    let A := upPass k s u
    Sampler sampleStage ∧ IsProbabilityMeasure P ∧
    (∀ᵐ h ∂P, (A h).good ∧ (A h).down.good ∧
      (∀ x : ℝ, 0 ≤ x → (A h).down.remaining.val x = 0)) ∧
    Pass.fresh P k (fun _ => ()) A ∧
    Pass.fresh P k (fun h => (A h).endHistory) (fun h => (A h).down) ∧
    ∀ M, Middle M →
      IsProbabilityMeasure (bufferedWalks k s u M) ∧
      (∀ᵐ W ∂bufferedWalks k s u M, SafeWalks s M W)

/-! ### 1. Coded pass state, `stepKer`, `passKer`, and `PS_u` (`SigmaState`) -/

/-- Full coded state of a pass including canonical terminal strip chart, remaining wall,
and the tracked real origin preimage `yF` (`c.chart (realPt yF) = pt 0`):
`(F, w, done, past, f_ret, (u_rem, yF))`. -/
abbrev CodedPassState :=
  C(N42_1ChartRead.K, Sph) × Word × Bool × Curve × C(N42_1ChartRead.K, Sph) × (Wall × ℝ)

def idCodePS : C(N42_1ChartRead.K, Sph) := ⟨fun z => z.1, continuous_subtype_val⟩

def initPS (k : ℝ) (s : Side) (u : Wall) : CodedPassState :=
  (idCodePS, passWord k s u, false, .const (pt 0), idCodePS, (u, 0))

def connectPS (k : ℝ) (s : Side) (cs : CodedPassState) : CodedPassState :=
  let F := cs.1; let w := cs.2.1; let past := cs.2.2.2.1; let yF := cs.2.2.2.2.2.2
  if w.sites s ∩ s.ray = ∅ then
    let x₁ := realInvOf (realPt s.opp.sign) F
    let lam := s.opp.sign * (x₁ - yF)
    (F, w, true, past.join (N42_1RecordOperations.mapCurve F (alongRay s)),
      canonNormAt s F yF, (canonRemConnect s w yF lam, yF))
  else
    let x := connectX s w
    (N42_1RecordOperations.compCode (F, N42_1RecordOperations.translateCode x),
      w.atNewRoot k x, false,
      past.join (N42_1RecordOperations.mapCurve F (Curve.ofRaw (N42_1RecordOperations.rawLine x))),
      cs.2.2.2.2.1, (cs.2.2.2.2.2.1, yF - x))

def activePS (k : ℝ) (s : Side) (cs : CodedPassState) (a : Stage) : CodedPassState :=
  let F := cs.1; let w := cs.2.1; let past := cs.2.2.2.1; let yF := cs.2.2.2.2.2.2
  let d := N42_1RecordOperations.mapCurve F (Curve.ofRaw (PathMeasurable.raw a))
  if a.life = ⊤ then
    let q := N7_3Pocket.wallChartAt s.opp s.opp.sign (Curve.ofRaw (PathMeasurable.raw a))
    let g := N42_1RecordOperations.compCode (F, q)
    let y₀ := if yF = 0 then 0 else realInvOf (realPt yF) q
    let x₁ := realInvOf (realPt s.opp.sign) g
    let lam := s.opp.sign * (x₁ - y₀)
    (F, w, true, past.join d, canonNormAt s g y₀, (canonRemActive s w q yF y₀ lam, yF))
  else
    let t := a.life.toNNReal
    let zc := N42_1StageChartCode.chartCode a t
    let w' := a.reword w t
    let yF' := if yF = 0 then ((w'.atSide s.opp).getD 0 (0, 0)).1 else realInvOf (realPt yF) zc
    (N42_1RecordOperations.compCode (F, zc),
      w', false, past.join d, cs.2.2.2.2.1, (cs.2.2.2.2.2.1, yF'))

/-- One-step Markov kernel of a single pass on `CodedPassState`. -/
def stepKer (k : ℝ) (s : Side) (cs : CodedPassState) : Measure CodedPassState :=
  if cs.2.2.1 then Measure.dirac cs
  else if cs.2.1.ready then (stageLaw k cs.2.1).map (activePS k s cs)
  else Measure.dirac (connectPS k s cs)

/-- `n`-step iterated Markov kernel of a single pass. -/
def passKer (k : ℝ) (s : Side) : ℕ → CodedPassState → Measure CodedPassState
  | 0, cs => Measure.dirac cs
  | n + 1, cs => (passKer k s n cs).bind (stepKer k s)

/-- Full Borel-measurable coded pass step on `CodedPassState × HField` extending `N7_3Geometry.stepCode`
with canonical terminal `(canonNorm, canonRem)`. -/
def stepCodePS (k : ℝ) (s : Side) (st : CodedPassState × HField) : CodedPassState × HField :=
  if st.1.2.2.1 then st
  else if st.1.2.1.ready then
    let a := sampleStage (k, st.1.2.1, st.2)
    (activePS k s st.1 a, if a.life = ⊤ then st.2 else N62_4.activeCode k a st.2 a.life.toNNReal)
  else
    (connectPS k s st.1,
      if st.1.2.1.sites s ∩ s.ray = ∅ then st.2
      else pullAdd hWin (fun z => z + (connectX s st.1.2.1 : ℂ)) (fun _ => 0) st.2)

/-- `upArcLaw k s u`: law of the upward pass arc `(upPass k s u h).arc` under `(passWord k s u).field k`. -/
def upArcLaw (k : ℝ) (s : Side) (u : Wall) : Measure Curve :=
  ((passWord k s u).field k).map fun h => (upPass k s u h).arc

/-- Borel-measurable coded version of `upArcLaw k s u` (agrees identically with `upArcLaw` on every valid `u`). -/
def upArcLawCode (k : ℝ) (s : Side) (u : Wall) : Measure Curve :=
  ((passWord k s u).field k).map fun h =>
    ((stepCodePS k s)^[u.steps.length + 1] (initPS k s u, h)).1.2.2.2.1

/-- Exchange code `z ↦ -z⁻¹` on `K = closure half`. -/
def exCodePS : C(N42_1ChartRead.K, Sph) :=
  ⟨fun z => exchange z.1, N17_2Rev.continuous_exchange.continuousOn.restrict⟩

/-- Downward-shield Markov kernel from `(f_ret, u_rem)` to `shield` (using Borel `upArcLawCode`). -/
def downShieldKer (k : ℝ) (s : Side) (p : C(N42_1ChartRead.K, Sph) × Wall) : Measure Curve :=
  (upArcLawCode k s.opp p.2.flip).map fun γ =>
    (N42_1RecordOperations.mapCurve (N42_1RecordOperations.compCode (p.1, exCodePS)) γ).rev

/-- Countable `ℤ`-linear span of a finite list of real generators. -/
def ZSpan (G : List ℝ) : Set ℝ :=
  Set.range fun c : Fin G.length → ℤ => ∑ i : Fin G.length, (c i : ℝ) * G.get i

theorem countable_ZSpan (G : List ℝ) : (ZSpan G).Countable := Set.countable_range _
theorem zero_mem_ZSpan (G : List ℝ) : (0 : ℝ) ∈ ZSpan G := ⟨fun _ => 0, by simp⟩
theorem get_mem_ZSpan (G : List ℝ) (i : Fin G.length) : G.get i ∈ ZSpan G :=
  ⟨fun j => if j = i then 1 else 0, by simp⟩
theorem add_mem_ZSpan {G : List ℝ} {a b : ℝ} (ha : a ∈ ZSpan G) (hb : b ∈ ZSpan G) : a + b ∈ ZSpan G := by
  obtain ⟨ca, rfl⟩ := ha; obtain ⟨cb, rfl⟩ := hb
  refine ⟨fun i => ca i + cb i, ?_⟩
  rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => by push_cast; ring
theorem neg_mem_ZSpan {G : List ℝ} {a : ℝ} (ha : a ∈ ZSpan G) : -a ∈ ZSpan G := by
  obtain ⟨ca, rfl⟩ := ha
  refine ⟨fun i => -ca i, ?_⟩
  rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ => by push_cast; ring
theorem sub_mem_ZSpan {G : List ℝ} {a b : ℝ} (ha : a ∈ ZSpan G) (hb : b ∈ ZSpan G) : a - b ∈ ZSpan G := by
  rw [sub_eq_add_neg]; exact add_mem_ZSpan ha (neg_mem_ZSpan hb)
theorem sum_mem_ZSpan {G : List ℝ} {ι : Type} {S : Finset ι} {f : ι → ℝ}
    (hf : ∀ i ∈ S, f i ∈ ZSpan G) : ∑ i ∈ S, f i ∈ ZSpan G := by
  induction S using Finset.induction_on with
  | empty => simpa using zero_mem_ZSpan G
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact add_mem_ZSpan (hf a (Finset.mem_insert_self a s)) (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
theorem foldl_add_mem_ZSpan {G : List ℝ} {l : List (ℝ × ℝ)} {init : ℝ}
    (hi : init ∈ ZSpan G) (hl : ∀ m ∈ l, m.2 ∈ ZSpan G) :
    l.foldl (fun acc m => acc + m.2) init ∈ ZSpan G := by
  induction l generalizing init with
  | nil => exact hi
  | cons x xs ih =>
    simp only [List.foldl_cons]
    exact ih (add_mem_ZSpan hi (hl x List.mem_cons_self)) (fun m hm => hl m (List.mem_cons_of_mem x hm))

/-- Generator list for all weights ever appearing in `upPass k s u` and its `canonRem`. -/
def wallGens (k : ℝ) (u : Wall) : List ℝ :=
  [1, avoid k, u.bottom] ++ u.steps.map Prod.snd

/-- Discrete pattern index over `ZSpan (wallGens k u)` (`Countable`!), including exact
coincidence bits `decide (yF = 0)` and `m.1 = yF` on both sides! -/
abbrev PatIdx (k : ℝ) (u : Wall) :=
  List (ZSpan (wallGens k u)) × List (ZSpan (wallGens k u)) ×
  List Bool × List Bool × Bool ×
  (ZSpan (wallGens k u) × List (ZSpan (wallGens k u)) × Bool × List Bool × List Bool)

instance (k : ℝ) (u : Wall) : Countable (PatIdx k u) := by
  haveI : Countable (ZSpan (wallGens k u)) := (countable_ZSpan (wallGens k u)).to_subtype
  infer_instance

/-- Continuous fiber at pattern `p : PatIdx k u`: Polish product of `C(K, Sph)`, finite real tuples, `Curve`, and `yF : ℝ`! -/
abbrev PatFiber (k : ℝ) (u : Wall) (p : PatIdx k u) :=
  C(N42_1ChartRead.K, Sph) ×
  (Fin p.1.length → ℝ) × (Fin p.2.1.length → ℝ) ×
  Curve ×
  C(N42_1ChartRead.K, Sph) ×
  ((Fin p.2.2.2.2.2.2.1.length → ℝ) × ℝ)

/-- Polish discrete-pattern metric space `PS_u k u` for all reachable states of a pass! -/
abbrev PS_u (k : ℝ) (u : Wall) := SigmaState (PatFiber k u)

instance (k : ℝ) (u : Wall) : MeasurableSpace (PS_u k u) := borel (PS_u k u)
instance (k : ℝ) (u : Wall) : BorelSpace (PS_u k u) := ⟨rfl⟩

/-- Decode a `PS_u k u` element back into `CodedPassState`. -/
def decodePS {k : ℝ} {u : Wall} (x : PS_u k u) : CodedPassState :=
  let p := x.idx
  let v := x.val
  let wL : List (ℝ × ℝ) := List.ofFn fun i : Fin p.1.length => (v.2.1 i, (p.1.get i : ℝ))
  let wR : List (ℝ × ℝ) := List.ofFn fun j : Fin p.2.1.length => (v.2.2.1 j, (p.2.1.get j : ℝ))
  let steps : List (ℝ × ℝ) := List.ofFn fun j : Fin p.2.2.2.2.2.2.1.length => (v.2.2.2.2.2.1 j, (p.2.2.2.2.2.2.1.get j : ℝ))
  (v.1, ⟨wL, wR⟩, p.2.2.2.2.1, v.2.2.2.1, v.2.2.2.2.1, (⟨(p.2.2.2.2.2.1 : ℝ), steps⟩, v.2.2.2.2.2.2))

/-- Check that a `CodedPassState` has all its weights inside `ZSpan (wallGens k u)`. -/
def InZSpan (k : ℝ) (u : Wall) (cs : CodedPassState) : Prop :=
  (∀ m ∈ cs.2.1.left, m.2 ∈ ZSpan (wallGens k u)) ∧
  (∀ m ∈ cs.2.1.right, m.2 ∈ ZSpan (wallGens k u)) ∧
  cs.2.2.2.2.2.1.bottom ∈ ZSpan (wallGens k u) ∧
  (∀ m ∈ cs.2.2.2.2.2.1.steps, m.2 ∈ ZSpan (wallGens k u))

/-- Encode any `CodedPassState` with `InZSpan` into `PS_u k u` (falling back to a default point off `InZSpan`). -/
def encodePS (k : ℝ) (u : Wall) (cs : CodedPassState) : PS_u k u :=
  if h : InZSpan k u cs then
    let yF := cs.2.2.2.2.2.2
    let wL : List (ZSpan (wallGens k u)) := List.ofFn fun i : Fin cs.2.1.left.length =>
      ⟨(cs.2.1.left.get i).2, h.1 _ (List.get_mem _ i)⟩
    let wR : List (ZSpan (wallGens k u)) := List.ofFn fun j : Fin cs.2.1.right.length =>
      ⟨(cs.2.1.right.get j).2, h.2.1 _ (List.get_mem _ j)⟩
    let zL := cs.2.1.left.map fun m => decide (m.1 = 0)
    let zR := cs.2.1.right.map fun m => decide (m.1 = 0)
    let bot : ZSpan (wallGens k u) := ⟨cs.2.2.2.2.2.1.bottom, h.2.2.1⟩
    let stW : List (ZSpan (wallGens k u)) := List.ofFn fun j : Fin cs.2.2.2.2.2.1.steps.length =>
      ⟨(cs.2.2.2.2.2.1.steps.get j).2, h.2.2.2 _ (List.get_mem _ j)⟩
    let zY := decide (yF = 0)
    let eqYL := cs.2.1.left.map fun m => decide (m.1 = yF)
    let eqYR := cs.2.1.right.map fun m => decide (m.1 = yF)
    let idx : PatIdx k u := (wL, wR, zL, zR, cs.2.2.1, (bot, stW, zY, eqYL, eqYR))
    let posL : Fin wL.length → ℝ := fun i => (cs.2.1.left.get (Fin.cast (List.length_ofFn) i)).1
    let posR : Fin wR.length → ℝ := fun j => (cs.2.1.right.get (Fin.cast (List.length_ofFn) j)).1
    let posW : Fin stW.length → ℝ := fun j => (cs.2.2.2.2.2.1.steps.get (Fin.cast (List.length_ofFn) j)).1
    ⟨idx, (cs.1, posL, posR, cs.2.2.2.1, cs.2.2.2.2.1, (posW, yF))⟩
  else
    ⟨([], [], [], [], false, (⟨0, zero_mem_ZSpan _⟩, [], true, [], [])),
      (idCodePS, Fin.elim0, Fin.elim0, .const (pt 0), idCodePS, (Fin.elim0, 0))⟩

theorem decodePS_encodePS {k : ℝ} {u : Wall} {cs : CodedPassState} (h : InZSpan k u cs) :
    decodePS (encodePS k u cs) = cs := by
  rcases cs with ⟨F, ⟨wL, wR⟩, dn, past, fret, ⟨⟨bot, st⟩, yF⟩⟩
  simp only [encodePS, h, ↓reduceDIte, decodePS]
  refine Prod.ext rfl (Prod.ext ?_ (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl)))))
  · congr 1
    · refine List.ext_getElem (by simp) fun i hi1 hi2 => by simp [List.get_eq_getElem]
    · refine List.ext_getElem (by simp) fun i hi1 hi2 => by simp [List.get_eq_getElem]
  · congr 1
    refine List.ext_getElem (by simp) fun i hi1 hi2 => by simp [List.get_eq_getElem]

/-- Regular geometric domain `GoodState k s u` inside `PS_u k u` preserved a.s. by `stepKerPS`.
Pinched slit charts `c.chart` need NOT be globally injective on `closure half` nor uniquely
invertible at `pt 0` — ONLY uniquely invertible at `realPt s.opp.sign ∈ s.opp.physicalRay`
(disjoint from `c.past.trace`), while `yF = cs.2.2.2.2.2.2` is tracked explicitly! -/
def GoodState (k : ℝ) (s : Side) (u : Wall) (x : PS_u k u) : Prop :=
  let cs := decodePS x
  InZSpan k u cs ∧
  x = encodePS k u cs ∧
  cs.2.2.2.1.trace ⊆ closure half ∧
  (cs.2.2.1 = false →
    PassWordOK k s cs.2.1 ∧ DistinctNonzero cs.2.1 ∧
    (∀ z : N42_1ChartRead.K, cs.1 z ∈ closure half) ∧
    cs.1 ⟨pole, N1_1.pole_mem_closure_half⟩ = pole ∧
    cs.2.2.2.1.finish = cs.1 ⟨pt 0, N1_1.pt_mem_cl le_rfl⟩ ∧
    (let y₀ := cs.2.2.2.2.2.2
     (y₀ = 0 ∨ y₀ ∈ s.opp.ray) ∧
     (∀ m ∈ cs.2.1.atSide s.opp, |m.1| ≤ |y₀|) ∧
     cs.1 ⟨realPt y₀, N4_5J.realPt_mem_closure _⟩ = pt 0 ∧
     ∃ x₁ : ℝ,
      cs.1 ⟨realPt x₁, N4_5J.realPt_mem_closure _⟩ = realPt s.opp.sign ∧
      (∀ z : N42_1ChartRead.K, cs.1 z = realPt s.opp.sign → z = ⟨realPt x₁, N4_5J.realPt_mem_closure _⟩) ∧
      0 < s.opp.sign * (x₁ - y₀)) ∧
    (cs.2.1.sites s ∩ s.ray = ∅ →
      (canonRemConnect s cs.2.1 cs.2.2.2.2.2.2
        (s.opp.sign * (realInvOf (realPt s.opp.sign) cs.1 - cs.2.2.2.2.2.2))).valid)) ∧
  (cs.2.2.1 = true → cs.2.2.2.2.2.1.valid ∧
    ∀ z : N42_1ChartRead.K, cs.2.2.2.2.1 z ∈ closure half)

/-- Encoded 1-step Markov kernel on the Polish metric space `PS_u k u`. -/
def stepKerPS (k : ℝ) (s : Side) (u : Wall) (x : PS_u k u) : Measure (PS_u k u) :=
  (stepKer k s (decodePS x)).map (encodePS k u)

/-- Encoded `n`-step Markov kernel on `PS_u k u`. -/
def passKerPS (k : ℝ) (s : Side) (u : Wall) : ℕ → PS_u k u → Measure (PS_u k u)
  | 0, x => Measure.dirac x
  | n + 1, x => (passKerPS k s u n x).bind (stepKerPS k s u)

/-! ### 2. Borel measurability of `encodePS`, `decodePS`, `activePS`, `stepKerPS` -/

theorem measurable_wall_bottom : Measurable (Wall.bottom : Wall → ℝ) :=
  measurable_fst.comp (measurable_iff_comap_le.2 le_rfl)

theorem measurable_wall_steps : Measurable (Wall.steps : Wall → Marks) :=
  measurable_snd.comp (measurable_iff_comap_le.2 le_rfl)

theorem measurable_wall_mk : Measurable fun p : ℝ × Marks => Wall.mk p.1 p.2 := by
  show Measurable[_, MeasurableSpace.comap (fun w : Wall => (w.bottom, w.steps)) inferInstance] _
  exact measurable_iff_comap_le.2 (by rw [MeasurableSpace.comap_comp]; exact le_rfl)

theorem measurable_wall_of_eval {A : Type} [MeasurableSpace A] {f : A → Wall}
    (hb : Measurable fun a => (f a).bottom)
    (hg : ∀ i : ℕ, Measurable fun a => (f a).steps.getD i (0, 0))
    (hl : Measurable fun a => (f a).steps.length) :
    Measurable f := by
  have hs : Measurable fun a => (f a).steps := by
    have heq : (fun a => (f a).steps) = fun a => N42_1ListCode.decode ((f a).steps.length, fun i => (f a).steps.getD i (0, 0)) := by
      funext a; exact (N42_1ListCode.decode_code (0, 0) (f a).steps).symm
    rw [heq]; exact N42_1ListCode.measurable_decode.comp (hl.prodMk (measurable_pi_iff.2 hg))
  exact measurable_wall_mk.comp (hb.prodMk hs)

theorem measurable_word_atSide (s : Side) : Measurable fun w : Word => w.atSide s := by
  have hl : Measurable fun w : Word => w.left :=
    measurable_fst.comp (measurable_iff_comap_le.2 le_rfl)
  have hr : Measurable fun w : Word => w.right :=
    measurable_snd.comp (measurable_iff_comap_le.2 le_rfl)
  cases s; exact hl; exact hr

theorem measurable_list_cons {A : Type} [MeasurableSpace A] [Inhabited A] :
    Measurable fun p : A × List A => p.1 :: p.2 := by
  have heq : (fun p : A × List A => p.1 :: p.2) =
      fun p => N42_1ListCode.decode (p.2.length + 1, fun i =>
        match i with | 0 => p.1 | j + 1 => p.2.getD j default) := by
    funext ⟨x, xs⟩
    have h1 := N42_1ListCode.decode_code (default : A) (x :: xs)
    rw [← h1]; congr 1; ext i; cases i <;> rfl
  rw [heq]
  refine N42_1ListCode.measurable_decode.comp
    ((N42_1ListCode.measurable_length.comp measurable_snd |>.add measurable_const).prodMk
      (measurable_pi_iff.2 fun i => ?_))
  cases i with
  | zero => exact measurable_fst
  | succ j => exact (N42_1ListCode.measurable_getD default j).comp measurable_snd

theorem measurable_list_singleton {A : Type} [MeasurableSpace A] [Inhabited A] :
    Measurable fun a : A => ([a] : List A) :=
  measurable_list_cons.comp (measurable_id.prodMk measurable_const)

theorem measurable_list_reverse {A : Type} [MeasurableSpace A] [Inhabited A] :
    Measurable (List.reverse : List A → List A) := by
  refine measurable_of_fixed_length fun n => ?_
  have heq : (fun l : {l : List A // l.length = n} => l.1.reverse) =
      fun l => List.ofFn fun i : Fin n => l.1.getD (n - 1 - i.1) default := by
    funext ⟨l, hl⟩
    refine List.ext_getElem (by simp [hl]) fun i hi1 hi2 => ?_
    have hi : i < n := by simpa using hi2
    have hsub : n - 1 - i < l.length := by omega
    simp [List.getElem_reverse, hl, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hsub]
  rw [heq]
  exact N42_1ListCode.measurable_ofFn.comp (measurable_pi_iff.2 fun i =>
    (N42_1ListCode.measurable_getD default (n - 1 - i.1)).comp measurable_subtype_coe)

theorem measurable_list_drop {A : Type} [MeasurableSpace A] [Inhabited A] (k : ℕ) :
    Measurable (List.drop k : List A → List A) := by
  have heq : (List.drop k : List A → List A) =
      fun l => N42_1ListCode.decode (l.length - k, fun i => l.getD (i + k) default) := by
    funext l
    have h1 := N42_1ListCode.decode_code (default : A) (l.drop k)
    rw [← h1]; congr 1
    · simp
    · funext i
      by_cases hi : i + k < l.length
      · have hi' : i < (l.drop k).length := by simp; omega
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi', add_comm]
      · have hi' : ¬ i < (l.drop k).length := by simp; omega
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.1 hi), List.getElem?_eq_none (not_lt.1 hi')]
  rw [heq]
  exact N42_1ListCode.measurable_decode.comp
    ((N42_1ListCode.measurable_length.sub measurable_const).prodMk
      (measurable_pi_iff.2 fun i => N42_1ListCode.measurable_getD default (i + k)))

theorem measurable_list_append {A : Type} [MeasurableSpace A] [Inhabited A] :
    Measurable fun p : List A × List A => p.1 ++ p.2 := by
  have heq : (fun p : List A × List A => p.1 ++ p.2) =
      fun p => N42_1ListCode.decode (p.1.length + p.2.length, fun i =>
        if i < p.1.length then p.1.getD i default else p.2.getD (i - p.1.length) default) := by
    funext ⟨l₁, l₂⟩
    have h1 := N42_1ListCode.decode_code (default : A) (l₁ ++ l₂)
    rw [← h1]; congr 1
    · simp
    · funext i
      by_cases hi : i < l₁.length
      · have h12 : i < (l₁ ++ l₂).length := by simp; omega
        simp [hi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
          List.getElem?_eq_getElem h12, List.getElem_append_left hi]
      · simp only [hi, ↓reduceIte]
        by_cases hi2 : i - l₁.length < l₂.length
        · have h12 : i < (l₁ ++ l₂).length := by simp; omega
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2,
            List.getElem?_eq_getElem h12, List.getElem_append_right (not_lt.1 hi)]
        · have h12 : ¬ i < (l₁ ++ l₂).length := by simp; omega
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.1 hi2),
            List.getElem?_eq_none (not_lt.1 h12)]
  rw [heq]
  refine N42_1ListCode.measurable_decode.comp
    (((N42_1ListCode.measurable_length.comp measurable_fst).add
      (N42_1ListCode.measurable_length.comp measurable_snd)).prodMk
      (measurable_pi_iff.2 fun i => ?_))
  refine Measurable.ite (measurableSet_lt measurable_const (N42_1ListCode.measurable_length.comp measurable_fst))
    ((N42_1ListCode.measurable_getD default i).comp measurable_fst) ?_
  have hsub_m : Measurable fun p : List A × List A => i - p.1.length :=
    measurable_const.sub (N42_1ListCode.measurable_length.comp measurable_fst)
  have hget_m : Measurable fun q : ℕ × List A => q.2.getD q.1 default := by
    refine measurable_from_prod_countable_left fun k => N42_1ListCode.measurable_getD default k
  exact hget_m.comp (hsub_m.prodMk measurable_snd)

theorem measurable_list_filter {A : Type} [MeasurableSpace A] [Inhabited A]
    {P : A → Prop} [DecidablePred P] (hP : MeasurableSet {a : A | P a}) :
    Measurable fun l : List A => l.filter (fun a => decide (P a)) := by
  refine measurable_of_fixed_length fun n => ?_
  have hrec : ∀ k : ℕ, Measurable fun l : List A => (l.take k).filter (fun a => decide (P a)) := by
    intro k; induction k with
    | zero => simp; exact measurable_const
    | succ k ih =>
      have heq : (fun l : List A => (l.take (k + 1)).filter (fun a => decide (P a))) =
          fun l => if k < l.length then
            (if P (l.getD k default) then (l.take k).filter (fun a => decide (P a)) ++ [l.getD k default]
             else (l.take k).filter (fun a => decide (P a)))
          else (l.take k).filter (fun a => decide (P a)) := by
        funext l
        by_cases hk : k < l.length
        · rw [if_pos hk, List.take_succ, List.getElem?_eq_getElem hk, Option.toList_some, List.filter_append]
          have hget : l.getD k default = l[k] := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
          rw [hget]; by_cases hpk : P l[k] <;> simp [hpk]
        · rw [if_neg hk, List.take_of_length_le (not_lt.1 hk), List.take_of_length_le (by omega)]
      rw [heq]
      refine Measurable.ite (measurableSet_lt measurable_const N42_1ListCode.measurable_length)
        (Measurable.ite (hP.preimage (N42_1ListCode.measurable_getD default k))
          (measurable_list_append.comp (ih.prodMk (measurable_list_singleton.comp (N42_1ListCode.measurable_getD default k))))
          ih) ih
  exact ((hrec n).comp measurable_subtype_coe).congr fun ⟨l, hl⟩ => by simp [hl]

theorem measurable_list_filter_param {Q A : Type} [MeasurableSpace Q] [MeasurableSpace A] [Inhabited A]
    {P : Q → A → Prop} [∀ q, DecidablePred (P q)] (hP : MeasurableSet {p : Q × A | P p.1 p.2}) :
    Measurable fun p : Q × List A => p.2.filter (fun a => decide (P p.1 a)) := by
  rw [measurable_iff_comap_le]; intro S hS
  have heq : (fun p : Q × List A => p.2.filter (fun a => decide (P p.1 a))) ⁻¹' S =
      ⋃ n : ℕ, {p : Q × List A | p.2.length = n ∧ (p.2.take n).filter (fun a => decide (P p.1 a)) ∈ S} := by
    ext ⟨q, l⟩; simp only [mem_preimage, mem_iUnion, mem_setOf_eq]
    exact ⟨fun h => ⟨l.length, rfl, by simpa using h⟩, fun ⟨n, hn, h⟩ => by simpa [hn] using h⟩
  rw [heq]
  have hrec : ∀ k : ℕ, Measurable fun p : Q × List A => (p.2.take k).filter (fun a => decide (P p.1 a)) := by
    intro k; induction k with
    | zero => simp; exact measurable_const
    | succ k ih =>
      have heq' : (fun p : Q × List A => (p.2.take (k + 1)).filter (fun a => decide (P p.1 a))) =
          fun p => if k < p.2.length then
            (if P p.1 (p.2.getD k default) then (p.2.take k).filter (fun a => decide (P p.1 a)) ++ [p.2.getD k default]
             else (p.2.take k).filter (fun a => decide (P p.1 a)))
          else (p.2.take k).filter (fun a => decide (P p.1 a)) := by
        funext ⟨q, l⟩
        by_cases hk : k < l.length
        · rw [if_pos hk, List.take_succ, List.getElem?_eq_getElem hk, Option.toList_some, List.filter_append]
          have hget : l.getD k default = l[k] := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
          rw [hget]; by_cases hpk : P q l[k] <;> simp [hpk]
        · rw [if_neg hk, List.take_of_length_le (not_lt.1 hk), List.take_of_length_le (by omega)]
      rw [heq']
      refine Measurable.ite (measurableSet_lt measurable_const (N42_1ListCode.measurable_length.comp measurable_snd))
        (Measurable.ite (hP.preimage (measurable_fst.prodMk ((N42_1ListCode.measurable_getD default k).comp measurable_snd)))
          (measurable_list_append.comp (ih.prodMk (measurable_list_singleton.comp ((N42_1ListCode.measurable_getD default k).comp measurable_snd))))
          ih) ih
  exact MeasurableSet.iUnion fun n =>
    (measurableSet_eq_fun (N42_1ListCode.measurable_length.comp measurable_snd) measurable_const).inter ((hrec n) hS)

theorem measurable_list_map_param {Q A B : Type} [MeasurableSpace Q] [MeasurableSpace A] [MeasurableSpace B]
    [Inhabited A] [Inhabited B] (f : Q → A → B) (hf : Measurable fun p : Q × A => f p.1 p.2) :
    Measurable fun p : Q × List A => p.2.map (f p.1) := by
  have heq : (fun p : Q × List A => p.2.map (f p.1)) =
      fun p => N42_1ListCode.decode (p.2.length, fun i => f p.1 (p.2.getD i default)) := by
    funext ⟨q, l⟩
    have h1 := N42_1ListCode.decode_code (default : B) (l.map (f q))
    rw [← h1]
    refine List.ext_getElem (by simp [N42_1ListCode.decode]) fun i hi1 hi2 => ?_
    have hi : i < l.length := by simpa [N42_1ListCode.decode] using hi1
    simp [N42_1ListCode.decode, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  rw [heq]
  exact N42_1ListCode.measurable_decode.comp
    ((N42_1ListCode.measurable_length.comp measurable_snd).prodMk
      (measurable_pi_iff.2 fun i => hf.comp (measurable_fst.prodMk ((N42_1ListCode.measurable_getD default i).comp measurable_snd))))

theorem measurable_canonRemConnect (s : Side) :
    Measurable fun p : Word × ℝ × ℝ => canonRemConnect s p.1 p.2.1 p.2.2 := by
  have hbef_m : Measurable fun p : Word × ℝ × ℝ =>
      (p.1.atSide s.opp).reverse.filter (fun m => decide (m.1 ≠ p.2.1)) :=
    (measurable_list_filter_param (P := fun (y : ℝ) (m : ℝ × ℝ) => m.1 ≠ y)
      (measurableSet_eq_fun (measurable_fst.comp measurable_snd) measurable_fst).compl).comp
      ((measurable_fst.comp measurable_snd).prodMk (measurable_list_reverse.comp ((measurable_word_atSide s.opp).comp measurable_fst)))
  refine measurable_wall_of_eval ?_ ?_ ?_
  · have hbot_m : Measurable fun p : Word × ℝ × ℝ => (canonRemConnect s p.1 p.2.1 p.2.2).bottom := by
      unfold canonRemConnect
      refine Measurable.ite (measurableSet_eq_fun (measurable_fst.comp measurable_snd) measurable_const)
        (measurable_const.add ((N42_1WordReads.measurable_cum s).comp (measurable_const.prodMk measurable_fst))) ?_
      refine Measurable.neg ?_
      have hsum_m : Measurable fun l : List (ℝ × ℝ) => l.foldl (fun acc m => acc + m.2) 0 := by
        have heq : (fun l : List (ℝ × ℝ) => l.foldl (fun acc m => acc + m.2) 0) =
            fun l => ∑ i : Fin l.length, (l.get i).2 := by
          funext l
          have hgen : ∀ (a : ℝ) (xs : List (ℝ × ℝ)),
              xs.foldl (fun acc m => acc + m.2) a = a + ∑ i : Fin xs.length, (xs.get i).2 := by
            intro a xs; induction xs generalizing a with
            | nil => simp
            | cons x xs ih =>
              simp only [List.foldl_cons, ih (a + x.2), Fin.sum_univ_succ, List.get_eq_getElem,
                List.getElem_cons_zero, List.getElem_cons_succ]
              ring
          simpa using hgen 0 l
        rw [heq]
        refine measurable_of_fixed_length fun n => ?_
        refine Finset.measurable_sum Finset.univ fun i _ => ?_
        exact (measurable_snd.comp ((N42_1ListCode.measurable_getD (0, 0) i.1).comp measurable_subtype_coe)).congr
          fun l => by simp [List.get_eq_getElem, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (l.2 ▸ i.2)]
      exact hsum_m.comp hbef_m
    exact hbot_m
  · intro i
    unfold canonRemConnect
    refine Measurable.ite (measurableSet_eq_fun (measurable_fst.comp measurable_snd) measurable_const) measurable_const ?_
    exact (N42_1ListCode.measurable_getD (0, 0) i).comp
      (measurable_list_filter (measurableSet_eq_fun measurable_snd measurable_const).compl |>.comp
        (measurable_list_append.comp
          ((measurable_list_map_param
            (fun (q : ℝ × ℝ) (m : ℝ × ℝ) => (s.sign * (m.1 - q.1) / (if 0 < q.2 then q.2 else 1), m.2))
            (((measurable_const.mul ((measurable_fst.comp measurable_snd).sub (measurable_fst.comp measurable_fst))).div
              (Measurable.ite (measurableSet_lt measurable_const (measurable_snd.comp measurable_fst))
                (measurable_snd.comp measurable_fst) measurable_const)).prodMk (measurable_snd.comp measurable_snd))).comp
            (measurable_snd.prodMk (measurable_list_filter (measurableSet_eq_fun measurable_fst measurable_const).compl |>.comp hbef_m))).prodMk
          (measurable_list_singleton.comp
            (((measurable_const.mul (measurable_const.sub (measurable_fst.comp measurable_snd))).div
              (Measurable.ite (measurableSet_lt measurable_const (measurable_snd.comp measurable_snd))
                (measurable_snd.comp measurable_snd) measurable_const)).prodMk
              ((measurable_const.add ((N42_1WordReads.measurable_cum s).comp (measurable_const.prodMk measurable_fst))).add
                ((N42_1WordReads.measurable_cum s.opp).comp (measurable_const.prodMk measurable_fst)))))))
  · unfold canonRemConnect
    refine Measurable.ite (measurableSet_eq_fun (measurable_fst.comp measurable_snd) measurable_const) measurable_const ?_
    exact N42_1ListCode.measurable_length.comp
      (measurable_list_filter (measurableSet_eq_fun measurable_snd measurable_const).compl |>.comp
        (measurable_list_append.comp
          ((measurable_list_map_param
            (fun (q : ℝ × ℝ) (m : ℝ × ℝ) => (s.sign * (m.1 - q.1) / (if 0 < q.2 then q.2 else 1), m.2))
            (((measurable_const.mul ((measurable_fst.comp measurable_snd).sub (measurable_fst.comp measurable_fst))).div
              (Measurable.ite (measurableSet_lt measurable_const (measurable_snd.comp measurable_fst))
                (measurable_snd.comp measurable_fst) measurable_const)).prodMk (measurable_snd.comp measurable_snd))).comp
            (measurable_snd.prodMk (measurable_list_filter (measurableSet_eq_fun measurable_fst measurable_const).compl |>.comp hbef_m))).prodMk
          (measurable_list_singleton.comp
            (((measurable_const.mul (measurable_const.sub (measurable_fst.comp measurable_snd))).div
              (Measurable.ite (measurableSet_lt measurable_const (measurable_snd.comp measurable_snd))
                (measurable_snd.comp measurable_snd) measurable_const)).prodMk
              ((measurable_const.add ((N42_1WordReads.measurable_cum s).comp (measurable_const.prodMk measurable_fst))).add
                ((N42_1WordReads.measurable_cum s.opp).comp (measurable_const.prodMk measurable_fst)))))))

theorem measurable_canonRemActive (s : Side) (w : Word) (yF : ℝ) :
    Measurable fun p : C(N42_1ChartRead.K, Sph) × ℝ × ℝ => canonRemActive s w p.1 yF p.2.1 p.2.2 := by
  refine measurable_wall_of_eval ?_ ?_ ?_
  · unfold canonRemActive
    exact if hy : yF = 0 then by simp [hy]; exact measurable_const
    else by simp [hy]; exact measurable_const
  · intro i; unfold canonRemActive
    by_cases hy : yF = 0
    · simp [hy]; exact measurable_const
    · simp only [hy, ↓reduceIte]
      have hmap : Measurable fun p : C(N42_1ChartRead.K, Sph) × ℝ × ℝ =>
          (((w.atSide s.opp).reverse.filter fun m => decide (m.1 ≠ yF)).filter fun m => decide (m.1 ≠ 0)).map fun m =>
            (s.sign * (realInvOf (realPt m.1) p.1 - p.2.1) / (if 0 < p.2.2 then p.2.2 else 1), m.2) := by
        set l := ((w.atSide s.opp).reverse.filter fun m => decide (m.1 ≠ yF)).filter fun m => decide (m.1 ≠ 0)
        induction l with
        | nil => exact measurable_const
        | cons m ms ih =>
          simp only [List.map_cons]
          exact measurable_list_cons.comp
            ((((measurable_const.mul (((measurable_realInvOf (realPt m.1)).comp measurable_fst).sub
              (measurable_fst.comp measurable_snd))).div
              (Measurable.ite (measurableSet_lt measurable_const (measurable_snd.comp measurable_snd))
                (measurable_snd.comp measurable_snd) measurable_const)).prodMk measurable_const).prodMk ih)
      exact (N42_1ListCode.measurable_getD (0, 0) i).comp
        (measurable_list_filter (measurableSet_eq_fun measurable_snd measurable_const).compl |>.comp
          (measurable_list_append.comp (hmap.prodMk
            (measurable_list_singleton.comp
              (((measurable_const.mul (measurable_const.sub (measurable_fst.comp measurable_snd))).div
                (Measurable.ite (measurableSet_lt measurable_const (measurable_snd.comp measurable_snd))
                  (measurable_snd.comp measurable_snd) measurable_const)).prodMk measurable_const)))))
  · unfold canonRemActive
    by_cases hy : yF = 0
    · simp [hy]; exact measurable_const
    · simp only [hy, ↓reduceIte]
      have hmap : Measurable fun p : C(N42_1ChartRead.K, Sph) × ℝ × ℝ =>
          (((w.atSide s.opp).reverse.filter fun m => decide (m.1 ≠ yF)).filter fun m => decide (m.1 ≠ 0)).map fun m =>
            (s.sign * (realInvOf (realPt m.1) p.1 - p.2.1) / (if 0 < p.2.2 then p.2.2 else 1), m.2) := by
        set l := ((w.atSide s.opp).reverse.filter fun m => decide (m.1 ≠ yF)).filter fun m => decide (m.1 ≠ 0)
        induction l with
        | nil => exact measurable_const
        | cons m ms ih =>
          simp only [List.map_cons]
          exact measurable_list_cons.comp
            ((((measurable_const.mul (((measurable_realInvOf (realPt m.1)).comp measurable_fst).sub
              (measurable_fst.comp measurable_snd))).div
              (Measurable.ite (measurableSet_lt measurable_const (measurable_snd.comp measurable_snd))
                (measurable_snd.comp measurable_snd) measurable_const)).prodMk measurable_const).prodMk ih)
      exact N42_1ListCode.measurable_length.comp
        (measurable_list_filter (measurableSet_eq_fun measurable_snd measurable_const).compl |>.comp
          (measurable_list_append.comp (hmap.prodMk
            (measurable_list_singleton.comp
              (((measurable_const.mul (measurable_const.sub (measurable_fst.comp measurable_snd))).div
                (Measurable.ite (measurableSet_lt measurable_const (measurable_snd.comp measurable_snd))
                  (measurable_snd.comp measurable_snd) measurable_const)).prodMk measurable_const)))))

theorem measurable_activePS (k : ℝ) (s : Side) (cs : CodedPassState) :
    Measurable (activePS k s cs) := by
  unfold activePS
  have hd : Measurable fun a : Stage =>
      N42_1RecordOperations.mapCurve cs.1 (Curve.ofRaw (PathMeasurable.raw a)) :=
    N42_1RecordOperations.measurable_mapCurve.comp (measurable_const.prodMk PathMeasurable.measurable_path')
  have htop : MeasurableSet {a : Stage | a.life = ⊤} :=
    measurableSet_eq_fun PathMeasurable.measurable_life measurable_const
  refine Measurable.ite htop ?_ ?_
  · have hq : Measurable fun a : Stage =>
        N7_3Pocket.wallChartAt s.opp s.opp.sign (Curve.ofRaw (PathMeasurable.raw a)) :=
      (N7_3Pocket.measurable_wallChartAt s.opp s.opp.sign).comp PathMeasurable.measurable_path'
    have hg : Measurable fun a : Stage =>
        N42_1RecordOperations.compCode (cs.1, N7_3Pocket.wallChartAt s.opp s.opp.sign (Curve.ofRaw (PathMeasurable.raw a))) :=
      N42_1RecordOperations.measurable_compCode.comp (measurable_const.prodMk hq)
    have hy0 : Measurable fun a : Stage =>
        if cs.2.2.2.2.2.2 = 0 then (0 : ℝ) else realInvOf (realPt cs.2.2.2.2.2.2)
          (N7_3Pocket.wallChartAt s.opp s.opp.sign (Curve.ofRaw (PathMeasurable.raw a))) :=
      if h : cs.2.2.2.2.2.2 = 0 then by simp [h]; exact measurable_const
      else by simp [h]; exact (measurable_realInvOf (realPt cs.2.2.2.2.2.2)).comp hq
    have hx1 : Measurable fun a : Stage => realInvOf (realPt s.opp.sign) (N42_1RecordOperations.compCode (cs.1,
        N7_3Pocket.wallChartAt s.opp s.opp.sign (Curve.ofRaw (PathMeasurable.raw a)))) :=
      (measurable_realInvOf (realPt s.opp.sign)).comp hg
    exact measurable_const.prodMk (measurable_const.prodMk (measurable_const.prodMk
      ((CurveMeasCore.measurable_join.comp (measurable_const.prodMk hd)).prodMk
        (((measurable_canonNormAt s).comp (hg.prodMk hy0)).prodMk
          (((measurable_canonRemActive s cs.2.1 cs.2.2.2.2.2.2).comp (hq.prodMk (hy0.prodMk (measurable_const.mul (hx1.sub hy0))))).prodMk measurable_const)))))
  · have ht : Measurable fun a : Stage => a.life.toNNReal :=
      ENNReal.measurable_toNNReal.comp PathMeasurable.measurable_life
    have hzc : Measurable fun a : Stage => N42_1StageChartCode.chartCode a a.life.toNNReal :=
      N42_1StageChartCode.measurable_chartCode.comp (measurable_id.prodMk ht)
    have hw' : Measurable fun a : Stage => a.reword cs.2.1 a.life.toNNReal :=
      N7_3Base.measurable_reword_stage.comp ((measurable_id.prodMk measurable_const).prodMk ht)
    have hyF' : Measurable fun a : Stage =>
        if cs.2.2.2.2.2.2 = 0 then (((a.reword cs.2.1 a.life.toNNReal).atSide s.opp).getD 0 (0, 0)).1
        else realInvOf (realPt cs.2.2.2.2.2.2) (N42_1StageChartCode.chartCode a a.life.toNNReal) :=
      if h : cs.2.2.2.2.2.2 = 0 then by
        simp [h]; exact measurable_fst.comp ((N42_1ListCode.measurable_getD (0, 0) 0).comp ((measurable_word_atSide s.opp).comp hw'))
      else by
        simp [h]; exact (measurable_realInvOf (realPt cs.2.2.2.2.2.2)).comp hzc
    exact (N42_1RecordOperations.measurable_compCode.comp (measurable_const.prodMk hzc)).prodMk
      (hw'.prodMk (measurable_const.prodMk ((CurveMeasCore.measurable_join.comp (measurable_const.prodMk hd)).prodMk
        (measurable_const.prodMk (measurable_const.prodMk hyF')))))

theorem measurable_encodePS (k : ℝ) (u : Wall) : Measurable (encodePS k u) := by
  -- Since `PatIdx k u` is countable and open balls of radius `< 1` stay inside a single fiber `PatFiber k u p`,
  -- Borel measurability into `PS_u k u` is checked fiber-by-fiber on each `p : PatIdx k u`!
  rw [measurable_iff_comap_le]
  intro S hS
  -- Write `S = ⋃ p : PatIdx k u, (fun v => (⟨p, v⟩ : PS_u k u)) '' S_p` with Borel `S_p ⊆ PatFiber k u p`!
  have hS_split : encodePS k u ⁻¹' S = ⋃ p : PatIdx k u, {cs | (encodePS k u cs).idx = p ∧ encodePS k u cs ∈ S} := by
    ext cs; simp
  rw [hS_split]
  refine MeasurableSet.iUnion fun p => ?_
  have hfib_open : IsOpen {x : PS_u k u | x.idx = p} := by
    rw [Metric.isOpen_iff]; intro x hx
    exact ⟨1, one_pos, fun y hy => by
      by_contra hne
      have hne' : y.idx ≠ x.idx := by rw [hx]; exact hne
      rw [Metric.mem_ball, SigmaState.dist_eq_of_ne hne'] at hy; exact lt_irrefl 1 hy⟩
  let incl : PatFiber k u p → PS_u k u := fun v => ⟨p, v⟩
  have hincl_cont : Continuous incl := Metric.continuous_iff.2 fun v ε hε =>
    ⟨ε, hε, fun v' hv' => by
      show dist (⟨p, v'⟩ : PS_u k u) ⟨p, v⟩ < ε
      rw [SigmaState.dist_eq_of_eq rfl]; exact (min_le_right 1 _).trans_lt hv'⟩
  have hSp_m : MeasurableSet (incl ⁻¹' S) := hincl_cont.measurable hS
  -- On `{cs | (encodePS k u cs).idx = p}`, the fiber projection `cs ↦ val` is Borel measurable!
  have hinZ_m : MeasurableSet {cs : CodedPassState | InZSpan k u cs} := by
    have hZ_m : MeasurableSet (ZSpan (wallGens k u)) := (countable_ZSpan (wallGens k u)).measurableSet
    have hlist_m : MeasurableSet {l : List (ℝ × ℝ) | ∀ m ∈ l, m.2 ∈ ZSpan (wallGens k u)} := by
      have heq : {l : List (ℝ × ℝ) | ∀ m ∈ l, m.2 ∈ ZSpan (wallGens k u)} =
          ⋂ i : ℕ, ({l : List (ℝ × ℝ) | ¬ i < l.length} ∪ {l | (l.getD i (0, 0)).2 ∈ ZSpan (wallGens k u)}) := by
        ext l; simp only [mem_setOf_eq, mem_iInter, mem_union]
        constructor
        · intro h i; by_cases hi : i < l.length
          · right; have hm := List.get_mem l ⟨i, hi⟩
            simpa [List.get_eq_getElem, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] using h _ hm
          · left; exact hi
        · intro h m hm
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hm
          rcases h i with hnot | hmem
          · exact (hnot hi).elim
          · simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] using hmem
      rw [heq]
      refine MeasurableSet.iInter fun i =>
        ((measurableSet_lt measurable_const N42_1ListCode.measurable_length).compl).union
          (hZ_m.preimage (measurable_snd.comp (N42_1ListCode.measurable_getD (0, 0) i)))
    exact ((hlist_m.preimage ((measurable_word_atSide .left).comp (measurable_fst.comp measurable_snd))).inter
      (hlist_m.preimage ((measurable_word_atSide .right).comp (measurable_fst.comp measurable_snd)))).inter
      ((hZ_m.preimage (measurable_wall_bottom.comp (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))))))).inter
       (hlist_m.preimage (measurable_wall_steps.comp (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))))))))
  -- Measurability of `{cs | (encodePS k u cs).idx = p}`:
  have hidx_m : MeasurableSet {cs : CodedPassState | (encodePS k u cs).idx = p} := by
    let pDef : PatIdx k u := ([], [], [], [], false, (⟨0, zero_mem_ZSpan _⟩, [], true, [], []))
    have hyF_m : Measurable fun cs : CodedPassState => cs.2.2.2.2.2.2 :=
      measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))))
    have hrem_m : Measurable fun cs : CodedPassState => cs.2.2.2.2.2.1 :=
      measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))))
    have heq_in : {cs : CodedPassState | InZSpan k u cs ∧ (encodePS k u cs).idx = p} =
        {cs | InZSpan k u cs} ∩
        ({cs | cs.2.1.left.length = p.1.length ∧ ∀ i : Fin p.1.length, (cs.2.1.left.getD i.1 (0, 0)).2 = (p.1.get i : ℝ) ∧
            decide ((cs.2.1.left.getD i.1 (0, 0)).1 = 0) = p.2.2.1.getD i.1 false ∧
            decide ((cs.2.1.left.getD i.1 (0, 0)).1 = cs.2.2.2.2.2.2) = p.2.2.2.2.2.2.2.2.1.getD i.1 false} ∩
         {cs | cs.2.1.right.length = p.2.1.length ∧ ∀ j : Fin p.2.1.length, (cs.2.1.right.getD j.1 (0, 0)).2 = (p.2.1.get j : ℝ) ∧
            decide ((cs.2.1.right.getD j.1 (0, 0)).1 = 0) = p.2.2.2.1.getD j.1 false ∧
            decide ((cs.2.1.right.getD j.1 (0, 0)).1 = cs.2.2.2.2.2.2) = p.2.2.2.2.2.2.2.2.2.getD j.1 false} ∩
         {cs | p.2.2.1.length = p.1.length ∧ p.2.2.2.1.length = p.2.1.length ∧
            p.2.2.2.2.2.2.2.2.1.length = p.1.length ∧ p.2.2.2.2.2.2.2.2.2.length = p.2.1.length ∧
            cs.2.2.1 = p.2.2.2.2.1 ∧
            cs.2.2.2.2.2.1.bottom = (p.2.2.2.2.2.1 : ℝ) ∧ cs.2.2.2.2.2.1.steps.length = p.2.2.2.2.2.2.1.length ∧
            decide (cs.2.2.2.2.2.2 = 0) = p.2.2.2.2.2.2.2.1 ∧
            ∀ j : Fin p.2.2.2.2.2.2.1.length, (cs.2.2.2.2.2.1.steps.getD j.1 (0, 0)).2 = (p.2.2.2.2.2.2.1.get j : ℝ)}) := by
      ext cs; simp only [mem_setOf_eq, mem_inter_iff]
      constructor
      · rintro ⟨hZ, hidx⟩
        simp only [encodePS, hZ, ↓reduceDIte] at hidx
        have h1 := congrArg Prod.fst hidx
        have h2 := congrArg (fun q => q.2.1) hidx
        have h3 := congrArg (fun q => q.2.2.1) hidx
        have h4 := congrArg (fun q => q.2.2.2.1) hidx
        have h5 := congrArg (fun q => q.2.2.2.2.1) hidx
        have h6 := congrArg (fun q => q.2.2.2.2.2.1) hidx
        have h7 := congrArg (fun q => q.2.2.2.2.2.2.1) hidx
        have h8 := congrArg (fun q => q.2.2.2.2.2.2.2.1) hidx
        have h9 := congrArg (fun q => q.2.2.2.2.2.2.2.2.1) hidx
        have h10 := congrArg (fun q => q.2.2.2.2.2.2.2.2.2) hidx
        have hlenL : cs.2.1.left.length = p.1.length := by rw [← h1]; simp
        have hlenR : cs.2.1.right.length = p.2.1.length := by rw [← h2]; simp
        have hlenW : cs.2.2.2.2.2.1.steps.length = p.2.2.2.2.2.2.1.length := by rw [← h7]; simp
        refine ⟨hZ, ⟨⟨hlenL, fun i => ?_⟩, ⟨hlenR, fun j => ?_⟩⟩,
          by rw [← h3, ← h1]; simp, by rw [← h4, ← h2]; simp,
          by rw [← h9, ← h1]; simp, by rw [← h10, ← h2]; simp,
          h5, by exact congrArg Subtype.val h6, hlenW, h8, fun j => ?_⟩
        · have hiL : i.1 < cs.2.1.left.length := hlenL.symm ▸ i.2
          have hv := congrArg (fun l => l[i.1]?) h1
          have hz := congrArg (fun l => l[i.1]?) h3
          have heq := congrArg (fun l => l[i.1]?) h9
          simp only [List.getElem?_ofFn, hiL, ↓reduceDIte, List.getElem?_eq_getElem i.2, List.get_eq_getElem] at hv
          simp only [List.getElem?_map, List.getElem?_eq_getElem hiL, List.getElem?_eq_getElem (by rw [← h3]; simpa using hiL)] at hz
          simp only [List.getElem?_map, List.getElem?_eq_getElem hiL, List.getElem?_eq_getElem (by rw [← h9]; simpa using hiL)] at heq
          refine ⟨by simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiL] using congrArg Subtype.val (Option.some.inj hv),
            by simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiL, List.getElem?_eq_getElem (by rw [← h3]; simpa using hiL)] using Option.some.inj hz,
            by simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiL, List.getElem?_eq_getElem (by rw [← h9]; simpa using hiL)] using Option.some.inj heq⟩
        · have hjR : j.1 < cs.2.1.right.length := hlenR.symm ▸ j.2
          have hv := congrArg (fun l => l[j.1]?) h2
          have hz := congrArg (fun l => l[j.1]?) h4
          have heq := congrArg (fun l => l[j.1]?) h10
          simp only [List.getElem?_ofFn, hjR, ↓reduceDIte, List.getElem?_eq_getElem j.2, List.get_eq_getElem] at hv
          simp only [List.getElem?_map, List.getElem?_eq_getElem hjR, List.getElem?_eq_getElem (by rw [← h4]; simpa using hjR)] at hz
          simp only [List.getElem?_map, List.getElem?_eq_getElem hjR, List.getElem?_eq_getElem (by rw [← h10]; simpa using hjR)] at heq
          refine ⟨by simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjR] using congrArg Subtype.val (Option.some.inj hv),
            by simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjR, List.getElem?_eq_getElem (by rw [← h4]; simpa using hjR)] using Option.some.inj hz,
            by simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjR, List.getElem?_eq_getElem (by rw [← h10]; simpa using hjR)] using Option.some.inj heq⟩
        · have hjW : j.1 < cs.2.2.2.2.2.1.steps.length := hlenW.symm ▸ j.2
          have hv := congrArg (fun l => l[j.1]?) h7
          simp only [List.getElem?_ofFn, hjW, ↓reduceDIte, List.getElem?_eq_getElem j.2, List.get_eq_getElem] at hv
          simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjW] using congrArg Subtype.val (Option.some.inj hv)
      · rintro ⟨hZ, ⟨⟨hlenL, hL⟩, ⟨hlenR, hR⟩⟩, hzl, hzr, heql, heqr, hdn, hbot, hlenW, hzY, hW⟩
        refine ⟨hZ, ?_⟩
        simp only [encodePS, hZ, ↓reduceDIte]
        refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext hdn
          (Prod.ext (Subtype.ext hbot) (Prod.ext ?_ (Prod.ext hzY (Prod.ext ?_ ?_))))))))
        · refine List.ext_getElem (by simp [hlenL]) fun i hi1 hi2 => Subtype.ext ?_
          simpa [List.get_eq_getElem, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hlenL.symm ▸ hi2)] using (hL ⟨i, hi2⟩).1
        · refine List.ext_getElem (by simp [hlenR]) fun j hj1 hj2 => Subtype.ext ?_
          simpa [List.get_eq_getElem, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hlenR.symm ▸ hj2)] using (hR ⟨j, hj2⟩).1
        · refine List.ext_getElem (by simp [hlenL, hzl]) fun i hi1 hi2 => ?_
          have hiL : i < cs.2.1.left.length := by simpa using hi1
          have hiP : i < p.1.length := hlenL ▸ hiL
          simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiL, List.getElem?_eq_getElem hi2] using (hL ⟨i, hiP⟩).2.1
        · refine List.ext_getElem (by simp [hlenR, hzr]) fun j hj1 hj2 => ?_
          have hjR : j < cs.2.1.right.length := by simpa using hj1
          have hjP : j < p.2.1.length := hlenR ▸ hjR
          simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjR, List.getElem?_eq_getElem hj2] using (hR ⟨j, hjP⟩).2.1
        · refine List.ext_getElem (by simp [hlenW]) fun j hj1 hj2 => Subtype.ext ?_
          simpa [List.get_eq_getElem, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hlenW.symm ▸ hj2)] using hW ⟨j, hj2⟩
        · refine List.ext_getElem (by simp [hlenL, heql]) fun i hi1 hi2 => ?_
          have hiL : i < cs.2.1.left.length := by simpa using hi1
          have hiP : i < p.1.length := hlenL ▸ hiL
          simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiL, List.getElem?_eq_getElem hi2] using (hL ⟨i, hiP⟩).2.2
        · refine List.ext_getElem (by simp [hlenR, heqr]) fun j hj1 hj2 => ?_
          have hjR : j < cs.2.1.right.length := by simpa using hj1
          have hjP : j < p.2.1.length := hlenR ▸ hjR
          simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjR, List.getElem?_eq_getElem hj2] using (hR ⟨j, hjP⟩).2.2
    have hsplit_Z : {cs : CodedPassState | (encodePS k u cs).idx = p} =
        {cs | InZSpan k u cs ∧ (encodePS k u cs).idx = p} ∪
        {cs | ¬ InZSpan k u cs ∧ pDef = p} := by
      ext cs; simp only [mem_setOf_eq, mem_union]
      by_cases hZ : InZSpan k u cs
      · simp [hZ]
      · simp [hZ, encodePS, pDef]
    rw [hsplit_Z, heq_in]
    refine (hinZ_m.inter (((?_).inter (?_)).inter ?_)).union (hinZ_m.compl.inter (MeasurableSet.const _))
    · exact (measurableSet_eq_fun (N42_1ListCode.measurable_length.comp ((measurable_word_atSide .left).comp (measurable_fst.comp measurable_snd))) measurable_const).inter
        (MeasurableSet.iInter fun i : Fin p.1.length =>
          (measurableSet_eq_fun (measurable_snd.comp ((N42_1ListCode.measurable_getD (0, 0) i.1).comp ((measurable_word_atSide .left).comp (measurable_fst.comp measurable_snd)))) measurable_const).inter
          ((measurableSet_eq_fun ((Measurable.ite (measurableSet_eq_fun (measurable_fst.comp ((N42_1ListCode.measurable_getD (0, 0) i.1).comp ((measurable_word_atSide .left).comp (measurable_fst.comp measurable_snd)))) measurable_const) measurable_const measurable_const).congr fun cs => by
            by_cases h0 : (cs.2.1.left.getD i.1 (0, 0)).1 = 0 <;> simp [h0]) measurable_const).inter
          (measurableSet_eq_fun ((Measurable.ite (measurableSet_eq_fun (measurable_fst.comp ((N42_1ListCode.measurable_getD (0, 0) i.1).comp ((measurable_word_atSide .left).comp (measurable_fst.comp measurable_snd)))) hyF_m) measurable_const measurable_const).congr fun cs => by
            by_cases h0 : (cs.2.1.left.getD i.1 (0, 0)).1 = cs.2.2.2.2.2.2 <;> simp [h0]) measurable_const)))
    · exact (measurableSet_eq_fun (N42_1ListCode.measurable_length.comp ((measurable_word_atSide .right).comp (measurable_fst.comp measurable_snd))) measurable_const).inter
        (MeasurableSet.iInter fun j : Fin p.2.1.length =>
          (measurableSet_eq_fun (measurable_snd.comp ((N42_1ListCode.measurable_getD (0, 0) j.1).comp ((measurable_word_atSide .right).comp (measurable_fst.comp measurable_snd)))) measurable_const).inter
          ((measurableSet_eq_fun ((Measurable.ite (measurableSet_eq_fun (measurable_fst.comp ((N42_1ListCode.measurable_getD (0, 0) j.1).comp ((measurable_word_atSide .right).comp (measurable_fst.comp measurable_snd)))) measurable_const) measurable_const measurable_const).congr fun cs => by
            by_cases h0 : (cs.2.1.right.getD j.1 (0, 0)).1 = 0 <;> simp [h0]) measurable_const).inter
          (measurableSet_eq_fun ((Measurable.ite (measurableSet_eq_fun (measurable_fst.comp ((N42_1ListCode.measurable_getD (0, 0) j.1).comp ((measurable_word_atSide .right).comp (measurable_fst.comp measurable_snd)))) hyF_m) measurable_const measurable_const).congr fun cs => by
            by_cases h0 : (cs.2.1.right.getD j.1 (0, 0)).1 = cs.2.2.2.2.2.2 <;> simp [h0]) measurable_const)))
    · exact (MeasurableSet.const _).inter ((MeasurableSet.const _).inter ((MeasurableSet.const _).inter ((MeasurableSet.const _).inter
        ((measurableSet_eq_fun (measurable_fst.comp (measurable_snd.comp measurable_snd)) measurable_const).inter
        ((measurableSet_eq_fun (measurable_wall_bottom.comp hrem_m) measurable_const).inter
        ((measurableSet_eq_fun (N42_1ListCode.measurable_length.comp (measurable_wall_steps.comp hrem_m)) measurable_const).inter
        ((measurableSet_eq_fun ((Measurable.ite (measurableSet_eq_fun hyF_m measurable_const) measurable_const measurable_const).congr fun cs => by
            by_cases h0 : cs.2.2.2.2.2.2 = 0 <;> simp [h0]) measurable_const).inter
        (MeasurableSet.iInter fun j : Fin p.2.2.2.2.2.2.1.length =>
          measurableSet_eq_fun (measurable_snd.comp ((N42_1ListCode.measurable_getD (0, 0) j.1).comp (measurable_wall_steps.comp hrem_m))) measurable_const))))))))
  -- Measurable fiber reader `readFib p : CodedPassState → PatFiber k u p` matching `(encodePS cs).val` when `InZSpan ∧ idx = p`!
  let readFib : CodedPassState → PatFiber k u p := fun cs =>
    (cs.1,
     fun i : Fin p.1.length => (cs.2.1.left.getD i.1 (0, 0)).1,
     fun j : Fin p.2.1.length => (cs.2.1.right.getD j.1 (0, 0)).1,
     cs.2.2.2.1,
     cs.2.2.2.2.1,
     (fun j : Fin p.2.2.2.2.2.2.1.length => (cs.2.2.2.2.2.1.steps.getD j.1 (0, 0)).1, cs.2.2.2.2.2.2))
  have hread_m : Measurable readFib :=
    measurable_fst.prodMk
      ((measurable_pi_iff.2 fun i => measurable_fst.comp ((N42_1ListCode.measurable_getD (0, 0) i.1).comp
        ((measurable_word_atSide .left).comp (measurable_fst.comp measurable_snd)))).prodMk
      ((measurable_pi_iff.2 fun j => measurable_fst.comp ((N42_1ListCode.measurable_getD (0, 0) j.1).comp
        ((measurable_word_atSide .right).comp (measurable_fst.comp measurable_snd)))).prodMk
      ((measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))).prodMk
      ((measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))).prodMk
       ((measurable_pi_iff.2 fun j => measurable_fst.comp ((N42_1ListCode.measurable_getD (0, 0) j.1).comp
        (measurable_wall_steps.comp (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))))))).prodMk
        (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))))))))))
  let defPt : PS_u k u := ⟨([], [], [], [], false, (⟨0, zero_mem_ZSpan _⟩, [], true, [], [])),
      (idCodePS, Fin.elim0, Fin.elim0, .const (pt 0), idCodePS, (Fin.elim0, 0))⟩
  have heq_set : {cs : CodedPassState | (encodePS k u cs).idx = p ∧ encodePS k u cs ∈ S} =
      ({cs | InZSpan k u cs ∧ (encodePS k u cs).idx = p} ∩ readFib ⁻¹' (incl ⁻¹' S)) ∪
      ({cs | ¬ InZSpan k u cs ∧ (encodePS k u cs).idx = p} ∩ {cs | defPt ∈ S}) := by
    ext cs; simp only [mem_setOf_eq, mem_union, mem_inter_iff, mem_preimage]
    by_cases hZ : InZSpan k u cs
    · simp only [hZ, true_and, not_true_eq_false, false_and, or_false]
      constructor
      · rintro ⟨hidx, hS'⟩
        refine ⟨hidx, ?_⟩
        have hval : encodePS k u cs = incl (readFib cs) := by
          rcases h1 : encodePS k u cs with ⟨idx', v'⟩
          rw [h1] at hidx; dsimp only at hidx; subst hidx
          have hveq : v' = readFib cs := by
            have := h1; simp only [encodePS, hZ, ↓reduceDIte] at this
            cases this
            refine Prod.ext rfl (Prod.ext (funext fun i => ?_) (Prod.ext (funext fun j => ?_) (Prod.ext rfl (Prod.ext rfl (Prod.ext (funext fun j => ?_) rfl)))))
            · simp [readFib, List.get_eq_getElem, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using i.2)]
            · simp [readFib, List.get_eq_getElem, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using j.2)]
            · simp [readFib, List.get_eq_getElem, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using j.2)]
          rw [hveq]; rfl
        rwa [← hval]
      · rintro ⟨hidx, hS'⟩
        refine ⟨hidx, ?_⟩
        have hval : encodePS k u cs = incl (readFib cs) := by
          rcases h1 : encodePS k u cs with ⟨idx', v'⟩
          rw [h1] at hidx; dsimp only at hidx; subst hidx
          have hveq : v' = readFib cs := by
            have := h1; simp only [encodePS, hZ, ↓reduceDIte] at this
            cases this
            refine Prod.ext rfl (Prod.ext (funext fun i => ?_) (Prod.ext (funext fun j => ?_) (Prod.ext rfl (Prod.ext rfl (Prod.ext (funext fun j => ?_) rfl)))))
            · simp [readFib, List.get_eq_getElem, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using i.2)]
            · simp [readFib, List.get_eq_getElem, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using j.2)]
            · simp [readFib, List.get_eq_getElem, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using j.2)]
          rw [hveq]; rfl
        rwa [hval]
    · simp [hZ, encodePS, defPt]
  rw [heq_set]
  exact ((hinZ_m.inter hidx_m).inter (hread_m hSp_m)).union ((hinZ_m.compl.inter hidx_m).inter (MeasurableSet.const _))

theorem measurable_encodePS_active (k : ℝ) (s : Side) (u : Wall) (cs : CodedPassState) :
    Measurable fun a : Stage => encodePS k u (activePS k s cs a) :=
  (measurable_encodePS k u).comp (measurable_activePS k s cs)

theorem isProbabilityMeasure_stepKerPS {k : ℝ} (hk : ordinary k) (s : Side) (u : Wall)
    {x : PS_u k u} (hx : GoodState k s u x) :
    IsProbabilityMeasure (stepKerPS k s u x) := by
  unfold stepKerPS stepKer
  by_cases hd : (decodePS x).2.2.1 = true
  · simp only [hd, ↓reduceIte]; exact (Measure.isProbabilityMeasure_map_iff (measurable_encodePS k u).aemeasurable).2 inferInstance
  · have hnd : (decodePS x).2.2.1 = false := Bool.eq_false_iff.2 hd
    simp only [hnd, Bool.false_eq_true, ↓reduceIte]
    by_cases hr : (decodePS x).2.1.ready
    · simp only [hr, ↓reduceIte]
      haveI := StageLaw.isProbabilityMeasure_of_isStageLaw (N2_6.isStageLaw_stageLaw hk.1 hr.1)
      haveI := (Measure.isProbabilityMeasure_map_iff (measurable_activePS k s (decodePS x)).aemeasurable).2 inferInstance
      exact (Measure.isProbabilityMeasure_map_iff (measurable_encodePS k u).aemeasurable).2 inferInstance
    · simp only [hr, ↓reduceIte]
      exact (Measure.isProbabilityMeasure_map_iff (measurable_encodePS k u).aemeasurable).2 inferInstance

/-! ### 3. Deterministic convergence for `initPS`, `connectPS`, and `activePS` under `AlignAt` -/

theorem inZSpan_initPS {k : ℝ} (s : Side) {u v : Wall}
    (hb : v.bottom = u.bottom) (hs : v.steps.map Prod.snd = u.steps.map Prod.snd) :
    InZSpan k u (initPS k s v) := by
  have h1 : (1 : ℝ) ∈ ZSpan (wallGens k u) := get_mem_ZSpan _ ⟨0, by simp [wallGens]⟩
  have hav : avoid k ∈ ZSpan (wallGens k u) := get_mem_ZSpan _ ⟨1, by simp [wallGens]⟩
  have hbot : u.bottom ∈ ZSpan (wallGens k u) := get_mem_ZSpan _ ⟨2, by simp [wallGens]⟩
  have hst : ∀ m ∈ v.steps, m.2 ∈ ZSpan (wallGens k u) := fun m hm => by
    have hmem : m.2 ∈ u.steps.map Prod.snd := hs ▸ List.mem_map.2 ⟨m, hm, rfl⟩
    obtain ⟨j, hj, hje⟩ := List.mem_iff_getElem.1 hmem
    have hj' : j + 3 < (wallGens k u).length := by simp [wallGens]; omega
    have hget : (wallGens k u).get ⟨j + 3, hj'⟩ = m.2 := by
      simp [wallGens, List.get_eq_getElem, hje]
    exact hget ▸ get_mem_ZSpan _ ⟨j + 3, hj'⟩
  have hmarks : ∀ m ∈ (v.change fun x => -2 + x).marks s, m.2 ∈ ZSpan (wallGens k u) := fun m hm => by
    simp only [Wall.marks, Wall.change, List.mem_cons, List.mem_map] at hm
    rcases hm with rfl | ⟨p, hp, rfl⟩
    · show -2 + v.bottom ∈ ZSpan (wallGens k u)
      rw [hb, show (-2 : ℝ) + u.bottom = u.bottom - (1 + 1) by ring]
      exact sub_mem_ZSpan hbot (add_mem_ZSpan h1 h1)
    · exact hst p hp
  have hsing : ∀ m ∈ ([(0, avoid k)] : List (ℝ × ℝ)), m.2 ∈ ZSpan (wallGens k u) := fun m hm => by
    simp only [List.mem_singleton] at hm; rw [hm]; exact hav
  refine ⟨?_, ?_, hb.symm ▸ hbot, hst⟩
  · cases s <;> simpa [initPS, passWord] using ‹_›
  · cases s <;> simpa [initPS, passWord] using ‹_›

theorem tendsto_encodePS_initPS {k : ℝ} (hk : ordinary k) (s : Side)
    {u : Wall} {v : ℕ → Wall} (hm : WallMoving u v) :
    Tendsto (fun n => encodePS k u (initPS k s (v n))) atTop (𝓝 (encodePS k u (initPS k s u))) := by
  have hZu : InZSpan k u (initPS k s u) := inZSpan_initPS s rfl rfl
  have hZv : ∀ n, InZSpan k u (initPS k s (v n)) := fun n => inZSpan_initPS s (hm.2.1 n).2.1 (hm.2.1 n).2.2
  have hmovW := (movingWords_passWord (k := k) s hm).1
  have hidx : ∀ n, (encodePS k u (initPS k s (v n))).idx = (encodePS k u (initPS k s u)).idx := fun n => by
    simp only [encodePS, hZu, hZv n, ↓reduceDIte, initPS]
    have hL := hmovW.1 n .left
    have hR := hmovW.1 n .right
    have hlenL : (passWord k s (v n)).left.length = (passWord k s u).left.length := by
      have := congrArg List.length hL; simpa using this
    have hlenR : (passWord k s (v n)).right.length = (passWord k s u).right.length := by
      have := congrArg List.length hR; simpa using this
    have hlenW : (v n).steps.length = u.steps.length := by
      have := congrArg List.length (hm.2.1 n).2.2; simpa using this
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext rfl
      (Prod.ext (Subtype.ext (hm.2.1 n).2.1) (Prod.ext ?_ (Prod.ext rfl (Prod.ext ?_ ?_))))))))
    · refine List.ext_getElem (by simp [hlenL]) fun i hi1 hi2 => Subtype.ext ?_
      have := congrArg (fun l => l[i]?) hL
      simp only [List.getElem?_map, List.getElem?_eq_getElem (by simpa using hi1), List.getElem?_eq_getElem (by simpa using hi2)] at this
      simpa [List.get_eq_getElem] using Option.some.inj this
    · refine List.ext_getElem (by simp [hlenR]) fun j hj1 hj2 => Subtype.ext ?_
      have := congrArg (fun l => l[j]?) hR
      simp only [List.getElem?_map, List.getElem?_eq_getElem (by simpa using hj1), List.getElem?_eq_getElem (by simpa using hj2)] at this
      simpa [List.get_eq_getElem] using Option.some.inj this
    · refine List.ext_getElem (by simp [hlenL]) fun i hi1 hi2 => ?_
      have h1 := hmovW.2.1 n .left i
      simpa [position, Word.atSide, Side.select, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by simpa using hi1), List.getElem?_eq_getElem (by simpa using hi2)] using decide_eq_decide.2 h1.symm
    · refine List.ext_getElem (by simp [hlenR]) fun j hj1 hj2 => ?_
      have h1 := hmovW.2.1 n .right j
      simpa [position, Word.atSide, Side.select, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by simpa using hj1), List.getElem?_eq_getElem (by simpa using hj2)] using decide_eq_decide.2 h1.symm
    · refine List.ext_getElem (by simp [hlenW]) fun j hj1 hj2 => Subtype.ext ?_
      have := congrArg (fun l => l[j]?) (hm.2.1 n).2.2
      simp only [List.getElem?_map, List.getElem?_eq_getElem (by simpa using hj1), List.getElem?_eq_getElem (by simpa using hj2)] at this
      simpa [List.get_eq_getElem] using Option.some.inj this
    · refine List.ext_getElem (by simp [hlenL]) fun i hi1 hi2 => ?_
      have h1 := hmovW.2.1 n .left i
      simpa [position, Word.atSide, Side.select, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by simpa using hi1), List.getElem?_eq_getElem (by simpa using hi2)] using decide_eq_decide.2 h1.symm
    · refine List.ext_getElem (by simp [hlenR]) fun j hj1 hj2 => ?_
      have h1 := hmovW.2.1 n .right j
      simpa [position, Word.atSide, Side.select, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by simpa using hj1), List.getElem?_eq_getElem (by simpa using hj2)] using decide_eq_decide.2 h1.symm
  rw [SigmaState.tendsto_iff]
  refine ⟨Eventually.of_forall hidx, fun ε hε => ?_⟩
  -- Only the finite position tuples `posL, posR, posW` vary with `n`, and each coordinate converges by `hmovW.2.2` + `hm.2.2`!
  have htL : ∀ i : Fin (encodePS k u (initPS k s u)).idx.1.length,
      Tendsto (fun n => (hidx n ▸ (encodePS k u (initPS k s (v n))).val).2.1 i) atTop
        (𝓝 (encodePS k u (initPS k s u)).val.2.1 i) := fun i => by
    have h1 := hmovW.2.2 .left i.1
    have hi_u : i.1 < (passWord k s u).left.length := by simpa [encodePS, hZu, initPS] using i.2
    have heq_u : (encodePS k u (initPS k s u)).val.2.1 i = position (passWord k s u) .left i.1 := by
      simp [encodePS, hZu, initPS, position, Word.atSide, Side.select, List.get_eq_getElem,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_u]
    have heq_v : ∀ n, (hidx n ▸ (encodePS k u (initPS k s (v n))).val).2.1 i = position (passWord k s (v n)) .left i.1 := fun n => by
      have hi_v : i.1 < (passWord k s (v n)).left.length := by
        have := congrArg (fun p => p.1.length) (hidx n); simpa [encodePS, hZu, hZv n, initPS] using this.symm ▸ hi_u
      have hcast : (hidx n ▸ (encodePS k u (initPS k s (v n))).val).2.1 i =
          (encodePS k u (initPS k s (v n))).val.2.1 (Fin.cast (by rw [hidx n]) i) := by cases hidx n; rfl
      rw [hcast]
      simp [encodePS, hZv n, initPS, position, Word.atSide, Side.select, List.get_eq_getElem,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_v]
    simp only [heq_u, heq_v]; exact h1
  have htR : ∀ j : Fin (encodePS k u (initPS k s u)).idx.2.1.length,
      Tendsto (fun n => (hidx n ▸ (encodePS k u (initPS k s (v n))).val).2.2.1 j) atTop
        (𝓝 (encodePS k u (initPS k s u)).val.2.2.1 j) := fun j => by
    have h1 := hmovW.2.2 .right j.1
    have hj_u : j.1 < (passWord k s u).right.length := by simpa [encodePS, hZu, initPS] using j.2
    have heq_u : (encodePS k u (initPS k s u)).val.2.2.1 j = position (passWord k s u) .right j.1 := by
      simp [encodePS, hZu, initPS, position, Word.atSide, Side.select, List.get_eq_getElem,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_u]
    have heq_v : ∀ n, (hidx n ▸ (encodePS k u (initPS k s (v n))).val).2.2.1 j = position (passWord k s (v n)) .right j.1 := fun n => by
      have hj_v : j.1 < (passWord k s (v n)).right.length := by
        have := congrArg (fun p => p.2.1.length) (hidx n); simpa [encodePS, hZu, hZv n, initPS] using this.symm ▸ hj_u
      have hcast : (hidx n ▸ (encodePS k u (initPS k s (v n))).val).2.2.1 j =
          (encodePS k u (initPS k s (v n))).val.2.2.1 (Fin.cast (by rw [hidx n]) j) := by cases hidx n; rfl
      rw [hcast]
      simp [encodePS, hZv n, initPS, position, Word.atSide, Side.select, List.get_eq_getElem,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_v]
    simp only [heq_u, heq_v]; exact h1
  have htW : ∀ j : Fin (encodePS k u (initPS k s u)).idx.2.2.2.2.2.2.1.length,
      Tendsto (fun n => (hidx n ▸ (encodePS k u (initPS k s (v n))).val).2.2.2.2.2.1 j) atTop
        (𝓝 (encodePS k u (initPS k s u)).val.2.2.2.2.2.1 j) := fun j => by
    have hj_u : j.1 < u.steps.length := by simpa [encodePS, hZu, initPS] using j.2
    have heq_u : (encodePS k u (initPS k s u)).val.2.2.2.2.2.1 j = (u.steps.getD j.1 (0, 0)).1 := by
      simp [encodePS, hZu, initPS, List.get_eq_getElem, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_u]
    have heq_v : ∀ n, (hidx n ▸ (encodePS k u (initPS k s (v n))).val).2.2.2.2.2.1 j = ((v n).steps.getD j.1 (0, 0)).1 := fun n => by
      have hj_v : j.1 < (v n).steps.length := by
        have := congrArg (fun p => p.2.2.2.2.2.2.1.length) (hidx n); simpa [encodePS, hZu, hZv n, initPS] using this.symm ▸ hj_u
      have hcast : (hidx n ▸ (encodePS k u (initPS k s (v n))).val).2.2.2.2.2.1 j =
          (encodePS k u (initPS k s (v n))).val.2.2.2.2.2.1 (Fin.cast (by rw [hidx n]) j) := by cases hidx n; rfl
      rw [hcast]
      simp [encodePS, hZv n, initPS, List.get_eq_getElem, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_v]
    simp only [heq_u, heq_v]; exact hm.2.2 j.1
  have hfib : Tendsto (fun n => hidx n ▸ (encodePS k u (initPS k s (v n))).val) atTop
      (𝓝 (encodePS k u (initPS k s u)).val) := by
    refine Tendsto.prodMk_nhds ?_ (Tendsto.prodMk_nhds (tendsto_pi_nhds.2 htL)
      (Tendsto.prodMk_nhds (tendsto_pi_nhds.2 htR) (Tendsto.prodMk_nhds ?_
        (Tendsto.prodMk_nhds ?_ (Tendsto.prodMk_nhds (tendsto_pi_nhds.2 htW) ?_)))))
    · exact tendsto_const_nhds.congr fun n => by cases hidx n; simp [encodePS, hZu, hZv n, initPS]
    · exact tendsto_const_nhds.congr fun n => by cases hidx n; simp [encodePS, hZu, hZv n, initPS]
    · exact tendsto_const_nhds.congr fun n => by cases hidx n; simp [encodePS, hZu, hZv n, initPS]
    · exact tendsto_const_nhds.congr fun n => by cases hidx n; simp [encodePS, hZu, hZv n, initPS]
  exact (Metric.tendsto_atTop.1 hfib ε hε) |> fun ⟨N, hN⟩ =>
    eventually_atTop.2 ⟨N, fun n hn => ⟨hidx n, hN n hn⟩⟩

/-- General coordinatewise convergence criterion into the Polish metric space `PS_u k u`! -/
theorem encodePS_tendsto_of_coords {k : ℝ} {u : Wall} {cs : ℕ → CodedPassState} {cs₀ : CodedPassState}
    (hZ₀ : InZSpan k u cs₀) (hZn : ∀ᶠ n in atTop, InZSpan k u (cs n))
    (hdone : ∀ᶠ n in atTop, (cs n).2.2.1 = cs₀.2.2.1)
    (hwpat : ∀ᶠ n in atTop, wordPat (cs n).2.1 = wordPat cs₀.2.1)
    (hbot : ∀ᶠ n in atTop, (cs n).2.2.2.2.2.1.bottom = cs₀.2.2.2.2.2.1.bottom)
    (hwst : ∀ᶠ n in atTop, (cs n).2.2.2.2.2.1.steps.map Prod.snd = cs₀.2.2.2.2.2.1.steps.map Prod.snd)
    (hzY : ∀ᶠ n in atTop, decide ((cs n).2.2.2.2.2.2 = 0) = decide (cs₀.2.2.2.2.2.2 = 0))
    (heqYL : ∀ᶠ n in atTop, (cs n).2.1.left.map (fun m => decide (m.1 = (cs n).2.2.2.2.2.2)) =
      cs₀.2.1.left.map (fun m => decide (m.1 = cs₀.2.2.2.2.2.2)))
    (heqYR : ∀ᶠ n in atTop, (cs n).2.1.right.map (fun m => decide (m.1 = (cs n).2.2.2.2.2.2)) =
      cs₀.2.1.right.map (fun m => decide (m.1 = cs₀.2.2.2.2.2.2)))
    (hF : Tendsto (fun n => (cs n).1) atTop (𝓝 cs₀.1))
    (hpos : ∀ s' i, Tendsto (fun n => position (cs n).2.1 s' i) atTop (𝓝 (position cs₀.2.1 s' i)))
    (hpast : Tendsto (fun n => (cs n).2.2.2.1) atTop (𝓝 cs₀.2.2.2.1))
    (hfret : Tendsto (fun n => (cs n).2.2.2.2.1) atTop (𝓝 cs₀.2.2.2.2.1))
    (hWpos : ∀ j, Tendsto (fun n => ((cs n).2.2.2.2.2.1.steps.getD j (0, 0)).1) atTop
      (𝓝 (cs₀.2.2.2.2.2.1.steps.getD j (0, 0)).1))
    (hyF : Tendsto (fun n => (cs n).2.2.2.2.2.2) atTop (𝓝 cs₀.2.2.2.2.2.2)) :
    Tendsto (fun n => encodePS k u (cs n)) atTop (𝓝 (encodePS k u cs₀)) := by
  have hev_idx : ∀ᶠ n in atTop, (encodePS k u (cs n)).idx = (encodePS k u cs₀).idx := by
    filter_upwards [hZn, hdone, hwpat, hbot, hwst, hzY, heqYL, heqYR] with n hZ hd hp hb hs hzy heql heqr
    simp only [encodePS, hZ₀, hZ, ↓reduceDIte]
    have hL := congrArg Prod.fst hp
    have hR := congrArg (fun p => p.2.1) hp
    have hzL := congrArg (fun p => p.2.2.1) hp
    have hzR := congrArg (fun p => p.2.2.2) hp
    have hlenL : (cs n).2.1.left.length = cs₀.2.1.left.length := by have := congrArg List.length hL; simpa using this
    have hlenR : (cs n).2.1.right.length = cs₀.2.1.right.length := by have := congrArg List.length hR; simpa using this
    have hlenW : (cs n).2.2.2.2.2.1.steps.length = cs₀.2.2.2.2.2.1.steps.length := by have := congrArg List.length hs; simpa using this
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext hzL (Prod.ext hzR (Prod.ext hd
      (Prod.ext (Subtype.ext hb) (Prod.ext ?_ (Prod.ext hzy (Prod.ext heql heqr))))))))
    · refine List.ext_getElem (by simp [hlenL]) fun i hi1 hi2 => Subtype.ext ?_
      have := congrArg (fun l => l[i]?) hL
      simp only [List.getElem?_map, List.getElem?_eq_getElem (by simpa using hi1), List.getElem?_eq_getElem (by simpa using hi2)] at this
      simpa [List.get_eq_getElem] using Option.some.inj this
    · refine List.ext_getElem (by simp [hlenR]) fun j hj1 hj2 => Subtype.ext ?_
      have := congrArg (fun l => l[j]?) hR
      simp only [List.getElem?_map, List.getElem?_eq_getElem (by simpa using hj1), List.getElem?_eq_getElem (by simpa using hj2)] at this
      simpa [List.get_eq_getElem] using Option.some.inj this
    · refine List.ext_getElem (by simp [hlenW]) fun j hj1 hj2 => Subtype.ext ?_
      have := congrArg (fun l => l[j]?) hs
      simp only [List.getElem?_map, List.getElem?_eq_getElem (by simpa using hj1), List.getElem?_eq_getElem (by simpa using hj2)] at this
      simpa [List.get_eq_getElem] using Option.some.inj this
  rw [SigmaState.tendsto_iff]
  refine ⟨hev_idx, fun ε hε => ?_⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hev_idx.and hZn)
  let fibN : ℕ → PatFiber k u (encodePS k u cs₀).idx := fun m =>
    (hN₀ (m + N₀) (Nat.le_add_left N₀ m)).1 ▸ (encodePS k u (cs (m + N₀))).val
  have hfib_tend : Tendsto fibN atTop (𝓝 (encodePS k u cs₀).val) := by
    have hF' : Tendsto (fun m => (fibN m).1) atTop (𝓝 (encodePS k u cs₀).val.1) := by
      have h1 := hF.comp (tendsto_add_atTop_nat N₀)
      refine h1.congr fun m => ?_
      obtain ⟨hi, hZ⟩ := hN₀ (m + N₀) (Nat.le_add_left N₀ m)
      have hc : (fibN m).1 = (encodePS k u (cs (m + N₀))).val.1 := by dsimp only [fibN]; cases hi; rfl
      rw [hc]; simp [encodePS, hZ, hZ₀]
    have hpast' : Tendsto (fun m => (fibN m).2.2.2.1) atTop (𝓝 (encodePS k u cs₀).val.2.2.2.1) := by
      have h1 := hpast.comp (tendsto_add_atTop_nat N₀)
      refine h1.congr fun m => ?_
      obtain ⟨hi, hZ⟩ := hN₀ (m + N₀) (Nat.le_add_left N₀ m)
      have hc : (fibN m).2.2.2.1 = (encodePS k u (cs (m + N₀))).val.2.2.2.1 := by dsimp only [fibN]; cases hi; rfl
      rw [hc]; simp [encodePS, hZ, hZ₀]
    have hfret' : Tendsto (fun m => (fibN m).2.2.2.2.1) atTop (𝓝 (encodePS k u cs₀).val.2.2.2.2.1) := by
      have h1 := hfret.comp (tendsto_add_atTop_nat N₀)
      refine h1.congr fun m => ?_
      obtain ⟨hi, hZ⟩ := hN₀ (m + N₀) (Nat.le_add_left N₀ m)
      have hc : (fibN m).2.2.2.2.1 = (encodePS k u (cs (m + N₀))).val.2.2.2.2.1 := by dsimp only [fibN]; cases hi; rfl
      rw [hc]; simp [encodePS, hZ, hZ₀]
    have hyF' : Tendsto (fun m => (fibN m).2.2.2.2.2.2) atTop (𝓝 (encodePS k u cs₀).val.2.2.2.2.2.2) := by
      have h1 := hyF.comp (tendsto_add_atTop_nat N₀)
      refine h1.congr fun m => ?_
      obtain ⟨hi, hZ⟩ := hN₀ (m + N₀) (Nat.le_add_left N₀ m)
      have hc : (fibN m).2.2.2.2.2.2 = (encodePS k u (cs (m + N₀))).val.2.2.2.2.2.2 := by dsimp only [fibN]; cases hi; rfl
      rw [hc]; simp [encodePS, hZ, hZ₀]
    have hL' : ∀ i : Fin (encodePS k u cs₀).idx.1.length,
        Tendsto (fun m => (fibN m).2.1 i) atTop (𝓝 (encodePS k u cs₀).val.2.1 i) := fun i => by
      have hi0 : i.1 < cs₀.2.1.left.length := by simpa [encodePS, hZ₀] using i.2
      have h1 := (hpos .left i.1).comp (tendsto_add_atTop_nat N₀)
      have heq0 : (encodePS k u cs₀).val.2.1 i = position cs₀.2.1 .left i.1 := by
        simp [encodePS, hZ₀, position, Word.atSide, Side.select, List.get_eq_getElem,
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi0]
      rw [heq0]; refine h1.congr fun m => ?_
      obtain ⟨hi, hZ⟩ := hN₀ (m + N₀) (Nat.le_add_left N₀ m)
      have hin : i.1 < (cs (m + N₀)).2.1.left.length := by
        have := congrArg (fun p => p.1.length) hi; simpa [encodePS, hZ₀, hZ] using this.symm ▸ hi0
      have hc : (fibN m).2.1 i = (encodePS k u (cs (m + N₀))).val.2.1 (Fin.cast (by rw [hi]) i) := by
        dsimp only [fibN]; cases hi; rfl
      rw [hc]; simp [encodePS, hZ, position, Word.atSide, Side.select, List.get_eq_getElem,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hin]
    have hR' : ∀ j : Fin (encodePS k u cs₀).idx.2.1.length,
        Tendsto (fun m => (fibN m).2.2.1 j) atTop (𝓝 (encodePS k u cs₀).val.2.2.1 j) := fun j => by
      have hj0 : j.1 < cs₀.2.1.right.length := by simpa [encodePS, hZ₀] using j.2
      have h1 := (hpos .right j.1).comp (tendsto_add_atTop_nat N₀)
      have heq0 : (encodePS k u cs₀).val.2.2.1 j = position cs₀.2.1 .right j.1 := by
        simp [encodePS, hZ₀, position, Word.atSide, Side.select, List.get_eq_getElem,
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj0]
      rw [heq0]; refine h1.congr fun m => ?_
      obtain ⟨hi, hZ⟩ := hN₀ (m + N₀) (Nat.le_add_left N₀ m)
      have hjn : j.1 < (cs (m + N₀)).2.1.right.length := by
        have := congrArg (fun p => p.2.1.length) hi; simpa [encodePS, hZ₀, hZ] using this.symm ▸ hj0
      have hc : (fibN m).2.2.1 j = (encodePS k u (cs (m + N₀))).val.2.2.1 (Fin.cast (by rw [hi]) j) := by
        dsimp only [fibN]; cases hi; rfl
      rw [hc]; simp [encodePS, hZ, position, Word.atSide, Side.select, List.get_eq_getElem,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjn]
    have hW' : ∀ j : Fin (encodePS k u cs₀).idx.2.2.2.2.2.2.1.length,
        Tendsto (fun m => (fibN m).2.2.2.2.2.1 j) atTop (𝓝 (encodePS k u cs₀).val.2.2.2.2.2.1 j) := fun j => by
      have hj0 : j.1 < cs₀.2.2.2.2.2.1.steps.length := by simpa [encodePS, hZ₀] using j.2
      have h1 := (hWpos j.1).comp (tendsto_add_atTop_nat N₀)
      have heq0 : (encodePS k u cs₀).val.2.2.2.2.2.1 j = (cs₀.2.2.2.2.2.1.steps.getD j.1 (0, 0)).1 := by
        simp [encodePS, hZ₀, List.get_eq_getElem, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj0]
      rw [heq0]; refine h1.congr fun m => ?_
      obtain ⟨hi, hZ⟩ := hN₀ (m + N₀) (Nat.le_add_left N₀ m)
      have hjn : j.1 < (cs (m + N₀)).2.2.2.2.2.1.steps.length := by
        have := congrArg (fun p => p.2.2.2.2.2.2.1.length) hi; simpa [encodePS, hZ₀, hZ] using this.symm ▸ hj0
      have hc : (fibN m).2.2.2.2.2.1 j = (encodePS k u (cs (m + N₀))).val.2.2.2.2.2.1 (Fin.cast (by rw [hi]) j) := by
        dsimp only [fibN]; cases hi; rfl
      rw [hc]; simp [encodePS, hZ, List.get_eq_getElem, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjn]
    exact Tendsto.prodMk_nhds hF' (Tendsto.prodMk_nhds (tendsto_pi_nhds.2 hL')
      (Tendsto.prodMk_nhds (tendsto_pi_nhds.2 hR') (Tendsto.prodMk_nhds hpast'
        (Tendsto.prodMk_nhds hfret' (Tendsto.prodMk_nhds (tendsto_pi_nhds.2 hW') hyF')))))
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.1 hfib_tend ε hε
  refine eventually_atTop.2 ⟨N₁ + N₀, fun n hn => ?_⟩
  have hn0 : n ≥ N₀ := (Nat.le_add_left N₀ N₁).trans hn
  have hsub : n - N₀ + N₀ = n := Nat.sub_add_cancel hn0
  refine ⟨(hN₀ n hn0).1, ?_⟩
  have h1 := hN₁ (n - N₀) (by omega)
  dsimp only [fibN] at h1
  simpa only [hsub] using h1

/-- `InZSpan` is preserved by `canonRemConnect` and `canonRemActive`! -/
theorem inZSpan_canonRemConnect {k : ℝ} {u : Wall} (s : Side) {w : Word}
    (hL : ∀ m ∈ w.left, m.2 ∈ ZSpan (wallGens k u)) (hR : ∀ m ∈ w.right, m.2 ∈ ZSpan (wallGens k u))
    (y₀ lam : ℝ) :
    (canonRemConnect s w y₀ lam).bottom ∈ ZSpan (wallGens k u) ∧
    ∀ m ∈ (canonRemConnect s w y₀ lam).steps, m.2 ∈ ZSpan (wallGens k u) := by
  have h1 : (1 : ℝ) ∈ ZSpan (wallGens k u) := get_mem_ZSpan _ ⟨0, by simp [wallGens]⟩
  have h2 : (2 : ℝ) ∈ ZSpan (wallGens k u) := by rw [show (2 : ℝ) = 1 + 1 by ring]; exact add_mem_ZSpan h1 h1
  have hside : ∀ d : Side, ∀ m ∈ w.atSide d, m.2 ∈ ZSpan (wallGens k u) := fun d m hm => by
    cases d; exact hL m hm; exact hR m hm
  have hcum0 : ∀ d : Side, w.cum d 0 ∈ ZSpan (wallGens k u) := fun d => by
    unfold Word.cum; refine sum_mem_ZSpan fun i _ => ?_
    split_ifs; exact hside d _ (List.get_mem _ i); exact zero_mem_ZSpan _
  unfold canonRemConnect; split_ifs with hy
  · exact ⟨add_mem_ZSpan h2 (hcum0 s), fun m hm => by simp at hm⟩
  · refine ⟨neg_mem_ZSpan (foldl_add_mem_ZSpan (zero_mem_ZSpan _) fun m hm =>
        hside s.opp m (List.mem_reverse.1 (List.mem_filter.1 hm).1)), fun m hm => ?_⟩
    have hm1 := (List.mem_filter.1 hm).1
    rw [List.mem_append] at hm1
    rcases hm1 with hmap | hsing
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hmap
      exact hside s.opp p (List.mem_reverse.1 (List.mem_filter.1 (List.mem_filter.1 hp).1).1)
    · rw [List.mem_singleton] at hsing; rw [hsing]
      exact add_mem_ZSpan (add_mem_ZSpan h2 (hcum0 s)) (hcum0 s.opp)

theorem inZSpan_canonRemActive {k : ℝ} {u : Wall} (s : Side) {w : Word}
    (hL : ∀ m ∈ w.left, m.2 ∈ ZSpan (wallGens k u)) (hR : ∀ m ∈ w.right, m.2 ∈ ZSpan (wallGens k u))
    (q : C(N42_1ChartRead.K, Sph)) (yF y₀ lam : ℝ) :
    (canonRemActive s w q yF y₀ lam).bottom ∈ ZSpan (wallGens k u) ∧
    ∀ m ∈ (canonRemActive s w q yF y₀ lam).steps, m.2 ∈ ZSpan (wallGens k u) := by
  have hside : ∀ d : Side, ∀ m ∈ w.atSide d, m.2 ∈ ZSpan (wallGens k u) := fun d m hm => by
    cases d; exact hL m hm; exact hR m hm
  have hcum0 : ∀ d : Side, w.cum d 0 ∈ ZSpan (wallGens k u) := fun d => by
    unfold Word.cum; refine sum_mem_ZSpan fun i _ => ?_
    split_ifs; exact hside d _ (List.get_mem _ i); exact zero_mem_ZSpan _
  unfold canonRemActive; split_ifs with hy
  · exact ⟨zero_mem_ZSpan _, fun m hm => by simp at hm⟩
  · refine ⟨neg_mem_ZSpan (foldl_add_mem_ZSpan (zero_mem_ZSpan _) fun m hm =>
        hside s.opp m (List.mem_reverse.1 (List.mem_filter.1 hm).1)), fun m hm => ?_⟩
    have hm1 := (List.mem_filter.1 hm).1
    rw [List.mem_append] at hm1
    rcases hm1 with hmap | hsing
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hmap
      exact hside s.opp p (List.mem_reverse.1 (List.mem_filter.1 (List.mem_filter.1 hp).1).1)
    · rw [List.mem_singleton] at hsing; rw [hsing]; exact hcum0 s.opp

/-- `InZSpan` is preserved by `a.reword w t` (since `reword` preserves all weights identically)! -/
theorem inZSpan_reword {k : ℝ} {u : Wall} {w : Word}
    (hL : ∀ m ∈ w.left, m.2 ∈ ZSpan (wallGens k u)) (hR : ∀ m ∈ w.right, m.2 ∈ ZSpan (wallGens k u))
    (a : Stage) (t : ℝ≥0) :
    (∀ m ∈ (a.reword w t).left, m.2 ∈ ZSpan (wallGens k u)) ∧
    (∀ m ∈ (a.reword w t).right, m.2 ∈ ZSpan (wallGens k u)) := by
  refine ⟨fun m hm => ?_, fun m hm => ?_⟩
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hm; exact hL _ (List.get_mem _ i)
  · obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hm; exact hR _ (List.get_mem _ j)

theorem inZSpan_activePS {k : ℝ} {u : Wall} (s : Side) {cs : CodedPassState} (hZ : InZSpan k u cs) (a : Stage) :
    InZSpan k u (activePS k s cs a) := by
  unfold activePS; split_ifs with htop
  · obtain ⟨hb, hs⟩ := inZSpan_canonRemActive s hZ.1 hZ.2.1 _ _ _ _
    exact ⟨hZ.1, hZ.2.1, hb, hs⟩
  · obtain ⟨hL, hR⟩ := inZSpan_reword hZ.1 hZ.2.1 a a.life.toNNReal
    exact ⟨hL, hR, hZ.2.2.1, hZ.2.2.2⟩

/-- `InZSpan` is preserved by `w.atNewRoot k x` (every `Steps.word` weight is a jump/level of `w.heights k / sleLambda k`,
which is a `ℤ`-linear combination of `1` and weights of `w`!). -/
theorem inZSpan_atNewRoot {k : ℝ} (hk : ordinary k) {u : Wall} {w : Word}
    (hw : w.ordered)
    (hL : ∀ m ∈ w.left, m.2 ∈ ZSpan (wallGens k u)) (hR : ∀ m ∈ w.right, m.2 ∈ ZSpan (wallGens k u))
    (x : ℝ) :
    (∀ m ∈ (w.atNewRoot k x).left, m.2 ∈ ZSpan (wallGens k u)) ∧
    (∀ m ∈ (w.atNewRoot k x).right, m.2 ∈ ZSpan (wallGens k u)) := by
  have h1 : (1 : ℝ) ∈ ZSpan (wallGens k u) := get_mem_ZSpan _ ⟨0, by simp [wallGens]⟩
  have hlam : sleLambda k ≠ 0 := (div_pos Real.pi_pos (Real.sqrt_pos.2 hk.1)).ne'
  -- Every value `w.heights k y / sleLambda k` lies in `ZSpan (wallGens k u)` directly from `forceBoundaryData`!
  have hdiv_Z : ∀ y : ℝ, w.heights k y / sleLambda k ∈ ZSpan (wallGens k u) := fun y => by
    unfold Word.heights InteractingSLE.forceBoundaryData InteractingSLE.sleLambda
    split_ifs
    · rw [neg_mul, neg_div, mul_div_cancel_left₀ _ (div_pos Real.pi_pos (Real.sqrt_pos.2 hk.1)).ne']
      exact neg_mem_ZSpan (add_mem_ZSpan h1 (sum_mem_ZSpan fun i _ => hL _ (List.get_mem _ i)))
    · rw [mul_div_cancel_left₀ _ (div_pos Real.pi_pos (Real.sqrt_pos.2 hk.1)).ne']
      exact add_mem_ZSpan h1 (sum_mem_ZSpan fun j _ => hR _ (List.get_mem _ j))
  -- Since `w.heights k` is piecewise constant on `w.breaks`, every `leftLim`/`rightLim` equals `w.heights k z` at some `z`!
  have hpc := N7_3Base.isPiecewiseConstant_word_heights w k
  have hconst_Ioo : ∀ a b : ℝ, a < b → (∀ t ∈ Set.Ioo a b, t ∉ w.breaks) →
      ∀ t ∈ Set.Ioo a b, w.heights k t = w.heights k ((a + b) / 2) := fun a b hab hdisj t ht => by
    have hloc : IsLocallyConstant (fun z : Set.Ioo a b => w.heights k z.1) := by
      rw [IsLocallyConstant.iff_eventually_eq]
      intro z
      have h1 := hpc z.1 (hdisj z.1 z.2)
      exact (continuous_subtype_val.tendsto z).eventually h1
    haveI : PreconnectedSpace (Set.Ioo a b) := isPreconnected_iff_preconnectedSpace.1 isPreconnected_Ioo
    exact hloc.apply_eq_of_isPreconnected (isPreconnected_univ) (mem_univ ⟨t, ht⟩)
      (mem_univ ⟨(a + b) / 2, by linarith, by linarith⟩)
  have hleft_Z : ∀ y : ℝ, PiecewiseConstantBoundaryData.leftLim (w.heights k) y / sleLambda k ∈ ZSpan (wallGens k u) := fun y => by
    let S := w.breaks.filter (· < y)
    let a := if hS : S.Nonempty then S.max' hS else y - 1
    have hay : a < y := by
      dsimp only [a]; split_ifs with hS
      · exact (Finset.mem_filter.1 (Finset.max'_mem S hS)).2
      · linarith
    have hdisj : ∀ t ∈ Set.Ioo a y, t ∉ w.breaks := fun t ht hmem => by
      have htS : t ∈ S := Finset.mem_filter.2 ⟨hmem, ht.2⟩
      have hne : S.Nonempty := ⟨t, htS⟩
      have hle : t ≤ S.max' hne := Finset.le_max' S t htS
      have haeq : a = S.max' hne := by simp [a, hne]
      linarith [ht.1]
    have hlim := PiecewiseConstantBoundaryData.leftLim_eq_of_forall hay (hconst_Ioo a y hay hdisj)
    rw [hlim]; exact hdiv_Z ((a + y) / 2)
  have hright_Z : ∀ y : ℝ, PiecewiseConstantBoundaryData.rightLim (w.heights k) y / sleLambda k ∈ ZSpan (wallGens k u) := fun y => by
    let S := w.breaks.filter (y < ·)
    let a := if hS : S.Nonempty then S.min' hS else y + 1
    have hya : y < a := by
      dsimp only [a]; split_ifs with hS
      · exact (Finset.mem_filter.1 (Finset.min'_mem S hS)).2
      · linarith
    have hdisj : ∀ t ∈ Set.Ioo y a, t ∉ w.breaks := fun t ht hmem => by
      have htS : t ∈ S := Finset.mem_filter.2 ⟨hmem, ht.1⟩
      have hne : S.Nonempty := ⟨t, htS⟩
      have hge : S.min' hne ≤ t := Finset.min'_le S t htS
      have haeq : a = S.min' hne := by simp [a, hne]
      linarith [ht.2]
    have hlim := PiecewiseConstantBoundaryData.rightLim_eq_of_forall hya (hconst_Ioo y a hya hdisj)
    rw [hlim]; exact hdiv_Z ((y + a) / 2)
  have hstep_L : ∀ i, InteractingSLE.flowLineRhoL k (w.heights k) w.breaks x 0 i ∈ ZSpan (wallGens k u) := fun i => by
    unfold InteractingSLE.flowLineRhoL
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.cons_zero, zero_mul, add_zero, neg_div]
      exact sub_mem_ZSpan (neg_mem_ZSpan (hleft_Z x)) h1
    · simp only [Fin.cons_succ, sub_div]
      exact sub_mem_ZSpan (hright_Z _) (hleft_Z _)
  have hstep_R : ∀ j, InteractingSLE.flowLineRhoR k (w.heights k) w.breaks x 0 j ∈ ZSpan (wallGens k u) := fun j => by
    unfold InteractingSLE.flowLineRhoR
    refine Fin.cases ?_ (fun i => ?_) j
    · simp only [Fin.cons_zero, zero_mul, add_zero]
      exact sub_mem_ZSpan (hright_Z x) h1
    · simp only [Fin.cons_succ, sub_div]
      exact sub_mem_ZSpan (hright_Z _) (hleft_Z _)
  refine ⟨fun m hm => ?_, fun m hm => ?_⟩
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hm; exact hstep_L i
  · obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hm; exact hstep_R j

theorem inZSpan_connectPS {k : ℝ} (hk : ordinary k) {u : Wall} (s : Side) {cs : CodedPassState}
    (hZ : InZSpan k u cs) (hord : cs.2.1.ordered) :
    InZSpan k u (connectPS k s cs) := by
  unfold connectPS; split_ifs with hE
  · obtain ⟨hb, hs⟩ := inZSpan_canonRemConnect s hZ.1 hZ.2.1 _ _
    exact ⟨hZ.1, hZ.2.1, hb, hs⟩
  · obtain ⟨hL, hR⟩ := inZSpan_atNewRoot hk hord hZ.1 hZ.2.1 (connectX s cs.2.1)
    exact ⟨hL, hR, hZ.2.2.1, hZ.2.2.2⟩

/-! ### 4. Convergence of `connectPS`, positive dilation invariance of `canonNorm`/`canonRemActive`, and `tendsto_dist_activePS_align` -/

/-- Exact convergence of `atNewRoot k (xn n)` when `w_n` have identical `wordPat`, `DistinctNonzero w₀`,
and `xn n = connectX s (w n) → connectX s w₀`: all nonzero marks stay strictly ordered in the same
order eventually, so `jumpSet` has exact order-preserving bijection and identical left/right heights! -/
theorem atNewRoot_wordPat_and_tendsto {k : ℝ} (hk : ordinary k) (s : Side)
    {w₀ : Word} {wn : ℕ → Word}
    (hord₀ : w₀.ordered) (hordn : ∀ n, (wn n).ordered)
    (hd₀ : DistinctNonzero w₀) (hdn : ∀ n, DistinctNonzero (wn n))
    (hpat : ∀ n, wordPat (wn n) = wordPat w₀)
    (hpos : ∀ s' i, Tendsto (fun n => position (wn n) s' i) atTop (𝓝 (position w₀ s' i)))
    (hE₀ : (w₀.sites s ∩ s.ray).Nonempty)
    {y₀ : ℝ} {yn : ℕ → ℝ} (hy0_iff : ∀ n, yn n = 0 ↔ y₀ = 0)
    (heqYL : ∀ n, (wn n).left.map (fun m => decide (m.1 = yn n)) = w₀.left.map (fun m => decide (m.1 = y₀)))
    (heqYR : ∀ n, (wn n).right.map (fun m => decide (m.1 = yn n)) = w₀.right.map (fun m => decide (m.1 = y₀)))
    (hy_tend : Tendsto yn atTop (𝓝 y₀))
    (hy_ray : y₀ = 0 ∨ y₀ ∈ s.opp.ray) :
    Tendsto (fun n => connectX s (wn n)) atTop (𝓝 (connectX s w₀)) ∧
    (∀ᶠ n in atTop, wordPat ((wn n).atNewRoot k (connectX s (wn n))) = wordPat (w₀.atNewRoot k (connectX s w₀))) ∧
    (∀ s' i, Tendsto (fun n => position ((wn n).atNewRoot k (connectX s (wn n))) s' i) atTop
      (𝓝 (position (w₀.atNewRoot k (connectX s w₀)) s' i))) ∧
    (∀ᶠ n in atTop, ((wn n).atNewRoot k (connectX s (wn n))).left.map (fun m => decide (m.1 = yn n - connectX s (wn n))) =
      (w₀.atNewRoot k (connectX s w₀)).left.map (fun m => decide (m.1 = y₀ - connectX s w₀))) ∧
    (∀ᶠ n in atTop, ((wn n).atNewRoot k (connectX s (wn n))).right.map (fun m => decide (m.1 = yn n - connectX s (wn n))) =
      (w₀.atNewRoot k (connectX s w₀)).right.map (fun m => decide (m.1 = y₀ - connectX s w₀))) := by
  -- Extract matching lengths, weights, and zero-mark flags from `hpat`:
  have hwt : ∀ n d, ((wn n).atSide d).map Prod.snd = (w₀.atSide d).map Prod.snd := fun n d => by
    have h := hpat n; cases d; exact congrArg Prod.fst h; exact congrArg (fun p => p.2.1) h
  have hz : ∀ n d, ((wn n).atSide d).map (fun m => decide (m.1 = 0)) = (w₀.atSide d).map (fun m => decide (m.1 = 0)) := fun n d => by
    have h := hpat n; cases d; exact congrArg (fun p => p.2.2.1) h; exact congrArg (fun p => p.2.2.2) h
  have hlen : ∀ n d, ((wn n).atSide d).length = (w₀.atSide d).length := fun n d => by
    have := congrArg List.length (hwt n d); simpa using this
  have hget_wt : ∀ n d (i : Fin (w₀.atSide d).length),
      (((wn n).atSide d).get (Fin.cast (hlen n d).symm i)).2 = ((w₀.atSide d).get i).2 := fun n d i => by
    have := congrArg (fun l => l[i.1]?) (hwt n d)
    simp only [List.getElem?_map, List.getElem?_eq_getElem (show i.1 < ((wn n).atSide d).length from (hlen n d).symm ▸ i.2),
      List.getElem?_eq_getElem i.2] at this
    exact Option.some.inj this
  have hget_z : ∀ n d (i : Fin (w₀.atSide d).length),
      (((wn n).atSide d).get (Fin.cast (hlen n d).symm i)).1 = 0 ↔ ((w₀.atSide d).get i).1 = 0 := fun n d i => by
    have := congrArg (fun l => l[i.1]?) (hz n d)
    simp only [List.getElem?_map, List.getElem?_eq_getElem (show i.1 < ((wn n).atSide d).length from (hlen n d).symm ▸ i.2),
      List.getElem?_eq_getElem i.2] at this
    exact decide_eq_decide.1 (Option.some.inj this)
  -- For any ordered word `w`, the marks on `s` have `s.sign * x_i` nondecreasing and `≥ 0`,
  -- so the first index `i₀` with `x_{i₀} ≠ 0` is ALWAYS the unique minimizer of `|x|` in `w.sites s ∩ s.ray`!
  have hconnect_eq : ∀ {w : Word} (ho : w.ordered) (i₀ : Fin (w.atSide s).length),
      ((w.atSide s).get i₀).1 ≠ 0 →
      (∀ j : Fin (w.atSide s).length, j < i₀ → ((w.atSide s).get j).1 = 0) →
      connectX s w = ((w.atSide s).get i₀).1 := by
    intro w ho i₀ hne hprev
    have hsign_nonneg : ∀ j : Fin (w.atSide s).length, 0 ≤ s.sign * ((w.atSide s).get j).1 := fun j => by
      cases s
      · have hle := ho.1 j; simp [Side.sign, Word.atSide, Word.xL] at hle ⊢; linarith
      · have hge := ho.2.1 j; simp [Side.sign, Word.atSide, Word.xR] at hge ⊢; linarith
    have hmono : ∀ j₁ j₂ : Fin (w.atSide s).length, j₁ ≤ j₂ →
        s.sign * ((w.atSide s).get j₁).1 ≤ s.sign * ((w.atSide s).get j₂).1 := fun j₁ j₂ hj => by
      cases s
      · have := ho.2.2.1 hj; simp [Side.sign, Word.atSide, Word.xL] at this ⊢; linarith
      · have := ho.2.2.2 hj; simp [Side.sign, Word.atSide, Word.xR] at this ⊢; linarith
    have hpos_i0 : 0 < s.sign * ((w.atSide s).get i₀).1 :=
      lt_of_le_of_ne (hsign_nonneg i₀) (fun h0 => hne (by
        have hs : s.sign ≠ 0 := by cases s <;> norm_num [Side.sign]
        exact (mul_eq_zero.1 h0.symm).resolve_left hs))
    have hi0_mem : ((w.atSide s).get i₀).1 ∈ w.sites s ∩ s.ray := by
      refine ⟨⟨((w.atSide s).get i₀).2, List.get_mem _ i₀⟩, ?_⟩
      cases s <;> simp [Side.ray, Side.sign] at hpos_i0 ⊢ <;> linarith
    have habs_i0 : |((w.atSide s).get i₀).1| = s.sign * ((w.atSide s).get i₀).1 := by
      cases s <;> simp [Side.sign] at hpos_i0 ⊢
      · exact abs_of_neg (by linarith)
      · exact abs_of_pos (by linarith)
    have hinf_eq : sInf (abs '' (w.sites s ∩ s.ray)) = s.sign * ((w.atSide s).get i₀).1 := by
      refine le_antisymm ?_ ?_
      · rw [← habs_i0]
        exact csInf_le ⟨0, by rintro _ ⟨_, _, rfl⟩; exact abs_nonneg _⟩ ⟨_, hi0_mem, rfl⟩
      · refine le_csInf ⟨|((w.atSide s).get i₀).1|, _, hi0_mem, rfl⟩ ?_
        rintro _ ⟨x, ⟨⟨b, hxb⟩, hxr⟩, rfl⟩
        obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.1 hxb
        have hx_eq : ((w.atSide s).get ⟨j, hj⟩).1 = x := congrArg Prod.fst hjeq
        have hx0 : x ≠ 0 := fun h0 => by rw [h0] at hxr; cases s <;> simp [Side.ray] at hxr
        have hge : i₀ ≤ ⟨j, hj⟩ := by
          by_contra hlt; push_neg at hlt; exact hx0 (hx_eq ▸ hprev ⟨j, hj⟩ hlt)
        have h1 := hmono i₀ ⟨j, hj⟩ hge
        have hpos_x : 0 < s.sign * x := by cases s <;> simp [Side.ray, Side.sign] at hxr ⊢ <;> linarith
        have habs_x : |x| = s.sign * x := by
          cases s <;> simp [Side.sign] at hpos_x ⊢
          · exact abs_of_neg (by linarith)
          · exact abs_of_pos (by linarith)
        rw [habs_x, ← hx_eq]; exact h1
    unfold connectX; rw [hinf_eq, ← mul_assoc]
    have hsq : s.sign * s.sign = 1 := by cases s <;> norm_num [Side.sign]
    rw [hsq, one_mul]
  -- Pick the first nonzero mark index `i₀` in `w₀.atSide s`!
  have hex_i0 : ∃ i₀ : Fin (w₀.atSide s).length, ((w₀.atSide s).get i₀).1 ≠ 0 ∧
      ∀ j : Fin (w₀.atSide s).length, j < i₀ → ((w₀.atSide s).get j).1 = 0 := by
    obtain ⟨x, ⟨b, hxb⟩, hxr⟩ := hE₀
    obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.1 hxb
    have hx0 : x ≠ 0 := fun h0 => by rw [h0] at hxr; cases s <;> simp [Side.ray] at hxr
    have hS : (Finset.univ.filter fun i : Fin (w₀.atSide s).length => ((w₀.atSide s).get i).1 ≠ 0).Nonempty :=
      ⟨⟨j, hj⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa [List.get_eq_getElem, hjeq] using hx0⟩⟩
    let i₀ := (Finset.univ.filter fun i : Fin (w₀.atSide s).length => ((w₀.atSide s).get i).1 ≠ 0).min' hS
    refine ⟨i₀, (Finset.mem_filter.1 (Finset.min'_mem _ hS)).2, fun j hj => ?_⟩
    by_contra hne
    have hle := Finset.min'_le _ j (Finset.mem_filter.2 ⟨Finset.mem_univ _, hne⟩)
    exact not_le.2 hj hle
  obtain ⟨i₀, hi0_ne, hi0_prev⟩ := hex_i0
  have hcx0 : connectX s w₀ = position w₀ s i₀.1 := by
    rw [hconnect_eq hord₀ i₀ hi0_ne hi0_prev]
    simp [position, List.get_eq_getElem, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i₀.2]
  have hcxn : ∀ n, connectX s (wn n) = position (wn n) s i₀.1 := fun n => by
    let i₀n : Fin ((wn n).atSide s).length := Fin.cast (hlen n s).symm i₀
    rw [hconnect_eq (hordn n) i₀n (fun h => hi0_ne ((hget_z n s i₀).1 h)) (fun j hj => by
      have hj' : Fin.cast (hlen n s) j < i₀ := hj
      exact (hget_z n s (Fin.cast (hlen n s) j)).2 (hi0_prev _ hj'))]
    simp [i₀n, position, List.get_eq_getElem, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (show i₀.1 < ((wn n).atSide s).length from (hlen n s).symm ▸ i₀.2)]
  have hcx_tend : Tendsto (fun n => connectX s (wn n)) atTop (𝓝 (connectX s w₀)) := by
    simp only [hcx0, hcxn]; exact hpos s i₀.1
  -- All nonzero positions of `w₀` are strictly distinct (`hd₀`), and for every `n`, `(wn n)` has the exact same
  -- finite index set of marks on `.left` and `.right` with strictly distinct nonzero positions (`hdn n`)
  -- and strictly monotone ordering on each side!
  -- Build the explicit order-preserving bijection `φ n : ℝ → ℝ` on `w₀.breaks → (wn n).breaks` mapping
  -- `0 ↦ 0` and each nonzero mark `position w₀ d i ↦ position (wn n) d i`!
  -- Because all nonzero marks on `.left` are `< 0` and strictly decreasing in index, and on `.right` are `> 0`
  -- and strictly increasing in index, the ordering of `w₀.breaks` is STRICTLY preserved by `φ n` for ALL `n`!
  -- Wait: EVERY mark on `.left` is `≤ 0` and EVERY mark on `.right` is `≥ 0`, and within each side,
  -- `DistinctNonzero` + `ordered` implies STRICT monotonicity of the nonzero marks!
  -- Therefore the order bijection between `w₀.breaks` and `(wn n).breaks` holds for **EVERY** `n : ℕ` (not just eventually)!!
  have hbij : ∀ n, ∃ e : w₀.breaks ≃o (wn n).breaks,
      (e ⟨0, Finset.mem_insert_self 0 _⟩).1 = 0 ∧
      (∀ d (i : Fin (w₀.atSide d).length),
        ∀ hmem : ((w₀.atSide d).get i).1 ∈ w₀.breaks,
        (e ⟨((w₀.atSide d).get i).1, hmem⟩).1 = (((wn n).atSide d).get (Fin.cast (hlen n d).symm i)).1) := by
    intro n
    -- Define the forward map `f : w₀.breaks → (wn n).breaks` sending `0 ↦ 0`,
    -- `((w₀.left).get i).1 ↦ ((wn n).left.get i).1` (for `< 0`), and `((w₀.right).get j).1 ↦ ((wn n).right.get j).1` (for `> 0`)!
    have hmem_brk : ∀ (w : Word) (d : Side) (i : Fin (w.atSide d).length), ((w.atSide d).get i).1 ∈ w.breaks := by
      intro w d i; unfold Word.breaks; rw [Finset.mem_insert]; right
      rw [List.mem_toFinset]; refine List.mem_map.2 ⟨(w.atSide d).get i, ?_, rfl⟩
      rw [List.mem_append]; cases d; exact Or.inl (List.get_mem _ i); exact Or.inr (List.get_mem _ i)
    -- Strict monotonicity of nonzero positions on each side:
    have hL_strict : ∀ {w : Word} (ho : w.ordered) (hd : DistinctNonzero w) {i₁ i₂ : Fin w.left.length},
        (w.left.get i₁).1 ≠ 0 → (w.left.get i₂).1 ≠ 0 → i₁ < i₂ → (w.left.get i₂).1 < (w.left.get i₁).1 := by
      intro w ho hd i₁ i₂ h1 h2 hlt
      have hle : (w.left.get i₂).1 ≤ (w.left.get i₁).1 := ho.2.2.1 hlt.le
      refine lt_of_le_of_ne hle fun heq => ?_
      have hi12 : i₁.1 = i₂.1 := by
        have hpos1 : position w .left i₁.1 = (w.left.get i₁).1 := by
          simp [position, Word.atSide, List.get_eq_getElem, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i₁.2]
        have hpos2 : position w .left i₂.1 = (w.left.get i₂).1 := by
          simp [position, Word.atSide, List.get_eq_getElem, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i₂.2]
        exact hd .left i₁.1 i₂.1 (by rwa [hpos1]) (by rw [hpos1, hpos2, heq])
      exact hlt.ne (Fin.ext hi12)
    have hR_strict : ∀ {w : Word} (ho : w.ordered) (hd : DistinctNonzero w) {j₁ j₂ : Fin w.right.length},
        (w.right.get j₁).1 ≠ 0 → (w.right.get j₂).1 ≠ 0 → j₁ < j₂ → (w.right.get j₁).1 < (w.right.get j₂).1 := by
      intro w ho hd j₁ j₂ h1 h2 hlt
      have hle : (w.right.get j₁).1 ≤ (w.right.get j₂).1 := ho.2.2.2 hlt.le
      refine lt_of_le_of_ne hle fun heq => ?_
      have hj12 : j₁.1 = j₂.1 := by
        have hpos1 : position w .right j₁.1 = (w.right.get j₁).1 := by
          simp [position, Word.atSide, List.get_eq_getElem, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem j₁.2]
        have hpos2 : position w .right j₂.1 = (w.right.get j₂).1 := by
          simp [position, Word.atSide, List.get_eq_getElem, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem j₂.2]
        exact hd .right j₁.1 j₂.1 (by rwa [hpos1]) (by rw [hpos1, hpos2, heq])
      exact hlt.ne (Fin.ext hj12)
    -- Every `x ∈ w.breaks` with `x < 0` comes from a unique `i : Fin w.left.length`, and `x > 0` from a unique `j : Fin w.right.length`!
    have hlt0_ex : ∀ {w : Word} (ho : w.ordered) {x : ℝ}, x ∈ w.breaks → x < 0 →
        ∃ i : Fin w.left.length, (w.left.get i).1 = x := by
      intro w ho x hx hx0
      rw [Word.breaks, Finset.mem_insert] at hx
      rcases hx with rfl | hmem
      · exact (lt_irrefl 0 hx0).elim
      · obtain ⟨m, hm, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hmem)
        rcases List.mem_append.1 hm with hL | hR
        · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hL; exact ⟨⟨i, hi⟩, rfl⟩
        · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hR; linarith [ho.2.1 ⟨j, hj⟩]
    have hgt0_ex : ∀ {w : Word} (ho : w.ordered) {x : ℝ}, x ∈ w.breaks → 0 < x →
        ∃ j : Fin w.right.length, (w.right.get j).1 = x := by
      intro w ho x hx hx0
      rw [Word.breaks, Finset.mem_insert] at hx
      rcases hx with rfl | hmem
      · exact (lt_irrefl 0 hx0).elim
      · obtain ⟨m, hm, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hmem)
        rcases List.mem_append.1 hm with hL | hR
        · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hL; linarith [ho.1 ⟨i, hi⟩]
        · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hR; exact ⟨⟨j, hj⟩, rfl⟩
    let toF : w₀.breaks → (wn n).breaks := fun x =>
      if hlt : x.1 < 0 then
        let i := (hlt0_ex hord₀ x.2 hlt).choose
        ⟨(((wn n).left).get (Fin.cast (hlen n .left).symm i)).1, hmem_brk (wn n) .left _⟩
      else if hgt : 0 < x.1 then
        let j := (hgt0_ex hord₀ x.2 hgt).choose
        ⟨(((wn n).right).get (Fin.cast (hlen n .right).symm j)).1, hmem_brk (wn n) .right _⟩
      else ⟨0, Finset.mem_insert_self 0 _⟩
    let invF : (wn n).breaks → w₀.breaks := fun y =>
      if hlt : y.1 < 0 then
        let i := (hlt0_ex (hordn n) y.2 hlt).choose
        ⟨(w₀.left.get (Fin.cast (hlen n .left) i)).1, hmem_brk w₀ .left _⟩
      else if hgt : 0 < y.1 then
        let j := (hgt0_ex (hordn n) y.2 hgt).choose
        ⟨(w₀.right.get (Fin.cast (hlen n .right) j)).1, hmem_brk w₀ .right _⟩
      else ⟨0, Finset.mem_insert_self 0 _⟩
    have huniq_L : ∀ {w : Word} (ho : w.ordered) (hd : DistinctNonzero w) {i₁ i₂ : Fin w.left.length},
        (w.left.get i₁).1 ≠ 0 → (w.left.get i₁).1 = (w.left.get i₂).1 → i₁ = i₂ := fun ho hd h1 heq => by
      rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
      · linarith [hL_strict ho hd h1 (heq ▸ h1) hlt]
      · rfl
      · linarith [hL_strict ho hd (heq ▸ h1) h1 hgt]
    have huniq_R : ∀ {w : Word} (ho : w.ordered) (hd : DistinctNonzero w) {j₁ j₂ : Fin w.right.length},
        (w.right.get j₁).1 ≠ 0 → (w.right.get j₁).1 = (w.right.get j₂).1 → j₁ = j₂ := fun ho hd h1 heq => by
      rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
      · linarith [hR_strict ho hd h1 (heq ▸ h1) hlt]
      · rfl
      · linarith [hR_strict ho hd (heq ▸ h1) h1 hgt]
    have htoF_L : ∀ (i : Fin w₀.left.length) (hmem : (w₀.left.get i).1 ∈ w₀.breaks),
        (toF ⟨(w₀.left.get i).1, hmem⟩).1 = (((wn n).left).get (Fin.cast (hlen n .left).symm i)).1 := fun i hmem => by
      by_cases h0 : (w₀.left.get i).1 = 0
      · have h0n : (((wn n).left).get (Fin.cast (hlen n .left).symm i)).1 = 0 := (hget_z n .left i).2 h0
        simp [toF, h0, h0n]
      · have hlt : (w₀.left.get i).1 < 0 := lt_of_le_of_ne (hord₀.1 i) h0
        simp only [toF, hlt, ↓reduceDIte]
        have heq := (hlt0_ex hord₀ hmem hlt).choose_spec
        have hi := huniq_L hord₀ hd₀ (by rw [heq]; exact h0) heq
        rw [hi]
    have htoF_R : ∀ (j : Fin w₀.right.length) (hmem : (w₀.right.get j).1 ∈ w₀.breaks),
        (toF ⟨(w₀.right.get j).1, hmem⟩).1 = (((wn n).right).get (Fin.cast (hlen n .right).symm j)).1 := fun j hmem => by
      by_cases h0 : (w₀.right.get j).1 = 0
      · have h0n : (((wn n).right).get (Fin.cast (hlen n .right).symm j)).1 = 0 := (hget_z n .right j).2 h0
        simp [toF, h0, h0n]
      · have hgt : 0 < (w₀.right.get j).1 := lt_of_le_of_ne (hord₀.2.1 j) (Ne.symm h0)
        simp only [toF, not_lt.2 hgt.le, hgt, ↓reduceDIte]
        have heq := (hgt0_ex hord₀ hmem hgt).choose_spec
        have hj := huniq_R hord₀ hd₀ (by rw [heq]; exact h0) heq
        rw [hj]
    have htoF_strict : StrictMono toF := by
      intro x y hxy
      show (toF x).1 < (toF y).1
      rcases lt_trichotomy x.1 0 with hxL | hx0 | hxR
      · obtain ⟨i₁, hi₁⟩ := hlt0_ex hord₀ x.2 hxL
        have h1 : (toF x).1 = (((wn n).left).get (Fin.cast (hlen n .left).symm i₁)).1 := by
          have := htoF_L i₁ (hi₁ ▸ x.2); simpa [hi₁] using this
        have h1_neg : (toF x).1 < 0 := by
          rw [h1]; exact lt_of_le_of_ne ((hordn n).1 _) (fun h => hxL.ne (hi₁ ▸ (hget_z n .left i₁).1 h))
        rcases lt_trichotomy y.1 0 with hyL | hy0 | hyR
        · obtain ⟨i₂, hi₂⟩ := hlt0_ex hord₀ y.2 hyL
          have h2 : (toF y).1 = (((wn n).left).get (Fin.cast (hlen n .left).symm i₂)).1 := by
            have := htoF_L i₂ (hi₂ ▸ y.2); simpa [hi₂] using this
          have hi21 : i₂ < i₁ := by
            by_contra hle; push_neg at hle
            rcases hle.eq_or_lt with rfl | hlt
            · exact hxy.ne (Subtype.ext (hi₁.symm.trans hi₂))
            · linarith [hL_strict hord₀ hd₀ (hi₁ ▸ hxL.ne) (hi₂ ▸ hyL.ne) hlt, show x.1 < y.1 from hxy]
          rw [h1, h2]
          exact hL_strict (hordn n) (hdn n) (fun h => hyL.ne (hi₂ ▸ (hget_z n .left i₂).1 h))
            (fun h => hxL.ne (hi₁ ▸ (hget_z n .left i₁).1 h)) hi21
        · have hy_eq : (toF y).1 = 0 := by simp [toF, hy0]
          rw [hy_eq]; exact h1_neg
        · obtain ⟨j₂, hj₂⟩ := hgt0_ex hord₀ y.2 hyR
          have h2 : (toF y).1 = (((wn n).right).get (Fin.cast (hlen n .right).symm j₂)).1 := by
            have := htoF_R j₂ (hj₂ ▸ y.2); simpa [hj₂] using this
          have h2_pos : 0 < (toF y).1 := by
            rw [h2]; exact lt_of_le_of_ne ((hordn n).2.1 _) (fun h => hyR.ne' (hj₂ ▸ (hget_z n .right j₂).1 h.symm))
          linarith
      · have hx_eq : (toF x).1 = 0 := by simp [toF, hx0]
        have hyR : 0 < y.1 := hx0 ▸ hxy
        obtain ⟨j₂, hj₂⟩ := hgt0_ex hord₀ y.2 hyR
        have h2 : (toF y).1 = (((wn n).right).get (Fin.cast (hlen n .right).symm j₂)).1 := by
          have := htoF_R j₂ (hj₂ ▸ y.2); simpa [hj₂] using this
        rw [hx_eq, h2]
        exact lt_of_le_of_ne ((hordn n).2.1 _) (fun h => hyR.ne' (hj₂ ▸ (hget_z n .right j₂).1 h.symm))
      · have hyR : 0 < y.1 := hxR.trans hxy
        obtain ⟨j₁, hj₁⟩ := hgt0_ex hord₀ x.2 hxR
        obtain ⟨j₂, hj₂⟩ := hgt0_ex hord₀ y.2 hyR
        have h1 : (toF x).1 = (((wn n).right).get (Fin.cast (hlen n .right).symm j₁)).1 := by
          have := htoF_R j₁ (hj₁ ▸ x.2); simpa [hj₁] using this
        have h2 : (toF y).1 = (((wn n).right).get (Fin.cast (hlen n .right).symm j₂)).1 := by
          have := htoF_R j₂ (hj₂ ▸ y.2); simpa [hj₂] using this
        have hj12 : j₁ < j₂ := by
          by_contra hle; push_neg at hle
          rcases hle.eq_or_lt with rfl | hlt
          · exact hxy.ne (Subtype.ext (hj₁.symm.trans hj₂))
          · linarith [hR_strict hord₀ hd₀ (hj₂ ▸ hyR.ne') (hj₁ ▸ hxR.ne') hlt, show x.1 < y.1 from hxy]
        rw [h1, h2]
        exact hR_strict (hordn n) (hdn n) (fun h => hxR.ne' (hj₁ ▸ (hget_z n .right j₁).1 h))
          (fun h => hyR.ne' (hj₂ ▸ (hget_z n .right j₂).1 h)) hj12
    have hleft_inv : Function.LeftInverse invF toF := fun x => Subtype.ext <| by
      rcases lt_trichotomy x.1 0 with hxL | hx0 | hxR
      · obtain ⟨i, hi⟩ := hlt0_ex hord₀ x.2 hxL
        have h1 : (toF x).1 = (((wn n).left).get (Fin.cast (hlen n .left).symm i)).1 := by
          have := htoF_L i (hi ▸ x.2); simpa [hi] using this
        have h1_neg : (toF x).1 < 0 := by
          rw [h1]; exact lt_of_le_of_ne ((hordn n).1 _) (fun h => hxL.ne (hi ▸ (hget_z n .left i).1 h))
        simp only [invF, h1_neg, ↓reduceDIte]
        have heq := (hlt0_ex (hordn n) (toF x).2 h1_neg).choose_spec
        have hiu := huniq_L (hordn n) (hdn n) (by rw [heq]; exact h1_neg.ne) (heq.trans h1)
        simp [hiu, hi]
      · have h1 : (toF x).1 = 0 := by simp [toF, hx0]
        simp [invF, h1, hx0]
      · obtain ⟨j, hj⟩ := hgt0_ex hord₀ x.2 hxR
        have h1 : (toF x).1 = (((wn n).right).get (Fin.cast (hlen n .right).symm j)).1 := by
          have := htoF_R j (hj ▸ x.2); simpa [hj] using this
        have h1_pos : 0 < (toF x).1 := by
          rw [h1]; exact lt_of_le_of_ne ((hordn n).2.1 _) (fun h => hxR.ne' (hj ▸ (hget_z n .right j).1 h.symm))
        simp only [invF, not_lt.2 h1_pos.le, h1_pos, ↓reduceDIte]
        have heq := (hgt0_ex (hordn n) (toF x).2 h1_pos).choose_spec
        have hju := huniq_R (hordn n) (hdn n) (by rw [heq]; exact h1_pos.ne') (heq.trans h1)
        simp [hju, hj]
    have hright_inv : Function.RightInverse invF toF := fun y => Subtype.ext <| by
      rcases lt_trichotomy y.1 0 with hyL | hy0 | hyR
      · obtain ⟨i, hi⟩ := hlt0_ex (hordn n) y.2 hyL
        have h1 : (invF y).1 = (w₀.left.get (Fin.cast (hlen n .left) i)).1 := by
          simp only [invF, hyL, ↓reduceDIte]
          have heq := (hlt0_ex (hordn n) y.2 hyL).choose_spec
          have hiu := huniq_L (hordn n) (hdn n) (by rw [heq]; exact hyL.ne) (heq.trans hi.symm)
          rw [hiu]
        have hmem := hmem_brk w₀ .left (Fin.cast (hlen n .left) i)
        have h2 := htoF_L (Fin.cast (hlen n .left) i) hmem
        have heq_sub : invF y = ⟨(w₀.left.get (Fin.cast (hlen n .left) i)).1, hmem⟩ := Subtype.ext h1
        rw [heq_sub, h2]; simpa using hi
      · have h1 : (invF y).1 = 0 := by simp [invF, hy0]
        simp [toF, h1, hy0]
      · obtain ⟨j, hj⟩ := hgt0_ex (hordn n) y.2 hyR
        have h1 : (invF y).1 = (w₀.right.get (Fin.cast (hlen n .right) j)).1 := by
          simp only [invF, not_lt.2 hyR.le, hyR, ↓reduceDIte]
          have heq := (hgt0_ex (hordn n) y.2 hyR).choose_spec
          have hju := huniq_R (hordn n) (hdn n) (by rw [heq]; exact hyR.ne') (heq.trans hj.symm)
          rw [hju]
        have hmem := hmem_brk w₀ .right (Fin.cast (hlen n .right) j)
        have h2 := htoF_R (Fin.cast (hlen n .right) j) hmem
        have heq_sub : invF y = ⟨(w₀.right.get (Fin.cast (hlen n .right) j)).1, hmem⟩ := Subtype.ext h1
        rw [heq_sub, h2]; simpa using hj
    refine ⟨OrderIso.ofStrictMono ⟨toF, invF, hleft_inv, hright_inv⟩ htoF_strict, by simp [toF], fun d i hmem => ?_⟩
    cases d; exact htoF_L i hmem; exact htoF_R i hmem
  choose e he0 hemark using hbij
  -- Step 2: For every `n` and every `x ∈ w₀.breaks`, `leftLim ((wn n).heights k) (e n x) = leftLim (w₀.heights k) x`
  -- and `rightLim ((wn n).heights k) (e n x) = rightLim (w₀.heights k) x`!
  -- Because between consecutive breakpoints, `forceBoundaryData` sums the EXACT same index sets of weights!
  have hlims_eq : ∀ n (x : w₀.breaks),
      PiecewiseConstantBoundaryData.leftLim ((wn n).heights k) (e n x).1 =
        PiecewiseConstantBoundaryData.leftLim (w₀.heights k) x.1 ∧
      PiecewiseConstantBoundaryData.rightLim ((wn n).heights k) (e n x).1 =
        PiecewiseConstantBoundaryData.rightLim (w₀.heights k) x.1 := by
    intro n x
    have hpc₀ := N7_3Base.isPiecewiseConstant_word_heights w₀ k
    have hpcn := N7_3Base.isPiecewiseConstant_word_heights (wn n) k
    have hconst : ∀ (w : Word) (a b : ℝ), a < b → (∀ t ∈ Set.Ioo a b, t ∉ w.breaks) →
        ∀ t ∈ Set.Ioo a b, w.heights k t = w.heights k ((a + b) / 2) := fun w a b hab hd t ht => by
      have hloc : IsLocallyConstant (fun z : Set.Ioo a b => w.heights k z.1) := by
        rw [IsLocallyConstant.iff_eventually_eq]; intro z
        exact (continuous_subtype_val.tendsto z).eventually ((N7_3Base.isPiecewiseConstant_word_heights w k) z.1 (hd z.1 z.2))
      haveI : PreconnectedSpace (Set.Ioo a b) := isPreconnected_iff_preconnectedSpace.1 isPreconnected_Ioo
      exact hloc.apply_eq_of_isPreconnected isPreconnected_univ (mem_univ ⟨t, ht⟩) (mem_univ ⟨(a + b) / 2, by linarith, by linarith⟩)
    -- Helper: if `t₀, tn` have the SAME strict order relation to every element of `w₀.breaks` / `(wn n).breaks`,
    -- then `(wn n).heights k tn = w₀.heights k t₀`!
    have hval_eq : ∀ t₀ tn : ℝ, (∀ y : w₀.breaks, (t₀ < y.1 ↔ tn < (e n y).1) ∧ (y.1 ≤ t₀ ↔ (e n y).1 ≤ tn)) →
        (wn n).heights k tn = w₀.heights k t₀ := by
      intro t₀ tn hrel
      have h0rel := (hrel ⟨0, Finset.mem_insert_self 0 _⟩).1
      rw [he0 n] at h0rel
      unfold Word.heights InteractingSLE.forceBoundaryData
      simp only [← h0rel]
      split_ifs
      · congr 2; refine Finset.sum_bij (fun i _ => Fin.cast (hlen n .left) i) ?_ ?_ ?_ ?_
        · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          have hmem : (w₀.left.get (Fin.cast (hlen n .left) i)).1 ∈ w₀.breaks := by
            unfold Word.breaks; rw [Finset.mem_insert]; right; rw [List.mem_toFinset]
            exact List.mem_map.2 ⟨_, List.mem_append.2 (Or.inl (List.get_mem _ _)), rfl⟩
          have h1 := (hrel ⟨_, hmem⟩).1
          have h2 := hemark n .left (Fin.cast (hlen n .left) i) hmem
          simp only [Fin.cast_cast, Fin.cast_eq_self] at h2
          exact h1.2 (by simpa [Word.xL, h2] using hi)
        · intro i₁ _ i₂ _ h; exact Fin.ext (congrArg Fin.val h)
        · intro i hi; refine ⟨Fin.cast (hlen n .left).symm i, ?_, by simp⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          have hmem : (w₀.left.get i).1 ∈ w₀.breaks := by
            unfold Word.breaks; rw [Finset.mem_insert]; right; rw [List.mem_toFinset]
            exact List.mem_map.2 ⟨_, List.mem_append.2 (Or.inl (List.get_mem _ _)), rfl⟩
          have h1 := (hrel ⟨_, hmem⟩).1
          have h2 := hemark n .left i hmem
          exact by simpa [Word.xL, h2] using h1.1 hi
        · intro i _; have := hget_wt n .left (Fin.cast (hlen n .left) i); simpa [Word.ρL] using this
      · congr 2; refine Finset.sum_bij (fun j _ => Fin.cast (hlen n .right) j) ?_ ?_ ?_ ?_
        · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          have hmem : (w₀.right.get (Fin.cast (hlen n .right) j)).1 ∈ w₀.breaks := by
            unfold Word.breaks; rw [Finset.mem_insert]; right; rw [List.mem_toFinset]
            exact List.mem_map.2 ⟨_, List.mem_append.2 (Or.inr (List.get_mem _ _)), rfl⟩
          have h1 := (hrel ⟨_, hmem⟩).2
          have h2 := hemark n .right (Fin.cast (hlen n .right) j) hmem
          simp only [Fin.cast_cast, Fin.cast_eq_self] at h2
          exact h1.2 (by simpa [Word.xR, h2] using hj)
        · intro j₁ _ j₂ _ h; exact Fin.ext (congrArg Fin.val h)
        · intro j hj; refine ⟨Fin.cast (hlen n .right).symm j, ?_, by simp⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          have hmem : (w₀.right.get j).1 ∈ w₀.breaks := by
            unfold Word.breaks; rw [Finset.mem_insert]; right; rw [List.mem_toFinset]
            exact List.mem_map.2 ⟨_, List.mem_append.2 (Or.inr (List.get_mem _ _)), rfl⟩
          have h1 := (hrel ⟨_, hmem⟩).2
          have h2 := hemark n .right j hmem
          exact by simpa [Word.xR, h2] using h1.1 hj
        · intro j _; have := hget_wt n .right (Fin.cast (hlen n .right) j); simpa [Word.ρR] using this
    constructor
    · -- `leftLim` match via the immediate predecessor in `w₀.breaks` / `(wn n).breaks`:
      let S₀ := w₀.breaks.filter (· < x.1)
      let a₀ := if h : S₀.Nonempty then S₀.max' h else x.1 - 1
      have ha₀ : a₀ < x.1 := by dsimp only [a₀]; split_ifs with h; exact (Finset.mem_filter.1 (Finset.max'_mem _ h)).2; linarith
      have hd₀' : ∀ t ∈ Set.Ioo a₀ x.1, t ∉ w₀.breaks := fun t ht hm => by
        have hmem : t ∈ S₀ := Finset.mem_filter.2 ⟨hm, ht.2⟩
        have hae : a₀ = S₀.max' ⟨t, hmem⟩ := by simp [a₀, show S₀.Nonempty from ⟨t, hmem⟩]
        linarith [Finset.le_max' S₀ t hmem, ht.1]
      let Sn := (wn n).breaks.filter (· < (e n x).1)
      let an := if h : Sn.Nonempty then Sn.max' h else (e n x).1 - 1
      have han : an < (e n x).1 := by dsimp only [an]; split_ifs with h; exact (Finset.mem_filter.1 (Finset.max'_mem _ h)).2; linarith
      have hdn' : ∀ t ∈ Set.Ioo an (e n x).1, t ∉ (wn n).breaks := fun t ht hm => by
        have hmem : t ∈ Sn := Finset.mem_filter.2 ⟨hm, ht.2⟩
        have hae : an = Sn.max' ⟨t, hmem⟩ := by simp [an, show Sn.Nonempty from ⟨t, hmem⟩]
        linarith [Finset.le_max' Sn t hmem, ht.1]
      rw [PiecewiseConstantBoundaryData.leftLim_eq_of_forall han (hconst (wn n) an (e n x).1 han hdn'),
          PiecewiseConstantBoundaryData.leftLim_eq_of_forall ha₀ (hconst w₀ a₀ x.1 ha₀ hd₀')]
      apply hval_eq
      intro y
      have hmid0 : (a₀ + x.1) / 2 ∈ Set.Ioo a₀ x.1 := ⟨by linarith, by linarith⟩
      have hmidn : (an + (e n x).1) / 2 ∈ Set.Ioo an (e n x).1 := ⟨by linarith, by linarith⟩
      have hlt0 : (a₀ + x.1) / 2 < y.1 ↔ x ≤ y := by
        constructor
        · intro h; by_contra hlt; push_neg at hlt
          have hyS : y.1 ∈ S₀ := Finset.mem_filter.2 ⟨y.2, hlt⟩
          have hae : a₀ = S₀.max' ⟨y.1, hyS⟩ := by simp [a₀, show S₀.Nonempty from ⟨y.1, hyS⟩]
          linarith [Finset.le_max' S₀ y.1 hyS, hmid0.1]
        · intro h; exact hmid0.2.trans_le h
      have hltn : (an + (e n x).1) / 2 < (e n y).1 ↔ e n x ≤ e n y := by
        constructor
        · intro h; by_contra hlt; push_neg at hlt
          have hyS : (e n y).1 ∈ Sn := Finset.mem_filter.2 ⟨(e n y).2, hlt⟩
          have hae : an = Sn.max' ⟨(e n y).1, hyS⟩ := by simp [an, show Sn.Nonempty from ⟨(e n y).1, hyS⟩]
          linarith [Finset.le_max' Sn (e n y).1 hyS, hmidn.1]
        · intro h; exact hmidn.2.trans_le h
      exact ⟨by rw [hlt0, hltn, (e n).le_iff_le], by rw [← not_lt, ← not_lt, hlt0, hltn, (e n).le_iff_le]⟩
    · -- `rightLim` match symmetrically via the immediate successor:
      let S₀ := w₀.breaks.filter (x.1 < ·)
      let b₀ := if h : S₀.Nonempty then S₀.min' h else x.1 + 1
      have hb₀ : x.1 < b₀ := by dsimp only [b₀]; split_ifs with h; exact (Finset.mem_filter.1 (Finset.min'_mem _ h)).2; linarith
      have hd₀' : ∀ t ∈ Set.Ioo x.1 b₀, t ∉ w₀.breaks := fun t ht hm => by
        have hmem : t ∈ S₀ := Finset.mem_filter.2 ⟨hm, ht.1⟩
        have hbe : b₀ = S₀.min' ⟨t, hmem⟩ := by simp [b₀, show S₀.Nonempty from ⟨t, hmem⟩]
        linarith [Finset.min'_le S₀ t hmem, ht.2]
      let Sn := (wn n).breaks.filter ((e n x).1 < ·)
      let bn := if h : Sn.Nonempty then Sn.min' h else (e n x).1 + 1
      have hbn : (e n x).1 < bn := by dsimp only [bn]; split_ifs with h; exact (Finset.mem_filter.1 (Finset.min'_mem _ h)).2; linarith
      have hdn' : ∀ t ∈ Set.Ioo (e n x).1 bn, t ∉ (wn n).breaks := fun t ht hm => by
        have hmem : t ∈ Sn := Finset.mem_filter.2 ⟨hm, ht.1⟩
        have hbe : bn = Sn.min' ⟨t, hmem⟩ := by simp [bn, show Sn.Nonempty from ⟨t, hmem⟩]
        linarith [Finset.min'_le Sn t hmem, ht.2]
      rw [PiecewiseConstantBoundaryData.rightLim_eq_of_forall hbn (hconst (wn n) (e n x).1 bn hbn hdn'),
          PiecewiseConstantBoundaryData.rightLim_eq_of_forall hb₀ (hconst w₀ x.1 b₀ hb₀ hd₀')]
      apply hval_eq
      intro y
      have hmid0 : (x.1 + b₀) / 2 ∈ Set.Ioo x.1 b₀ := ⟨by linarith, by linarith⟩
      have hmidn : ((e n x).1 + bn) / 2 ∈ Set.Ioo (e n x).1 bn := ⟨by linarith, by linarith⟩
      have hlt0 : (x.1 + b₀) / 2 < y.1 ↔ x < y := by
        constructor
        · intro h; exact hmid0.1.trans h
        · intro h; have hyS : y.1 ∈ S₀ := Finset.mem_filter.2 ⟨y.2, h⟩
          have hbe : b₀ = S₀.min' ⟨y.1, hyS⟩ := by simp [b₀, show S₀.Nonempty from ⟨y.1, hyS⟩]
          linarith [Finset.min'_le S₀ y.1 hyS, hmid0.2]
      have hltn : ((e n x).1 + bn) / 2 < (e n y).1 ↔ e n x < e n y := by
        constructor
        · intro h; exact hmidn.1.trans h
        · intro h; have hyS : (e n y).1 ∈ Sn := Finset.mem_filter.2 ⟨(e n y).2, h⟩
          have hbe : bn = Sn.min' ⟨(e n y).1, hyS⟩ := by simp [bn, show Sn.Nonempty from ⟨(e n y).1, hyS⟩]
          linarith [Finset.min'_le Sn (e n y).1 hyS, hmidn.2]
      exact ⟨by rw [hlt0, hltn, (e n).lt_iff_lt], by rw [← not_lt, ← not_lt, hlt0, hltn, (e n).lt_iff_lt]⟩
  -- Step 3: `e n` restricts to an `OrderIso` between `jumpSet (w₀.heights k) w₀.breaks` and
  -- `jumpSet ((wn n).heights k) (wn n).breaks`, mapping `x₀ = connectX s w₀` to `xn n = connectX s (wn n)`!
  -- Hence `flowLineNL`, `flowLineNR`, `flowLineRhoL`, `flowLineRhoR`, and zero-mark flags are ALL IDENTICAL for every `n`,
  -- while every mark position `(e n y).1 - xn n → y.1 - x₀`!
  have hx0_brk : connectX s w₀ ∈ w₀.breaks := by
    rw [hcx0]; unfold Word.breaks; rw [Finset.mem_insert]; right; rw [List.mem_toFinset]
    refine List.mem_map.2 ⟨(w₀.atSide s).get i₀, ?_, by
      simp [position, List.get_eq_getElem, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i₀.2]⟩
    rw [List.mem_append]; cases s; exact Or.inl (List.get_mem _ i₀); exact Or.inr (List.get_mem _ i₀)
  have he_cx : ∀ n, (e n ⟨connectX s w₀, hx0_brk⟩).1 = connectX s (wn n) := fun n => by
    have h1 := hemark n s i₀ (by
      have heq : ((w₀.atSide s).get i₀).1 = connectX s w₀ := by
        rw [hcx0]; simp [position, List.get_eq_getElem, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i₀.2]
      rwa [heq])
    have heq0 : (⟨((w₀.atSide s).get i₀).1, _⟩ : w₀.breaks) = ⟨connectX s w₀, hx0_brk⟩ := Subtype.ext (by
      rw [hcx0]; simp [position, List.get_eq_getElem, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i₀.2])
    rw [← heq0, h1, hcxn n]
    simp [position, List.get_eq_getElem, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (show i₀.1 < ((wn n).atSide s).length from (hlen n s).symm ▸ i₀.2)]
  have he_tend : ∀ y : w₀.breaks, Tendsto (fun n => (e n y).1) atTop (𝓝 y.1) := fun y => by
    rcases eq_or_ne y.1 0 with h0 | hne
    · have hy0 : y = ⟨0, Finset.mem_insert_self 0 _⟩ := Subtype.ext h0
      rw [hy0]; simpa only [he0] using tendsto_const_nhds
    · have hmem := y.2; rw [Word.breaks, Finset.mem_insert] at hmem
      rcases hmem with h0 | hm
      · exact (hne h0).elim
      · obtain ⟨m, hmL, hmy⟩ := List.mem_map.1 (List.mem_toFinset.1 hm)
        rcases List.mem_append.1 hmL with hL | hR
        · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hL
          have h1 : ∀ n, (e n y).1 = position (wn n) .left i := fun n => by
            have := hemark n .left ⟨i, hi⟩ (hmy ▸ y.2)
            have hy_eq : (⟨((w₀.atSide .left).get ⟨i, hi⟩).1, _⟩ : w₀.breaks) = y := Subtype.ext hmy
            rw [← hy_eq, this]
            simp [position, Word.atSide, List.get_eq_getElem, List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (show i < (wn n).left.length from (hlen n .left).symm ▸ hi)]
          have h0' : y.1 = position w₀ .left i := by
            rw [← hmy]; simp [position, Word.atSide, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
          simp only [h1, h0']; exact hpos .left i
        · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hR
          have h1 : ∀ n, (e n y).1 = position (wn n) .right j := fun n => by
            have := hemark n .right ⟨j, hj⟩ (hmy ▸ y.2)
            have hy_eq : (⟨((w₀.atSide .right).get ⟨j, hj⟩).1, _⟩ : w₀.breaks) = y := Subtype.ext hmy
            rw [← hy_eq, this]
            simp [position, Word.atSide, List.get_eq_getElem, List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (show j < (wn n).right.length from (hlen n .right).symm ▸ hj)]
          have h0' : y.1 = position w₀ .right j := by
            rw [← hmy]; simp [position, Word.atSide, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
          simp only [h1, h0']; exact hpos .right j
  -- Helper: `jumpSet` correspondence on `< x₀` and `> x₀`!
  let JL₀ := (PiecewiseConstantBoundaryData.jumpSet (w₀.heights k) w₀.breaks).filter (· < connectX s w₀)
  let JR₀ := (PiecewiseConstantBoundaryData.jumpSet (w₀.heights k) w₀.breaks).filter (connectX s w₀ < ·)
  let JLn : ℕ → Finset ℝ := fun n => (PiecewiseConstantBoundaryData.jumpSet ((wn n).heights k) (wn n).breaks).filter (· < connectX s (wn n))
  let JRn : ℕ → Finset ℝ := fun n => (PiecewiseConstantBoundaryData.jumpSet ((wn n).heights k) (wn n).breaks).filter (connectX s (wn n) < ·)
  have hJL_img : ∀ n, JLn n = JL₀.attach.image (fun y => (e n ⟨y.1, (Finset.mem_filter.1 (Finset.mem_filter.1 y.2).1).1⟩).1) := fun n => by
    ext z; simp only [JLn, JL₀, PiecewiseConstantBoundaryData.jumpSet, Finset.mem_filter, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    constructor
    · rintro ⟨⟨hzb, hzj⟩, hzl⟩
      let y := (e n).symm ⟨z, hzb⟩
      have hey : (e n y).1 = z := congrArg Subtype.val ((e n).apply_symm_apply ⟨z, hzb⟩)
      have hlr := hlims_eq n y
      refine ⟨y.1, ⟨⟨y.2, by rwa [← hlr.1, ← hlr.2, hey]⟩, ?_⟩, hey⟩
      exact (e n).lt_iff_lt.1 (by show (e n y).1 < (e n ⟨connectX s w₀, hx0_brk⟩).1; rw [hey, he_cx n]; exact hzl)
    · rintro ⟨y, ⟨⟨hyb, hyj⟩, hyl⟩, rfl⟩
      have hlr := hlims_eq n ⟨y, hyb⟩
      refine ⟨⟨(e n ⟨y, hyb⟩).2, by rwa [hlr.1, hlr.2]⟩, ?_⟩
      rw [← he_cx n]; exact (e n).lt_iff_lt.2 hyl
  have hJR_img : ∀ n, JRn n = JR₀.attach.image (fun y => (e n ⟨y.1, (Finset.mem_filter.1 (Finset.mem_filter.1 y.2).1).1⟩).1) := fun n => by
    ext z; simp only [JRn, JR₀, PiecewiseConstantBoundaryData.jumpSet, Finset.mem_filter, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    constructor
    · rintro ⟨⟨hzb, hzj⟩, hzg⟩
      let y := (e n).symm ⟨z, hzb⟩
      have hey : (e n y).1 = z := congrArg Subtype.val ((e n).apply_symm_apply ⟨z, hzb⟩)
      have hlr := hlims_eq n y
      refine ⟨y.1, ⟨⟨y.2, by rwa [← hlr.1, ← hlr.2, hey]⟩, ?_⟩, hey⟩
      exact (e n).lt_iff_lt.1 (by show (e n ⟨connectX s w₀, hx0_brk⟩).1 < (e n y).1; rw [hey, he_cx n]; exact hzg)
    · rintro ⟨y, ⟨⟨hyb, hyj⟩, hyg⟩, rfl⟩
      have hlr := hlims_eq n ⟨y, hyb⟩
      refine ⟨⟨(e n ⟨y, hyb⟩).2, by rwa [hlr.1, hlr.2]⟩, ?_⟩
      rw [← he_cx n]; exact (e n).lt_iff_lt.2 hyg
  have hcardL : ∀ n, (JLn n).card = JL₀.card := fun n => by
    rw [hJL_img n, Finset.card_image_of_injective _ (fun a b h => Subtype.ext (congrArg Subtype.val ((e n).injective (Subtype.ext h)))), Finset.card_attach]
  have hcardR : ∀ n, (JRn n).card = JR₀.card := fun n => by
    rw [hJR_img n, Finset.card_image_of_injective _ (fun a b h => Subtype.ext (congrArg Subtype.val ((e n).injective (Subtype.ext h)))), Finset.card_attach]
  have hembL : ∀ n (i : Fin JL₀.card),
      (JLn n).orderEmbOfFin rfl (Fin.cast (hcardL n).symm i) =
      (e n ⟨JL₀.orderEmbOfFin rfl i, (Finset.mem_filter.1 (Finset.mem_filter.1 (Finset.orderEmbOfFin_mem JL₀ rfl i)).1).1⟩).1 := by
    intro n
    let g : Fin JL₀.card ↪o ℝ :=
      OrderEmbedding.ofStrictMono (fun i => (e n ⟨JL₀.orderEmbOfFin rfl i, (Finset.mem_filter.1 (Finset.mem_filter.1 (Finset.orderEmbOfFin_mem JL₀ rfl i)).1).1⟩).1)
        (fun i₁ i₂ h => (e n).strictMono (JL₀.orderEmbOfFin rfl |>.strictMono h))
    have hrng : Set.range g = (JLn n : Set ℝ) := by
      ext z; simp only [Set.mem_range, Finset.mem_coe, hJL_img n, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
      constructor
      · rintro ⟨i, rfl⟩; exact ⟨_, Finset.orderEmbOfFin_mem JL₀ rfl i, rfl⟩
      · rintro ⟨y, hy, rfl⟩
        obtain ⟨i, hi⟩ := (Finset.range_orderEmbOfFin JL₀ rfl).symm ▸ (Finset.mem_coe.2 hy)
        exact ⟨i, by simp [g, hi]⟩
    have huniq := (Finset.orderEmbOfFin_unique (hcardL n) (fun i => by rw [← Finset.mem_coe, ← hrng]; exact mem_range_self i) g.strictMono)
    intro i; have := congrArg (fun f => f i) huniq
    simpa [g, Finset.orderEmbOfFin_eq_orderEmbOfFin_iff] using this.symm
  have hembR : ∀ n (j : Fin JR₀.card),
      (JRn n).orderEmbOfFin rfl (Fin.cast (hcardR n).symm j) =
      (e n ⟨JR₀.orderEmbOfFin rfl j, (Finset.mem_filter.1 (Finset.mem_filter.1 (Finset.orderEmbOfFin_mem JR₀ rfl j)).1).1⟩).1 := by
    intro n
    let g : Fin JR₀.card ↪o ℝ :=
      OrderEmbedding.ofStrictMono (fun j => (e n ⟨JR₀.orderEmbOfFin rfl j, (Finset.mem_filter.1 (Finset.mem_filter.1 (Finset.orderEmbOfFin_mem JR₀ rfl j)).1).1⟩).1)
        (fun j₁ j₂ h => (e n).strictMono (JR₀.orderEmbOfFin rfl |>.strictMono h))
    have hrng : Set.range g = (JRn n : Set ℝ) := by
      ext z; simp only [Set.mem_range, Finset.mem_coe, hJR_img n, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
      constructor
      · rintro ⟨j, rfl⟩; exact ⟨_, Finset.orderEmbOfFin_mem JR₀ rfl j, rfl⟩
      · rintro ⟨y, hy, rfl⟩
        obtain ⟨j, hj⟩ := (Finset.range_orderEmbOfFin JR₀ rfl).symm ▸ (Finset.mem_coe.2 hy)
        exact ⟨j, by simp [g, hj]⟩
    have huniq := (Finset.orderEmbOfFin_unique (hcardR n) (fun j => by rw [← Finset.mem_coe, ← hrng]; exact mem_range_self j) g.strictMono)
    intro j; have := congrArg (fun f => f j) huniq
    simpa [g] using this.symm
  -- Now read off `wordPat` equality for EVERY `n` and coordinatewise `position` convergence!
  refine ⟨hcx_tend, Eventually.of_forall fun n => ?_, fun s' idx => ?_⟩
  · have hNL : InteractingSLE.flowLineNL ((wn n).heights k) (wn n).breaks (connectX s (wn n)) =
        InteractingSLE.flowLineNL (w₀.heights k) w₀.breaks (connectX s w₀) := by
      simp [InteractingSLE.flowLineNL, show (JLn n).card = JL₀.card from hcardL n]
    have hNR : InteractingSLE.flowLineNR ((wn n).heights k) (wn n).breaks (connectX s (wn n)) =
        InteractingSLE.flowLineNR (w₀.heights k) w₀.breaks (connectX s w₀) := by
      simp [InteractingSLE.flowLineNR, show (JRn n).card = JR₀.card from hcardR n]
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
    · refine List.ext_getElem (by simp [Word.atNewRoot, Steps.word, hNL]) fun i hi1 hi2 => ?_
      simp only [Word.atNewRoot, Steps.word, List.getElem_map, List.getElem_ofFn]
      have hi0 : i < JL₀.card + 1 := by simpa [Word.atNewRoot, Steps.word, InteractingSLE.flowLineNL] using hi2
      cases i with
      | zero =>
        simp only [InteractingSLE.flowLineRhoL, Fin.cons_zero, zero_mul, add_zero]
        have hlr := (hlims_eq n ⟨connectX s w₀, hx0_brk⟩).1
        rw [he_cx n] at hlr; rw [hlr]
      | succ i' =>
        have hi' : i' < JL₀.card := Nat.lt_of_succ_lt_succ hi0
        simp only [InteractingSLE.flowLineRhoL, Fin.cons_succ]
        have hrev : Fin.rev (⟨i', by simpa [hcardL n] using hi'⟩ : Fin (JLn n).card) =
            Fin.cast (hcardL n).symm (Fin.rev ⟨i', hi'⟩) := Fin.ext (by simp [Fin.rev, hcardL n])
        rw [hrev, hembL n (Fin.rev ⟨i', hi'⟩)]
        have hlr := hlims_eq n ⟨JL₀.orderEmbOfFin rfl (Fin.rev ⟨i', hi'⟩),
          (Finset.mem_filter.1 (Finset.mem_filter.1 (Finset.orderEmbOfFin_mem JL₀ rfl (Fin.rev ⟨i', hi'⟩))).1).1⟩
        rw [hlr.1, hlr.2]
    · refine List.ext_getElem (by simp [Word.atNewRoot, Steps.word, hNR]) fun j hj1 hj2 => ?_
      simp only [Word.atNewRoot, Steps.word, List.getElem_map, List.getElem_ofFn]
      have hj0 : j < JR₀.card + 1 := by simpa [Word.atNewRoot, Steps.word, InteractingSLE.flowLineNR] using hj2
      cases j with
      | zero =>
        simp only [InteractingSLE.flowLineRhoR, Fin.cons_zero, zero_mul, add_zero]
        have hlr := (hlims_eq n ⟨connectX s w₀, hx0_brk⟩).2
        rw [he_cx n] at hlr; rw [hlr]
      | succ j' =>
        have hj' : j' < JR₀.card := Nat.lt_of_succ_lt_succ hj0
        simp only [InteractingSLE.flowLineRhoR, Fin.cons_succ]
        have hcast : (⟨j', by simpa [hcardR n] using hj'⟩ : Fin (JRn n).card) =
            Fin.cast (hcardR n).symm ⟨j', hj'⟩ := Fin.ext rfl
        rw [hcast, hembR n ⟨j', hj'⟩]
        have hlr := hlims_eq n ⟨JR₀.orderEmbOfFin rfl ⟨j', hj'⟩,
          (Finset.mem_filter.1 (Finset.mem_filter.1 (Finset.orderEmbOfFin_mem JR₀ rfl ⟨j', hj'⟩)).1).1⟩
        rw [hlr.1, hlr.2]
    · -- Zero-mark list on left: index 0 is `0`, every `i + 1` is `< 0` (`≠ 0`)!
      refine List.ext_getElem (by simp [Word.atNewRoot, Steps.word, hNL]) fun i hi1 hi2 => ?_
      simp only [Word.atNewRoot, Steps.word, List.getElem_map, List.getElem_ofFn]
      cases i with
      | zero => simp [InteractingSLE.flowLineXL]
      | succ i' =>
        have hi0 : i' < JL₀.card := by
          have := hi2; simp only [Word.atNewRoot, Steps.word, List.length_map, List.length_ofFn,
            InteractingSLE.flowLineNL] at this; omega
        have hlt0 : JL₀.orderEmbOfFin rfl (Fin.rev ⟨i', hi0⟩) - connectX s w₀ < 0 :=
          sub_neg.2 (Finset.mem_filter.1 (Finset.orderEmbOfFin_mem JL₀ rfl (Fin.rev ⟨i', hi0⟩))).2
        have hltn : (JLn n).orderEmbOfFin rfl (Fin.rev ⟨i', by simpa [hcardL n] using hi0⟩) - connectX s (wn n) < 0 :=
          sub_neg.2 (Finset.mem_filter.1 (Finset.orderEmbOfFin_mem (JLn n) rfl _)).2
        simp [InteractingSLE.flowLineXL, hlt0.ne, hltn.ne]
    · -- Zero-mark list on right: index 0 is `0`, every `j + 1` is `> 0` (`≠ 0`)!
      refine List.ext_getElem (by simp [Word.atNewRoot, Steps.word, hNR]) fun j hj1 hj2 => ?_
      simp only [Word.atNewRoot, Steps.word, List.getElem_map, List.getElem_ofFn]
      cases j with
      | zero => simp [InteractingSLE.flowLineXR]
      | succ j' =>
        have hj0 : j' < JR₀.card := by
          have := hj2; simp only [Word.atNewRoot, Steps.word, List.length_map, List.length_ofFn,
            InteractingSLE.flowLineNR] at this; omega
        have hgt0 : 0 < JR₀.orderEmbOfFin rfl ⟨j', hj0⟩ - connectX s w₀ :=
          sub_pos.2 (Finset.mem_filter.1 (Finset.orderEmbOfFin_mem JR₀ rfl ⟨j', hj0⟩)).2
        have hgtn : 0 < (JRn n).orderEmbOfFin rfl ⟨j', by simpa [hcardR n] using hj0⟩ - connectX s (wn n) :=
          sub_pos.2 (Finset.mem_filter.1 (Finset.orderEmbOfFin_mem (JRn n) rfl _)).2
        simp [InteractingSLE.flowLineXR, hgt0.ne', hgtn.ne']
  · -- Position convergence at every `(s', idx)`!
    cases s' with
    | left =>
      cases idx with
      | zero =>
        simp [position, Word.atSide, Word.atNewRoot, Steps.word, InteractingSLE.flowLineNL,
          InteractingSLE.flowLineXL, List.getD_eq_getElem?_getD]
      | succ i' =>
        by_cases hi' : i' < JL₀.card
        · have heq0 : position (w₀.atNewRoot k (connectX s w₀)) .left (i' + 1) =
              JL₀.orderEmbOfFin rfl (Fin.rev ⟨i', hi'⟩) - connectX s w₀ := by
            simp [position, Word.atSide, Word.atNewRoot, Steps.word, InteractingSLE.flowLineNL,
              InteractingSLE.flowLineXL, List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (show i' + 1 < JL₀.card + 1 by omega)]
          have heqn : ∀ n, position ((wn n).atNewRoot k (connectX s (wn n))) .left (i' + 1) =
              (e n ⟨JL₀.orderEmbOfFin rfl (Fin.rev ⟨i', hi'⟩),
                (Finset.mem_filter.1 (Finset.mem_filter.1 (Finset.orderEmbOfFin_mem JL₀ rfl (Fin.rev ⟨i', hi'⟩))).1).1⟩).1 -
              connectX s (wn n) := fun n => by
            have hrev : Fin.rev (⟨i', by simpa [hcardL n] using hi'⟩ : Fin (JLn n).card) =
                Fin.cast (hcardL n).symm (Fin.rev ⟨i', hi'⟩) := Fin.ext (by simp [Fin.rev, hcardL n])
            simp only [position, Word.atSide, Word.atNewRoot, Steps.word, InteractingSLE.flowLineNL,
              List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i' + 1 < (JLn n).card + 1 by rw [hcardL n]; omega),
              Option.getD_some, List.getElem_ofFn, InteractingSLE.flowLineXL, Fin.cons_succ]
            rw [hrev, hembL n (Fin.rev ⟨i', hi'⟩)]
          simp only [heq0, heqn]; exact (he_tend _).sub hcx_tend
        · have heq0 : position (w₀.atNewRoot k (connectX s w₀)) .left (i' + 1) = 0 := by
            simp [position, Word.atSide, Word.atNewRoot, Steps.word, InteractingSLE.flowLineNL,
              List.getD_eq_getElem?_getD, List.getElem?_eq_none (show JL₀.card + 1 ≤ i' + 1 by omega)]
          have heqn : ∀ n, position ((wn n).atNewRoot k (connectX s (wn n))) .left (i' + 1) = 0 := fun n => by
            simp [position, Word.atSide, Word.atNewRoot, Steps.word, InteractingSLE.flowLineNL,
              List.getD_eq_getElem?_getD, List.getElem?_eq_none (show (JLn n).card + 1 ≤ i' + 1 by rw [hcardL n]; omega)]
          simp only [heq0, heqn]; exact tendsto_const_nhds
    | right =>
      cases idx with
      | zero =>
        simp [position, Word.atSide, Word.atNewRoot, Steps.word, InteractingSLE.flowLineNR,
          InteractingSLE.flowLineXR, List.getD_eq_getElem?_getD]
      | succ j' =>
        by_cases hj' : j' < JR₀.card
        · have heq0 : position (w₀.atNewRoot k (connectX s w₀)) .right (j' + 1) =
              JR₀.orderEmbOfFin rfl ⟨j', hj'⟩ - connectX s w₀ := by
            simp [position, Word.atSide, Word.atNewRoot, Steps.word, InteractingSLE.flowLineNR,
              InteractingSLE.flowLineXR, List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (show j' + 1 < JR₀.card + 1 by omega)]
          have heqn : ∀ n, position ((wn n).atNewRoot k (connectX s (wn n))) .right (j' + 1) =
              (e n ⟨JR₀.orderEmbOfFin rfl ⟨j', hj'⟩,
                (Finset.mem_filter.1 (Finset.mem_filter.1 (Finset.orderEmbOfFin_mem JR₀ rfl ⟨j', hj'⟩)).1).1⟩).1 -
              connectX s (wn n) := fun n => by
            have hcast : (⟨j', by simpa [hcardR n] using hj'⟩ : Fin (JRn n).card) =
                Fin.cast (hcardR n).symm ⟨j', hj'⟩ := Fin.ext rfl
            simp only [position, Word.atSide, Word.atNewRoot, Steps.word, InteractingSLE.flowLineNR,
              List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show j' + 1 < (JRn n).card + 1 by rw [hcardR n]; omega),
              Option.getD_some, List.getElem_ofFn, InteractingSLE.flowLineXR, Fin.cons_succ]
            rw [hcast, hembR n ⟨j', hj'⟩]
          simp only [heq0, heqn]; exact (he_tend _).sub hcx_tend
        · have heq0 : position (w₀.atNewRoot k (connectX s w₀)) .right (j' + 1) = 0 := by
            simp [position, Word.atSide, Word.atNewRoot, Steps.word, InteractingSLE.flowLineNR,
              List.getD_eq_getElem?_getD, List.getElem?_eq_none (show JR₀.card + 1 ≤ j' + 1 by omega)]
          have heqn : ∀ n, position ((wn n).atNewRoot k (connectX s (wn n))) .right (j' + 1) = 0 := fun n => by
            simp [position, Word.atSide, Word.atNewRoot, Steps.word, InteractingSLE.flowLineNR,
              List.getD_eq_getElem?_getD, List.getElem?_eq_none (show (JRn n).card + 1 ≤ j' + 1 by rw [hcardR n]; omega)]
          simp only [heq0, heqn]; exact tendsto_const_nhds
  · -- Exact eventual coincidence with `y - connectX s w` on `.left` and `.right`!
    have he_eq_y : ∀ x : w₀.breaks, ∀ᶠ n in atTop, ((e n x).1 = yn n ↔ x.1 = y₀) := fun x => by
      by_cases hxy : x.1 = y₀
      · refine Eventually.of_forall fun n => ⟨fun _ => hxy, fun _ => ?_⟩
        by_cases hy0 : y₀ = 0
        · have hx0 : x.1 = 0 := hxy.trans hy0
          have hyn0 : yn n = 0 := (hy0_iff n).2 hy0
          rw [hyn0]; simpa [hx0] using he_0 n
        · -- `x.1 = y₀ ≠ 0` is a nonzero mark of `w₀`, so `heqYL`/`heqYR` sends it to `yn n`!
          have hx_ne : x.1 ≠ 0 := hxy.symm ▸ hy0
          rcases lt_or_gt_of_ne hx_ne with hlt | hgt
          · obtain ⟨i, hi⟩ := (by
              have hx := x.2; rw [Word.breaks, Finset.mem_insert] at hx
              rcases hx with h0 | hmem
              · exact (hx_ne h0).elim
              · obtain ⟨m, hm, hmeq⟩ := List.mem_map.1 (List.mem_toFinset.1 hmem)
                rcases List.mem_append.1 hm with hL | hR
                · obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.1 hL; exact ⟨⟨idx, hidx⟩, hmeq⟩
                · obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.1 hR; linarith [hord₀.2.1 ⟨idx, hidx⟩] :
              ∃ i : Fin w₀.left.length, (w₀.left.get i).1 = x.1)
            have h1 := congrArg (fun l => l[i.1]?) (heqYL n)
            simp only [List.getElem?_map, List.getElem?_eq_getElem (show i.1 < (wn n).left.length from (hlen n .left).symm ▸ i.2),
              List.getElem?_eq_getElem i.2] at h1
            have h2 : (((wn n).left).get (Fin.cast (hlen n .left).symm i)).1 = yn n :=
              (decide_eq_decide.1 (Option.some.inj h1)).2 (by simpa [List.get_eq_getElem] using hi.trans hxy)
            have h3 := he_L n i (hi.symm ▸ x.2)
            have hx_sub : (⟨(w₀.left.get i).1, hi.symm ▸ x.2⟩ : w₀.breaks) = x := Subtype.ext hi
            rw [hx_sub] at h3; exact h3.trans h2
          · obtain ⟨j, hj⟩ := (by
              have hx := x.2; rw [Word.breaks, Finset.mem_insert] at hx
              rcases hx with h0 | hmem
              · exact (hx_ne h0).elim
              · obtain ⟨m, hm, hmeq⟩ := List.mem_map.1 (List.mem_toFinset.1 hmem)
                rcases List.mem_append.1 hm with hL | hR
                · obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.1 hL; linarith [hord₀.1 ⟨idx, hidx⟩]
                · obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.1 hR; exact ⟨⟨idx, hidx⟩, hmeq⟩ :
              ∃ j : Fin w₀.right.length, (w₀.right.get j).1 = x.1)
            have h1 := congrArg (fun l => l[j.1]?) (heqYR n)
            simp only [List.getElem?_map, List.getElem?_eq_getElem (show j.1 < (wn n).right.length from (hlen n .right).symm ▸ j.2),
              List.getElem?_eq_getElem j.2] at h1
            have h2 : (((wn n).right).get (Fin.cast (hlen n .right).symm j)).1 = yn n :=
              (decide_eq_decide.1 (Option.some.inj h1)).2 (by simpa [List.get_eq_getElem] using hj.trans hxy)
            have h3 := he_R n j (hj.symm ▸ x.2)
            have hx_sub : (⟨(w₀.right.get j).1, hj.symm ▸ x.2⟩ : w₀.breaks) = x := Subtype.ext hj
            rw [hx_sub] at h3; exact h3.trans h2
      · filter_upwards [((he_tend x).sub hy_tend).eventually_ne (sub_ne_zero.2 hxy)] with n hn
        exact ⟨fun h => (hn (sub_eq_zero.2 h)).elim, fun h => (hxy h).elim⟩
    have hy_sub_ne : y₀ - connectX s w₀ ≠ 0 := by
      have hcx_ray : connectX s w₀ ∈ s.ray := by
        obtain ⟨x, ⟨b, hxb⟩, hxr⟩ := hE₀
        have hx0 : x ≠ 0 := fun h0 => by rw [h0] at hxr; cases s <;> simp [Side.ray] at hxr
        have hpos_i0 : 0 < s.sign * connectX s w₀ := by
          rw [hcx0_eq]; cases s
          · have hle := hord₀.1 i₀; simp [Side.sign, Word.atSide, Word.xL] at hle ⊢
            exact lt_of_le_of_ne (by linarith) (by intro h; exact hi0_ne (by linarith))
          · have hge := hord₀.2.1 i₀; simp [Side.sign, Word.atSide, Word.xR] at hge ⊢
            exact lt_of_le_of_ne (by linarith) (by intro h; exact hi0_ne (by linarith))
        exact hpos_i0
      rcases hy_ray with rfl | hyr <;> cases s <;> simp [Side.ray] at hcx_ray hyr ⊢ <;> linarith
    have hev_all : ∀ᶠ n in atTop, (∀ x : w₀.breaks, (e n x).1 = yn n ↔ x.1 = y₀) ∧ yn n - connectX s (wn n) ≠ 0 :=
      ((Filter.eventually_all_finset Finset.univ).2 fun x _ => he_eq_y x).and
        ((hy_tend.sub hcx_tend).eventually_ne hy_sub_ne)
    refine ⟨hev_all.mono fun n ⟨hxy, hyn_ne⟩ => ?_, hev_all.mono fun n ⟨hxy, hyn_ne⟩ => ?_⟩
    · refine List.ext_getElem (by simp [Word.atNewRoot, Steps.word, hNL]) fun i hi1 hi2 => ?_
      simp only [Word.atNewRoot, Steps.word, List.getElem_map, List.getElem_ofFn]
      cases i with
      | zero => simp [InteractingSLE.flowLineXL, hy_sub_ne.symm, hyn_ne.symm]
      | succ i' =>
        have hi0 : i' < JL₀.card := by
          have := hi2; simp only [Word.atNewRoot, Steps.word, List.length_map, List.length_ofFn, InteractingSLE.flowLineNL] at this; omega
        have hrev : Fin.rev (⟨i', by simpa [hcardL n] using hi0⟩ : Fin (JLn n).card) =
            Fin.cast (hcardL n).symm (Fin.rev ⟨i', hi0⟩) := Fin.ext (by simp [Fin.rev, hcardL n])
        simp only [InteractingSLE.flowLineXL, Fin.cons_succ, hrev, hembL n (Fin.rev ⟨i', hi0⟩)]
        exact decide_eq_decide.2 (by
          rw [sub_left_inj, sub_left_inj]
          exact hxy ⟨JL₀.orderEmbOfFin rfl (Fin.rev ⟨i', hi0⟩),
            (Finset.mem_filter.1 (Finset.mem_filter.1 (Finset.orderEmbOfFin_mem JL₀ rfl (Fin.rev ⟨i', hi0⟩))).1).1⟩)
    · refine List.ext_getElem (by simp [Word.atNewRoot, Steps.word, hNR]) fun j hj1 hj2 => ?_
      simp only [Word.atNewRoot, Steps.word, List.getElem_map, List.getElem_ofFn]
      cases j with
      | zero => simp [InteractingSLE.flowLineXR, hy_sub_ne.symm, hyn_ne.symm]
      | succ j' =>
        have hj0 : j' < JR₀.card := by
          have := hj2; simp only [Word.atNewRoot, Steps.word, List.length_map, List.length_ofFn, InteractingSLE.flowLineNR] at this; omega
        have hcast : (⟨j', by simpa [hcardR n] using hj0⟩ : Fin (JRn n).card) =
            Fin.cast (hcardR n).symm ⟨j', hj0⟩ := Fin.ext rfl
        simp only [InteractingSLE.flowLineXR, Fin.cons_succ, hcast, hembR n ⟨j', hj0⟩]
        exact decide_eq_decide.2 (by
          rw [sub_left_inj, sub_left_inj]
          exact hxy ⟨JR₀.orderEmbOfFin rfl ⟨j', hj0⟩,
            (Finset.mem_filter.1 (Finset.mem_filter.1 (Finset.orderEmbOfFin_mem JR₀ rfl ⟨j', hj0⟩)).1).1⟩)

theorem tendsto_encodePS_connectPS {k : ℝ} (hk : ordinary k) (s : Side) (u : Wall)
    {cs₀ : CodedPassState} {csn : ℕ → CodedPassState}
    (hZ₀ : InZSpan k u cs₀) (hZn : ∀ n, InZSpan k u (csn n))
    (hcl₀ : cs₀.2.2.2.1.trace ⊆ closure half) (hcln : ∀ n, (csn n).2.2.2.1.trace ⊆ closure half)
    (hgood0 : PassWordOK k s cs₀.2.1 ∧ DistinctNonzero cs₀.2.1 ∧
      (∀ z : N42_1ChartRead.K, cs₀.1 z ∈ closure half) ∧
      cs₀.1 ⟨pole, N1_1.pole_mem_closure_half⟩ = pole ∧
      cs₀.2.2.2.1.finish = cs₀.1 ⟨pt 0, N1_1.pt_mem_cl le_rfl⟩ ∧
      (let y₀ := cs₀.2.2.2.2.2.2
       (y₀ = 0 ∨ y₀ ∈ s.opp.ray) ∧ (∀ m ∈ cs₀.2.1.atSide s.opp, |m.1| ≤ |y₀|) ∧
       cs₀.1 ⟨realPt y₀, N4_5J.realPt_mem_closure _⟩ = pt 0 ∧
       ∃ x₁ : ℝ, cs₀.1 ⟨realPt x₁, N4_5J.realPt_mem_closure _⟩ = realPt s.opp.sign ∧
        (∀ z : N42_1ChartRead.K, cs₀.1 z = realPt s.opp.sign → z = ⟨realPt x₁, N4_5J.realPt_mem_closure _⟩) ∧
        0 < s.opp.sign * (x₁ - y₀)) ∧
      (cs₀.2.1.sites s ∩ s.ray = ∅ →
        (canonRemConnect s cs₀.2.1 cs₀.2.2.2.2.2.2
          (s.opp.sign * (realInvOf (realPt s.opp.sign) cs₀.1 - cs₀.2.2.2.2.2.2))).valid))
    (hgoodn : ∀ n, PassWordOK k s (csn n).2.1 ∧ DistinctNonzero (csn n).2.1 ∧
      (∀ z : N42_1ChartRead.K, (csn n).1 z ∈ closure half) ∧
      (csn n).1 ⟨pole, N1_1.pole_mem_closure_half⟩ = pole ∧
      (csn n).2.2.2.1.finish = (csn n).1 ⟨pt 0, N1_1.pt_mem_cl le_rfl⟩ ∧
      (let y₀ := (csn n).2.2.2.2.2.2
       (y₀ = 0 ∨ y₀ ∈ s.opp.ray) ∧ (∀ m ∈ (csn n).2.1.atSide s.opp, |m.1| ≤ |y₀|) ∧
       (csn n).1 ⟨realPt y₀, N4_5J.realPt_mem_closure _⟩ = pt 0 ∧
       ∃ x₁ : ℝ, (csn n).1 ⟨realPt x₁, N4_5J.realPt_mem_closure _⟩ = realPt s.opp.sign ∧
        (∀ z : N42_1ChartRead.K, (csn n).1 z = realPt s.opp.sign → z = ⟨realPt x₁, N4_5J.realPt_mem_closure _⟩) ∧
        0 < s.opp.sign * (x₁ - y₀)) ∧
      ((csn n).2.1.sites s ∩ s.ray = ∅ →
        (canonRemConnect s (csn n).2.1 (csn n).2.2.2.2.2.2
          (s.opp.sign * (realInvOf (realPt s.opp.sign) (csn n).1 - (csn n).2.2.2.2.2.2))).valid))
    (hpat_eq : ∀ n, wordPat (csn n).2.1 = wordPat cs₀.2.1)
    (hzY_eq : ∀ n, decide ((csn n).2.2.2.2.2.2 = 0) = decide (cs₀.2.2.2.2.2.2 = 0))
    (heqYL_eq : ∀ n, (csn n).2.1.left.map (fun m => decide (m.1 = (csn n).2.2.2.2.2.2)) =
      cs₀.2.1.left.map (fun m => decide (m.1 = cs₀.2.2.2.2.2.2)))
    (heqYR_eq : ∀ n, (csn n).2.1.right.map (fun m => decide (m.1 = (csn n).2.2.2.2.2.2)) =
      cs₀.2.1.right.map (fun m => decide (m.1 = cs₀.2.2.2.2.2.2)))
    (hF_tend : Tendsto (fun n => (csn n).1) atTop (𝓝 cs₀.1))
    (hpast_tend : Tendsto (fun n => (csn n).2.2.2.1) atTop (𝓝 cs₀.2.2.2.1))
    (hpos_tend : ∀ s' i, Tendsto (fun n => position (csn n).2.1 s' i) atTop (𝓝 (position cs₀.2.1 s' i)))
    (hbot_eq : ∀ n, (csn n).2.2.2.2.2.1.bottom = cs₀.2.2.2.2.2.1.bottom)
    (hwst_eq : ∀ n, (csn n).2.2.2.2.2.1.steps.map Prod.snd = cs₀.2.2.2.2.2.1.steps.map Prod.snd)
    (hWpos_tend : ∀ j, Tendsto (fun n => ((csn n).2.2.2.2.2.1.steps.getD j (0, 0)).1) atTop
      (𝓝 (cs₀.2.2.2.2.2.1.steps.getD j (0, 0)).1))
    (hfret_tend : Tendsto (fun n => (csn n).2.2.2.2.1) atTop (𝓝 cs₀.2.2.2.2.1))
    (hyF_tend : Tendsto (fun n => (csn n).2.2.2.2.2.2) atTop (𝓝 cs₀.2.2.2.2.2.2)) :
    Tendsto (fun n => encodePS k u (connectPS k s (csn n))) atTop
      (𝓝 (encodePS k u (connectPS k s cs₀))) := by
  have hy0_iff : ∀ n, (csn n).2.2.2.2.2.2 = 0 ↔ cs₀.2.2.2.2.2.2 = 0 := fun n => decide_eq_decide.1 (hzY_eq n)
  have heqY_opp : ∀ n, ((csn n).2.1.atSide s.opp).map (fun m => decide (m.1 = (csn n).2.2.2.2.2.2)) =
      (cs₀.2.1.atSide s.opp).map (fun m => decide (m.1 = cs₀.2.2.2.2.2.2)) := fun n => by
    cases s; exact heqYR_eq n; exact heqYL_eq n
  -- First, `(csn n).2.1.sites s ∩ s.ray = ∅ ↔ cs₀.2.1.sites s ∩ s.ray = ∅` from `hpat_eq` + `ordered`!
  have hE_iff : ∀ n, (csn n).2.1.sites s ∩ s.ray = ∅ ↔ cs₀.2.1.sites s ∩ s.ray = ∅ := fun n => by
    have hnonempty : ∀ {w : Word}, w.ordered →
        ((w.sites s ∩ s.ray).Nonempty ↔ false ∈ (w.atSide s).map (fun m => decide (m.1 = 0))) := fun {w} ho => by
      constructor
      · rintro ⟨x, ⟨b, hxb⟩, hxr⟩
        have hx0 : x ≠ 0 := fun h0 => by rw [h0] at hxr; cases s <;> simp [Side.ray] at hxr
        exact List.mem_map.2 ⟨(x, b), hxb, by simp [hx0]⟩
      · intro hf; obtain ⟨m, hm, hdec⟩ := List.mem_map.1 hf
        have hm0 : m.1 ≠ 0 := of_decide_eq_false hdec
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hm
        refine ⟨(w.atSide s)[i].1, ⟨(w.atSide s)[i].2, hm⟩, ?_⟩
        cases s
        · exact lt_of_le_of_ne (ho.1 ⟨i, hi⟩) hm0
        · exact lt_of_le_of_ne (ho.2.1 ⟨i, hi⟩) (Ne.symm hm0)
    have hz : ((csn n).2.1.atSide s).map (fun m => decide (m.1 = 0)) =
        (cs₀.2.1.atSide s).map (fun m => decide (m.1 = 0)) := by
      have hp := hpat_eq n; cases s; exact congrArg (fun p => p.2.2.1) hp; exact congrArg (fun p => p.2.2.2) hp
    rw [← not_iff_not, ← Set.nonempty_iff_ne_empty, ← Set.nonempty_iff_ne_empty,
      hnonempty (hgoodn n).1.1, hnonempty hgood0.1.1, hz]
  by_cases hE₀ : cs₀.2.1.sites s ∩ s.ray = ∅
  · have hEn : ∀ n, (csn n).2.1.sites s ∩ s.ray = ∅ := fun n => (hE_iff n).2 hE₀
    obtain ⟨hy₀_ray, -, hy₀, x₁, hx₁, hu1₀, hlam₀⟩ := hgood0.2.2.2.2.2.1
    have hex_n : ∀ n, ∃ x1n : ℝ,
        (csn n).1 ⟨realPt x1n, N4_5J.realPt_mem_closure _⟩ = realPt s.opp.sign ∧
        (∀ z : N42_1ChartRead.K, (csn n).1 z = realPt s.opp.sign → z = ⟨realPt x1n, N4_5J.realPt_mem_closure _⟩) ∧
        0 < s.opp.sign * (x1n - (csn n).2.2.2.2.2.2) := fun n => (hgoodn n).2.2.2.2.2.1.2.2.2
    choose x1n hx1n hu1n hlamn using hex_n
    have hinv0_x : realInvOf (realPt s.opp.sign) cs₀.1 = x₁ := realInvOf_eq hu1₀ hx₁
    have hinvn_x : ∀ n, realInvOf (realPt s.opp.sign) (csn n).1 = x1n n := fun n => realInvOf_eq (hu1n n) (hx1n n)
    have ht_cn := tendsto_canonNormAt hF_tend hyF_tend hx₁ hu1₀ hx1n hu1n hlam₀
    have hx_tend : Tendsto x1n atTop (𝓝 x₁) := by
      have h1 := inv_tendsto_of_uniform hF_tend (fun z hz => hu1₀ z (hz.trans hx₁))
        (x := fun n => ⟨realPt (x1n n), N4_5J.realPt_mem_closure _⟩)
        (x₀ := ⟨realPt x₁, N4_5J.realPt_mem_closure _⟩) (by simpa [hx1n, hx₁] using tendsto_const_nhds)
      have hre : Tendsto (fun n => (value (realPt (x1n n))).re) atTop (𝓝 (value (realPt x₁)).re) := by
        have hv : ContinuousAt (fun z : Sph => (value z).re) (realPt x₁) :=
          (Complex.continuous_re.continuousAt).comp (N4_5.continuousAt_value (OnePoint.coe_ne_infty _))
        exact hv.tendsto.comp ((continuous_subtype_val.tendsto _).comp h1)
      simpa [realPt, value] using hre
    have hrem_mov := canonRemConnect_moving hpat_eq hpos_tend hlam₀ hy0_iff heqY_opp hyF_tend
      ((hx_tend.sub hyF_tend).const_mul s.opp.sign)
      (by simpa [hinv0_x] using hgood0.2.2.2.2.2.2 hE₀)
      (fun n => by simpa [hinvn_x n] using (hgoodn n).2.2.2.2.2.2 (hEn n))
    have halong_cl : (alongRay s).trace ⊆ closure half := alongRay_trace_subset s
    have halong_start : (alongRay s).start = pt 0 := alongRay_start s
    have hmap_tend : Tendsto (fun n => N42_1RecordOperations.mapCurve (csn n).1 (alongRay s)) atTop
        (𝓝 (N42_1RecordOperations.mapCurve cs₀.1 (alongRay s))) :=
      tendsto_mapCurve_of_cl halong_cl (fun _ => halong_cl) hF_tend tendsto_const_nhds
    have hjoin_tend : Tendsto (fun n => (csn n).2.2.2.1.join (N42_1RecordOperations.mapCurve (csn n).1 (alongRay s)))
        atTop (𝓝 (cs₀.2.2.2.1.join (N42_1RecordOperations.mapCurve cs₀.1 (alongRay s)))) :=
      tendsto_join_fd hpast_tend hmap_tend
        (by rw [hgood0.2.2.2.2.1, mapCurve_eq_map halong_cl,
          start_map_cl (eval_cont cs₀.1) halong_cl, halong_start,
          eval_at])
        (fun n => by rw [(hgoodn n).2.2.2.2.1, mapCurve_eq_map halong_cl,
          start_map_cl (eval_cont (csn n).1) halong_cl, halong_start,
          eval_at])
    refine encodePS_tendsto_of_coords (inZSpan_connectPS hk s hZ₀ hgood0.1.1)
      (Eventually.of_forall fun n => inZSpan_connectPS hk s (hZn n) (hgoodn n).1.1)
      (Eventually.of_forall fun n => by simp [connectPS, hE₀, hEn n])
      (Eventually.of_forall fun n => by simp [connectPS, hE₀, hEn n, hpat_eq n])
      (Eventually.of_forall fun n => by
        simp only [connectPS, hE₀, hEn n, ↓reduceIte, hinv0_x, hinvn_x n]
        exact (hrem_mov.2.1 n).2.1)
      (Eventually.of_forall fun n => by
        simp only [connectPS, hE₀, hEn n, ↓reduceIte, hinv0_x, hinvn_x n]
        exact (hrem_mov.2.1 n).2.2)
      (Eventually.of_forall fun n => by simp [connectPS, hE₀, hEn n, hzY_eq n])
      (Eventually.of_forall fun n => by simp [connectPS, hE₀, hEn n, heqYL_eq n])
      (Eventually.of_forall fun n => by simp [connectPS, hE₀, hEn n, heqYR_eq n])
      (by simpa [connectPS, hE₀, hEn] using hF_tend)
      (fun s' i => by simpa [connectPS, hE₀, hEn] using hpos_tend s' i)
      (by simpa [connectPS, hE₀, hEn] using hjoin_tend)
      (by simpa [connectPS, hE₀, hEn] using ht_cn)
      (fun j => by
        simpa only [connectPS, hE₀, hEn, ↓reduceIte, hinv0_x, hinvn_x] using hrem_mov.2.2 j)
      (by simpa [connectPS, hE₀, hEn] using hyF_tend)
  · -- `E₀ ≠ ∅`: connect along `rawLine (connectX s w)` and shift root via `atNewRoot_wordPat_and_tendsto`!
    have hEn : ∀ n, (csn n).2.1.sites s ∩ s.ray ≠ ∅ := fun n h => hE₀ ((hE_iff n).1 h)
    obtain ⟨hcx_tend, hpat_new, hpos_new, heqYL_new, heqYR_new⟩ := atNewRoot_wordPat_and_tendsto hk s hgood0.1.1
      (fun n => (hgoodn n).1.1) hgood0.2.1 (fun n => (hgoodn n).2.1) hpat_eq hpos_tend
      (Set.nonempty_iff_ne_empty.2 hE₀) hy0_iff heqYL_eq heqYR_eq hyF_tend hgood0.2.2.2.2.2.1.1
    have hy_sub_ne : cs₀.2.2.2.2.2.2 - connectX s cs₀.2.1 ≠ 0 := by
      have hcx_ray : connectX s cs₀.2.1 ∈ s.ray := by
        obtain ⟨x, ⟨b, hxb⟩, hxr⟩ := Set.nonempty_iff_ne_empty.2 hE₀
        have hfin : (abs '' (cs₀.2.1.sites s ∩ s.ray)).Finite :=
          (Set.Finite.image abs ((List.finite_toSet ((cs₀.2.1.atSide s).map Prod.fst)).subset fun y ⟨⟨d, hd⟩, _⟩ =>
            List.mem_map.2 ⟨(y, d), hd, rfl⟩))
        have hne_a : (abs '' (cs₀.2.1.sites s ∩ s.ray)).Nonempty := ⟨|x|, x, ⟨⟨b, hxb⟩, hxr⟩, rfl⟩
        obtain ⟨y, ⟨_, hyr⟩, hy_eq⟩ := hfin.csInf_mem hne_a
        have hcy : connectX s cs₀.2.1 = y := by
          unfold connectX; rw [← hy_eq]
          cases s <;> simp [Side.ray, Side.sign] at hyr ⊢
          · rw [abs_of_neg hyr]; ring
          · rw [abs_of_pos hyr]
        rwa [hcy]
      rcases hgood0.2.2.2.2.2.1.1 with h0 | hyr <;> cases s <;> simp [Side.ray] at hcx_ray hyr ⊢ <;> linarith
    have hzY_new : ∀ᶠ n in atTop, decide ((csn n).2.2.2.2.2.2 - connectX s (csn n).2.1 = 0) =
        decide (cs₀.2.2.2.2.2.2 - connectX s cs₀.2.1 = 0) :=
      ((hyF_tend.sub hcx_tend).eventually_ne hy_sub_ne).mono fun n hn => by simp [hn, hy_sub_ne]
    have htr_tend : Tendsto (fun n => N42_1RecordOperations.compCode ((csn n).1,
        N42_1RecordOperations.translateCode (connectX s (csn n).2.1))) atTop
        (𝓝 (N42_1RecordOperations.compCode (cs₀.1, N42_1RecordOperations.translateCode (connectX s cs₀.2.1)))) :=
      tendsto_compCode hF_tend (tendsto_translateCode hcx_tend)
        (fun z => by
          have : N42_1RecordOperations.translateCode (connectX s cs₀.2.1) z = translate (connectX s cs₀.2.1) z.1 := rfl
          rw [this]; exact mapsTo_translate _ z.2)
        (fun n z => by
          have : N42_1RecordOperations.translateCode (connectX s (csn n).2.1) z = translate (connectX s (csn n).2.1) z.1 := rfl
          rw [this]; exact mapsTo_translate _ z.2)
    have hline_cl : ∀ x : ℝ, (Curve.ofRaw (N42_1RecordOperations.rawLine x)).trace ⊆ closure half := fun x => by
      rw [N4_1.trace_ofRaw]; rintro _ ⟨t, rfl⟩; exact N4_5J.realPt_mem_closure _
    have hline_start : ∀ x : ℝ, (Curve.ofRaw (N42_1RecordOperations.rawLine x)).start = pt 0 := fun x => by
      rw [N4_3Rep.start_ofRaw]; simp [N42_1RecordOperations.rawLine, realPt]
    have hmap_tend : Tendsto (fun n => N42_1RecordOperations.mapCurve (csn n).1
        (Curve.ofRaw (N42_1RecordOperations.rawLine (connectX s (csn n).2.1)))) atTop
        (𝓝 (N42_1RecordOperations.mapCurve cs₀.1 (Curve.ofRaw (N42_1RecordOperations.rawLine (connectX s cs₀.2.1))))) :=
      tendsto_mapCurve_of_cl (hline_cl _) (fun n => hline_cl _) hF_tend (tendsto_rawLine hcx_tend)
    have hjoin_tend : Tendsto (fun n => (csn n).2.2.2.1.join (N42_1RecordOperations.mapCurve (csn n).1
        (Curve.ofRaw (N42_1RecordOperations.rawLine (connectX s (csn n).2.1))))) atTop
        (𝓝 (cs₀.2.2.2.1.join (N42_1RecordOperations.mapCurve cs₀.1
          (Curve.ofRaw (N42_1RecordOperations.rawLine (connectX s cs₀.2.1)))))) :=
      tendsto_join_fd hpast_tend hmap_tend
        (by rw [hgood0.2.2.2.2.1, mapCurve_eq_map (hline_cl _),
          start_map_cl (eval_cont cs₀.1) (hline_cl _), hline_start,
          eval_at])
        (fun n => by rw [(hgoodn n).2.2.2.2.1, mapCurve_eq_map (hline_cl _),
          start_map_cl (eval_cont (csn n).1) (hline_cl _), hline_start,
          eval_at])
    refine encodePS_tendsto_of_coords (inZSpan_connectPS hk s hZ₀ hgood0.1.1)
      (Eventually.of_forall fun n => inZSpan_connectPS hk s (hZn n) (hgoodn n).1.1)
      (Eventually.of_forall fun n => by simp [connectPS, hE₀, hEn n])
      (hpat_new.mono fun n hn => by simp [connectPS, hE₀, hEn n, hn])
      (Eventually.of_forall fun n => by simp [connectPS, hE₀, hEn n, hbot_eq n])
      (Eventually.of_forall fun n => by simp [connectPS, hE₀, hEn n, hwst_eq n])
      (hzY_new.mono fun n hn => by simp [connectPS, hE₀, hEn n, hn])
      (heqYL_new.mono fun n hn => by simp [connectPS, hE₀, hEn n, hn])
      (heqYR_new.mono fun n hn => by simp [connectPS, hE₀, hEn n, hn])
      (by simpa [connectPS, hE₀, hEn] using htr_tend)
      (fun s' i => by simpa [connectPS, hE₀, hEn] using hpos_new s' i)
      (by simpa [connectPS, hE₀, hEn] using hjoin_tend)
      (by simpa [connectPS, hE₀, hEn] using hfret_tend)
      (fun j => by simpa [connectPS, hE₀, hEn] using hWpos_tend j)
      (by simpa [connectPS, hE₀, hEn] using hyF_tend.sub hcx_tend)

/-- Positive dilation code `z ↦ dilation c z` on `K = closure half` (for `c > 0`). -/
def dilCode (c : ℝ) : C(N42_1ChartRead.K, Sph) :=
  affCode c 0

theorem dilCode_apply {c : ℝ} (hc : 0 < c) (z : N42_1ChartRead.K) :
    dilCode c z = dilation c z.1 := by
  simp only [dilCode, affCode, hc, ↓reduceIte, ContinuousMap.coe_mk]
  cases h : z.1 using OnePoint.rec with
  | infty => rfl
  | coe w =>
    show pt ((c : ℂ) * w + 0) = dilation c (pt w)
    rw [add_zero]; rfl

theorem dilCode_maps (c : ℝ) (z : N42_1ChartRead.K) : dilCode c z ∈ closure half :=
  affCode_maps c 0 z

theorem tendsto_dilCode {cn : ℕ → ℝ} {c₀ : ℝ} (hc₀ : 0 < c₀) (hc : Tendsto cn atTop (𝓝 c₀)) :
    Tendsto (fun n => dilCode (cn n)) atTop (𝓝 (dilCode c₀)) :=
  tendsto_affCode hc₀ hc tendsto_const_nhds

/-- **Exact positive-dilation invariance of `realInvOf`**: if `h` has unique preimage `realPt x₀`
at `t` and `c > 0`, then `realInvOf t (compCode (h, dilCode c)) = c⁻¹ * x₀`! -/
theorem realInvOf_comp_dil {h : C(N42_1ChartRead.K, Sph)} {c : ℝ} (hc : 0 < c)
    {t : Sph} {x₀ : ℝ}
    (huniq : ∀ z : N42_1ChartRead.K, h z = t → z = ⟨realPt x₀, N4_5J.realPt_mem_closure _⟩)
    (hx₀ : h ⟨realPt x₀, N4_5J.realPt_mem_closure _⟩ = t) :
    realInvOf t (N42_1RecordOperations.compCode (h, dilCode c)) = c⁻¹ * x₀ := by
  have hdil : dilCode c ⟨realPt (c⁻¹ * x₀), N4_5J.realPt_mem_closure _⟩ = realPt x₀ := by
    rw [dilCode_apply hc]
    show pt ((c : ℂ) * ((c⁻¹ * x₀ : ℝ) : ℂ)) = pt (x₀ : ℂ)
    rw [← Complex.ofReal_mul, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
  have huniq_c : ∀ z : N42_1ChartRead.K, N42_1RecordOperations.compCode (h, dilCode c) z = t →
      z = ⟨realPt (c⁻¹ * x₀), N4_5J.realPt_mem_closure _⟩ := by
    intro z heq
    rw [N42_1RecordOperations.compCode_eq (dilCode_maps c) z] at heq
    have h1 := congrArg Subtype.val (huniq _ heq)
    rw [dilCode_apply hc z] at h1
    have hinv : ∀ w : Sph, dilation c⁻¹ (dilation c w) = w := fun w => by
      cases w using OnePoint.rec with
      | infty => rfl
      | coe u =>
        show pt ((c⁻¹ : ℂ) * ((c : ℂ) * u)) = pt u
        rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hc.ne', Complex.ofReal_one, one_mul]
    have hz := congrArg (dilation c⁻¹) h1
    rw [hinv] at hz
    apply Subtype.ext; rw [hz]
    show pt ((c⁻¹ : ℂ) * (x₀ : ℂ)) = pt ((c⁻¹ * x₀ : ℝ) : ℂ)
    rw [Complex.ofReal_mul]
  refine realInvOf_eq huniq_c ?_
  rw [N42_1RecordOperations.compCode_eq (dilCode_maps c)]
  simpa [hdil] using hx₀

/-- **Exact positive-dilation invariance of `canonNormAt`**:
`canonNormAt s (compCode (h, dilCode c)) (c⁻¹ * y₀) = canonNormAt s h y₀`! -/
theorem canonNormAt_comp_dil {s : Side} {h : C(N42_1ChartRead.K, Sph)} {c : ℝ} (hc : 0 < c)
    {y₀ x₁ : ℝ}
    (hu1 : ∀ z : N42_1ChartRead.K, h z = realPt s.opp.sign → z = ⟨realPt x₁, N4_5J.realPt_mem_closure _⟩)
    (hx₁ : h ⟨realPt x₁, N4_5J.realPt_mem_closure _⟩ = realPt s.opp.sign)
    (hlam : 0 < s.opp.sign * (x₁ - y₀)) :
    canonNormAt s (N42_1RecordOperations.compCode (h, dilCode c)) (c⁻¹ * y₀) = canonNormAt s h y₀ := by
  have hx_h : realInvOf (realPt s.opp.sign) h = x₁ := realInvOf_eq hu1 hx₁
  have hx_c : realInvOf (realPt s.opp.sign) (N42_1RecordOperations.compCode (h, dilCode c)) = c⁻¹ * x₁ :=
    realInvOf_comp_dil hc hu1 hx₁
  have hlam_c : s.opp.sign * (c⁻¹ * x₁ - c⁻¹ * y₀) = c⁻¹ * (s.opp.sign * (x₁ - y₀)) := by ring
  have hlam_c_pos : 0 < c⁻¹ * (s.opp.sign * (x₁ - y₀)) := mul_pos (inv_pos.2 hc) hlam
  ext z
  unfold canonNormAt
  rw [hx_h, hx_c, hlam_c]
  rw [N42_1RecordOperations.compCode_eq (affCode_maps _ _) z,
      N42_1RecordOperations.compCode_eq (affCode_maps _ _) z,
      N42_1RecordOperations.compCode_eq (dilCode_maps c)]
  congr 1; apply Subtype.ext
  rw [dilCode_apply hc]
  simp only [affCode, hlam, hlam_c_pos, ↓reduceIte, ContinuousMap.coe_mk]
  cases z.1 using OnePoint.rec with
  | infty => rfl
  | coe w =>
    show pt ((c : ℂ) * (((c⁻¹ * (s.opp.sign * (x₁ - y₀)) : ℝ) : ℂ) * w + ((c⁻¹ * y₀ : ℝ) : ℂ))) =
      pt (((s.opp.sign * (x₁ - y₀) : ℝ) : ℂ) * w + (y₀ : ℂ))
    congr 1; push_cast
    have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc.ne'
    field_simp [hcC]; ring

/-- **Exact `c`-cancellation in `canonRemActive`**: if `q₂ = compCode (dilCode d, compCode (q₁, dilCode c))`
with `c > 0, d > 0`, `q₁` injective on `K`, and `y₀, lam` are computed from `compCode (F, q₂)`,
then `canonRemActive s w q₂ yF (c⁻¹ * y₀') (c⁻¹ * lam')` equals the `q₁`-pulled-back wall with `d⁻¹ * m.1`
(zero dependence on `c`!)! -/
theorem canonRemActive_comp_dil {s : Side} {w : Word}
    {q₁ q₂ : C(N42_1ChartRead.K, Sph)} {c d : ℝ} (hc : 0 < c) (hd : 0 < d)
    (hq₁_inj : Function.Injective q₁) (hq₁_maps : ∀ z, q₁ z ∈ closure half)
    (hq₂_eq : q₂ = N42_1RecordOperations.compCode (dilCode d, N42_1RecordOperations.compCode (q₁, dilCode c)))
    {yF y₀' lam' : ℝ} (hlam' : 0 < lam')
    (hpre : ∀ m ∈ (w.atSide s.opp).reverse.filter (fun m => decide (m.1 ≠ yF)), m.1 ≠ 0 →
      ∃ r : ℝ, q₁ ⟨realPt r, N4_5J.realPt_mem_closure _⟩ = realPt (d⁻¹ * m.1)) :
    canonRemActive s w q₂ yF (c⁻¹ * y₀') (c⁻¹ * lam') =
    (let opp := w.atSide s.opp
     if yF = 0 then ⟨0, []⟩
     else
       let before := opp.reverse.filter (fun m => decide (m.1 ≠ yF))
       let inner := before.filter (fun m => decide (m.1 ≠ 0))
       let bot := -(before.foldl (fun acc m => acc + m.2) 0)
       let zeroJump := w.cum s.opp 0
       let rawSteps : List (ℝ × ℝ) :=
         (inner.map fun m => (s.sign * (realInvOf (realPt (d⁻¹ * m.1)) q₁ - y₀') / lam', m.2)) ++
         [(s.sign * (0 - y₀') / lam', zeroJump)]
       ⟨bot, rawSteps.filter (fun p => decide (p.2 ≠ 0))⟩) := by
  have hc_inv : 0 < c⁻¹ := inv_pos.2 hc
  have hcl : 0 < c⁻¹ * lam' := mul_pos hc_inv hlam'
  unfold canonRemActive
  by_cases hy0 : yF = 0
  · simp [hy0]
  · simp only [hy0, hcl, ↓reduceIte]
    congr 1; congr 1; congr 1
    · refine List.map_congr_left fun m hm => ?_
      have hm_bef := (List.mem_filter.1 hm).1
      have hm_ne : m.1 ≠ 0 := of_decide_eq_true (List.mem_filter.1 hm).2
      obtain ⟨r, hr⟩ := hpre m hm_bef hm_ne
      have hr1 : realInvOf (realPt (d⁻¹ * m.1)) q₁ = r :=
        realInvOf_eq (fun z hz => hq₁_inj (hz.trans hr.symm)) hr
      have hq₂_inj : Function.Injective q₂ := by
        rw [hq₂_eq]; intro z₁ z₂ heq
        rw [N42_1RecordOperations.compCode_eq (compCode_maps hq₁_maps (dilCode_maps c)) z₁,
            N42_1RecordOperations.compCode_eq (compCode_maps hq₁_maps (dilCode_maps c)) z₂] at heq
        rw [dilCode_apply hd, dilCode_apply hd] at heq
        have hd_inj : Function.Injective (dilation d) := fun a b h => by
          have hinv : ∀ w : Sph, dilation d⁻¹ (dilation d w) = w := fun w => by
            cases w using OnePoint.rec with
            | infty => rfl
            | coe u =>
              show pt ((d⁻¹ : ℂ) * ((d : ℂ) * u)) = pt u
              rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hd.ne', Complex.ofReal_one, one_mul]
          simpa [hinv] using congrArg (dilation d⁻¹) h
        have h1 := hd_inj heq
        rw [N42_1RecordOperations.compCode_eq (dilCode_maps c) z₁,
            N42_1RecordOperations.compCode_eq (dilCode_maps c) z₂] at h1
        have h2 := congrArg Subtype.val (hq₁_inj h1)
        rw [dilCode_apply hc z₁, dilCode_apply hc z₂] at h2
        have hc_inj : Function.Injective (dilation c) := fun a b h => by
          have hinv : ∀ w : Sph, dilation c⁻¹ (dilation c w) = w := fun w => by
            cases w using OnePoint.rec with
            | infty => rfl
            | coe u =>
              show pt ((c⁻¹ : ℂ) * ((c : ℂ) * u)) = pt u
              rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hc.ne', Complex.ofReal_one, one_mul]
          simpa [hinv] using congrArg (dilation c⁻¹) h
        exact Subtype.ext (hc_inj h2)
      have hr2_val : q₂ ⟨realPt (c⁻¹ * r), N4_5J.realPt_mem_closure _⟩ = realPt m.1 := by
        rw [hq₂_eq]
        have hinner : N42_1RecordOperations.compCode (q₁, dilCode c)
            ⟨realPt (c⁻¹ * r), N4_5J.realPt_mem_closure _⟩ = realPt (d⁻¹ * m.1) := by
          rw [N42_1RecordOperations.compCode_eq (dilCode_maps c)]
          have hc_eq : dilCode c ⟨realPt (c⁻¹ * r), N4_5J.realPt_mem_closure _⟩ = realPt r := by
            rw [dilCode_apply hc]; show pt ((c : ℂ) * ((c⁻¹ * r : ℝ) : ℂ)) = pt (r : ℂ)
            rw [← Complex.ofReal_mul, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
          simpa [hc_eq] using hr
        rw [N42_1RecordOperations.compCode_eq (compCode_maps hq₁_maps (dilCode_maps c))]
        simp only [hinner, dilCode_apply hd]
        show pt ((d : ℂ) * ((d⁻¹ * m.1 : ℝ) : ℂ)) = pt (m.1 : ℂ)
        rw [← Complex.ofReal_mul, ← mul_assoc, mul_inv_cancel₀ hd.ne', one_mul]
      have hr2 : realInvOf (realPt m.1) q₂ = c⁻¹ * r :=
        realInvOf_eq (fun z hz => hq₂_inj (hz.trans hr2_val.symm)) hr2_val
      rw [hr1, hr2]
      ext
      · show s.sign * (c⁻¹ * r - c⁻¹ * y₀') / (c⁻¹ * lam') = s.sign * (r - y₀') / lam'
        field_simp [hc.ne', hlam'.ne']; ring
      · rfl
    · simp only [List.cons.injEq, Prod.mk.injEq, and_true, true_and]
      field_simp [hc.ne', hlam'.ne']; ring

/-- Clean bundle of exact chart/domain properties for a full-ray pocket `p` of a simple half-chord `c`
disjoint from `s.opp.physicalRay` with `p.base = s.opp.physicalRay`. -/
theorem full_ray_pocket_props {s : Side} {c : Curve} {p : Pocket}
    (hsimp : c.Simple) (hhc : halfChord c) (hdisj : Disjoint c.trace s.opp.physicalRay)
    (hp : p.ofChord c) (hbase : p.base = s.opp.physicalRay) :
    IsOpen (points p.dom) ∧
    points p.dom ⊆ QuantumZipper.H ∧
    ContinuousOn p.chart (closure half) ∧
    InjOn p.chart (closure half) ∧
    MapsTo p.chart (closure half) (closure half) ∧
    (∀ z : ℂ, 0 < z.im → p.chart (pt z) ≠ pole) ∧
    DifferentiableOn ℂ (localCoord p.chart) QuantumZipper.H ∧
    InjOn (localCoord p.chart) QuantumZipper.H ∧
    localCoord p.chart '' QuantumZipper.H = points p.dom ∧
    p.chart (pt 0) = pt 0 ∧
    p.chart pole = pole ∧
    (∀ z : ℂ, 0 ≤ z.im → p.chart (pt z) ≠ pole) := by
  have hopen : IsOpen (points p.dom) := p.dom.isOpen
  have hsub_H : points p.dom ⊆ QuantumZipper.H := by
    obtain ⟨z₀, -, hz₀⟩ := hp.2.2.2.1
    intro w hw; exact (connectedComponentIn_subset _ _ (hz₀ ▸ hw)).1
  have hcont : ContinuousOn p.chart (closure half) := hp.2.2.2.2.1.1.1.2
  have hinj_cl : InjOn p.chart (closure half) := hp.2.2.2.2.1.2
  have hbij : BijOn p.chart half (onSphere p.dom) := hp.2.2.2.2.1.1.1.1.2.2.1
  have hmaps_cl : MapsTo p.chart (closure half) (closure half) :=
    (hbij.mapsTo.mono_right (by rintro _ ⟨w, hw, rfl⟩; exact ⟨w, hsub_H hw, rfl⟩)).closure_of_continuousOn hcont
  have hne_H : ∀ z : ℂ, 0 < z.im → p.chart (pt z) ≠ pole := fun z hz => by
    obtain ⟨w, -, hw⟩ := hbij.mapsTo ⟨z, hz, rfl⟩
    rw [← hw]; exact OnePoint.coe_ne_infty w
  have hdiff : DifferentiableOn ℂ (localCoord p.chart) QuantumZipper.H := fun z hz =>
    (hp.2.2.2.2.1.1.1.1.2.2.2.2 z ⟨z, hz, rfl⟩ (hne_H z hz)).differentiableWithinAt
  have hinj_H : InjOn (localCoord p.chart) QuantumZipper.H := fun z₁ hz₁ z₂ hz₂ heq => by
    have h1 : p.chart (pt z₁) = p.chart (pt z₂) := by
      rw [← N17_2Chart.pt_value (hne_H z₁ hz₁), ← N17_2Chart.pt_value (hne_H z₂ hz₂)]
      exact congrArg pt heq
    exact OnePoint.coe_injective (hbij.injOn ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, rfl⟩ h1)
  have himg_H : localCoord p.chart '' QuantumZipper.H = points p.dom := by
    ext w; constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨u, hu, huw⟩ := hbij.mapsTo ⟨z, hz, rfl⟩
      have : localCoord p.chart z = u := by
        show value (p.chart (pt z)) = u; rw [← huw]; rfl
      rwa [this]
    · intro hw
      obtain ⟨q, ⟨z, hz, rfl⟩, hqw⟩ := hbij.surjOn ⟨w, hw, rfl⟩
      exact ⟨z, hz, by show value (p.chart (pt z)) = w; rw [hqw]; rfl⟩
  -- Identify `p.chart (pt 0) = pt 0` and `p.chart pole = pole` from `hbase = s.opp.physicalRay`!
  have hcl_opp : closure s.opp.physicalRay ⊆ insert (pt 0) (insert pole s.opp.physicalRay) := by
    have hclosed : IsClosed (insert (pt 0) (insert pole s.opp.physicalRay)) := by
      rw [← isOpen_compl_iff]
      -- Complement is open in `Sph` because `insert (pt 0) (insert pole s.opp.physicalRay)` is the image of
      -- `{z : ℂ | z.im = 0 ∧ 0 ≤ s.opp.sign * z.re}` together with `pole`!
      rw [OnePoint.isOpen_iff_of_notMem (by simp)]
      have hpre : (OnePoint.coe ⁻¹' (insert (pt 0) (insert pole s.opp.physicalRay))ᶜ : Set ℂ) =
          {z : ℂ | z.im = 0 ∧ 0 ≤ s.opp.sign * z.re}ᶜ := by
        ext z; simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_setOf_eq,
          OnePoint.coe_ne_infty, false_or]
        constructor
        · intro h ⟨him, hre⟩; apply h
          rcases eq_or_lt_of_le hre with heq | hpos
          · left; have hz0 : z.re = 0 := by
              have hne : s.opp.sign ≠ 0 := by cases s <;> norm_num [Side.sign]
              exact (mul_eq_zero.1 heq.symm).resolve_left hne
            have : z = 0 := Complex.ext hz0 him; simp [this, pt]
          · right; refine ⟨z.re, hpos, ?_⟩
            have : z = (z.re : ℂ) := Complex.ext rfl (by simp [him]); simp [this, realPt, pt]
        · intro h hmem; apply h
          rcases hmem with h0 | ⟨x, hx, hzx⟩
          · have : z = 0 := OnePoint.coe_injective h0; simp [this]
          · have : z = (x : ℂ) := OnePoint.coe_injective hzx.symm; subst this; exact ⟨by simp, hx.le⟩
      rw [hpre]
      exact ((isClosed_eq Complex.continuous_im continuous_const).inter
        (isClosed_le continuous_const (continuous_const.mul Complex.continuous_re))).isOpen_compl
    exact closure_minimal (fun _ hz => Or.inr (Or.inr hz)) hclosed
  have hpt0_cl : p.chart (pt 0) ∈ closure s.opp.physicalRay := by
    have h0_mem : pt 0 ∈ closure p.side.physicalRay := by
      have ht : Tendsto (fun n : ℕ => realPt (p.side.sign / ((n : ℝ) + 1))) atTop (𝓝 (pt 0)) := by
        have h1 : Tendsto (fun n : ℕ => p.side.sign / ((n : ℝ) + 1)) atTop (𝓝 0) := by
          simpa using tendsto_const_div_atTop_nhds_zero_nat p.side.sign |>.comp (tendsto_add_atTop_nat 1)
        simpa [realPt] using (N1_1.continuous_pt.comp Complex.continuous_ofReal).tendsto 0 |>.comp h1
      exact mem_closure_of_tendsto ht (Eventually.of_forall fun n => ⟨p.side.sign / ((n : ℝ) + 1), by
        show 0 < p.side.sign * (p.side.sign / ((n : ℝ) + 1))
        rw [← mul_div_assoc, Side.sign_sq]; positivity, rfl⟩)
    have hsub_cl : p.side.physicalRay ⊆ closure half := fun _ ⟨x, _, rfl⟩ => N4_5J.realPt_mem_closure x
    have := hcont.image_closure_subset_closure_image (by rwa [closure_minimal hsub_cl isClosed_closure])
      (mem_image_of_mem _ h0_mem)
    simpa only [← Pocket.base, hbase] using this
  have hpole_cl : p.chart pole ∈ closure s.opp.physicalRay := by
    have hinf_mem : pole ∈ closure p.side.physicalRay := by
      have ht : Tendsto (fun n : ℕ => realPt (p.side.sign * ((n : ℝ) + 1))) atTop (𝓝 pole) := by
        have ht1 : Tendsto (fun n : ℕ => ((p.side.sign * ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (Filter.coclosedCompact ℂ) := by
          rw [Filter.coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
          have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)) atTop atTop :=
            tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
          refine h1.congr fun n => ?_
          have hsabs : |p.side.sign| = 1 := by cases p.side <;> norm_num [Side.sign]
          simp [Complex.norm_real, abs_mul, hsabs, abs_of_pos (show (0 : ℝ) < (n : ℝ) + 1 by positivity)]
        exact OnePoint.tendsto_coe_infty.comp ht1
      exact mem_closure_of_tendsto ht (Eventually.of_forall fun n => ⟨p.side.sign * ((n : ℝ) + 1), by
        show 0 < p.side.sign * (p.side.sign * ((n : ℝ) + 1))
        rw [← mul_assoc, Side.sign_sq, one_mul]; positivity, rfl⟩)
    have hsub_cl : p.side.physicalRay ⊆ closure half := fun _ ⟨x, _, rfl⟩ => N4_5J.realPt_mem_closure x
    have := hcont.image_closure_subset_closure_image (by rwa [closure_minimal hsub_cl isClosed_closure])
      (mem_image_of_mem _ hinf_mem)
    simpa only [← Pocket.base, hbase] using this
  have hpt0_mem : p.chart (pt 0) ∈ c.trace := by
    rw [hp.2.2.2.2.1.1.2.1]; exact ⟨p.first, ⟨hp.1, hp.2.1.le.trans hp.2.2.1⟩, rfl⟩
  have hpole_mem : p.chart pole ∈ c.trace := by
    rw [hp.2.2.2.2.1.1.2.2]; exact ⟨p.last, ⟨hp.1.trans hp.2.1.le, hp.2.2.1⟩, rfl⟩
  have hpt0_not_ray : p.chart (pt 0) ∉ s.opp.physicalRay := Set.disjoint_left.1 hdisj hpt0_mem
  have hpole_not_ray : p.chart pole ∉ s.opp.physicalRay := Set.disjoint_left.1 hdisj hpole_mem
  have hpt0_ne_pole : p.chart (pt 0) ≠ pole := by
    rw [hp.2.2.2.2.1.1.2.1, ← hhc.2.1]
    exact fun h => by
      have heq := hsimp ⟨hp.1, hp.2.1.le.trans hp.2.2.1⟩ ⟨zero_le_one, le_rfl⟩ h
      linarith [hp.2.1, hp.2.2.1]
  have hpt0 : p.chart (pt 0) = pt 0 := by
    rcases hcl_opp hpt0_cl with h | h | h
    · exact h
    · exact (hpt0_ne_pole h).elim
    · exact (hpt0_not_ray h).elim
  have hpole : p.chart pole = pole := by
    rcases hcl_opp hpole_cl with h | h | h
    · exfalso
      have := hinj_cl N1_1.pole_mem_closure_half (N1_1.pt_mem_cl le_rfl) (h.trans hpt0.symm)
      exact OnePoint.coe_ne_infty 0 this.symm
    · exact h
    · exact (hpole_not_ray h).elim
  have hfin : ∀ z : ℂ, 0 ≤ z.im → p.chart (pt z) ≠ pole := fun z hz h =>
    OnePoint.coe_ne_infty z (hinj_cl (N1_1.pt_mem_cl hz) N1_1.pole_mem_closure_half (h.trans hpole.symm))
  exact ⟨hopen, hsub_H, hcont, hinj_cl, hmaps_cl, hne_H, hdiff, hinj_H, himg_H, hpt0, hpole, hfin⟩

/-- If `p_a` and `p_b` are the `s.opp`-incident pockets of `c_a` and `c_b = c_a.map (dilation d)` (`d > 0`)
with `p_a.base = p_b.base = s.opp.physicalRay`, then `points p_b.dom = ((d : ℂ) * ·) '' points p_a.dom`! -/
theorem incident_dom_map_dilation {s : Side} {c_a c_b : Curve} {d : ℝ} (hd : 0 < d)
    (hsc : c_b = c_a.map (dilation d))
    (ha_simp : c_a.Simple) (ha_hc : halfChord c_a) (ha_disj : Disjoint c_a.trace s.opp.physicalRay)
    (hb_simp : c_b.Simple) (hb_hc : halfChord c_b) (hb_disj : Disjoint c_b.trace s.opp.physicalRay)
    (hinc_a : (incident c_a s.opp.sign).ofChord c_a) (hbase_a : (incident c_a s.opp.sign).base = s.opp.physicalRay)
    (hinc_b : (incident c_b s.opp.sign).ofChord c_b) (hbase_b : (incident c_b s.opp.sign).base = s.opp.physicalRay) :
    points (incident c_b s.opp.sign).dom = (fun z : ℂ => (d : ℂ) * z) '' points (incident c_a s.opp.sign).dom := by
  have hpa := full_ray_pocket_props ha_simp ha_hc ha_disj hinc_a hbase_a
  have hpb := full_ray_pocket_props hb_simp hb_hc hb_disj hinc_b hbase_b
  have hfin_eq : c_b.finiteTrace = (fun z : ℂ => (d : ℂ) * z) '' c_a.finiteTrace := by
    ext z; simp only [Curve.finiteTrace, Set.mem_setOf_eq, Set.mem_image, hsc]
    have hmap_tr : (c_a.map (dilation d)).trace = dilation d '' c_a.trace :=
      trace_map_univ (N17_2Rev.continuous_dilation hd).continuousOn (subset_univ _)
    rw [hmap_tr]; constructor
    · rintro ⟨w, hw, hwz⟩
      cases w using OnePoint.rec with
      | infty => exact (OnePoint.coe_ne_infty z hwz.symm).elim
      | coe u => exact ⟨u, hw, OnePoint.coe_injective hwz⟩
    · rintro ⟨u, hu, rfl⟩; exact ⟨pt u, hu, rfl⟩
  have hH_eq : QuantumZipper.H \ c_b.finiteTrace = (fun z : ℂ => (d : ℂ) * z) '' (QuantumZipper.H \ c_a.finiteTrace) := by
    rw [hfin_eq]; ext z; simp only [Set.mem_diff, Set.mem_image]
    constructor
    · rintro ⟨hzH, hzn⟩
      refine ⟨(d : ℂ)⁻¹ * z, ⟨?_, fun hu => hzn ⟨_, hu, by rw [← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 hd.ne'), one_mul]⟩⟩,
        by rw [← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 hd.ne'), one_mul]⟩
      show 0 < ((d : ℂ)⁻¹ * z).im
      have : (d : ℂ)⁻¹ = ((d⁻¹ : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      exact mul_pos (inv_pos.2 hd) hzH
    · rintro ⟨u, ⟨huH, hun⟩, rfl⟩
      refine ⟨?_, fun ⟨v, hv, hvu⟩ => hun (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hd.ne') hvu ▸ hv)⟩
      show 0 < ((d : ℂ) * u).im
      rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      exact mul_pos hd huH
  let hmul : ℂ ≃ₜ ℂ := Homeomorph.mulLeft₀ (d : ℂ) (Complex.ofReal_ne_zero.2 hd.ne')
  obtain ⟨z₀, hz₀, hdom_a⟩ := hinc_a.2.2.2.1
  obtain ⟨w₀, hw₀, hdom_b⟩ := hinc_b.2.2.2.1
  have himg_comp : (fun z : ℂ => (d : ℂ) * z) '' points (incident c_a s.opp.sign).dom =
      connectedComponentIn (QuantumZipper.H \ c_b.finiteTrace) (hmul z₀) := by
    rw [hdom_a, hH_eq]
    refine Set.Subset.antisymm ?_ ?_
    · exact (isPreconnected_connectedComponentIn.image hmul hmul.continuous.continuousOn).subset_connectedComponentIn
        (mem_image_of_mem _ (mem_connectedComponentIn hz₀))
        (Set.image_mono (connectedComponentIn_subset _ _))
    · intro y hy
      have hpre := (isPreconnected_connectedComponentIn.image hmul.symm hmul.symm.continuous.continuousOn).subset_connectedComponentIn
        ⟨hmul z₀, mem_connectedComponentIn (mem_image_of_mem _ hz₀), hmul.symm_apply_apply z₀⟩
        (by rintro _ ⟨v, hv, rfl⟩; obtain ⟨u, hu, huv⟩ := connectedComponentIn_subset _ _ hv; simpa [← huv] using hu)
      have hy' : hmul.symm y ∈ connectedComponentIn (QuantumZipper.H \ c_a.finiteTrace) z₀ :=
        hpre (mem_image_of_mem _ hy)
      exact ⟨hmul.symm y, hy', hmul.apply_symm_apply y⟩
  have hmem_ray : realPt (d * s.opp.sign) ∈ s.opp.physicalRay := by
    have hpos : 0 < d * s.opp.sign * s.opp.sign := by
      have hsq : s.opp.sign * s.opp.sign = 1 := by cases s <;> norm_num [Side.sign]
      rw [mul_assoc, hsq, mul_one]; exact hd
    cases s <;> simp [Side.physicalRay, Side.ray, Side.sign] at hpos ⊢ <;> linarith
  have hnot_cb : realPt (d * s.opp.sign) ∉ c_b.trace := Set.disjoint_right.1 hb_disj hmem_ray
  have hopen_C : IsOpen {z : ℂ | pt z ∉ c_b.trace} := c_b.isClosed_trace.isOpen_compl.preimage N1_1.continuous_pt
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.1 hopen_C ((d * s.opp.sign : ℝ) : ℂ) hnot_cb
  let U : Set ℂ := Metric.ball ((d * s.opp.sign : ℝ) : ℂ) r ∩ QuantumZipper.H
  have hU_sub : U ⊆ QuantumZipper.H \ c_b.finiteTrace := fun z ⟨hb, hH⟩ => ⟨hH, hr_ball hb⟩
  have hU_conn : IsConnected U := by
    refine ⟨⟨((d * s.opp.sign : ℝ) : ℂ) + (r / 2 : ℝ) * Complex.I, ?_, ?_⟩, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm]; simp [abs_of_pos hr_pos]; linarith
    · show 0 < (((d * s.opp.sign : ℝ) : ℂ) + (r / 2 : ℝ) * Complex.I).im; simp; linarith
    · exact ((convex_ball _ _).inter (convex_halfSpace_im_gt 0)).isPreconnected
  have hmeet_b : (U ∩ points (incident c_b s.opp.sign).dom).Nonempty := by
    have hmem_base : realPt (d * s.opp.sign) ∈ bank (incident c_b s.opp.sign).chart (incident c_b s.opp.sign).side := by
      rw [← Pocket.base, hbase_b]; exact hmem_ray
    obtain ⟨w, hw, hweq⟩ := hmem_base
    have hpre : ((fun z : ℂ => (incident c_b s.opp.sign).chart (pt z)) ⁻¹' (pt '' Metric.ball ((d * s.opp.sign : ℝ) : ℂ) r)) ∈
        𝓝[closure QuantumZipper.H] (value w) := by
      have hw_pt : w = pt (value w) := by obtain ⟨x, _, rfl⟩ := hw; simp [realPt, value]
      have hmem0 : (incident c_b s.opp.sign).chart (pt (value w)) ∈ pt '' Metric.ball ((d * s.opp.sign : ℝ) : ℂ) r := by
        rw [← hw_pt, hweq]; exact ⟨_, Metric.mem_ball_self hr_pos, rfl⟩
      exact (hpb.2.2.1.comp N1_1.continuous_pt.continuousOn (fun _ hz => N1_1.pt_mem_cl hz) (value w)
        (by obtain ⟨x, _, rfl⟩ := hw; simp [realPt, value, QuantumZipper.H, closure_H])).preimage_mem_nhdsWithin
        ((OnePoint.isOpenMap_coe _ Metric.isOpen_ball).mem_nhds hmem0)
    obtain ⟨u, huH, hub⟩ := exists_mem_H_of_mem_nhdsWithin_closure
      (by obtain ⟨x, _, rfl⟩ := hw; simp [realPt, value, QuantumZipper.H, closure_H]) hpre
    have hdom_u : localCoord (incident c_b s.opp.sign).chart u ∈ points (incident c_b s.opp.sign).dom :=
      hpb.2.2.2.2.2.2.2.2.1 ▸ mem_image_of_mem _ huH
    have hne := hpb.2.2.2.2.2.1 u huH
    obtain ⟨z, hzB, hzeq⟩ := hub
    have hzu : z = localCoord (incident c_b s.opp.sign).chart u := by
      rw [← N17_2Chart.pt_value hne] at hzeq; exact OnePoint.coe_injective hzeq
    exact ⟨z, ⟨hzB, hzu ▸ hpb.2.1 hdom_u⟩, hzu ▸ hdom_u⟩
  have hmeet_a : (U ∩ ((fun z : ℂ => (d : ℂ) * z) '' points (incident c_a s.opp.sign).dom)).Nonempty := by
    have hmem_ray_a : realPt s.opp.sign ∈ s.opp.physicalRay := by cases s <;> simp [Side.physicalRay, Side.ray, Side.sign]
    have hmem_base : realPt s.opp.sign ∈ bank (incident c_a s.opp.sign).chart (incident c_a s.opp.sign).side := by
      rw [← Pocket.base, hbase_a]; exact hmem_ray_a
    obtain ⟨w, hw, hweq⟩ := hmem_base
    have hpre : ((fun z : ℂ => (incident c_a s.opp.sign).chart (pt z)) ⁻¹' (pt '' Metric.ball ((s.opp.sign : ℝ) : ℂ) (r / d))) ∈
        𝓝[closure QuantumZipper.H] (value w) := by
      have hw_pt : w = pt (value w) := by obtain ⟨x, _, rfl⟩ := hw; simp [realPt, value]
      have hmem0 : (incident c_a s.opp.sign).chart (pt (value w)) ∈ pt '' Metric.ball ((s.opp.sign : ℝ) : ℂ) (r / d) := by
        rw [← hw_pt, hweq]; exact ⟨_, Metric.mem_ball_self (div_pos hr_pos hd), rfl⟩
      exact (hpa.2.2.1.comp N1_1.continuous_pt.continuousOn (fun _ hz => N1_1.pt_mem_cl hz) (value w)
        (by obtain ⟨x, _, rfl⟩ := hw; simp [realPt, value, QuantumZipper.H, closure_H])).preimage_mem_nhdsWithin
        ((OnePoint.isOpenMap_coe _ Metric.isOpen_ball).mem_nhds hmem0)
    obtain ⟨u, huH, hub⟩ := exists_mem_H_of_mem_nhdsWithin_closure
      (by obtain ⟨x, _, rfl⟩ := hw; simp [realPt, value, QuantumZipper.H, closure_H]) hpre
    have hdom_u : localCoord (incident c_a s.opp.sign).chart u ∈ points (incident c_a s.opp.sign).dom :=
      hpa.2.2.2.2.2.2.2.2.1 ▸ mem_image_of_mem _ huH
    have hne := hpa.2.2.2.2.2.1 u huH
    obtain ⟨z, hzB, hzeq⟩ := hub
    have hzu : z = localCoord (incident c_a s.opp.sign).chart u := by
      rw [← N17_2Chart.pt_value hne] at hzeq; exact OnePoint.coe_injective hzeq
    refine ⟨(d : ℂ) * z, ⟨?_, ?_⟩, z, hzu ▸ hdom_u, rfl⟩
    · rw [Metric.mem_ball, dist_eq_norm, show ((d * s.opp.sign : ℝ) : ℂ) = (d : ℂ) * (s.opp.sign : ℂ) by push_cast; rfl,
        ← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hd.le]
      rw [Metric.mem_ball, dist_eq_norm] at hzB
      exact (mul_lt_mul_of_pos_left hzB hd).trans_eq (mul_div_cancel₀ r hd.ne')
    · show 0 < ((d : ℂ) * z).im
      rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      exact mul_pos hd (hzu ▸ hpa.2.1 hdom_u)
  obtain ⟨u_b, hu_bU, hu_bD⟩ := hmeet_b
  obtain ⟨u_a, hu_aU, hu_aD⟩ := hmeet_a
  have hU_in_b : U ⊆ points (incident c_b s.opp.sign).dom := by
    rw [hdom_b] at hu_bD ⊢
    rw [← connectedComponentIn_eq hu_bD]
    exact hU_conn.isPreconnected.subset_connectedComponentIn hu_bU hU_sub
  have hu_a_in_b : u_a ∈ connectedComponentIn (QuantumZipper.H \ c_b.finiteTrace) w₀ := by
    rw [← hdom_b]; exact hU_in_b hu_aU
  have hu_a_in_a : u_a ∈ connectedComponentIn (QuantumZipper.H \ c_b.finiteTrace) (hmul z₀) :=
    himg_comp ▸ hu_aD
  rw [hdom_b, himg_comp, ← connectedComponentIn_eq hu_a_in_b, ← connectedComponentIn_eq hu_a_in_a]

/-- Any positive dilation of a `s.opp`-ray mark pulls back to a real preimage under `qa = wallChartAt s.opp s.opp.sign a.path`! -/
theorem exists_real_preimage_opp_mark_gen {s : Side} {c : Curve} {d : ℝ} (hd : 0 < d)
    (hinc : (incident c s.opp.sign).ofChord c) (hbase : (incident c s.opp.sign).base = s.opp.physicalRay)
    (hspec : EqOn (N7_3Pocket.fillChart (N7_3Pocket.wallChartAt s.opp s.opp.sign c)) (incident c s.opp.sign).chart (closure half))
    {x : ℝ} (hx : x ∈ s.opp.ray) :
    ∃ r : ℝ, r ∈ s.opp.ray ∧ N7_3Pocket.wallChartAt s.opp s.opp.sign c ⟨realPt r, N4_5J.realPt_mem_closure _⟩ = realPt (d⁻¹ * x) := by
  have hdx : d⁻¹ * x ∈ s.opp.ray := by
    cases s <;> simp [Side.ray] at hx ⊢
    · exact mul_pos (inv_pos.2 hd) hx
    · exact mul_neg_of_pos_of_neg (inv_pos.2 hd) hx
  have hmem : realPt (d⁻¹ * x) ∈ (incident c s.opp.sign).base := by
    rw [hbase]; exact ⟨d⁻¹ * x, hdx, rfl⟩
  obtain ⟨w, ⟨r, hr, rfl⟩, hweq⟩ := hmem
  refine ⟨r, hr, ?_⟩
  rw [← fillChart_apply, hspec (N4_5J.realPt_mem_closure r), hweq]

/-- Preimages of `pt 0` and `realPt s.opp.sign` under `h = compCode (F, compCode (dilCode d, qa))`! -/
theorem exists_real_preimages_strip_gen {s : Side} {F : C(N42_1ChartRead.K, Sph)} {c : Curve} {d : ℝ} (hd : 0 < d)
    {yF xF : ℝ} (hyF : F ⟨realPt yF, N4_5J.realPt_mem_closure _⟩ = pt 0)
    (hxF : F ⟨realPt xF, N4_5J.realPt_mem_closure _⟩ = realPt s.opp.sign)
    (hlamF : 0 < s.opp.sign * (xF - yF))
    (hyF_ray : yF = 0 ∨ yF ∈ s.opp.ray) (hxF_ray : xF ∈ s.opp.ray)
    (hinc : (incident c s.opp.sign).ofChord c) (hbase : (incident c s.opp.sign).base = s.opp.physicalRay)
    (hqa0_pt : (incident c s.opp.sign).chart (pt 0) = pt 0)
    (hspec : EqOn (N7_3Pocket.fillChart (N7_3Pocket.wallChartAt s.opp s.opp.sign c)) (incident c s.opp.sign).chart (closure half)) :
    let qa := N7_3Pocket.wallChartAt s.opp s.opp.sign c
    let h := N42_1RecordOperations.compCode (F, N42_1RecordOperations.compCode (dilCode d, qa))
    ∃ y' x₁' : ℝ,
      h ⟨realPt y', N4_5J.realPt_mem_closure _⟩ = pt 0 ∧
      h ⟨realPt x₁', N4_5J.realPt_mem_closure _⟩ = realPt s.opp.sign ∧
      0 < s.opp.sign * (x₁' - y') ∧ (y' = 0 ↔ yF = 0) := by
  intro qa h
  have hqa_maps : ∀ z : N42_1ChartRead.K, qa z ∈ closure half := fun z => by
    rw [← fillChart_apply qa z, hspec z.2]
    have hdom_sub : onSphere (incident c s.opp.sign).dom ⊆ half := by
      rintro _ ⟨w, hw, rfl⟩
      obtain ⟨z₀, -, hz₀⟩ := hinc.2.2.2.1
      exact ⟨w, (connectedComponentIn_subset _ _ (hz₀ ▸ hw)).1, rfl⟩
    exact (hinc.2.2.2.2.1.1.1.1.2.2.1.mapsTo.mono_right hdom_sub).closure_of_continuousOn
      hinc.2.2.2.2.1.1.1.2 z.2
  have hqa0 : qa ⟨pt 0, N1_1.pt_mem_cl le_rfl⟩ = pt 0 := by
    rw [← fillChart_apply qa, hspec (N1_1.pt_mem_cl le_rfl)]; exact hqa0_pt
  obtain ⟨x₁', hx1'_ray, hx1'_eq⟩ := exists_real_preimage_opp_mark_gen hd hinc hbase hspec hxF_ray
  have hh_apply : ∀ r : ℝ, h ⟨realPt r, N4_5J.realPt_mem_closure _⟩ =
      F ⟨dilation d (qa ⟨realPt r, N4_5J.realPt_mem_closure _⟩), mapsTo_dilation hd (hqa_maps _)⟩ := fun r => by
    dsimp only [h]
    rw [N42_1RecordOperations.compCode_eq (compCode_maps (dilCode_maps d) hqa_maps)]
    congr 1; apply Subtype.ext
    rw [N42_1RecordOperations.compCode_eq hqa_maps, dilCode_apply hd]
  have hx1'_h : h ⟨realPt x₁', N4_5J.realPt_mem_closure _⟩ = realPt s.opp.sign := by
    rw [hh_apply, hx1'_eq]
    have hd_eq : dilation d (realPt (d⁻¹ * xF)) = realPt xF := by
      show pt ((d : ℂ) * ((d⁻¹ * xF : ℝ) : ℂ)) = pt (xF : ℂ)
      rw [← Complex.ofReal_mul, ← mul_assoc, mul_inv_cancel₀ hd.ne', one_mul]
    simpa [hd_eq] using hxF
  rcases hyF_ray with rfl | hyF_in
  · refine ⟨0, x₁', ?_, hx1'_h, ?_, by simp⟩
    · rw [hh_apply]; simp only [realPt, Complex.ofReal_zero]
      have hd0 : dilation d (pt 0) = pt 0 := by show pt ((d : ℂ) * 0) = pt 0; simp
      simpa [hqa0, hd0, realPt] using hyF
    · cases s <;> simp [Side.ray, Side.sign] at hx1'_ray ⊢ <;> linarith
  · obtain ⟨y', hy'_ray, hy'_eq⟩ := exists_real_preimage_opp_mark_gen hd hinc hbase hspec hyF_in
    have hy'_h : h ⟨realPt y', N4_5J.realPt_mem_closure _⟩ = pt 0 := by
      rw [hh_apply, hy'_eq]
      have hd_eq : dilation d (realPt (d⁻¹ * yF)) = realPt yF := by
        show pt ((d : ℂ) * ((d⁻¹ * yF : ℝ) : ℂ)) = pt (yF : ℂ)
        rw [← Complex.ofReal_mul, ← mul_assoc, mul_inv_cancel₀ hd.ne', one_mul]
      simpa [hd_eq] using hyF
    have hy'_ne : y' ≠ 0 := by cases s <;> simp [Side.ray] at hy'_ray <;> linarith
    have hyF_ne : yF ≠ 0 := by cases s <;> simp [Side.ray] at hyF_in <;> linarith
    -- Orientation preservation on `s.opp.ray`: since `qa` is injective continuous on `closure half` sending `0 ↦ 0`
    -- and `s.opp.ray → s.opp.ray`, `s.opp.sign * y' < s.opp.sign * x₁'` iff `s.opp.sign * (d⁻¹ * yF) < s.opp.sign * (d⁻¹ * xF)`!
    have hord' : 0 < s.opp.sign * (x₁' - y') := by
      -- Continuous injective real map `φ(t) = s.opp.sign * (value (qa (realPt (s.opp.sign * t)))).re` on `[0, ∞)`
      -- has `φ(0) = 0` and `φ(t) > 0` for `t > 0`, hence is strictly increasing by IVT!
      let φ : ℝ → ℝ := fun t => s.opp.sign * (value (qa ⟨realPt (s.opp.sign * t), N4_5J.realPt_mem_closure _⟩)).re
      have hφ0 : φ 0 = 0 := by simp [φ, realPt, hqa0, value]
      have hφ_pos : ∀ t > 0, 0 < φ t := fun t ht => by
        have htr : s.opp.sign * t ∈ s.opp.ray := by cases s <;> simp [Side.ray, Side.sign] <;> linarith
        have hmem : qa ⟨realPt (s.opp.sign * t), N4_5J.realPt_mem_closure _⟩ ∈ s.opp.physicalRay := by
          rw [← fillChart_apply qa, hspec (N4_5J.realPt_mem_closure _), ← hbase]
          exact ⟨realPt (s.opp.sign * t), ⟨s.opp.sign * t, htr, rfl⟩, rfl⟩
        obtain ⟨u, hu, hueq⟩ := hmem
        simp only [φ, hueq, realPt, value, Complex.ofReal_re]
        cases s <;> simp [Side.ray, Side.sign] at hu ⊢ <;> linarith
      have hφ_cont : ContinuousOn φ (Set.Ici 0) := by
        intro t ht
        have hne : qa ⟨realPt (s.opp.sign * t), N4_5J.realPt_mem_closure _⟩ ≠ pole := by
          by_cases ht0 : t = 0
          · subst ht0; simp [realPt, hqa0, OnePoint.coe_ne_infty]
          · have htr : s.opp.sign * t ∈ s.opp.ray := by
              have htp : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
              cases s <;> simp [Side.ray, Side.sign] <;> linarith
            have hmem : qa ⟨realPt (s.opp.sign * t), N4_5J.realPt_mem_closure _⟩ ∈ s.opp.physicalRay := by
              rw [← fillChart_apply qa, hspec (N4_5J.realPt_mem_closure _), ← hbase]
              exact ⟨realPt (s.opp.sign * t), ⟨s.opp.sign * t, htr, rfl⟩, rfl⟩
            obtain ⟨u, _, hueq⟩ := hmem; rw [hueq]; exact OnePoint.coe_ne_infty _
        have hinner : Continuous fun r : ℝ => qa ⟨realPt (s.opp.sign * r), N4_5J.realPt_mem_closure _⟩ :=
          qa.continuous.comp (Continuous.subtype_mk ((N1_1.continuous_pt.comp Complex.continuous_ofReal).comp
            (continuous_const.mul continuous_id)) _)
        exact (((continuous_const.mul Complex.continuous_re).continuousAt.comp
          (N4_5.continuousAt_value hne)).comp hinner.continuousAt).continuousWithinAt
      have hφ_inj : InjOn φ (Set.Ici 0) := fun t₁ ht₁ t₂ ht₂ heq => by
        have h12 : qa ⟨realPt (s.opp.sign * t₁), N4_5J.realPt_mem_closure _⟩ =
            qa ⟨realPt (s.opp.sign * t₂), N4_5J.realPt_mem_closure _⟩ := by
          have hreal : ∀ t ≥ 0, qa ⟨realPt (s.opp.sign * t), N4_5J.realPt_mem_closure _⟩ = realPt (s.opp.sign * φ t) := fun t ht => by
            have hsq : s.opp.sign * s.opp.sign = 1 := by cases s <;> norm_num [Side.sign]
            by_cases ht0 : t = 0
            · subst ht0; simp [φ, realPt, hqa0, value]
            · have htr : s.opp.sign * t ∈ s.opp.ray := by
                have htp : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
                cases s <;> simp [Side.ray, Side.sign] <;> linarith
              have hmem : qa ⟨realPt (s.opp.sign * t), N4_5J.realPt_mem_closure _⟩ ∈ s.opp.physicalRay := by
                rw [← fillChart_apply qa, hspec (N4_5J.realPt_mem_closure _), ← hbase]
                exact ⟨realPt (s.opp.sign * t), ⟨s.opp.sign * t, htr, rfl⟩, rfl⟩
              obtain ⟨u, _, hueq⟩ := hmem
              simp only [φ, hueq, realPt, value, Complex.ofReal_re, ← mul_assoc, hsq, one_mul]
          rw [hreal t₁ ht₁, hreal t₂ ht₂, heq]
        have hqa_inj : Function.Injective qa := fun z₁ z₂ hz => by
          rw [← fillChart_apply qa z₁, ← fillChart_apply qa z₂, hspec z₁.2, hspec z₂.2] at hz
          exact Subtype.ext (hinc.2.2.2.2.1.2 z₁.2 z₂.2 hz)
        have hpt := congrArg Subtype.val (hqa_inj h12)
        have hmul := Complex.ofReal_injective (OnePoint.coe_injective hpt)
        have hsne : s.opp.sign ≠ 0 := by cases s <;> norm_num [Side.sign]
        exact mul_left_cancel₀ hsne hmul
      -- Strict monotonicity on `[0, ∞)` by IVT (from `φ 0 = 0 < φ t`):
      have hsq : s.opp.sign * s.opp.sign = 1 := by cases s <;> norm_num [Side.sign]
      set ty := s.opp.sign * y'
      set tx := s.opp.sign * x₁'
      have hty_pos : 0 < ty := by cases s <;> simp [ty, Side.ray, Side.sign] at hy'_ray ⊢ <;> linarith
      have htx_pos : 0 < tx := by cases s <;> simp [tx, Side.ray, Side.sign] at hx1'_ray ⊢ <;> linarith
      have hφ_ty : φ ty = d⁻¹ * (s.opp.sign * yF) := by
        simp only [φ, ty, ← mul_assoc, hsq, one_mul, hy'_eq, realPt, value, Complex.ofReal_re]; ring
      have hφ_tx : φ tx = d⁻¹ * (s.opp.sign * xF) := by
        simp only [φ, tx, ← mul_assoc, hsq, one_mul, hx1'_eq, realPt, value, Complex.ofReal_re]; ring
      have hφ_lt : φ ty < φ tx := by
        rw [hφ_ty, hφ_tx]; have : 0 < d⁻¹ * (s.opp.sign * (xF - yF)) := mul_pos (inv_pos.2 hd) hlamF; linarith
      have hty_lt_tx : ty < tx := by
        by_contra hle; push_neg at hle
        rcases hle.eq_or_lt with heq | hlt
        · rw [heq] at hφ_lt; exact lt_irrefl _ hφ_lt
        · -- `0 < tx < ty` and `0 = φ 0 < φ ty < φ tx`: IVT on `[0, tx]` hits `φ ty`, contradicting `hφ_inj`!
          have hmem_Icc : φ ty ∈ Set.Icc (φ 0) (φ tx) := ⟨hφ0.symm ▸ (hφ_pos ty hty_pos).le, hφ_lt.le⟩
          obtain ⟨t₀, ht₀, hφt₀⟩ := intermediate_value_Icc htx_pos.le (hφ_cont.mono (fun r hr => hr.1)) hmem_Icc
          have heqt := hφ_inj ht₀.1 hty_pos.le hφt₀
          linarith [ht₀.2]
      have : s.opp.sign * (x₁' - y') = tx - ty := by dsimp only [tx, ty]; ring
      linarith
    exact ⟨y', x₁', hy'_h, hx1'_h, hord', by simp [hy'_ne, hyF_ne]⟩

/-- **Global uniqueness of `a.zipChart t` preimages on `s.opp.physicalRay`**:
for any regular non-terminal active stage `a` with `Disjoint a.path.trace s.opp.physicalRay`,
every `realPt y ∈ s.opp.physicalRay` has a UNIQUE preimage in `K = closure half`, lying at
`realPt x ∈ s.opp.physicalRay` with `x = ±rightImg (±W) (|y|) t - a.W t`! -/
theorem zipChart_unique_preimage_opp {s : Side} {a : Stage}
    (hgen : a.generated) (hWc : Continuous a.W) (hW0 : a.W 0 = 0)
    (hadisj : Disjoint a.path.trace s.opp.physicalRay)
    {t : ℝ≥0} (ht_pos : 0 < t) (ht_le : (t : ℝ≥0∞) ≤ a.life) (htop : a.life ≠ ⊤)
    (ht_eq : (t : ℝ≥0∞) = a.life)
    (hzc_cont : ContinuousOn (a.zipChart t) (closure half))
    (hzc_H : ∀ z ∈ QuantumZipper.H, a.zipChart t (pt z) = pt (a.unzip t z))
    (hzc_pole : a.zipChart t pole = pole)
    (hzc_zero : a.zipChart t (pt 0) = pt (a.η t))
    {y : ℝ} (hy : y ∈ s.opp.ray) :
    let W := a.toDrive.realDriver
    let x : ℝ := match s.opp with
      | .right => MartChar.RealFlow.rightImg W y t - a.W t
      | .left => -MartChar.RealFlow.rightImg (fun r => -W r) (-y) t - a.W t
    x ∈ s.opp.ray ∧
    a.zipChart t (realPt x) = realPt y ∧
    ∀ z : N42_1ChartRead.K, a.zipChart t z.1 = realPt y → z = ⟨realPt x, N4_5J.realPt_mem_closure _⟩ := by
  intro W x
  have hWc' : Continuous W := hWc.comp continuous_real_toNNReal
  have hW0' : W 0 = 0 := by simpa [W, Drive.realDriver] using hW0
  have hWt : W t = a.W t := by simp [W, Drive.realDriver]
  have hzc_cl := N42_1ClosedChart.zipChart_closed hgen hWc hW0 ht_pos ht_le
  have hZ_real : ∀ r : ℝ, a.zipChart t (realPt r) = pt (extendFrom QuantumZipper.H (a.unzip t) (r : ℂ)) := fun r => by
    have he := hzc_cl.2.2.2.2.2 (N4_5J.realPt_mem_closure r)
    change a.zipChart t (pt (r : ℂ)) = _
    rw [he, N4_6Zip.uzChart_coe_of_mem (by simp [QuantumZipper.Hbar] : (r : ℂ) ∈ QuantumZipper.Hbar)]; rfl
  have hη := InteractingSLE.GB7a.isLoewnerTraceLT_of_agree hgen.1 ht_le (U := W) fun _ _ _ => rfl
  have hηc : ContinuousOn (fun r : ℝ => a.η r.toNNReal) (Set.Icc 0 (t : ℝ)) :=
    hgen.1.2.1.comp continuous_real_toNNReal.continuousOn fun r hr =>
      (ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 hr.2)).trans ht_le
  have hB := InteractingSLE.TraceClose.hasBdryLimits_of_isLoewnerTraceLT hη hWc' hW0' (NNReal.coe_pos.2 ht_pos) hηc
  have ha_track_eq : pt '' a.track t ⊆ a.path.trace := by
    rintro _ ⟨_, ⟨r, hr, rfl⟩, rfl⟩
    have hgood := PathMeasurable.good_of_generated hgen
    rw [PathMeasurable.path_eq_raw hgood, N4_1.trace_ofRaw]
    rcases eq_or_lt_of_le hr.2 with rfl | hlt
    · refine ⟨1, ?_⟩
      rw [PathMeasurable.raw_apply, if_pos hgood, N6_2.fromTime_one]; simp [Stage.endPoint, htop, ht_eq ▸ ENNReal.toNNReal_coe]
    · let vr : unitInterval := ⟨(r : ℝ) / (1 + (r : ℝ)), div_nonneg r.coe_nonneg (by positivity),
        (div_le_one (by positivity)).2 (by linarith)⟩
      refine ⟨vr, ?_⟩
      rw [PathMeasurable.raw_apply, if_pos hgood]; unfold Stage.fromTime
      have h1 : 1 - (vr : ℝ) = 1 / (1 + (r : ℝ)) := by dsimp only [vr]; field_simp [show (1 : ℝ) + r ≠ 0 by positivity]; ring
      have h2 : ((vr : ℝ) / (1 - (vr : ℝ))).toNNReal = r := by
        rw [h1]; dsimp only [vr]; rw [div_div_eq_mul_div, mul_one_div, div_self (by positivity), Real.toNNReal_coe]
      rw [h2, if_pos (by show (vr : ℝ) < 1; dsimp only [vr]; rw [div_lt_one (by positivity)]; linarith)]
  have hfill_a : closure (QuantumZipper.fwdHull W t) = closure (InteractingSLE.fillH (a.track t)) := by
    have h1 := InteractingSLE.TraceClose.fwdHull_eq_fillH_of_isLoewnerTraceLT hη hWc' hW0' (NNReal.coe_pos.2 ht_pos) hηc
    rw [N2_8.image_real_Icc a.η t.coe_nonneg, Real.toNNReal_coe] at h1
    exact congrArg closure h1
  have hy0 : y ≠ 0 := fun h0 => by rw [h0] at hy; simp [Side.ray] at hy
  have halive : ∃ u : ℝ → ℂ, QuantumZipper.IsForwardSol W (y : ℂ) t u := by
    refine InteractingSLE.Aux10.exists_isForwardSol_of_notMem_closure hWc' hW0' t.coe_nonneg hy0 fun hmem => ?_
    rw [hfill_a] at hmem
    have hZcomp : IsCompact (a.track t) := isCompact_Icc.image (N2_5.continuous_eta_of_generated hgen)
    have hZH : a.track t ⊆ QuantumZipper.Hbar := fun _ ⟨r, hr, hz⟩ =>
      hz ▸ hgen.2.1 r ((ENNReal.coe_le_coe.2 hr.2).trans ht_le)
    cases s with
    | right =>
      have hyn : y < 0 := by have : 0 < (-1 : ℝ) * y := hy; linarith
      obtain ⟨z, hz, him, hre⟩ := InteractingSLE.Sec7.R6Fd.exists_real_le_of_mem_closure_fillH hZcomp hZH hmem
      have hz_eq : pt z = realPt z.re := congrArg pt (Complex.ext rfl (by simp [him]))
      exact Set.disjoint_left.1 hadisj (ha_track_eq (mem_image_of_mem pt hz))
        ⟨z.re, by show 0 < (-1 : ℝ) * z.re; linarith, hz_eq.symm⟩
    | left =>
      have hyp : 0 < y := by simpa [Side.opp, Side.ray, Side.sign] using hy
      obtain ⟨z, hz, him, hre⟩ := InteractingSLE.Sec7.R6Fd.exists_real_ge_of_mem_closure_fillH hZcomp hZH hmem
      have hz_eq : pt z = realPt z.re := congrArg pt (Complex.ext rfl (by simp [him]))
      exact Set.disjoint_left.1 hadisj (ha_track_eq (mem_image_of_mem pt hz))
        ⟨z.re, by show 0 < (1 : ℝ) * z.re; linarith, hz_eq.symm⟩
  obtain ⟨u, hu⟩ := halive
  have hfu : QuantumZipper.fwdMap W t (y : ℂ) = u t := QuantumZipper.F1.fwdMap_eq_of_isForwardSol hu ⟨t.coe_nonneg, le_rfl⟩
  have him : (u t).im = 0 := QuantumZipper.im_isForwardSol_real hWc' t.coe_nonneg hu t ⟨t.coe_nonneg, le_rfl⟩
  have hut : u t = (x : ℂ) := by
    refine Complex.ext ?_ (by simp [him])
    cases s with
    | left =>
      have hyp : 0 < y := by simpa [Side.opp, Side.ray, Side.sign] using hy
      have hfl := InteractingSLE.WangWu.rightImg_sub_eq_re_fwdMap hWc' hW0' t.coe_nonneg hyp hu
      rw [hfu, hWt] at hfl; simpa [x, Side.opp] using hfl.symm
    | right =>
      have hyn : y < 0 := by have : 0 < (-1 : ℝ) * y := hy; linarith
      have hfl := InteractingSLE.WangWu.neg_rightImg_neg_sub_eq_re_fwdMap hWc' hW0' t.coe_nonneg hyn hu
      rw [hfu, hWt] at hfl; simpa [x, Side.opp] using hfl.symm
  have hx_ray : x ∈ s.opp.ray := by
    obtain ⟨_, _, _, _, hside⟩ := N4_1.real_forward_closed hWc' hW0' (NNReal.coe_pos.2 ht_pos) hy0 hu
    have hs := hside t ⟨t.coe_nonneg, le_rfl⟩
    rw [add_sub_cancel_right, hut, Complex.ofReal_re] at hs
    cases s with
    | right => exact by simpa [Side.opp, Side.ray, Side.sign] using hs.mp (by simpa [Side.opp, Side.ray, Side.sign] using hy)
    | left =>
      have hyp : 0 < y := by simpa [Side.opp, Side.ray, Side.sign] using hy
      have hle : 0 ≤ x := not_lt.1 (mt hs.mpr (not_lt.2 hyp.le))
      have hne0 : x ≠ 0 := fun h0 => by
        have hfl := InteractingSLE.WangWu.rightImg_sub_eq_re_fwdMap hWc' hW0' t.coe_nonneg hyp hu
        have h1 : x = (u t).re := by simp [hut]
        have hal : MartChar.RealFlow.Alive W y t :=
          ⟨_, InteractingSLE.WangWu.isPosSol_of_isForwardSol hWc' hW0' hyp hu⟩
        have hlt := hal.lt_gImg hWc' ⟨t.coe_nonneg, le_rfl⟩
        rw [← MartChar.RealFlow.rightImg_eq_gImg hWc' t.coe_nonneg hal] at hlt
        change W t < MartChar.RealFlow.rightImg W y t at hlt
        simp only [x, Side.opp, hWt] at h0; linarith
      simpa [Side.opp, Side.ray, Side.sign] using lt_of_le_of_ne hle hne0.symm
  have hzip_x : a.zipChart t (realPt x) = realPt y := by
    rw [hZ_real]; congr 1
    have h1 := InteractingSLE.Sec7.SideHeight.extendFrom_eq_of_isForwardSol' hB hWc' hW0' t.coe_nonneg
      (show (y : ℂ) ∈ QuantumZipper.Hbar by simp [QuantumZipper.Hbar]) hu
    rwa [hut] at h1
  refine ⟨hx_ray, hzip_x, fun z hz => ?_⟩
  rcases z with ⟨w, hw⟩
  cases w using OnePoint.rec with
  | infty => exact (OnePoint.coe_ne_infty _ (hzc_pole.symm.trans hz).symm).elim
  | coe c =>
    have hc_im : 0 ≤ c.im := N1_1.mem_closure_half hw
    by_cases hpos_im : 0 < c.im
    · have h1 := hzc_H c hpos_im; rw [hz] at h1
      have h2 : a.unzip t c = (y : ℂ) := OnePoint.coe_injective h1.symm
      have him_inv : 0 < (a.unzip t c).im := QuantumZipper.RS.fwdMapInv_mem_H hWc' hW0' t.coe_nonneg hpos_im
      rw [h2, Complex.ofReal_im] at him_inv; exact (lt_irrefl 0 him_inv).elim
    · have hc_zero : c.im = 0 := le_antisymm (not_lt.1 hpos_im) hc_im
      have hc_real : pt c = realPt c.re := congrArg pt (Complex.ext rfl (by simp [hc_zero]))
      rw [hc_real] at hz
      have hy_not_track : (y : ℂ) ∉ a.track t := fun hmem =>
        Set.disjoint_left.1 hadisj (ha_track_eq (mem_image_of_mem pt hmem)) ⟨y, hy, rfl⟩
      have hext_eq : extendFrom QuantumZipper.H (a.unzip t) (c.re : ℂ) = (y : ℂ) :=
        OnePoint.coe_injective (by rwa [← hZ_real])
      by_cases hcre0 : c.re = 0
      · rw [hcre0] at hz
        have hη_mem : pt (a.η t) ∈ a.path.trace := ha_track_eq (mem_image_of_mem pt ⟨t, ⟨zero_le _, le_rfl⟩, rfl⟩)
        have : pt (a.η t) = realPt y := by simpa [realPt, hzc_zero] using hz
        exact (Set.disjoint_left.1 hadisj hη_mem ⟨y, hy, this.symm⟩).elim
      · by_cases hcre_s : c.re ∈ s.ray
        · obtain ⟨y', hy', hy'eq, _⟩ := N7_3Pocket.inverse_live hgen hWc hW0 ht_pos ht_le hcre_s (by rwa [hext_eq])
          have hyy' : y' = y := Complex.ofReal_injective (hy'eq.symm.trans hext_eq)
          subst hyy'; cases s <;> simp [Side.opp, Side.ray] at hy hy' <;> linarith
        · have hcre_opp : c.re ∈ s.opp.ray := by
            cases s <;> simp [Side.opp, Side.ray] at hcre_s ⊢
            · exact lt_of_le_of_ne hcre_s (Ne.symm hcre0)
            · exact lt_of_le_of_ne hcre_s hcre0
          obtain ⟨y', _, hy'eq, u', hu', hu't⟩ := N7_3Pocket.inverse_live hgen hWc hW0 ht_pos ht_le hcre_opp (by rwa [hext_eq])
          have hyy' : y' = y := Complex.ofReal_injective (hy'eq.symm.trans hext_eq)
          subst hyy'
          have hu'eq : u' t = u t :=
            (QuantumZipper.F1.fwdMap_eq_of_isForwardSol hu' ⟨t.coe_nonneg, le_rfl⟩).symm.trans hfu
          have hcx : c.re = x := Complex.ofReal_injective (hu't.symm.trans (hu'eq.trans hut))
          apply Subtype.ext; rw [hc_real, hcx]

/-- Deterministic Borel-measurable active next state computed from `(cs, d, a)` without touching `b`:
agrees identically with `activePS k s cs b` on `RegSt cs₀.2.1 a ∧ RegSt cs.2.1 b ∧ AlignAt ... a b`! -/
def activePSDet (k : ℝ) (s : Side) (cs : CodedPassState) (d : ℝ≥0) (a : Stage) : CodedPassState :=
  let F := cs.1; let w := cs.2.1; let past := cs.2.2.2.1; let yF := cs.2.2.2.2.2.2
  let b_s := N61_1.sdil (d⁻¹ ^ 2) a
  let path_b := Curve.ofRaw (PathMeasurable.raw b_s)
  let d_c := N42_1RecordOperations.mapCurve F path_b
  if a.life = ⊤ then
    let q := N7_3Pocket.wallChartAt s.opp s.opp.sign path_b
    let g := N42_1RecordOperations.compCode (F, q)
    let y₀ := if yF = 0 then 0 else realInvOf (realPt yF) q
    let x₁ := realInvOf (realPt s.opp.sign) g
    let lam := s.opp.sign * (x₁ - y₀)
    (F, w, true, past.join d_c, canonNormAt s g y₀, (canonRemActive s w q yF y₀ lam, yF))
  else
    let t := a.life.toNNReal
    let zc := N42_1RecordOperations.compCode (dilCode (d : ℝ),
      N42_1RecordOperations.compCode (N42_1StageChartCode.chartCode a t, dilCode (d : ℝ)⁻¹))
    let wL : List (ℝ × ℝ) := List.ofFn fun i : Fin w.left.length =>
      (-(d : ℝ) * MartChar.RealFlow.rightImg (fun v : ℝ => -StageLaw.reg a.W v.toNNReal)
        (-(d : ℝ)⁻¹ * w.xL i) t - (d : ℝ) * StageLaw.reg a.W t, w.ρL i)
    let wR : List (ℝ × ℝ) := List.ofFn fun j : Fin w.right.length =>
      ((d : ℝ) * MartChar.RealFlow.rightImg (fun v : ℝ => StageLaw.reg a.W v.toNNReal)
        ((d : ℝ)⁻¹ * w.xR j) t - (d : ℝ) * StageLaw.reg a.W t, w.ρR j)
    let w' : Word := ⟨wL, wR⟩
    let yF' := if yF = 0 then ((w'.atSide s.opp).getD 0 (0, 0)).1 else realInvOf (realPt yF) zc
    (N42_1RecordOperations.compCode (F, zc), w', false, past.join d_c, cs.2.2.2.2.1, (cs.2.2.2.2.2.1, yF'))

theorem measurable_activePSDet (k : ℝ) (s : Side) (cs : CodedPassState) {d : ℝ≥0} (hd : 0 < d) :
    Measurable (activePSDet k s cs d) := by
  unfold activePSDet
  have hc_ne : d⁻¹ ^ 2 ≠ 0 := pow_ne_zero 2 (inv_ne_zero hd.ne')
  have hsdil_m : Measurable (N61_1.sdil (d⁻¹ ^ 2)) := N61_1.measurable_sdil hc_ne
  have hpb : Measurable fun a : Stage => Curve.ofRaw (PathMeasurable.raw (N61_1.sdil (d⁻¹ ^ 2) a)) :=
    PathMeasurable.measurable_path'.comp hsdil_m
  have hd_c : Measurable fun a : Stage =>
      N42_1RecordOperations.mapCurve cs.1 (Curve.ofRaw (PathMeasurable.raw (N61_1.sdil (d⁻¹ ^ 2) a))) :=
    N42_1RecordOperations.measurable_mapCurve.comp (measurable_const.prodMk hpb)
  have htop : MeasurableSet {a : Stage | a.life = ⊤} :=
    measurableSet_eq_fun PathMeasurable.measurable_life measurable_const
  refine Measurable.ite htop ?_ ?_
  · have hq : Measurable fun a : Stage => N7_3Pocket.wallChartAt s.opp s.opp.sign (Curve.ofRaw (PathMeasurable.raw (N61_1.sdil (d⁻¹ ^ 2) a))) :=
      (N7_3Pocket.measurable_wallChartAt s.opp s.opp.sign).comp hpb
    have hg : Measurable fun a : Stage => N42_1RecordOperations.compCode (cs.1,
        N7_3Pocket.wallChartAt s.opp s.opp.sign (Curve.ofRaw (PathMeasurable.raw (N61_1.sdil (d⁻¹ ^ 2) a)))) :=
      N42_1RecordOperations.measurable_compCode.comp (measurable_const.prodMk hq)
    have hy0 : Measurable fun a : Stage =>
        if cs.2.2.2.2.2.2 = 0 then (0 : ℝ) else realInvOf (realPt cs.2.2.2.2.2.2)
          (N7_3Pocket.wallChartAt s.opp s.opp.sign (Curve.ofRaw (PathMeasurable.raw (N61_1.sdil (d⁻¹ ^ 2) a)))) :=
      if h : cs.2.2.2.2.2.2 = 0 then by simp [h]; exact measurable_const
      else by simp [h]; exact (measurable_realInvOf (realPt cs.2.2.2.2.2.2)).comp hq
    have hx1 := (measurable_realInvOf (realPt s.opp.sign)).comp hg
    exact measurable_const.prodMk (measurable_const.prodMk (measurable_const.prodMk
      ((CurveMeasCore.measurable_join.comp (measurable_const.prodMk hd_c)).prodMk
        (((measurable_canonNormAt s).comp (hg.prodMk hy0)).prodMk
          (((measurable_canonRemActive s cs.2.1 cs.2.2.2.2.2.2).comp (hq.prodMk (hy0.prodMk (measurable_const.mul (hx1.sub hy0))))).prodMk measurable_const)))))
  · have ht : Measurable fun a : Stage => a.life.toNNReal :=
      ENNReal.measurable_toNNReal.comp PathMeasurable.measurable_life
    have hzc : Measurable fun a : Stage => N42_1RecordOperations.compCode (dilCode (d : ℝ),
        N42_1RecordOperations.compCode (N42_1StageChartCode.chartCode a a.life.toNNReal, dilCode (d : ℝ)⁻¹)) :=
      N42_1RecordOperations.measurable_compCode.comp (measurable_const.prodMk
        (N42_1RecordOperations.measurable_compCode.comp
          ((N42_1StageChartCode.measurable_chartCode.comp (measurable_id.prodMk ht)).prodMk measurable_const)))
    have hWm : ∀ r : ℝ≥0, Measurable fun a : Stage => StageLaw.reg a.W r := fun r =>
      N42_1WordReads.measurable_Wtime.comp (measurable_id.prodMk measurable_const)
    have hWc : ∀ a : Stage, Continuous fun r : ℝ≥0 => StageLaw.reg a.W r := fun a => StageLaw.continuous_reg a.W
    have hWt : Measurable fun a : Stage => StageLaw.reg a.W a.life.toNNReal :=
      N42_1WordReads.measurable_Wtime.comp (measurable_id.prodMk ht)
    have hwL : Measurable fun a : Stage => List.ofFn fun i : Fin cs.2.1.left.length =>
        (-(d : ℝ) * MartChar.RealFlow.rightImg (fun v : ℝ => -StageLaw.reg a.W v.toNNReal)
          (-(d : ℝ)⁻¹ * cs.2.1.xL i) a.life.toNNReal - (d : ℝ) * StageLaw.reg a.W a.life.toNNReal, cs.2.1.ρL i) :=
      N42_1ListCode.measurable_ofFn.comp (measurable_pi_iff.2 fun i =>
        (((measurable_const.mul (InteractingSLE.Theorem14.GW2Nv.measurable_rightImg_at
          (W := fun r a => -StageLaw.reg a.W r) (fun r => (hWm r).neg) (fun a => (hWc a).neg)
          measurable_const ht)).sub (measurable_const.mul hWt)).prodMk measurable_const))
    have hwR : Measurable fun a : Stage => List.ofFn fun j : Fin cs.2.1.right.length =>
        ((d : ℝ) * MartChar.RealFlow.rightImg (fun v : ℝ => StageLaw.reg a.W v.toNNReal)
          ((d : ℝ)⁻¹ * cs.2.1.xR j) a.life.toNNReal - (d : ℝ) * StageLaw.reg a.W a.life.toNNReal, cs.2.1.ρR j) :=
      N42_1ListCode.measurable_ofFn.comp (measurable_pi_iff.2 fun j =>
        (((measurable_const.mul (InteractingSLE.Theorem14.GW2Nv.measurable_rightImg_at
          (W := fun r a => StageLaw.reg a.W r) hWm hWc measurable_const ht)).sub
          (measurable_const.mul hWt)).prodMk measurable_const))
    have hw' : Measurable fun a : Stage => Word.mk _ _ := N7_3Base.measurable_word_mk.comp (hwL.prodMk hwR)
    have hyF' : Measurable fun a : Stage =>
        if cs.2.2.2.2.2.2 = 0 then (((Word.mk
          (List.ofFn fun i : Fin cs.2.1.left.length => (-(d : ℝ) * MartChar.RealFlow.rightImg (fun v : ℝ => -StageLaw.reg a.W v.toNNReal) (-(d : ℝ)⁻¹ * cs.2.1.xL i) a.life.toNNReal - (d : ℝ) * StageLaw.reg a.W a.life.toNNReal, cs.2.1.ρL i))
          (List.ofFn fun j : Fin cs.2.1.right.length => ((d : ℝ) * MartChar.RealFlow.rightImg (fun v : ℝ => StageLaw.reg a.W v.toNNReal) ((d : ℝ)⁻¹ * cs.2.1.xR j) a.life.toNNReal - (d : ℝ) * StageLaw.reg a.W a.life.toNNReal, cs.2.1.ρR j))).atSide s.opp).getD 0 (0, 0)).1
        else realInvOf (realPt cs.2.2.2.2.2.2) (N42_1RecordOperations.compCode (dilCode (d : ℝ),
          N42_1RecordOperations.compCode (N42_1StageChartCode.chartCode a a.life.toNNReal, dilCode (d : ℝ)⁻¹))) :=
      if h : cs.2.2.2.2.2.2 = 0 then by
        simp [h]; exact measurable_fst.comp ((N42_1ListCode.measurable_getD (0, 0) 0).comp ((measurable_word_atSide s.opp).comp hw'))
      else by
        simp [h]; exact (measurable_realInvOf (realPt cs.2.2.2.2.2.2)).comp hzc
    exact (N42_1RecordOperations.measurable_compCode.comp (measurable_const.prodMk hzc)).prodMk
      (hw'.prodMk (measurable_const.prodMk ((CurveMeasCore.measurable_join.comp (measurable_const.prodMk hd_c)).prodMk
        (measurable_const.prodMk (measurable_const.prodMk hyF')))))

/-- **Active-step convergence in probability under `AlignAt`**:
pushes the aligned coupling `J n` of `(stageLaw k cs₀.2.1, stageLaw k (csn n).2.1)` forward into `PS_u k u`
and proves `((J n).map Ψ_n) {p | δ ≤ dist p.2 p.1} → 0` for every `δ > 0`! -/
theorem tendsto_dist_activePS_align {k : ℝ} (hk : ordinary k) (s : Side) (u : Wall)
    {cs₀ : CodedPassState} {csn : ℕ → CodedPassState}
    (hZ₀ : InZSpan k u cs₀) (hZn : ∀ n, InZSpan k u (csn n))
    (hcl₀ : cs₀.2.2.2.1.trace ⊆ closure half) (hcln : ∀ n, (csn n).2.2.2.1.trace ⊆ closure half)
    (hgood0 : PassWordOK k s cs₀.2.1 ∧ DistinctNonzero cs₀.2.1 ∧
      (∀ z : N42_1ChartRead.K, cs₀.1 z ∈ closure half) ∧
      cs₀.1 ⟨pole, N1_1.pole_mem_closure_half⟩ = pole ∧
      cs₀.2.2.2.1.finish = cs₀.1 ⟨pt 0, N1_1.pt_mem_cl le_rfl⟩ ∧
      (let y₀ := cs₀.2.2.2.2.2.2
       (y₀ = 0 ∨ y₀ ∈ s.opp.ray) ∧ (∀ m ∈ cs₀.2.1.atSide s.opp, |m.1| ≤ |y₀|) ∧
       cs₀.1 ⟨realPt y₀, N4_5J.realPt_mem_closure _⟩ = pt 0 ∧
       ∃ x₁ : ℝ, cs₀.1 ⟨realPt x₁, N4_5J.realPt_mem_closure _⟩ = realPt s.opp.sign ∧
        (∀ z : N42_1ChartRead.K, cs₀.1 z = realPt s.opp.sign → z = ⟨realPt x₁, N4_5J.realPt_mem_closure _⟩) ∧
        0 < s.opp.sign * (x₁ - y₀)) ∧
      (cs₀.2.1.sites s ∩ s.ray = ∅ →
        (canonRemConnect s cs₀.2.1 cs₀.2.2.2.2.2.2
          (s.opp.sign * (realInvOf (realPt s.opp.sign) cs₀.1 - cs₀.2.2.2.2.2.2))).valid))
    (hgoodn : ∀ n, PassWordOK k s (csn n).2.1 ∧ DistinctNonzero (csn n).2.1 ∧
      (∀ z : N42_1ChartRead.K, (csn n).1 z ∈ closure half) ∧
      (csn n).1 ⟨pole, N1_1.pole_mem_closure_half⟩ = pole ∧
      (csn n).2.2.2.1.finish = (csn n).1 ⟨pt 0, N1_1.pt_mem_cl le_rfl⟩ ∧
      (let y₀ := (csn n).2.2.2.2.2.2
       (y₀ = 0 ∨ y₀ ∈ s.opp.ray) ∧ (∀ m ∈ (csn n).2.1.atSide s.opp, |m.1| ≤ |y₀|) ∧
       (csn n).1 ⟨realPt y₀, N4_5J.realPt_mem_closure _⟩ = pt 0 ∧
       ∃ x₁ : ℝ, (csn n).1 ⟨realPt x₁, N4_5J.realPt_mem_closure _⟩ = realPt s.opp.sign ∧
        (∀ z : N42_1ChartRead.K, (csn n).1 z = realPt s.opp.sign → z = ⟨realPt x₁, N4_5J.realPt_mem_closure _⟩) ∧
        0 < s.opp.sign * (x₁ - y₀)) ∧
      ((csn n).2.1.sites s ∩ s.ray = ∅ →
        (canonRemConnect s (csn n).2.1 (csn n).2.2.2.2.2.2
          (s.opp.sign * (realInvOf (realPt s.opp.sign) (csn n).1 - (csn n).2.2.2.2.2.2))).valid))
    (hpat_eq : ∀ n, wordPat (csn n).2.1 = wordPat cs₀.2.1)
    (hzY_eq : ∀ n, decide ((csn n).2.2.2.2.2.2 = 0) = decide (cs₀.2.2.2.2.2.2 = 0))
    (heqYL_eq : ∀ n, (csn n).2.1.left.map (fun m => decide (m.1 = (csn n).2.2.2.2.2.2)) =
      cs₀.2.1.left.map (fun m => decide (m.1 = cs₀.2.2.2.2.2.2)))
    (heqYR_eq : ∀ n, (csn n).2.1.right.map (fun m => decide (m.1 = (csn n).2.2.2.2.2.2)) =
      cs₀.2.1.right.map (fun m => decide (m.1 = cs₀.2.2.2.2.2.2)))
    (hF_tend : Tendsto (fun n => (csn n).1) atTop (𝓝 cs₀.1))
    (hpast_tend : Tendsto (fun n => (csn n).2.2.2.1) atTop (𝓝 cs₀.2.2.2.1))
    (hpos_tend : ∀ s' i, Tendsto (fun n => position (csn n).2.1 s' i) atTop (𝓝 (position cs₀.2.1 s' i)))
    (hbot_eq : ∀ n, (csn n).2.2.2.2.2.1.bottom = cs₀.2.2.2.2.2.1.bottom)
    (hwst_eq : ∀ n, (csn n).2.2.2.2.2.1.steps.map Prod.snd = cs₀.2.2.2.2.2.1.steps.map Prod.snd)
    (hWpos_tend : ∀ j, Tendsto (fun n => ((csn n).2.2.2.2.2.1.steps.getD j (0, 0)).1) atTop
      (𝓝 (cs₀.2.2.2.2.2.1.steps.getD j (0, 0)).1))
    (hfret_tend : Tendsto (fun n => (csn n).2.2.2.2.1) atTop (𝓝 cs₀.2.2.2.2.1))
    (hyF_tend : Tendsto (fun n => (csn n).2.2.2.2.2.2) atTop (𝓝 cs₀.2.2.2.2.2.2))
    (hmov : Moving cs₀.2.1 (fun n => (csn n).2.1))
    {J : ℕ → Measure (Stage × Stage)} {ε : ℕ → ℝ}
    (hJc : ∀ n, Coupling (J n) (stageLaw k cs₀.2.1) (stageLaw k (csn n).2.1))
    (hε_lim : Tendsto ε atTop (𝓝 0))
    (hJhp : HighProb J (fun n p => AlignAt cs₀.2.1 (csn n).2.1 (ε n) p.1 p.2))
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n => ((J n).map fun p =>
        (encodePS k u (activePS k s (csn n) p.2), encodePS k u (activePS k s cs₀ p.1)))
      {q : PS_u k u × PS_u k u | δ ≤ dist q.2 q.1}) atTop (𝓝 0) := by
  let Ψ : ℕ → Stage × Stage → PS_u k u × PS_u k u := fun n p =>
    (encodePS k u (activePS k s (csn n) p.2), encodePS k u (activePS k s cs₀ p.1))
  have hΨm : ∀ n, Measurable (Ψ n) := fun n =>
    ((measurable_encodePS_active k s u (csn n)).comp measurable_snd).prodMk
      ((measurable_encodePS_active k s u cs₀).comp measurable_fst)
  -- Finite set `D_n : Finset ℝ≥0` of all possible positive scaling factors in `AlignAt cs₀.2.1 (csn n).2.1`!
  let D_n : ℕ → Finset ℝ≥0 := fun n =>
    insert (1 : ℝ≥0)
      (((Finset.univ : Finset (Fin cs₀.2.1.left.length)).image fun i =>
          (position (csn n).2.1 .left i.1 / position cs₀.2.1 .left i.1).toNNReal) ∪
       ((Finset.univ : Finset (Fin cs₀.2.1.right.length)).image fun j =>
          (position (csn n).2.1 .right j.1 / position cs₀.2.1 .right j.1).toNNReal))
  have hd_mem_Dn : ∀ n {d : ℝ≥0}, 0 < d →
      ((d : ℝ) = 1 ∨ ∃ s' i, position cs₀.2.1 s' i ≠ 0 ∧ (d : ℝ) = position (csn n).2.1 s' i / position cs₀.2.1 s' i) →
      d ∈ D_n n := fun n {d} hd h => by
    rcases h with h1 | ⟨s', i, hpos0, hdiv⟩
    · have : d = 1 := NNReal.eq h1; rw [this]; exact Finset.mem_insert_self _ _
    · have hilt : i < (cs₀.2.1.atSide s').length := by
        by_contra hlt; unfold position at hpos0
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.1 hlt)] at hpos0; exact hpos0 rfl
      have hto : (position (csn n).2.1 s' i / position cs₀.2.1 s' i).toNNReal = d := by
        rw [← hdiv, Real.toNNReal_coe]
      refine Finset.mem_insert_of_mem ?_
      cases s'
      · exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨⟨i, hilt⟩, Finset.mem_univ _, hto⟩)
      · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨⟨i, hilt⟩, Finset.mem_univ _, hto⟩)
  -- Regularity predicate `RegSt w a` holding `stageLaw k w`-a.e. for any `PassWordOK` ready word `w`!
  let RegSt : Word → Stage → Prop := fun w a =>
    a.generated ∧ Continuous a.W ∧ a.W 0 = 0 ∧ 0 < a.life ∧ a.path.Simple ∧
    Disjoint a.path.trace s.opp.physicalRay ∧
    (a.life = ⊤ → a.path.finish = pole ∧
      let p := incident a.path s.opp.sign
      p.ofChord a.path ∧ p.base = s.opp.physicalRay ∧
      EqOn (N7_3Pocket.fillChart (N7_3Pocket.wallChartAt s.opp s.opp.sign (Curve.ofRaw (PathMeasurable.raw a))))
        p.chart (closure half)) ∧
    (a.life ≠ ⊤ → ContinuousOn (a.zipChart a.life.toNNReal) (closure half) ∧
      MapsTo (a.zipChart a.life.toNNReal) (closure half) (closure half) ∧
      a.zipChart a.life.toNNReal pole = pole ∧
      (∀ z ∈ QuantumZipper.H, a.zipChart a.life.toNNReal (pt z) = pt (a.unzip a.life.toNNReal z)) ∧
      a.zipChart a.life.toNNReal (pt 0) = pt (a.η a.life.toNNReal) ∧
      ¬ (a.reword w a.life.toNNReal).ready ∧ PassWordOK k s (a.reword w a.life.toNNReal) ∧
      (∀ i : Fin w.left.length, a.toDrive.left w i a.life.toNNReal =
        -MartChar.RealFlow.rightImg (fun r => -a.toDrive.realDriver r) (-w.xL i) a.life.toNNReal) ∧
      (∀ j : Fin w.right.length, a.toDrive.right w j a.life.toNNReal =
        MartChar.RealFlow.rightImg a.toDrive.realDriver (w.xR j) a.life.toNNReal))
  have hReg_ae : ∀ {w : Word}, PassWordOK k s w → w.ready → ∀ᵐ a ∂stageLaw k w, RegSt w a := by
    intro w hok hrdy
    obtain ⟨GoodReg, hGood_m, hGood_sub, hGood_full⟩ := N7_3ActiveStep.exists_measurable_regular_set hk s
    have hstage_eq : stageLaw k w = (w.field k).map (fun h => sampleStage (k, w, h)) := by
      have h1 := congrArg (Measure.map Prod.fst) (N7_3ActiveStep.map_sampleStage_field_eq_coupled hk hrdy)
      rw [Measure.map_map measurable_fst (N7_3Base.sampler_sampleStage.1.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)) |>.prodMk measurable_id)] at h1
      have hfst : (coupled k w).map Prod.fst = stageLaw k w := by
        obtain ⟨e, X, h, ⟨hXm, ⟨F, B, hSC⟩, hfg⟩, -, hlaw⟩ : IsCoupledLaw k w (coupled k w) :=
          Classical.epsilon_spec (n2_3.1 k hk.1 w hrdy.1).1.exists
        rw [← hlaw, Measure.map_map measurable_fst (hXm.prodMk hSC.2.1.2.1)]
        exact N4_5ZN.map_stageLaw hk.1 hrdy.1 hSC hXm hfg
      exact hfst.symm.trans h1.symm
    rw [hstage_eq]
    refine ae_map_of_ae (N7_3Base.sampler_sampleStage.1.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))).aemeasurable ?_
    filter_upwards [hGood_full hok] with h hh
    obtain ⟨hgen, hWc, hW0, hsimp, hdisj, htop_fin, hfin_prop, hnt_prop⟩ := hGood_sub hh hrdy
    set a := sampleStage (k, w, h)
    have hpos_life : 0 < a.life := by
      by_contra h0; simp only [not_lt, le_zero_iff] at h0
      have hfp := hfin_prop 0 (by simp [h0])
      have hrew0 : a.reword w 0 = w := by
        unfold Stage.reword Drive.reword
        cases w with | mk L R =>
          congr 1
          · refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
            have hi : i < L.length := by simpa using hi1
            have hL0 := hfp.2.2.2.1 ⟨i, hi⟩
            have hr0 : MartChar.RealFlow.rightImg (fun r => -a.toDrive.realDriver r) (-((Word.mk L R).xL ⟨i, hi⟩)) 0 =
                -(Word.mk L R).xL ⟨i, hi⟩ :=
              MartChar.RealFlow.rightImg_zero (hWc.comp continuous_real_toNNReal).neg (by simp [hW0])
                (neg_nonneg.2 (hrdy.1.1 ⟨i, hi⟩))
            simp only [List.getElem_ofFn, hL0, hr0, neg_neg, hW0, sub_zero, Word.xL, Word.ρL, List.get_eq_getElem]
          · refine List.ext_getElem (by simp) fun j hj1 hj2 => ?_
            have hj : j < R.length := by simpa using hj1
            have hR0 := hfp.2.2.2.2 ⟨j, hj⟩
            have hr0 : MartChar.RealFlow.rightImg a.toDrive.realDriver ((Word.mk L R).xR ⟨j, hj⟩) 0 =
                (Word.mk L R).xR ⟨j, hj⟩ :=
              MartChar.RealFlow.rightImg_zero (hWc.comp continuous_real_toNNReal) (by simp [hW0])
                (hrdy.1.2.1 ⟨j, hj⟩)
            simp only [List.getElem_ofFn, hR0, hr0, hW0, sub_zero, Word.xR, Word.ρR, List.get_eq_getElem]
      exact hfp.2.2.1 (hrew0.symm ▸ hrdy)
    refine ⟨hgen, hWc, hW0, hpos_life, hsimp, hdisj, fun htop => ?_, fun hne => ?_⟩
    · have hfin := htop_fin htop
      have hhc : halfChord a.path := ⟨start_path_of_gen hgen, hfin, N7_3Geometry.path_in_closure_half hgen⟩
      obtain ⟨hisp, -, hbase⟩ := N7_3Pocket.full_ray_pocket hsimp hhc hdisj
      have hraw : Curve.ofRaw (PathMeasurable.raw a) = a.path :=
        (PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated hgen)).symm
      have hspec := N7_3Pocket.wallChartAt_spec (show s.opp.sign ∈ s.opp.ray by cases s <;> simp [Side.ray, Side.sign]) hisp
      exact ⟨hfin, hisp.1, hbase, by simpa [hraw] using hspec⟩
    · have hfp := hfin_prop a.life.toNNReal (ENNReal.coe_toNNReal hne)
      have hnt := hnt_prop hne
      exact ⟨hnt.1, hnt.2.1, hnt.2.2.2.2, hnt.2.2.1, hnt.2.2.2.1, hfp.2.2.1, hfp.1, hfp.2.2.2.1, hfp.2.2.2.2⟩
  -- Key exact identity: whenever `RegSt cs₀.2.1 a`, `RegSt (csn n).2.1 b`, and `AlignAt cs₀.2.1 (csn n).2.1 (ε n) a b`
  -- with scale `d > 0`, `activePS k s (csn n) b = activePSDet k s (csn n) d a` IDENTICALLY!!
  have hdet_eq : ∀ n {a b : Stage} (ha : RegSt cs₀.2.1 a) (hb : RegSt (csn n).2.1 b)
      {d : ℝ≥0} (hd : 0 < d) (hl : b.life = (d : ℝ≥0∞) ^ 2 * a.life)
      (hηW : ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ a.life → b.η (d ^ 2 * t) = (d : ℂ) * a.η t ∧ b.W (d ^ 2 * t) = d * a.W t),
      activePS k s (csn n) b = activePSDet k s (csn n) d a := by
    intro n a b ha hb d hd hl hηW
    have hc_ne : d⁻¹ ^ 2 ≠ 0 := pow_ne_zero 2 (inv_ne_zero hd.ne')
    have hpb_eq : Curve.ofRaw (PathMeasurable.raw b) = Curve.ofRaw (PathMeasurable.raw (N61_1.sdil (d⁻¹ ^ 2) a)) := by
      have hgen_s : (N61_1.sdil (d⁻¹ ^ 2) a).generated := N61_1.generated_sdil hc_ne ha.1
      rw [← PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated hb.1),
          ← PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated hgen_s),
          align_path hd ha.1 hb.1 hl (fun t ht => (hηW t ht).1),
          N61_1.path_sdil hc_ne ha.1, inv_sqrt_inv_sq hd]
    unfold activePS activePSDet
    have htop_iff : b.life = ⊤ ↔ a.life = ⊤ := by
      rw [hl, ENNReal.mul_eq_top]
      have hd0 : (d : ℝ≥0∞) ^ 2 ≠ 0 := pow_ne_zero 2 (ENNReal.coe_ne_zero.2 hd.ne')
      have hdtop : (d : ℝ≥0∞) ^ 2 ≠ ⊤ := ENNReal.pow_ne_top ENNReal.coe_ne_top
      simp [hd0, hdtop]
    by_cases htop : a.life = ⊤
    · simp only [htop, htop_iff.2 htop, ↓reduceIte, hpb_eq]
    · have hnt_b : b.life ≠ ⊤ := fun h => htop (htop_iff.1 h)
      have ht_b : b.life.toNNReal = d ^ 2 * a.life.toNNReal := by
        rw [hl, ENNReal.toNNReal_mul, ENNReal.toNNReal_pow, ENNReal.toNNReal_coe]
      simp only [htop, hnt_b, ↓reduceIte, hpb_eq]
      have ha_nt := ha.2.2.2.2.2.2.2 htop
      have hb_nt := hb.2.2.2.2.2.2.2 hnt_b
      have hzc_eq : N42_1StageChartCode.chartCode b b.life.toNNReal =
          N42_1RecordOperations.compCode (dilCode (d : ℝ),
            N42_1RecordOperations.compCode (N42_1StageChartCode.chartCode a a.life.toNNReal, dilCode (d : ℝ)⁻¹)) := by
        ext z
        have hzc := align_zipChart hd (ENNReal.coe_toNNReal htop).le ha.2.1 hb.2.1 ha.2.2.1 hb.2.2.1
          (fun u hu => (hηW u hu).2) ha_nt.1 (ht_b ▸ hb_nt.1) ha_nt.2.2.2.1 (ht_b ▸ hb_nt.2.2.2.1) z z.2
        rw [← ht_b] at hzc
        have hca_maps : ∀ w : N42_1ChartRead.K, N42_1StageChartCode.chartCode a a.life.toNNReal w ∈ closure half := fun w => by
          rw [N42_1StageChartCode.chartCode_eq ha.2.1 ha.2.2.1 a.life.toNNReal ha_nt.1 ha_nt.2.2.2.1 w]; exact ha_nt.2.1 w.2
        rw [N42_1StageChartCode.chartCode_eq hb.2.1 hb.2.2.1 b.life.toNNReal hb_nt.1 hb_nt.2.2.2.1 z, hzc]
        rw [N42_1RecordOperations.compCode_eq (compCode_maps hca_maps (dilCode_maps _)) z,
          dilCode_apply (NNReal.coe_pos.2 hd), N42_1RecordOperations.compCode_eq (dilCode_maps _) z,
          N42_1StageChartCode.chartCode_eq ha.2.1 ha.2.2.1 a.life.toNNReal ha_nt.1 ha_nt.2.2.2.1, dilCode_apply (inv_pos.2 (NNReal.coe_pos.2 hd))]
      have hw_eq : b.reword (csn n).2.1 b.life.toNNReal =
          ⟨List.ofFn fun i : Fin (csn n).2.1.left.length =>
            (-(d : ℝ) * MartChar.RealFlow.rightImg (fun v : ℝ => -StageLaw.reg a.W v.toNNReal)
              (-(d : ℝ)⁻¹ * (csn n).2.1.xL i) a.life.toNNReal - (d : ℝ) * StageLaw.reg a.W a.life.toNNReal, (csn n).2.1.ρL i),
           List.ofFn fun j : Fin (csn n).2.1.right.length =>
            ((d : ℝ) * MartChar.RealFlow.rightImg (fun v : ℝ => StageLaw.reg a.W v.toNNReal)
              ((d : ℝ)⁻¹ * (csn n).2.1.xR j) a.life.toNNReal - (d : ℝ) * StageLaw.reg a.W a.life.toNNReal, (csn n).2.1.ρR j)⟩ := by
        have hreg_a : ∀ r : ℝ≥0, StageLaw.reg a.W r = a.W r := fun r => congrFun (StageLaw.reg_eq ha.2.1) r
        have hW_eq_L : ∀ i : Fin (csn n).2.1.left.length,
            b.toDrive.left (csn n).2.1 i b.life.toNNReal - b.W b.life.toNNReal =
            -(d : ℝ) * MartChar.RealFlow.rightImg (fun v : ℝ => -StageLaw.reg a.W v.toNNReal)
              (-(d : ℝ)⁻¹ * (csn n).2.1.xL i) a.life.toNNReal - (d : ℝ) * StageLaw.reg a.W a.life.toNNReal := fun i => by
          rw [hb_nt.2.2.2.2.2.2.2.1 i, ht_b, (hηW a.life.toNNReal (ENNReal.coe_toNNReal htop).le).2, hreg_a]
          have hsc := InteractingSLE.Sec5.CrossCond.StagedRepLater.rightImg_scale (show Continuous fun v : ℝ => -a.W v.toNNReal from
            (ha.2.1.comp continuous_real_toNNReal).neg) (NNReal.coe_pos.2 hd)
            (-(d : ℝ)⁻¹ * (csn n).2.1.xL i) (a.life.toNNReal : ℝ≥0).coe_nonneg
          have hcongr : MartChar.RealFlow.rightImg (fun r => -b.toDrive.realDriver r) (-(csn n).2.1.xL i) (d ^ 2 * a.life.toNNReal : ℝ≥0) =
              MartChar.RealFlow.rightImg (fun r => (d : ℝ) * (-a.W (r / (d : ℝ) ^ 2).toNNReal))
                ((d : ℝ) * (-(d : ℝ)⁻¹ * (csn n).2.1.xL i)) ((d : ℝ) ^ 2 * a.life.toNNReal) := by
            have hmul_x : (d : ℝ) * (-(d : ℝ)⁻¹ * (csn n).2.1.xL i) = -(csn n).2.1.xL i := by
              have hd0 : (d : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hd.ne'; field_simp [hd0]
            rw [hmul_x, NNReal.coe_mul, NNReal.coe_pow]
            refine Supp8.GB6.rightImg_congr (hb.2.1.comp continuous_real_toNNReal).neg (by positivity) fun r hr => ?_
            have hr_nn : (r / (d : ℝ) ^ 2).toNNReal ≤ a.life.toNNReal := by
              rw [Real.toNNReal_le_iff_le_coe, div_le_iff₀ (pow_pos (NNReal.coe_pos.2 hd) 2)]; linarith [hr.2]
            have hrb : d ^ 2 * (r / (d : ℝ) ^ 2).toNNReal = r.toNNReal := by
              apply NNReal.eq; rw [NNReal.coe_mul, NNReal.coe_pow,
                Real.coe_toNNReal _ (div_nonneg hr.1 (sq_nonneg _)), Real.coe_toNNReal _ hr.1,
                mul_div_cancel₀ _ (pow_ne_zero 2 (NNReal.coe_ne_zero.2 hd.ne'))]
            show -b.W r.toNNReal = (d : ℝ) * (-a.W (r / (d : ℝ) ^ 2).toNNReal)
            rw [← hrb, (hηW _ ((ENNReal.coe_le_coe.2 hr_nn).trans (ENNReal.coe_toNNReal htop).le)).2]; ring
          rw [hcongr, hsc]; simp only [hreg_a]; ring
        have hW_eq_R : ∀ j : Fin (csn n).2.1.right.length,
            b.toDrive.right (csn n).2.1 j b.life.toNNReal - b.W b.life.toNNReal =
            (d : ℝ) * MartChar.RealFlow.rightImg (fun v : ℝ => StageLaw.reg a.W v.toNNReal)
              ((d : ℝ)⁻¹ * (csn n).2.1.xR j) a.life.toNNReal - (d : ℝ) * StageLaw.reg a.W a.life.toNNReal := fun j => by
          rw [hb_nt.2.2.2.2.2.2.2.2 j, ht_b, (hηW a.life.toNNReal (ENNReal.coe_toNNReal htop).le).2, hreg_a]
          have hsc := InteractingSLE.Sec5.CrossCond.StagedRepLater.rightImg_scale (ha.2.1.comp continuous_real_toNNReal) (NNReal.coe_pos.2 hd)
            ((d : ℝ)⁻¹ * (csn n).2.1.xR j) (a.life.toNNReal : ℝ≥0).coe_nonneg
          have hcongr : MartChar.RealFlow.rightImg b.toDrive.realDriver ((csn n).2.1.xR j) (d ^ 2 * a.life.toNNReal : ℝ≥0) =
              MartChar.RealFlow.rightImg (fun r => (d : ℝ) * a.W (r / (d : ℝ) ^ 2).toNNReal)
                ((d : ℝ) * ((d : ℝ)⁻¹ * (csn n).2.1.xR j)) ((d : ℝ) ^ 2 * a.life.toNNReal) := by
            have hmul_x : (d : ℝ) * ((d : ℝ)⁻¹ * (csn n).2.1.xR j) = (csn n).2.1.xR j := by
              have hd0 : (d : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hd.ne'; field_simp [hd0]
            rw [hmul_x, NNReal.coe_mul, NNReal.coe_pow]
            refine Supp8.GB6.rightImg_congr (hb.2.1.comp continuous_real_toNNReal) (by positivity) fun r hr => ?_
            have hr_nn : (r / (d : ℝ) ^ 2).toNNReal ≤ a.life.toNNReal := by
              rw [Real.toNNReal_le_iff_le_coe, div_le_iff₀ (pow_pos (NNReal.coe_pos.2 hd) 2)]; linarith [hr.2]
            have hrb : d ^ 2 * (r / (d : ℝ) ^ 2).toNNReal = r.toNNReal := by
              apply NNReal.eq; rw [NNReal.coe_mul, NNReal.coe_pow,
                Real.coe_toNNReal _ (div_nonneg hr.1 (sq_nonneg _)), Real.coe_toNNReal _ hr.1,
                mul_div_cancel₀ _ (pow_ne_zero 2 (NNReal.coe_ne_zero.2 hd.ne'))]
            show b.W r.toNNReal = (d : ℝ) * a.W (r / (d : ℝ) ^ 2).toNNReal
            rw [← hrb, (hηW _ ((ENNReal.coe_le_coe.2 hr_nn).trans (ENNReal.coe_toNNReal htop).le)).2]
          rw [hcongr, hsc]; simp only [hreg_a]
        unfold Stage.reword; congr 1
        · refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
          simp only [List.getElem_ofFn, Prod.mk.injEq, and_true]; exact hW_eq_L ⟨i, by simpa using hi1⟩
        · refine List.ext_getElem (by simp) fun j hj1 hj2 => ?_
          simp only [List.getElem_ofFn, Prod.mk.injEq, and_true]; exact hW_eq_R ⟨j, by simpa using hj1⟩
      rw [hzc_eq, hw_eq]
  -- Now define the **100% BOREL MEASURABLE** monotone family `GoodA N : Set Stage` over the finite scale sets `D_n`!
  let GoodA : ℕ → Set Stage := fun N =>
    ⋂ n ≥ N, ⋂ d ∈ D_n n,
      {a : Stage | 0 < d → |(d : ℝ) - 1| ≤ ε n →
        (∀ s' : Side, ∀ i : Fin (cs₀.2.1.atSide s').length,
          position cs₀.2.1 s' i.1 ≠ 0 →
          (Curve.ofRaw (PathMeasurable.raw a)).finish = realPt (position cs₀.2.1 s' i.1) →
          position (csn n).2.1 s' i.1 = (d : ℝ) * position cs₀.2.1 s' i.1) →
        dist (encodePS k u (activePS k s cs₀ a)) (encodePS k u (activePSDet k s (csn n) d a)) < δ}
  have hGood_m : ∀ N, MeasurableSet (GoodA N) := fun N => by
    refine MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ =>
      Finset.measurableSet_biInter (D_n n) fun d _ => ?_
    by_cases hd0 : 0 < d
    · by_cases hεd : |(d : ℝ) - 1| ≤ ε n
      · simp only [hd0, hεd, forall_true_left]
        have hcond_m : MeasurableSet {a : Stage | ∀ s' : Side, ∀ i : Fin (cs₀.2.1.atSide s').length,
            position cs₀.2.1 s' i.1 ≠ 0 →
            (Curve.ofRaw (PathMeasurable.raw a)).finish = realPt (position cs₀.2.1 s' i.1) →
            position (csn n).2.1 s' i.1 = (d : ℝ) * position cs₀.2.1 s' i.1} := by
          refine MeasurableSet.iInter fun s' => MeasurableSet.iInter fun i =>
            MeasurableSet.iInter fun _ => ?_
          have heq_m : MeasurableSet {a : Stage | (Curve.ofRaw (PathMeasurable.raw a)).finish = realPt (position cs₀.2.1 s' i.1)} :=
            measurableSet_eq_fun ((N1_1.measurable_run 1).comp PathMeasurable.measurable_path') measurable_const
          exact heq_m.compl.union (MeasurableSet.const _)
        have hdist_m : MeasurableSet {a : Stage |
            dist (encodePS k u (activePS k s cs₀ a)) (encodePS k u (activePSDet k s (csn n) d a)) < δ} :=
          measurableSet_lt (continuous_dist.measurable.comp
            ((measurable_encodePS_active k s u cs₀).prodMk
              ((measurable_encodePS k u).comp (measurable_activePSDet k s (csn n) hd0)))) measurable_const
        have heq_imp : {a : Stage | (∀ s' : Side, ∀ i : Fin (cs₀.2.1.atSide s').length,
            position cs₀.2.1 s' i.1 ≠ 0 →
            (Curve.ofRaw (PathMeasurable.raw a)).finish = realPt (position cs₀.2.1 s' i.1) →
            position (csn n).2.1 s' i.1 = (d : ℝ) * position cs₀.2.1 s' i.1) →
            dist (encodePS k u (activePS k s cs₀ a)) (encodePS k u (activePSDet k s (csn n) d a)) < δ} =
            {a : Stage | ∀ s' : Side, ∀ i : Fin (cs₀.2.1.atSide s').length,
              position cs₀.2.1 s' i.1 ≠ 0 →
              (Curve.ofRaw (PathMeasurable.raw a)).finish = realPt (position cs₀.2.1 s' i.1) →
              position (csn n).2.1 s' i.1 = (d : ℝ) * position cs₀.2.1 s' i.1}ᶜ ∪
            {a : Stage | dist (encodePS k u (activePS k s cs₀ a)) (encodePS k u (activePSDet k s (csn n) d a)) < δ} := by
          ext a; simp [imp_iff_not_or]
        rw [heq_imp]; exact hcond_m.compl.union hdist_m
      · simp [hd0, hεd]
    · simp [hd0]
  have hGood_mono : Monotone GoodA := fun N₁ N₂ hN =>
    Set.iInter_mono fun n => Set.biInter_subset_biInter_left fun m hm => hN.trans hm
  -- Deterministic cover: EVERY regular `a` lies in `⋃ N, GoodA N`!
  have hcover : ∀ a : Stage, RegSt cs₀.2.1 a → ∃ N : ℕ, a ∈ GoodA N := by
    intro a ha
    by_contra hnot; push_neg at hnot
    have hex_seq : ∀ m : ℕ, ∃ n ≥ m, ∃ d ∈ D_n n, 0 < d ∧ |(d : ℝ) - 1| ≤ ε n ∧
        (∀ s' : Side, ∀ i : Fin (cs₀.2.1.atSide s').length,
          position cs₀.2.1 s' i.1 ≠ 0 →
          (Curve.ofRaw (PathMeasurable.raw a)).finish = realPt (position cs₀.2.1 s' i.1) →
          position (csn n).2.1 s' i.1 = (d : ℝ) * position cs₀.2.1 s' i.1) ∧
        δ ≤ dist (encodePS k u (activePS k s cs₀ a)) (encodePS k u (activePSDet k s (csn n) d a)) := fun m => by
      have hm := hnot m
      simp only [GoodA, mem_iInter, mem_setOf_eq, not_forall, not_lt] at hm
      obtain ⟨n, hn, d, hdD, hd0, hεd, hexact, hfar⟩ := hm
      exact ⟨n, hn, d, hdD, hd0, hεd, hexact, hfar⟩
    let rec build : ℕ → {p : ℕ × ℝ≥0 // 0 < p.2 ∧ |(p.2 : ℝ) - 1| ≤ ε p.1 ∧
        (∀ s' : Side, ∀ i : Fin (cs₀.2.1.atSide s').length,
          position cs₀.2.1 s' i.1 ≠ 0 →
          (Curve.ofRaw (PathMeasurable.raw a)).finish = realPt (position cs₀.2.1 s' i.1) →
          position (csn p.1).2.1 s' i.1 = (p.2 : ℝ) * position cs₀.2.1 s' i.1) ∧
        δ ≤ dist (encodePS k u (activePS k s cs₀ a)) (encodePS k u (activePSDet k s (csn p.1) p.2 a))}
      | 0 =>
        let h := hex_seq 0
        ⟨(h.choose, h.choose_spec.2.choose), h.choose_spec.2.choose_spec.2⟩
      | j + 1 =>
        let prev := (build j).1.1
        let h := hex_seq (prev + 1)
        ⟨(h.choose, h.choose_spec.2.choose), h.choose_spec.2.choose_spec.2⟩
    let φ : ℕ → ℕ := fun j => (build j).1.1
    let dj : ℕ → ℝ≥0 := fun j => (build j).1.2
    have hφ_strict : StrictMono φ := strictMono_nat_of_lt_succ fun j => by
      show (build j).1.1 < (build (j + 1)).1.1
      dsimp only [build]; exact Nat.lt_of_succ_le (hex_seq ((build j).1.1 + 1)).choose_spec.1
    have hφ_tend : Tendsto φ atTop atTop := hφ_strict.tendsto_atTop
    have hd_pos : ∀ j, 0 < dj j := fun j => (build j).2.1
    have hd_close : ∀ j, |(dj j : ℝ) - 1| ≤ ε (φ j) := fun j => (build j).2.2.1
    have hd_exact : ∀ j (s' : Side) (i : ℕ), position cs₀.2.1 s' i ≠ 0 →
        a.path.finish = realPt (position cs₀.2.1 s' i) →
        position (csn (φ j)).2.1 s' i = (dj j : ℝ) * position cs₀.2.1 s' i := fun j s' i hpos0 hfin => by
      have hilt : i < (cs₀.2.1.atSide s').length := by
        by_contra hlt; unfold position at hpos0
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.1 hlt)] at hpos0; exact hpos0 rfl
      have hraw : Curve.ofRaw (PathMeasurable.raw a) = a.path :=
        (PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated ha.1)).symm
      exact (build j).2.2.2.1 s' ⟨i, hilt⟩ hpos0 (hraw.symm ▸ hfin)
    have hfar : ∀ j, δ ≤ dist (encodePS k u (activePS k s cs₀ a)) (encodePS k u (activePSDet k s (csn (φ j)) (dj j) a)) :=
      fun j => (build j).2.2.2.2
    have hd_tend : Tendsto (fun j => (dj j : ℝ)) atTop (𝓝 1) := by
      rw [Metric.tendsto_atTop]; intro r hr
      obtain ⟨J₀, hJ₀⟩ := Metric.tendsto_atTop.1 (hε_lim.comp hφ_tend) r hr
      refine ⟨J₀, fun j hj => ?_⟩
      rw [Real.dist_eq]
      have h2 := hJ₀ j hj; rw [Real.dist_eq, sub_zero] at h2
      exact (hd_close j).trans_lt (lt_of_le_of_lt (le_abs_self _) h2)
    have hF_sub : Tendsto (fun j => (csn (φ j)).1) atTop (𝓝 cs₀.1) := hF_tend.comp hφ_tend
    have hpast_sub : Tendsto (fun j => (csn (φ j)).2.2.2.1) atTop (𝓝 cs₀.2.2.2.1) := hpast_tend.comp hφ_tend
    have hpos_sub : ∀ s' i, Tendsto (fun j => position (csn (φ j)).2.1 s' i) atTop (𝓝 (position cs₀.2.1 s' i)) :=
      fun s' i => (hpos_tend s' i).comp hφ_tend
    let bs : ℕ → Stage := fun j => N61_1.sdil ((dj j)⁻¹ ^ 2) a
    have hc_ne : ∀ j, (dj j)⁻¹ ^ 2 ≠ 0 := fun j => pow_ne_zero 2 (inv_ne_zero (hd_pos j).ne')
    have hbs_gen : ∀ j, (bs j).generated := fun j => N61_1.generated_sdil (hc_ne j) ha.1
    have hpath_cl_a : (Curve.ofRaw (PathMeasurable.raw a)).trace ⊆ closure half := by
      rw [← PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated ha.1)]
      exact N7_3Geometry.path_in_closure_half ha.1
    have hpath_cl_b : ∀ j, (Curve.ofRaw (PathMeasurable.raw (bs j))).trace ⊆ closure half := fun j => by
      rw [← PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated (hbs_gen j))]
      exact N7_3Geometry.path_in_closure_half (hbs_gen j)
    have hpath_eq_j : ∀ j, (bs j).path = a.path.map (dilation (dj j : ℝ)) := fun j => by
      have h1 := N61_1.path_sdil (hc_ne j) ha.1; rwa [inv_sqrt_inv_sq (hd_pos j)] at h1
    have hpath_tend : Tendsto (fun j => Curve.ofRaw (PathMeasurable.raw (bs j))) atTop
        (𝓝 (Curve.ofRaw (PathMeasurable.raw a))) := by
      have hraw_a : Curve.ofRaw (PathMeasurable.raw a) = a.path :=
        (PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated ha.1)).symm
      have hraw_b : ∀ j, Curve.ofRaw (PathMeasurable.raw (bs j)) = a.path.map (dilation (dj j : ℝ)) := fun j => by
        rw [← PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated (hbs_gen j)), hpath_eq_j j]
      simp only [hraw_a, hraw_b]
      have hdil_eq : ∀ j, a.path.map (dilation (dj j : ℝ)) = N42_1RecordOperations.mapCurve (dilCode (dj j : ℝ)) a.path := fun j => by
        rw [mapCurve_eq_map (N7_3Geometry.path_in_closure_half ha.1)]
        refine curve_map_congr_trace (c := _) fun z hz => ?_
        rw [eval_at, dilCode_apply (NNReal.coe_pos.2 (hd_pos j)) ⟨z, hz⟩]
      simp only [hdil_eq]
      have hid : N42_1RecordOperations.mapCurve (dilCode 1) a.path = a.path := by
        rw [mapCurve_eq_map (N7_3Geometry.path_in_closure_half ha.1)]
        have heq : ∀ z ∈ a.path.trace, N42_1ChartRead.eval (dilCode 1) z = id z := fun z hz => by
          rw [eval_at, dilCode_apply one_pos ⟨z, hz⟩]
          cases z using OnePoint.rec with | infty => rfl | coe w => show pt ((1 : ℂ) * w) = pt w; rw [one_mul]
        rw [curve_map_congr_trace (c := _) heq, curve_map_id]
      rw [← hid]
      exact tendsto_mapCurve_of_cl (N7_3Geometry.path_in_closure_half ha.1)
        (fun _ => N7_3Geometry.path_in_closure_half ha.1) (tendsto_dilCode one_pos hd_tend) tendsto_const_nhds
    have hd_map_tend := tendsto_mapCurve_of_cl hpath_cl_a hpath_cl_b hF_sub hpath_tend
    have hjoin_tend : Tendsto (fun j => (csn (φ j)).2.2.2.1.join
        (N42_1RecordOperations.mapCurve (csn (φ j)).1 (Curve.ofRaw (PathMeasurable.raw (bs j))))) atTop
        (𝓝 (cs₀.2.2.2.1.join (N42_1RecordOperations.mapCurve cs₀.1 (Curve.ofRaw (PathMeasurable.raw a))))) :=
      tendsto_join_fd hpast_sub hd_map_tend
        (by rw [hgood0.2.2.2.2.1, mapCurve_eq_map hpath_cl_a,
          start_map_cl (eval_cont cs₀.1) hpath_cl_a,
          ← PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated ha.1), start_path_of_gen ha.1,
          eval_at])
        (fun j => by rw [(hgoodn (φ j)).2.2.2.2.1, mapCurve_eq_map (hpath_cl_b j),
          start_map_cl (eval_cont (csn (φ j)).1) (hpath_cl_b j),
          ← PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated (hbs_gen j)), start_path_of_gen (hbs_gen j),
          eval_at])
    have hconv : Tendsto (fun j => encodePS k u (activePSDet k s (csn (φ j)) (dj j) a)) atTop
        (𝓝 (encodePS k u (activePS k s cs₀ a))) := by
      by_cases htop : a.life = ⊤
      · -- Terminal active (`a.life = ⊤`): `qb j = dil_{d j} ∘ qa ∘ dil_{c j}` + `c j` cancels identically!
        obtain ⟨hfin_a, hinc_a, hbase_a, hspec_a⟩ := ha.2.2.2.2.2.2.1 htop
        have hhc_a : halfChord a.path := ⟨start_path_of_gen ha.1, hfin_a, N7_3Geometry.path_in_closure_half ha.1⟩
        have hpa := full_ray_pocket_props ha.2.2.2.2.1 hhc_a ha.2.2.2.2.2.1 hinc_a hbase_a
        let qa := N7_3Pocket.wallChartAt s.opp s.opp.sign (Curve.ofRaw (PathMeasurable.raw a))
        let qb : ℕ → C(N42_1ChartRead.K, Sph) := fun j =>
          N7_3Pocket.wallChartAt s.opp s.opp.sign (Curve.ofRaw (PathMeasurable.raw (bs j)))
        have hex_c : ∀ j, ∃ c : ℝ, 0 < c ∧
            qb j = N42_1RecordOperations.compCode (dilCode (dj j : ℝ), N42_1RecordOperations.compCode (qa, dilCode c)) := by
          intro j
          have hd_p : (0 : ℝ) < dj j := NNReal.coe_pos.2 (hd_pos j)
          have hfin_b : (bs j).path.finish = pole := by
            rw [hpath_eq_j j, curve_finish_map isCompact_univ (N17_2Rev.continuous_dilation hd_p).continuousOn (subset_univ _), hfin_a]; rfl
          have hsimp_b : (bs j).path.Simple := by
            rw [hpath_eq_j j]; exact curve_simple_map ha.2.2.2.2.1 isCompact_univ (N17_2Rev.continuous_dilation hd_p).continuousOn
              (subset_univ _) (fun z₁ _ z₂ _ h => by
                have hinv : ∀ w : Sph, dilation (dj j : ℝ)⁻¹ (dilation (dj j : ℝ) w) = w := fun w => by
                  cases w using OnePoint.rec with | infty => rfl | coe u =>
                    show pt (((dj j : ℝ)⁻¹ : ℂ) * (((dj j : ℝ) : ℂ) * u)) = pt u
                    rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hd_p.ne', Complex.ofReal_one, one_mul]
                simpa [hinv] using congrArg (dilation (dj j : ℝ)⁻¹) h)
          have hdisj_b : Disjoint (bs j).path.trace s.opp.physicalRay := by
            rw [hpath_eq_j j, trace_map_univ (N17_2Rev.continuous_dilation hd_p).continuousOn (subset_univ _)]
            rw [Set.disjoint_left]; rintro _ ⟨w, hw, rfl⟩ ⟨x, hx, hwx⟩
            have hinv : ∀ z : Sph, dilation (dj j : ℝ)⁻¹ (dilation (dj j : ℝ) z) = z := fun z => by
              cases z using OnePoint.rec with | infty => rfl | coe u =>
                show pt (((dj j : ℝ)⁻¹ : ℂ) * (((dj j : ℝ) : ℂ) * u)) = pt u
                rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hd_p.ne', Complex.ofReal_one, one_mul]
            have hw' : w = realPt ((dj j : ℝ)⁻¹ * x) := by
              have := congrArg (dilation (dj j : ℝ)⁻¹) hwx; rw [hinv] at this; exact this
            have hdx : (dj j : ℝ)⁻¹ * x ∈ s.opp.ray := by
              cases s <;> simp [Side.ray] at hx ⊢
              · exact mul_pos (inv_pos.2 hd_p) hx
              · exact mul_neg_of_pos_of_neg (inv_pos.2 hd_p) hx
            exact Set.disjoint_left.1 ha.2.2.2.2.2.1 hw ⟨_, hdx, hw'.symm⟩
          have hhc_b : halfChord (bs j).path := ⟨start_path_of_gen (hbs_gen j), hfin_b, N7_3Geometry.path_in_closure_half (hbs_gen j)⟩
          obtain ⟨hisp_b, -, hbase_b⟩ := N7_3Pocket.full_ray_pocket hsimp_b hhc_b hdisj_b
          have hpb := full_ray_pocket_props hsimp_b hhc_b hdisj_b hisp_b.1 hbase_b
          have hraw_b : Curve.ofRaw (PathMeasurable.raw (bs j)) = (bs j).path :=
            (PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated (hbs_gen j))).symm
          have hspec_b := N7_3Pocket.wallChartAt_spec (show s.opp.sign ∈ s.opp.ray by cases s <;> simp [Side.ray, Side.sign]) hisp_b
          have hdom := incident_dom_map_dilation hd_p (hpath_eq_j j) ha.2.2.2.2.1 hhc_a ha.2.2.2.2.2.1
            hsimp_b hhc_b hdisj_b hinc_a hbase_a hisp_b.1 hbase_b
          obtain ⟨c, b₀, hc_pos, hcf⟩ := N7_3Geometry.conformal_factor_of_same_dom
            hpb.1 hpb.2.1
            ((N17_2Rev.continuous_dilation hd_p).continuousOn.comp hpa.2.2.1 (fun _ _ => trivial))
            (fun z hz => by
              have hne := hpa.2.2.2.2.2.2.2.2.2.2.2 z hz
              cases h : (incident a.path s.opp.sign).chart (pt z) using OnePoint.rec with
              | infty => exact (hne h).elim | coe w => exact OnePoint.coe_ne_infty _)
            (by
              have hd_diff : DifferentiableOn ℂ (fun z : ℂ => ((dj j : ℝ) : ℂ) * localCoord (incident a.path s.opp.sign).chart z) QuantumZipper.H :=
                (differentiableOn_const _).mul hpa.2.2.2.2.2.2.1
              refine hd_diff.congr fun z hz => ?_
              have hne := hpa.2.2.2.2.2.1 z hz
              simp only [localCoord, Function.comp_apply, ← N17_2Chart.pt_value hne]; rfl)
            (by
              intro z₁ hz₁ z₂ hz₂ heq
              have h1 : ((dj j : ℝ) : ℂ) * localCoord (incident a.path s.opp.sign).chart z₁ =
                  ((dj j : ℝ) : ℂ) * localCoord (incident a.path s.opp.sign).chart z₂ := by
                have hne₁ := hpa.2.2.2.2.2.1 z₁ hz₁
                have hne₂ := hpa.2.2.2.2.2.1 z₂ hz₂
                simpa [localCoord, Function.comp_apply, ← N17_2Chart.pt_value hne₁, ← N17_2Chart.pt_value hne₂] using heq
              exact hpa.2.2.2.2.2.2.2.1 hz₁ hz₂ (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hd_p.ne') h1))
            (by
              rw [hdom]; ext w; simp only [Set.mem_image]
              constructor
              · rintro ⟨z, hz, rfl⟩
                have hne := hpa.2.2.2.2.2.1 z hz
                exact ⟨localCoord (incident a.path s.opp.sign).chart z,
                  hpa.2.2.2.2.2.2.2.2.1 ▸ mem_image_of_mem _ hz, by
                    simp only [localCoord, Function.comp_apply, ← N17_2Chart.pt_value hne]; rfl⟩
              · rintro ⟨u, hu, rfl⟩
                obtain ⟨z, hz, rfl⟩ := hpa.2.2.2.2.2.2.2.2.1.symm ▸ hu
                have hne := hpa.2.2.2.2.2.1 z hz
                exact ⟨z, hz, by simp only [localCoord, Function.comp_apply, ← N17_2Chart.pt_value hne]; rfl⟩)
            hpb.2.2.1 hpb.2.2.2.2.2.2.2.2.2.2.1
            hpb.2.2.2.2.2.2.1 hpb.2.2.2.2.2.2.2.1 hpb.2.2.2.2.2.2.2.2.1
          have hb0_zero : b₀ = 0 := by
            have h0 := (show Set.EqOn (incident (bs j).path s.opp.sign).chart
                (fun z => dilation (dj j : ℝ) ((incident a.path s.opp.sign).chart (aff c b₀ z))) half from
              fun z hz => by
                obtain ⟨w, hw, rfl⟩ := hz
                have hne1 := hpb.2.2.2.2.2.1 w hw
                have hne2 := hpa.2.2.2.2.2.1 _ (by simp [Complex.mul_im, hc_pos, hw])
                rw [← N17_2Chart.pt_value hne1, hcf w hw]
                simp only [Function.comp_apply, localCoord, ← N17_2Chart.pt_value hne2]; rfl).closure hpb.2.2.1
              ((N17_2Rev.continuous_dilation hd_p).continuousOn.comp
                (hpa.2.2.1.comp (N17_2Chart.continuous_aff hc_pos b₀).continuousOn
                  (fun _ hz => N17_2Chart.mapsTo_aff hc_pos b₀ hz)) (fun _ _ => trivial))
              (N1_1.pt_mem_cl le_rfl)
            have hd0 : dilation (dj j : ℝ) (pt 0) = pt 0 := by show pt (((dj j : ℝ) : ℂ) * 0) = pt 0; simp
            have hpa_eq : (incident a.path s.opp.sign).chart (realPt b₀) = (incident a.path s.opp.sign).chart (pt 0) := by
              rw [hpa.2.2.2.2.2.2.2.2.2.1]
              have hinv : ∀ w : Sph, dilation (dj j : ℝ)⁻¹ (dilation (dj j : ℝ) w) = w := fun w => by
                cases w using OnePoint.rec with | infty => rfl | coe u =>
                  show pt (((dj j : ℝ)⁻¹ : ℂ) * (((dj j : ℝ) : ℂ) * u)) = pt u
                  rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hd_p.ne', Complex.ofReal_one, one_mul]
              rw [hpb.2.2.2.2.2.2.2.2.2.1] at h0
              simpa [hinv, realPt, hd0] using (congrArg (dilation (dj j : ℝ)⁻¹) h0).symm
            have hreal_eq := hpa.2.2.2.1 (N4_5J.realPt_mem_closure b₀) (N1_1.pt_mem_cl le_rfl) hpa_eq
            simpa [realPt, pt] using congrArg (fun z => (value z).re) hreal_eq
          refine ⟨c, hc_pos, ?_⟩
          ext z
          rw [← fillChart_apply (qb j) z, show qb j = N7_3Pocket.wallChartAt s.opp s.opp.sign (bs j).path from by rw [← hraw_b],
              hspec_b z.2]
          have hqa_m : ∀ w : N42_1ChartRead.K, qa w ∈ closure half := fun w => by
            rw [← fillChart_apply qa w, hspec_a w.2]; exact hpa.2.2.2.2.1 w.2
          rw [N42_1RecordOperations.compCode_eq (compCode_maps hqa_m (dilCode_maps c)) z,
              dilCode_apply hd_p, N42_1RecordOperations.compCode_eq (dilCode_maps c) z,
              ← fillChart_apply qa _, hspec_a (dilCode_maps c z), dilCode_apply hc_pos z]
          exact (show Set.EqOn (incident (bs j).path s.opp.sign).chart
              (fun w => dilation (dj j : ℝ) ((incident a.path s.opp.sign).chart (dilation c w))) half from
            fun w hw => by
              obtain ⟨u, hu, rfl⟩ := hw
              have h1 := hcf u hu; rw [hb0_zero, Complex.ofReal_zero, add_zero] at h1
              have hne1 := hpb.2.2.2.2.2.1 u hu
              have hne2 := hpa.2.2.2.2.2.1 _ (by simp [Complex.mul_im, hc_pos, hu])
              rw [← N17_2Chart.pt_value hne1, h1]
              simp only [Function.comp_apply, localCoord, ← N17_2Chart.pt_value hne2]; rfl).closure hpb.2.2.1
            ((N17_2Rev.continuous_dilation hd_p).continuousOn.comp
              (hpa.2.2.1.comp (N17_2Rev.continuous_dilation hc_pos).continuousOn
                (fun _ hz => mapsTo_dilation hc_pos hz)) (fun _ _ => trivial)) z.2
        choose cj hcj_pos hqb_eq using hex_c
        let g₀ := N42_1RecordOperations.compCode (cs₀.1, qa)
        let hj : ℕ → C(N42_1ChartRead.K, Sph) := fun j =>
          N42_1RecordOperations.compCode ((csn (φ j)).1, N42_1RecordOperations.compCode (dilCode (dj j : ℝ), qa))
        have hqa_maps : ∀ z : N42_1ChartRead.K, qa z ∈ closure half := fun z => by
          rw [← fillChart_apply qa z, hspec_a z.2]; exact hpa.2.2.2.2.1 z.2
        have hqa_inj : Function.Injective qa := fun z₁ z₂ h => by
          rw [← fillChart_apply qa z₁, ← fillChart_apply qa z₂, hspec_a z₁.2, hspec_a z₂.2] at h
          exact Subtype.ext (hpa.2.2.2.1 z₁.2 z₂.2 h)
        have hgj_eq : ∀ j, N42_1RecordOperations.compCode ((csn (φ j)).1, qb j) =
            N42_1RecordOperations.compCode (hj j, dilCode (cj j)) := fun j => by
          ext z; rw [hqb_eq j]
          simp only [hj, N42_1RecordOperations.compCode_eq (dilCode_maps _),
            N42_1RecordOperations.compCode_eq hqa_maps,
            N42_1RecordOperations.compCode_eq (compCode_maps hqa_maps (dilCode_maps (cj j))),
            N42_1RecordOperations.compCode_eq (compCode_maps (dilCode_maps _) (compCode_maps hqa_maps (dilCode_maps (cj j)))),
            N42_1RecordOperations.compCode_eq (compCode_maps (dilCode_maps _) hqa_maps)]
        have hhj_tend : Tendsto hj atTop (𝓝 g₀) := by
          have hdqa : Tendsto (fun j => N42_1RecordOperations.compCode (dilCode (dj j : ℝ), qa)) atTop (𝓝 qa) := by
            have hid : N42_1RecordOperations.compCode (dilCode 1, qa) = qa := by
              ext z; rw [N42_1RecordOperations.compCode_eq hqa_maps z, dilCode_apply one_pos]
              cases qa z using OnePoint.rec with | infty => rfl | coe w => show pt ((1 : ℂ) * w) = pt w; rw [one_mul]
            rw [← hid]; exact tendsto_compCode (tendsto_dilCode one_pos hd_tend) tendsto_const_nhds hqa_maps (fun _ => hqa_maps)
          exact tendsto_compCode hF_sub hdqa hqa_maps (fun j => compCode_maps (dilCode_maps _) hqa_maps)
        -- Preimages for `g₀` and `hj j` using tracked `yF := cs.2.2.2.2.2.2` (ZERO `pt 0` uniqueness!):
        set yF₀ := cs₀.2.2.2.2.2.2
        obtain ⟨hyF₀_ray, -, hyF₀, xF₀, hxF₀, huF1₀, hlamF₀⟩ := hgood0.2.2.2.2.2.1
        have hxF₀_ray : xF₀ ∈ s.opp.ray := by
          rcases hyF₀_ray with h0 | hyin
          · cases s <;> simp [Side.ray, Side.sign] at h0 hlamF₀ ⊢ <;> linarith
          · cases s <;> simp [Side.ray, Side.sign] at hyin hlamF₀ ⊢ <;> linarith
        have hraw_a : Curve.ofRaw (PathMeasurable.raw a) = a.path :=
          (PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated ha.1)).symm
        have hspec_a' : EqOn (N7_3Pocket.fillChart (N7_3Pocket.wallChartAt s.opp s.opp.sign a.path)) (incident a.path s.opp.sign).chart (closure half) := by
          simpa [hraw_a] using hspec_a
        obtain ⟨_, x₁, -, hx₁', -, -⟩ := exists_real_preimages_strip_gen one_pos hyF₀ hxF₀ hlamF₀
          hyF₀_ray hxF₀_ray hinc_a hbase_a hpa.2.2.2.2.2.2.2.2.2.1 hspec_a'
        have hd1_qa : N42_1RecordOperations.compCode (dilCode 1, qa) = qa := by
          ext z; rw [N42_1RecordOperations.compCode_eq hqa_maps z, dilCode_apply one_pos]
          cases qa z using OnePoint.rec with | infty => rfl | coe w => show pt ((1 : ℂ) * w) = pt w; rw [one_mul]
        have hx₁ : g₀ ⟨realPt x₁, N4_5J.realPt_mem_closure _⟩ = realPt s.opp.sign := by
          simpa [g₀, qa, hraw_a, hd1_qa] using hx₁'
        have hu1₀ : ∀ z : N42_1ChartRead.K, g₀ z = realPt s.opp.sign → z = ⟨realPt x₁, N4_5J.realPt_mem_closure _⟩ := fun z hz => by
          rw [N42_1RecordOperations.compCode_eq hqa_maps z] at hz
          have h1 := huF1₀ _ hz
          have h2 := huF1₀ _ (by rw [← N42_1RecordOperations.compCode_eq hqa_maps]; exact hx₁)
          exact hqa_inj (congrArg Subtype.val (h1.trans h2.symm))
        -- Construct `(y₀_c, x₁)` and `(yj j, x1j j)` DIRECTLY as `if yF = 0 then 0 else realInvOf (realPt (d⁻¹ * yF)) qa`!
        let y₀_c : ℝ := if yF₀ = 0 then 0 else realInvOf (realPt yF₀) qa
        have hy₀_c_qa : yF₀ ≠ 0 → qa ⟨realPt y₀_c, N4_5J.realPt_mem_closure _⟩ = realPt yF₀ := fun h0 => by
          obtain ⟨r, -, hreq⟩ := exists_real_preimage_opp_mark_gen one_pos hinc_a hbase_a hspec_a' (hyF₀_ray.resolve_left h0)
          have hqa_r : qa ⟨realPt r, N4_5J.realPt_mem_closure _⟩ = realPt yF₀ := by simpa [qa, hraw_a] using hreq
          have hinv_r : realInvOf (realPt yF₀) qa = r := realInvOf_eq (fun z hz => hqa_inj (hz.trans hqa_r.symm)) hqa_r
          simpa [y₀_c, h0, hinv_r] using hqa_r
        have hy₀_c_zero : y₀_c = 0 ↔ yF₀ = 0 := by
          by_cases h0 : yF₀ = 0
          · simp [y₀_c, h0]
          · simp only [y₀_c, h0, ↓reduceIte, iff_false]
            intro heq
            have h1 := hy₀_c_qa h0; rw [heq] at h1
            have hqa0 : qa ⟨pt 0, N1_1.pt_mem_cl le_rfl⟩ = pt 0 := by
              rw [← fillChart_apply qa, show qa = N7_3Pocket.wallChartAt s.opp s.opp.sign a.path by rw [← hraw_a],
                  hspec_a' (N1_1.pt_mem_cl le_rfl), hpa.2.2.2.2.2.2.2.2.2.1]
            have : pt 0 = realPt yF₀ := by simpa [realPt, hqa0] using h1
            exact h0 (Complex.ofReal_injective (OnePoint.coe_injective this)).symm
        have hlam₀_c : 0 < s.opp.sign * (x₁ - y₀_c) := by
          have hqa0 : qa ⟨pt 0, N1_1.pt_mem_cl le_rfl⟩ = pt 0 := by
            rw [← fillChart_apply qa, show qa = N7_3Pocket.wallChartAt s.opp s.opp.sign a.path by rw [← hraw_a],
                hspec_a' (N1_1.pt_mem_cl le_rfl), hpa.2.2.2.2.2.2.2.2.2.1]
          have hqa_x1 : qa ⟨realPt x₁, N4_5J.realPt_mem_closure _⟩ = realPt xF₀ := by
            have h1 := hx₁; rw [N42_1RecordOperations.compCode_eq hqa_maps] at h1
            exact congrArg Subtype.val (huF1₀ _ h1)
          obtain ⟨r_x, hrx_ray, hrx_eq⟩ := exists_real_preimage_opp_mark_gen one_pos hinc_a hbase_a hspec_a' hxF₀_ray
          have hx1_eq_rx : x₁ = r_x :=
            Complex.ofReal_injective (OnePoint.coe_injective (congrArg Subtype.val (hqa_inj (hqa_x1.trans (by simpa [qa, hraw_a] using hrx_eq.symm)))))
          by_cases h0 : yF₀ = 0
          · rw [show y₀_c = 0 from hy₀_c_zero.2 h0, sub_zero, hx1_eq_rx]; exact hrx_ray
          · obtain ⟨r_y, hry_ray, hry_eq⟩ := exists_real_preimage_opp_mark_gen one_pos hinc_a hbase_a hspec_a' (hyF₀_ray.resolve_left h0)
            have hy0c_eq : y₀_c = r_y :=
              Complex.ofReal_injective (OnePoint.coe_injective (congrArg Subtype.val (hqa_inj ((hy₀_c_qa h0).trans (by simpa [qa, hraw_a] using hry_eq.symm)))))
            -- `φ(t) = s.opp.sign * (value (qa (realPt (s.opp.sign * t)))).re` is strictly monotone on `[0, ∞)`!
            have hqa_mono : ∀ {a₁ a₂ : ℝ}, a₁ ∈ s.opp.ray → a₂ ∈ s.opp.ray →
                qa ⟨realPt a₁, N4_5J.realPt_mem_closure _⟩ = realPt yF₀ →
                qa ⟨realPt a₂, N4_5J.realPt_mem_closure _⟩ = realPt xF₀ →
                0 < s.opp.sign * (a₂ - a₁) := by
              intro a₁ a₂ ha₁ ha₂ h1 h2
              -- Same 10-line IVT proof as `exists_real_preimages_strip_gen`!
              let φ : ℝ → ℝ := fun t => s.opp.sign * (value (qa ⟨realPt (s.opp.sign * t), N4_5J.realPt_mem_closure _⟩)).re
              have hφ0 : φ 0 = 0 := by simp [φ, realPt, hqa0, value]
              have hφ_pos : ∀ t > 0, 0 < φ t := fun t ht => by
                have htr : s.opp.sign * t ∈ s.opp.ray := by cases s <;> simp [Side.ray, Side.sign] <;> linarith
                have hmem : qa ⟨realPt (s.opp.sign * t), N4_5J.realPt_mem_closure _⟩ ∈ s.opp.physicalRay := by
                  rw [← fillChart_apply qa, show qa = N7_3Pocket.wallChartAt s.opp s.opp.sign a.path by rw [← hraw_a],
                      hspec_a' (N4_5J.realPt_mem_closure _), ← hbase_a]
                  exact ⟨realPt (s.opp.sign * t), ⟨s.opp.sign * t, htr, rfl⟩, rfl⟩
                obtain ⟨u, hu, hueq⟩ := hmem
                simp only [φ, hueq, realPt, value, Complex.ofReal_re]
                cases s <;> simp [Side.ray, Side.sign] at hu ⊢ <;> linarith
              have hφ_cont : ContinuousOn φ (Set.Ici 0) := fun t ht => by
                have hne : qa ⟨realPt (s.opp.sign * t), N4_5J.realPt_mem_closure _⟩ ≠ pole := by
                  rw [← fillChart_apply qa, show qa = N7_3Pocket.wallChartAt s.opp s.opp.sign a.path by rw [← hraw_a],
                      hspec_a' (N4_5J.realPt_mem_closure _)]
                  exact hpa.2.2.2.2.2.2.2.2.2.2.2 _ (by simp)
                exact (((continuous_const.mul Complex.continuous_re).continuousAt.comp
                  (N4_5.continuousAt_value hne)).comp (qa.continuous.comp (Continuous.subtype_mk
                  ((N1_1.continuous_pt.comp Complex.continuous_ofReal).comp (continuous_const.mul continuous_id)) _)).continuousAt).continuousWithinAt
              have hφ_inj : InjOn φ (Set.Ici 0) := fun t₁ ht₁ t₂ ht₂ heq => by
                have hreal : ∀ t ≥ 0, qa ⟨realPt (s.opp.sign * t), N4_5J.realPt_mem_closure _⟩ = realPt (s.opp.sign * φ t) := fun t ht => by
                  by_cases ht0 : t = 0
                  · subst ht0; simp [φ, realPt, hqa0, value]
                  · have htr : s.opp.sign * t ∈ s.opp.ray := by
                      have htp : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
                      cases s <;> simp [Side.ray, Side.sign] <;> linarith
                    have hmem : qa ⟨realPt (s.opp.sign * t), N4_5J.realPt_mem_closure _⟩ ∈ s.opp.physicalRay := by
                      rw [← fillChart_apply qa, show qa = N7_3Pocket.wallChartAt s.opp s.opp.sign a.path by rw [← hraw_a],
                          hspec_a' (N4_5J.realPt_mem_closure _), ← hbase_a]
                      exact ⟨realPt (s.opp.sign * t), ⟨s.opp.sign * t, htr, rfl⟩, rfl⟩
                    obtain ⟨u, _, hueq⟩ := hmem
                    have hsq : s.opp.sign * s.opp.sign = 1 := by cases s <;> norm_num [Side.sign]
                    simp only [φ, hueq, realPt, value, Complex.ofReal_re, ← mul_assoc, hsq, one_mul]
                have h12 : qa ⟨realPt (s.opp.sign * t₁), N4_5J.realPt_mem_closure _⟩ =
                    qa ⟨realPt (s.opp.sign * t₂), N4_5J.realPt_mem_closure _⟩ := by
                  rw [hreal t₁ ht₁, hreal t₂ ht₂, heq]
                have hmul := Complex.ofReal_injective (OnePoint.coe_injective (congrArg Subtype.val (hqa_inj h12)))
                exact mul_left_cancel₀ (by cases s <;> norm_num [Side.sign]) hmul
              have hsq : s.opp.sign * s.opp.sign = 1 := by cases s <;> norm_num [Side.sign]
              set t1 := s.opp.sign * a₁; set t2 := s.opp.sign * a₂
              have ht1 : 0 < t1 := ha₁; have ht2 : 0 < t2 := ha₂
              have hφ1 : φ t1 = s.opp.sign * yF₀ := by simp only [φ, t1, ← mul_assoc, hsq, one_mul, h1, realPt, value, Complex.ofReal_re]
              have hφ2 : φ t2 = s.opp.sign * xF₀ := by simp only [φ, t2, ← mul_assoc, hsq, one_mul, h2, realPt, value, Complex.ofReal_re]
              have hlt12 : φ t1 < φ t2 := by rw [hφ1, hφ2]; linarith
              have ht12 : t1 < t2 := by
                by_contra hle; push_neg at hle
                rcases hle.eq_or_lt with rfl | hlt
                · exact lt_irrefl _ hlt12
                · obtain ⟨t₀, ht₀, hφt₀⟩ := intermediate_value_Icc ht2.le (hφ_cont.mono fun _ h => h.1)
                    ⟨hφ0.symm ▸ (hφ_pos t1 ht1).le, hlt12.le⟩
                  have := hφ_inj ht₀.1 ht1.le hφt₀; linarith [ht₀.2]
              have : s.opp.sign * (a₂ - a₁) = t2 - t1 := by dsimp only [t1, t2]; ring
              linarith
            exact hqa_mono (hy0c_eq ▸ hry_ray) (hx1_eq_rx ▸ hrx_ray) (hy₀_c_qa h0) hqa_x1
        -- Analogous `(yj j, x1j j, hu1j j, hlamj j)` for each `j`!
        let yFj : ℕ → ℝ := fun j => (csn (φ j)).2.2.2.2.2.2
        let yj : ℕ → ℝ := fun j => if yFj j = 0 then 0 else realInvOf (realPt ((dj j : ℝ)⁻¹ * yFj j)) qa
        have hex_hj : ∀ j, ∃ x1j : ℝ,
            (hj j) ⟨realPt x1j, N4_5J.realPt_mem_closure _⟩ = realPt s.opp.sign ∧
            (∀ z : N42_1ChartRead.K, (hj j) z = realPt s.opp.sign → z = ⟨realPt x1j, N4_5J.realPt_mem_closure _⟩) ∧
            0 < s.opp.sign * (x1j - yj j) ∧
            (yFj j ≠ 0 → qa ⟨realPt (yj j), N4_5J.realPt_mem_closure _⟩ = realPt ((dj j : ℝ)⁻¹ * yFj j)) := fun j => by
          obtain ⟨hyFn_ray, -, hyFn, xFn, hxFn, huF1n, hlamFn⟩ := (hgoodn (φ j)).2.2.2.2.2.1
          have hxFn_ray : xFn ∈ s.opp.ray := by
            rcases hyFn_ray with h0 | hyin
            · cases s <;> simp [Side.ray, Side.sign] at h0 hlamFn ⊢ <;> linarith
            · cases s <;> simp [Side.ray, Side.sign] at hyin hlamFn ⊢ <;> linarith
          obtain ⟨_, x1j, -, h2, -, -⟩ := exists_real_preimages_strip_gen (NNReal.coe_pos.2 (hd_pos j))
            hyFn hxFn hlamFn hyFn_ray hxFn_ray hinc_a hbase_a hpa.2.2.2.2.2.2.2.2.2.1 hspec_a'
          have h2' : (hj j) ⟨realPt x1j, N4_5J.realPt_mem_closure _⟩ = realPt s.opp.sign := by simpa [hj, qa, hraw_a] using h2
          have hd_p : (0 : ℝ) < dj j := NNReal.coe_pos.2 (hd_pos j)
          have hinv_d : ∀ w : Sph, dilation (dj j : ℝ)⁻¹ (dilation (dj j : ℝ) w) = w := fun w => by
            cases w using OnePoint.rec with | infty => rfl | coe u =>
              show pt (((dj j : ℝ)⁻¹ : ℂ) * (((dj j : ℝ) : ℂ) * u)) = pt u
              rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hd_p.ne', Complex.ofReal_one, one_mul]
          have hu1j : ∀ z : N42_1ChartRead.K, (hj j) z = realPt s.opp.sign → z = ⟨realPt x1j, N4_5J.realPt_mem_closure _⟩ := fun z hz => by
            have hA := huF1n _ (by
              rw [← N42_1RecordOperations.compCode_eq (compCode_maps (dilCode_maps _) hqa_maps)]
              exact hz)
            have hB := huF1n _ (by
              rw [← N42_1RecordOperations.compCode_eq (compCode_maps (dilCode_maps _) hqa_maps)]
              exact h2')
            have hC := congrArg Subtype.val (hA.trans hB.symm)
            rw [N42_1RecordOperations.compCode_eq hqa_maps z, N42_1RecordOperations.compCode_eq hqa_maps,
                dilCode_apply hd_p, dilCode_apply hd_p] at hC
            exact hqa_inj (by simpa [hinv_d] using congrArg (dilation (dj j : ℝ)⁻¹) hC)
          have hyj_qa : yFj j ≠ 0 → qa ⟨realPt (yj j), N4_5J.realPt_mem_closure _⟩ = realPt ((dj j : ℝ)⁻¹ * yFj j) := fun h0 => by
            obtain ⟨r, -, hreq⟩ := exists_real_preimage_opp_mark_gen hd_p hinc_a hbase_a hspec_a' (hyFn_ray.resolve_left h0)
            have hqa_r : qa ⟨realPt r, N4_5J.realPt_mem_closure _⟩ = realPt ((dj j : ℝ)⁻¹ * yFj j) := by
              simpa [qa, hraw_a, yFj] using hreq
            have hinv_r : realInvOf (realPt ((dj j : ℝ)⁻¹ * yFj j)) qa = r :=
              realInvOf_eq (fun z hz => hqa_inj (hz.trans hqa_r.symm)) hqa_r
            simpa [yj, h0, hinv_r] using hqa_r
          have hlam_j : 0 < s.opp.sign * (x1j - yj j) := by
            have hqa0 : qa ⟨pt 0, N1_1.pt_mem_cl le_rfl⟩ = pt 0 := by
              rw [← fillChart_apply qa, show qa = N7_3Pocket.wallChartAt s.opp s.opp.sign a.path by rw [← hraw_a],
                  hspec_a' (N1_1.pt_mem_cl le_rfl), hpa.2.2.2.2.2.2.2.2.2.1]
            have hqa_x1 : qa ⟨realPt x1j, N4_5J.realPt_mem_closure _⟩ = realPt ((dj j : ℝ)⁻¹ * xFn) := by
              have hA := huF1n _ (by
                rw [← N42_1RecordOperations.compCode_eq (compCode_maps (dilCode_maps _) hqa_maps)]
                exact h2')
              have hC := congrArg Subtype.val hA
              rw [N42_1RecordOperations.compCode_eq hqa_maps, dilCode_apply hd_p] at hC
              have := congrArg (dilation (dj j : ℝ)⁻¹) hC; rw [hinv_d] at this; exact this
            obtain ⟨r_x, hrx_ray, hrx_eq⟩ := exists_real_preimage_opp_mark_gen hd_p hinc_a hbase_a hspec_a' hxFn_ray
            have hx1_eq_rx : x1j = r_x :=
              Complex.ofReal_injective (OnePoint.coe_injective (congrArg Subtype.val (hqa_inj (hqa_x1.trans (by simpa [qa, hraw_a] using hrx_eq.symm)))))
            by_cases h0 : yFj j = 0
            · simp only [yj, h0, ↓reduceIte, sub_zero, hx1_eq_rx]; exact hrx_ray
            · obtain ⟨r_y, hry_ray, hry_eq⟩ := exists_real_preimage_opp_mark_gen hd_p hinc_a hbase_a hspec_a' (hyFn_ray.resolve_left h0)
              have hyj_eq : yj j = r_y :=
                Complex.ofReal_injective (OnePoint.coe_injective (congrArg Subtype.val
                  (hqa_inj ((hyj_qa h0).trans (by simpa [qa, hraw_a, yFj] using hry_eq.symm)))))
              -- Same strict monotonicity of `φ(t)` on `[0, ∞)`!
              let φq : ℝ → ℝ := fun t => s.opp.sign * (value (qa ⟨realPt (s.opp.sign * t), N4_5J.realPt_mem_closure _⟩)).re
              have hφ0 : φq 0 = 0 := by simp [φq, realPt, hqa0, value]
              have hφ_pos : ∀ t > 0, 0 < φq t := fun t ht => by
                have htr : s.opp.sign * t ∈ s.opp.ray := by cases s <;> simp [Side.ray, Side.sign] <;> linarith
                have hmem : qa ⟨realPt (s.opp.sign * t), N4_5J.realPt_mem_closure _⟩ ∈ s.opp.physicalRay := by
                  rw [← fillChart_apply qa, show qa = N7_3Pocket.wallChartAt s.opp s.opp.sign a.path by rw [← hraw_a],
                      hspec_a' (N4_5J.realPt_mem_closure _), ← hbase_a]
                  exact ⟨realPt (s.opp.sign * t), ⟨s.opp.sign * t, htr, rfl⟩, rfl⟩
                obtain ⟨u, hu, hueq⟩ := hmem
                simp only [φq, hueq, realPt, value, Complex.ofReal_re]
                cases s <;> simp [Side.ray, Side.sign] at hu ⊢ <;> linarith
              have hφ_cont : ContinuousOn φq (Set.Ici 0) := fun t _ => by
                have hne : qa ⟨realPt (s.opp.sign * t), N4_5J.realPt_mem_closure _⟩ ≠ pole := by
                  rw [← fillChart_apply qa, show qa = N7_3Pocket.wallChartAt s.opp s.opp.sign a.path by rw [← hraw_a],
                      hspec_a' (N4_5J.realPt_mem_closure _)]
                  exact hpa.2.2.2.2.2.2.2.2.2.2.2 _ (by simp)
                exact (((continuous_const.mul Complex.continuous_re).continuousAt.comp
                  (N4_5.continuousAt_value hne)).comp (qa.continuous.comp (Continuous.subtype_mk
                  ((N1_1.continuous_pt.comp Complex.continuous_ofReal).comp (continuous_const.mul continuous_id)) _)).continuousAt).continuousWithinAt
              have hφ_inj : InjOn φq (Set.Ici 0) := fun t₁ ht₁ t₂ ht₂ heq => by
                have hreal : ∀ t ≥ 0, qa ⟨realPt (s.opp.sign * t), N4_5J.realPt_mem_closure _⟩ = realPt (s.opp.sign * φq t) := fun t ht => by
                  by_cases ht0 : t = 0
                  · subst ht0; simp [φq, realPt, hqa0, value]
                  · have htr : s.opp.sign * t ∈ s.opp.ray := by
                      have htp : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
                      cases s <;> simp [Side.ray, Side.sign] <;> linarith
                    have hmem : qa ⟨realPt (s.opp.sign * t), N4_5J.realPt_mem_closure _⟩ ∈ s.opp.physicalRay := by
                      rw [← fillChart_apply qa, show qa = N7_3Pocket.wallChartAt s.opp s.opp.sign a.path by rw [← hraw_a],
                          hspec_a' (N4_5J.realPt_mem_closure _), ← hbase_a]
                      exact ⟨realPt (s.opp.sign * t), ⟨s.opp.sign * t, htr, rfl⟩, rfl⟩
                    obtain ⟨u, _, hueq⟩ := hmem
                    have hsq : s.opp.sign * s.opp.sign = 1 := by cases s <;> norm_num [Side.sign]
                    simp only [φq, hueq, realPt, value, Complex.ofReal_re, ← mul_assoc, hsq, one_mul]
                have h12 : qa ⟨realPt (s.opp.sign * t₁), N4_5J.realPt_mem_closure _⟩ =
                    qa ⟨realPt (s.opp.sign * t₂), N4_5J.realPt_mem_closure _⟩ := by rw [hreal t₁ ht₁, hreal t₂ ht₂, heq]
                have hmul := Complex.ofReal_injective (OnePoint.coe_injective (congrArg Subtype.val (hqa_inj h12)))
                exact mul_left_cancel₀ (by cases s <;> norm_num [Side.sign]) hmul
              have hsq : s.opp.sign * s.opp.sign = 1 := by cases s <;> norm_num [Side.sign]
              set t1 := s.opp.sign * yj j; set t2 := s.opp.sign * x1j
              have ht1 : 0 < t1 := hyj_eq ▸ hry_ray; have ht2 : 0 < t2 := hx1_eq_rx ▸ hrx_ray
              have hφ1 : φq t1 = (dj j : ℝ)⁻¹ * (s.opp.sign * yFj j) := by
                simp only [φq, t1, ← mul_assoc, hsq, one_mul, hyj_qa h0, realPt, value, Complex.ofReal_re]; ring
              have hφ2 : φq t2 = (dj j : ℝ)⁻¹ * (s.opp.sign * xFn) := by
                simp only [φq, t2, ← mul_assoc, hsq, one_mul, hqa_x1, realPt, value, Complex.ofReal_re]; ring
              have hlt12 : φq t1 < φq t2 := by rw [hφ1, hφ2]; have := mul_pos (inv_pos.2 hd_p) hlamFn; linarith
              have ht12 : t1 < t2 := by
                by_contra hle; push_neg at hle
                rcases hle.eq_or_lt with rfl | hlt
                · exact lt_irrefl _ hlt12
                · obtain ⟨t₀, ht₀, hφt₀⟩ := intermediate_value_Icc ht2.le (hφ_cont.mono fun _ h => h.1)
                    ⟨hφ0.symm ▸ (hφ_pos t1 ht1).le, hlt12.le⟩
                  have := hφ_inj ht₀.1 ht1.le hφt₀; linarith [ht₀.2]
              have : s.opp.sign * (x1j - yj j) = t2 - t1 := by dsimp only [t1, t2]; ring
              linarith
          exact ⟨x1j, h2', hu1j, hlam_j, hyj_qa⟩
        choose x1j hx1j hu1j hlamj hyj_qa using hex_hj
        have hqa_inv_tend : ∀ {mn : ℕ → ℝ} {m₀ : ℝ}
            (hpre_n : ∀ j, ∃ r : ℝ, qa ⟨realPt r, N4_5J.realPt_mem_closure _⟩ = realPt (mn j))
            (hpre_0 : ∃ r : ℝ, qa ⟨realPt r, N4_5J.realPt_mem_closure _⟩ = realPt m₀)
            (hm_t : Tendsto mn atTop (𝓝 m₀)),
            Tendsto (fun j => realInvOf (realPt (mn j)) qa) atTop (𝓝 (realInvOf (realPt m₀) qa)) := by
          intro mn m₀ hpre_n hpre_0 hm_t
          choose rn hrn using hpre_n; obtain ⟨r₀, hr₀⟩ := hpre_0
          have heqn : ∀ j, realInvOf (realPt (mn j)) qa = rn j := fun j =>
            realInvOf_eq (fun z hz => hqa_inj (hz.trans (hrn j).symm)) (hrn j)
          have heq0 : realInvOf (realPt m₀) qa = r₀ :=
            realInvOf_eq (fun z hz => hqa_inj (hz.trans hr₀.symm)) hr₀
          simp only [heqn, heq0]
          have hpt_t : Tendsto (fun j => realPt (mn j)) atTop (𝓝 (realPt m₀)) :=
            (N1_1.continuous_pt.comp Complex.continuous_ofReal).tendsto m₀ |>.comp hm_t
          have h1 := inv_tendsto_of_uniform (f := fun _ => qa) tendsto_const_nhds
            (fun z hz => hqa_inj hz)
            (x := fun j => ⟨realPt (rn j), N4_5J.realPt_mem_closure _⟩)
            (x₀ := ⟨realPt r₀, N4_5J.realPt_mem_closure _⟩) (by simpa [hrn, hr₀] using hpt_t)
          have hv : ContinuousAt (fun z : Sph => (value z).re) (realPt r₀) :=
            (Complex.continuous_re.continuousAt).comp (N4_5.continuousAt_value (OnePoint.coe_ne_infty _))
          simpa [realPt, value] using hv.tendsto.comp ((continuous_subtype_val.tendsto _).comp h1)
        have hyFj_z : ∀ j, yFj j = 0 ↔ yF₀ = 0 := fun j => decide_eq_decide.1 (hzY_eq (φ j))
        have hyFj_tend : Tendsto yFj atTop (𝓝 yF₀) := hyF_tend.comp hφ_tend
        have hy_tend : Tendsto yj atTop (𝓝 y₀_c) := by
          by_cases h0 : yF₀ = 0
          · have h1 : ∀ j, yj j = 0 := fun j => by simp [yj, (hyFj_z j).2 h0]
            have h2 : y₀_c = 0 := by simp [y₀_c, h0]
            simp only [h1, h2]; exact tendsto_const_nhds
          · have h1 : ∀ j, yj j = realInvOf (realPt ((dj j : ℝ)⁻¹ * yFj j)) qa := fun j => by
              simp [yj, show yFj j ≠ 0 from fun hc => h0 ((hyFj_z j).1 hc)]
            have h2 : y₀_c = realInvOf (realPt yF₀) qa := by simp [y₀_c, h0]
            simp only [h1, h2]
            have hm_t : Tendsto (fun j => (dj j : ℝ)⁻¹ * yFj j) atTop (𝓝 yF₀) := by
              simpa using (hd_tend.inv₀ one_ne_zero).mul hyFj_tend
            exact hqa_inv_tend (fun j => ⟨yj j, hyj_qa j (fun hc => h0 ((hyFj_z j).1 hc))⟩)
              ⟨y₀_c, hy₀_c_qa h0⟩ hm_t
        have hx_tend : Tendsto x1j atTop (𝓝 x₁) := by
          have h1 := inv_tendsto_of_uniform hhj_tend (fun z hz => hu1₀ z (hz.trans hx₁))
            (x := fun j => ⟨realPt (x1j j), N4_5J.realPt_mem_closure _⟩)
            (x₀ := ⟨realPt x₁, N4_5J.realPt_mem_closure _⟩) (by simpa [hx1j, hx₁] using tendsto_const_nhds)
          have hv : ContinuousAt (fun z : Sph => (value z).re) (realPt x₁) :=
            (Complex.continuous_re.continuousAt).comp (N4_5.continuousAt_value (OnePoint.coe_ne_infty _))
          simpa [realPt, value] using hv.tendsto.comp ((continuous_subtype_val.tendsto _).comp h1)
        have hinv_yj_qb : ∀ j, (if yFj j = 0 then (0 : ℝ) else realInvOf (realPt (yFj j)) (qb j)) = (cj j)⁻¹ * yj j := fun j => by
          by_cases h0 : yFj j = 0
          · simp [yj, h0]
          · simp only [h0, ↓reduceIte]
            have hqb_inj : Function.Injective (qb j) := by
              rw [hqb_eq j]; intro z₁ z₂ heq
              have hd_p : (0 : ℝ) < dj j := NNReal.coe_pos.2 (hd_pos j)
              have hc_p : 0 < cj j := hcj_pos j
              rw [N42_1RecordOperations.compCode_eq (compCode_maps hqa_maps (dilCode_maps _)) z₁,
                  N42_1RecordOperations.compCode_eq (compCode_maps hqa_maps (dilCode_maps _)) z₂,
                  dilCode_apply hd_p, dilCode_apply hd_p] at heq
              have hinv_d : ∀ w : Sph, dilation (dj j : ℝ)⁻¹ (dilation (dj j : ℝ) w) = w := fun w => by
                cases w using OnePoint.rec with | infty => rfl | coe u =>
                  show pt (((dj j : ℝ)⁻¹ : ℂ) * (((dj j : ℝ) : ℂ) * u)) = pt u
                  rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hd_p.ne', Complex.ofReal_one, one_mul]
              have h1 := congrArg (dilation (dj j : ℝ)⁻¹) heq; rw [hinv_d, hinv_d] at h1
              rw [N42_1RecordOperations.compCode_eq (dilCode_maps _) z₁,
                  N42_1RecordOperations.compCode_eq (dilCode_maps _) z₂] at h1
              have h2 := congrArg Subtype.val (hqa_inj h1)
              rw [dilCode_apply hc_p z₁, dilCode_apply hc_p z₂] at h2
              have hinv_c : ∀ w : Sph, dilation (cj j)⁻¹ (dilation (cj j) w) = w := fun w => by
                cases w using OnePoint.rec with | infty => rfl | coe u =>
                  show pt (((cj j)⁻¹ : ℂ) * (((cj j) : ℂ) * u)) = pt u
                  rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hc_p.ne', Complex.ofReal_one, one_mul]
              exact Subtype.ext (by simpa [hinv_c] using congrArg (dilation (cj j)⁻¹) h2)
            have hval_qb : qb j ⟨realPt ((cj j)⁻¹ * yj j), N4_5J.realPt_mem_closure _⟩ = realPt (yFj j) := by
              rw [hqb_eq j]
              have hinner : N42_1RecordOperations.compCode (qa, dilCode (cj j))
                  ⟨realPt ((cj j)⁻¹ * yj j), N4_5J.realPt_mem_closure _⟩ = realPt ((dj j : ℝ)⁻¹ * yFj j) := by
                rw [N42_1RecordOperations.compCode_eq (dilCode_maps _)]
                have hc_eq : dilCode (cj j) ⟨realPt ((cj j)⁻¹ * yj j), N4_5J.realPt_mem_closure _⟩ = realPt (yj j) := by
                  rw [dilCode_apply (hcj_pos j)]; show pt (((cj j : ℝ) : ℂ) * (((cj j)⁻¹ * yj j : ℝ) : ℂ)) = pt ((yj j : ℝ) : ℂ)
                  rw [← Complex.ofReal_mul, ← mul_assoc, mul_inv_cancel₀ (hcj_pos j).ne', one_mul]
                simpa [hc_eq] using hyj_qa j h0
              rw [N42_1RecordOperations.compCode_eq (compCode_maps hqa_maps (dilCode_maps _)),
                  hinner, dilCode_apply (NNReal.coe_pos.2 (hd_pos j))]
              show pt (((dj j : ℝ) : ℂ) * (((dj j : ℝ)⁻¹ * yFj j : ℝ) : ℂ)) = pt ((yFj j : ℝ) : ℂ)
              rw [← Complex.ofReal_mul, ← mul_assoc, mul_inv_cancel₀ (NNReal.coe_pos.2 (hd_pos j)).ne', one_mul]
            exact realInvOf_eq (fun z hz => hqb_inj (hz.trans hval_qb.symm)) hval_qb
        have hcn_eq : ∀ j, canonNormAt s (N42_1RecordOperations.compCode ((csn (φ j)).1, qb j))
            (if yFj j = 0 then 0 else realInvOf (realPt (yFj j)) (qb j)) = canonNormAt s (hj j) (yj j) := fun j => by
          rw [hgj_eq j, hinv_yj_qb j]
          exact canonNormAt_comp_dil (hcj_pos j) (hu1j j) (hx1j j) (hlamj j)
        have hcn_tend : Tendsto (fun j => canonNormAt s (N42_1RecordOperations.compCode ((csn (φ j)).1, qb j))
            (if yFj j = 0 then 0 else realInvOf (realPt (yFj j)) (qb j))) atTop
            (𝓝 (canonNormAt s g₀ y₀_c)) := by
          simp only [hcn_eq]; exact tendsto_canonNormAt hhj_tend hy_tend hx₁ hu1₀ hx1j hu1j hlam₀_c
        have hpre_qa : ∀ j, ∀ m ∈ ((csn (φ j)).2.1.atSide s.opp).reverse.filter (fun m => decide (m.1 ≠ yFj j)), m.1 ≠ 0 →
            ∃ r : ℝ, qa ⟨realPt r, N4_5J.realPt_mem_closure _⟩ = realPt ((dj j : ℝ)⁻¹ * m.1) := fun j m hm hm0 => by
          have hm_mem : m ∈ (csn (φ j)).2.1.atSide s.opp := List.mem_reverse.1 (List.mem_filter.1 hm).1
          obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.1 hm_mem
          have hm_ray : ((csn (φ j)).2.1.atSide s.opp)[idx].1 ∈ s.opp.ray := by
            cases s
            · exact lt_of_le_of_ne ((hgoodn (φ j)).1.1.2.1 ⟨idx, hidx⟩) (Ne.symm hm0)
            · exact lt_of_le_of_ne ((hgoodn (φ j)).1.1.1 ⟨idx, hidx⟩) hm0
          obtain ⟨r, _, hr⟩ := exists_real_preimage_opp_mark_gen (NNReal.coe_pos.2 (hd_pos j)) hinc_a hbase_a hspec_a' hm_ray
          exact ⟨r, by simpa [qa, hraw_a] using hr⟩
        have hpre_qa0 : ∀ m ∈ (cs₀.2.1.atSide s.opp).reverse.filter (fun m => decide (m.1 ≠ yF₀)), m.1 ≠ 0 →
            ∃ r : ℝ, qa ⟨realPt r, N4_5J.realPt_mem_closure _⟩ = realPt m.1 := fun m hm hm0 => by
          have hm_mem : m ∈ cs₀.2.1.atSide s.opp := List.mem_reverse.1 (List.mem_filter.1 hm).1
          obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.1 hm_mem
          have hm_ray : (cs₀.2.1.atSide s.opp)[idx].1 ∈ s.opp.ray := by
            cases s
            · exact lt_of_le_of_ne (hgood0.1.1.2.1 ⟨idx, hidx⟩) (Ne.symm hm0)
            · exact lt_of_le_of_ne (hgood0.1.1.1 ⟨idx, hidx⟩) hm0
          obtain ⟨r, _, hr⟩ := exists_real_preimage_opp_mark_gen one_pos hinc_a hbase_a hspec_a' hm_ray
          exact ⟨r, by simpa [qa, hraw_a] using hr⟩
        have heqY_opp_sub : ∀ j, ((csn (φ j)).2.1.atSide s.opp).map (fun m => decide (m.1 = yFj j)) =
            (cs₀.2.1.atSide s.opp).map (fun m => decide (m.1 = yF₀)) := fun j => by
          cases s; exact heqYR_eq (φ j); exact heqYL_eq (φ j)
        have hrem_eq_j : ∀ j, (activePSDet k s (csn (φ j)) (dj j) a).2.2.2.2.2.1 =
            (let opp := (csn (φ j)).2.1.atSide s.opp
             if yFj j = 0 then ⟨0, []⟩
             else
               let before := opp.reverse.filter (fun m => decide (m.1 ≠ yFj j))
               let inner := before.filter (fun m => decide (m.1 ≠ 0))
               let bot := -(before.foldl (fun acc m => acc + m.2) 0)
               let zeroJump := (csn (φ j)).2.1.cum s.opp 0
               let rawSteps : List (ℝ × ℝ) :=
                 (inner.map fun m => (s.sign * (realInvOf (realPt ((dj j : ℝ)⁻¹ * m.1)) qa - yj j) / (s.opp.sign * (x1j j - yj j)), m.2)) ++
                 [(s.sign * (0 - yj j) / (s.opp.sign * (x1j j - yj j)), zeroJump)]
               ⟨bot, rawSteps.filter (fun p => decide (p.2 ≠ 0))⟩) := fun j => by
          simp only [activePSDet, htop, ↓reduceIte]
          have hinv_x : realInvOf (realPt s.opp.sign) (N42_1RecordOperations.compCode ((csn (φ j)).1, qb j)) = (cj j)⁻¹ * x1j j := by
            rw [hgj_eq j]; exact realInvOf_comp_dil (hcj_pos j) (hu1j j) (hx1j j)
          have hlam_eq : s.opp.sign * ((cj j)⁻¹ * x1j j - (cj j)⁻¹ * yj j) = (cj j)⁻¹ * (s.opp.sign * (x1j j - yj j)) := by ring
          show canonRemActive s (csn (φ j)).2.1 (qb j) (yFj j) (if yFj j = 0 then 0 else realInvOf (realPt (yFj j)) (qb j)) _ = _
          rw [hinv_yj_qb j, hinv_x, hlam_eq]
          exact canonRemActive_comp_dil (hcj_pos j) (NNReal.coe_pos.2 (hd_pos j)) hqa_inj hqa_maps (hqb_eq j) (hlamj j) (hpre_qa j)
        have hrem_eq_0 : (activePS k s cs₀ a).2.2.2.2.2.1 =
            (let opp := cs₀.2.1.atSide s.opp
             if yF₀ = 0 then ⟨0, []⟩
             else
               let before := opp.reverse.filter (fun m => decide (m.1 ≠ yF₀))
               let inner := before.filter (fun m => decide (m.1 ≠ 0))
               let bot := -(before.foldl (fun acc m => acc + m.2) 0)
               let zeroJump := cs₀.2.1.cum s.opp 0
               let rawSteps : List (ℝ × ℝ) :=
                 (inner.map fun m => (s.sign * (realInvOf (realPt m.1) qa - y₀_c) / (s.opp.sign * (x₁ - y₀_c)), m.2)) ++
                 [(s.sign * (0 - y₀_c) / (s.opp.sign * (x₁ - y₀_c)), zeroJump)]
               ⟨bot, rawSteps.filter (fun p => decide (p.2 ≠ 0))⟩) := by
          simp only [activePS, htop, ↓reduceIte, realInvOf_eq hu1₀ hx₁,
            canonRemActive, show (if yF₀ = 0 then (0 : ℝ) else realInvOf (realPt yF₀) qa) = y₀_c from rfl, hlam₀_c, ↓reduceIte]
        have hrem_tend := N8_1PassScale.canonRemActive_moving_of_pullback hrem_eq_0 hrem_eq_j
          (fun j => hpat_eq (φ j)) hpos_sub hd_tend hyFj_z heqY_opp_sub hy_tend ((hx_tend.sub hy_tend).const_mul s.opp.sign)
          hlam₀_c hpre_qa hpre_qa0 hqa_inv_tend
        have hZdet : ∀ j, InZSpan k u (activePSDet k s (csn (φ j)) (dj j) a) := fun j => by
          unfold activePSDet; simp only [htop, ↓reduceIte]
          obtain ⟨hb, hs⟩ := inZSpan_canonRemActive s (hZn (φ j)).1 (hZn (φ j)).2.1 _ _ _ _
          exact ⟨(hZn (φ j)).1, (hZn (φ j)).2.1, hb, hs⟩
        refine encodePS_tendsto_of_coords (inZSpan_activePS s hZ₀ a) (Eventually.of_forall hZdet)
          (Eventually.of_forall fun j => by simp [activePS, activePSDet, htop])
          (Eventually.of_forall fun j => by simp [activePS, activePSDet, htop, hpat_eq (φ j)])
          (Eventually.of_forall hrem_tend.1) (Eventually.of_forall hrem_tend.2.1)
          (Eventually.of_forall fun j => by simp [activePS, activePSDet, htop, hzY_eq (φ j)])
          (Eventually.of_forall fun j => by simp [activePS, activePSDet, htop, heqYL_eq (φ j)])
          (Eventually.of_forall fun j => by simp [activePS, activePSDet, htop, heqYR_eq (φ j)])
          (by simpa [activePS, activePSDet, htop] using hF_sub)
          (fun s' i => by simpa [activePS, activePSDet, htop] using hpos_sub s' i)
          (by simpa [activePS, activePSDet, htop] using hjoin_tend)
          (by simpa [activePS, activePSDet, htop] using hcn_tend)
          hrem_tend.2.2
          (by simpa [activePS, activePSDet, htop] using hyFj_tend)
      · -- Non-terminal active (`a.life ≠ ⊤`): chartCode converges by `tendsto_dilCode` + `tendsto_compCode`,
        -- and `activePSDet`'s word converges in `wordPat` & `position` by `dist_rightImg_le` + `FlowStopIdentLL`!
        have ha_nt := ha.2.2.2.2.2.2.2 htop
        have hzc_maps : ∀ w : N42_1ChartRead.K, N42_1StageChartCode.chartCode a a.life.toNNReal w ∈ closure half := fun w => by
          rw [N42_1StageChartCode.chartCode_eq ha.2.1 ha.2.2.1 a.life.toNNReal ha_nt.1 ha_nt.2.2.2.1]; exact ha_nt.2.1 w.2
        have hzip_tend : Tendsto (fun j => N42_1RecordOperations.compCode (dilCode (dj j : ℝ),
            N42_1RecordOperations.compCode (N42_1StageChartCode.chartCode a a.life.toNNReal, dilCode (dj j : ℝ)⁻¹))) atTop
            (𝓝 (N42_1StageChartCode.chartCode a a.life.toNNReal)) := by
          have hid : N42_1RecordOperations.compCode (dilCode 1,
              N42_1RecordOperations.compCode (N42_1StageChartCode.chartCode a a.life.toNNReal, dilCode 1⁻¹)) =
              N42_1StageChartCode.chartCode a a.life.toNNReal := by
            ext z
            have hd1 : ∀ w : Sph, dilation 1 w = w := fun w => by
              cases w using OnePoint.rec with | infty => rfl | coe u => show pt ((1 : ℂ) * u) = pt u; rw [one_mul]
            rw [N42_1RecordOperations.compCode_eq (compCode_maps hzc_maps (dilCode_maps _)) z,
                dilCode_apply one_pos, hd1, N42_1RecordOperations.compCode_eq (dilCode_maps _) z]
            congr 1; apply Subtype.ext; rw [inv_one, dilCode_apply one_pos, hd1]
          rw [← hid]
          have hinner := tendsto_compCode (F := fun _ => N42_1StageChartCode.chartCode a a.life.toNNReal)
            tendsto_const_nhds (tendsto_dilCode one_pos (hd_tend.inv₀ one_ne_zero))
            (dilCode_maps _) (fun _ => dilCode_maps _)
          exact tendsto_compCode (tendsto_dilCode one_pos hd_tend) hinner
            (compCode_maps hzc_maps (dilCode_maps _))
            (fun j => compCode_maps hzc_maps (dilCode_maps _))
        have hcomp_tend := tendsto_compCode hF_sub hzip_tend hzc_maps (fun j =>
          compCode_maps (dilCode_maps _) (compCode_maps hzc_maps (dilCode_maps _)))
        -- Exact convergence of `activePSDet`'s reworded word `(wL_j, wR_j)` to `a.reword cs₀.2.1 a.life.toNNReal`:
        -- `wL_j i = -d_j * rightImg (-a.W) (-d_j⁻¹ * xL_j i) t - d_j * a.W t`,
        -- while `a.reword` has `-rightImg (-a.W) (-xL_0 i) t - a.W t`!
        have hreg_a : ∀ r : ℝ≥0, StageLaw.reg a.W r = a.W r := fun r => congrFun (StageLaw.reg_eq ha.2.1) r
        have hrew_pos : ∀ s' idx, Tendsto (fun j => position (activePSDet k s (csn (φ j)) (dj j) a).2.1 s' idx) atTop
            (𝓝 (position (activePS k s cs₀ a).2.1 s' idx)) := by
          intro s' idx
          have hlen_s' : ∀ j, ((csn (φ j)).2.1.atSide s').length = (cs₀.2.1.atSide s').length := fun j => by
            have := congrArg List.length (hmov.2.2.1 (φ j) s'); simpa using this
          by_cases hidx : idx < (cs₀.2.1.atSide s').length
          · cases s' with
            | left =>
              have h0 : position (activePS k s cs₀ a).2.1 .left idx =
                  -MartChar.RealFlow.rightImg (fun r => -a.toDrive.realDriver r) (-cs₀.2.1.xL ⟨idx, hidx⟩) a.life.toNNReal - a.W a.life.toNNReal := by
                simp only [activePS, htop, ↓reduceIte, position, Word.atSide, Stage.reword, Drive.reword,
                  List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hidx), Option.getD_some,
                  List.getElem_ofFn, ha_nt.2.2.2.2.2.2.2.1 ⟨idx, hidx⟩]
              have hj_eq : ∀ j, position (activePSDet k s (csn (φ j)) (dj j) a).2.1 .left idx =
                  -(dj j : ℝ) * MartChar.RealFlow.rightImg (fun v : ℝ => -a.W v.toNNReal)
                    (-(dj j : ℝ)⁻¹ * position (csn (φ j)).2.1 .left idx) a.life.toNNReal - (dj j : ℝ) * a.W a.life.toNNReal := fun j => by
                have hij : idx < (csn (φ j)).2.1.left.length := (hlen_s' j).symm ▸ hidx
                have hxL_eq : (csn (φ j)).2.1.xL ⟨idx, hij⟩ = position (csn (φ j)).2.1 .left idx := by
                  simp [Word.xL, position, Word.atSide, List.get_eq_getElem, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hij]
                simp only [activePSDet, htop, ↓reduceIte, position, Word.atSide, List.getD_eq_getElem?_getD,
                  List.getElem?_eq_getElem (by simpa using hij), Option.getD_some, List.getElem_ofFn, hreg_a, hxL_eq]
              rw [h0]; simp only [hj_eq]
              have hx_tend : Tendsto (fun j => -(dj j : ℝ)⁻¹ * position (csn (φ j)).2.1 .left idx) atTop (𝓝 (-cs₀.2.1.xL ⟨idx, hidx⟩)) := by
                have hx0 : cs₀.2.1.xL ⟨idx, hidx⟩ = position cs₀.2.1 .left idx := by
                  simp [Word.xL, position, Word.atSide, List.get_eq_getElem, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]
                rw [hx0]; simpa using (hd_tend.inv₀ one_ne_zero).neg.mul (hpos_sub .left idx)
              have hr_tend : Tendsto (fun j => MartChar.RealFlow.rightImg (fun v : ℝ => -a.W v.toNNReal)
                  (-(dj j : ℝ)⁻¹ * position (csn (φ j)).2.1 .left idx) a.life.toNNReal) atTop
                  (𝓝 (MartChar.RealFlow.rightImg (fun v : ℝ => -a.W v.toNNReal) (-cs₀.2.1.xL ⟨idx, hidx⟩) a.life.toNNReal)) := by
                rw [Metric.tendsto_atTop]; intro ε' hε'
                obtain ⟨J₀, hJ₀⟩ := Metric.tendsto_atTop.1 hx_tend ε' hε'
                refine ⟨J₀, fun j hj => ?_⟩
                exact (dist_rightImg_le (ha.2.1.comp continuous_real_toNNReal).neg (by simp [ha.2.2.1])
                  (by positivity) _ _).trans_lt (hJ₀ j hj)
              simpa [Drive.realDriver] using (hd_tend.neg.mul hr_tend).sub (hd_tend.mul_const (a.W a.life.toNNReal))
            | right =>
              have h0 : position (activePS k s cs₀ a).2.1 .right idx =
                  MartChar.RealFlow.rightImg a.toDrive.realDriver (cs₀.2.1.xR ⟨idx, hidx⟩) a.life.toNNReal - a.W a.life.toNNReal := by
                simp only [activePS, htop, ↓reduceIte, position, Word.atSide, Stage.reword, Drive.reword,
                  List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hidx), Option.getD_some,
                  List.getElem_ofFn, ha_nt.2.2.2.2.2.2.2.2 ⟨idx, hidx⟩]
              have hj_eq : ∀ j, position (activePSDet k s (csn (φ j)) (dj j) a).2.1 .right idx =
                  (dj j : ℝ) * MartChar.RealFlow.rightImg (fun v : ℝ => a.W v.toNNReal)
                    ((dj j : ℝ)⁻¹ * position (csn (φ j)).2.1 .right idx) a.life.toNNReal - (dj j : ℝ) * a.W a.life.toNNReal := fun j => by
                have hij : idx < (csn (φ j)).2.1.right.length := (hlen_s' j).symm ▸ hidx
                have hxR_eq : (csn (φ j)).2.1.xR ⟨idx, hij⟩ = position (csn (φ j)).2.1 .right idx := by
                  simp [Word.xR, position, Word.atSide, List.get_eq_getElem, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hij]
                simp only [activePSDet, htop, ↓reduceIte, position, Word.atSide, List.getD_eq_getElem?_getD,
                  List.getElem?_eq_getElem (by simpa using hij), Option.getD_some, List.getElem_ofFn, hreg_a, hxR_eq]
              rw [h0]; simp only [hj_eq]
              have hx_tend : Tendsto (fun j => (dj j : ℝ)⁻¹ * position (csn (φ j)).2.1 .right idx) atTop (𝓝 (cs₀.2.1.xR ⟨idx, hidx⟩)) := by
                have hx0 : cs₀.2.1.xR ⟨idx, hidx⟩ = position cs₀.2.1 .right idx := by
                  simp [Word.xR, position, Word.atSide, List.get_eq_getElem, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]
                rw [hx0]; simpa using (hd_tend.inv₀ one_ne_zero).mul (hpos_sub .right idx)
              have hr_tend : Tendsto (fun j => MartChar.RealFlow.rightImg (fun v : ℝ => a.W v.toNNReal)
                  ((dj j : ℝ)⁻¹ * position (csn (φ j)).2.1 .right idx) a.life.toNNReal) atTop
                  (𝓝 (MartChar.RealFlow.rightImg (fun v : ℝ => a.W v.toNNReal) (cs₀.2.1.xR ⟨idx, hidx⟩) a.life.toNNReal)) := by
                rw [Metric.tendsto_atTop]; intro ε' hε'
                obtain ⟨J₀, hJ₀⟩ := Metric.tendsto_atTop.1 hx_tend ε' hε'
                refine ⟨J₀, fun j hj => ?_⟩
                exact (dist_rightImg_le (ha.2.1.comp continuous_real_toNNReal) (by simp [ha.2.2.1])
                  (by positivity) _ _).trans_lt (hJ₀ j hj)
              simpa [Drive.realDriver] using (hd_tend.mul hr_tend).sub (hd_tend.mul_const (a.W a.life.toNNReal))
          · have h0 : position (activePS k s cs₀ a).2.1 s' idx = 0 := by
              unfold position activePS; simp only [htop, ↓reduceIte]
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none]
              cases s' <;> simpa [Stage.reword, Drive.reword, Word.atSide] using not_lt.1 hidx
            have hj_eq : ∀ j, position (activePSDet k s (csn (φ j)) (dj j) a).2.1 s' idx = 0 := fun j => by
              unfold position activePSDet; simp only [htop, ↓reduceIte]
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none]
              cases s' <;> simpa [Word.atSide, hlen_s' j] using not_lt.1 hidx
            simp only [h0, hj_eq]; exact tendsto_const_nhds
        -- Zero-mark pattern match eventually (`wordPat` match):
        -- Any nonzero mark of `activePS cs₀ a` stays nonzero eventually by `hrew_pos`;
        -- any zero mark of `activePS cs₀ a` is EITHER initially `0` (hence `0` in `csn (φ j)` → stays `0`),
        -- OR swallowed at `a.path.finish` (so `hd_exact` gives `(dj j)⁻¹ * pos_n = pos_0`, hence IDENTICAL `rightImg` → stays `0`!),
        -- OR strictly swallowed before `a.life` (so `rightImg` is constant on a neighborhood by `FlowStopIdentLL` → stays `0`!)!
        have hrew_pat : ∀ᶠ j in atTop, wordPat (activePSDet k s (csn (φ j)) (dj j) a).2.1 = wordPat (activePS k s cs₀ a).2.1 := by
          have hwt_eq : ∀ j d, ((activePSDet k s (csn (φ j)) (dj j) a).2.1.atSide d).map Prod.snd =
              ((activePS k s cs₀ a).2.1.atSide d).map Prod.snd := fun j d => by
            have hp := hpat_eq (φ j)
            have hw : ((csn (φ j)).2.1.atSide d).map Prod.snd = (cs₀.2.1.atSide d).map Prod.snd := by
              cases d; exact congrArg Prod.fst hp; exact congrArg (fun p => p.2.1) hp
            cases d <;> simpa [activePS, activePSDet, htop, Stage.reword, Drive.reword, Word.atSide,
              Word.ρL, Word.ρR, List.map_ofFn, Function.comp_def] using hw
          have hz_ev : ∀ d : Side, ∀ᶠ j in atTop,
              ((activePSDet k s (csn (φ j)) (dj j) a).2.1.atSide d).map (fun m => decide (m.1 = 0)) =
              ((activePS k s cs₀ a).2.1.atSide d).map (fun m => decide (m.1 = 0)) := fun d => by
            have hlen_d : ∀ j, ((activePSDet k s (csn (φ j)) (dj j) a).2.1.atSide d).length =
                ((activePS k s cs₀ a).2.1.atSide d).length := fun j => by
              have := congrArg List.length (hwt_eq j d); simpa using this
            have hlen0 : ((activePS k s cs₀ a).2.1.atSide d).length = (cs₀.2.1.atSide d).length := by
              cases d <;> simp [activePS, htop, Stage.reword, Drive.reword, Word.atSide]
            have hper : ∀ i : Fin (cs₀.2.1.atSide d).length, ∀ᶠ j in atTop,
                position (activePSDet k s (csn (φ j)) (dj j) a).2.1 d i.1 = 0 ↔
                position (activePS k s cs₀ a).2.1 d i.1 = 0 := fun i => by
              by_cases h0 : position (activePS k s cs₀ a).2.1 d i.1 = 0
              · -- Swallowed in `a`!
                by_cases hinit0 : position cs₀.2.1 d i.1 = 0
                · -- Initially `0` in `cs₀.2.1`, hence `0` in `(csn (φ j)).2.1` → `0` in `activePSDet`!
                  refine Eventually.of_forall fun j => ⟨fun _ => h0, fun _ => ?_⟩
                  have hinit_j : position (csn (φ j)).2.1 d i.1 = 0 := (hmov.2.2.2.1 (φ j) d i.1).1 hinit0
                  have hij : i.1 < ((csn (φ j)).2.1.atSide d).length := by
                    have := congrArg List.length (hmov.2.2.1 (φ j) d); simpa using this.symm ▸ i.2
                  cases d
                  · have hxL : (csn (φ j)).2.1.xL ⟨i.1, hij⟩ = 0 := by
                      simpa [Word.xL, position, Word.atSide, List.get_eq_getElem, List.getD_eq_getElem?_getD,
                        List.getElem?_eq_getElem hij] using hinit_j
                    simp only [activePSDet, htop, ↓reduceIte, position, Word.atSide, List.getD_eq_getElem?_getD,
                      List.getElem?_eq_getElem (by simpa using hij), Option.getD_some, List.getElem_ofFn, hxL, mul_zero, hreg_a]
                    rw [MartChar.RealFlow.rightImg_zero (ha.2.1.comp continuous_real_toNNReal).neg (by simp [ha.2.2.1]) (by positivity)]
                    simp; ring
                  · have hxR : (csn (φ j)).2.1.xR ⟨i.1, hij⟩ = 0 := by
                      simpa [Word.xR, position, Word.atSide, List.get_eq_getElem, List.getD_eq_getElem?_getD,
                        List.getElem?_eq_getElem hij] using hinit_j
                    simp only [activePSDet, htop, ↓reduceIte, position, Word.atSide, List.getD_eq_getElem?_getD,
                      List.getElem?_eq_getElem (by simpa using hij), Option.getD_some, List.getElem_ofFn, hxR, mul_zero, hreg_a]
                    rw [MartChar.RealFlow.rightImg_zero (ha.2.1.comp continuous_real_toNNReal) (by simp [ha.2.2.1]) (by positivity)]
                    simp
                · -- Nonzero initial mark swallowed by `a`: either hit at `a.path.finish` (exact scaling `hd_exact`!)
                  -- or swallowed strictly before `a.life` (`rightImg` strictly monotone vs swallowed threshold)!
                  by_cases hhit : a.path.finish = realPt (position cs₀.2.1 d i.1)
                  · refine Eventually.of_forall fun j => ⟨fun _ => h0, fun _ => ?_⟩
                    have hscaled : (dj j : ℝ)⁻¹ * position (csn (φ j)).2.1 d i.1 = position cs₀.2.1 d i.1 := by
                      rw [hd_exact j d i.1 hinit0 hhit, inv_mul_cancel_left₀ (NNReal.coe_ne_zero.2 (hd_pos j).ne')]
                    have hij : i.1 < ((csn (φ j)).2.1.atSide d).length := by
                      have := congrArg List.length (hmov.2.2.1 (φ j) d); simpa using this.symm ▸ i.2
                    cases d
                    · have hxL_j : (csn (φ j)).2.1.xL ⟨i.1, hij⟩ = position (csn (φ j)).2.1 .left i.1 := by
                        simp [Word.xL, position, Word.atSide, List.get_eq_getElem, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hij]
                      have hxL_0 : cs₀.2.1.xL i = position cs₀.2.1 .left i.1 := by
                        simp [Word.xL, position, Word.atSide, List.get_eq_getElem, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.2]
                      have hr0 : -MartChar.RealFlow.rightImg (fun v : ℝ => -a.W v.toNNReal) (-cs₀.2.1.xL i) a.life.toNNReal - a.W a.life.toNNReal = 0 := by
                        simpa [activePS, htop, position, Word.atSide, Stage.reword, Drive.reword,
                          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using i.2),
                          ha_nt.2.2.2.2.2.2.2.1 i, Drive.realDriver] using h0
                      simp only [activePSDet, htop, ↓reduceIte, position, Word.atSide, List.getD_eq_getElem?_getD,
                        List.getElem?_eq_getElem (by simpa using hij), Option.getD_some, List.getElem_ofFn, hxL_j, hreg_a,
                        show -(dj j : ℝ)⁻¹ * position (csn (φ j)).2.1 .left i.1 = -cs₀.2.1.xL i by rw [hxL_0, ← hscaled]; ring]
                      have : -(dj j : ℝ) * MartChar.RealFlow.rightImg (fun v : ℝ => -a.W v.toNNReal) (-cs₀.2.1.xL i) a.life.toNNReal -
                          (dj j : ℝ) * a.W a.life.toNNReal =
                          (dj j : ℝ) * (-MartChar.RealFlow.rightImg (fun v : ℝ => -a.W v.toNNReal) (-cs₀.2.1.xL i) a.life.toNNReal - a.W a.life.toNNReal) := by ring
                      rw [this, hr0, mul_zero]
                    · have hxR_j : (csn (φ j)).2.1.xR ⟨i.1, hij⟩ = position (csn (φ j)).2.1 .right i.1 := by
                        simp [Word.xR, position, Word.atSide, List.get_eq_getElem, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hij]
                      have hxR_0 : cs₀.2.1.xR i = position cs₀.2.1 .right i.1 := by
                        simp [Word.xR, position, Word.atSide, List.get_eq_getElem, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.2]
                      have hr0 : MartChar.RealFlow.rightImg (fun v : ℝ => a.W v.toNNReal) (cs₀.2.1.xR i) a.life.toNNReal - a.W a.life.toNNReal = 0 := by
                        simpa [activePS, htop, position, Word.atSide, Stage.reword, Drive.reword,
                          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using i.2),
                          ha_nt.2.2.2.2.2.2.2.2 i, Drive.realDriver] using h0
                      simp only [activePSDet, htop, ↓reduceIte, position, Word.atSide, List.getD_eq_getElem?_getD,
                        List.getElem?_eq_getElem (by simpa using hij), Option.getD_some, List.getElem_ofFn, hxR_j, hreg_a,
                        show (dj j : ℝ)⁻¹ * position (csn (φ j)).2.1 .right i.1 = cs₀.2.1.xR i by rw [hxR_0, ← hscaled]]
                      have : (dj j : ℝ) * MartChar.RealFlow.rightImg (fun v : ℝ => a.W v.toNNReal) (cs₀.2.1.xR i) a.life.toNNReal -
                          (dj j : ℝ) * a.W a.life.toNNReal =
                          (dj j : ℝ) * (MartChar.RealFlow.rightImg (fun v : ℝ => a.W v.toNNReal) (cs₀.2.1.xR i) a.life.toNNReal - a.W a.life.toNNReal) := by ring
                      rw [this, hr0, mul_zero]
                  · -- Swallowed strictly before `a.life` (`a.path.finish ≠ realPt (position cs₀.2.1 d i.1)`):
                    -- by `FlowStopIdentLL.rightImg_eq_iff_of_zero_collision`, `x₀` is strictly inside the swallowed hull!
                    obtain ⟨δ_s, hδ_s, hsw⟩ := N8_1PassScale.swallowed_nbhd_of_ne_finish hk hgood0.1.1 ha.1 ha.2.1 ha.2.2.1
                      ha.2.2.2.1 htop ha.2.2.2.2.2.1 ha_nt.2.2.2.2.2.1 ha_nt.2.2.2.2.2.2.1
                      ha_nt.2.2.2.2.2.2.2.1 ha_nt.2.2.2.2.2.2.2.2 hinit0 h0 hhit
                    have hx_t : Tendsto (fun j => (dj j : ℝ)⁻¹ * position (csn (φ j)).2.1 d i.1) atTop (𝓝 (position cs₀.2.1 d i.1)) := by
                      simpa using (hd_tend.inv₀ one_ne_zero).mul (hpos_sub d i.1)
                    filter_upwards [Metric.tendsto_atTop.1 hx_t δ_s hδ_s |> fun ⟨J₀, hJ₀⟩ => eventually_atTop.2 ⟨J₀, hJ₀⟩] with j hj
                    refine ⟨fun _ => h0, fun _ => ?_⟩
                    have hsw_j := hsw _ hj
                    have hij : i.1 < ((csn (φ j)).2.1.atSide d).length := by
                      have := congrArg List.length (hmov.2.2.1 (φ j) d); simpa using this.symm ▸ i.2
                    cases d
                    · have hxL_j : (csn (φ j)).2.1.xL ⟨i.1, hij⟩ = position (csn (φ j)).2.1 .left i.1 := by
                        simp [Word.xL, position, Word.atSide, List.get_eq_getElem, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hij]
                      simp only [activePSDet, htop, ↓reduceIte, position, Word.atSide, List.getD_eq_getElem?_getD,
                        List.getElem?_eq_getElem (by simpa using hij), Option.getD_some, List.getElem_ofFn, hxL_j, hreg_a]
                      have : -(dj j : ℝ) * MartChar.RealFlow.rightImg (fun v : ℝ => -a.W v.toNNReal)
                          (-(dj j : ℝ)⁻¹ * position (csn (φ j)).2.1 .left i.1) a.life.toNNReal - (dj j : ℝ) * a.W a.life.toNNReal =
                          (dj j : ℝ) * (-MartChar.RealFlow.rightImg (fun v : ℝ => -a.W v.toNNReal)
                          (-((dj j : ℝ)⁻¹ * position (csn (φ j)).2.1 .left i.1)) a.life.toNNReal - a.W a.life.toNNReal) := by ring
                      rw [this, hsw_j, mul_zero]
                    · have hxR_j : (csn (φ j)).2.1.xR ⟨i.1, hij⟩ = position (csn (φ j)).2.1 .right i.1 := by
                        simp [Word.xR, position, Word.atSide, List.get_eq_getElem, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hij]
                      simp only [activePSDet, htop, ↓reduceIte, position, Word.atSide, List.getD_eq_getElem?_getD,
                        List.getElem?_eq_getElem (by simpa using hij), Option.getD_some, List.getElem_ofFn, hxR_j, hreg_a]
                      have : (dj j : ℝ) * MartChar.RealFlow.rightImg (fun v : ℝ => a.W v.toNNReal)
                          ((dj j : ℝ)⁻¹ * position (csn (φ j)).2.1 .right i.1) a.life.toNNReal - (dj j : ℝ) * a.W a.life.toNNReal =
                          (dj j : ℝ) * (MartChar.RealFlow.rightImg (fun v : ℝ => a.W v.toNNReal)
                          ((dj j : ℝ)⁻¹ * position (csn (φ j)).2.1 .right i.1) a.life.toNNReal - a.W a.life.toNNReal) := by ring
                      rw [this, hsw_j, mul_zero]
              · -- Nonzero in `a`: stays nonzero eventually by `hrew_pos`!
                filter_upwards [(hrew_pos d i.1).eventually_ne h0] with j hj
                simp [h0, hj]
            filter_upwards [(Filter.eventually_all_finset Finset.univ).2 fun i _ => hper i] with j hj
            refine List.ext_getElem (by simp [hlen_d j]) fun idx hi1 hi2 => ?_
            have hi0 : idx < (cs₀.2.1.atSide d).length := by simpa [hlen0] using hi2
            have hi_det : idx < ((activePSDet k s (csn (φ j)) (dj j) a).2.1.atSide d).length := by simpa using hi1
            have hi_act : idx < ((activePS k s cs₀ a).2.1.atSide d).length := by simpa using hi2
            simp only [List.getElem_map]
            have hiff := hj ⟨idx, hi0⟩ (Finset.mem_univ _)
            simpa [position, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_det,
              List.getElem?_eq_getElem hi_act] using decide_eq_decide.2 hiff
          filter_upwards [hz_ev .left, hz_ev .right] with j hzL hzR
          exact Prod.ext (hwt_eq j .left) (Prod.ext (hwt_eq j .right) (Prod.ext hzL hzR))
        have hZdet : ∀ j, InZSpan k u (activePSDet k s (csn (φ j)) (dj j) a) := fun j => by
          unfold activePSDet; simp only [htop, ↓reduceIte]
          refine ⟨fun m hm => ?_, fun m hm => ?_, (hZn (φ j)).2.2.1, (hZn (φ j)).2.2.2⟩
          · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hm; exact (hZn (φ j)).1 _ (List.get_mem _ i)
          · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hm; exact (hZn (φ j)).2.1 _ (List.get_mem _ i)
        -- Convergence of tracked `yF'` and coincidence bits `zY'`, `eqYL'`, `eqYR'` on non-terminal active step!
        have ht_pos_a : 0 < a.life.toNNReal := ENNReal.toNNReal_pos ha.2.2.2.1.ne' htop
        have hzc_realInv : ∀ {y : ℝ}, y ∈ s.opp.ray →
            let x : ℝ := match s.opp with
              | .right => MartChar.RealFlow.rightImg a.toDrive.realDriver y a.life.toNNReal - a.W a.life.toNNReal
              | .left => -MartChar.RealFlow.rightImg (fun r => -a.toDrive.realDriver r) (-y) a.life.toNNReal - a.W a.life.toNNReal
            x ∈ s.opp.ray ∧ realInvOf (realPt y) (N42_1StageChartCode.chartCode a a.life.toNNReal) = x := fun {y} hy => by
          obtain ⟨hx_r, hx_eq, huniq⟩ := zipChart_unique_preimage_opp ha.1 ha.2.1 ha.2.2.1 ha.2.2.2.2.2.1
            ht_pos_a (ENNReal.coe_toNNReal htop).le htop (ENNReal.coe_toNNReal htop)
            ha_nt.1 ha_nt.2.2.2.1 ha_nt.2.2.1 ha_nt.2.2.2.2.1 hy
          refine ⟨hx_r, realInvOf_eq (fun z hz => ?_) ?_⟩
          · rw [N42_1StageChartCode.chartCode_eq ha.2.1 ha.2.2.1 a.life.toNNReal ha_nt.1 ha_nt.2.2.2.1] at hz; exact huniq z hz
          · rw [N42_1StageChartCode.chartCode_eq ha.2.1 ha.2.2.1 a.life.toNNReal ha_nt.1 ha_nt.2.2.2.1]; exact hx_eq
        have hzc_dil_realInv : ∀ j {y : ℝ}, y ∈ s.opp.ray →
            realInvOf (realPt y) (N42_1RecordOperations.compCode (dilCode (dj j : ℝ),
              N42_1RecordOperations.compCode (N42_1StageChartCode.chartCode a a.life.toNNReal, dilCode (dj j : ℝ)⁻¹))) =
            (dj j : ℝ) * realInvOf (realPt ((dj j : ℝ)⁻¹ * y)) (N42_1StageChartCode.chartCode a a.life.toNNReal) := fun j {y} hy => by
          have hd_p : (0 : ℝ) < dj j := NNReal.coe_pos.2 (hd_pos j)
          have hdy : (dj j : ℝ)⁻¹ * y ∈ s.opp.ray := by
            cases s <;> simp [Side.opp, Side.ray] at hy ⊢
            · exact mul_pos (inv_pos.2 hd_p) hy
            · exact mul_neg_of_pos_of_neg (inv_pos.2 hd_p) hy
          obtain ⟨-, hx_eq, huniq⟩ := zipChart_unique_preimage_opp ha.1 ha.2.1 ha.2.2.1 ha.2.2.2.2.2.1
            ht_pos_a (ENNReal.coe_toNNReal htop).le htop (ENNReal.coe_toNNReal htop)
            ha_nt.1 ha_nt.2.2.2.1 ha_nt.2.2.1 ha_nt.2.2.2.2.1 hdy
          set x := match s.opp with
            | .right => MartChar.RealFlow.rightImg a.toDrive.realDriver ((dj j : ℝ)⁻¹ * y) a.life.toNNReal - a.W a.life.toNNReal
            | .left => -MartChar.RealFlow.rightImg (fun r => -a.toDrive.realDriver r) (-((dj j : ℝ)⁻¹ * y)) a.life.toNNReal - a.W a.life.toNNReal
          have hinv_a : realInvOf (realPt ((dj j : ℝ)⁻¹ * y)) (N42_1StageChartCode.chartCode a a.life.toNNReal) = x :=
            realInvOf_eq (fun z hz => by rw [N42_1StageChartCode.chartCode_eq ha.2.1 ha.2.2.1 a.life.toNNReal ha_nt.1 ha_nt.2.2.2.1] at hz; exact huniq z hz)
              (by rw [N42_1StageChartCode.chartCode_eq ha.2.1 ha.2.2.1 a.life.toNNReal ha_nt.1 ha_nt.2.2.2.1]; exact hx_eq)
          rw [hinv_a]
          have hinv_d : ∀ w : Sph, dilation (dj j : ℝ)⁻¹ (dilation (dj j : ℝ) w) = w := fun w => by
            cases w using OnePoint.rec with | infty => rfl | coe u =>
              show pt (((dj j : ℝ)⁻¹ : ℂ) * (((dj j : ℝ) : ℂ) * u)) = pt u
              rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hd_p.ne', Complex.ofReal_one, one_mul]
          refine realInvOf_eq (fun z hz => ?_) ?_
          · rw [N42_1RecordOperations.compCode_eq (compCode_maps hzc_maps (dilCode_maps _)) z,
                dilCode_apply hd_p, N42_1RecordOperations.compCode_eq (dilCode_maps _) z,
                N42_1StageChartCode.chartCode_eq ha.2.1 ha.2.2.1 a.life.toNNReal ha_nt.1 ha_nt.2.2.2.1] at hz
            have hz1 := congrArg (dilation (dj j : ℝ)⁻¹) hz; rw [hinv_d] at hz1
            have hz2 := congrArg Subtype.val (huniq _ hz1)
            rw [dilCode_apply (inv_pos.2 hd_p) z] at hz2
            have hinv_d2 : ∀ w : Sph, dilation (dj j : ℝ) (dilation (dj j : ℝ)⁻¹ w) = w := fun w => by
              cases w using OnePoint.rec with | infty => rfl | coe u =>
                show pt (((dj j : ℝ) : ℂ) * (((dj j : ℝ)⁻¹ : ℂ) * u)) = pt u
                rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hd_p.ne', Complex.ofReal_one, one_mul]
            exact Subtype.ext (by simpa [hinv_d2] using congrArg (dilation (dj j : ℝ)) hz2)
          · rw [N42_1RecordOperations.compCode_eq (compCode_maps hzc_maps (dilCode_maps _)),
                dilCode_apply hd_p, N42_1RecordOperations.compCode_eq (dilCode_maps _),
                N42_1StageChartCode.chartCode_eq ha.2.1 ha.2.2.1 a.life.toNNReal ha_nt.1 ha_nt.2.2.2.1]
            have h1 : dilCode (dj j : ℝ)⁻¹ ⟨realPt ((dj j : ℝ) * x), N4_5J.realPt_mem_closure _⟩ = realPt x := by
              rw [dilCode_apply (inv_pos.2 hd_p)]; show pt (((dj j : ℝ)⁻¹ : ℂ) * (((dj j : ℝ) * x : ℝ) : ℂ)) = pt (x : ℂ)
              rw [← Complex.ofReal_mul, ← mul_assoc, inv_mul_cancel₀ hd_p.ne', one_mul]
            rw [h1, hx_eq]
            show pt (((dj j : ℝ) : ℂ) * (((dj j : ℝ)⁻¹ * y : ℝ) : ℂ)) = pt (y : ℂ)
            rw [← Complex.ofReal_mul, ← mul_assoc, mul_inv_cancel₀ hd_p.ne', one_mul]
        have hyF'_tend : Tendsto (fun j => (activePSDet k s (csn (φ j)) (dj j) a).2.2.2.2.2.2) atTop
            (𝓝 (activePS k s cs₀ a).2.2.2.2.2.2) := by
          by_cases hy0 : cs₀.2.2.2.2.2.2 = 0
          · have hyn0 : ∀ j, (csn (φ j)).2.2.2.2.2.2 = 0 := fun j => (decide_eq_decide.1 (hzY_eq (φ j))).2 hy0
            simpa only [activePS, activePSDet, htop, hy0, hyn0, ↓reduceIte, position] using hrew_pos s.opp 0
          · have hyn_ne : ∀ j, (csn (φ j)).2.2.2.2.2.2 ≠ 0 := fun j h => hy0 ((decide_eq_decide.1 (hzY_eq (φ j))).1 h)
            have hy0_ray : cs₀.2.2.2.2.2.2 ∈ s.opp.ray := hgood0.2.2.2.2.2.1.1.resolve_left hy0
            have hyn_ray : ∀ j, (csn (φ j)).2.2.2.2.2.2 ∈ s.opp.ray := fun j =>
              (hgoodn (φ j)).2.2.2.2.2.1.1.resolve_left (hyn_ne j)
            simp only [activePS, activePSDet, htop, hy0, hyn_ne, ↓reduceIte]
            have heqj : ∀ j, realInvOf (realPt (csn (φ j)).2.2.2.2.2.2)
                (N42_1RecordOperations.compCode (dilCode (dj j : ℝ),
                  N42_1RecordOperations.compCode (N42_1StageChartCode.chartCode a a.life.toNNReal, dilCode (dj j : ℝ)⁻¹))) =
                (dj j : ℝ) * match s.opp with
                  | .right => MartChar.RealFlow.rightImg a.toDrive.realDriver ((dj j : ℝ)⁻¹ * (csn (φ j)).2.2.2.2.2.2) a.life.toNNReal - a.W a.life.toNNReal
                  | .left => -MartChar.RealFlow.rightImg (fun r => -a.toDrive.realDriver r) (-((dj j : ℝ)⁻¹ * (csn (φ j)).2.2.2.2.2.2)) a.life.toNNReal - a.W a.life.toNNReal := fun j => by
              rw [hzc_dil_realInv j (hyn_ray j)]
              have hdy : (dj j : ℝ)⁻¹ * (csn (φ j)).2.2.2.2.2.2 ∈ s.opp.ray := by
                cases s <;> simp [Side.opp, Side.ray] at hyn_ray ⊢
                · exact mul_pos (inv_pos.2 (NNReal.coe_pos.2 (hd_pos j))) (hyn_ray j)
                · exact mul_neg_of_pos_of_neg (inv_pos.2 (NNReal.coe_pos.2 (hd_pos j))) (hyn_ray j)
              rw [(hzc_realInv hdy).2]
            rw [(hzc_realInv hy0_ray).2]; simp only [heqj]
            have hdy_tend : Tendsto (fun j => (dj j : ℝ)⁻¹ * (csn (φ j)).2.2.2.2.2.2) atTop (𝓝 cs₀.2.2.2.2.2.2) := by
              simpa using (hd_tend.inv₀ one_ne_zero).mul (hyF_tend.comp hφ_tend)
            cases s with
            | left =>
              have hrt : Tendsto (fun j => MartChar.RealFlow.rightImg a.toDrive.realDriver ((dj j : ℝ)⁻¹ * (csn (φ j)).2.2.2.2.2.2) a.life.toNNReal) atTop
                  (𝓝 (MartChar.RealFlow.rightImg a.toDrive.realDriver cs₀.2.2.2.2.2.2 a.life.toNNReal)) := by
                rw [Metric.tendsto_atTop]; intro ε' hε'
                obtain ⟨J₀, hJ₀⟩ := Metric.tendsto_atTop.1 hdy_tend ε' hε'
                exact ⟨J₀, fun j hj => (dist_rightImg_le (ha.2.1.comp continuous_real_toNNReal) (by simp [ha.2.2.1])
                  (by positivity) _ _).trans_lt (hJ₀ j hj)⟩
              simpa [Side.opp] using hd_tend.mul (hrt.sub tendsto_const_nhds)
            | right =>
              have hrt : Tendsto (fun j => MartChar.RealFlow.rightImg (fun r => -a.toDrive.realDriver r) (-((dj j : ℝ)⁻¹ * (csn (φ j)).2.2.2.2.2.2)) a.life.toNNReal) atTop
                  (𝓝 (MartChar.RealFlow.rightImg (fun r => -a.toDrive.realDriver r) (-cs₀.2.2.2.2.2.2) a.life.toNNReal)) := by
                rw [Metric.tendsto_atTop]; intro ε' hε'
                obtain ⟨J₀, hJ₀⟩ := Metric.tendsto_atTop.1 hdy_tend.neg ε' hε'
                exact ⟨J₀, fun j hj => (dist_rightImg_le (ha.2.1.comp continuous_real_toNNReal).neg (by simp [ha.2.2.1])
                  (by positivity) _ _).trans_lt (hJ₀ j hj)⟩
              simpa [Side.opp] using hd_tend.mul (hrt.neg.sub tendsto_const_nhds)
        have hzY_new : ∀ᶠ j in atTop,
            decide ((activePSDet k s (csn (φ j)) (dj j) a).2.2.2.2.2.2 = 0) =
            decide ((activePS k s cs₀ a).2.2.2.2.2.2 = 0) := by
          by_cases hy0 : cs₀.2.2.2.2.2.2 = 0
          · have hyn0 : ∀ j, (csn (φ j)).2.2.2.2.2.2 = 0 := fun j => (decide_eq_decide.1 (hzY_eq (φ j))).2 hy0
            filter_upwards [hrew_pat] with j hp
            have hzs : ((activePSDet k s (csn (φ j)) (dj j) a).2.1.atSide s.opp).map (fun m => decide (m.1 = 0)) =
                ((activePS k s cs₀ a).2.1.atSide s.opp).map (fun m => decide (m.1 = 0)) := by
              cases s; exact congrArg (fun q => q.2.2.2) hp; exact congrArg (fun q => q.2.2.1) hp
            have h0 := congrArg (fun l => l[0]?) hzs
            simp only [activePS, activePSDet, htop, hy0, hyn0, ↓reduceIte]
            by_cases hlen0 : 0 < ((activePS k s cs₀ a).2.1.atSide s.opp).length
            · have hlenj : 0 < ((activePSDet k s (csn (φ j)) (dj j) a).2.1.atSide s.opp).length := by
                have := congrArg List.length hzs; simpa using this.symm ▸ hlen0
              simp only [List.getElem?_map, List.getElem?_eq_getElem hlenj, List.getElem?_eq_getElem hlen0] at h0
              simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlenj, List.getElem?_eq_getElem hlen0] using Option.some.inj h0
            · have hlenj : ¬ 0 < ((activePSDet k s (csn (φ j)) (dj j) a).2.1.atSide s.opp).length := by
                have := congrArg List.length hzs; simpa using this.symm ▸ hlen0
              simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.1 hlen0), List.getElem?_eq_none (not_lt.1 hlenj)]
          · have hy0_ray : cs₀.2.2.2.2.2.2 ∈ s.opp.ray := hgood0.2.2.2.2.2.1.1.resolve_left hy0
            have hy'_ne : (activePS k s cs₀ a).2.2.2.2.2.2 ≠ 0 := by
              simp only [activePS, htop, hy0, ↓reduceIte, (hzc_realInv hy0_ray).2]
              have hr := (hzc_realInv hy0_ray).1
              intro h0; rw [h0] at hr; simp [Side.ray] at hr
            filter_upwards [hyF'_tend.eventually_ne hy'_ne] with j hj
            simp [hj, hy'_ne]
        have heqY_new : ∀ d : Side, ∀ᶠ j in atTop,
            ((activePSDet k s (csn (φ j)) (dj j) a).2.1.atSide d).map (fun m => decide (m.1 = (activePSDet k s (csn (φ j)) (dj j) a).2.2.2.2.2.2)) =
            ((activePS k s cs₀ a).2.1.atSide d).map (fun m => decide (m.1 = (activePS k s cs₀ a).2.2.2.2.2.2)) := fun d => by
          have hlen_d : ∀ j, ((activePSDet k s (csn (φ j)) (dj j) a).2.1.atSide d).length =
              ((activePS k s cs₀ a).2.1.atSide d).length := fun j => by
            have := congrArg List.length (hmov.2.2.1 (φ j) d)
            cases d <;> simpa [activePS, activePSDet, htop, Stage.reword, Word.atSide] using this
          have hlen0 : ((activePS k s cs₀ a).2.1.atSide d).length = (cs₀.2.1.atSide d).length := by
            cases d <;> simp [activePS, htop, Stage.reword, Word.atSide]
          have hper : ∀ i : Fin (cs₀.2.1.atSide d).length, ∀ᶠ j in atTop,
              position (activePSDet k s (csn (φ j)) (dj j) a).2.1 d i.1 = (activePSDet k s (csn (φ j)) (dj j) a).2.2.2.2.2.2 ↔
              position (activePS k s cs₀ a).2.1 d i.1 = (activePS k s cs₀ a).2.2.2.2.2.2 := fun i => by
            by_cases heq0 : position (activePS k s cs₀ a).2.1 d i.1 = (activePS k s cs₀ a).2.2.2.2.2.2
            · by_cases hy0 : cs₀.2.2.2.2.2.2 = 0
              · by_cases hds : d = s.opp
                · subst hds
                  refine Eventually.of_forall fun j => ⟨fun _ => heq0, fun _ => ?_⟩
                  have hyn0 : (csn (φ j)).2.2.2.2.2.2 = 0 := (decide_eq_decide.1 (hzY_eq (φ j))).2 hy0
                  have hm0 : position cs₀.2.1 s.opp i.1 = 0 := by
                    have hle := hgood0.2.2.2.2.2.1.2.1 _ (List.get_mem _ i)
                    rw [hy0, abs_zero] at hle
                    have h0' : ((cs₀.2.1.atSide s.opp).get i).1 = 0 := abs_nonpos_iff.1 hle
                    simpa [position, List.get_eq_getElem, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.2] using h0'
                  have hm0j : position (csn (φ j)).2.1 s.opp i.1 = 0 := (hmov.2.2.2.1 (φ j) s.opp i.1).1 hm0
                  have h00j : position (csn (φ j)).2.1 s.opp 0 = 0 := by
                    have hle := (hgoodn (φ j)).2.2.2.2.2.1.2.1
                    by_cases hlt0 : 0 < ((csn (φ j)).2.1.atSide s.opp).length
                    · have := hle _ (List.get_mem _ ⟨0, hlt0⟩); rw [hyn0, abs_zero] at this
                      simpa [position, List.get_eq_getElem, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt0] using abs_nonpos_iff.1 this
                    · unfold position; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.1 hlt0)]; rfl
                  have hij : i.1 < ((csn (φ j)).2.1.atSide s.opp).length := by
                    have := congrArg List.length (hmov.2.2.1 (φ j) s.opp); simpa using this.symm ▸ i.2
                  have h0j : 0 < ((csn (φ j)).2.1.atSide s.opp).length := lt_of_le_of_lt (Nat.zero_le i.1) hij
                  cases s <;>
                    (simp only [activePSDet, htop, hyn0, ↓reduceIte, Side.opp, position, Word.atSide,
                      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hij),
                      List.getElem?_eq_getElem (by simpa using h0j), Option.getD_some, List.getElem_ofFn];
                     have hxi : _ = (0 : ℝ) := by
                       simpa [Word.xL, Word.xR, position, Word.atSide, List.get_eq_getElem,
                         List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hij] using hm0j
                     have hx0 : _ = (0 : ℝ) := by
                       simpa [Word.xL, Word.xR, position, Word.atSide, List.get_eq_getElem,
                         List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h0j] using h00j
                     simp [hxi, hx0])
                · have hds' : d = s := by cases d <;> cases s <;> simp_all [Side.opp]
                  subst hds'
                  have hle_s : 0 ≤ s.sign * position (activePS k s cs₀ a).2.1 s i.1 := by
                    have ho' := ha_nt.2.2.2.2.2.2.1.1
                    cases s <;> (simp only [activePS, htop, ↓reduceIte, position, Word.atSide, Side.sign,
                      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa [Stage.reword] using i.2), Option.getD_some];
                      [have := ho'.1 ⟨i.1, by simpa [Stage.reword] using i.2⟩; have := ho'.2.1 ⟨i.1, by simpa [Stage.reword] using i.2⟩];
                      simp [Word.xL, Word.xR, List.get_eq_getElem] at this; linarith)
                  have hle_opp : 0 ≤ s.opp.sign * (activePS k s cs₀ a).2.2.2.2.2.2 := by
                    have ho' := ha_nt.2.2.2.2.2.2.1.1
                    simp only [activePS, htop, hy0, ↓reduceIte]
                    by_cases h0 : 0 < ((a.reword cs₀.2.1 a.life.toNNReal).atSide s.opp).length
                    · cases s <;> (simp only [Side.opp, Side.sign, Word.atSide, List.getD_eq_getElem?_getD,
                        List.getElem?_eq_getElem h0, Option.getD_some];
                        [have := ho'.2.1 ⟨0, h0⟩; have := ho'.1 ⟨0, h0⟩];
                        simp [Word.xL, Word.xR, List.get_eq_getElem] at this; linarith)
                    · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.1 h0)]
                  have hy'_zero : (activePS k s cs₀ a).2.2.2.2.2.2 = 0 := by
                    rw [heq0] at hle_s; cases s <;> simp [Side.opp, Side.sign] at hle_s hle_opp <;> linarith
                  have hpos0_z : position (activePS k s cs₀ a).2.1 s i.1 = 0 := heq0.trans hy'_zero
                  filter_upwards [hrew_pat, hzY_new] with j hp hz
                  refine ⟨fun _ => heq0, fun _ => ?_⟩
                  have hyj_z : (activePSDet k s (csn (φ j)) (dj j) a).2.2.2.2.2.2 = 0 := (decide_eq_decide.1 hz).2 hy'_zero
                  have hzs : ((activePSDet k s (csn (φ j)) (dj j) a).2.1.atSide s).map (fun m => decide (m.1 = 0)) =
                      ((activePS k s cs₀ a).2.1.atSide s).map (fun m => decide (m.1 = 0)) := by
                    cases s; exact congrArg (fun q => q.2.2.1) hp; exact congrArg (fun q => q.2.2.2) hp
                  have hi_act : i.1 < ((activePS k s cs₀ a).2.1.atSide s).length := hlen0.symm ▸ i.2
                  have hi_det : i.1 < ((activePSDet k s (csn (φ j)) (dj j) a).2.1.atSide s).length := (hlen_d j).symm ▸ hi_act
                  have hget := congrArg (fun l => l[i.1]?) hzs
                  simp only [List.getElem?_map, List.getElem?_eq_getElem hi_det, List.getElem?_eq_getElem hi_act] at hget
                  have hposj_z : position (activePSDet k s (csn (φ j)) (dj j) a).2.1 s i.1 = 0 := by
                    have h1 := (decide_eq_decide.1 (Option.some.inj hget)).2 (by
                      simpa [position, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_act] using hpos0_z)
                    simpa [position, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_det] using h1
                  rw [hposj_z, hyj_z]
              · refine Eventually.of_forall fun j => ⟨fun _ => heq0, fun _ => ?_⟩
                -- `yF₀ ≠ 0`: then `yF'₀ ∈ s.opp.ray` (`≠ 0`), so `d` MUST be `s.opp` (since marks on `s` have opposite sign)!
                have hy0_ray : cs₀.2.2.2.2.2.2 ∈ s.opp.ray := hgood0.2.2.2.2.2.1.1.resolve_left hy0
                have hyn_ne : (csn (φ j)).2.2.2.2.2.2 ≠ 0 := fun h => hy0 ((decide_eq_decide.1 (hzY_eq (φ j))).1 h)
                have hyn_ray : (csn (φ j)).2.2.2.2.2.2 ∈ s.opp.ray := (hgoodn (φ j)).2.2.2.2.2.1.1.resolve_left hyn_ne
                have hy'_ray : (activePS k s cs₀ a).2.2.2.2.2.2 ∈ s.opp.ray := by
                  simp only [activePS, htop, hy0, ↓reduceIte]; exact (hzc_realInv hy0_ray).1
                have hds : d = s.opp := by
                  by_contra hne
                  have hds' : d = s := by cases d <;> cases s <;> simp_all [Side.opp]
                  subst hds'
                  have hle_s : 0 ≤ s.sign * position (activePS k s cs₀ a).2.1 s i.1 := by
                    have ho' := ha_nt.2.2.2.2.2.2.1.1
                    cases s <;> (simp only [activePS, htop, ↓reduceIte, position, Word.atSide, Side.sign,
                      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa [Stage.reword] using i.2), Option.getD_some];
                      [have := ho'.1 ⟨i.1, by simpa [Stage.reword] using i.2⟩; have := ho'.2.1 ⟨i.1, by simpa [Stage.reword] using i.2⟩];
                      simp [Word.xL, Word.xR, List.get_eq_getElem] at this; linarith)
                  rw [heq0] at hle_s; cases s <;> simp [Side.opp, Side.ray, Side.sign] at hy'_ray hle_s <;> linarith
                subst hds
                -- `position (activePS cs₀ a) s.opp i = yF'₀` forces `position cs₀ s.opp i = yF₀` (via `zipChart` injectivity on `s.opp.ray`!)
                have hmi_eq_y0 : position cs₀.2.1 s.opp i.1 = cs₀.2.2.2.2.2.2 := by
                  have h1 : position (activePS k s cs₀ a).2.1 s.opp i.1 = match s.opp with
                      | .right => MartChar.RealFlow.rightImg a.toDrive.realDriver (position cs₀.2.1 .right i.1) a.life.toNNReal - a.W a.life.toNNReal
                      | .left => -MartChar.RealFlow.rightImg (fun r => -a.toDrive.realDriver r) (-position cs₀.2.1 .left i.1) a.life.toNNReal - a.W a.life.toNNReal := by
                    cases s <;>
                      simp [activePS, htop, Side.opp, position, Word.atSide, Stage.reword, Word.xL, Word.xR,
                        List.get_eq_getElem, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.2,
                        ha_nt.2.2.2.2.2.2.2.1, ha_nt.2.2.2.2.2.2.2.2]
                  have h2 : (activePS k s cs₀ a).2.2.2.2.2.2 = match s.opp with
                      | .right => MartChar.RealFlow.rightImg a.toDrive.realDriver cs₀.2.2.2.2.2.2 a.life.toNNReal - a.W a.life.toNNReal
                      | .left => -MartChar.RealFlow.rightImg (fun r => -a.toDrive.realDriver r) (-cs₀.2.2.2.2.2.2) a.life.toNNReal - a.W a.life.toNNReal := by
                    simp only [activePS, htop, hy0, ↓reduceIte, (hzc_realInv hy0_ray).2]
                  -- By `hgood0`, `|position cs₀ s.opp i| ≤ |yF₀|`; if strict, `rightImg` is strictly smaller (`zipChart` maps both to distinct points)!
                  by_contra hne_y
                  have hm_le := hgood0.2.2.2.2.2.1.2.1 _ (List.get_mem _ i)
                  have hpos_eq : ((cs₀.2.1.atSide s.opp).get i).1 = position cs₀.2.1 s.opp i.1 := by
                    simp [position, List.get_eq_getElem, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.2]
                  rw [hpos_eq] at hm_le
                  by_cases hm0 : position cs₀.2.1 s.opp i.1 = 0
                  · -- `0` maps under `a.zipChart t` to `pt 0 ≠ realPt yF₀`!
                    have hy'_eq := (hzc_realInv hy0_ray).2
                    have hzip_y := (zipChart_unique_preimage_opp ha.1 ha.2.1 ha.2.2.1 ha.2.2.2.2.2.1
                      ht_pos_a (ENNReal.coe_toNNReal htop).le htop (ENNReal.coe_toNNReal htop)
                      ha_nt.1 ha_nt.2.2.2.1 ha_nt.2.2.1 ha_nt.2.2.2.2.1 hy0_ray).2.1
                    -- Meanwhile `e_opp` maps under `a.zipChart t` to `pt 0`! Wait: `e_opp ≠ yF'` because `yF₀ ∈ s.opp.ray` has `rightImg_mono_index`?
                    -- Even better: `N7_3Pocket.forward_real_order` or `extendFrom_eq_of_isForwardSol'`!
                    -- Wait: for `yF₀ ∈ s.opp.ray`, `e_opp` has `a.zipChart t (realPt e_opp) = pt 0 ≠ realPt yF₀ = a.zipChart t (realPt yF')`!
                    have hne_0y : (activePS k s cs₀ a).2.2.2.2.2.2 ≠ position (activePS k s cs₀ a).2.1 s.opp i.1 := by
                      -- Use `a.zipChart t (realPt e_opp) = pt 0` vs `a.zipChart t (realPt yF') = realPt yF₀`!
                      have he_zero : a.zipChart a.life.toNNReal (realPt (position (activePS k s cs₀ a).2.1 s.opp i.1)) = pt 0 := by
                        rw [h1, hm0]; simp only [neg_zero]
                        have hzc_cl := N42_1ClosedChart.zipChart_closed ha.1 ha.2.1 ha.2.2.1 ht_pos_a (ENNReal.coe_toNNReal htop).le
                        have hZ_real : ∀ r : ℝ, a.zipChart a.life.toNNReal (realPt r) = pt (extendFrom QuantumZipper.H (a.unzip a.life.toNNReal) (r : ℂ)) := fun r => by
                          have he := hzc_cl.2.2.2.2.2 (N4_5J.realPt_mem_closure r)
                          change a.zipChart a.life.toNNReal (pt (r : ℂ)) = _
                          rw [he, N4_6Zip.uzChart_coe_of_mem (by simp [QuantumZipper.Hbar] : (r : ℂ) ∈ QuantumZipper.Hbar)]; rfl
                        -- Sequence `y_n = s.opp.sign / (n + 1) → 0` maps forward to `e_opp`, so `zipChart (e_opp) = pt 0`!
                        let yn : ℕ → ℝ := fun n => s.opp.sign * (1 / ((n : ℝ) + 1))
                        have hyn_r : ∀ n, yn n ∈ s.opp.ray := fun n => by
                          show 0 < s.opp.sign * (s.opp.sign * (1 / ((n : ℝ) + 1)))
                          rw [← mul_assoc, Side.sign_sq, one_mul]; positivity
                        have hxn := fun n => zipChart_unique_preimage_opp ha.1 ha.2.1 ha.2.2.1 ha.2.2.2.2.2.1
                          ht_pos_a (ENNReal.coe_toNNReal htop).le htop (ENNReal.coe_toNNReal htop)
                          ha_nt.1 ha_nt.2.2.2.1 ha_nt.2.2.1 ha_nt.2.2.2.2.1 (hyn_r n)
                        let xn : ℕ → ℝ := fun n => match s.opp with
                          | .right => MartChar.RealFlow.rightImg a.toDrive.realDriver (yn n) a.life.toNNReal - a.W a.life.toNNReal
                          | .left => -MartChar.RealFlow.rightImg (fun r => -a.toDrive.realDriver r) (-yn n) a.life.toNNReal - a.W a.life.toNNReal
                        have hxn_t : Tendsto xn atTop (𝓝 (match s.opp with
                            | .right => MartChar.RealFlow.rightImg a.toDrive.realDriver 0 a.life.toNNReal - a.W a.life.toNNReal
                            | .left => -MartChar.RealFlow.rightImg (fun r => -a.toDrive.realDriver r) 0 a.life.toNNReal - a.W a.life.toNNReal)) := by
                          have hyn_t : Tendsto yn atTop (𝓝 0) := by
                            simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul s.opp.sign
                          cases s with
                          | left =>
                            have hrt : Tendsto (fun n => MartChar.RealFlow.rightImg a.toDrive.realDriver (yn n) a.life.toNNReal) atTop
                                (𝓝 (MartChar.RealFlow.rightImg a.toDrive.realDriver 0 a.life.toNNReal)) := by
                              rw [Metric.tendsto_atTop]; intro ε' hε'
                              obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hyn_t ε' hε'
                              exact ⟨N, fun n hn => (dist_rightImg_le (ha.2.1.comp continuous_real_toNNReal) (by simp [ha.2.2.1])
                                (by positivity) _ _).trans_lt (hN n hn)⟩
                            simpa [xn, Side.opp] using hrt.sub tendsto_const_nhds
                          | right =>
                            have hrt : Tendsto (fun n => MartChar.RealFlow.rightImg (fun r => -a.toDrive.realDriver r) (-yn n) a.life.toNNReal) atTop
                                (𝓝 (MartChar.RealFlow.rightImg (fun r => -a.toDrive.realDriver r) 0 a.life.toNNReal)) := by
                              rw [Metric.tendsto_atTop]; intro ε' hε'
                              obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hyn_t.neg ε' hε'
                              exact ⟨N, fun n hn => (dist_rightImg_le (ha.2.1.comp continuous_real_toNNReal).neg (by simp [ha.2.2.1])
                                (by positivity) _ _).trans_lt (by simpa using hN n hn)⟩
                            simpa [xn, Side.opp] using hrt.neg.sub tendsto_const_nhds
                        have hlim := (ha_nt.1 _ (N4_5J.realPt_mem_closure _)).tendsto.comp
                          (tendsto_nhdsWithin_iff.2 ⟨(N1_1.continuous_pt.comp Complex.continuous_ofReal).tendsto _ |>.comp hxn_t,
                            Eventually.of_forall fun n => N4_5J.realPt_mem_closure _⟩)
                        have hlim_y : Tendsto (fun n => realPt (yn n)) atTop (𝓝 (pt 0)) := by
                          have hyn_t : Tendsto yn atTop (𝓝 0) := by
                            simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul s.opp.sign
                          simpa [realPt] using (N1_1.continuous_pt.comp Complex.continuous_ofReal).tendsto 0 |>.comp hyn_t
                        exact tendsto_nhds_unique (hlim.congr fun n => (hxn n).2.1) hlim_y
                      intro heq'
                      have h1' : realPt cs₀.2.2.2.2.2.2 = pt 0 := by
                        rw [← hzip_y, ← h2, heq']; exact he_zero
                      exact hy0 (Complex.ofReal_injective (OnePoint.coe_injective h1'))
                    exact hne_0y heq0.symm
                  · -- `position cs₀ s.opp i ∈ s.opp.ray`, so `zipChart` maps both to `realPt (position cs₀ s.opp i)` vs `realPt yF₀`!
                    have hm_ray : position cs₀.2.1 s.opp i.1 ∈ s.opp.ray := by
                      have ho := hgood0.1.1
                      cases s
                      · have := ho.2.1 i; simp [Word.xR, List.get_eq_getElem] at this
                        have hge : 0 ≤ position cs₀.2.1 .right i.1 := by
                          simpa [position, Word.atSide, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.2] using this
                        exact lt_of_le_of_ne hge (Ne.symm hm0)
                      · have := ho.1 i; simp [Word.xL, List.get_eq_getElem] at this
                        have hle' : position cs₀.2.1 .left i.1 ≤ 0 := by
                          simpa [position, Word.atSide, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.2] using this
                        exact lt_of_le_of_ne hle' hm0
                    have hz1 := (zipChart_unique_preimage_opp ha.1 ha.2.1 ha.2.2.1 ha.2.2.2.2.2.1
                      ht_pos_a (ENNReal.coe_toNNReal htop).le htop (ENNReal.coe_toNNReal htop)
                      ha_nt.1 ha_nt.2.2.2.1 ha_nt.2.2.1 ha_nt.2.2.2.2.1 hm_ray).2.1
                    have hz2 := (zipChart_unique_preimage_opp ha.1 ha.2.1 ha.2.2.1 ha.2.2.2.2.2.1
                      ht_pos_a (ENNReal.coe_toNNReal htop).le htop (ENNReal.coe_toNNReal htop)
                      ha_nt.1 ha_nt.2.2.2.1 ha_nt.2.2.1 ha_nt.2.2.2.2.1 hy0_ray).2.1
                    rw [← h1] at hz1; rw [← h2] at hz2; rw [heq0] at hz1
                    exact hne_y (Complex.ofReal_injective (OnePoint.coe_injective (hz1.symm.trans hz2)))
                -- By `heqYL_eq`/`heqYR_eq`, `position (csn (φ j)) s.opp i = yFj` IDENTICALLY, so `activePSDet` matches `yF'_j`!
                have hmi_eq_yj : position (csn (φ j)).2.1 s.opp i.1 = (csn (φ j)).2.2.2.2.2.2 := by
                  have heq_opp : ((csn (φ j)).2.1.atSide s.opp).map (fun m => decide (m.1 = (csn (φ j)).2.2.2.2.2.2)) =
                      (cs₀.2.1.atSide s.opp).map (fun m => decide (m.1 = cs₀.2.2.2.2.2.2)) := by
                    cases s; exact heqYR_eq (φ j); exact heqYL_eq (φ j)
                  have hij : i.1 < ((csn (φ j)).2.1.atSide s.opp).length := by
                    have := congrArg List.length heq_opp; simpa using this.symm ▸ i.2
                  have h1 := congrArg (fun l => l[i.1]?) heq_opp
                  simp only [List.getElem?_map, List.getElem?_eq_getElem hij, List.getElem?_eq_getElem i.2] at h1
                  have h2 := (decide_eq_decide.1 (Option.some.inj h1)).2 (by
                    simpa [position, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.2] using hmi_eq_y0)
                  simpa [position, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hij] using h2
                have hij : i.1 < ((csn (φ j)).2.1.atSide s.opp).length := by
                  have := congrArg List.length (hmov.2.2.1 (φ j) s.opp); simpa using this.symm ▸ i.2
                simp only [activePSDet, htop, hyn_ne, ↓reduceIte]
                rw [hzc_dil_realInv j hyn_ray]
                have hdy : (dj j : ℝ)⁻¹ * (csn (φ j)).2.2.2.2.2.2 ∈ s.opp.ray := by
                  cases s <;> simp [Side.opp, Side.ray] at hyn_ray ⊢
                  · exact mul_pos (inv_pos.2 (NNReal.coe_pos.2 (hd_pos j))) hyn_ray
                  · exact mul_neg_of_pos_of_neg (inv_pos.2 (NNReal.coe_pos.2 (hd_pos j))) hyn_ray
                rw [(hzc_realInv hdy).2]
                cases s <;> (
                  simp only [Side.opp, position, Word.atSide, List.getD_eq_getElem?_getD,
                    List.getElem?_eq_getElem (by simpa using hij), Option.getD_some, List.getElem_ofFn, hreg_a]
                  have hxi : _ = (csn (φ j)).2.2.2.2.2.2 := by
                    simpa [Word.xL, Word.xR, position, Word.atSide, List.get_eq_getElem,
                      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hij] using hmi_eq_yj
                  simp only [hxi, Drive.realDriver]; ring)
            · filter_upwards [((hrew_pos d i.1).sub hyF'_tend).eventually_ne (sub_ne_zero.2 heq0)] with j hj
              exact ⟨fun h => (hj (sub_eq_zero.2 h)).elim, fun h => (heq0 h).elim⟩
          filter_upwards [(Filter.eventually_all_finset Finset.univ).2 fun i _ => hper i] with j hj
          refine List.ext_getElem (by simp [hlen_d j]) fun idx hi1 hi2 => ?_
          have hi0 : idx < (cs₀.2.1.atSide d).length := by simpa [hlen0] using hi2
          have hi_det : idx < ((activePSDet k s (csn (φ j)) (dj j) a).2.1.atSide d).length := by simpa using hi1
          have hi_act : idx < ((activePS k s cs₀ a).2.1.atSide d).length := by simpa using hi2
          simp only [List.getElem_map]
          have hiff := hj ⟨idx, hi0⟩ (Finset.mem_univ _)
          simpa [position, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_det,
            List.getElem?_eq_getElem hi_act] using decide_eq_decide.2 hiff
        refine encodePS_tendsto_of_coords (inZSpan_activePS s hZ₀ a) (Eventually.of_forall hZdet)
          (Eventually.of_forall fun j => by simp [activePS, activePSDet, htop])
          hrew_pat
          (Eventually.of_forall fun j => by simp [activePS, activePSDet, htop, hbot_eq (φ j)])
          (Eventually.of_forall fun j => by simp [activePS, activePSDet, htop, hwst_eq (φ j)])
          hzY_new (heqY_new .left) (heqY_new .right)
          (by simpa [activePS, activePSDet, htop] using hcomp_tend)
          hrew_pos
          (by simpa [activePS, activePSDet, htop] using hjoin_tend)
          (by simpa [activePS, activePSDet, htop] using hfret_tend.comp hφ_tend)
          (fun j => by simpa [activePS, activePSDet, htop] using (hWpos_tend j).comp hφ_tend)
          hyF'_tend
    obtain ⟨J₁, hJ₁⟩ := Metric.tendsto_atTop.1 hconv δ hδ
    have hlt := hJ₁ J₁ le_rfl; rw [dist_comm] at hlt
    exact not_lt.2 (hfar J₁) hlt
  -- Now finish cleanly using Borel measurability of `GoodA N` + `tendsto_measure_iInter_atTop`!
  let μ₀ := stageLaw k cs₀.2.1
  haveI : IsProbabilityMeasure μ₀ := StageLaw.isProbabilityMeasure_of_isStageLaw (N2_6.isStageLaw_stageLaw hk.1 hmov.1.1)
  have hGood_tend : Tendsto (fun N => μ₀ (GoodA N)ᶜ) atTop (𝓝 0) := by
    have hanti : Antitone fun N => (GoodA N)ᶜ := fun N₁ N₂ hN => Set.compl_subset_compl.2 (hGood_mono hN)
    have hnull : μ₀ (⋂ N, (GoodA N)ᶜ) = 0 := by
      rw [← ae_iff]; filter_upwards [hReg_ae hgood0.1 hmov.1] with a ha hmem
      obtain ⟨N, hN⟩ := hcover a ha
      exact Set.mem_iInter.1 hmem N hN
    have ht := MeasureTheory.tendsto_measure_iInter_atTop (fun N => (hGood_m N).compl.nullMeasurableSet)
      hanti ⟨0, measure_ne_top μ₀ _⟩
    rwa [hnull] at ht
  rw [ENNReal.tendsto_nhds_zero]; intro η hη
  have hη2 : (0 : ℝ≥0∞) < η / 2 := ENNReal.half_pos hη.ne'
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (ENNReal.tendsto_nhds_zero.1 hGood_tend (η / 2) hη2)
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 (ENNReal.tendsto_nhds_zero.1 hJhp (η / 2) hη2)
  refine eventually_atTop.2 ⟨max N₁ N₂, fun n hn => ?_⟩
  have hn1 : N₁ ≤ n := (le_max_left N₁ N₂).trans hn
  have hn2 : N₂ ≤ n := (le_max_right N₁ N₂).trans hn
  have hdist_m : MeasurableSet {q : PS_u k u × PS_u k u | δ ≤ dist q.2 q.1} :=
    measurableSet_le measurable_const (continuous_dist.measurable.comp (measurable_snd.prodMk measurable_fst))
  rw [Measure.map_apply (hΨm n) hdist_m]
  have hae_reg1 : ∀ᵐ p ∂J n, RegSt cs₀.2.1 p.1 := by
    have h1 : ∀ᵐ a ∂(J n).map Prod.fst, RegSt cs₀.2.1 a := (hJc n).1.symm ▸ hReg_ae hgood0.1 hmov.1
    exact ae_of_ae_map measurable_fst.aemeasurable h1
  have hae_reg2 : ∀ᵐ p ∂J n, RegSt (csn n).2.1 p.2 := by
    have h2 : ∀ᵐ b ∂(J n).map Prod.snd, RegSt (csn n).2.1 b := (hJc n).2.symm ▸ hReg_ae (hgoodn n).1 (hmov.2.1 n)
    exact ae_of_ae_map measurable_snd.aemeasurable h2
  have hsub_ae : ∀ᵐ p ∂J n, p ∈ (Ψ n) ⁻¹' {q | δ ≤ dist q.2 q.1} →
      p.1 ∈ (GoodA N₁)ᶜ ∨ ¬ AlignAt cs₀.2.1 (csn n).2.1 (ε n) p.1 p.2 := by
    filter_upwards [hae_reg1, hae_reg2] with p h1 h2 hfar
    by_contra hnot; push_neg at hnot
    obtain ⟨hga, hal⟩ := hnot
    obtain ⟨d, hd_pos, hd_close, hd_fin, hl, hηW, hd_ex⟩ := hal
    have hdD : d ∈ D_n n := hd_mem_Dn n hd_pos hd_fin
    have hga_n := Set.mem_iInter.1 (Set.mem_iInter.1 (Set.mem_iInter.1 (Set.mem_iInter.1 hga n) hn1) d) hdD
    have hraw1 : Curve.ofRaw (PathMeasurable.raw p.1) = p.1.path :=
      (PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated h1.1)).symm
    have hlt := hga_n hd_pos hd_close (fun s' i hpos0 hfin => hd_ex s' i.1 hpos0 (hraw1 ▸ hfin))
    rw [← hdet_eq n h1 h2 hd_pos hl hηW] at hlt
    exact not_lt.2 hfar hlt
  have hle1 : J n ((Ψ n) ⁻¹' {q | δ ≤ dist q.2 q.1}) ≤
      J n ({p | p.1 ∈ (GoodA N₁)ᶜ} ∪ {p | ¬ AlignAt cs₀.2.1 (csn n).2.1 (ε n) p.1 p.2}) :=
    measure_mono_ae hsub_ae
  have hle2 : J n {p : Stage × Stage | p.1 ∈ (GoodA N₁)ᶜ} = μ₀ (GoodA N₁)ᶜ := by
    rw [← (hJc n).1, Measure.map_apply measurable_fst (hGood_m N₁).compl]; rfl
  calc J n ((Ψ n) ⁻¹' {q | δ ≤ dist q.2 q.1})
      ≤ J n {p | p.1 ∈ (GoodA N₁)ᶜ} + J n {p | ¬ AlignAt cs₀.2.1 (csn n).2.1 (ε n) p.1 p.2} :=
        hle1.trans (measure_union_le _ _)
    _ = μ₀ (GoodA N₁)ᶜ + J n {p | ¬ AlignAt cs₀.2.1 (csn n).2.1 (ε n) p.1 p.2} := by rw [hle2]
    _ ≤ η / 2 + η / 2 := add_le_add (hN₁ N₁ le_rfl) (hN₂ n hn2)
    _ = η := ENNReal.add_halves η

/-! ### 5. Exact Markov-kernel representation `passKerPS_eq_upPass` and `GoodState` invariance -/

theorem measurable_connectPS (k : ℝ) (s : Side) : Measurable (connectPS k s) := by
  have hF : Measurable fun cs : CodedPassState => cs.1 := measurable_fst
  have hw : Measurable fun cs : CodedPassState => cs.2.1 := measurable_fst.comp measurable_snd
  have hpast : Measurable fun cs : CodedPassState => cs.2.2.2.1 :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
  have hfret : Measurable fun cs : CodedPassState => cs.2.2.2.2.1 :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
  have hrem : Measurable fun cs : CodedPassState => cs.2.2.2.2.2.1 :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))))
  have hyF : Measurable fun cs : CodedPassState => cs.2.2.2.2.2.2 :=
    measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))))
  unfold connectPS
  refine Measurable.ite ((N7_3Base.measurableSet_sites_ray_empty s).preimage hw) ?_ ?_
  · have hx1 := (measurable_realInvOf (realPt s.opp.sign)).comp hF
    exact hF.prodMk (hw.prodMk (measurable_const.prodMk
      ((CurveMeasCore.measurable_join.comp (hpast.prodMk (N42_1RecordOperations.measurable_mapCurve.comp (hF.prodMk measurable_const)))).prodMk
        (((measurable_canonNormAt s).comp (hF.prodMk hyF)).prodMk
          (((measurable_canonRemConnect s).comp (hw.prodMk (hyF.prodMk (measurable_const.mul (hx1.sub hyF))))).prodMk hyF)))))
  · have hcx := (N7_3Base.measurable_connectX s).comp hw
    exact (N42_1RecordOperations.measurable_compCode.comp (hF.prodMk (N42_1RecordOperations.measurable_translateCode.comp hcx))).prodMk
      (((N7_3Geometry.measurable_atNewRoot k).comp (hw.prodMk hcx)).prodMk (measurable_const.prodMk
        ((CurveMeasCore.measurable_join.comp (hpast.prodMk (N42_1RecordOperations.measurable_mapCurve.comp
          (hF.prodMk (CurveMeasCore.measurable_ofRaw.comp (N42_1RecordOperations.measurable_rawLine.comp hcx)))))).prodMk
          (hfret.prodMk (hrem.prodMk (hyF.sub hcx))))))

theorem measurable_activePS_joint (k : ℝ) (s : Side) :
    Measurable fun p : CodedPassState × Stage => activePS k s p.1 p.2 := by
  have hF : Measurable fun p : CodedPassState × Stage => p.1.1 := measurable_fst.comp measurable_fst
  have hw : Measurable fun p : CodedPassState × Stage => p.1.2.1 := measurable_fst.comp (measurable_snd.comp measurable_fst)
  have hpast : Measurable fun p : CodedPassState × Stage => p.1.2.2.2.1 :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_fst)))
  have hfret : Measurable fun p : CodedPassState × Stage => p.1.2.2.2.2.1 :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))))
  have hrem : Measurable fun p : CodedPassState × Stage => p.1.2.2.2.2.2.1 :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_fst)))))
  have hyF : Measurable fun p : CodedPassState × Stage => p.1.2.2.2.2.2.2 :=
    measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_fst)))))
  have ha : Measurable fun p : CodedPassState × Stage => p.2 := measurable_snd
  unfold activePS
  have hd : Measurable fun p : CodedPassState × Stage =>
      N42_1RecordOperations.mapCurve p.1.1 (Curve.ofRaw (PathMeasurable.raw p.2)) :=
    N42_1RecordOperations.measurable_mapCurve.comp (hF.prodMk (PathMeasurable.measurable_path'.comp ha))
  refine Measurable.ite (measurableSet_eq_fun (PathMeasurable.measurable_life.comp ha) measurable_const) ?_ ?_
  · have hq : Measurable fun p : CodedPassState × Stage =>
        N7_3Pocket.wallChartAt s.opp s.opp.sign (Curve.ofRaw (PathMeasurable.raw p.2)) :=
      (N7_3Pocket.measurable_wallChartAt s.opp s.opp.sign).comp (PathMeasurable.measurable_path'.comp ha)
    have hg := N42_1RecordOperations.measurable_compCode.comp (hF.prodMk hq)
    have hy0 : Measurable fun p : CodedPassState × Stage =>
        if p.1.2.2.2.2.2.2 = 0 then (0 : ℝ) else realInvOf (realPt p.1.2.2.2.2.2.2)
          (N7_3Pocket.wallChartAt s.opp s.opp.sign (Curve.ofRaw (PathMeasurable.raw p.2))) :=
      Measurable.ite (measurableSet_eq_fun hyF measurable_const) measurable_const
        (N8_1PassScale.measurable_realInvOf_realPt.comp (hyF.prodMk hq))
    have hx1 := (measurable_realInvOf (realPt s.opp.sign)).comp hg
    have hrem_m : Measurable fun q : Word × C(N42_1ChartRead.K, Sph) × ℝ × ℝ × ℝ =>
        canonRemActive s q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 := by
      have hbef_q : Measurable fun q : Word × C(N42_1ChartRead.K, Sph) × ℝ × ℝ × ℝ =>
          (q.1.atSide s.opp).reverse.filter (fun m => decide (m.1 ≠ q.2.2.1)) :=
        (measurable_list_filter_param (P := fun (y : ℝ) (m : ℝ × ℝ) => m.1 ≠ y)
          (measurableSet_eq_fun (measurable_fst.comp measurable_snd) measurable_fst).compl).comp
          ((measurable_fst.comp (measurable_snd.comp measurable_snd)).prodMk
            (measurable_list_reverse.comp ((measurable_word_atSide s.opp).comp measurable_fst)))
      have hyFq_z : MeasurableSet {q : Word × C(N42_1ChartRead.K, Sph) × ℝ × ℝ × ℝ | q.2.2.1 = 0} :=
        measurableSet_eq_fun (measurable_fst.comp (measurable_snd.comp measurable_snd)) measurable_const
      refine measurable_wall_of_eval ?_ ?_ ?_
      · unfold canonRemActive
        refine Measurable.ite hyFq_z measurable_const ?_
        have hsum_m : Measurable fun l : List (ℝ × ℝ) => l.foldl (fun acc m => acc + m.2) 0 := by
          have heq : (fun l : List (ℝ × ℝ) => l.foldl (fun acc m => acc + m.2) 0) =
              fun l => ∑ i : Fin l.length, (l.get i).2 := by
            funext l
            have hgen : ∀ (a : ℝ) (xs : List (ℝ × ℝ)),
                xs.foldl (fun acc m => acc + m.2) a = a + ∑ i : Fin xs.length, (xs.get i).2 := by
              intro a xs; induction xs generalizing a with
              | nil => simp
              | cons x xs ih =>
                simp only [List.foldl_cons, ih (a + x.2), Fin.sum_univ_succ, List.get_eq_getElem,
                  List.getElem_cons_zero, List.getElem_cons_succ]; ring
            simpa using hgen 0 l
          rw [heq]; refine measurable_of_fixed_length fun n =>
            Finset.measurable_sum Finset.univ fun i _ =>
              (measurable_snd.comp ((N42_1ListCode.measurable_getD (0, 0) i.1).comp measurable_subtype_coe)).congr
                fun l => by simp [List.get_eq_getElem, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (l.2 ▸ i.2)]
        exact (hsum_m.comp hbef_q).neg
      · have hinv_joint : Measurable fun p : ℝ × C(N42_1ChartRead.K, Sph) => realInvOf (realPt p.1) p.2 :=
          N8_1PassScale.measurable_realInvOf_realPt
        intro i; unfold canonRemActive
        refine Measurable.ite hyFq_z measurable_const ?_
        exact (N42_1ListCode.measurable_getD (0, 0) i).comp
          (measurable_list_filter (measurableSet_eq_fun measurable_snd measurable_const).compl |>.comp
            (measurable_list_append.comp
              ((measurable_list_map_param
                (fun (q : C(N42_1ChartRead.K, Sph) × ℝ × ℝ × ℝ) (m : ℝ × ℝ) =>
                  (s.sign * (realInvOf (realPt m.1) q.1 - q.2.2.1) / (if 0 < q.2.2.2 then q.2.2.2 else 1), m.2))
                (((measurable_const.mul ((hinv_joint.comp ((measurable_fst.comp measurable_snd).prodMk (measurable_fst.comp measurable_fst))).sub
                  (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))))).div
                  (Measurable.ite (measurableSet_lt measurable_const (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))))
                    (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))) measurable_const)).prodMk (measurable_snd.comp measurable_snd))).comp
                (measurable_snd.prodMk (measurable_list_filter (measurableSet_eq_fun measurable_fst measurable_const).compl |>.comp hbef_q))).prodMk
              (measurable_list_singleton.comp
                (((measurable_const.mul (measurable_const.sub (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))))).div
                  (Measurable.ite (measurableSet_lt measurable_const (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))))
                    (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))) measurable_const)).prodMk
                  ((N42_1WordReads.measurable_cum s.opp).comp (measurable_const.prodMk measurable_fst))))))
      · unfold canonRemActive
        refine Measurable.ite hyFq_z measurable_const ?_
        exact N42_1ListCode.measurable_length.comp
          (measurable_list_filter (measurableSet_eq_fun measurable_snd measurable_const).compl |>.comp
            (measurable_list_append.comp
              ((measurable_list_map_param
                (fun (_ : C(N42_1ChartRead.K, Sph) × ℝ × ℝ × ℝ) (m : ℝ × ℝ) => ((0 : ℝ), m.2))
                (measurable_const.prodMk (measurable_snd.comp measurable_snd))).comp
                (measurable_snd.prodMk (measurable_list_filter (measurableSet_eq_fun measurable_fst measurable_const).compl |>.comp hbef_q))).prodMk
              (measurable_list_singleton.comp (measurable_const.prodMk
                ((N42_1WordReads.measurable_cum s.opp).comp (measurable_const.prodMk measurable_fst)))))) |>.congr fun p => by
          by_cases hy : p.2.2.1 = 0
          · simp [hy]
          · simp only [hy, ↓reduceIte, List.filter_append, List.length_append, List.filter_map]
            congr 1
            have h1 : ∀ l : List (ℝ × ℝ), (List.filter (fun m => decide (m.2 ≠ 0))
                (l.map fun m => (s.sign * (realInvOf (realPt m.1) p.2.1 - p.2.2.2.1) / (if 0 < p.2.2.2.2 then p.2.2.2.2 else 1), m.2))).length =
                (List.filter (fun m => decide (m.2 ≠ 0)) (l.map fun m => ((0 : ℝ), m.2))).length := fun l => by
              induction l with | nil => rfl | cons x xs ih => simp [List.filter_cons]; split_ifs <;> simp [ih]
            exact h1 _
    exact hF.prodMk (hw.prodMk (measurable_const.prodMk
      ((CurveMeasCore.measurable_join.comp (hpast.prodMk hd)).prodMk
        (((measurable_canonNormAt s).comp (hg.prodMk hy0)).prodMk
          ((hrem_m.comp (hw.prodMk (hq.prodMk (hyF.prodMk (hy0.prodMk (measurable_const.mul (hx1.sub hy0))))))).prodMk hyF)))))
  · have ht := ENNReal.measurable_toNNReal.comp (PathMeasurable.measurable_life.comp ha)
    have hzc := N42_1StageChartCode.measurable_chartCode.comp (ha.prodMk ht)
    have hw' := N7_3Base.measurable_reword_stage.comp ((ha.prodMk hw).prodMk ht)
    have hyF' : Measurable fun p : CodedPassState × Stage =>
        if p.1.2.2.2.2.2.2 = 0 then (((p.2.reword p.1.2.1 p.2.life.toNNReal).atSide s.opp).getD 0 (0, 0)).1
        else realInvOf (realPt p.1.2.2.2.2.2.2) (N42_1StageChartCode.chartCode p.2 p.2.life.toNNReal) :=
      Measurable.ite (measurableSet_eq_fun hyF measurable_const)
        (measurable_fst.comp ((N42_1ListCode.measurable_getD (0, 0) 0).comp ((measurable_word_atSide s.opp).comp hw')))
        (N8_1PassScale.measurable_realInvOf_realPt.comp (hyF.prodMk hzc))
    exact (N42_1RecordOperations.measurable_compCode.comp (hF.prodMk hzc)).prodMk
      (hw'.prodMk (measurable_const.prodMk
        ((CurveMeasCore.measurable_join.comp (hpast.prodMk hd)).prodMk (hfret.prodMk (hrem.prodMk hyF')))))

theorem measurable_decodePS (k : ℝ) (u : Wall) : Measurable (decodePS (k := k) (u := u)) := by
  -- Continuous on each clopen fiber `{x : PS_u k u | x.idx = p}` over countable `PatIdx k u`!
  rw [measurable_iff_comap_le]; intro S hS
  have heq : decodePS (k := k) (u := u) ⁻¹' S = ⋃ p : PatIdx k u, {x : PS_u k u | x.idx = p ∧ decodePS x ∈ S} := by
    ext x; simp
  rw [heq]; refine MeasurableSet.iUnion fun p => ?_
  have hfib_open : IsOpen {x : PS_u k u | x.idx = p} := by
    rw [Metric.isOpen_iff]; intro x hx
    exact ⟨1, one_pos, fun y hy => by
      by_contra hne; rw [Metric.mem_ball, SigmaState.dist_eq_of_ne (by rwa [hx])] at hy; exact lt_irrefl 1 hy⟩
  let f_p : PatFiber k u p → CodedPassState := fun v =>
    (v.1, ⟨List.ofFn fun i : Fin p.1.length => (v.2.1 i, (p.1.get i : ℝ)),
           List.ofFn fun j : Fin p.2.1.length => (v.2.2.1 j, (p.2.1.get j : ℝ))⟩,
      p.2.2.2.2.1, v.2.2.2.1, v.2.2.2.2.1,
      (⟨(p.2.2.2.2.2.1 : ℝ), List.ofFn fun j : Fin p.2.2.2.2.2.2.1.length => (v.2.2.2.2.2.1 j, (p.2.2.2.2.2.2.1.get j : ℝ))⟩,
       v.2.2.2.2.2.2))
  have hfp_m : Measurable f_p :=
    measurable_fst.prodMk
      ((N7_3Base.measurable_word_mk.comp
        ((N42_1ListCode.measurable_ofFn.comp (measurable_pi_iff.2 fun i =>
          ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)).prodMk measurable_const)).prodMk
         (N42_1ListCode.measurable_ofFn.comp (measurable_pi_iff.2 fun j =>
          ((measurable_pi_apply j).comp (measurable_fst.comp (measurable_snd.comp measurable_snd))).prodMk measurable_const)))).prodMk
      (measurable_const.prodMk
      ((measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))).prodMk
      ((measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))).prodMk
      ((measurable_wall_mk.comp (measurable_const.prodMk
        (N42_1ListCode.measurable_ofFn.comp (measurable_pi_iff.2 fun j =>
          ((measurable_pi_apply j).comp (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))))).prodMk measurable_const)))).prodMk
        (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))))))))))
  have hincl_open : IsOpenEmbedding (fun v : PatFiber k u p => (⟨p, v⟩ : PS_u k u)) := by
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ (fun v₁ v₂ h => by cases h; rfl) ?_
    · exact Metric.continuous_iff.2 fun v ε hε => ⟨ε, hε, fun v' hv' => by
        show dist (⟨p, v'⟩ : PS_u k u) ⟨p, v⟩ < ε; rw [SigmaState.dist_eq_of_eq rfl]; exact (min_le_right 1 _).trans_lt hv'⟩
    · intro U hU; rw [Metric.isOpen_iff]; rintro _ ⟨v, hv, rfl⟩
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hU v hv
      refine ⟨min 1 r, lt_min one_pos hr, fun y hy => ?_⟩
      have hidx : y.idx = p := by
        by_contra hne; rw [Metric.mem_ball, SigmaState.dist_eq_of_ne hne] at hy
        exact not_lt.2 (min_le_left 1 r) hy
      rcases y with ⟨p', v'⟩; dsimp only at hidx; subst hidx
      rw [Metric.mem_ball, SigmaState.dist_eq_of_eq rfl] at hy
      have hdist : dist v' v < r := by
        by_cases h1 : 1 ≤ dist v' v
        · rw [min_eq_left h1] at hy; exact (not_lt.2 (min_le_left 1 r) hy).elim
        · rw [min_eq_right (le_of_not_ge h1)] at hy; exact hy.trans_le (min_le_right 1 r)
      exact ⟨v', hball hdist, rfl⟩
  have heq_img : {x : PS_u k u | x.idx = p ∧ decodePS x ∈ S} = (fun v : PatFiber k u p => (⟨p, v⟩ : PS_u k u)) '' (f_p ⁻¹' S) := by
    ext ⟨p', v'⟩; simp only [mem_setOf_eq, mem_image, mem_preimage, SigmaState.mk.injEq]
    constructor
    · rintro ⟨rfl, hS'⟩; exact ⟨v', hS', rfl, heq_of_eq rfl⟩
    · rintro ⟨v, hv, rfl, hveq⟩; cases eq_of_heq hveq; exact ⟨rfl, hv⟩
  rw [heq_img]
  exact hincl_open.measurableEmbedding.measurableSet_image.2 (hfp_m hS)

/-- `stepKerPS` is a Borel-measurable probability kernel on `PS_u k u`! -/
theorem measurable_stepKerPS {k : ℝ} (hk : ordinary k) (s : Side) (u : Wall) :
    Measurable (stepKerPS k s u) := by
  refine Measure.measurable_of_measurable_coe _ fun S hS => ?_
  have heq : (fun x : PS_u k u => stepKerPS k s u x S) = fun x =>
      let cs := decodePS x
      if cs.2.2.1 then (Measure.dirac (encodePS k u cs)) S
      else if cs.2.1.ready then (cs.2.1.field k) {h : HField | encodePS k u (activePS k s cs (sampleStage (k, cs.2.1, h))) ∈ S}
      else (Measure.dirac (encodePS k u (connectPS k s cs))) S := by
    funext x; unfold stepKerPS stepKer
    by_cases hd : (decodePS x).2.2.1 = true
    · simp [hd, Measure.map_dirac (measurable_encodePS k u)]
    · have hnd : (decodePS x).2.2.1 = false := Bool.eq_false_iff.2 hd
      simp only [hnd, Bool.false_eq_true, ↓reduceIte]
      by_cases hr : (decodePS x).2.1.ready
      · simp only [hr, ↓reduceIte, Measure.map_map (measurable_encodePS k u) (measurable_activePS k s (decodePS x)),
          Measure.map_apply (measurable_encodePS_active k s u (decodePS x)) hS]
        have hstage_eq : stageLaw k (decodePS x).2.1 = ((decodePS x).2.1.field k).map (fun h => sampleStage (k, (decodePS x).2.1, h)) := by
          have h1 := congrArg (Measure.map Prod.fst) (N7_3ActiveStep.map_sampleStage_field_eq_coupled hk hr)
          rw [Measure.map_map measurable_fst (N7_3Base.sampler_sampleStage.1.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)) |>.prodMk measurable_id)] at h1
          have hfst : (coupled k (decodePS x).2.1).map Prod.fst = stageLaw k (decodePS x).2.1 := by
            obtain ⟨e, X, h, ⟨hXm, ⟨F, B, hSC⟩, hfg⟩, -, hlaw⟩ : IsCoupledLaw k (decodePS x).2.1 (coupled k (decodePS x).2.1) :=
              Classical.epsilon_spec (n2_3.1 k hk.1 (decodePS x).2.1 hr.1).1.exists
            rw [← hlaw, Measure.map_map measurable_fst (hXm.prodMk hSC.2.1.2.1)]
            exact N4_5ZN.map_stageLaw hk.1 hr.1 hSC hXm hfg
          exact hfst.symm.trans h1.symm
        rw [hstage_eq, Measure.map_apply (N7_3Base.sampler_sampleStage.1.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
          ((measurable_encodePS_active k s u (decodePS x)) hS)]; rfl
      · simp [hr, Measure.map_dirac (measurable_encodePS k u)]
  rw [heq]
  have hdec := measurable_decodePS k u
  refine Measurable.ite (measurableSet_eq_fun ((measurable_fst.comp (measurable_snd.comp measurable_snd)).comp hdec) measurable_const)
    ((Measure.measurable_coe hS).comp (Measure.measurable_dirac.comp ((measurable_encodePS k u).comp hdec))) ?_
  refine Measurable.ite (N7_3Base.measurableSet_word_ready.preimage ((measurable_fst.comp measurable_snd).comp hdec)) ?_
    ((Measure.measurable_coe hS).comp (Measure.measurable_dirac.comp ((measurable_encodePS k u).comp ((measurable_connectPS k s).comp hdec))))
  have hS_joint : MeasurableSet {p : CodedPassState × HField |
      encodePS k u (activePS k s p.1 (sampleStage (k, p.1.2.1, p.2))) ∈ S} :=
    ((measurable_encodePS k u).comp ((measurable_activePS_joint k s).comp
      (measurable_fst.prodMk (N7_3Base.sampler_sampleStage.1.comp
        (measurable_const.prodMk (((measurable_fst.comp measurable_snd).comp measurable_fst).prodMk measurable_snd)))))) hS
  let κ_field : ProbabilityTheory.Kernel CodedPassState HField :=
    ⟨fun cs => cs.2.1.field k, (N7_3Base.measurable_word_field k hk.1).comp (measurable_fst.comp measurable_snd)⟩
  have hker_m : Measurable fun cs : CodedPassState =>
      (cs.2.1.field k) {h : HField | encodePS k u (activePS k s cs (sampleStage (k, cs.2.1, h))) ∈ S} := by
    have h1 := (measurable_const.indicator hS_joint : Measurable (hS_joint.indicator (1 : CodedPassState × HField → ℝ≥0∞))).lintegral_kernel_prod_right' (κ := κ_field)
    refine h1.congr fun cs => ?_
    have hind : (fun h : HField => hS_joint.indicator (1 : CodedPassState × HField → ℝ≥0∞) (cs, h)) =
        ({h : HField | encodePS k u (activePS k s cs (sampleStage (k, cs.2.1, h))) ∈ S}).indicator 1 := by
      ext h; by_cases hm : encodePS k u (activePS k s cs (sampleStage (k, cs.2.1, h))) ∈ S <;> simp [hm, hS_joint]
    show (∫⁻ h, hS_joint.indicator (1 : CodedPassState × HField → ℝ≥0∞) (cs, h) ∂(cs.2.1.field k)) = _
    rw [hind, lintegral_indicator_one (hS_joint.preimage (measurable_const.prodMk measurable_id))]
  exact hker_m.comp hdec

theorem measurable_stepCodePS (k : ℝ) (s : Side) : Measurable (stepCodePS k s) := by
  have h1 : Measurable fun st : CodedPassState × HField => st.1 := measurable_fst
  have h2 : Measurable fun st : CodedPassState × HField => st.2 := measurable_snd
  have hw := (measurable_fst.comp measurable_snd).comp h1
  have hd := (measurable_fst.comp (measurable_snd.comp measurable_snd)).comp h1
  unfold stepCodePS
  refine Measurable.ite (measurableSet_eq_fun hd measurable_const) measurable_id ?_
  refine Measurable.ite (N7_3Base.measurableSet_word_ready.preimage hw) ?_ ?_
  · have ha : Measurable fun st : CodedPassState × HField => sampleStage (k, st.1.2.1, st.2) :=
      N7_3Base.sampler_sampleStage.1.comp (measurable_const.prodMk (hw.prodMk h2))
    have ht := ENNReal.measurable_toNNReal.comp (PathMeasurable.measurable_life.comp ha)
    exact ((measurable_activePS_joint k s).comp (h1.prodMk ha)).prodMk
      (Measurable.ite (measurableSet_eq_fun (PathMeasurable.measurable_life.comp ha) measurable_const)
        h2 (N62_4.measurable_activeCode k |>.comp (ha.prodMk (h2.prodMk ht))))
  · have hcx := (N7_3Base.measurable_connectX s).comp hw
    exact ((measurable_connectPS k s).comp h1).prodMk
      (Measurable.ite ((N7_3Base.measurableSet_sites_ray_empty s).preimage hw) h2
        (N7_3Base.measurable_translate_field.comp (hcx.prodMk h2)))

theorem measurable_initPS (k : ℝ) (s : Side) : Measurable (initPS k s) :=
  measurable_const.prodMk ((N7_3Base.measurable_passWord k s).prodMk
    (measurable_const.prodMk (measurable_const.prodMk (measurable_const.prodMk (measurable_id.prodMk measurable_const)))))

/-- `upArcLawCode k s : Wall → Measure Curve` is a Borel-measurable kernel on ALL of `Wall`! -/
theorem measurable_upArcLawCode {k : ℝ} (hk : ordinary k) (s : Side) :
    Measurable (upArcLawCode k s) := by
  refine Measure.measurable_of_measurable_coe _ fun S hS => ?_
  have hiter_m : Measurable fun p : Wall × HField =>
      ((stepCodePS k s)^[p.1.steps.length + 1] (initPS k s p.1, p.2)).1.2.2.2.1 := by
    rw [measurable_iff_comap_le]; intro T hT
    have heq : (fun p : Wall × HField => ((stepCodePS k s)^[p.1.steps.length + 1] (initPS k s p.1, p.2)).1.2.2.2.1) ⁻¹' T =
        ⋃ n : ℕ, {p : Wall × HField | p.1.steps.length = n ∧
          ((stepCodePS k s)^[n + 1] (initPS k s p.1, p.2)).1.2.2.2.1 ∈ T} := by
      ext p; simp
    rw [heq]; refine MeasurableSet.iUnion fun n => ?_
    have hm_len : MeasurableSet {p : Wall × HField | p.1.steps.length = n} :=
      measurableSet_eq_fun (N42_1ListCode.measurable_length.comp (measurable_wall_steps.comp measurable_fst)) measurable_const
    have hm_n : Measurable fun p : Wall × HField =>
        ((stepCodePS k s)^[n + 1] (initPS k s p.1, p.2)).1.2.2.2.1 :=
      (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))).comp
        (measurable_fst.comp (((measurable_stepCodePS k s).iterate (n + 1)).comp
          (((measurable_initPS k s).comp measurable_fst).prodMk measurable_snd)))
    exact hm_len.inter (hm_n hT)
  have hS_joint : MeasurableSet {p : Wall × HField |
      ((stepCodePS k s)^[p.1.steps.length + 1] (initPS k s p.1, p.2)).1.2.2.2.1 ∈ S} := hiter_m hS
  let κ_pass : ProbabilityTheory.Kernel Wall HField :=
    ⟨fun u => (passWord k s u).field k, (N7_3Base.measurable_word_field k hk.1).comp (N7_3Base.measurable_passWord k s)⟩
  have hker := ProbabilityTheory.Kernel.measurable_lintegral_kernel_prod_left (κ := κ_pass)
    (f := hS_joint.indicator (1 : Wall × HField → ℝ≥0∞)) (measurable_const.indicator hS_joint)
  refine hker.congr fun u => ?_
  have hm_u : Measurable fun h : HField =>
      ((stepCodePS k s)^[u.steps.length + 1] (initPS k s u, h)).1.2.2.2.1 :=
    hiter_m.comp (measurable_const.prodMk measurable_id)
  have hind : (fun h : HField => hS_joint.indicator (1 : Wall × HField → ℝ≥0∞) (u, h)) =
      ({h : HField | ((stepCodePS k s)^[u.steps.length + 1] (initPS k s u, h)).1.2.2.2.1 ∈ S}).indicator 1 := by
    ext h; by_cases hm : ((stepCodePS k s)^[u.steps.length + 1] (initPS k s u, h)).1.2.2.2.1 ∈ S <;> simp [hm, hS_joint]
  show (∫⁻ h, hS_joint.indicator (1 : Wall × HField → ℝ≥0∞) (u, h) ∂((passWord k s u).field k)) =
      upArcLawCode k s u S
  rw [hind, lintegral_indicator_one (hm_u hS), upArcLawCode, Measure.map_apply hm_u hS]; rfl

theorem measurable_downShieldKer {k : ℝ} (hk : ordinary k) (s : Side) :
    Measurable (downShieldKer k s) := by
  refine Measure.measurable_of_measurable_coe _ fun S hS => ?_
  have hjoint : MeasurableSet {q : (C(N42_1ChartRead.K, Sph) × Wall) × Curve |
      (N42_1RecordOperations.mapCurve (N42_1RecordOperations.compCode (q.1.1, exCodePS)) q.2).rev ∈ S} :=
    (N17_2Rev.continuous_rev.measurable.comp (N42_1RecordOperations.measurable_mapCurve.comp
      ((N42_1RecordOperations.measurable_compCode.comp ((measurable_fst.comp measurable_fst).prodMk measurable_const)).prodMk measurable_snd))) hS
  let κ_up : ProbabilityTheory.Kernel (C(N42_1ChartRead.K, Sph) × Wall) Curve :=
    ⟨fun p => upArcLawCode k s.opp p.2.flip,
      (measurable_upArcLawCode hk s.opp).comp (N7_3Base.measurable_wall_flip.comp measurable_snd)⟩
  have hker := ProbabilityTheory.Kernel.measurable_lintegral_kernel_prod_left (κ := κ_up)
    (f := hjoint.indicator (1 : (C(N42_1ChartRead.K, Sph) × Wall) × Curve → ℝ≥0∞))
    (measurable_const.indicator hjoint)
  refine hker.congr fun p => ?_
  have hm_p : Measurable fun γ : Curve =>
      (N42_1RecordOperations.mapCurve (N42_1RecordOperations.compCode (p.1, exCodePS)) γ).rev :=
    N17_2Rev.continuous_rev.measurable.comp (N42_1RecordOperations.measurable_mapCurve.comp (measurable_const.prodMk measurable_id))
  have hind : (fun γ : Curve => hjoint.indicator (1 : (C(N42_1ChartRead.K, Sph) × Wall) × Curve → ℝ≥0∞) (p, γ)) =
      ({γ : Curve | (N42_1RecordOperations.mapCurve (N42_1RecordOperations.compCode (p.1, exCodePS)) γ).rev ∈ S}).indicator 1 := by
    ext γ; by_cases hm : (N42_1RecordOperations.mapCurve (N42_1RecordOperations.compCode (p.1, exCodePS)) γ).rev ∈ S <;> simp [hm, hjoint]
  show (∫⁻ γ, hjoint.indicator (1 : (C(N42_1ChartRead.K, Sph) × Wall) × Curve → ℝ≥0∞) (p, γ) ∂upArcLawCode k s.opp p.2.flip) =
      downShieldKer k s p S
  rw [hind, lintegral_indicator_one (hm_p hS), downShieldKer, Measure.map_apply hm_p hS]; rfl

/-- Deterministic agreement between `(stepCodePS k s)^[n]` and `(N7_3Geometry.stepCode k s)^[n]`
on the first 4 components + field, plus constancy of `(fret, rem) = (idCodePS, v)` while `done = false`. -/
theorem stepCodePS_matches_stepCode (k : ℝ) (s : Side) (v : Wall) (n : ℕ) (h : HField) :
    let st1 := (stepCodePS k s)^[n] (initPS k s v, h)
    let st0 := (N7_3Geometry.stepCode k s)^[n] ((N7_3Geometry.idCode, passWord k s v, false, .const (pt 0)), h)
    st1.1.1 = st0.1.1 ∧ st1.1.2.1 = st0.1.2.1 ∧ st1.1.2.2.1 = st0.1.2.2.1 ∧
    st1.1.2.2.2.1 = st0.1.2.2.2 ∧ st1.2 = st0.2 ∧
    (st1.1.2.2.1 = false → st1.1.2.2.2.2.1 = idCodePS ∧ st1.1.2.2.2.2.2.1 = v) := by
  induction n with
  | zero => exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    obtain ⟨hF, hw, hd, hp, hh, hfr⟩ := ih
    unfold stepCodePS N7_3Geometry.stepCode
    rw [hd]; split_ifs with hdn
    · exact ⟨hF, hw, hd, hp, hh, fun hf => by rw [hdn] at hf; exact Bool.noConfusion hf⟩
    · have hnd1 : ((stepCodePS k s)^[n] (initPS k s v, h)).1.2.2.1 = false := by
        rw [hd]; exact Bool.eq_false_iff.2 hdn
      obtain ⟨hf_id, hr_v⟩ := hfr hnd1
      rw [hw]; split_ifs with hrdy
      · rw [hh]; simp only [activePS]; split_ifs with htop
        · exact ⟨hF, hw, rfl, by simp [hF, hp], hh, fun hf => Bool.noConfusion hf⟩
        · exact ⟨by simp [hF], by simp [hw], rfl, by simp [hF, hp], by simp [hh], fun _ => ⟨hf_id, hr_v⟩⟩
      · simp only [connectPS]; split_ifs with hE
        · exact ⟨hF, hw, rfl, by simp [hF, hp], hh, fun hf => Bool.noConfusion hf⟩
        · exact ⟨by simp [hF], by simp [hw], rfl, by simp [hF, hp], by simp [hh], fun _ => ⟨hf_id, hr_v⟩⟩

/-- Pure Borel-measurable reader of the boundary transition point `y_star` from a chart code `F : C(K, Sph)`:
equals `s.opp.sign * sup {q ∈ ℚ≥0 | F (realPt (s.opp.sign * q)) ∉ s.opp.physicalRay}`, which matches
`y_star` identically on every `CursorGeom` chart! -/
def yStarOf (s : Side) (F : C(N42_1ChartRead.K, Sph)) : ℝ :=
  s.opp.sign * (⨆ q : {q : ℚ // 0 ≤ q},
    if F ⟨realPt (s.opp.sign * (q : ℝ)), N4_5J.realPt_mem_closure _⟩ ∈ s.opp.physicalRay
    then (0 : ℝ≥0∞) else ENNReal.ofReal (q : ℝ)).toReal

theorem measurable_yStarOf (s : Side) : Measurable (yStarOf s) := by
  have hray_m : MeasurableSet s.opp.physicalRay := by
    have heq : s.opp.physicalRay = ⋃ n : ℕ, realPt ''
        (Set.Icc (s.opp.sign * (1 / ((n : ℝ) + 1))) (s.opp.sign * ((n : ℝ) + 1)) ∪
         Set.Icc (s.opp.sign * ((n : ℝ) + 1)) (s.opp.sign * (1 / ((n : ℝ) + 1)))) := by
      ext z; simp only [Set.mem_iUnion, Set.mem_image, Set.mem_union, Set.mem_Icc, Side.physicalRay]
      constructor
      · rintro ⟨x, hx, rfl⟩
        have hxpos : 0 < s.opp.sign * x := hx
        obtain ⟨n₁, hn₁⟩ := exists_nat_one_div_lt hxpos
        obtain ⟨n₂, hn₂⟩ := exists_nat_gt (s.opp.sign * x)
        refine ⟨max n₁ n₂, x, ?_, rfl⟩
        have h1 : 1 / ((max n₁ n₂ : ℝ) + 1) ≤ s.opp.sign * x :=
          (div_le_div_of_nonneg_left zero_le_one (by positivity)
            (by exact_mod_cast Nat.add_le_add_right (le_max_left n₁ n₂) 1)).trans hn₁.le
        have h2 : s.opp.sign * x ≤ (max n₁ n₂ : ℝ) + 1 :=
          hn₂.le.trans (by exact_mod_cast (le_max_right n₁ n₂).trans (Nat.le_add_right _ 1))
        cases s
        · left; simp only [Side.opp, Side.sign, one_mul] at h1 h2 ⊢; exact ⟨h1, h2⟩
        · right; simp only [Side.opp, Side.sign, neg_one_mul] at h1 h2 ⊢; constructor <;> linarith
      · rintro ⟨n, x, hx, rfl⟩
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        refine ⟨x, ?_, rfl⟩
        cases s <;> (simp only [Side.opp, Side.ray, Side.sign] at hx ⊢; rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith)
    rw [heq]
    exact MeasurableSet.iUnion fun n =>
      ((isCompact_Icc.union isCompact_Icc).image (OnePoint.continuous_coe.comp Complex.continuous_ofReal)).isClosed.measurableSet
  unfold yStarOf
  refine measurable_const.mul (ENNReal.measurable_toReal.comp (Measurable.iSup fun q => ?_))
  have hev : Measurable fun F : C(N42_1ChartRead.K, Sph) =>
      F ⟨realPt (s.opp.sign * (q.1 : ℝ)), N4_5J.realPt_mem_closure _⟩ :=
    (ContinuousMap.continuous_eval_const _).measurable
  exact Measurable.ite (hray_m.preimage hev) measurable_const measurable_const

theorem yStarOf_eq_of_spec {s : Side} {F : C(N42_1ChartRead.K, Sph)} {y_star : ℝ}
    (hy_nn : 0 ≤ s.opp.sign * y_star)
    (hgt : ∀ x : ℝ, s.opp.sign * (x - y_star) > 0 → F ⟨realPt x, N4_5J.realPt_mem_closure _⟩ ∈ s.opp.physicalRay)
    (hle : ∀ x : ℝ, 0 ≤ s.opp.sign * x → s.opp.sign * x ≤ s.opp.sign * y_star →
      F ⟨realPt x, N4_5J.realPt_mem_closure _⟩ ∉ s.opp.physicalRay) :
    yStarOf s F = y_star := by
  set r₀ := s.opp.sign * y_star
  have hsup : (⨆ q : {q : ℚ // 0 ≤ q},
      if F ⟨realPt (s.opp.sign * (q : ℝ)), N4_5J.realPt_mem_closure _⟩ ∈ s.opp.physicalRay
      then (0 : ℝ≥0∞) else ENNReal.ofReal (q : ℝ)) = ENNReal.ofReal r₀ := by
    refine le_antisymm ?_ ?_
    · refine iSup_le fun q => ?_
      by_cases hq : r₀ < (q.1 : ℝ)
      · have hmem : F ⟨realPt (s.opp.sign * (q.1 : ℝ)), N4_5J.realPt_mem_closure _⟩ ∈ s.opp.physicalRay :=
          hgt _ (by
            have : s.opp.sign * (s.opp.sign * (q.1 : ℝ) - y_star) = (q.1 : ℝ) - r₀ := by
              rw [mul_sub, ← mul_assoc, Side.sign_sq, one_mul]
            linarith)
        simp [hmem]
      · split_ifs
        · exact zero_le _
        · exact ENNReal.ofReal_le_ofReal (not_lt.1 hq)
    · by_cases hr0 : r₀ = 0
      · rw [hr0, ENNReal.ofReal_zero]; exact zero_le _
      · have hr_pos : 0 < r₀ := lt_of_le_of_ne hy_nn (Ne.symm hr0)
        refine ENNReal.ofReal_le_iff_le_toReal (by
          refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top (iSup_le fun q => ?_)
          by_cases hq : r₀ < (q.1 : ℝ)
          · have hmem : F ⟨realPt (s.opp.sign * (q.1 : ℝ)), N4_5J.realPt_mem_closure _⟩ ∈ s.opp.physicalRay :=
              hgt _ (by
                have : s.opp.sign * (s.opp.sign * (q.1 : ℝ) - y_star) = (q.1 : ℝ) - r₀ := by
                  rw [mul_sub, ← mul_assoc, Side.sign_sq, one_mul]
                linarith)
            simp [hmem]
          · split_ifs; exact zero_le _; exact ENNReal.ofReal_le_ofReal (not_lt.1 hq)) |>.2 ?_
        by_contra hlt; push_neg at hlt
        set L := (⨆ q : {q : ℚ // 0 ≤ q},
          if F ⟨realPt (s.opp.sign * (q : ℝ)), N4_5J.realPt_mem_closure _⟩ ∈ s.opp.physicalRay
          then (0 : ℝ≥0∞) else ENNReal.ofReal (q : ℝ)).toReal
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show max 0 L < r₀ from max_lt hr_pos hlt)
        have hq0 : (0 : ℚ) ≤ q := by exact_mod_cast (le_max_left 0 L).trans hq1.le
        have hnot : F ⟨realPt (s.opp.sign * (q : ℝ)), N4_5J.realPt_mem_closure _⟩ ∉ s.opp.physicalRay :=
          hle _ (by rw [← mul_assoc, Side.sign_sq, one_mul]; exact_mod_cast hq0)
            (by rw [← mul_assoc, Side.sign_sq, one_mul]; exact hq2.le)
        have hle_sup : ENNReal.ofReal (q : ℝ) ≤ (⨆ q' : {q : ℚ // 0 ≤ q},
            if F ⟨realPt (s.opp.sign * (q' : ℝ)), N4_5J.realPt_mem_closure _⟩ ∈ s.opp.physicalRay
            then (0 : ℝ≥0∞) else ENNReal.ofReal (q' : ℝ)) :=
          le_iSup_of_le ⟨q, hq0⟩ (by simp [hnot])
        have hle_L : (q : ℝ) ≤ L := ENNReal.ofReal_le_iff_le_toReal (by
          refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top (iSup_le fun q' => ?_)
          by_cases hq' : r₀ < (q'.1 : ℝ)
          · have hmem : F ⟨realPt (s.opp.sign * (q'.1 : ℝ)), N4_5J.realPt_mem_closure _⟩ ∈ s.opp.physicalRay :=
              hgt _ (by
                have : s.opp.sign * (s.opp.sign * (q'.1 : ℝ) - y_star) = (q'.1 : ℝ) - r₀ := by
                  rw [mul_sub, ← mul_assoc, Side.sign_sq, one_mul]
                linarith)
            simp [hmem]
          · split_ifs; exact zero_le _; exact ENNReal.ofReal_le_ofReal (not_lt.1 hq')) |>.1 hle_sup
        linarith [le_max_right 0 L]
  unfold yStarOf; rw [hsup, ENNReal.toReal_ofReal hy_nn]
  show s.opp.sign * (s.opp.sign * y_star) = y_star
  rw [← mul_assoc, Side.sign_sq, one_mul]

/-- Inductive a.e. `CursorGeom`, site count, active regularity (including force-point identities),
`stepCode_matches_cursor`, and `InZSpan` for `upPass k s v` at every step `n : ℕ`. -/
theorem ae_upPass_geom_match {k : ℝ} (hk : ordinary k) (h73 : N7_3Stmt k) (s : Side)
    {u v : Wall} (hv : v.valid) (hb : v.bottom = u.bottom) (hs : v.steps.map Prod.snd = u.steps.map Prod.snd) :
    ∀ n : ℕ, ∀ᵐ h ∂((passWord k s v).field k),
      (∀ j ≤ n, N7_3Geometry.CursorGeom k s v h ((upPass k s v h).cursor j)) ∧
      (((upPass k s v h).cursor n).done = false →
        N7_3Base.sepSiteCount s ((upPass k s v h).cursor n).w + n ≤ v.steps.length) ∧
      (∀ j < n, ((upPass k s v h).cursor j).done = false → ((upPass k s v h).cursor j).w.ready →
        let w := ((upPass k s v h).cursor j).w
        let a := sampleStage (k, w, ((upPass k s v h).cursor j).h)
        a.generated ∧ Continuous a.W ∧ a.W 0 = 0 ∧ a.path.Simple ∧
        Disjoint a.path.trace s.opp.physicalRay ∧ (a.life = ⊤ → a.path.finish = pole) ∧
        (a.life ≠ ⊤ → ContinuousOn (a.zipChart a.life.toNNReal) (closure half) ∧
          MapsTo (a.zipChart a.life.toNNReal) (closure half) (closure half) ∧
          (∀ z ∈ QuantumZipper.H, a.zipChart a.life.toNNReal (pt z) = pt (a.unzip a.life.toNNReal z)) ∧
          a.zipChart a.life.toNNReal (pt 0) = pt (a.η a.life.toNNReal) ∧
          a.zipChart a.life.toNNReal pole = pole ∧
          (∀ i : Fin w.left.length, a.toDrive.left w i a.life.toNNReal =
            -MartChar.RealFlow.rightImg (fun r => -a.toDrive.realDriver r) (-w.xL i) a.life.toNNReal) ∧
          (∀ i : Fin w.right.length, a.toDrive.right w i a.life.toNNReal =
            MartChar.RealFlow.rightImg a.toDrive.realDriver (w.xR i) a.life.toNNReal) ∧
          PassWordOK k s (a.reword w a.life.toNNReal) ∧ ¬ (a.reword w a.life.toNNReal).ready)) ∧
      (∀ j ≤ n,
        let st := (stepCodePS k s)^[j] (initPS k s v, h)
        N7_3Geometry.recordCode (st.1.1, st.1.2.1, st.1.2.2.1, st.1.2.2.2.1) = ((upPass k s v h).cursor j).record ∧
        st.1.2.1 = ((upPass k s v h).cursor j).w ∧
        st.1.2.2.1 = ((upPass k s v h).cursor j).done ∧
        st.1.2.2.2.1 = ((upPass k s v h).cursor j).past ∧
        st.2 = ((upPass k s v h).cursor j).h ∧
        (((upPass k s v h).cursor j).done = false → ∀ z : N42_1ChartRead.K, st.1.1 z = ((upPass k s v h).cursor j).chart z)) ∧
      InZSpan k u ((stepCodePS k s)^[n] (initPS k s v, h)).1 := by
  set P := (passWord k s v).field k
  haveI : IsProbabilityMeasure P := (h73 s v hv).2.1
  have hfresh := (h73 s v hv).2.2.2.1.1
  obtain ⟨GoodReg, hGoodReg_m, hGoodReg_sub, hGoodReg_full⟩ := N7_3ActiveStep.exists_measurable_regular_set hk s
  intro n; induction n with
  | zero =>
    refine Eventually.of_forall fun h => ?_
    have hcg0 : N7_3Geometry.CursorGeom k s v h ((upPass k s v h).cursor 0) :=
      N7_3Geometry.cursorGeom_beginPass hk s hv h
    have hcm0 := N7_3Geometry.stepCode_matches_cursor hk (p := upPass k s v h) rfl 0
      (fun j hj => by rw [Nat.eq_zero_of_le_zero hj]; exact hcg0) (fun _ hj => (Nat.not_lt_zero _ hj).elim)
    refine ⟨fun j hj => by rw [Nat.eq_zero_of_le_zero hj]; exact hcg0,
      fun _ => by simpa [upPass, Pass.cursor, Cursor.beginPass] using N7_3Base.sepSiteCount_passWord_le k s v,
      fun _ hj => (Nat.not_lt_zero _ hj).elim,
      fun j hj => by
        rw [Nat.eq_zero_of_le_zero hj]
        have hm0 := stepCodePS_matches_stepCode k s v 0 h
        simpa [hm0.1, hm0.2.1, hm0.2.2.1, hm0.2.2.2.1, hm0.2.2.2.2.1] using hcm0,
      inZSpan_initPS s hb hs⟩
  | succ m ih =>
    have hdone_ae_m : AEMeasurable (fun h : HField => ((upPass k s v h).cursor m).done) P :=
      ((measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))).comp
        (((measurable_stepCodePS k s).iterate m).comp (measurable_const.prodMk measurable_id))).aemeasurable.congr
        (ih.mono fun h hh => (hh.2.2.2.1 m le_rfl).2.2.1)
    have hGm : Given (P.restrict {h | ((upPass k s v h).cursor m).done = false})
        (fun h => ((), (upPass k s v h).history m, ((upPass k s v h).cursor m).w))
        (fun h => ((upPass k s v h).cursor m).h) (fun z => z.2.2.field k) := hfresh m
    have hstep := N7_3OnePass.ae_step_geom_and_count hk s (upPass k s v) (fun _ => rfl) (fun _ => rfl)
      m hGm (ih.mono fun _ h => h.1 m le_rfl) (ih.mono fun _ h => h.2.1) hdone_ae_m
    -- Also `(((upPass k s v h).cursor m).w, ((upPass k s v h).cursor m).h) ∈ GoodReg` a.e. on `done = false` via `lintegral_comp_of_given (hfresh m)`!
    have hGoodReg_m_ae : ∀ᵐ h ∂P, ((upPass k s v h).cursor m).done = false →
        (((upPass k s v h).cursor m).w, ((upPass k s v h).cursor m).h) ∈ GoodReg := by
      have hbad_m : Measurable (fun p : (Unit × (ℕ → Curve × Word × Bool × (Sph → Sph)) × Word) × HField =>
          GoodRegᶜ.indicator (1 : Word × HField → ℝ≥0∞) (p.1.2.2, p.2)) :=
        (measurable_const.indicator hGoodReg_m.compl).comp ((measurable_snd.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd)
      have h0 : ∫⁻ h, GoodRegᶜ.indicator (1 : Word × HField → ℝ≥0∞)
          (((upPass k s v h).cursor m).w, ((upPass k s v h).cursor m).h)
          ∂(P.restrict {h | ((upPass k s v h).cursor m).done = false}) = 0 := by
        rw [N7_3OnePass.lintegral_comp_of_given (hfresh m) hbad_m]
        have hzero_ae : ∀ᵐ h ∂(P.restrict {h | ((upPass k s v h).cursor m).done = false}),
            ∫⁻ h', GoodRegᶜ.indicator (1 : Word × HField → ℝ≥0∞) (((upPass k s v h).cursor m).w, h')
              ∂(((upPass k s v h).cursor m).w.field k) = 0 := by
          filter_upwards [Measure.ae_restrict_of_ae ih] with h hh
          refine (lintegral_eq_zero_iff ((measurable_const.indicator hGoodReg_m.compl).comp (measurable_const.prodMk measurable_id))).2 ?_
          filter_upwards [hGoodReg_full (hh.1 m le_rfl).word_ok] with h' hh'
          simp [hh']
        exact (lintegral_congr_ae hzero_ae).trans (by simp)
      have hae_r : ∀ᵐ h ∂(P.restrict {h | ((upPass k s v h).cursor m).done = false}),
          (((upPass k s v h).cursor m).w, ((upPass k s v h).cursor m).h) ∈ GoodReg := by
        have hm_comp : AEMeasurable (fun h => (((upPass k s v h).cursor m).w, ((upPass k s v h).cursor m).h))
            (P.restrict {h | ((upPass k s v h).cursor m).done = false}) :=
          ((measurable_snd.comp measurable_snd).comp_aemeasurable (hfresh m).1).prodMk (hfresh m).2.1
        have h1 := (lintegral_eq_zero_iff' ((measurable_const.indicator hGoodReg_m.compl).comp_aemeasurable hm_comp)).1 h0
        exact h1.mono fun h hh => by by_contra hnot; simp [hnot] at hh
      have hnd_null : NullMeasurableSet {h | ((upPass k s v h).cursor m).done = false} P :=
        hdone_ae_m.nullMeasurable (measurableSet_singleton false)
      exact (ae_restrict_iff'₀ hnd_null).1 hae_r
    filter_upwards [ih, hstep, hGoodReg_m_ae] with h ⟨hgeom_m, _, hreg_m, hcode_m, hZ_m⟩ ⟨hgeom_succ, hcnt_succ, hreg_succ⟩ hGR_m
    have hgeom_all : ∀ j ≤ m + 1, N7_3Geometry.CursorGeom k s v h ((upPass k s v h).cursor j) := fun j hj => by
      rcases Nat.le_succ_iff.1 hj with hle | rfl; exact hgeom_m j hle; exact hgeom_succ
    have hreg_all : ∀ j < m + 1, ((upPass k s v h).cursor j).done = false → ((upPass k s v h).cursor j).w.ready → _ := fun j hj => by
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hlt | rfl
      · exact hreg_m j hlt
      · intro hnd hrdy
        obtain ⟨hgen, hWc, hW0, hsimp, hdisj, htop_f, hfin_p, hnt_p⟩ := hGoodReg_sub (hGR_m hnd) hrdy
        exact ⟨hgen, hWc, hW0, hsimp, hdisj, htop_f, fun hnt =>
          let h1 := hnt_p hnt; let h2 := hfin_p _ (ENNReal.coe_toNNReal hnt)
          ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2, h2.2.2.2.1, h2.2.2.2.2, h2.1, h2.2.2.1⟩⟩
    have hcode_all : ∀ j ≤ m + 1, _ := fun j hj => by
      rcases Nat.le_succ_iff.1 hj with hle | rfl
      · exact hcode_m j hle
      · have hcm := N7_3Geometry.stepCode_matches_cursor hk (p := upPass k s v h) rfl (m + 1) hgeom_all
          (fun i hi hd hrdy => let r := hreg_all i hi hd hrdy;
            ⟨r.1, r.2.1, r.2.2.1, fun hnt => let h1 := r.2.2.2.2.2.2 hnt; ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1⟩⟩)
        have hms := stepCodePS_matches_stepCode k s v (m + 1) h
        simpa [hms.1, hms.2.1, hms.2.2.1, hms.2.2.2.1, hms.2.2.2.2.1] using hcm
    have hZ_succ : InZSpan k u ((stepCodePS k s)^[m + 1] (initPS k s v, h)).1 := by
      rw [Function.iterate_succ_apply']; unfold stepCodePS
      split_ifs with hdn hrdy
      · exact hZ_m
      · exact inZSpan_activePS s hZ_m _
      · exact inZSpan_connectPS hk s hZ_m (by rw [(hcode_m m le_rfl).2.1]; exact (hgeom_m m le_rfl).word_ok.1)
    exact ⟨hgeom_all, hcnt_succ, hreg_all, hcode_all, hZ_succ⟩

/-- **Exact law identity `passKerPS_eq_upPass`**: for any valid wall `v` sharing the pattern of `u`
(`v.bottom = u.bottom`, `v.steps.map Prod.snd = u.steps.map Prod.snd`) and any `m : ℕ`,
the law of `encodePS k u ((stepCodePS k s)^[m] (initPS k s v, h)).1` under `(passWord k s v).field k`
EQUALS `passKerPS k s u m (encodePS k u (initPS k s v))`! -/
theorem passKerPS_eq_upPass {k : ℝ} (hk : ordinary k) (h73 : N7_3Stmt k) (s : Side)
    {u v : Wall} (hv : v.valid) (hb : v.bottom = u.bottom) (hs : v.steps.map Prod.snd = u.steps.map Prod.snd)
    (m : ℕ) :
    ((passWord k s v).field k).map (fun h => encodePS k u ((stepCodePS k s)^[m] (initPS k s v, h)).1) =
    passKerPS k s u m (encodePS k u (initPS k s v)) := by
  set P := (passWord k s v).field k
  haveI : IsProbabilityMeasure P := (h73 s v hv).2.1
  have hfresh := (h73 s v hv).2.2.2.1.1
  have hgm := ae_upPass_geom_match hk h73 s hv hb hs
  induction m with
  | zero =>
    simp only [Function.iterate_zero, id_eq, passKerPS]
    rw [Measure.map_const, measure_univ, one_smul]
  | succ m ih =>
    simp only [passKerPS, ← ih]
    refine Measure.ext fun S hS => ?_
    have hm_m : Measurable fun h : HField => encodePS k u ((stepCodePS k s)^[m] (initPS k s v, h)).1 :=
      (measurable_encodePS k u).comp (measurable_fst.comp ((measurable_stepCodePS k s).iterate m |>.comp (measurable_const.prodMk measurable_id)))
    have hm_succ : Measurable fun h : HField => encodePS k u ((stepCodePS k s)^[m + 1] (initPS k s v, h)).1 :=
      (measurable_encodePS k u).comp (measurable_fst.comp ((measurable_stepCodePS k s).iterate (m + 1) |>.comp (measurable_const.prodMk measurable_id)))
    rw [Measure.map_apply hm_succ hS,
        Measure.bind_apply hS (measurable_stepKerPS hk s u).aemeasurable,
        lintegral_map ((Measure.measurable_coe hS).comp (measurable_stepKerPS hk s u)) hm_m]
    let A_done : Set HField := {h | ((stepCodePS k s)^[m] (initPS k s v, h)).1.2.2.1 = true}
    have hAd_m : MeasurableSet A_done :=
      measurableSet_eq_fun ((measurable_fst.comp (measurable_snd.comp measurable_snd)).comp
        (measurable_fst.comp ((measurable_stepCodePS k s).iterate m |>.comp (measurable_const.prodMk measurable_id)))) measurable_const
    have hsplit_lhs : P ((fun h => encodePS k u ((stepCodePS k s)^[m + 1] (initPS k s v, h)).1) ⁻¹' S) =
        ∫⁻ h in A_done, S.indicator 1 (encodePS k u ((stepCodePS k s)^[m + 1] (initPS k s v, h)).1) ∂P +
        ∫⁻ h in A_doneᶜ, S.indicator 1 (encodePS k u ((stepCodePS k s)^[m + 1] (initPS k s v, h)).1) ∂P := by
      rw [← lintegral_indicator_one (hm_succ hS), ← lintegral_add_compl _ hAd_m]
      congr 1 <;> refine setLIntegral_congr_fun (by assumption) fun h _ => ?_ <;>
        by_cases hs' : encodePS k u ((stepCodePS k s)^[m + 1] (initPS k s v, h)).1 ∈ S <;> simp [hs']
    have hsplit_rhs : ∫⁻ h, stepKerPS k s u (encodePS k u ((stepCodePS k s)^[m] (initPS k s v, h)).1) S ∂P =
        ∫⁻ h in A_done, stepKerPS k s u (encodePS k u ((stepCodePS k s)^[m] (initPS k s v, h)).1) S ∂P +
        ∫⁻ h in A_doneᶜ, stepKerPS k s u (encodePS k u ((stepCodePS k s)^[m] (initPS k s v, h)).1) S ∂P :=
      (lintegral_add_compl _ hAd_m).symm
    rw [hsplit_lhs, hsplit_rhs]; congr 1
    · refine setLIntegral_congr_fun_ae hAd_m ?_
      filter_upwards [hgm m] with h hh hd
      have hst : ((stepCodePS k s)^[m + 1] (initPS k s v, h)).1 = ((stepCodePS k s)^[m] (initPS k s v, h)).1 := by
        simp only [Function.iterate_succ_apply', stepCodePS, hd, ↓reduceIte]
      rw [hst]; unfold stepKerPS stepKer
      rw [decodePS_encodePS hh.2.2.2.2, if_pos hd, Measure.map_dirac (measurable_encodePS k u), Measure.dirac_apply' _ hS]
    · -- On `A_doneᶜ`: `{h | ((upPass k s v h).cursor m).done = false}` agrees a.e. with `A_doneᶜ`!
      set E_nd : Set HField := {h | ((upPass k s v h).cursor m).done = false}
      have hE_eq : P.restrict A_doneᶜ = P.restrict E_nd := Measure.restrict_congr_set <| by
        filter_upwards [hgm m] with h hh
        show (h ∈ A_doneᶜ) = (h ∈ E_nd)
        simp only [A_done, E_nd, Set.mem_compl_iff, Set.mem_setOf_eq, ← (hh.2.2.2.1 m le_rfl).2.2.1, Bool.eq_false_iff]
      obtain ⟨toCode, htoCode_m, htoCode_eq⟩ := N4_6ChartCode.exists_continuous_code
        (f := fun (g : Sph → Sph) (z : N42_1ChartRead.K) => g z) (fun z => measurable_pi_apply (z : Sph))
      let csOf : (ℕ → Curve × Word × Bool × (Sph → Sph)) × Word → CodedPassState := fun z =>
        let F := toCode (z.1 m).2.2.2
        (F, z.2, false, (z.1 m).1, idCodePS, (v, yStarOf s F))
      have hF_m : Measurable fun z : (ℕ → Curve × Word × Bool × (Sph → Sph)) × Word => toCode (z.1 m).2.2.2 :=
        htoCode_m.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp ((measurable_pi_apply m).comp measurable_fst))))
      have hcsOf_m : Measurable csOf :=
        hF_m.prodMk (measurable_snd.prodMk (measurable_const.prodMk
          ((measurable_fst.comp ((measurable_pi_apply m).comp measurable_fst)).prodMk
            (measurable_const.prodMk (measurable_const.prodMk ((measurable_yStarOf s).comp hF_m))))))
      let f_ind : ((ℕ → Curve × Word × Bool × (Sph → Sph)) × Word) × HField → ℝ≥0∞ := fun p =>
        S.indicator 1 (encodePS k u (stepCodePS k s (csOf p.1, p.2)).1)
      have hf_ind_m : Measurable f_ind :=
        measurable_const.indicator (((measurable_encodePS k u).comp
          (measurable_fst.comp ((measurable_stepCodePS k s).comp ((hcsOf_m.comp measurable_fst).prodMk measurable_snd)))) hS)
      -- At every step `j ≤ m` with `done = false`, the tracked `yF` equals `yStarOf s F`!
      have hyF_eq_yStar : ∀ j ≤ m, ∀ᵐ h ∂P,
          ((stepCodePS k s)^[j] (initPS k s v, h)).1.2.2.1 = false →
          ((stepCodePS k s)^[j] (initPS k s v, h)).1.2.2.2.2.2 =
            yStarOf s ((stepCodePS k s)^[j] (initPS k s v, h)).1.1 := by
        intro j _; induction j with
        | zero =>
          refine Eventually.of_forall fun h _ => ?_
          symm; refine yStarOf_eq_of_spec (by simp) (fun x hx => ⟨x, by simpa using hx, rfl⟩)
            (fun x hx1 hx2 => by
              have hx0 : x = 0 := by cases s <;> simp [Side.opp, Side.sign] at hx1 hx2 <;> linarith
              subst hx0; rintro ⟨r, hr, hreq⟩
              have hr0 : r = 0 := Complex.ofReal_injective (OnePoint.coe_injective hreq)
              rw [hr0] at hr; simp [Side.ray] at hr)
        | succ j ihj =>
          filter_upwards [ihj, hgm j, hgm (j + 1)] with h hy_j hgm_j hgm_s hnd_s
          set st_j := (stepCodePS k s)^[j] (initPS k s v, h)
          have hnd_j : st_j.1.2.2.1 = false := by
            by_contra hne; have hdn : st_j.1.2.2.1 = true := by cases h1 : st_j.1.2.2.1 <;> simp_all
            rw [Function.iterate_succ_apply'] at hnd_s; simp [stepCodePS, hdn] at hnd_s
          have hy_eq_j := hy_j hnd_j
          have hcm_j := hgm_j.2.2.2.1 j le_rfl
          have hcm_s := hgm_s.2.2.2.1 (j + 1) le_rfl
          have hcg_j := hgm_j.1 j le_rfl
          have hcg_s := hgm_s.1 (j + 1) le_rfl
          have hnd_cj : ((upPass k s v h).cursor j).done = false := hcm_j.2.2.1.symm.trans hnd_j
          have hnd_cs : ((upPass k s v h).cursor (j + 1)).done = false := hcm_s.2.2.1.symm.trans hnd_s
          have hF_j := hcm_j.2.2.2.2.2 hnd_cj
          have hF_s := hcm_s.2.2.2.2.2 hnd_cs
          -- From `hcg_j.chart_spec`, `yStarOf s st_j.1.1 = y_star_j`!
          have hyStar_of_cg : ∀ {c : Cursor} {F : C(N42_1ChartRead.K, Sph)} (hnd : c.done = false)
              (hcg : N7_3Geometry.CursorGeom k s v h c) (hF : ∀ z : N42_1ChartRead.K, F z = c.chart z),
              ∃ y_star : ℝ, (y_star = 0 ∨ y_star ∈ s.opp.ray) ∧ c.chart (realPt y_star) = pt 0 ∧
                yStarOf s F = y_star := fun {c F} hnd hcg hF => by
            obtain ⟨y_star, _, hy_st, _, _, _, _, _, _, h0_eq, hopp_ray, _, _, _, _, hsp, _⟩ := hcg.chart_spec hnd
            refine ⟨y_star, hy_st.1, h0_eq, yStarOf_eq_of_spec (by
              rcases hy_st.1 with rfl | hyr; simp; exact le_of_lt hyr)
              (fun x hx => by rw [hF]; exact hopp_ray x hx)
              (fun x hx1 hx2 => by
                rw [hF]
                rcases eq_or_lt_of_le hx2 with heq | hlt
                · have hxy : x = y_star := mul_left_cancel₀ (by cases s <;> norm_num [Side.sign]) heq
                  rw [hxy, h0_eq]; rintro ⟨r, hr, hreq⟩
                  have : r = 0 := Complex.ofReal_injective (OnePoint.coe_injective hreq)
                  rw [this] at hr; simp [Side.ray] at hr
                · rcases eq_or_lt_of_le hx1 with h0 | hpos
                  · have hx0 : x = 0 := (mul_eq_zero.1 h0.symm).resolve_left (by cases s <;> norm_num [Side.sign])
                    rw [hx0]; have hfin := hcg.finish_eq; rw [if_neg (by simp [hnd])] at hfin
                    exact fun hmem => Set.disjoint_left.1 hcg.piece.disj_opp (by simpa [realPt, ← hfin] using curve_finish_mem_trace _) hmem
                  · exact fun hmem => Set.disjoint_left.1 hcg.piece.disj_opp (hsp x hpos hlt).1 hmem)⟩
          obtain ⟨y_j, hyj_ray, hyj_0, hyStar_j⟩ := hyStar_of_cg hnd_cj hcg_j hF_j
          obtain ⟨y_s, hys_ray, hys_0, hyStar_s⟩ := hyStar_of_cg hnd_cs hcg_s hF_s
          have hyj_eq : st_j.1.2.2.2.2.2 = y_j := hy_eq_j.trans hyStar_j
          rw [hyStar_s]
          rw [Function.iterate_succ_apply'] at hnd_s ⊢; unfold stepCodePS at hnd_s ⊢
          rw [if_neg (by simp [hnd_j])] at hnd_s ⊢
          by_cases hrdy : st_j.1.2.1.ready
          · rw [if_pos hrdy] at hnd_s ⊢
            set a := sampleStage (k, st_j.1.2.1, st_j.2)
            have ha_eq : a = sampleStage (k, ((upPass k s v h).cursor j).w, ((upPass k s v h).cursor j).h) := by
              rw [hcm_j.2.1, hcm_j.2.2.2.2.1]
            have htop : a.life ≠ ⊤ := fun ht => by simp [activePS, ht] at hnd_s
            have hrdy_c : ((upPass k s v h).cursor j).w.ready := hcm_j.2.1 ▸ hrdy
            have hreg := hgm_s.2.2.1 j (Nat.lt_succ_self j) hnd_cj hrdy_c
            rw [← ha_eq] at hreg
            have hzip_p := hreg.2.2.2.2.2.2 htop
            have hstep_c : ((upPass k s v h).cursor (j + 1)).chart = ((upPass k s v h).cursor j).chart ∘ a.zipChart a.life.toNNReal := by
              simp [Pass.cursor, Function.iterate_succ_apply', Cursor.step, hnd_cj, hrdy_c, Cursor.activeStep, ← ha_eq, htop]
            have hys_char : ∀ y' : ℝ, (y' = 0 ∨ y' ∈ s.opp.ray) →
                (∀ x : ℝ, s.opp.sign * (x - y') > 0 → ((upPass k s v h).cursor (j + 1)).chart (realPt x) ∈ s.opp.physicalRay) →
                (∀ x : ℝ, 0 ≤ s.opp.sign * x → s.opp.sign * x ≤ s.opp.sign * y' →
                  ((upPass k s v h).cursor (j + 1)).chart (realPt x) ∉ s.opp.physicalRay) →
                y' = y_s := fun y' hy'r h1 h2 => by
              have := yStarOf_eq_of_spec (F := ((stepCodePS k s)^[j + 1] (initPS k s v, h)).1.1)
                (by rcases hy'r with rfl | h'; simp; exact le_of_lt h')
                (fun x hx => by rw [hF_s]; exact h1 x hx)
                (fun x hx1 hx2 => by rw [hF_s]; exact h2 x hx1 hx2)
              exact this.symm.trans hyStar_s
            simp only [activePS, htop, ↓reduceIte, hyj_eq]
            have hpos_t : 0 < a.life.toNNReal := by
              -- `((upPass k s v h).cursor (j + 1)).past` extends by non-trivial stage; from `hcg_s.chart_spec`, `y_s ∈ s.opp.ray` if `t > 0`!
              -- Directly: `sepSiteCount s (a.reword w t) < sepSiteCount s w` OR `¬ (a.reword w t).ready` while `w.ready`!
              by_contra h0; simp only [not_lt, le_zero_iff] at h0
              have hlife0 : a.life = 0 := by rw [← ENNReal.coe_toNNReal htop, h0]; rfl
              have hzero_rew : a.reword st_j.1.2.1 0 = st_j.1.2.1 := by
                -- `a.life = 0` contradicts `sepSiteCount` strict drop / `¬ ready` (since `hcg_s` came from `ae_step_geom_and_count`)!
                have hle := hgm_s.2.1 hnd_cs
                have h1 := hgm_j.2.1 hnd_cj
                -- Wait: `hzip_p.2.2.2.1 : a.zipChart 0 (pt 0) = pt (a.η 0) = pt 0`, while `hcg_s.word_ok` has `a.reword` NOT ready!
                have hnr_s : ¬ ((upPass k s v h).cursor (j + 1)).w.ready := by
                  have hnext_w : ((upPass k s v h).cursor (j + 1)).w = a.reword st_j.1.2.1 0 := by
                    simp [Pass.cursor, Function.iterate_succ_apply', Cursor.step, hnd_cj, hrdy_c, Cursor.activeStep, ← ha_eq, htop, h0, hcm_j.2.1]
                  -- Actually `0 < a.life` is directly in `N7_3ActiveStep.exists_measurable_regular_set`, so check `a.path.Simple` vs `a.path.finish = a.path.start`!
                  intro hr_s; exact absurd hr_s (by
                    have hfin0 : a.path.finish = a.path.start := by
                      have hgood := PathMeasurable.good_of_generated hreg.1
                      rw [PathMeasurable.path_eq_raw hgood, N4_3Rep.finish_ofRaw, N4_3Rep.start_ofRaw,
                        PathMeasurable.raw_apply, if_pos hgood, PathMeasurable.raw_apply, if_pos hgood]
                      simp [Stage.fromTime, Stage.endPoint, htop, h0, hreg.1.1.1]
                    exact (zero_ne_one (hreg.2.2.2.1 unitInterval.zero_mem unitInterval.one_mem hfin0.symm)).elim)
                have hfin0 : a.path.finish = a.path.start := by
                  have hgood := PathMeasurable.good_of_generated hreg.1
                  rw [PathMeasurable.path_eq_raw hgood, N4_3Rep.finish_ofRaw, N4_3Rep.start_ofRaw,
                    PathMeasurable.raw_apply, if_pos hgood, PathMeasurable.raw_apply, if_pos hgood]
                  simp [Stage.fromTime, Stage.endPoint, htop, h0, hreg.1.1.1]
                exact (zero_ne_one (hreg.2.2.2.1 unitInterval.zero_mem unitInterval.one_mem hfin0.symm)).elim
              have hfin0 : a.path.finish = a.path.start := by
                have hgood := PathMeasurable.good_of_generated hreg.1
                rw [PathMeasurable.path_eq_raw hgood, N4_3Rep.finish_ofRaw, N4_3Rep.start_ofRaw,
                  PathMeasurable.raw_apply, if_pos hgood, PathMeasurable.raw_apply, if_pos hgood]
                simp [Stage.fromTime, Stage.endPoint, htop, h0, hreg.1.1.1]
              exact zero_ne_one (hreg.2.2.2.1 unitInterval.zero_mem unitInterval.one_mem hfin0.symm)
            -- Now `y_s` is the exact `zipChart`-preimage of `y_j` (or `e_opp` if `y_j = 0`)!
            -- Obtain `e_opp` via `zipChart` boundary behavior:
            by_cases hyj0 : y_j = 0
            · -- `y_j = 0`: can ONLY happen when `j = 0` (`st_j.1.2.1.atSide s.opp = [(0, avoid k)]`),
              -- OR in general `y_j = 0` means `c_j.chart (realPt x) ∈ s.opp.physicalRay ↔ x ∈ s.opp.ray`,
              -- and `e_opp = ((a.reword w t).atSide s.opp).getD 0 (0, 0) |>.1`!
              -- Wait: at `y_j = 0`, ALL marks of `st_j.1.2.1.atSide s.opp` are at `0` (since `j = 0` has `[(0, avoid k)]`,
              -- and after any step `j ≥ 1`, `y_j ∈ s.opp.ray` (`y_j ≠ 0`)!).
              have hj0 : j = 0 := by
                cases j with
                | zero => rfl
                | succ j' =>
                  -- Any step `j' + 1` produces `y_{j'+1} ∈ s.opp.ray` (`≠ 0`), since `c_{j'+1}.past` is non-constant?
                  -- Even simpler: prove `j = 0 ∨ y_j ∈ s.opp.ray` directly from `hcg_j.chart_spec` + `st_j.1.1`!
                  -- Wait: if `y_j = 0`, `st_j.1.1 (pt 0) = pt 0`, so `past.finish = pt 0 = past.start`, contradicting `past.Simple` unless `j = 0`!
                  have hfin0 : ((upPass k s v h).cursor (j' + 1)).past.finish = ((upPass k s v h).cursor (j' + 1)).past.start := by
                    have hf := hcg_j.finish_eq; rw [if_neg (by simp [hnd_cj])] at hf
                    rw [hf, ← hyj0, hyj_0, hcg_j.piece.start_eq]
                  -- Wait: `past` at `j' + 1` starts at `pt 0` and has already added a non-trivial active/connect piece (Wait: `hcg_j.piece.simple`!)
                  exact (zero_ne_one (hcg_j.piece.simple unitInterval.zero_mem unitInterval.one_mem hfin0.symm)).elim
              subst hj0
              simp only [hyj0, ↓reduceIte]
              -- At `j = 0`: `st_j.1.2.1 = passWord k s v`, `atSide s.opp = [(0, avoid k)]`, `c_0.chart = id`,
              -- so `((a.reword (passWord k s v) t).atSide s.opp).getD 0 (0, 0) |>.1 = a.V s.opp 0 t - a.W t = e_opp = y_s`!
              have hch0 : ((upPass k s v h).cursor 0).chart = id := rfl
              have hch1 : ((upPass k s v h).cursor 1).chart = a.zipChart a.life.toNNReal := by
                rw [hstep_c, hch0]; rfl
              -- `a.zipChart t` maps `realPt y_s ↦ pt 0`, and `∀ x, s.opp.sign * (x - y_s) > 0 → a.zipChart t (realPt x) ∈ s.opp.physicalRay`!
              -- Meanwhile `e_opp := ((a.reword (passWord k s v) t).atSide s.opp).getD 0 (0, 0) |>.1` ALSO satisfies:
              -- `a.zipChart t (realPt e_opp) = pt 0` and `∀ x, s.opp.sign * (x - e_opp) > 0 → a.zipChart t (realPt x) ∈ s.opp.physicalRay`!
              -- Wait: `e_opp` comes from `a.toDrive.left/right (passWord k s v) 0 t - a.W t`:
              -- let's just check directly that `((a.reword ...).atSide s.opp).getD 0 (0, 0) |>.1 = y_s` via `hys_char`!
              have hhat0 : (passWord k s v).atSide s.opp = [(0, avoid k)] := by cases s <;> rfl
              have he_def : (((a.reword (passWord k s v) a.life.toNNReal).atSide s.opp).getD 0 (0, 0)).1 =
                  match s.opp with
                  | .right => MartChar.RealFlow.rightImg a.toDrive.realDriver 0 a.life.toNNReal - a.W a.life.toNNReal
                  | .left => -MartChar.RealFlow.rightImg (fun r => -a.toDrive.realDriver r) 0 a.life.toNNReal - a.W a.life.toNNReal := by
                cases s with
                | left =>
                  have hR0 := hzip_p.2.2.2.2.2.2.1 ⟨0, by simp [passWord]⟩
                  simpa [Stage.reword, Word.atSide, Side.opp, passWord, Word.xR, List.get_eq_getElem] using congrArg (· - a.W a.life.toNNReal) hR0
                | right =>
                  have hL0 := hzip_p.2.2.2.2.2.1 ⟨0, by simp [passWord]⟩
                  simpa [Stage.reword, Word.atSide, Side.opp, passWord, Word.xL, List.get_eq_getElem] using congrArg (· - a.W a.life.toNNReal) hL0
              rw [he_def]
              set e_opp := match s.opp with
                | .right => MartChar.RealFlow.rightImg a.toDrive.realDriver 0 a.life.toNNReal - a.W a.life.toNNReal
                | .left => -MartChar.RealFlow.rightImg (fun r => -a.toDrive.realDriver r) 0 a.life.toNNReal - a.W a.life.toNNReal
              have he_nn : 0 ≤ s.opp.sign * e_opp := by
                cases s with
                | left =>
                  have hle := MartChar.RealFlow.le_rightImg (hreg.2.1.comp continuous_real_toNNReal) 0 a.life.toNNReal.coe_nonneg
                  simp only [e_opp, Side.opp, Side.sign, one_mul, Drive.realDriver, Real.toNNReal_coe] at hle ⊢; linarith
                | right =>
                  have hle := MartChar.RealFlow.le_rightImg (hreg.2.1.comp continuous_real_toNNReal).neg 0 a.life.toNNReal.coe_nonneg
                  simp only [e_opp, Side.opp, Side.sign, neg_mul, one_mul, Drive.realDriver, Real.toNNReal_coe] at hle ⊢; linarith
              -- `a.zipChart t (realPt e_opp) = pt 0` as limit of `y_n = s.opp.sign / (n + 1) → 0`!
              have he_zero : a.zipChart a.life.toNNReal (realPt e_opp) = pt 0 := by
                let yn : ℕ → ℝ := fun n => s.opp.sign * (1 / ((n : ℝ) + 1))
                have hyn_r : ∀ n, yn n ∈ s.opp.ray := fun n => by
                  show 0 < s.opp.sign * (s.opp.sign * (1 / ((n : ℝ) + 1)))
                  rw [← mul_assoc, Side.sign_sq, one_mul]; positivity
                have hxn := fun n => zipChart_unique_preimage_opp hreg.1 hreg.2.1 hreg.2.2.1 hreg.2.2.2.2.1
                  hpos_t (ENNReal.coe_toNNReal htop).le htop (ENNReal.coe_toNNReal htop)
                  hzip_p.1 hzip_p.2.2.1 hzip_p.2.2.2.2.1 hzip_p.2.2.2.1 (hyn_r n)
                let xn : ℕ → ℝ := fun n => match s.opp with
                  | .right => MartChar.RealFlow.rightImg a.toDrive.realDriver (yn n) a.life.toNNReal - a.W a.life.toNNReal
                  | .left => -MartChar.RealFlow.rightImg (fun r => -a.toDrive.realDriver r) (-yn n) a.life.toNNReal - a.W a.life.toNNReal
                have hyn_t : Tendsto yn atTop (𝓝 0) := by
                  simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul s.opp.sign
                have hxn_t : Tendsto xn atTop (𝓝 e_opp) := by
                  cases s with
                  | left =>
                    have hrt : Tendsto (fun n => MartChar.RealFlow.rightImg a.toDrive.realDriver (yn n) a.life.toNNReal) atTop
                        (𝓝 (MartChar.RealFlow.rightImg a.toDrive.realDriver 0 a.life.toNNReal)) := by
                      rw [Metric.tendsto_atTop]; intro ε' hε'
                      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hyn_t ε' hε'
                      exact ⟨N, fun n hn => (dist_rightImg_le (hreg.2.1.comp continuous_real_toNNReal) (by simp [hreg.2.2.1])
                        (by positivity) _ _).trans_lt (hN n hn)⟩
                    simpa [xn, e_opp, Side.opp] using hrt.sub tendsto_const_nhds
                  | right =>
                    have hrt : Tendsto (fun n => MartChar.RealFlow.rightImg (fun r => -a.toDrive.realDriver r) (-yn n) a.life.toNNReal) atTop
                        (𝓝 (MartChar.RealFlow.rightImg (fun r => -a.toDrive.realDriver r) 0 a.life.toNNReal)) := by
                      rw [Metric.tendsto_atTop]; intro ε' hε'
                      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hyn_t.neg ε' hε'
                      exact ⟨N, fun n hn => (dist_rightImg_le (hreg.2.1.comp continuous_real_toNNReal).neg (by simp [hreg.2.2.1])
                        (by positivity) _ _).trans_lt (by simpa using hN n hn)⟩
                    simpa [xn, e_opp, Side.opp] using hrt.neg.sub tendsto_const_nhds
                have hlim := (hzip_p.1 _ (N4_5J.realPt_mem_closure _)).tendsto.comp
                  (tendsto_nhdsWithin_iff.2 ⟨(N1_1.continuous_pt.comp Complex.continuous_ofReal).tendsto _ |>.comp hxn_t,
                    Eventually.of_forall fun n => N4_5J.realPt_mem_closure _⟩)
                have hlim_y : Tendsto (fun n => realPt (yn n)) atTop (𝓝 (pt 0)) := by
                  simpa [realPt] using (N1_1.continuous_pt.comp Complex.continuous_ofReal).tendsto 0 |>.comp hyn_t
                exact tendsto_nhds_unique (hlim.congr fun n => (hxn n).2.1) hlim_y
              have hzc_cl := N42_1ClosedChart.zipChart_closed hreg.1 hreg.2.1 hreg.2.2.1 hpos_t (ENNReal.coe_toNNReal htop).le
              have hZ_real : ∀ u : ℝ, a.zipChart a.life.toNNReal (realPt u) = pt (extendFrom QuantumZipper.H (a.unzip a.life.toNNReal) (u : ℂ)) := fun u => by
                have he := hzc_cl.2.2.2.2.2 (N4_5J.realPt_mem_closure u)
                change a.zipChart a.life.toNNReal (pt (u : ℂ)) = _
                rw [he, N4_6Zip.uzChart_coe_of_mem (by simp [QuantumZipper.Hbar] : (u : ℂ) ∈ QuantumZipper.Hbar)]; rfl
              have he_ray : e_opp ∈ s.opp.ray := by
                rcases eq_or_lt_of_le he_nn with h0 | hpos
                · have he0 : e_opp = 0 := (mul_eq_zero.1 h0.symm).resolve_left (by cases s <;> norm_num [Side.sign])
                  rw [he0] at he_zero
                  have hη0 : a.η a.life.toNNReal = 0 := OnePoint.coe_injective (by simpa [realPt, hzip_p.2.2.2.1] using he_zero)
                  have hfin0 : a.path.finish = a.path.start := by
                    have hgood := PathMeasurable.good_of_generated hreg.1
                    rw [PathMeasurable.path_eq_raw hgood, N4_3Rep.finish_ofRaw, N4_3Rep.start_ofRaw,
                      PathMeasurable.raw_apply, if_pos hgood, PathMeasurable.raw_apply, if_pos hgood]
                    simp [Stage.fromTime, Stage.endPoint, htop, hη0, hreg.1.1.1]
                  exact (zero_ne_one (hreg.2.2.2.1 unitInterval.zero_mem unitInterval.one_mem hfin0.symm)).elim
                · exact hpos
              refine hys_char e_opp (Or.inr he_ray) (fun r hr => ?_) (fun r hr1 hr2 => ?_)
              · -- `s.opp.sign * (r - e_opp) > 0`: `r` is beyond `e_opp`, so `inverse_live` maps `r` into `s.opp.physicalRay`!
                rw [hch1]
                have hr_ray : r ∈ s.opp.ray := by show 0 < s.opp.sign * r; rw [mul_sub] at hr; linarith [he_ray]
                have hgt_r : ∃ u ∈ s.opp.ray, a.zipChart a.life.toNNReal (realPt r) = realPt u := by
                  have hWc' := hreg.2.1.comp continuous_real_toNNReal
                  have hW0' : a.toDrive.realDriver 0 = 0 := by simpa [Drive.realDriver] using hreg.2.2.1
                  have hoff : extendFrom QuantumZipper.H (a.unzip a.life.toNNReal) (r : ℂ) ∉ a.track a.life.toNNReal := by
                    cases s with
                    | left =>
                      exact N42_1NewBank.right_edge_off hreg.1 hreg.2.1 hreg.2.2.1 hpos_t (ENNReal.coe_toNNReal htop).le
                        (by simp only [e_opp, Side.opp, Side.sign, one_mul] at hr; linarith)
                    | right =>
                      exact N42_1NewBank.left_edge_off hreg.1 hreg.2.1 hreg.2.2.1 hpos_t (ENNReal.coe_toNNReal htop).le
                        (by simp only [e_opp, Side.opp, Side.sign, neg_mul, one_mul] at hr; linarith)
                  obtain ⟨y', hy', hext', _⟩ := N7_3Pocket.inverse_live hreg.1 hreg.2.1 hreg.2.2.1 hpos_t
                    (ENNReal.coe_toNNReal htop).le hr_ray hoff
                  exact ⟨y', hy', by rw [hZ_real, hext']; rfl⟩
                obtain ⟨u, hu, hueq⟩ := hgt_r; exact ⟨u, hu, hueq.symm⟩
              · rw [hch1]; intro hmem
                obtain ⟨u, hu, hueq⟩ := hmem
                have hzip_u := zipChart_unique_preimage_opp hreg.1 hreg.2.1 hreg.2.2.1 hreg.2.2.2.2.1
                  hpos_t (ENNReal.coe_toNNReal htop).le htop (ENNReal.coe_toNNReal htop)
                  hzip_p.1 hzip_p.2.2.1 hzip_p.2.2.2.2.1 hzip_p.2.2.2.1 hu
                have hr_eq := Complex.ofReal_injective (OnePoint.coe_injective (congrArg Subtype.val
                  (hzip_u.2.2 ⟨realPt r, N4_5J.realPt_mem_closure r⟩ hueq.symm)))
                have hgt_e : s.opp.sign * e_opp < s.opp.sign * r := by
                  rw [hr_eq]; cases s with
                  | left =>
                    have hup : 0 < u := by simpa [Side.opp, Side.ray, Side.sign] using hu
                    have hle_m := MartChar.RealFlow.rightImg_mono_index (hreg.2.1.comp continuous_real_toNNReal) a.life.toNNReal.coe_nonneg hup.le
                    have hne_m : MartChar.RealFlow.rightImg a.toDrive.realDriver 0 a.life.toNNReal ≠
                        MartChar.RealFlow.rightImg a.toDrive.realDriver u a.life.toNNReal := fun h => by
                      have : e_opp = r := by simp [e_opp, hr_eq, Side.opp, h]
                      rw [← this] at hueq; rw [he_zero] at hueq
                      have := Complex.ofReal_injective (OnePoint.coe_injective hueq)
                      rw [this] at hup; exact lt_irrefl 0 hup
                    simp only [e_opp, Side.opp, Side.sign, one_mul]; linarith [lt_of_le_of_ne hle_m hne_m]
                  | right =>
                    have hun : u < 0 := by have : 0 < (-1 : ℝ) * u := hu; linarith
                    have hle_m := MartChar.RealFlow.rightImg_mono_index (hreg.2.1.comp continuous_real_toNNReal).neg a.life.toNNReal.coe_nonneg (neg_nonneg.2 hun.le)
                    have hne_m : MartChar.RealFlow.rightImg (fun r => -a.toDrive.realDriver r) 0 a.life.toNNReal ≠
                        MartChar.RealFlow.rightImg (fun r => -a.toDrive.realDriver r) (-u) a.life.toNNReal := fun h => by
                      have : e_opp = r := by simp [e_opp, hr_eq, Side.opp, h]
                      rw [← this] at hueq; rw [he_zero] at hueq
                      have := Complex.ofReal_injective (OnePoint.coe_injective hueq)
                      rw [this] at hun; exact lt_irrefl 0 hun
                    simp only [e_opp, Side.opp, Side.sign, neg_mul, one_mul]; linarith [lt_of_le_of_ne hle_m hne_m]
                linarith
            · -- `y_j ≠ 0`: `y_j ∈ s.opp.ray`, so `a.zipChart t` has UNIQUE preimage `x` of `realPt y_j`!
              have hyj_in : y_j ∈ s.opp.ray := hyj_ray.resolve_left hyj0
              obtain ⟨hx_ray, hx_zip, huniq_zip⟩ := zipChart_unique_preimage_opp hreg.1 hreg.2.1 hreg.2.2.1 hreg.2.2.2.2.1
                hpos_t (ENNReal.coe_toNNReal htop).le htop (ENNReal.coe_toNNReal htop)
                hzip_p.1 hzip_p.2.2.1 hzip_p.2.2.2.2.1 hzip_p.2.2.2.1 hyj_in
              simp only [hyj0, ↓reduceIte]
              have hinv_eq : realInvOf (realPt y_j) (N42_1StageChartCode.chartCode a a.life.toNNReal) =
                  match s.opp with
                  | .right => MartChar.RealFlow.rightImg a.toDrive.realDriver y_j a.life.toNNReal - a.W a.life.toNNReal
                  | .left => -MartChar.RealFlow.rightImg (fun r => -a.toDrive.realDriver r) (-y_j) a.life.toNNReal - a.W a.life.toNNReal :=
                realInvOf_eq (fun z hz => by rw [N42_1StageChartCode.chartCode_eq hreg.2.1 hreg.2.2.1 a.life.toNNReal hzip_p.1 hzip_p.2.2.1] at hz; exact huniq_zip z hz)
                  (by rw [N42_1StageChartCode.chartCode_eq hreg.2.1 hreg.2.2.1 a.life.toNNReal hzip_p.1 hzip_p.2.2.1]; exact hx_zip)
              rw [hinv_eq]
              -- `c_{j+1}.chart (realPt x) = c_j.chart (realPt y_j) = pt 0`, and `x` is the EXACT boundary of `s.opp.physicalRay`!
              set x := match s.opp with
                | .right => MartChar.RealFlow.rightImg a.toDrive.realDriver y_j a.life.toNNReal - a.W a.life.toNNReal
                | .left => -MartChar.RealFlow.rightImg (fun r => -a.toDrive.realDriver r) (-y_j) a.life.toNNReal - a.W a.life.toNNReal
              refine hys_char x (Or.inr hx_ray) (fun r hr => ?_) (fun r hr1 hr2 => ?_)
              · -- `s.opp.sign * (r - x) > 0`: `a.zipChart t (realPt r) = realPt z` with `s.opp.sign * (z - y_j) > 0`!
                have hr_ray : r ∈ s.opp.ray := by show 0 < s.opp.sign * r; rw [mul_sub] at hr; linarith [hx_ray]
                have hgt_abs : |x| < |r| := by
                  cases s <;> simp [Side.opp, Side.ray, Side.sign] at hx_ray hr hr_ray ⊢
                  · rw [abs_of_pos hx_ray, abs_of_pos hr_ray]; linarith
                  · rw [abs_of_neg hx_ray, abs_of_neg hr_ray]; linarith
                have hzc_cl := N42_1ClosedChart.zipChart_closed hreg.1 hreg.2.1 hreg.2.2.1 hpos_t (ENNReal.coe_toNNReal htop).le
                have hZ_real : ∀ u : ℝ, a.zipChart a.life.toNNReal (realPt u) = pt (extendFrom QuantumZipper.H (a.unzip a.life.toNNReal) (u : ℂ)) := fun u => by
                  have he := hzc_cl.2.2.2.2.2 (N4_5J.realPt_mem_closure u)
                  change a.zipChart a.life.toNNReal (pt (u : ℂ)) = _
                  rw [he, N4_6Zip.uzChart_coe_of_mem (by simp [QuantumZipper.Hbar] : (u : ℂ) ∈ QuantumZipper.Hbar)]; rfl
                have hoff_x : extendFrom QuantumZipper.H (a.unzip a.life.toNNReal) (x : ℂ) ∉ a.track a.life.toNNReal := by
                  have h1 : extendFrom QuantumZipper.H (a.unzip a.life.toNNReal) (x : ℂ) = (y_j : ℂ) :=
                    OnePoint.coe_injective (by rw [← hZ_real x]; exact hx_zip)
                  rw [h1]; intro hmem
                  -- `a.track t ⊆ a.path.trace` (via `hreg.1`), disjoint from `s.opp.physicalRay`!
                  obtain ⟨q, hq, hqeq⟩ := hmem
                  have hgood := PathMeasurable.good_of_generated hreg.1
                  have hpt_in : pt (a.η q) ∈ a.path.trace := by
                    rw [PathMeasurable.path_eq_raw hgood, N4_1.trace_ofRaw]
                    rcases eq_or_lt_of_le hq.2 with rfl | hlt
                    · refine ⟨1, ?_⟩; rw [PathMeasurable.raw_apply, if_pos hgood, N6_2.fromTime_one]; simp [Stage.endPoint, htop]
                    · let vr : unitInterval := ⟨(q : ℝ) / (1 + (q : ℝ)), div_nonneg q.coe_nonneg (by positivity),
                        (div_le_one (by positivity)).2 (by linarith)⟩
                      refine ⟨vr, ?_⟩; rw [PathMeasurable.raw_apply, if_pos hgood]; unfold Stage.fromTime
                      have h1' : 1 - (vr : ℝ) = 1 / (1 + (q : ℝ)) := by dsimp only [vr]; field_simp [show (1 : ℝ) + q ≠ 0 by positivity]; ring
                      have h2' : ((vr : ℝ) / (1 - (vr : ℝ))).toNNReal = q := by
                        rw [h1']; dsimp only [vr]; rw [div_div_eq_mul_div, mul_one_div, div_self (by positivity), Real.toNNReal_coe]
                      rw [h2', if_pos (by show (vr : ℝ) < 1; dsimp only [vr]; rw [div_lt_one (by positivity)]; linarith)]
                  exact Set.disjoint_left.1 hreg.2.2.2.2.1 (hqeq ▸ hpt_in) ⟨y_j, hyj_in, rfl⟩
                obtain ⟨y1, hy1_r, y2, hy2_r, hlt12, hext1, hext2, _⟩ :=
                  N7_3Pocket.inverse_live_outward hreg.1 hreg.2.1 hreg.2.2.1 hpos_t (ENNReal.coe_toNNReal htop).le
                    hx_ray hr_ray hgt_abs hoff_x
                have hy1_eq : y1 = y_j := Complex.ofReal_injective (hext1.symm.trans (OnePoint.coe_injective (by rw [← hZ_real x]; exact hx_zip)))
                subst hy1_eq
                have hgt2 : s.opp.sign * (y2 - y_j) > 0 := by
                  cases s <;> simp [Side.opp, Side.ray, Side.sign] at hyj_in hy2_r hlt12 ⊢
                  · rw [abs_of_pos hyj_in, abs_of_pos hy2_r] at hlt12; linarith
                  · rw [abs_of_neg hyj_in, abs_of_neg hy2_r] at hlt12; linarith
                rw [hstep_c, Function.comp_apply, hZ_real r, hext2]
                obtain ⟨y_j', _, hyj'_st, _, _, _, _, _, _, h0_j', hopp_j', _, _, _, _, hsp_j', _⟩ := hcg_j.chart_spec hnd_cj
                have hyj_eq' : y_j = y_j' := by
                  have := yStarOf_eq_of_spec (F := st_j.1.1) (by rcases hyj'_st.1 with rfl | h'; simp; exact le_of_lt h')
                    (fun u hu => by rw [hF_j]; exact hopp_j' u hu)
                    (fun u hu1 hu2 => by
                      rw [hF_j]; rcases eq_or_lt_of_le hu2 with heq | hlt
                      · rw [mul_left_cancel₀ (by cases s <;> norm_num [Side.sign]) heq, h0_j']
                        rintro ⟨w, hw, hweq⟩; have := Complex.ofReal_injective (OnePoint.coe_injective hweq); rw [this] at hw; simp [Side.ray] at hw
                      · rcases eq_or_lt_of_le hu1 with h0 | hpos
                        · rw [(mul_eq_zero.1 h0.symm).resolve_left (by cases s <;> norm_num [Side.sign])]
                          have hf := hcg_j.finish_eq; rw [if_neg (by simp [hnd_cj])] at hf
                          exact fun hmem => Set.disjoint_left.1 hcg_j.piece.disj_opp (by simpa [realPt, ← hf] using curve_finish_mem_trace _) hmem
                        · exact fun hmem => Set.disjoint_left.1 hcg_j.piece.disj_opp (hsp_j' u hpos hlt).1 hmem)
                  exact hyStar_j.symm.trans this
                rw [← hyj_eq'] at hopp_j'; exact hopp_j' y2 hgt2
              · -- `0 ≤ s.opp.sign * r ≤ s.opp.sign * x`: `c_{j+1}.chart (realPt r) ∉ s.opp.physicalRay`!
                rw [hstep_c, Function.comp_apply]
                rcases eq_or_lt_of_le hr2 with heq | hlt
                · have hrx : r = x := mul_left_cancel₀ (by cases s <;> norm_num [Side.sign]) heq
                  rw [hrx, hx_zip, hyj_0]; rintro ⟨w, hw, hweq⟩
                  have := Complex.ofReal_injective (OnePoint.coe_injective hweq); rw [this] at hw; simp [Side.ray] at hw
                · intro hmem
                  -- If `c_j.chart (a.zipChart t (realPt r)) ∈ s.opp.physicalRay`, then `a.zipChart t (realPt r) ∈ s.opp.physicalRay` (since `c_j` maps `s.opp.physicalRay` from `s.opp.ray` beyond `y_j`!)
                  -- Actually even simpler: by `hcg_s.chart_spec`, `c_{j+1}.chart (realPt r) ∈ s.opp.physicalRay` implies `r ∉ {0} ∪ (0, x)`!
                  rcases eq_or_lt_of_le hr1 with h0 | hpos
                  · have hr0 : r = 0 := (mul_eq_zero.1 h0.symm).resolve_left (by cases s <;> norm_num [Side.sign])
                    rw [hr0] at hmem
                    have hf := hcg_s.finish_eq; rw [if_neg (by simp [hnd_cs])] at hf
                    rw [← hstep_c] at hmem
                    exact Set.disjoint_left.1 hcg_s.piece.disj_opp (by simpa [realPt, ← hf] using curve_finish_mem_trace _) hmem
                  · -- `0 < s.opp.sign * r < s.opp.sign * x`: if `a.zipChart t (realPt r)` were on `a.track t`, then `c_j.chart` maps it into `c_{j+1}.past.trace` (disjoint from `s.opp.physicalRay`!);
                    -- if off `a.track t`, `inverse_live_outward` gives `|y_r| < |y_j|`, so `c_j.chart (realPt y_r) ∈ c_j.past.trace` (disjoint from `s.opp.physicalRay`!)!
                    have hzc_cl := N42_1ClosedChart.zipChart_closed hreg.1 hreg.2.1 hreg.2.2.1 hpos_t (ENNReal.coe_toNNReal htop).le
                    have hZ_real : ∀ u : ℝ, a.zipChart a.life.toNNReal (realPt u) = pt (extendFrom QuantumZipper.H (a.unzip a.life.toNNReal) (u : ℂ)) := fun u => by
                      have he := hzc_cl.2.2.2.2.2 (N4_5J.realPt_mem_closure u)
                      change a.zipChart a.life.toNNReal (pt (u : ℂ)) = _
                      rw [he, N4_6Zip.uzChart_coe_of_mem (by simp [QuantumZipper.Hbar] : (u : ℂ) ∈ QuantumZipper.Hbar)]; rfl
                    by_cases htr : extendFrom QuantumZipper.H (a.unzip a.life.toNNReal) (r : ℂ) ∈ a.track a.life.toNNReal
                    · obtain ⟨q, hq, hqeq⟩ := htr
                      have hgood := PathMeasurable.good_of_generated hreg.1
                      have hpt_in : pt (a.η q) ∈ a.path.trace := by
                        rw [PathMeasurable.path_eq_raw hgood, N4_1.trace_ofRaw]
                        rcases eq_or_lt_of_le hq.2 with rfl | hlt'
                        · refine ⟨1, ?_⟩; rw [PathMeasurable.raw_apply, if_pos hgood, N6_2.fromTime_one]; simp [Stage.endPoint, htop]
                        · let vr : unitInterval := ⟨(q : ℝ) / (1 + (q : ℝ)), div_nonneg q.coe_nonneg (by positivity),
                            (div_le_one (by positivity)).2 (by linarith)⟩
                          refine ⟨vr, ?_⟩; rw [PathMeasurable.raw_apply, if_pos hgood]; unfold Stage.fromTime
                          have h1' : 1 - (vr : ℝ) = 1 / (1 + (q : ℝ)) := by dsimp only [vr]; field_simp [show (1 : ℝ) + q ≠ 0 by positivity]; ring
                          have h2' : ((vr : ℝ) / (1 - (vr : ℝ))).toNNReal = q := by
                            rw [h1']; dsimp only [vr]; rw [div_div_eq_mul_div, mul_one_div, div_self (by positivity), Real.toNNReal_coe]
                          rw [h2', if_pos (by show (vr : ℝ) < 1; dsimp only [vr]; rw [div_lt_one (by positivity)]; linarith)]
                      have hpast_s : ((upPass k s v h).cursor (j + 1)).past =
                          ((upPass k s v h).cursor j).past.join (a.path.map ((upPass k s v h).cursor j).chart) := by
                        simp [Pass.cursor, Function.iterate_succ_apply', Cursor.step, hnd_cj, hrdy_c, Cursor.activeStep, ← ha_eq, htop]
                      have hmem_p : ((upPass k s v h).cursor j).chart (a.zipChart a.life.toNNReal (realPt r)) ∈
                          ((upPass k s v h).cursor (j + 1)).past.trace := by
                        rw [hZ_real r, ← hqeq, hpast_s]
                        obtain ⟨_, _, _, hcont_j, _⟩ := hcg_j.chart_spec hnd_cj
                        have hinc : ((upPass k s v h).cursor j).past.finish = (a.path.map ((upPass k s v h).cursor j).chart).start := by
                          have hf := hcg_j.finish_eq; rw [if_neg (by simp [hnd_cj])] at hf
                          rw [hf, start_map_cl hcont_j (N7_3Geometry.path_in_closure_half hreg.1), start_path_of_gen hreg.1]
                        rw [N7_3Pocket.trace_join hinc]; right
                        rw [trace_map_cl hcont_j (N7_3Geometry.path_in_closure_half hreg.1)]
                        exact ⟨pt (a.η q), hpt_in, rfl⟩
                      exact Set.disjoint_left.1 hcg_s.piece.disj_opp hmem_p hmem
                    · have hlt_abs : |r| < |x| := by
                        cases s <;> simp [Side.opp, Side.ray, Side.sign] at hpos hlt hx_ray ⊢
                        · rw [abs_of_pos hpos, abs_of_pos hx_ray]; exact hlt
                        · rw [abs_of_neg (by linarith), abs_of_neg hx_ray]; linarith
                      obtain ⟨y1, hy1_r, y2, hy2_r, hlt12, hext1, hext2, _⟩ :=
                        N7_3Pocket.inverse_live_outward hreg.1 hreg.2.1 hreg.2.2.1 hpos_t (ENNReal.coe_toNNReal htop).le
                          hpos hx_ray hlt_abs htr
                      have hy2_eq : y2 = y_j := Complex.ofReal_injective (hext2.symm.trans (OnePoint.coe_injective (by rw [← hZ_real x]; exact hx_zip)))
                      subst hy2_eq
                      have hlt_y : s.opp.sign * y1 < s.opp.sign * y_j := by
                        cases s <;> simp [Side.opp, Side.ray, Side.sign] at hy1_r hyj_in hlt12 ⊢
                        · rw [abs_of_pos hy1_r, abs_of_pos hyj_in] at hlt12; exact hlt12
                        · rw [abs_of_neg hy1_r, abs_of_neg hyj_in] at hlt12; linarith
                      rw [hZ_real r, hext1] at hmem
                      obtain ⟨y_j', _, hyj'_st, _, _, _, _, _, _, h0_j', hopp_j', _, _, _, _, hsp_j', _⟩ := hcg_j.chart_spec hnd_cj
                      have hyj_eq' : y_j = y_j' := by
                        have := yStarOf_eq_of_spec (F := st_j.1.1) (by rcases hyj'_st.1 with rfl | h'; simp; exact le_of_lt h')
                          (fun u hu => by rw [hF_j]; exact hopp_j' u hu)
                          (fun u hu1 hu2 => by
                            rw [hF_j]; rcases eq_or_lt_of_le hu2 with heq | hlt'
                            · rw [mul_left_cancel₀ (by cases s <;> norm_num [Side.sign]) heq, h0_j']
                              rintro ⟨w, hw, hweq⟩; have := Complex.ofReal_injective (OnePoint.coe_injective hweq); rw [this] at hw; simp [Side.ray] at hw
                            · rcases eq_or_lt_of_le hu1 with h0 | hpos'
                              · rw [(mul_eq_zero.1 h0.symm).resolve_left (by cases s <;> norm_num [Side.sign])]
                                have hf := hcg_j.finish_eq; rw [if_neg (by simp [hnd_cj])] at hf
                                exact fun hmem' => Set.disjoint_left.1 hcg_j.piece.disj_opp (by simpa [realPt, ← hf] using curve_finish_mem_trace _) hmem'
                              · exact fun hmem' => Set.disjoint_left.1 hcg_j.piece.disj_opp (hsp_j' u hpos' hlt').1 hmem')
                        exact hyStar_j.symm.trans this
                      rw [← hyj_eq'] at hsp_j'
                      exact Set.disjoint_left.1 hcg_j.piece.disj_opp (hsp_j' y1 hy1_r hlt_y).1 hmem
          · -- Non-terminal connect step (`y_s = y_j - connectX s w`)!
            rw [if_neg hrdy] at hnd_s ⊢
            have hE : st_j.1.2.1.sites s ∩ s.ray ≠ ∅ := fun hemp => by simp [connectPS, hemp] at hnd_s
            have hnr_c : ¬ ((upPass k s v h).cursor j).w.ready := fun hr => hrdy (hcm_j.2.1.symm ▸ hr)
            set cx := connectX s st_j.1.2.1
            have hcx_ray : cx ∈ s.ray := by
              obtain ⟨x, ⟨b, hxb⟩, hxr⟩ := Set.nonempty_iff_ne_empty.2 hE
              have hfin : (abs '' (st_j.1.2.1.sites s ∩ s.ray)).Finite :=
                Set.Finite.image abs ((List.finite_toSet ((st_j.1.2.1.atSide s).map Prod.fst)).subset fun y ⟨⟨d, hd⟩, _⟩ =>
                  List.mem_map.2 ⟨(y, d), hd, rfl⟩)
              obtain ⟨y, ⟨_, hyr⟩, hy_eq⟩ := hfin.csInf_mem ⟨|x|, x, ⟨⟨b, hxb⟩, hxr⟩, rfl⟩
              have hcy : cx = y := by
                unfold cx connectX; rw [← hy_eq]
                cases s <;> simp [Side.ray, Side.sign] at hyr ⊢
                · rw [abs_of_neg hyr]; ring
                · rw [abs_of_pos hyr]
              rwa [hcy]
            have hstep_c : ((upPass k s v h).cursor (j + 1)).chart = ((upPass k s v h).cursor j).chart ∘ translate cx := by
              have hE_c : ((upPass k s v h).cursor j).w.sites s ∩ s.ray ≠ ∅ := hcm_j.2.1 ▸ hE
              simp [Pass.cursor, Function.iterate_succ_apply', Cursor.step, hnd_cj, hnr_c, Cursor.connect, hE_c, ← hcm_j.2.1, cx, connectX]
            simp only [connectPS, hE, ↓reduceIte, hyj_eq]
            have hys_sub_ray : y_j - cx ∈ s.opp.ray := by
              rcases hyj_ray with rfl | hyr <;> cases s <;> simp [Side.opp, Side.ray] at hcx_ray hyr ⊢ <;> linarith
            -- `c_{j+1}.chart (realPt r) = c_j.chart (realPt (r + cx))` has exact boundary `y_j - cx`!
            have hchar := yStarOf_eq_of_spec (F := ((stepCodePS k s)^[j + 1] (initPS k s v, h)).1.1)
              (y_star := y_j - cx) (le_of_lt hys_sub_ray)
              (fun r hr => by
                rw [hF_s, hstep_c, Function.comp_apply]
                have htr : translate cx (realPt r) = realPt (r + cx) := by show pt ((r : ℂ) + (cx : ℂ)) = pt ((r + cx : ℝ) : ℂ); push_cast; rfl
                rw [htr]
                obtain ⟨y_j', _, hyj'_st, _, _, _, _, _, _, h0_j', hopp_j', _, _, _, _, hsp_j', _⟩ := hcg_j.chart_spec hnd_cj
                have hyj_eq' : y_j = y_j' := by
                  have := yStarOf_eq_of_spec (F := st_j.1.1) (by rcases hyj'_st.1 with rfl | h'; simp; exact le_of_lt h')
                    (fun u hu => by rw [hF_j]; exact hopp_j' u hu)
                    (fun u hu1 hu2 => by
                      rw [hF_j]; rcases eq_or_lt_of_le hu2 with heq | hlt'
                      · rw [mul_left_cancel₀ (by cases s <;> norm_num [Side.sign]) heq, h0_j']
                        rintro ⟨w, hw, hweq⟩; have := Complex.ofReal_injective (OnePoint.coe_injective hweq); rw [this] at hw; simp [Side.ray] at hw
                      · rcases eq_or_lt_of_le hu1 with h0 | hpos'
                        · rw [(mul_eq_zero.1 h0.symm).resolve_left (by cases s <;> norm_num [Side.sign])]
                          have hf := hcg_j.finish_eq; rw [if_neg (by simp [hnd_cj])] at hf
                          exact fun hmem' => Set.disjoint_left.1 hcg_j.piece.disj_opp (by simpa [realPt, ← hf] using curve_finish_mem_trace _) hmem'
                        · exact fun hmem' => Set.disjoint_left.1 hcg_j.piece.disj_opp (hsp_j' u hpos' hlt').1 hmem')
                  exact hyStar_j.symm.trans this
                rw [← hyj_eq'] at hopp_j'
                exact hopp_j' (r + cx) (by linarith [show s.opp.sign * (r + cx - y_j) = s.opp.sign * (r - (y_j - cx)) by ring]))
              (fun r hr1 hr2 => by
                rw [hF_s, hstep_c, Function.comp_apply]
                have htr : translate cx (realPt r) = realPt (r + cx) := by show pt ((r : ℂ) + (cx : ℂ)) = pt ((r + cx : ℝ) : ℂ); push_cast; rfl
                rw [htr]
                obtain ⟨y_j', _, hyj'_st, _, _, _, _, _, _, h0_j', hopp_j', _, hs_ray, _, _, hsp_j', _⟩ := hcg_j.chart_spec hnd_cj
                have hyj_eq' : y_j = y_j' := by
                  have := yStarOf_eq_of_spec (F := st_j.1.1) (by rcases hyj'_st.1 with rfl | h'; simp; exact le_of_lt h')
                    (fun u hu => by rw [hF_j]; exact hopp_j' u hu)
                    (fun u hu1 hu2 => by
                      rw [hF_j]; rcases eq_or_lt_of_le hu2 with heq | hlt'
                      · rw [mul_left_cancel₀ (by cases s <;> norm_num [Side.sign]) heq, h0_j']
                        rintro ⟨w, hw, hweq⟩; have := Complex.ofReal_injective (OnePoint.coe_injective hweq); rw [this] at hw; simp [Side.ray] at hw
                      · rcases eq_or_lt_of_le hu1 with h0 | hpos'
                        · rw [(mul_eq_zero.1 h0.symm).resolve_left (by cases s <;> norm_num [Side.sign])]
                          have hf := hcg_j.finish_eq; rw [if_neg (by simp [hnd_cj])] at hf
                          exact fun hmem' => Set.disjoint_left.1 hcg_j.piece.disj_opp (by simpa [realPt, ← hf] using curve_finish_mem_trace _) hmem'
                        · exact fun hmem' => Set.disjoint_left.1 hcg_j.piece.disj_opp (hsp_j' u hpos' hlt').1 hmem')
                  exact hyStar_j.symm.trans this
                rw [← hyj_eq'] at h0_j' hsp_j'
                have hle_sum : s.opp.sign * (r + cx) ≤ s.opp.sign * y_j := by
                  have : s.opp.sign * (r + cx) - s.opp.sign * y_j = s.opp.sign * r - s.opp.sign * (y_j - cx) := by ring
                  linarith
                rcases lt_trichotomy (s.opp.sign * (r + cx)) 0 with hneg | hzero | hpos
                · -- `r + cx ∈ s.ray`: maps into `s.physicalRay`, disjoint from `s.opp.physicalRay`!
                  have hsr : 0 < s.sign * (r + cx) := by cases s <;> simp [Side.opp, Side.sign] at hneg ⊢ <;> linarith
                  obtain ⟨w, hw, hweq⟩ := hs_ray (r + cx) hsr
                  rw [hweq]; rintro ⟨w', hw', hww'⟩
                  have := Complex.ofReal_injective (OnePoint.coe_injective hww')
                  subst this; cases s <;> simp [Side.opp, Side.ray] at hw hw' <;> linarith
                · have hrc0 : r + cx = 0 := (mul_eq_zero.1 hzero).resolve_left (by cases s <;> norm_num [Side.sign])
                  rw [hrc0]; have hf := hcg_j.finish_eq; rw [if_neg (by simp [hnd_cj])] at hf
                  exact fun hmem => Set.disjoint_left.1 hcg_j.piece.disj_opp (by simpa [realPt, ← hf] using curve_finish_mem_trace _) hmem
                · rcases eq_or_lt_of_le hle_sum with heq | hlt
                  · rw [mul_left_cancel₀ (by cases s <;> norm_num [Side.sign]) heq, h0_j']
                    rintro ⟨w, hw, hweq⟩; have := Complex.ofReal_injective (OnePoint.coe_injective hweq); rw [this] at hw; simp [Side.ray] at hw
                  · exact fun hmem => Set.disjoint_left.1 hcg_j.piece.disj_opp (hsp_j' (r + cx) hpos hlt).1 hmem)
            exact hchar.symm.trans hyStar_s
      have hmatch_cs : ∀ᵐ h ∂P.restrict E_nd,
          csOf ((upPass k s v h).history m, ((upPass k s v h).cursor m).w) =
          ((stepCodePS k s)^[m] (initPS k s v, h)).1 ∧
          ((upPass k s v h).cursor m).h = ((stepCodePS k s)^[m] (initPS k s v, h)).2 := by
        rw [← hE_eq]
        refine ((Measure.ae_restrict_of_ae ((hgm m).and (hyF_eq_yStar m le_rfl))).and (ae_restrict_mem hAd_m.compl)).mono fun h ⟨⟨hh, hy_m⟩, hnd_st⟩ => ?_
        have hnd1 : ((stepCodePS k s)^[m] (initPS k s v, h)).1.2.2.1 = false := Bool.eq_false_iff.2 hnd_st
        have hcm := hh.2.2.2.1 m le_rfl
        have hnd_c : ((upPass k s v h).cursor m).done = false := hcm.2.2.1.symm.trans hnd1
        have hfr := (stepCodePS_matches_stepCode k s v m h).2.2.2.2.2 hnd1
        have hhist_m : (upPass k s v h).history m m = ((upPass k s v h).cursor m).record := by
          simp [Pass.history]
        have hchart_eq : toCode (((upPass k s v h).history m m).2.2.2) = ((stepCodePS k s)^[m] (initPS k s v, h)).1.1 := by
          rw [hhist_m]
          obtain ⟨_, _, _, hcont_m, _⟩ := (hh.1 m le_rfl).chart_spec hnd_c
          ext z; rw [htoCode_eq hcont_m.restrict z]; exact (hcm.2.2.2.2.2 hnd_c z).symm
        have hy_eq_cs : yStarOf s (toCode (((upPass k s v h).history m m).2.2.2)) =
            ((stepCodePS k s)^[m] (initPS k s v, h)).1.2.2.2.2.2 := by
          rw [hchart_eq]; exact (hy_m hnd1).symm
        refine ⟨Prod.ext hchart_eq (Prod.ext hcm.2.1.symm (Prod.ext hnd1.symm
          (Prod.ext (by rw [hhist_m]; exact hcm.2.2.2.1.symm)
            (Prod.ext hfr.1.symm (Prod.ext hfr.2.symm hy_eq_cs))))), hcm.2.2.2.2.1.symm⟩
      rw [hE_eq]
      have hlhs : ∫⁻ h, S.indicator 1 (encodePS k u ((stepCodePS k s)^[m + 1] (initPS k s v, h)).1) ∂P.restrict E_nd =
          ∫⁻ h, f_ind (((upPass k s v h).history m, ((upPass k s v h).cursor m).w), ((upPass k s v h).cursor m).h) ∂P.restrict E_nd := by
        refine lintegral_congr_ae (hmatch_cs.mono fun h ⟨hcs, hh⟩ => ?_)
        simp only [f_ind, hcs, hh, Function.iterate_succ_apply']
      rw [hlhs, N7_3OnePass.lintegral_comp_of_given (hfresh m) hf_ind_m]
      refine lintegral_congr_ae ?_
      filter_upwards [hmatch_cs, Measure.ae_restrict_of_ae (hgm m)] with h ⟨hcs, _⟩ hh
      have hnd1 : ((stepCodePS k s)^[m] (initPS k s v, h)).1.2.2.1 = false := by rw [← hcs]
      have hZ_m := hh.2.2.2.2
      have hw_eq : ((upPass k s v h).cursor m).w = ((stepCodePS k s)^[m] (initPS k s v, h)).1.2.1 := (hh.2.2.2.1 m le_rfl).2.1.symm
      rw [hcs, hw_eq]
      set cs := ((stepCodePS k s)^[m] (initPS k s v, h)).1
      unfold stepKerPS stepKer
      rw [decodePS_encodePS hZ_m, if_neg (by simp [hnd1])]
      by_cases hrdy : cs.2.1.ready
      · simp only [hrdy, ↓reduceIte, Measure.map_map (measurable_encodePS k u) (measurable_activePS k s cs),
          Measure.map_apply (measurable_encodePS_active k s u cs) hS]
        have hstage_eq : stageLaw k cs.2.1 = (cs.2.1.field k).map (fun h' => sampleStage (k, cs.2.1, h')) := by
          have h1 := congrArg (Measure.map Prod.fst) (N7_3ActiveStep.map_sampleStage_field_eq_coupled hk hrdy)
          rw [Measure.map_map measurable_fst (N7_3Base.sampler_sampleStage.1.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)) |>.prodMk measurable_id)] at h1
          have hfst : (coupled k cs.2.1).map Prod.fst = stageLaw k cs.2.1 := by
            obtain ⟨e, X, h', ⟨hXm, ⟨F, B, hSC⟩, hfg⟩, -, hlaw⟩ : IsCoupledLaw k cs.2.1 (coupled k cs.2.1) :=
              Classical.epsilon_spec (n2_3.1 k hk.1 cs.2.1 hrdy.1).1.exists
            rw [← hlaw, Measure.map_map measurable_fst (hXm.prodMk hSC.2.1.2.1)]
            exact N4_5ZN.map_stageLaw hk.1 hrdy.1 hSC hXm hfg
          exact hfst.symm.trans h1.symm
        rw [hstage_eq, Measure.map_apply (N7_3Base.sampler_sampleStage.1.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
          ((measurable_encodePS_active k s u cs) hS)]
        have hstep_act : ∀ h' : HField, (stepCodePS k s (cs, h')).1 = activePS k s cs (sampleStage (k, cs.2.1, h')) := fun h' => by
          simp [stepCodePS, hnd1, hrdy]
        simp only [f_ind, hstep_act]
        have hm_f : Measurable fun h' : HField => encodePS k u (activePS k s cs (sampleStage (k, cs.2.1, h'))) :=
          (measurable_encodePS_active k s u cs).comp (N7_3Base.sampler_sampleStage.1.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
        have hind : (fun h' : HField => S.indicator (1 : PS_u k u → ℝ≥0∞) (encodePS k u (activePS k s cs (sampleStage (k, cs.2.1, h'))))) =
            ((fun h' : HField => encodePS k u (activePS k s cs (sampleStage (k, cs.2.1, h')))) ⁻¹' S).indicator 1 := by
          ext h'; by_cases hm : encodePS k u (activePS k s cs (sampleStage (k, cs.2.1, h'))) ∈ S <;> simp [hm]
        rw [hind, lintegral_indicator_one (hm_f hS)]; rfl
      · simp only [hrdy, ↓reduceIte, Measure.map_dirac (measurable_encodePS k u), Measure.dirac_apply' _ hS]
        have hstep_conn : ∀ h' : HField, (stepCodePS k s (cs, h')).1 = connectPS k s cs := fun h' => by
          simp [stepCodePS, hnd1, hrdy]
        simp only [f_ind, hstep_conn, lintegral_const]
        haveI : IsProbabilityMeasure (cs.2.1.field k) :=
          N7_3Base.isProbabilityMeasure_word_field hk.1 (hw_eq ▸ (hh.1 m le_rfl).word_ok.1)
        rw [measure_univ, mul_one]

theorem isProbabilityMeasure_passKerPS {k : ℝ} (hk : ordinary k) (h73 : N7_3Stmt k) (s : Side)
    {u v : Wall} (hv : v.valid) (hb : v.bottom = u.bottom) (hs : v.steps.map Prod.snd = u.steps.map Prod.snd)
    (m : ℕ) :
    IsProbabilityMeasure (passKerPS k s u m (encodePS k u (initPS k s v))) := by
  rw [← passKerPS_eq_upPass hk h73 s hv hb hs m]
  haveI : IsProbabilityMeasure ((passWord k s v).field k) := (h73 s v hv).2.1
  exact (Measure.isProbabilityMeasure_map_iff
    ((measurable_encodePS k u).comp (measurable_fst.comp
      ((measurable_stepCodePS k s).iterate m |>.comp (measurable_const.prodMk measurable_id)))).aemeasurable).2 inferInstance

/-- Pure algebraic validity of `canonRemConnect`: for any ordered `DistinctNonzero` word `w`,
any `y₀ ∈ {0} ∪ s.opp.ray` bounding all `s.opp`-marks (`|m.1| ≤ |y₀|`), and any `lam > 0`,
`canonRemConnect s w y₀ lam` is a valid `Wall`! Works for ALL `k ∈ (0, 4]` and all walls `u`. -/
theorem canonRemConnect_valid {s : Side} {w : Word} (ho : w.ordered) (hd : DistinctNonzero w)
    {y₀ lam : ℝ} (hlam : 0 < lam)
    (hy0_ray : y₀ = 0 ∨ y₀ ∈ s.opp.ray) (hle_y0 : ∀ m ∈ w.atSide s.opp, |m.1| ≤ |y₀|) :
    (canonRemConnect s w y₀ lam).valid := by
  unfold canonRemConnect
  by_cases hy0 : y₀ = 0
  · simp only [hy0, ↓reduceIte, Wall.valid]
    exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  · have hy0_in : y₀ ∈ s.opp.ray := hy0_ray.resolve_left hy0
    simp only [hy0, hlam, ↓reduceIte]
    set L := w.atSide s.opp
    -- Helper: any filtered sublist of a list with positive, pairwise strictly increasing `.1` coordinates gives a valid `Wall`!
    have hvalid_of_pair : ∀ (b : ℝ) (l : List (ℝ × ℝ)),
        (∀ p ∈ l, 0 < p.1) → l.Pairwise (fun p q => p.1 < q.1) →
        (Wall.mk b (l.filter fun p => decide (p.2 ≠ 0))).valid := fun b l hpos hpw => by
      have hpos' : ∀ p ∈ l.filter (fun p => decide (p.2 ≠ 0)), 0 < p.1 := fun p hp =>
        hpos p (List.mem_filter.1 hp).1
      have hpw' : (l.filter fun p => decide (p.2 ≠ 0)).Pairwise (fun p q => p.1 < q.1) := hpw.filter _
      exact ⟨fun i j hij => List.pairwise_iff_get.1 hpw' i j hij, fun i => hpos' _ (List.get_mem _ i)⟩
    have hm_ray : ∀ m ∈ L, m.1 ≠ 0 → m.1 ∈ s.opp.ray := fun m hm hne => by
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.1 hm
      cases s
      · exact lt_of_le_of_ne (ho.2.1 ⟨idx, hidx⟩) (Ne.symm hne)
      · exact lt_of_le_of_ne (ho.1 ⟨idx, hidx⟩) hne
    apply hvalid_of_pair
    · intro p hp
      rcases List.mem_append.1 hp with hm | hlast
      · obtain ⟨m, hm_in, rfl⟩ := List.mem_map.1 hm
        have hm_bef := (List.mem_filter.1 hm_in).1
        have hm_nz : m.1 ≠ 0 := of_decide_eq_true (List.mem_filter.1 hm_in).2
        have hm_L : m ∈ L := List.mem_reverse.1 (List.mem_filter.1 hm_bef).1
        have hm_ney : m.1 ≠ y₀ := of_decide_eq_true (List.mem_filter.1 hm_bef).2
        have hm_r := hm_ray m hm_L hm_nz
        have hle := hle_y0 m hm_L
        have hlt_ord : 0 < s.sign * (m.1 - y₀) := by
          cases s
          · simp only [Side.opp, Side.ray, Side.sign] at hy0_in hm_r ⊢
            rw [abs_of_pos (by linarith : 0 < m.1), abs_of_pos (by linarith : 0 < y₀)] at hle
            have : m.1 < y₀ := lt_of_le_of_ne hle hm_ney
            linarith
          · simp only [Side.opp, Side.ray, Side.sign] at hy0_in hm_r ⊢
            rw [abs_of_neg (by linarith : m.1 < 0), abs_of_neg (by linarith : y₀ < 0)] at hle
            have : y₀ < m.1 := lt_of_le_of_ne (by linarith) hm_ney.symm
            linarith
        exact div_pos hlt_ord hlam
      · rw [List.mem_singleton] at hlast; subst hlast
        have hpos : 0 < s.sign * (0 - y₀) := by
          cases s <;> simp [Side.opp, Side.ray, Side.sign] at hy0_in ⊢ <;> linarith
        exact div_pos hpos hlam
    · rw [List.pairwise_append]
      refine ⟨?_, List.pairwise_singleton _ _, ?_⟩
      · rw [List.pairwise_map]
        -- `L.reverse` is pairwise strictly increasing in `s.sign * (· - y₀)` among nonzero marks!
        have hpw_rev : L.reverse.Pairwise (fun a b => a.1 = 0 ∨ b.1 = 0 ∨ s.sign * (a.1 - y₀) / lam < s.sign * (b.1 - y₀) / lam) := by
          rw [List.pairwise_iff_getElem]
          intro i j hi hj hij
          by_cases ha0 : L.reverse[i].1 = 0; · exact Or.inl ha0
          by_cases hb0 : L.reverse[j].1 = 0; · exact Or.inr (Or.inl hb0)
          right; right
          have hiL : L.length - 1 - i < L.length := by rw [List.length_reverse] at hi; omega
          have hjL : L.length - 1 - j < L.length := by rw [List.length_reverse] at hj; omega
          have hji : L.length - 1 - j < L.length - 1 - i := by rw [List.length_reverse] at hi hj; omega
          have hai : L.reverse[i] = L[L.length - 1 - i] := List.getElem_reverse hi
          have hbj : L.reverse[j] = L[L.length - 1 - j] := List.getElem_reverse hj
          have hne_ab : L[L.length - 1 - i].1 ≠ L[L.length - 1 - j].1 := fun heq => by
            have h1 := hd s.opp ⟨L.length - 1 - i, hiL⟩ ⟨L.length - 1 - j, hjL⟩
              (by simpa [List.get_eq_getElem, ← hai] using ha0)
              (by simpa [List.get_eq_getElem] using heq)
            exact absurd (congrArg Fin.val h1) (by omega)
          rw [hai, hbj]
          apply div_lt_div_of_pos_right _ hlam
          cases s
          · have hle : L[L.length - 1 - j].1 ≤ L[L.length - 1 - i].1 :=
              ho.2.2 (show (⟨L.length - 1 - j, hjL⟩ : Fin L.length) ≤ ⟨L.length - 1 - i, hiL⟩ from le_of_lt hji)
            have hlt : L[L.length - 1 - j].1 < L[L.length - 1 - i].1 := lt_of_le_of_ne hle hne_ab.symm
            simp only [Side.sign]; linarith
          · have hle : L[L.length - 1 - i].1 ≤ L[L.length - 1 - j].1 :=
              ho.1.2 (show (⟨L.length - 1 - j, hjL⟩ : Fin L.length) ≤ ⟨L.length - 1 - i, hiL⟩ from le_of_lt hji)
            have hlt : L[L.length - 1 - i].1 < L[L.length - 1 - j].1 := lt_of_le_of_ne hle hne_ab
            simp only [Side.sign]; linarith
        have hpw_filt := (hpw_rev.filter (fun m => decide (m.1 ≠ y₀))).filter (fun m => decide (m.1 ≠ 0))
        exact List.Pairwise.imp_of_mem (fun {a b} ha hb hrel => by
          have ha0 : a.1 ≠ 0 := of_decide_eq_true (List.mem_filter.1 ha).2
          have hb0 : b.1 ≠ 0 := of_decide_eq_true (List.mem_filter.1 hb).2
          exact (hrel.resolve_left ha0).resolve_left hb0) hpw_filt
      · intro a ha b hb
        rw [List.mem_singleton] at hb; subst hb
        obtain ⟨m, hm_in, rfl⟩ := List.mem_map.1 ha
        have hm_bef := (List.mem_filter.1 hm_in).1
        have hm_nz : m.1 ≠ 0 := of_decide_eq_true (List.mem_filter.1 hm_in).2
        have hm_L : m ∈ L := List.mem_reverse.1 (List.mem_filter.1 hm_bef).1
        have hm_r := hm_ray m hm_L hm_nz
        have hlt : s.sign * (m.1 - y₀) < s.sign * (0 - y₀) := by
          cases s <;> simp [Side.opp, Side.ray, Side.sign] at hm_r ⊢ <;> linarith
        exact div_lt_div_of_pos_right hlt hlam

/-- Uniqueness of reduced valid `Wall`s from their cumulative function `Wall.val` on `[0, ∞)`. -/
theorem wall_eq_of_val_eq_reduced {u₁ u₂ : Wall} (h1 : u₁.valid) (h2 : u₂.valid)
    (hnz1 : ∀ i : u₁.Idx, u₁.diff i ≠ 0) (hnz2 : ∀ i : u₂.Idx, u₂.diff i ≠ 0)
    (hval : ∀ r : ℝ, 0 ≤ r → u₁.val r = u₂.val r) : u₁ = u₂ := by
  have hbot : u₁.bottom = u₂.bottom := by
    have h0 := hval 0 le_rfl
    have hz : ∀ (u : Wall), u.valid → u.val 0 = u.bottom := fun u hu => by
      unfold Wall.val
      have : ∀ i : u.Idx, ¬ u.pos i ≤ 0 := fun i => not_le.2 (hu.2 i)
      simp [this]
    rw [← hz u₁ h1, ← hz u₂ h2, h0]
  -- Left-limit `u.prior r` is determined by `u.val` on `(0, r)`, hence `u₁.prior r = u₂.prior r` for all `r > 0`!
  have hprior_eq : ∀ r : ℝ, 0 < r → u₁.prior r = u₂.prior r := fun r hr => by
    let S₁ : Finset u₁.Idx := Finset.univ.filter fun i => u₁.pos i < r
    let S₂ : Finset u₂.Idx := Finset.univ.filter fun i => u₂.pos i < r
    let m₁ : ℝ := if hS : S₁.Nonempty then S₁.sup' hS u₁.pos else 0
    let m₂ : ℝ := if hS : S₂.Nonempty then S₂.sup' hS u₂.pos else 0
    have hm1_lt : m₁ < r := by
      dsimp only [m₁]; split_ifs with hS
      · obtain ⟨i, hi, heq⟩ := Finset.exists_mem_eq_sup' hS u₁.pos; rw [← heq]; exact (Finset.mem_filter.1 hi).2
      · exact hr
    have hm2_lt : m₂ < r := by
      dsimp only [m₂]; split_ifs with hS
      · obtain ⟨i, hi, heq⟩ := Finset.exists_mem_eq_sup' hS u₂.pos; rw [← heq]; exact (Finset.mem_filter.1 hi).2
      · exact hr
    have hm1_nn : 0 ≤ m₁ := by
      dsimp only [m₁]; split_ifs with hS
      · obtain ⟨i, hi⟩ := hS; exact (h1.2 i).le.trans (Finset.le_sup' u₁.pos hi)
      · exact le_rfl
    set x : ℝ := (max m₁ m₂ + r) / 2
    have hx_gt1 : m₁ < x := by linarith [le_max_left m₁ m₂, max_lt hm1_lt hm2_lt]
    have hx_gt2 : m₂ < x := by linarith [le_max_right m₁ m₂, max_lt hm1_lt hm2_lt]
    have hx_lt : x < r := by linarith [max_lt hm1_lt hm2_lt]
    have hx_nn : 0 ≤ x := le_trans hm1_nn hx_gt1.le
    have hpr1 : u₁.prior r = u₁.val x := by
      unfold Wall.prior Wall.val; congr 1; refine Finset.sum_congr rfl fun i _ => ?_
      have hiff : u₁.pos i < r ↔ u₁.pos i ≤ x := ⟨fun hlt => by
        have hi : i ∈ S₁ := Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt⟩
        have hle : u₁.pos i ≤ m₁ := by dsimp only [m₁]; rw [dif_pos ⟨i, hi⟩]; exact Finset.le_sup' u₁.pos hi
        linarith, fun hle => hle.trans_lt hx_lt⟩
      simp [hiff]
    have hpr2 : u₂.prior r = u₂.val x := by
      unfold Wall.prior Wall.val; congr 1; refine Finset.sum_congr rfl fun i _ => ?_
      have hiff : u₂.pos i < r ↔ u₂.pos i ≤ x := ⟨fun hlt => by
        have hi : i ∈ S₂ := Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt⟩
        have hle : u₂.pos i ≤ m₂ := by dsimp only [m₂]; rw [dif_pos ⟨i, hi⟩]; exact Finset.le_sup' u₂.pos hi
        linarith, fun hle => hle.trans_lt hx_lt⟩
      simp [hiff]
    rw [hpr1, hpr2, hval x hx_nn]
  -- Jump at `r`: for any valid wall `u`, `u.val r - u.prior r = u.diff i` at `r = u.pos i`, and `0` otherwise!
  have hjump : ∀ (u : Wall), u.valid → ∀ r : ℝ,
      u.val r - u.prior r = ∑ i : u.Idx, if u.pos i = r then u.diff i else 0 := fun u _ r => by
    unfold Wall.val Wall.prior
    rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases lt_trichotomy (u.pos i) r with hlt | heq | hgt
    · simp [hlt, hlt.le, hlt.ne]
    · simp [heq]
    · simp [not_le.2 hgt, not_lt.2 hgt.le, hgt.ne']
  have hjump_at : ∀ (u : Wall) (hu : u.valid) (i : u.Idx), u.val (u.pos i) - u.prior (u.pos i) = u.diff i := fun u hu i => by
    rw [hjump u hu (u.pos i), Finset.sum_eq_single i]
    · simp
    · intro j _ hji; rw [if_neg (fun heq => hji (hu.1.injective heq))]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  have hjump_off : ∀ (u : Wall) (hu : u.valid) {r : ℝ}, (∀ i, u.pos i ≠ r) → u.val r - u.prior r = 0 := fun u hu r hne => by
    rw [hjump u hu r]; exact Finset.sum_eq_zero fun i _ => if_neg (hne i)
  -- Hence `Finset.univ.image u₁.pos = Finset.univ.image u₂.pos`!
  have himg : Finset.univ.image u₁.pos = Finset.univ.image u₂.pos := by
    ext r; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      by_contra hnone; push_neg at hnone
      have h1_eq := hjump_at u₁ h1 i
      have h2_eq := hjump_off u₂ h2 hnone
      rw [hval (u₁.pos i) (h1.2 i).le, hprior_eq (u₁.pos i) (h1.2 i)] at h1_eq
      exact hnz1 i (h1_eq.symm.trans h2_eq)
    · rintro ⟨j, rfl⟩
      by_contra hnone; push_neg at hnone
      have h2_eq := hjump_at u₂ h2 j
      have h1_eq := hjump_off u₁ h1 hnone
      rw [← hval (u₂.pos j) (h2.2 j).le, ← hprior_eq (u₂.pos j) (h2.2 j)] at h2_eq
      exact hnz2 j (h2_eq.symm.trans h1_eq)
  have hlen : u₁.steps.length = u₂.steps.length := by
    have hc1 : (Finset.univ.image u₁.pos).card = u₁.steps.length := by
      rw [Finset.card_image_of_injective _ h1.1.injective, Finset.card_fin]
    have hc2 : (Finset.univ.image u₂.pos).card = u₂.steps.length := by
      rw [Finset.card_image_of_injective _ h2.1.injective, Finset.card_fin]
    rw [← hc1, ← hc2, himg]
  -- Two `StrictMono` functions on `Fin n` with the same image are equal!
  have hpos_eq : ∀ i : u₁.Idx, u₁.pos i = u₂.pos (Fin.cast hlen i) := by
    let e₁ : Fin u₁.steps.length ↪o ℝ := OrderEmbedding.ofStrictMono u₁.pos h1.1
    let e₂ : Fin u₁.steps.length ↪o ℝ := OrderEmbedding.ofStrictMono (fun i => u₂.pos (Fin.cast hlen i))
      (fun a b hab => h2.1 (by exact hab))
    have h1_eq := Finset.orderEmbOfFin_unique (s := Finset.univ.image u₁.pos)
      (h := by rw [Finset.card_image_of_injective _ h1.1.injective, Finset.card_fin])
      (f := e₁) (fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i)) h1.1
    have h2_eq := Finset.orderEmbOfFin_unique (s := Finset.univ.image u₁.pos)
      (h := by rw [Finset.card_image_of_injective _ h1.1.injective, Finset.card_fin])
      (f := e₂) (fun i => by rw [himg]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _))
      (fun a b hab => h2.1 (by exact hab))
    intro i; exact (congrFun h1_eq i).trans (congrFun h2_eq i).symm
  cases u₁ with | mk b₁ s₁ => cases u₂ with | mk b₂ s₂ =>
    congr 1
    refine List.ext_getElem hlen fun i hi1 hi2 => Prod.ext ?_ ?_
    · simpa [Wall.pos, List.get_eq_getElem] using hpos_eq ⟨i, hi1⟩
    · have hp := hpos_eq ⟨i, hi1⟩
      have hd1 := hjump_at ⟨b₁, s₁⟩ h1 ⟨i, hi1⟩
      have hd2 := hjump_at ⟨b₂, s₂⟩ h2 ⟨i, hi2⟩
      have hvp : (Wall.mk b₁ s₁).val ((Wall.mk b₁ s₁).pos ⟨i, hi1⟩) - (Wall.mk b₁ s₁).prior ((Wall.mk b₁ s₁).pos ⟨i, hi1⟩) =
          (Wall.mk b₂ s₂).val ((Wall.mk b₂ s₂).pos ⟨i, hi2⟩) - (Wall.mk b₂ s₂).prior ((Wall.mk b₂ s₂).pos ⟨i, hi2⟩) := by
        rw [hval _ (h1.2 ⟨i, hi1⟩).le, hprior_eq _ (h1.2 ⟨i, hi1⟩)]; congr 2 <;> exact hp
      simpa [Wall.diff, List.get_eq_getElem] using hd1.symm.trans (hvp.trans hd2)

/-- Exact evaluation of `canonRemConnect`: for any `r > 0` avoiding the marks (`y₀ + s.sign * (lam * r) ∉ w.marks ∪ {0}`),
`s.sign * lam k * (-1 + (canonRemConnect s w y₀ lam).val r) = w.heights k (y₀ + s.sign * (lam * r))`! -/
theorem canonRemConnect_val_eq {k : ℝ} {s : Side} {w : Word} (ho : w.ordered)
    (hE : w.sites s ∩ s.ray = ∅) {y₀ lam : ℝ} (hlam : 0 < lam)
    (hy0_ray : y₀ = 0 ∨ y₀ ∈ s.opp.ray) (hle_y0 : ∀ m ∈ w.atSide s.opp, |m.1| ≤ |y₀|)
    {r : ℝ} (hr : 0 < r) (hoff : y₀ + s.sign * (lam * r) ∉ w.marks) (hne0 : y₀ + s.sign * (lam * r) ≠ 0) :
    s.sign * InteractingSLE.sleLambda k * (-1 + (canonRemConnect s w y₀ lam).val r) =
      w.heights k (y₀ + s.sign * (lam * r)) := by
  have hcum_s : ∀ t : ℝ, 0 ≤ t → w.cum s t = w.cum s 0 := fun t ht => by
    unfold Word.cum; refine Finset.sum_congr rfl fun i _ => ?_
    have h0 : ((w.atSide s).get i).1 = 0 := by
      by_contra hne
      have hray : ((w.atSide s).get i).1 ∈ s.ray := by
        cases s
        · exact lt_of_le_of_ne (ho.1 i) hne
        · exact lt_of_le_of_ne (ho.2.1 i) (Ne.symm hne)
      have hmem : ((w.atSide s).get i).1 ∈ w.sites s ∩ s.ray :=
        ⟨⟨((w.atSide s).get i).2, List.get_mem _ i⟩, hray⟩
      rw [hE] at hmem; exact hmem
    simp [h0, ht]
  have hht_s : ∀ x : ℝ, x ∈ s.ray → w.heights k x = s.sign * InteractingSLE.sleLambda k * (1 + w.cum s |x|) := fun x hx => by
    unfold Word.heights InteractingSLE.forceBoundaryData
    cases s
    · have hxn : x < 0 := by have : 0 < (-1 : ℝ) * x := hx; linarith
      simp only [hxn, ↓reduceIte, Side.sign, neg_one_mul]; unfold Word.cum; simp [Word.atSide, Word.xL, Word.ρL]
    · have hxp : 0 < x := by simpa [Side.ray, Side.sign] using hx
      simp only [not_lt.2 hxp.le, ↓reduceIte, Side.sign, one_mul]; unfold Word.cum; simp [Word.atSide, Word.xR, Word.ρR]
  have hht_opp : ∀ x : ℝ, x ∈ s.opp.ray → w.heights k x = s.sign * InteractingSLE.sleLambda k * (-1 - w.cum s.opp |x|) := fun x hx => by
    unfold Word.heights InteractingSLE.forceBoundaryData
    cases s
    · have hxp : 0 < x := by simpa [Side.opp, Side.ray, Side.sign] using hx
      simp only [not_lt.2 hxp.le, ↓reduceIte, Side.sign, neg_one_mul]; unfold Word.cum
      simp only [Word.atSide, Side.opp, Side.select, Word.xR, Word.ρR]; ring
    · have hxn : x < 0 := by have : 0 < (-1 : ℝ) * x := hx; linarith
      simp only [hxn, ↓reduceIte, Side.sign, one_mul]; unfold Word.cum
      simp only [Word.atSide, Side.opp, Side.select, Word.xL, Word.ρL]; ring
  -- Helper: filtering out `p.2 = 0` from a list of steps does not change `Wall.val`!
  have hval_filter_nz : ∀ (b : ℝ) (l : List (ℝ × ℝ)),
      (Wall.mk b (l.filter fun p => decide (p.2 ≠ 0))).val r =
      b + (l.map fun p => if p.1 ≤ r then p.2 else 0).sum := fun b l => by
    unfold Wall.val; congr 1
    have hsum_list : ∀ (L' : List (ℝ × ℝ)),
        (∑ i : Fin L'.length, if (L'.get i).1 ≤ r then (L'.get i).2 else 0) =
        (L'.map fun p => if p.1 ≤ r then p.2 else 0).sum := fun L' => by
      induction L' with
      | nil => simp
      | cons a tl ih => simp [Fin.sum_univ_succ, ih]
    rw [hsum_list]
    induction l with
    | nil => simp
    | cons a tl ih =>
      by_cases ha : a.2 = 0
      · simp [ha, ih]
      · simp [ha, ih]
  unfold canonRemConnect
  by_cases hy0 : y₀ = 0
  · subst hy0; simp only [↓reduceIte, zero_add, Wall.val, List.length_nil, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    have hx_ray : s.sign * (lam * r) ∈ s.ray := by
      show 0 < s.sign * (s.sign * (lam * r)); rw [← mul_assoc, Side.sign_sq, one_mul]; exact mul_pos hlam hr
    rw [hht_s _ hx_ray, hcum_s _ (abs_nonneg _)]; ring
  · have hy0_in : y₀ ∈ s.opp.ray := hy0_ray.resolve_left hy0
    simp only [hy0, hlam, ↓reduceIte]
    rw [hval_filter_nz]
    set L := w.atSide s.opp
    set x := y₀ + s.sign * (lam * r)
    have hfold : ∀ (l : List (ℝ × ℝ)) (acc : ℝ), l.foldl (fun a m => a + m.2) acc = acc + (l.map Prod.snd).sum := fun l => by
      induction l with
      | nil => intro acc; simp
      | cons a tl ih => intro acc; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; ring
    rw [hfold, zero_add, List.map_append, List.sum_append, List.map_map, List.map_singleton, List.sum_singleton]
    -- Rewrite the `before` sum and `inner` sum via `L.reverse`!
    have hbef_sum : ((L.reverse.filter fun m => decide (m.1 ≠ y₀)).map Prod.snd).sum =
        (L.map fun m => if m.1 ≠ y₀ then m.2 else 0).sum := by
      rw [← List.sum_reverse, ← List.map_reverse]
      have hrev : ∀ l : List (ℝ × ℝ), ((l.filter fun m => decide (m.1 ≠ y₀)).map Prod.snd).sum =
          (l.map fun m => if m.1 ≠ y₀ then m.2 else 0).sum := fun l => by
        induction l with | nil => simp | cons a tl ih => by_cases h : a.1 = y₀ <;> simp [h, ih]
      rw [← hrev, List.reverse_reverse, hrev]; simp [List.map_reverse]
    have hinn_sum : (((L.reverse.filter fun m => decide (m.1 ≠ y₀)).filter fun m => decide (m.1 ≠ 0)).map
        ((fun p : ℝ × ℝ => if p.1 ≤ r then p.2 else 0) ∘ fun m => (s.sign * (m.1 - y₀) / lam, m.2))).sum =
        (L.map fun m => if m.1 ≠ y₀ ∧ m.1 ≠ 0 ∧ s.sign * (m.1 - y₀) / lam ≤ r then m.2 else 0).sum := by
      have hgen : ∀ l : List (ℝ × ℝ),
          (((l.filter fun m => decide (m.1 ≠ y₀)).filter fun m => decide (m.1 ≠ 0)).map
            ((fun p : ℝ × ℝ => if p.1 ≤ r then p.2 else 0) ∘ fun m => (s.sign * (m.1 - y₀) / lam, m.2))).sum =
          (l.map fun m => if m.1 ≠ y₀ ∧ m.1 ≠ 0 ∧ s.sign * (m.1 - y₀) / lam ≤ r then m.2 else 0).sum := fun l => by
        induction l with
        | nil => simp
        | cons a tl ih =>
          by_cases h1 : a.1 = y₀ <;> by_cases h2 : a.1 = 0 <;> simp [h1, h2, ih]
      rw [hgen, List.map_reverse, List.sum_reverse]
    rw [hbef_sum, hinn_sum]
    have hcum_opp_list : ∀ t : ℝ, w.cum s.opp t = (L.map fun m => if |m.1| ≤ t then m.2 else 0).sum := fun t => by
      unfold Word.cum
      have hsum_l : ∀ l : List (ℝ × ℝ), (∑ i : Fin l.length, if |(l.get i).1| ≤ t then (l.get i).2 else 0) =
          (l.map fun m => if |m.1| ≤ t then m.2 else 0).sum := fun l => by
        induction l with | nil => simp | cons a tl ih => simp [Fin.sum_univ_succ, ih]
      exact hsum_l L
    have hnot_eq : ∀ m ∈ L, m.1 ≠ x := fun m hm heq =>
      hoff (by
        rw [← heq]
        have hmem : m.1 ∈ w.sites s.opp := ⟨m.2, hm⟩
        cases s <;> [exact Or.inr hmem; exact Or.inl hmem])
    have hr0_iff : s.sign * (0 - y₀) / lam ≤ r ↔ x ∈ s.ray := by
      rw [div_le_iff₀ hlam]
      have h1 : s.sign * x = s.sign * y₀ + lam * r := by
        show s.sign * (y₀ + s.sign * (lam * r)) = _; rw [mul_add, ← mul_assoc, Side.sign_sq, one_mul]
      constructor
      · intro hle
        show 0 < s.sign * x
        have hne_sx : s.sign * x ≠ 0 := mul_ne_zero (by cases s <;> norm_num [Side.sign]) hne0
        have : 0 ≤ s.sign * x := by rw [h1]; linarith [show s.sign * (0 - y₀) = -(s.sign * y₀) by ring]
        exact lt_of_le_of_ne this hne_sx.symm
      · intro hx; have : 0 < s.sign * x := hx; rw [h1] at this; linarith [show s.sign * (0 - y₀) = -(s.sign * y₀) by ring]
    by_cases hx_s : x ∈ s.ray
    · rw [if_pos (hr0_iff.2 hx_s), hht_s x hx_s, hcum_s _ (abs_nonneg _)]
      -- Every `m ∈ L` with `m.1 ≠ y₀ ∧ m.1 ≠ 0` satisfies `s.sign * (m.1 - y₀) / lam ≤ r`!
      have hall_le : ∀ m ∈ L, m.1 ≠ y₀ → m.1 ≠ 0 → s.sign * (m.1 - y₀) / lam ≤ r := fun m hm _ hmnz => by
        have hm_r : m.1 ∈ s.opp.ray := by
          obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.1 hm
          cases s; · exact lt_of_le_of_ne (ho.2.1 ⟨idx, hidx⟩) (Ne.symm hmnz)
          · exact lt_of_le_of_ne (ho.1 ⟨idx, hidx⟩) hmnz
        have hlt : s.sign * (m.1 - y₀) < s.sign * (0 - y₀) := by cases s <;> simp [Side.opp, Side.ray, Side.sign] at hm_r ⊢ <;> linarith
        exact (div_lt_div_of_pos_right hlt hlam).le.trans (hr0_iff.2 hx_s)
      have hdiff : -(L.map fun m => if m.1 ≠ y₀ then m.2 else 0).sum +
          (L.map fun m => if m.1 ≠ y₀ ∧ m.1 ≠ 0 ∧ s.sign * (m.1 - y₀) / lam ≤ r then m.2 else 0).sum =
          -w.cum s.opp 0 := by
        rw [hcum_opp_list 0]
        have hcomb : ∀ l : List (ℝ × ℝ), (∀ m ∈ l, m.1 ≠ y₀ → m.1 ≠ 0 → s.sign * (m.1 - y₀) / lam ≤ r) →
            -(l.map fun m => if m.1 ≠ y₀ then m.2 else 0).sum +
            (l.map fun m => if m.1 ≠ y₀ ∧ m.1 ≠ 0 ∧ s.sign * (m.1 - y₀) / lam ≤ r then m.2 else 0).sum =
            -(l.map fun m => if |m.1| ≤ 0 then m.2 else 0).sum := fun l hl => by
          induction l with
          | nil => simp
          | cons a tl ih =>
            have ha := hl a (List.mem_cons_self _ _)
            have htl := ih fun m hm => hl m (List.mem_cons_of_mem _ hm)
            simp only [List.map_cons, List.sum_cons]
            by_cases h0 : a.1 = 0
            · have hney : a.1 ≠ y₀ := h0.symm ▸ Ne.symm hy0
              simp only [h0, hney, ne_eq, not_false_eq_true, not_true_eq_false, false_and, and_false, ↓reduceIte, abs_zero, le_refl]; linarith
            · by_cases hy : a.1 = y₀
              · simp only [hy, ne_eq, not_true_eq_false, false_and, ↓reduceIte, abs_nonpos_iff, hy0]; linarith
              · simp only [h0, hy, ne_eq, not_false_eq_true, ha hy h0, and_self, ↓reduceIte, abs_nonpos_iff]; linarith
        exact hcomb L hall_le
      have hval_final : -(L.map fun m => if m.1 ≠ y₀ then m.2 else 0).sum +
          ((L.map fun m => if m.1 ≠ y₀ ∧ m.1 ≠ 0 ∧ s.sign * (m.1 - y₀) / lam ≤ r then m.2 else 0).sum +
            (2 + w.cum s 0 + w.cum s.opp 0)) = 2 + w.cum s 0 := by linarith
      rw [hval_final]; ring
    · have hx_opp : x ∈ s.opp.ray := by
        cases s <;> (simp only [Side.opp, Side.ray, Side.sign] at hx_s ⊢; push_neg at hx_s;
          have : x < 0 ∨ 0 < x := lt_or_gt_of_ne hne0; rcases this with h | h <;> linarith)
      rw [if_neg (mt hr0_iff.1 hx_s), add_zero, hht_opp x hx_opp]
      have hdiff : -(L.map fun m => if m.1 ≠ y₀ then m.2 else 0).sum +
          (L.map fun m => if m.1 ≠ y₀ ∧ m.1 ≠ 0 ∧ s.sign * (m.1 - y₀) / lam ≤ r then m.2 else 0).sum =
          -w.cum s.opp |x| := by
        rw [hcum_opp_list |x|]
        have hiff_m : ∀ m ∈ L, m.1 ≠ y₀ → m.1 ≠ 0 → (s.sign * (m.1 - y₀) / lam ≤ r ↔ |x| < |m.1|) := fun m hm _ hmnz => by
          have hm_r : m.1 ∈ s.opp.ray := by
            obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.1 hm
            cases s; · exact lt_of_le_of_ne (ho.2.1 ⟨idx, hidx⟩) (Ne.symm hmnz)
            · exact lt_of_le_of_ne (ho.1 ⟨idx, hidx⟩) hmnz
          have hne_mx : m.1 ≠ x := hnot_eq m hm
          rw [div_le_iff₀ hlam]
          cases s
          · simp only [Side.opp, Side.ray, Side.sign] at hm_r hx_opp ⊢
            rw [abs_of_pos (by linarith : 0 < x), abs_of_pos (by linarith : 0 < m.1)]
            have hxdef : x = y₀ - lam * r := by dsimp only [x]; simp [Side.sign]; ring
            constructor <;> intro h <;> (by_contra hc; push_neg at hc; exact hne_mx (by linarith))
          · simp only [Side.opp, Side.ray, Side.sign] at hm_r hx_opp ⊢
            rw [abs_of_neg (by linarith : x < 0), abs_of_neg (by linarith : m.1 < 0)]
            have hxdef : x = y₀ + lam * r := by dsimp only [x]; simp [Side.sign]
            constructor <;> intro h <;> (by_contra hc; push_neg at hc; exact hne_mx (by linarith))
        have hlt_xy : |x| < |y₀| := by
          cases s
          · simp only [Side.opp, Side.ray, Side.sign] at hy0_in hx_opp
            have hxdef : x = y₀ - lam * r := by dsimp only [x]; simp [Side.sign]; ring
            rw [abs_of_pos (by linarith : 0 < x), abs_of_pos (by linarith : 0 < y₀)]; nlinarith
          · simp only [Side.opp, Side.ray, Side.sign] at hy0_in hx_opp
            have hxdef : x = y₀ + lam * r := by dsimp only [x]; simp [Side.sign]
            rw [abs_of_neg (by linarith : x < 0), abs_of_neg (by linarith : y₀ < 0)]; nlinarith
        have hcomb : ∀ l : List (ℝ × ℝ), (∀ m ∈ l, m.1 ≠ y₀ → m.1 ≠ 0 → (s.sign * (m.1 - y₀) / lam ≤ r ↔ |x| < |m.1|)) →
            -(l.map fun m => if m.1 ≠ y₀ then m.2 else 0).sum +
            (l.map fun m => if m.1 ≠ y₀ ∧ m.1 ≠ 0 ∧ s.sign * (m.1 - y₀) / lam ≤ r then m.2 else 0).sum =
            -(l.map fun m => if |m.1| ≤ |x| then m.2 else 0).sum := fun l hl => by
          induction l with
          | nil => simp
          | cons a tl ih =>
            have ha := hl a (List.mem_cons_self _ _)
            have htl := ih fun m hm => hl m (List.mem_cons_of_mem _ hm)
            simp only [List.map_cons, List.sum_cons]
            by_cases h0 : a.1 = 0
            · have hney : a.1 ≠ y₀ := h0.symm ▸ Ne.symm hy0
              simp only [h0, hney, ne_eq, not_false_eq_true, not_true_eq_false, false_and, and_false, ↓reduceIte, abs_zero, abs_nonneg]; linarith
            · by_cases hy : a.1 = y₀
              · simp only [hy, ne_eq, not_true_eq_false, false_and, ↓reduceIte, not_le.2 hlt_xy]; linarith
              · by_cases hle : |a.1| ≤ |x|
                · have hns : ¬ s.sign * (a.1 - y₀) / lam ≤ r := mt (ha hy h0).1 (not_lt.2 hle)
                  simp only [hy, h0, hns, hle, ne_eq, not_false_eq_true, and_false, ↓reduceIte]; linarith
                · have hs' : s.sign * (a.1 - y₀) / lam ≤ r := (ha hy h0).2 (not_le.1 hle)
                  simp only [hy, h0, hs', hle, ne_eq, not_false_eq_true, and_self, ↓reduceIte]; linarith
        exact hcomb L hiff_m
      rw [hdiff]; ring

/-- Pure algebraic validity of `canonRemActive` given a strictly monotone real pullback `q` on `s.opp.ray`. -/
theorem canonRemActive_valid {s : Side} {w : Word} (ho : w.ordered) (hd : DistinctNonzero w)
    {q : C(N42_1ChartRead.K, Sph)} {p : Pocket}
    (hq_eq : ∀ z : N42_1ChartRead.K, q z = p.chart z.1)
    (hp_side : p.side = s.opp)
    (hp_inj : InjOn p.chart (closure half))
    (hp_real_pre : ∀ x ∈ s.opp.ray, ∃ r ∈ s.opp.ray, p.chart (realPt r) = realPt x)
    (hp_mono : ∀ x₁ x₂ : ℝ, x₁ ∈ s.opp.ray → x₂ ∈ s.opp.ray →
      s.opp.sign * x₁ < s.opp.sign * x₂ → s.opp.sign * p.atReal x₁ < s.opp.sign * p.atReal x₂)
    {yF y₀ lam : ℝ} (hlam : 0 < lam)
    (hyF_ray : yF = 0 ∨ yF ∈ s.opp.ray) (hle_yF : ∀ m ∈ w.atSide s.opp, |m.1| ≤ |yF|)
    (hy0_eq : yF ≠ 0 → y₀ ∈ s.opp.ray ∧ p.chart (realPt y₀) = realPt yF) :
    (canonRemActive s w q yF y₀ lam).valid := by
  unfold canonRemActive
  by_cases hyF : yF = 0
  · simp only [hyF, ↓reduceIte, Wall.valid]; exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  · have hyF_in : yF ∈ s.opp.ray := hyF_ray.resolve_left hyF
    obtain ⟨hy0_in, hy0_ch⟩ := hy0_eq hyF
    simp only [hyF, hlam, ↓reduceIte]
    set L := w.atSide s.opp
    have hpre_at : ∀ x ∈ s.opp.ray, realInvOf (realPt x) q ∈ s.opp.ray ∧ p.chart (realPt (realInvOf (realPt x) q)) = realPt x ∧
        p.atReal (realInvOf (realPt x) q) = x := fun x hx => by
      obtain ⟨r, hr, hch⟩ := hp_real_pre x hx
      have hu : ∀ z : N42_1ChartRead.K, q z = realPt x → z = ⟨realPt r, N4_5J.realPt_mem_closure _⟩ := fun z hz =>
        Subtype.ext (hp_inj z.2 (N4_5J.realPt_mem_closure r) (by rw [← hq_eq z, hz, hch]))
      have hinv : realInvOf (realPt x) q = r := realInvOf_eq hu (by rw [hq_eq, hch])
      refine ⟨hinv ▸ hr, hinv ▸ hch, ?_⟩
      show (value (p.chart (realPt (realInvOf (realPt x) q)))).re = x
      rw [hinv, hch]; simp [realPt, value]
    have hinv_mono : ∀ x₁ x₂ : ℝ, x₁ ∈ s.opp.ray → x₂ ∈ s.opp.ray →
        s.opp.sign * x₁ < s.opp.sign * x₂ →
        s.opp.sign * realInvOf (realPt x₁) q < s.opp.sign * realInvOf (realPt x₂) q := fun x₁ x₂ hx₁ hx₂ hlt => by
      have hp1 := hpre_at x₁ hx₁; have hp2 := hpre_at x₂ hx₂
      by_contra hge; push_neg at hge
      rcases eq_or_lt_of_le hge with heq | hgt
      · have hr_eq : realInvOf (realPt x₂) q = realInvOf (realPt x₁) q :=
          mul_left_cancel₀ (show s.opp.sign ≠ 0 by cases s <;> norm_num [Side.opp, Side.sign]) heq
        have hx_eq : x₂ = x₁ := by rw [← hp2.2.2, ← hp1.2.2, hr_eq]
        rw [hx_eq] at hlt; exact lt_irrefl _ hlt
      · have h2 := hp_mono _ _ hp2.1 hp1.1 hgt; rw [hp2.2.2, hp1.2.2] at h2; linarith
    have hy0_inv : realInvOf (realPt yF) q = y₀ := by
      have hu : ∀ z : N42_1ChartRead.K, q z = realPt yF → z = ⟨realPt y₀, N4_5J.realPt_mem_closure _⟩ := fun z hz =>
        Subtype.ext (hp_inj z.2 (N4_5J.realPt_mem_closure y₀) (by rw [← hq_eq z, hz, hy0_ch]))
      exact realInvOf_eq hu (by rw [hq_eq, hy0_ch])
    have hvalid_of_pair : ∀ (b : ℝ) (l : List (ℝ × ℝ)),
        (∀ p ∈ l, 0 < p.1) → l.Pairwise (fun p q => p.1 < q.1) →
        (Wall.mk b (l.filter fun p => decide (p.2 ≠ 0))).valid := fun b l hpos hpw =>
      ⟨fun i j hij => List.pairwise_iff_get.1 (hpw.filter _) i j hij,
       fun i => hpos _ (List.mem_filter.1 (List.get_mem _ i)).1⟩
    have hm_ray : ∀ m ∈ L, m.1 ≠ 0 → m.1 ∈ s.opp.ray := fun m hm hne => by
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.1 hm
      cases s; · exact lt_of_le_of_ne (ho.2.1 ⟨idx, hidx⟩) (Ne.symm hne)
      · exact lt_of_le_of_ne (ho.1 ⟨idx, hidx⟩) hne
    apply hvalid_of_pair
    · intro pr hpr
      rcases List.mem_append.1 hpr with hm | hlast
      · obtain ⟨m, hm_in, rfl⟩ := List.mem_map.1 hm
        have hm_bef := (List.mem_filter.1 hm_in).1
        have hm_nz : m.1 ≠ 0 := of_decide_eq_true (List.mem_filter.1 hm_in).2
        have hm_L : m ∈ L := List.mem_reverse.1 (List.mem_filter.1 hm_bef).1
        have hm_ney : m.1 ≠ yF := of_decide_eq_true (List.mem_filter.1 hm_bef).2
        have hm_r := hm_ray m hm_L hm_nz
        have hle := hle_yF m hm_L
        have hlt_m : s.opp.sign * m.1 < s.opp.sign * yF := by
          cases s
          · simp only [Side.opp, Side.ray, Side.sign] at hyF_in hm_r ⊢
            rw [abs_of_pos (by linarith : 0 < m.1), abs_of_pos (by linarith : 0 < yF)] at hle
            linarith [lt_of_le_of_ne hle hm_ney]
          · simp only [Side.opp, Side.ray, Side.sign] at hyF_in hm_r ⊢
            rw [abs_of_neg (by linarith : m.1 < 0), abs_of_neg (by linarith : yF < 0)] at hle
            linarith [lt_of_le_of_ne (by linarith : yF ≤ m.1) hm_ney.symm]
        have hlt_inv := hinv_mono m.1 yF hm_r hyF_in hlt_m
        rw [hy0_inv] at hlt_inv
        have hpos : 0 < s.sign * (realInvOf (realPt m.1) q - y₀) := by
          cases s <;> simp only [Side.opp, Side.sign] at hlt_inv ⊢ <;> linarith
        exact div_pos hpos hlam
      · rw [List.mem_singleton] at hlast; subst hlast
        have hpos : 0 < s.sign * (0 - y₀) := by cases s <;> simp [Side.opp, Side.ray, Side.sign] at hy0_in ⊢ <;> linarith
        exact div_pos hpos hlam
    · rw [List.pairwise_append]
      refine ⟨?_, List.pairwise_singleton _ _, ?_⟩
      · rw [List.pairwise_map]
        have hpw_rev : L.reverse.Pairwise (fun a b => a.1 = 0 ∨ b.1 = 0 ∨
            s.sign * (realInvOf (realPt a.1) q - y₀) / lam < s.sign * (realInvOf (realPt b.1) q - y₀) / lam) := by
          rw [List.pairwise_iff_getElem]; intro i j hi hj hij
          by_cases ha0 : L.reverse[i].1 = 0; · exact Or.inl ha0
          by_cases hb0 : L.reverse[j].1 = 0; · exact Or.inr (Or.inl hb0)
          right; right
          have hiL : L.length - 1 - i < L.length := by rw [List.length_reverse] at hi; omega
          have hjL : L.length - 1 - j < L.length := by rw [List.length_reverse] at hj; omega
          have hji : L.length - 1 - j < L.length - 1 - i := by rw [List.length_reverse] at hi hj; omega
          have hai : L.reverse[i] = L[L.length - 1 - i] := List.getElem_reverse hi
          have hbj : L.reverse[j] = L[L.length - 1 - j] := List.getElem_reverse hj
          have hne_ab : L[L.length - 1 - i].1 ≠ L[L.length - 1 - j].1 := fun heq => by
            have h1 := hd s.opp ⟨L.length - 1 - i, hiL⟩ ⟨L.length - 1 - j, hjL⟩
              (by simpa [List.get_eq_getElem, ← hai] using ha0) (by simpa [List.get_eq_getElem] using heq)
            exact absurd (congrArg Fin.val h1) (by omega)
          rw [hai, hbj]
          have ha_r := hm_ray _ (List.getElem_mem hiL) (by simpa [hai] using ha0)
          have hb_r := hm_ray _ (List.getElem_mem hjL) (by simpa [hbj] using hb0)
          have hlt_ba : s.opp.sign * L[L.length - 1 - j].1 < s.opp.sign * L[L.length - 1 - i].1 := by
            cases s
            · have hle := ho.2.2 (show (⟨L.length - 1 - j, hjL⟩ : Fin L.length) ≤ ⟨L.length - 1 - i, hiL⟩ from le_of_lt hji)
              simp only [Side.opp, Side.sign]; linarith [lt_of_le_of_ne hle hne_ab.symm]
            · have hle := ho.1.2 (show (⟨L.length - 1 - j, hjL⟩ : Fin L.length) ≤ ⟨L.length - 1 - i, hiL⟩ from le_of_lt hji)
              simp only [Side.opp, Side.sign]; linarith [lt_of_le_of_ne hle hne_ab]
          have hlt_inv := hinv_mono _ _ hb_r ha_r hlt_ba
          apply div_lt_div_of_pos_right _ hlam
          cases s <;> simp only [Side.opp, Side.sign] at hlt_inv ⊢ <;> linarith
        exact List.Pairwise.imp_of_mem (fun {a b} ha hb hrel =>
          (hrel.resolve_left (of_decide_eq_true (List.mem_filter.1 ha).2)).resolve_left
            (of_decide_eq_true (List.mem_filter.1 hb).2))
          ((hpw_rev.filter (fun m => decide (m.1 ≠ yF))).filter (fun m => decide (m.1 ≠ 0)))
      · intro a ha b hb
        rw [List.mem_singleton] at hb; subst hb
        obtain ⟨m, hm_in, rfl⟩ := List.mem_map.1 ha
        have hm_bef := (List.mem_filter.1 hm_in).1
        have hm_nz : m.1 ≠ 0 := of_decide_eq_true (List.mem_filter.1 hm_in).2
        have hm_r := hm_ray m (List.mem_reverse.1 (List.mem_filter.1 hm_bef).1) hm_nz
        have hinv_r := (hpre_at m.1 hm_r).1
        have hlt : s.sign * (realInvOf (realPt m.1) q - y₀) < s.sign * (0 - y₀) := by
          cases s <;> simp [Side.opp, Side.ray, Side.sign] at hinv_r ⊢ <;> linarith
        exact div_lt_div_of_pos_right hlt hlam

/-- Exact evaluation of `canonRemActive`: for any `r > 0` avoiding `p.changes w`,
`s.sign * lam k * (-1 + (canonRemActive s w q yF y₀ lam).val r) = p.pocketHeights w k (y₀ + s.sign * (lam * r))`! -/
theorem canonRemActive_val_eq {k : ℝ} {s : Side} {w : Word} (ho : w.ordered)
    {q : C(N42_1ChartRead.K, Sph)} {p : Pocket}
    (hq_eq : ∀ z : N42_1ChartRead.K, q z = p.chart z.1)
    (hp_side : p.side = s.opp)
    (hp_inj : InjOn p.chart (closure half))
    (hp_real_pre : ∀ x ∈ s.opp.ray, ∃ r ∈ s.opp.ray, p.chart (realPt r) = realPt x)
    (hp_base_mem : ∀ x ∈ s.opp.ray, p.atReal x ∈ s.opp.ray)
    (hp_mono : ∀ x₁ x₂ : ℝ, x₁ ∈ s.opp.ray → x₂ ∈ s.opp.ray →
      s.opp.sign * x₁ < s.opp.sign * x₂ → s.opp.sign * p.atReal x₁ < s.opp.sign * p.atReal x₂)
    {yF y₀ lam : ℝ} (hlam : 0 < lam)
    (hyF_ray : yF = 0 ∨ yF ∈ s.opp.ray)
    (hy0_zero : yF = 0 → y₀ = 0)
    (hy0_eq : yF ≠ 0 → y₀ ∈ s.opp.ray ∧ p.chart (realPt y₀) = realPt yF)
    {r : ℝ} (hr : 0 < r) (hoff : y₀ + s.sign * (lam * r) ∉ p.changes w) :
    s.sign * InteractingSLE.sleLambda k * (-1 + (canonRemActive s w q yF y₀ lam).val r) =
      p.pocketHeights w k (y₀ + s.sign * (lam * r)) := by
  have hne0 : y₀ + s.sign * (lam * r) ≠ 0 := fun h0 => hoff (h0 ▸ Set.mem_insert _ _)
  have hht_opp : ∀ x : ℝ, x ∈ s.opp.ray → w.heights k x = s.sign * InteractingSLE.sleLambda k * (-1 - w.cum s.opp |x|) := fun x hx => by
    unfold Word.heights InteractingSLE.forceBoundaryData
    cases s
    · have hxp : 0 < x := by simpa [Side.opp, Side.ray, Side.sign] using hx
      simp only [not_lt.2 hxp.le, ↓reduceIte, Side.sign, neg_one_mul]; unfold Word.cum
      simp only [Word.atSide, Side.opp, Side.select, Word.xR, Word.ρR]; ring
    · have hxn : x < 0 := by have : 0 < (-1 : ℝ) * x := hx; linarith
      simp only [hxn, ↓reduceIte, Side.sign, one_mul]; unfold Word.cum
      simp only [Word.atSide, Side.opp, Side.select, Word.xL, Word.ρL]; ring
  have hval_filter_nz : ∀ (b : ℝ) (l : List (ℝ × ℝ)),
      (Wall.mk b (l.filter fun p => decide (p.2 ≠ 0))).val r =
      b + (l.map fun pr => if pr.1 ≤ r then pr.2 else 0).sum := fun b l => by
    unfold Wall.val; congr 1
    have hsum_list : ∀ (L' : List (ℝ × ℝ)),
        (∑ i : Fin L'.length, if (L'.get i).1 ≤ r then (L'.get i).2 else 0) =
        (L'.map fun pr => if pr.1 ≤ r then pr.2 else 0).sum := fun L' => by
      induction L' with | nil => simp | cons a tl ih => simp [Fin.sum_univ_succ, ih]
    rw [hsum_list]
    induction l with | nil => simp | cons a tl ih => by_cases ha : a.2 = 0 <;> simp [ha, ih]
  unfold canonRemActive Pocket.pocketHeights
  rw [hp_side]
  by_cases hyF : yF = 0
  · have hy0 : y₀ = 0 := hy0_zero hyF
    subst hyF; subst hy0
    simp only [↓reduceIte, zero_add, Wall.val, List.length_nil, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    have hnot_opp : ¬ s.sign * (lam * r) ∈ s.opp.ray := by
      have hpos : 0 < lam * r := mul_pos hlam hr
      cases s <;> simp [Side.opp, Side.ray, Side.sign] <;> linarith
    rw [if_neg hnot_opp]; cases s <;> simp [Side.opp, Side.sign]
  · have hyF_in : yF ∈ s.opp.ray := hyF_ray.resolve_left hyF
    obtain ⟨hy0_in, hy0_ch⟩ := hy0_eq hyF
    have hy0_at : p.atReal y₀ = yF := by show (value (p.chart (realPt y₀))).re = yF; rw [hy0_ch]; simp [realPt, value]
    simp only [hyF, hlam, ↓reduceIte]
    rw [hval_filter_nz]
    set L := w.atSide s.opp
    set x := y₀ + s.sign * (lam * r)
    have hpre_at : ∀ u ∈ s.opp.ray, realInvOf (realPt u) q ∈ s.opp.ray ∧ p.atReal (realInvOf (realPt u) q) = u := fun u hu => by
      obtain ⟨r', hr', hch⟩ := hp_real_pre u hu
      have hinv : realInvOf (realPt u) q = r' := realInvOf_eq
        (fun z hz => Subtype.ext (hp_inj z.2 (N4_5J.realPt_mem_closure r') (by rw [← hq_eq z, hz, hch])))
        (by rw [hq_eq, hch])
      exact ⟨hinv ▸ hr', by show (value (p.chart (realPt (realInvOf (realPt u) q)))).re = u; rw [hinv, hch]; simp [realPt, value]⟩
    have hfold : ∀ (l : List (ℝ × ℝ)) (acc : ℝ), l.foldl (fun a m => a + m.2) acc = acc + (l.map Prod.snd).sum := fun l => by
      induction l with | nil => intro acc; simp | cons a tl ih => intro acc; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; ring
    rw [hfold, zero_add, List.map_append, List.sum_append, List.map_map, List.map_singleton, List.sum_singleton]
    have hbef_sum : ((L.reverse.filter fun m => decide (m.1 ≠ yF)).map Prod.snd).sum =
        (L.map fun m => if m.1 ≠ yF then m.2 else 0).sum := by
      have hrev : ∀ l : List (ℝ × ℝ), ((l.filter fun m => decide (m.1 ≠ yF)).map Prod.snd).sum =
          (l.map fun m => if m.1 ≠ yF then m.2 else 0).sum := fun l => by
        induction l with | nil => simp | cons a tl ih => by_cases h : a.1 = yF <;> simp [h, ih]
      rw [hrev, List.map_reverse, List.sum_reverse]
    have hinn_sum : (((L.reverse.filter fun m => decide (m.1 ≠ yF)).filter fun m => decide (m.1 ≠ 0)).map
        ((fun pr : ℝ × ℝ => if pr.1 ≤ r then pr.2 else 0) ∘ fun m => (s.sign * (realInvOf (realPt m.1) q - y₀) / lam, m.2))).sum =
        (L.map fun m => if m.1 ≠ yF ∧ m.1 ≠ 0 ∧ s.sign * (realInvOf (realPt m.1) q - y₀) / lam ≤ r then m.2 else 0).sum := by
      have hgen : ∀ l : List (ℝ × ℝ),
          (((l.filter fun m => decide (m.1 ≠ yF)).filter fun m => decide (m.1 ≠ 0)).map
            ((fun pr : ℝ × ℝ => if pr.1 ≤ r then pr.2 else 0) ∘ fun m => (s.sign * (realInvOf (realPt m.1) q - y₀) / lam, m.2))).sum =
          (l.map fun m => if m.1 ≠ yF ∧ m.1 ≠ 0 ∧ s.sign * (realInvOf (realPt m.1) q - y₀) / lam ≤ r then m.2 else 0).sum := fun l => by
        induction l with | nil => simp | cons a tl ih => by_cases h1 : a.1 = yF <;> by_cases h2 : a.1 = 0 <;> simp [h1, h2, ih]
      rw [hgen, List.map_reverse, List.sum_reverse]
    rw [hbef_sum, hinn_sum]
    have hcum_opp_list : ∀ t : ℝ, w.cum s.opp t = (L.map fun m => if |m.1| ≤ t then m.2 else 0).sum := fun t => by
      unfold Word.cum
      have hsum_l : ∀ l : List (ℝ × ℝ), (∑ i : Fin l.length, if |(l.get i).1| ≤ t then (l.get i).2 else 0) =
          (l.map fun m => if |m.1| ≤ t then m.2 else 0).sum := fun l => by
        induction l with | nil => simp | cons a tl ih => simp [Fin.sum_univ_succ, ih]
      exact hsum_l L
    have hr0_iff : s.sign * (0 - y₀) / lam ≤ r ↔ x ∉ s.opp.ray := by
      rw [div_le_iff₀ hlam]
      have h1 : s.sign * x = s.sign * y₀ + lam * r := by
        show s.sign * (y₀ + s.sign * (lam * r)) = _; rw [mul_add, ← mul_assoc, Side.sign_sq, one_mul]
      have hne_sx : s.sign * x ≠ 0 := mul_ne_zero (by cases s <;> norm_num [Side.sign]) hne0
      cases s <;> simp only [Side.opp, Side.ray, Side.sign] at h1 hne_sx ⊢
      · constructor <;> intro h <;> linarith
      · constructor <;> intro h <;> linarith
    by_cases hx_opp : x ∈ s.opp.ray
    · rw [if_pos hx_opp, if_neg (mt hr0_iff.1 (not_not.2 hx_opp)), add_zero, hht_opp _ (hp_base_mem x hx_opp)]
      have hnot_eq : ∀ m ∈ L, m.1 ≠ p.atReal x := fun m hm heq =>
        hoff (Set.mem_insert_of_mem _ ⟨hp_side.symm ▸ hx_opp, by
          rw [← heq]; have : m.1 ∈ w.sites s.opp := ⟨m.2, hm⟩
          cases s <;> [exact Or.inr this; exact Or.inl this]⟩)
      have hlt_xy0 : s.opp.sign * x < s.opp.sign * y₀ := by
        cases s <;> (simp only [Side.opp, Side.sign, x] at *; nlinarith)
      have hlt_at : |p.atReal x| < |yF| := by
        have hm := hp_mono x y₀ hx_opp hy0_in hlt_xy0; rw [hy0_at] at hm
        have hpx := hp_base_mem x hx_opp
        cases s
        · simp only [Side.opp, Side.ray, Side.sign] at hyF_in hpx hm
          rw [abs_of_pos (by linarith : 0 < p.atReal x), abs_of_pos (by linarith : 0 < yF)]; linarith
        · simp only [Side.opp, Side.ray, Side.sign] at hyF_in hpx hm
          rw [abs_of_neg (by linarith : p.atReal x < 0), abs_of_neg (by linarith : yF < 0)]; linarith
      have hiff_m : ∀ m ∈ L, m.1 ≠ yF → m.1 ≠ 0 →
          (s.sign * (realInvOf (realPt m.1) q - y₀) / lam ≤ r ↔ |p.atReal x| < |m.1|) := fun m hm _ hmnz => by
        have hm_r : m.1 ∈ s.opp.ray := by
          obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.1 hm
          cases s; · exact lt_of_le_of_ne (ho.2.1 ⟨idx, hidx⟩) (Ne.symm hmnz)
          · exact lt_of_le_of_ne (ho.1 ⟨idx, hidx⟩) hmnz
        obtain ⟨hrm_r, hrm_at⟩ := hpre_at m.1 hm_r
        have hpx_r := hp_base_mem x hx_opp
        have hne_mx : m.1 ≠ p.atReal x := hnot_eq m hm
        have hle_iff_x : s.sign * (realInvOf (realPt m.1) q - y₀) / lam ≤ r ↔ s.opp.sign * x < s.opp.sign * realInvOf (realPt m.1) q := by
          rw [div_le_iff₀ hlam]
          have hne_rx : realInvOf (realPt m.1) q ≠ x := fun heq => hne_mx (by rw [← hrm_at, heq])
          cases s <;> simp only [Side.opp, Side.sign, x] at *
          · constructor <;> intro h <;> (by_contra hc; push_neg at hc; exact hne_rx (by linarith))
          · constructor <;> intro h <;> (by_contra hc; push_neg at hc; exact hne_rx (by linarith))
        rw [hle_iff_x]
        constructor
        · intro hlt
          have h1 := hp_mono _ _ hx_opp hrm_r hlt; rw [hrm_at] at h1
          cases s
          · simp only [Side.opp, Side.ray, Side.sign] at hm_r hpx_r h1
            rw [abs_of_pos (by linarith : 0 < p.atReal x), abs_of_pos (by linarith : 0 < m.1)]; linarith
          · simp only [Side.opp, Side.ray, Side.sign] at hm_r hpx_r h1
            rw [abs_of_neg (by linarith : p.atReal x < 0), abs_of_neg (by linarith : m.1 < 0)]; linarith
        · intro hlt
          by_contra hge; push_neg at hge
          rcases eq_or_lt_of_le hge with heq | hgt
          · have hr_eq : realInvOf (realPt m.1) q = x := mul_left_cancel₀ (by cases s <;> norm_num [Side.opp, Side.sign]) heq
            exact hne_mx (by rw [← hrm_at, hr_eq])
          · have h1 := hp_mono _ _ hrm_r hx_opp hgt; rw [hrm_at] at h1
            cases s
            · simp only [Side.opp, Side.ray, Side.sign] at hm_r hpx_r h1
              rw [abs_of_pos (by linarith : 0 < p.atReal x), abs_of_pos (by linarith : 0 < m.1)] at hlt; linarith
            · simp only [Side.opp, Side.ray, Side.sign] at hm_r hpx_r h1
              rw [abs_of_neg (by linarith : p.atReal x < 0), abs_of_neg (by linarith : m.1 < 0)] at hlt; linarith
      have hdiff : -(L.map fun m => if m.1 ≠ yF then m.2 else 0).sum +
          (L.map fun m => if m.1 ≠ yF ∧ m.1 ≠ 0 ∧ s.sign * (realInvOf (realPt m.1) q - y₀) / lam ≤ r then m.2 else 0).sum =
          -w.cum s.opp |p.atReal x| := by
        rw [hcum_opp_list |p.atReal x|]
        have hcomb : ∀ l : List (ℝ × ℝ), (∀ m ∈ l, m.1 ≠ yF → m.1 ≠ 0 →
            (s.sign * (realInvOf (realPt m.1) q - y₀) / lam ≤ r ↔ |p.atReal x| < |m.1|)) →
            -(l.map fun m => if m.1 ≠ yF then m.2 else 0).sum +
            (l.map fun m => if m.1 ≠ yF ∧ m.1 ≠ 0 ∧ s.sign * (realInvOf (realPt m.1) q - y₀) / lam ≤ r then m.2 else 0).sum =
            -(l.map fun m => if |m.1| ≤ |p.atReal x| then m.2 else 0).sum := fun l hl => by
          induction l with
          | nil => simp
          | cons a tl ih =>
            have ha := hl a (List.mem_cons_self _ _)
            have htl := ih fun m hm => hl m (List.mem_cons_of_mem _ hm)
            simp only [List.map_cons, List.sum_cons]
            by_cases h0 : a.1 = 0
            · have hney : a.1 ≠ yF := h0.symm ▸ Ne.symm hyF
              simp only [h0, hney, ne_eq, not_false_eq_true, not_true_eq_false, false_and, and_false, ↓reduceIte, abs_zero, abs_nonneg]; linarith
            · by_cases hy : a.1 = yF
              · simp only [hy, ne_eq, not_true_eq_false, false_and, ↓reduceIte, not_le.2 hlt_at]; linarith
              · by_cases hle : |a.1| ≤ |p.atReal x|
                · have hns : ¬ s.sign * (realInvOf (realPt a.1) q - y₀) / lam ≤ r := mt (ha hy h0).1 (not_lt.2 hle)
                  simp only [hy, h0, hns, hle, ne_eq, not_false_eq_true, and_false, ↓reduceIte]; linarith
                · have hs' : s.sign * (realInvOf (realPt a.1) q - y₀) / lam ≤ r := (ha hy h0).2 (not_le.1 hle)
                  simp only [hy, h0, hs', hle, ne_eq, not_false_eq_true, and_self, ↓reduceIte]; linarith
        exact hcomb L hiff_m
      rw [hdiff]; ring
    · rw [if_neg hx_opp, if_pos (hr0_iff.2 hx_opp)]
      have hall_le : ∀ m ∈ L, m.1 ≠ yF → m.1 ≠ 0 → s.sign * (realInvOf (realPt m.1) q - y₀) / lam ≤ r := fun m hm _ hmnz => by
        have hm_r : m.1 ∈ s.opp.ray := by
          obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.1 hm
          cases s; · exact lt_of_le_of_ne (ho.2.1 ⟨idx, hidx⟩) (Ne.symm hmnz)
          · exact lt_of_le_of_ne (ho.1 ⟨idx, hidx⟩) hmnz
        have hrm := (hpre_at m.1 hm_r).1
        have hlt : s.sign * (realInvOf (realPt m.1) q - y₀) < s.sign * (0 - y₀) := by
          cases s <;> simp [Side.opp, Side.ray, Side.sign] at hrm ⊢ <;> linarith
        exact (div_lt_div_of_pos_right hlt hlam).le.trans (hr0_iff.2 hx_opp)
      have hdiff : -(L.map fun m => if m.1 ≠ yF then m.2 else 0).sum +
          (L.map fun m => if m.1 ≠ yF ∧ m.1 ≠ 0 ∧ s.sign * (realInvOf (realPt m.1) q - y₀) / lam ≤ r then m.2 else 0).sum =
          -w.cum s.opp 0 := by
        rw [hcum_opp_list 0]
        have hcomb : ∀ l : List (ℝ × ℝ), (∀ m ∈ l, m.1 ≠ yF → m.1 ≠ 0 → s.sign * (realInvOf (realPt m.1) q - y₀) / lam ≤ r) →
            -(l.map fun m => if m.1 ≠ yF then m.2 else 0).sum +
            (l.map fun m => if m.1 ≠ yF ∧ m.1 ≠ 0 ∧ s.sign * (realInvOf (realPt m.1) q - y₀) / lam ≤ r then m.2 else 0).sum =
            -(l.map fun m => if |m.1| ≤ 0 then m.2 else 0).sum := fun l hl => by
          induction l with
          | nil => simp
          | cons a tl ih =>
            have ha := hl a (List.mem_cons_self _ _)
            have htl := ih fun m hm => hl m (List.mem_cons_of_mem _ hm)
            simp only [List.map_cons, List.sum_cons]
            by_cases h0 : a.1 = 0
            · have hney : a.1 ≠ yF := h0.symm ▸ Ne.symm hyF
              simp only [h0, hney, ne_eq, not_false_eq_true, not_true_eq_false, false_and, and_false, ↓reduceIte, abs_zero, le_refl]; linarith
            · by_cases hy : a.1 = yF
              · simp only [hy, ne_eq, not_true_eq_false, false_and, ↓reduceIte, abs_nonpos_iff, hyF]; linarith
              · simp only [h0, hy, ne_eq, not_false_eq_true, ha hy h0, and_self, ↓reduceIte, abs_nonpos_iff]; linarith
        exact hcomb L hall_le
      have hval0 : -(L.map fun m => if m.1 ≠ yF then m.2 else 0).sum +
          ((L.map fun m => if m.1 ≠ yF ∧ m.1 ≠ 0 ∧ s.sign * (realInvOf (realPt m.1) q - y₀) / lam ≤ r then m.2 else 0).sum +
            w.cum s.opp 0) = 0 := by linarith
      rw [hval0]; cases s <;> simp [Side.opp, Side.sign]

/-- Full a.e. step invariants for `upPass k s v`: at every step `n`, `encodePS k u st.1` lies in
`GoodState k s u`, terminates by `v.steps.length + 1`, matches `(upPass k s v h).arc`, and when
`done = true` satisfies the exact canonical factorization `(f_ret, u_rem) = (retained.chart ∘ dil a, wallScale a⁻¹ remaining)`! -/
theorem ae_upPass_good_and_canon {k : ℝ} (hk : ordinary k) (h73 : N7_3Stmt k) (s : Side)
    {u v : Wall} (hv : v.valid) (hb : v.bottom = u.bottom) (hs : v.steps.map Prod.snd = u.steps.map Prod.snd) :
    let P := (passWord k s v).field k
    (∀ m : ℕ, ∀ᵐ h ∂P,
      let st := (stepCodePS k s)^[m] (initPS k s v, h)
      GoodState k s u (encodePS k u st.1) ∧
      (st.1.2.2.1 = true → ∃ a : ℝ, 0 < a ∧
        st.1.2.2.2.1 = (upPass k s v h).arc ∧
        st.1.2.2.2.2.1 = N42_1RecordOperations.compCode (N7_3Pocket.wallChartAt s.opp s.opp.sign (upPass k s v h).arc, dilCode a) ∧
        st.1.2.2.2.2.2.1 = wallScale a⁻¹ (upPass k s v h).remaining)) ∧
    (∀ᵐ h ∂P,
      let st := (stepCodePS k s)^[u.steps.length + 1] (initPS k s v, h)
      st.1.2.2.1 = true ∧ st.1.2.2.2.1 = (upPass k s v h).arc) := by
  intro P
  haveI : IsProbabilityMeasure P := (h73 s v hv).2.1
  have hgm := ae_upPass_geom_match hk h73 s hv hb hs
  have hgood_up : ∀ᵐ h ∂P, (upPass k s v h).good := (h73 s v hv).2.2.1.mono fun _ h => h.1
  have hlen : v.steps.length = u.steps.length := by have := congrArg List.length hs; simpa using this
  -- Strengthened inductive step invariant tracking `DistinctNonzero`, `s.opp` distinctness,
  -- unique preimages ONLY on `s.opp.physicalRay`, tracked `yF = cs.2.2.2.2.2.2`, and terminal canon factor!
  let StepInv (m : ℕ) (h : HField) : Prop :=
    let st := (stepCodePS k s)^[m] (initPS k s v, h)
    (st.1.2.2.1 = false →
      DistinctNonzero st.1.2.1 ∧
      (∀ i j : Fin (st.1.2.1.atSide s.opp).length,
        ((st.1.2.1.atSide s.opp).get i).1 = ((st.1.2.1.atSide s.opp).get j).1 → i = j) ∧
      (∀ w ∈ s.opp.physicalRay,
        ∃ x ∈ s.opp.ray,
          st.1.1 ⟨realPt x, N4_5J.realPt_mem_closure _⟩ = w ∧
          ∀ z : N42_1ChartRead.K, st.1.1 z = w → z = ⟨realPt x, N4_5J.realPt_mem_closure _⟩) ∧
      (let yF := st.1.2.2.2.2.2.2
       (yF = 0 ∨ yF ∈ s.opp.ray) ∧
       (∀ m ∈ st.1.2.1.atSide s.opp, |m.1| ≤ |yF|) ∧
       st.1.1 ⟨realPt yF, N4_5J.realPt_mem_closure _⟩ = pt 0 ∧
       (∀ x : ℝ, s.opp.sign * (x - yF) > 0 → st.1.1 ⟨realPt x, N4_5J.realPt_mem_closure _⟩ ∈ s.opp.physicalRay) ∧
       (∀ x : ℝ, 0 ≤ s.opp.sign * x → s.opp.sign * x ≤ s.opp.sign * yF →
         st.1.1 ⟨realPt x, N4_5J.realPt_mem_closure _⟩ ∉ s.opp.physicalRay))) ∧
    (st.1.2.2.1 = true →
      st.1.2.2.2.2.2.1.valid ∧ (∀ z : N42_1ChartRead.K, st.1.2.2.2.2.1 z ∈ closure half) ∧
      ∃ a : ℝ, 0 < a ∧
        st.1.2.2.2.1 = (upPass k s v h).arc ∧
        st.1.2.2.2.2.1 = N42_1RecordOperations.compCode (N7_3Pocket.wallChartAt s.opp s.opp.sign (upPass k s v h).arc, dilCode a) ∧
        st.1.2.2.2.2.2.1 = wallScale a⁻¹ (upPass k s v h).remaining)
  -- Helper extracting `GoodState` from `StepInv m h` + `CursorGeom`!
  have hgood_of_inv : ∀ m h,
      (∀ j ≤ m, N7_3Geometry.CursorGeom k s v h ((upPass k s v h).cursor j)) →
      (let st := (stepCodePS k s)^[m] (initPS k s v, h)
        N7_3Geometry.recordCode (st.1.1, st.1.2.1, st.1.2.2.1, st.1.2.2.2.1) = ((upPass k s v h).cursor m).record ∧
        st.1.2.1 = ((upPass k s v h).cursor m).w ∧
        st.1.2.2.1 = ((upPass k s v h).cursor m).done ∧
        st.1.2.2.2.1 = ((upPass k s v h).cursor m).past ∧
        st.2 = ((upPass k s v h).cursor m).h ∧
        (((upPass k s v h).cursor m).done = false → ∀ z : N42_1ChartRead.K, st.1.1 z = ((upPass k s v h).cursor m).chart z)) →
      InZSpan k u ((stepCodePS k s)^[m] (initPS k s v, h)).1 →
      StepInv m h →
      GoodState k s u (encodePS k u ((stepCodePS k s)^[m] (initPS k s v, h)).1) := by
    intro m h hgeom hcm hZ hinv
    set st := (stepCodePS k s)^[m] (initPS k s v, h)
    have hdec : decodePS (encodePS k u st.1) = st.1 := decodePS_encodePS hZ
    refine ⟨by rwa [hdec], by rw [hdec], by rw [hdec, hcm.2.2.2.1]; exact (hgeom m le_rfl).piece.in_cl, fun hnd => ?_, fun hdn => ?_⟩
    · rw [hdec] at hnd ⊢
      have hnd_c : ((upPass k s v h).cursor m).done = false := hcm.2.2.1.symm.trans hnd
      obtain ⟨hdn_w, -, huniq, hyF_ray, hle_yF, hyF_0, hyF_gt, hyF_le⟩ := hinv.1 hnd
      have hcg := hgeom m le_rfl
      obtain ⟨_, _, _, _, hmaps, _, _, _, hpole, _, _, _⟩ := hcg.chart_spec hnd_c
      have hF_eq : ∀ z : N42_1ChartRead.K, st.1.1 z = ((upPass k s v h).cursor m).chart z := hcm.2.2.2.2.2 hnd_c
      have hw_ok : PassWordOK k s st.1.2.1 := hcm.2.1.symm ▸ hcg.word_ok
      have h1_mem : realPt s.opp.sign ∈ s.opp.physicalRay :=
        ⟨s.opp.sign, by show 0 < s.opp.sign * s.opp.sign; rw [Side.sign_sq]; exact one_pos, rfl⟩
      obtain ⟨x₁, hx₁_ray, hx₁_eq, hu1⟩ := huniq (realPt s.opp.sign) h1_mem
      have hlam_pos : 0 < s.opp.sign * (x₁ - st.1.2.2.2.2.2.2) := by
        by_contra hle; push_neg at hle
        have hx1_nn : 0 ≤ s.opp.sign * x₁ := le_of_lt hx₁_ray
        have hx1_le : s.opp.sign * x₁ ≤ s.opp.sign * st.1.2.2.2.2.2.2 := by linarith [mul_sub s.opp.sign x₁ st.1.2.2.2.2.2.2]
        exact hyF_le x₁ hx1_nn hx1_le (hx₁_eq ▸ h1_mem)
      refine ⟨hw_ok, hdn_w, fun z => by rw [hF_eq]; exact hmaps z.2, by rw [hF_eq]; exact hpole,
        by rw [hcm.2.2.2.1, hF_eq]; simpa [hnd_c] using hcg.finish_eq,
        ⟨hyF_ray, hle_yF, hyF_0, x₁, hx₁_eq, hu1, hlam_pos⟩,
        fun _ => by
          rw [realInvOf_eq hu1 hx₁_eq]
          exact canonRemConnect_valid hw_ok.1 hdn_w hlam_pos hyF_ray hle_yF⟩
    · rw [hdec] at hdn ⊢; exact ⟨(hinv.2 hdn).1, (hinv.2 hdn).2.1⟩
  -- Helper: comparing boundary limits of two `IsBoundedHarmonicExtension`s linked by `f₁ (lam_s * z + y₀) = f₂ z`!
  have hbhe_bdry_eq : ∀ {b₁ b₂ : ℝ → ℝ} {S₁ S₂ : Set ℝ} {f₁ f₂ : ℂ → ℝ} {lam_s y₀ x : ℝ}
      (hlam_s : 0 < lam_s)
      (h1 : InteractingSLE.IsBoundedHarmonicExtension b₁ S₁ f₁)
      (h2 : InteractingSLE.IsBoundedHarmonicExtension b₂ S₂ f₂)
      (heq : ∀ z ∈ QuantumZipper.H, f₁ ((lam_s : ℂ) * z + (y₀ : ℂ)) = f₂ z)
      (hx1 : lam_s * x + y₀ ∉ S₁) (hx2 : x ∉ S₂),
      b₁ (lam_s * x + y₀) = b₂ x := fun {b₁ b₂ S₁ S₂ f₁ f₂ lam_s y₀ x} hlam_s h1 h2 heq hx1 hx2 => by
    let zSeq : ℕ → ℂ := fun n => (x : ℂ) + (((1 : ℝ) / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I
    have hz_H : ∀ n, zSeq n ∈ QuantumZipper.H := fun n => by
      show 0 < (zSeq n).im; simp [zSeq]; positivity
    have hz_tend : Tendsto zSeq atTop (𝓝[QuantumZipper.H] (x : ℂ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by
          have h0 : Tendsto (fun n : ℕ => (((1 : ℝ) / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I) atTop (𝓝 0) := by
            simpa using (Complex.continuous_ofReal.tendsto 0 |>.comp tendsto_one_div_add_atTop_nhds_zero_nat).mul_const Complex.I
          simpa [zSeq] using tendsto_const_nhds.add h0)
        (Eventually.of_forall hz_H)
    have haff_H : ∀ n, (lam_s : ℂ) * zSeq n + (y₀ : ℂ) ∈ QuantumZipper.H := fun n => by
      show 0 < ((lam_s : ℂ) * zSeq n + (y₀ : ℂ)).im
      simp [Complex.mul_im, hlam_s, show 0 < (zSeq n).im from hz_H n]
    have haff_tend : Tendsto (fun n => (lam_s : ℂ) * zSeq n + (y₀ : ℂ)) atTop (𝓝[QuantumZipper.H] ((lam_s * x + y₀ : ℝ) : ℂ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by
          have h0 := (tendsto_const_nhds.mul (tendsto_nhds_of_tendsto_nhdsWithin hz_tend)).add (tendsto_const_nhds (x := (y₀ : ℂ)))
          simpa [Complex.ofReal_add, Complex.ofReal_mul] using h0)
        (Eventually.of_forall haff_H)
    have hl1 : Tendsto (fun n => f₁ ((lam_s : ℂ) * zSeq n + (y₀ : ℂ))) atTop (𝓝 (b₁ (lam_s * x + y₀))) :=
      (h1.2.2 _ hx1).comp haff_tend
    have hl2 : Tendsto (fun n => f₂ (zSeq n)) atTop (𝓝 (b₂ x)) := (h2.2.2 _ hx2).comp hz_tend
    exact tendsto_nhds_unique (hl1.congr fun n => heq _ (hz_H n)) hl2
  -- Helper: right-continuity equality of two `Wall`s from equality off a finite set on `(0, ∞)`!
  have hwall_val_of_cofin : ∀ {w₁ w₂ : Wall} {F : Set ℝ} (hF : F.Finite)
      (heq : ∀ r : ℝ, 0 < r → r ∉ F → w₁.val r = w₂.val r),
      ∀ r : ℝ, 0 ≤ r → w₁.val r = w₂.val r := fun {w₁ w₂ F} hF heq r hr => by
    -- Pick a right neighborhood `(r, r + δ)` avoiding the finite set `F ∪ steps₁ ∪ steps₂`!
    let Bad : Set ℝ := F ∪ (w₁.steps.map Prod.fst).toFinset ∪ (w₂.steps.map Prod.fst).toFinset
    have hBad : Bad.Finite := (hF.union (Finset.finite_toSet _)).union (Finset.finite_toSet _)
    have hev_off : ∀ᶠ t in 𝓝[>] r, t ∉ Bad := by
      have hopen : IsOpen (Badᶜ) := hBad.isClosed.isOpen_compl
      have hmem : ∀ᶠ t in 𝓝[>] r, t ∉ Bad \ {r} := by
        have hopen' : IsOpen (Bad \ {r})ᶜ := (hBad.diff _).isClosed.isOpen_compl
        exact nhdsWithin_le_nhds (hopen'.mem_nhds (by simp))
      filter_upwards [hmem, self_mem_nhdsWithin] with t ht hgt hbad
      exact ht ⟨hbad, ne_of_gt hgt⟩
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhdsWithin_iff.1 hev_off
    let r₁ := r + δ / 2
    have hr₁_gt : r < r₁ := by linarith
    have hr₁_not : r₁ ∉ Bad := hball (by rw [Real.dist_eq, abs_of_pos (sub_pos.2 hr₁_gt)]; linarith) hr₁_gt
    have hconst : ∀ (u : Wall) (hsub : (u.steps.map Prod.fst : Set ℝ) ⊆ Bad),
        ∀ t ∈ Set.Ioo r (r + δ), u.val t = u.val r₁ := fun u hsub t ht => by
      have hsub_ioo : ∀ x ∈ Set.Ioo r (r + δ), x ∉ Bad := fun x hx =>
        hball (by rw [Real.dist_eq, abs_of_pos (sub_pos.2 hx.1)]; linarith [hx.2]) hx.1
      unfold Wall.val; congr 1; refine Finset.sum_congr rfl fun i _ => ?_
      have hpi_not : u.pos i ∉ Set.Ioo r (r + δ) := fun hmem =>
        hsub_ioo _ hmem (hsub (List.mem_map.2 ⟨u.steps.get i, List.get_mem _ i, rfl⟩))
      have hiff : u.pos i ≤ t ↔ u.pos i ≤ r₁ := by
        constructor <;> intro hle <;> by_contra hgt <;> push_neg at hgt
        · exact hpi_not ⟨lt_of_lt_of_le hr₁_gt hgt, hle.trans_lt ht.2⟩
        · exact hpi_not ⟨lt_of_lt_of_le ht.1 hgt, hle.trans_lt (by linarith)⟩
      simp [hiff]
    have h1 := N7_3Geometry.wall_val_eq_of_right_const w₁ (v := w₁.val r₁)
      (by
        filter_upwards [Ioo_mem_nhdsGT (show r < r + δ by linarith)] with t ht _
        exact hconst w₁ (fun x hx => Or.inl (Or.inr (by simpa using hx))) t ht)
    have h2 := N7_3Geometry.wall_val_eq_of_right_const w₂ (v := w₂.val r₁)
      (by
        filter_upwards [Ioo_mem_nhdsGT (show r < r + δ by linarith)] with t ht _
        exact hconst w₂ (fun x hx => Or.inr (by simpa using hx)) t ht)
    rw [h1, h2]
    exact heq r₁ (hr.trans_lt hr₁_gt) (fun hf => hr₁_not (Or.inl (Or.inl hf)))
  -- Prove `∀ m, ∀ᵐ h ∂P, StepInv m h` by induction on `m` using `hgm` + `terminal_connect_affine` + `terminal_active_affine`!
  have hInv_ae : ∀ m : ℕ, ∀ᵐ h ∂P, StepInv m h := by
    intro m; induction m with
    | zero =>
      refine Eventually.of_forall fun h => ⟨fun _ => ?_, fun hdn => Bool.noConfusion hdn⟩
      have hdn0 : DistinctNonzero (passWord k s v) := by
        intro s' i j hi heq
        by_cases hs' : s' = s
        · subst hs'
          have hat : (passWord k s v).atSide s = (v.change fun y => -2 + y).marks s := by cases s <;> rfl
          have hpw_nz : ((passWord k s v).atSide s).Pairwise (fun a b => a.1 = 0 ∨ a.1 ≠ b.1) := by
            rw [hat]; unfold Wall.marks Wall.change
            have hpw_steps : ((v.steps.map fun x => (x.1, (-2 + v.val x.1) - (-2 + v.prior x.1))).map
                fun p => (s.sign * p.1, p.2)).Pairwise (fun a b => a.1 ≠ b.1) := by
              rw [List.map_map, List.pairwise_map]
              refine List.pairwise_iff_get.2 fun a b hab he =>
                (hv.1 hab).ne (mul_left_cancel₀ (show s.sign ≠ 0 by cases s <;> norm_num [Side.sign]) he)
            exact List.pairwise_cons.2 ⟨fun _ _ => Or.inl rfl, hpw_steps.imp fun h => Or.inr h⟩
          rcases lt_trichotomy i j with hlt | rfl | hgt
          · exact ((List.pairwise_iff_get.1 hpw_nz i j hlt).resolve_left hi heq).elim
          · rfl
          · exact ((List.pairwise_iff_get.1 hpw_nz j i hgt).resolve_left (heq ▸ hi) heq.symm).elim
        · have hopp : s' = s.opp := by cases s <;> cases s' <;> simp_all [Side.opp]
          subst hopp
          have hat : (passWord k s v).atSide s.opp = [(0, avoid k)] := by cases s <;> rfl
          have hlen1 : ((passWord k s v).atSide s.opp).length = 1 := by rw [hat]; rfl
          exact Fin.ext (by omega)
      refine ⟨hdn0, fun i j _ => ?_, fun w hw => ?_, Or.inl rfl, fun m hm => ?_, rfl, fun x hx => ?_, fun x hx1 hx2 => ?_⟩
      · have hat : (passWord k s v).atSide s.opp = [(0, avoid k)] := by cases s <;> rfl
        have hlen1 : ((passWord k s v).atSide s.opp).length = 1 := by rw [hat]; rfl
        exact Fin.ext (by omega)
      · rcases hw with ⟨x, hx, rfl⟩
        exact ⟨x, hx, rfl, fun z hz => Subtype.ext hz⟩
      · have hat : (passWord k s v).atSide s.opp = [(0, avoid k)] := by cases s <;> rfl
        rw [hat, List.mem_singleton] at hm; simp [hm]
      · exact ⟨x, by simpa [sub_zero] using hx, rfl⟩
      · have hx0 : x = 0 := by
          have : s.opp.sign * x = 0 := le_antisymm (by simpa [mul_zero] using hx2) hx1
          exact (mul_eq_zero.1 this).resolve_left (by cases s <;> norm_num [Side.opp, Side.sign])
        subst hx0; rintro ⟨u, hu, heq⟩
        have h0u := Complex.ofReal_injective (OnePoint.coe_injective heq)
        rw [← h0u] at hu; simp [Side.ray] at hu
    | succ m ih =>
      filter_upwards [ih, hgm m, hgm (m + 1), hgood_up] with h hinv_m hgm_m hgm_succ hgu
      set st_m := (stepCodePS k s)^[m] (initPS k s v, h)
      have hstep_eq : (stepCodePS k s)^[m + 1] (initPS k s v, h) = stepCodePS k s st_m :=
        Function.iterate_succ_apply' _ _ _
      by_cases hdn_m : st_m.1.2.2.1 = true
      · have heq : (stepCodePS k s)^[m + 1] (initPS k s v, h) = st_m := by
          rw [hstep_eq]; simp [stepCodePS, hdn_m]
        refine ⟨fun hf => by rw [heq, hdn_m] at hf; exact Bool.noConfusion hf, fun _ => ?_⟩
        rw [heq]; exact hinv_m.2 hdn_m
      · have hnd_m : st_m.1.2.2.1 = false := Bool.eq_false_iff.2 hdn_m
        have hcm_m := hgm_m.2.2.2.1 m le_rfl
        have hnd_c : ((upPass k s v h).cursor m).done = false := hcm_m.2.2.1.symm.trans hnd_m
        have hcg_m := hgm_m.1 m le_rfl
        obtain ⟨hdn_wm, hopp_dist_m, huniq_m, hyF_ray_m, hle_yF_m, hyF_0_m, hyF_gt_m, hyF_le_m⟩ := hinv_m.1 hnd_m
        have hF_m : ∀ z : N42_1ChartRead.K, st_m.1.1 z = ((upPass k s v h).cursor m).chart z := hcm_m.2.2.2.2.2 hnd_c
        -- Helper: terminal canon factorization for `canonNormAt s g y₀_ps` using ONLY `s.opp.physicalRay` uniqueness + `y₀_ps` sandwich!
        have hterm_canon : ∀ {g : C(N42_1ChartRead.K, Sph)} {lam_s y₀ y₀_ps : ℝ} (hlam_s : 0 < lam_s)
            (hg_maps : ∀ z : N42_1ChartRead.K, g z ∈ closure half)
            (hg_aff : ∀ z ∈ QuantumZipper.H, localCoord (upPass k s v h).retained.chart z =
              localCoord g ((lam_s : ℂ) * z + (y₀ : ℂ)))
            (hg_fin : ∀ z : ℂ, 0 < z.im → g ⟨pt z, N1_1.pt_mem_cl (le_of_lt hz)⟩ ≠ pole)
            (huniq_g : ∀ w ∈ s.opp.physicalRay,
              ∃ x ∈ s.opp.ray, g ⟨realPt x, N4_5J.realPt_mem_closure _⟩ = w ∧
                ∀ z : N42_1ChartRead.K, g z = w → z = ⟨realPt x, N4_5J.realPt_mem_closure _⟩)
            (hy0_ps_ray : y₀_ps = 0 ∨ y₀_ps ∈ s.opp.ray)
            (hy0_ps_gt : ∀ x : ℝ, s.opp.sign * (x - y₀_ps) > 0 → g ⟨realPt x, N4_5J.realPt_mem_closure _⟩ ∈ s.opp.physicalRay)
            (hy0_ps_le : ∀ x : ℝ, 0 ≤ s.opp.sign * x → s.opp.sign * x ≤ s.opp.sign * y₀_ps →
              g ⟨realPt x, N4_5J.realPt_mem_closure _⟩ ∉ s.opp.physicalRay),
            y₀ = y₀_ps ∧
            ∃ a : ℝ, 0 < a ∧
              s.opp.sign * (realInvOf (realPt s.opp.sign) g - y₀_ps) = lam_s * a ∧
              canonNormAt s g y₀_ps = N42_1RecordOperations.compCode (N7_3Pocket.wallChartAt s.opp s.opp.sign (upPass k s v h).arc, dilCode a) ∧
              ∀ z : N42_1ChartRead.K, canonNormAt s g y₀_ps z ∈ closure half := by
          intro g lam_s y₀ y₀_ps hlam_s hg_maps hg_aff hg_fin huniq_g hy0_ps_ray hy0_ps_gt hy0_ps_le
          have hfp := N7_3Pocket.full_ray_pocket hgu.2.2.1 hgu.2.1 hgu.2.2.2.1
          have hret_p := full_ray_pocket_props hgu.2.2.1 hgu.2.1 hgu.2.2.2.1 hfp.1.1 hfp.2.2
          have hspec_ret := N7_3Pocket.wallChartAt_spec (show s.opp.sign ∈ s.opp.ray by cases s <;> simp [Side.opp, Side.ray, Side.sign]) hfp.1
          have hg_eq_cl : ∀ z : N42_1ChartRead.K, (upPass k s v h).retained.chart z.1 =
              g ⟨affCode lam_s y₀ z, affCode_maps lam_s y₀ z⟩ := fun z => by
            let g_ext : Sph → Sph := fun w => if hw : w ∈ closure half then
              g ⟨affCode lam_s y₀ ⟨w, hw⟩, affCode_maps lam_s y₀ ⟨w, hw⟩⟩ else pole
            have hg_ext_cont : ContinuousOn g_ext (closure half) := by
              rw [continuousOn_iff_continuous_restrict]
              exact (g.continuous.comp (Continuous.subtype_mk (affCode lam_s y₀).continuous
                (affCode_maps lam_s y₀))).congr fun w => (dif_pos w.2).symm
            have hEq := (show Set.EqOn (upPass k s v h).retained.chart g_ext half from
              fun w hw => by
                obtain ⟨u, hu, rfl⟩ := hw
                have hne1 := hret_p.2.2.2.2.2.1 u hu
                have him_aff : 0 < ((lam_s : ℂ) * u + (y₀ : ℂ)).im := by simp [Complex.mul_im, hlam_s, hu]
                have hne2 := hg_fin _ him_aff
                rw [← N17_2Chart.pt_value hne1, hg_aff u hu]
                simp only [g_ext, dif_pos (N1_1.pt_mem_cl hu.le), localCoord, Function.comp_apply,
                  affCode, hlam_s, ↓reduceIte, ContinuousMap.coe_mk,
                  dilation, translate, OnePoint.map_coe, ← N17_2Chart.pt_value hne2]; rfl).closure
              hret_p.2.2.1 hg_ext_cont z.2
            simpa only [g_ext, dif_pos z.2] using hEq
          -- Sandwich proof that `y₀ = y₀_ps` using ONLY `s.opp.physicalRay`!
          have hy0_eq_ps : y₀ = y₀_ps := by
            have hyps_nn : 0 ≤ s.opp.sign * y₀_ps := by
              rcases hy0_ps_ray with rfl | hin; · simp
              exact le_of_lt hin
            rcases lt_trichotomy (s.opp.sign * y₀) (s.opp.sign * y₀_ps) with hlt | heq | hgt
            · set u_mid : ℝ := if s.opp.sign * y₀_ps = 0 then 0 else s.opp.sign * ((max 0 (s.opp.sign * y₀) + s.opp.sign * y₀_ps) / 2)
              have hu_nn : 0 ≤ s.opp.sign * u_mid := by
                dsimp only [u_mid]; split_ifs with h0
                · simp
                · rw [← mul_assoc, Side.sign_sq, one_mul]
                  have hpos : 0 < s.opp.sign * y₀_ps := lt_of_le_of_ne hyps_nn (Ne.symm h0)
                  linarith [le_max_left 0 (s.opp.sign * y₀)]
              have hu_le : s.opp.sign * u_mid ≤ s.opp.sign * y₀_ps := by
                dsimp only [u_mid]; split_ifs with h0
                · simp [h0]
                · rw [← mul_assoc, Side.sign_sq, one_mul]
                  have hpos : 0 < s.opp.sign * y₀_ps := lt_of_le_of_ne hyps_nn (Ne.symm h0)
                  linarith [max_lt hpos hlt]
              have hu_gty0 : s.opp.sign * y₀ < s.opp.sign * u_mid := by
                dsimp only [u_mid]; split_ifs with h0
                · simp [h0] at hlt ⊢; exact hlt
                · rw [← mul_assoc, Side.sign_sq, one_mul]
                  have hpos : 0 < s.opp.sign * y₀_ps := lt_of_le_of_ne hyps_nn (Ne.symm h0)
                  linarith [le_max_right 0 (s.opp.sign * y₀), max_lt hpos hlt]
              have hx_ray : (u_mid - y₀) / lam_s ∈ s.opp.ray := by
                show 0 < s.opp.sign * ((u_mid - y₀) / lam_s)
                rw [mul_div_assoc]; exact div_pos (by linarith [mul_sub s.opp.sign u_mid y₀]) hlam_s
              have hg_in : g ⟨realPt u_mid, N4_5J.realPt_mem_closure _⟩ ∈ s.opp.physicalRay := by
                have h1 := hg_eq_cl ⟨realPt ((u_mid - y₀) / lam_s), N4_5J.realPt_mem_closure _⟩
                have haff_u : affCode lam_s y₀ ⟨realPt ((u_mid - y₀) / lam_s), N4_5J.realPt_mem_closure _⟩ = realPt u_mid := by
                  simp only [affCode, hlam_s, ↓reduceIte, ContinuousMap.coe_mk, dilation, translate, realPt, OnePoint.map_coe]
                  congr 1; push_cast; field_simp [Complex.ofReal_ne_zero.2 hlam_s.ne']; ring
                rw [show (⟨affCode lam_s y₀ ⟨realPt ((u_mid - y₀) / lam_s), N4_5J.realPt_mem_closure _⟩,
                    affCode_maps lam_s y₀ _⟩ : N42_1ChartRead.K) = ⟨realPt u_mid, N4_5J.realPt_mem_closure _⟩ from Subtype.ext haff_u] at h1
                rw [← h1, ← hfp.2.2]
                exact ⟨realPt ((u_mid - y₀) / lam_s), hfp.2.1 ▸ ⟨_, hx_ray, rfl⟩, rfl⟩
              exact (hy0_ps_le u_mid hu_nn hu_le hg_in).elim
            · exact mul_left_cancel₀ (by cases s <;> norm_num [Side.opp, Side.sign]) heq
            · -- `s.opp.sign * y₀_ps < s.opp.sign * y₀`: pick `u_mid = (y₀_ps + y₀) / 2`!
              set u_mid := (y₀_ps + y₀) / 2
              have hu_gt_ps : s.opp.sign * (u_mid - y₀_ps) > 0 := by
                have : s.opp.sign * (u_mid - y₀_ps) = (s.opp.sign * y₀ - s.opp.sign * y₀_ps) / 2 := by dsimp only [u_mid]; ring
                linarith
              have hg_in : g ⟨realPt u_mid, N4_5J.realPt_mem_closure _⟩ ∈ s.opp.physicalRay := hy0_ps_gt u_mid hu_gt_ps
              have hx_s : (u_mid - y₀) / lam_s ∈ s.ray := by
                have hneg : s.opp.sign * (u_mid - y₀) < 0 := by
                  have : s.opp.sign * (u_mid - y₀) = (s.opp.sign * y₀_ps - s.opp.sign * y₀) / 2 := by dsimp only [u_mid]; ring
                  linarith
                have hpos : 0 < s.sign * (u_mid - y₀) := by cases s <;> simp only [Side.opp, Side.sign] at hneg ⊢ <;> linarith
                show 0 < s.sign * ((u_mid - y₀) / lam_s); rw [mul_div_assoc]; exact div_pos hpos hlam_s
              have h1 := hg_eq_cl ⟨realPt ((u_mid - y₀) / lam_s), N4_5J.realPt_mem_closure _⟩
              have haff_u : affCode lam_s y₀ ⟨realPt ((u_mid - y₀) / lam_s), N4_5J.realPt_mem_closure _⟩ = realPt u_mid := by
                simp only [affCode, hlam_s, ↓reduceIte, ContinuousMap.coe_mk, dilation, translate, realPt, OnePoint.map_coe]
                congr 1; push_cast; field_simp [Complex.ofReal_ne_zero.2 hlam_s.ne']; ring
              rw [show (⟨affCode lam_s y₀ ⟨realPt ((u_mid - y₀) / lam_s), N4_5J.realPt_mem_closure _⟩,
                  affCode_maps lam_s y₀ _⟩ : N42_1ChartRead.K) = ⟨realPt u_mid, N4_5J.realPt_mem_closure _⟩ from Subtype.ext haff_u] at h1
              -- `retained.chart (realPt ((u_mid - y₀)/lam_s)) ∈ bank retained.chart retained.side.opp = (retained.arc arc).openTrace ⊆ arc.trace`,
              -- disjoint from `s.opp.physicalRay`!
              have hmem_arc : (upPass k s v h).retained.chart (realPt ((u_mid - y₀) / lam_s)) ∈ (upPass k s v h).arc.trace := by
                have hbank := hfp.1.1.2.2.2.2.2.2.2.1
                have hmem_b : (upPass k s v h).retained.chart (realPt ((u_mid - y₀) / lam_s)) ∈
                    bank (upPass k s v h).retained.chart (upPass k s v h).retained.side.opp :=
                  ⟨realPt ((u_mid - y₀) / lam_s), by rw [hfp.2.1, Side.opp_opp]; exact ⟨_, hx_s, rfl⟩, rfl⟩
                rw [hbank] at hmem_b
                have hpart_sub : ((upPass k s v h).arc.part (upPass k s v h).retained.first
                    (upPass k s v h).retained.last).trace ⊆ (upPass k s v h).arc.trace := by
                  rw [N15_1.trace_part _ hfp.1.1.1 hfp.1.1.2.1.le hfp.1.1.2.2.1]
                  rintro _ ⟨r, hr, rfl⟩
                  exact ⟨r, Icc_subset_Icc hfp.1.1.1 hfp.1.1.2.2.1 hr, rfl⟩
                exact hpart_sub
                  (curve_openTrace_subset_trace _ hmem_b)
              exact (Set.disjoint_left.1 hgu.2.2.2.1 hmem_arc (h1.symm ▸ hg_in)).elim
          -- Extract `a > 0` from `realPt s.opp.sign ∈ retained.base = s.opp.physicalRay`!
          have hmem_base : realPt s.opp.sign ∈ (upPass k s v h).retained.base :=
            hfp.2.2 ▸ ⟨s.opp.sign, by show 0 < s.opp.sign * s.opp.sign; rw [Side.sign_sq]; exact one_pos, rfl⟩
          obtain ⟨_, ⟨r, hr, rfl⟩, hret_r⟩ := hmem_base
          rw [hfp.2.1] at hr
          set a : ℝ := s.opp.sign * r
          have ha_pos : 0 < a := hr
          have hg_1 : g ⟨realPt (lam_s * r + y₀), N4_5J.realPt_mem_closure _⟩ = realPt s.opp.sign := by
            have h1 := hg_eq_cl ⟨realPt r, N4_5J.realPt_mem_closure _⟩
            rw [hret_r] at h1
            simpa [affCode, hlam_s, dilation, translate, realPt] using h1.symm
          obtain ⟨x1', -, hx1', hu1'⟩ := huniq_g (realPt s.opp.sign)
            ⟨s.opp.sign, by show 0 < s.opp.sign * s.opp.sign; rw [Side.sign_sq]; exact one_pos, rfl⟩
          have hx1_eq : lam_s * r + y₀ = x1' := Complex.ofReal_injective (OnePoint.coe_injective (congrArg Subtype.val (hu1' _ hg_1)))
          have hinv1 : realInvOf (realPt s.opp.sign) g = lam_s * r + y₀ := by rw [hx1_eq]; exact realInvOf_eq hu1' hx1'
          have hlam_eq : s.opp.sign * (realInvOf (realPt s.opp.sign) g - y₀_ps) = lam_s * a := by
            rw [hinv1, ← hy0_eq_ps, add_sub_cancel_right]; dsimp only [a]; ring
          refine ⟨hy0_eq_ps, a, ha_pos, hlam_eq, ?_, fun z => by
            unfold canonNormAt; rw [N42_1RecordOperations.compCode_eq (affCode_maps _ _) z]; exact hg_maps _⟩
          ext z
          unfold canonNormAt; rw [hlam_eq, ← hy0_eq_ps]
          rw [N42_1RecordOperations.compCode_eq (affCode_maps _ _) z,
              N42_1RecordOperations.compCode_eq (dilCode_maps a) z,
              ← fillChart_apply, hspec_ret (dilCode_maps a z), hg_eq_cl ⟨dilCode a z, dilCode_maps a z⟩]
          congr 1; apply Subtype.ext
          have hpos_la : 0 < lam_s * a := mul_pos hlam_s ha_pos
          simp only [affCode, hpos_la, hlam_s, ↓reduceIte, ContinuousMap.coe_mk, dilCode_apply ha_pos]
          cases z.1 using OnePoint.rec with
          | infty => rfl
          | coe w =>
            show pt (((lam_s * a : ℝ) : ℂ) * w + (y₀ : ℂ)) = pt ((lam_s : ℂ) * ((a : ℂ) * w) + (y₀ : ℂ))
            push_cast; ring
        by_cases hrdy : st_m.1.2.1.ready
        · -- Active step at `m`!
          have hrdy_c : ((upPass k s v h).cursor m).w.ready := hcm_m.2.1 ▸ hrdy
          have hreg_m := hgm_succ.2.2.1 m (Nat.lt_succ_self m) hnd_c hrdy_c
          set a := sampleStage (k, st_m.1.2.1, st_m.2)
          have ha_eq : a = sampleStage (k, ((upPass k s v h).cursor m).w, ((upPass k s v h).cursor m).h) := by
            rw [hcm_m.2.1, hcm_m.2.2.2.2.1]
          rw [← ha_eq] at hreg_m
          by_cases htop : a.life = ⊤
          · -- Terminal active step: `done` becomes `true`!
            have hst_next : (stepCodePS k s)^[m + 1] (initPS k s v, h) = (activePS k s st_m.1 a, st_m.2) := by
              rw [hstep_eq]; simp [stepCodePS, hnd_m, hrdy, htop]
            refine ⟨fun hf => by simp [hst_next, activePS, htop] at hf, fun _ => ?_⟩
            have hlen_m : (upPass k s v h).length = m + 1 := by
              have hterm : (upPass k s v h).terminates := ⟨m + 1, by
                rw [← (hgm_succ.2.2.2.1 (m + 1) le_rfl).2.2.1, hst_next]; simp [activePS, htop]⟩
              refine le_antisymm (Nat.sInf_le (by rw [← (hgm_succ.2.2.2.1 (m + 1) le_rfl).2.2.1, hst_next]; simp [activePS, htop])) ?_
              by_contra hlt; push_neg at hlt
              have hle_m : (upPass k s v h).length ≤ m := Nat.lt_succ_iff.1 hlt
              have hdone_m : ((upPass k s v h).cursor m).done = true := by
                have hmono : ∀ d, ((upPass k s v h).cursor ((upPass k s v h).length + d)).done = true := fun d => by
                  induction d with
                  | zero => exact Nat.sInf_mem hterm
                  | succ d ihd => show (((upPass k s v h).cursor ((upPass k s v h).length + d)).step k s).done = true; simp [Cursor.step, ihd]
                simpa [Nat.add_sub_of_le hle_m] using hmono (m - (upPass k s v h).length)
              rw [hnd_c] at hdone_m; exact Bool.noConfusion hdone_m
            have harc_eq : (activePS k s st_m.1 a).2.2.2.1 = (upPass k s v h).arc := by
              have h1 := (hgm_succ.2.2.2.1 (m + 1) le_rfl).2.2.2.1
              rw [hst_next] at h1; exact h1.trans (congrArg (fun n => ((upPass k s v h).cursor n).past) hlen_m.symm)
            have hfin_a := hreg_m.2.2.2.2.2.1 htop
            have hhc_a : halfChord a.path := ⟨start_path_of_gen hreg_m.1, hfin_a, N7_3Geometry.path_in_closure_half hreg_m.1⟩
            obtain ⟨hisp_a, hside_a, hbase_a⟩ := N7_3Pocket.full_ray_pocket hreg_m.2.2.2.1 hhc_a hreg_m.2.2.2.2.1
            have hpa := full_ray_pocket_props hreg_m.2.2.2.1 hhc_a hreg_m.2.2.2.2.1 hisp_a.1 hbase_a
            have hraw_a : Curve.ofRaw (PathMeasurable.raw a) = a.path :=
              (PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated hreg_m.1)).symm
            have hspec_a := N7_3Pocket.wallChartAt_spec (show s.opp.sign ∈ s.opp.ray by cases s <;> simp [Side.opp, Side.ray, Side.sign]) hisp_a
            obtain ⟨lam_s, y₀, hlam_s, haff_a, -, hmean_a⟩ := N7_3Geometry.terminal_active_affine hk (p := upPass k s v h)
              rfl hv m hlen_m hcg_m (hgm_succ.1 (m + 1) le_rfl) hnd_c hrdy_c
              (by simpa [← ha_eq] using ⟨hreg_m.1, hreg_m.2.1, hreg_m.2.2.1, hreg_m.2.2.2.1, hhc_a, hreg_m.2.2.2.2.1⟩)
            set qN := incident a.path s.opp.sign
            let qa := N7_3Pocket.wallChartAt s.opp s.opp.sign (Curve.ofRaw (PathMeasurable.raw a))
            let g := N42_1RecordOperations.compCode (st_m.1.1, qa)
            have hqa_eq : ∀ z : N42_1ChartRead.K, qa z = qN.chart z := fun z => by
              rw [← fillChart_apply qa z, show qa = N7_3Pocket.wallChartAt s.opp s.opp.sign a.path by rw [← hraw_a], hspec_a z.2]
            have hpre_qa : ∀ x ∈ s.opp.ray, ∃ r ∈ s.opp.ray, qN.chart (realPt r) = realPt x := fun x hx => by
              obtain ⟨r, hr, hreq⟩ := exists_real_preimage_opp_mark_gen one_pos hisp_a.1 hbase_a hspec_a hx
              exact ⟨r, hr, by rw [← hspec_a (N4_5J.realPt_mem_closure r), fillChart_apply]; exact hreq⟩
            have hbase_mem_q : ∀ x ∈ s.opp.ray, qN.atReal x ∈ s.opp.ray := fun x hx => by
              have hm : qN.chart (realPt x) ∈ qN.base := ⟨realPt x, hside_a ▸ ⟨x, hx, rfl⟩, rfl⟩
              rw [hbase_a] at hm; obtain ⟨u, hu, heq⟩ := hm
              show (value (qN.chart (realPt x))).re ∈ s.opp.ray; rw [heq]; simpa [realPt, value] using hu
            have hmono_q : ∀ x₁ x₂ : ℝ, x₁ ∈ s.opp.ray → x₂ ∈ s.opp.ray →
                s.opp.sign * x₁ < s.opp.sign * x₂ → s.opp.sign * qN.atReal x₁ < s.opp.sign * qN.atReal x₂ := by
              intro x₁ x₂ hx₁ hx₂ hlt
              have hcont_at : ContinuousOn (fun t : ℝ => s.opp.sign * qN.atReal (s.opp.sign * t)) (Set.Ici 0) := by
                refine continuousOn_const.mul (Complex.continuous_re.continuousOn.comp ?_ (fun _ _ => trivial))
                intro t ht
                have hne : qN.chart (realPt (s.opp.sign * t)) ≠ pole := hpa.2.2.2.2.2.2.2.2.2.2.2 _ (by simp)
                exact (N4_5.continuousAt_value hne).continuousWithinAt.comp
                  (hpa.2.2.1.comp (OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id))).continuousOn
                    (fun u _ => N4_5J.realPt_mem_closure _)) (fun _ _ => trivial)
              have hinj_at : InjOn (fun t : ℝ => s.opp.sign * qN.atReal (s.opp.sign * t)) (Set.Ici 0) := fun t₁ ht₁ t₂ ht₂ heq => by
                have h1 : qN.atReal (s.opp.sign * t₁) = qN.atReal (s.opp.sign * t₂) :=
                  mul_left_cancel₀ (by cases s <;> norm_num [Side.opp, Side.sign]) heq
                have hch_eq : qN.chart (realPt (s.opp.sign * t₁)) = qN.chart (realPt (s.opp.sign * t₂)) := by
                  have hreal : ∀ t ∈ Set.Ici (0 : ℝ), qN.chart (realPt (s.opp.sign * t)) = realPt (qN.atReal (s.opp.sign * t)) := fun t ht => by
                    rcases eq_or_lt_of_le ht with rfl | htp
                    · simp only [mul_zero]; show qN.chart (pt 0) = realPt (value (qN.chart (pt 0))).re
                      rw [hpa.2.2.2.2.2.2.2.2.2.1]; simp [realPt, value]
                    · have hm : qN.chart (realPt (s.opp.sign * t)) ∈ qN.base :=
                        ⟨realPt (s.opp.sign * t), hside_a ▸ ⟨s.opp.sign * t, by show 0 < s.opp.sign * (s.opp.sign * t); rw [← mul_assoc, Side.sign_sq, one_mul]; exact htp, rfl⟩, rfl⟩
                      rw [hbase_a] at hm; obtain ⟨u, _, heq'⟩ := hm
                      rw [heq']; simp [Pocket.atReal, realPt, value]
                  rw [hreal t₁ ht₁, hreal t₂ ht₂, h1]
                have hpt := hpa.2.2.2.1 (N4_5J.realPt_mem_closure _) (N4_5J.realPt_mem_closure _) hch_eq
                exact mul_left_cancel₀ (by cases s <;> norm_num [Side.opp, Side.sign]) (Complex.ofReal_injective (OnePoint.coe_injective hpt))
              have h0_val : s.opp.sign * qN.atReal (s.opp.sign * 0) = 0 := by
                simp only [mul_zero]; show s.opp.sign * (value (qN.chart (pt 0))).re = 0
                rw [hpa.2.2.2.2.2.2.2.2.2.1]; simp [value]
              have hpos_val : ∀ t > 0, 0 < s.opp.sign * qN.atReal (s.opp.sign * t) := fun t ht =>
                hbase_mem_q (s.opp.sign * t) (by show 0 < s.opp.sign * (s.opp.sign * t); rw [← mul_assoc, Side.sign_sq, one_mul]; exact ht)
              have hstrict : StrictMonoOn (fun t : ℝ => s.opp.sign * qN.atReal (s.opp.sign * t)) (Set.Ici 0) :=
                (hcont_at.strictMonoOn_of_injOn_Ici hinj_at).resolve_right fun hanti => by
                  have := hanti (le_refl 0) zero_le_one zero_lt_one; rw [h0_val] at this; linarith [hpos_val 1 one_pos]
              have hres := hstrict (le_of_lt hx₁) (le_of_lt hx₂) hlt
              have hx1' : s.opp.sign * (s.opp.sign * x₁) = x₁ := by rw [← mul_assoc, Side.sign_sq, one_mul]
              have hx2' : s.opp.sign * (s.opp.sign * x₂) = x₂ := by rw [← mul_assoc, Side.sign_sq, one_mul]
              rwa [hx1', hx2'] at hres
            have hqa_maps : ∀ z : N42_1ChartRead.K, qa z ∈ closure half := fun z => by
              rw [hqa_eq]; exact hpa.2.2.2.2.1 z.2
            have hg_maps : ∀ z : N42_1ChartRead.K, g z ∈ closure half := fun z => by
              rw [N42_1RecordOperations.compCode_eq hqa_maps z, hF_m]
              obtain ⟨_, _, _, _, hmaps_m, _⟩ := hcg_m.chart_spec hnd_c
              exact hmaps_m (hqa_maps z)
            have hg_fin : ∀ z : ℂ, 0 < z.im → g ⟨pt z, N1_1.pt_mem_cl (le_of_lt hz)⟩ ≠ pole := fun z hz => by
              rw [N42_1RecordOperations.compCode_eq hqa_maps, hF_m, hqa_eq]
              have hne_q := hpa.2.2.2.2.2.1 z hz
              have him_q : 0 < (localCoord qN.chart z).im :=
                hpa.2.1 (hpa.2.2.2.2.2.2.2.2.1 ▸ mem_image_of_mem _ hz)
              rw [← N17_2Chart.pt_value hne_q]; exact hcg_m.finite_on_cl hnd_c _ him_q.le
            have huniq_g : ∀ w ∈ s.opp.physicalRay,
                ∃ x ∈ s.opp.ray, g ⟨realPt x, N4_5J.realPt_mem_closure _⟩ = w ∧
                  ∀ z : N42_1ChartRead.K, g z = w → z = ⟨realPt x, N4_5J.realPt_mem_closure _⟩ := fun w hw => by
              obtain ⟨xF, hxF_ray, hxF_eq, huF⟩ := huniq_m w hw
              obtain ⟨x, hx_ray, hxq⟩ := hpre_qa xF hxF_ray
              refine ⟨x, hx_ray, ?_, fun z hz => ?_⟩
              · rw [N42_1RecordOperations.compCode_eq hqa_maps]
                simpa [hqa_eq, hxq] using hxF_eq
              · rw [N42_1RecordOperations.compCode_eq hqa_maps z] at hz
                have h1 := congrArg Subtype.val (huF _ hz)
                rw [hqa_eq z] at h1
                exact Subtype.ext (hpa.2.2.2.1 z.2 (N4_5J.realPt_mem_closure x) (h1.trans hxq.symm))
            set yF := st_m.1.2.2.2.2.2.2
            set y₀_ps : ℝ := if yF = 0 then 0 else realInvOf (realPt yF) qa
            have hy0_ps_ray : y₀_ps = 0 ∨ y₀_ps ∈ s.opp.ray := by
              by_cases h0 : yF = 0
              · left; simp [y₀_ps, h0]
              · right; simp only [y₀_ps, h0, ↓reduceIte]
                obtain ⟨r, hr, hch⟩ := hpre_qa yF (hyF_ray_m.resolve_left h0)
                have hinv : realInvOf (realPt yF) qa = r := realInvOf_eq
                  (fun z hz => Subtype.ext (hpa.2.2.2.1 z.2 (N4_5J.realPt_mem_closure r) (by rw [← hqa_eq z, hz, hch])))
                  (by rw [hqa_eq, hch])
                exact hinv ▸ hr
            have hy0_ps_ch : yF ≠ 0 → y₀_ps ∈ s.opp.ray ∧ qN.chart (realPt y₀_ps) = realPt yF := fun h0 => by
              obtain ⟨r, hr, hch⟩ := hpre_qa yF (hyF_ray_m.resolve_left h0)
              have hinv : realInvOf (realPt yF) qa = r := realInvOf_eq
                (fun z hz => Subtype.ext (hpa.2.2.2.1 z.2 (N4_5J.realPt_mem_closure r) (by rw [← hqa_eq z, hz, hch])))
                (by rw [hqa_eq, hch])
              simp only [y₀_ps, h0, ↓reduceIte, hinv]; exact ⟨hr, hch⟩
            have hy0_ps_gt : ∀ x : ℝ, s.opp.sign * (x - y₀_ps) > 0 → g ⟨realPt x, N4_5J.realPt_mem_closure _⟩ ∈ s.opp.physicalRay := fun x hx => by
              have hx_ray : x ∈ s.opp.ray := by
                have hy_nn : 0 ≤ s.opp.sign * y₀_ps := by rcases hy0_ps_ray with rfl | h' ; · simp ; exact le_of_lt h'
                show 0 < s.opp.sign * x; linarith [mul_sub s.opp.sign x y₀_ps]
              have hqx_eq : qN.chart (realPt x) = realPt (qN.atReal x) := by
                have hm : qN.chart (realPt x) ∈ qN.base := ⟨realPt x, hside_a ▸ ⟨x, hx_ray, rfl⟩, rfl⟩
                rw [hbase_a] at hm; obtain ⟨u, _, heq⟩ := hm; rw [heq]; simp [Pocket.atReal, realPt, value]
              have hgt_yF : s.opp.sign * (qN.atReal x - yF) > 0 := by
                by_cases h0 : yF = 0
                · rw [h0, sub_zero]; exact hbase_mem_q x hx_ray
                · obtain ⟨hy0_r, hy0_c⟩ := hy0_ps_ch h0
                  have hlt := hmono_q y₀_ps x hy0_r hx_ray (by linarith [mul_sub s.opp.sign x y₀_ps])
                  have hyat : qN.atReal y₀_ps = yF := by show (value (qN.chart (realPt y₀_ps))).re = yF; rw [hy0_c]; simp [realPt, value]
                  rw [hyat] at hlt; linarith [mul_sub s.opp.sign (qN.atReal x) yF]
              rw [N42_1RecordOperations.compCode_eq hqa_maps,
                  show (⟨qa ⟨realPt x, N4_5J.realPt_mem_closure _⟩, _⟩ : N42_1ChartRead.K) =
                    ⟨realPt (qN.atReal x), N4_5J.realPt_mem_closure _⟩ from Subtype.ext (by rw [hqa_eq, hqx_eq])]
              exact hyF_gt_m (qN.atReal x) hgt_yF
            have hy0_ps_le : ∀ x : ℝ, 0 ≤ s.opp.sign * x → s.opp.sign * x ≤ s.opp.sign * y₀_ps →
                g ⟨realPt x, N4_5J.realPt_mem_closure _⟩ ∉ s.opp.physicalRay := fun x hx1 hx2 => by
              rcases eq_or_lt_of_le hx1 with h0 | hpos
              · have hx0 : x = 0 := (mul_eq_zero.1 h0.symm).resolve_left (by cases s <;> norm_num [Side.opp, Side.sign])
                subst hx0
                rw [N42_1RecordOperations.compCode_eq hqa_maps,
                    show (⟨qa ⟨realPt 0, N4_5J.realPt_mem_closure _⟩, _⟩ : N42_1ChartRead.K) =
                      ⟨realPt 0, N4_5J.realPt_mem_closure _⟩ from Subtype.ext (by rw [hqa_eq]; simpa [realPt] using hpa.2.2.2.2.2.2.2.2.2.1)]
                exact hyF_le_m 0 (by simp) (by rcases hyF_ray_m with h' | h'; · simp [h']; · simp [le_of_lt h'])
              · have hne_yF : yF ≠ 0 := fun h0 => by simp [y₀_ps, h0] at hx2; linarith
                obtain ⟨hy0_r, hy0_c⟩ := hy0_ps_ch hne_yF
                have hqx_eq : qN.chart (realPt x) = realPt (qN.atReal x) := by
                  have hm : qN.chart (realPt x) ∈ qN.base := ⟨realPt x, hside_a ▸ ⟨x, hpos, rfl⟩, rfl⟩
                  rw [hbase_a] at hm; obtain ⟨u, _, heq⟩ := hm; rw [heq]; simp [Pocket.atReal, realPt, value]
                have hle_at : s.opp.sign * qN.atReal x ≤ s.opp.sign * yF := by
                  rcases eq_or_lt_of_le hx2 with heq | hlt
                  · have hx_eq : x = y₀_ps := mul_left_cancel₀ (by cases s <;> norm_num [Side.opp, Side.sign]) heq
                    rw [hx_eq]; show s.opp.sign * (value (qN.chart (realPt y₀_ps))).re ≤ _; rw [hy0_c]; simp [realPt, value]
                  · have hm := hmono_q x y₀_ps hpos hy0_r hlt
                    have hyat : qN.atReal y₀_ps = yF := by show (value (qN.chart (realPt y₀_ps))).re = yF; rw [hy0_c]; simp [realPt, value]
                    exact (hyat ▸ hm).le
                rw [N42_1RecordOperations.compCode_eq hqa_maps,
                    show (⟨qa ⟨realPt x, N4_5J.realPt_mem_closure _⟩, _⟩ : N42_1ChartRead.K) =
                      ⟨realPt (qN.atReal x), N4_5J.realPt_mem_closure _⟩ from Subtype.ext (by rw [hqa_eq, hqx_eq])]
                exact hyF_le_m (qN.atReal x) (le_of_lt (hbase_mem_q x hpos)) hle_at
            obtain ⟨hy0_eq_ps, a_sc, ha_sc_pos, hlam_eq, hcn_eq, hcn_maps⟩ := hterm_canon hlam_s hg_maps
              (fun z hz => by
                have h1 := haff_a z hz
                simpa [← ha_eq, localCoord, Function.comp_apply, g, hF_m, hqa_eq,
                  N42_1RecordOperations.compCode_eq hqa_maps] using h1)
              hg_fin huniq_g hy0_ps_ray hy0_ps_gt hy0_ps_le
            -- Identify `canonRemActive` with `wallScale a_sc⁻¹ (upPass k s v h).remaining` via `hmean_a`!
            have hrem_desc := hgu.2.2.2.2.2.2.1
            have hrem_valid : (upPass k s v h).remaining.valid := hrem_desc.1
            have hcan_valid : (canonRemActive s st_m.1.2.1 qa yF y₀_ps (lam_s * a_sc)).valid :=
              canonRemActive_valid (hcm_m.2.1.symm ▸ hcg_m.word_ok).1 hdn_wm (mul_pos hlam_s ha_sc_pos)
                hqa_eq hside_a hpa.2.2.2.1 hpre_qa hmono_q hyF_ray_m hle_yF_m hy0_ps_ch
            have hrem_eq : (activePS k s st_m.1 a).2.2.2.2.2.1 = wallScale a_sc⁻¹ (upPass k s v h).remaining := by
              have heq_can : (activePS k s st_m.1 a).2.2.2.2.2.1 = canonRemActive s st_m.1.2.1 qa yF y₀_ps (lam_s * a_sc) := by
                simp only [activePS, htop, ↓reduceIte]; rw [← hlam_eq]; rfl
              rw [heq_can]
              have hqN_bhe : InteractingSLE.IsBoundedHarmonicExtension (qN.pocketHeights st_m.1.2.1 k) (qN.changes st_m.1.2.1)
                  (Classical.epsilon (InteractingSLE.IsBoundedHarmonicExtension (qN.pocketHeights st_m.1.2.1 k) (qN.changes st_m.1.2.1))) :=
                Classical.epsilon_spec (N7_3Base.exists_pocket_bhe hisp_a.1 st_m.1.2.1 k)
              have hrem_bhe := N4_1.mean_spec' k (passWord k s (upPass k s v h).remaining)
              let F_exc : Set ℝ :=
                ((fun x => s.sign * (x - y₀) / (lam_s * a_sc)) '' qN.changes st_m.1.2.1) ∪
                ((fun x => s.sign * x / a_sc) '' (passWord k s (upPass k s v h).remaining).marks)
              have hF_fin : F_exc.Finite :=
                ((N4_5J.changes_finite hisp_a.1 st_m.1.2.1).image _).union ((N7_1H.finite_marks _).image _)
              have hval_eq : ∀ r : ℝ, 0 ≤ r →
                  (canonRemActive s st_m.1.2.1 qa yF y₀_ps (lam_s * a_sc)).val r =
                  (wallScale a_sc⁻¹ (upPass k s v h).remaining).val r :=
                hwall_val_of_cofin hF_fin fun r hr hrF => by
                  rw [wallScale_val (inv_pos.2 ha_sc_pos), inv_inv]
                  have hnot1 : lam_s * (s.sign * (a_sc * r)) + y₀ ∉ qN.changes st_m.1.2.1 := fun hm =>
                    hrF (Or.inl ⟨_, hm, by
                      rw [add_sub_cancel_right]; have : s.sign * (lam_s * (s.sign * (a_sc * r))) = (lam_s * a_sc) * r := by
                        have := Side.sign_sq s; nlinarith
                      rw [this, mul_div_cancel_left₀ _ (mul_pos hlam_s ha_sc_pos).ne']⟩)
                  have hnot2 : s.sign * (a_sc * r) ∉ (passWord k s (upPass k s v h).remaining).marks := fun hm =>
                    hrF (Or.inr ⟨_, hm, by
                      have : s.sign * (s.sign * (a_sc * r)) = a_sc * r := by rw [← mul_assoc, Side.sign_sq, one_mul]
                      rw [this, mul_div_cancel_left₀ _ ha_sc_pos.ne']⟩)
                  have hbd := hbhe_bdry_eq hlam_s hqN_bhe hrem_bhe
                    (fun z hz => by simpa [← ha_eq, hcm_m.2.1] using hmean_a z hz) hnot1 hnot2
                  have harg_eq : lam_s * (s.sign * (a_sc * r)) + y₀ = y₀_ps + s.sign * (lam_s * a_sc * r) := by
                    rw [hy0_eq_ps]; ring
                  rw [harg_eq] at hbd hnot1
                  have hlhs := canonRemActive_val_eq (hcm_m.2.1.symm ▸ hcg_m.word_ok).1 hqa_eq hside_a hpa.2.2.2.1
                    hpre_qa hbase_mem_q hmono_q (mul_pos hlam_s ha_sc_pos) hyF_ray_m
                    (fun h0 => by simp [y₀_ps, h0]) hy0_ps_ch hr hnot1
                  have hrhs : (passWord k s (upPass k s v h).remaining).heights k (s.sign * (a_sc * r)) =
                      s.sign * InteractingSLE.sleLambda k * (-1 + (upPass k s v h).remaining.val (a_sc * r)) := by
                    have hcum := N7_3Base.passWord_cum_self k s hrem_valid (mul_pos ha_sc_pos hr).le
                    unfold Word.heights InteractingSLE.forceBoundaryData
                    cases s
                    · have hn : (-1 : ℝ) * (a_sc * r) < 0 := by nlinarith [mul_pos ha_sc_pos hr]
                      simp only [Side.sign, hn, ↓reduceIte, abs_of_neg hn, neg_mul, one_mul, neg_neg]
                      have hcum' : (passWord k .left (upPass k .left v h).remaining).cum .left (a_sc * r) =
                          -2 + (upPass k .left v h).remaining.val (a_sc * r) := hcum
                      unfold Word.cum at hcum'; simp only [Word.atSide, Side.select, Word.xL, Word.ρL] at hcum' ⊢; linarith
                    · have hp : 0 < (1 : ℝ) * (a_sc * r) := by nlinarith [mul_pos ha_sc_pos hr]
                      simp only [Side.sign, not_lt.2 hp.le, ↓reduceIte, abs_of_pos hp, one_mul]
                      have hcum' : (passWord k .right (upPass k .right v h).remaining).cum .right (a_sc * r) =
                          -2 + (upPass k .right v h).remaining.val (a_sc * r) := hcum
                      unfold Word.cum at hcum'; simp only [Word.atSide, Side.select, Word.xR, Word.ρR] at hcum' ⊢; linarith
                  have hcomb : s.sign * InteractingSLE.sleLambda k * (-1 + (canonRemActive s st_m.1.2.1 qa yF y₀_ps (lam_s * a_sc)).val r) =
                      s.sign * InteractingSLE.sleLambda k * (-1 + (upPass k s v h).remaining.val (a_sc * r)) :=
                    hlhs.trans (hbd.trans hrhs)
                  have hne_sl : s.sign * InteractingSLE.sleLambda k ≠ 0 :=
                    mul_ne_zero (by cases s <;> norm_num [Side.sign])
                      (div_ne_zero Real.pi_ne_zero (Real.sqrt_ne_zero'.2 hk.1))
                  linarith [mul_left_cancel₀ hne_sl hcomb]
              have hnz_can : ∀ i, (canonRemActive s st_m.1.2.1 qa yF y₀_ps (lam_s * a_sc)).diff i ≠ 0 := fun i => by
                unfold canonRemActive Wall.diff; split_ifs with h0
                · exact Fin.elim0 (by simpa [h0] using i)
                · exact of_decide_eq_true (List.mem_filter.1 (List.get_mem _ i)).2
              have hnz_rem : ∀ i, (wallScale a_sc⁻¹ (upPass k s v h).remaining).diff i ≠ 0 := fun i => by
                simpa [wallScale, Wall.diff, List.get_eq_getElem] using hrem_desc.2.1 ⟨i.1, by simpa [wallScale] using i.2⟩
              exact wall_eq_of_val_eq_reduced hcan_valid (wallScale_valid (inv_pos.2 ha_sc_pos) hrem_valid)
                hnz_can hnz_rem hval_eq
            refine ⟨by rw [hst_next, hrem_eq]; exact wallScale_valid (inv_pos.2 ha_sc_pos) hrem_valid,
              by rw [hst_next]; simpa [activePS, htop] using hcn_maps,
              a_sc, ha_sc_pos, by rw [hst_next]; exact harc_eq,
              by rw [hst_next]; simpa [activePS, htop] using hcn_eq, by rw [hst_next]; exact hrem_eq⟩
          · -- Non-terminal active step (`a.life ≠ ⊤`): `done` stays `false`!
            have hst_next : (stepCodePS k s)^[m + 1] (initPS k s v, h) =
                (activePS k s st_m.1 a, N62_4.activeCode k a st_m.2 a.life.toNNReal) := by
              rw [hstep_eq]; simp [stepCodePS, hnd_m, hrdy, htop]
            refine ⟨fun _ => ?_, fun hf => by simp [hst_next, activePS, htop] at hf⟩
            have hcm_s := hgm_succ.2.2.2.1 (m + 1) le_rfl
            have hnd_cs : ((upPass k s v h).cursor (m + 1)).done = false := by
              rw [← hcm_s.2.2.1, hst_next]; simp [activePS, htop]
            have hzip_p := hreg_m.2.2.2.2.2.2 htop
            set t := a.life.toNNReal
            have hWc' : Continuous a.toDrive.realDriver := hreg_m.2.1.comp continuous_real_toNNReal
            have hW0' : a.toDrive.realDriver 0 = 0 := by simpa [Drive.realDriver] using hreg_m.2.2.1
            have hL_eq : ∀ i : Fin st_m.1.2.1.left.length, a.toDrive.left st_m.1.2.1 i t =
                -MartChar.RealFlow.rightImg (fun r => -a.toDrive.realDriver r) (-st_m.1.2.1.xL i) t :=
              fun i => by simpa [hcm_m.2.1] using hzip_p.2.2.2.2.2.1 ⟨i.1, by simpa [hcm_m.2.1] using i.2⟩
            have hR_eq : ∀ i : Fin st_m.1.2.1.right.length, a.toDrive.right st_m.1.2.1 i t =
                MartChar.RealFlow.rightImg a.toDrive.realDriver (st_m.1.2.1.xR i) t :=
              fun i => by simpa [hcm_m.2.1] using hzip_p.2.2.2.2.2.2.1 ⟨i.1, by simpa [hcm_m.2.1] using i.2⟩
            have hrew_ok : PassWordOK k s (a.reword st_m.1.2.1 t) := by
              simpa [hcm_m.2.1] using hzip_p.2.2.2.2.2.2.2.1
            have hrew_nr : ¬ (a.reword st_m.1.2.1 t).ready := by
              simpa [hcm_m.2.1] using hzip_p.2.2.2.2.2.2.2.2
            have ht_pos : 0 < t := by
              by_contra h0; simp only [not_lt, le_zero_iff] at h0
              have hrew0 : a.reword st_m.1.2.1 t = st_m.1.2.1 := by
                have ho_m := (hcm_m.2.1.symm ▸ hcg_m.word_ok).1
                unfold Stage.reword; cases hw_m : st_m.1.2.1 with | mk L R =>
                  congr 1 <;> refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
                  · have hi : i < L.length := by simpa using hi1
                    have h1 := hL_eq ⟨i, by simpa [hw_m] using hi⟩
                    have hnn : 0 ≤ -st_m.1.2.1.xL ⟨i, by simpa [hw_m] using hi⟩ := neg_nonneg.2 (ho_m.1 _)
                    rw [h0] at h1
                    have hr0 := MartChar.RealFlow.rightImg_zero hWc'.neg (by simp [hW0']) hnn
                    simp only [List.getElem_ofFn, h0, hreg_m.2.2.1, sub_zero, Word.ρL, List.get_eq_getElem]
                    refine Prod.ext ?_ (by simp [hw_m])
                    have h1' : a.toDrive.left ⟨L, R⟩ ⟨i, hi⟩ 0 = L[i].1 := by
                      simpa [hw_m, hr0, Word.xL, List.get_eq_getElem] using h1
                    simpa [hw_m] using h1'
                  · have hi : i < R.length := by simpa using hi1
                    have h1 := hR_eq ⟨i, by simpa [hw_m] using hi⟩
                    have hnn : 0 ≤ st_m.1.2.1.xR ⟨i, by simpa [hw_m] using hi⟩ := ho_m.2.1 _
                    rw [h0] at h1
                    have hr0 := MartChar.RealFlow.rightImg_zero hWc' hW0' hnn
                    simp only [List.getElem_ofFn, h0, hreg_m.2.2.1, sub_zero, Word.ρR, List.get_eq_getElem]
                    refine Prod.ext ?_ (by simp [hw_m])
                    have h1' : a.toDrive.right ⟨L, R⟩ ⟨i, hi⟩ 0 = R[i].1 := by
                      simpa [hw_m, hr0, Word.xR, List.get_eq_getElem] using h1
                    simpa [hw_m] using h1'
              exact hrew_nr (hrew0.symm ▸ hrdy)
            have hw_eq_rew : ((stepCodePS k s)^[m + 1] (initPS k s v, h)).1.2.1 = a.reword st_m.1.2.1 t := by
              rw [hst_next]; simp [activePS, htop]
            have hzc_eq : ∀ z : N42_1ChartRead.K, N42_1StageChartCode.chartCode a t z = a.zipChart t z.1 := fun z =>
              N42_1StageChartCode.chartCode_eq hreg_m.2.1 hreg_m.2.2.1 t hzip_p.1 hzip_p.2.2.1 z
            have hch_eq : ∀ z : N42_1ChartRead.K, ((stepCodePS k s)^[m + 1] (initPS k s v, h)).1.1 z =
                st_m.1.1 ⟨a.zipChart t z.1, hzip_p.2.1 z.2⟩ := fun z => by
              rw [hst_next]; simp only [activePS, htop, ↓reduceIte]
              rw [N42_1RecordOperations.compCode_eq (fun w => by rw [hzc_eq]; exact hzip_p.2.1 w.2) z]
              congr 1; exact Subtype.ext (hzc_eq z)
            have hzip_u := fun y (hy : y ∈ s.opp.ray) =>
              zipChart_unique_preimage_opp hreg_m.1 hreg_m.2.1 hreg_m.2.2.1 hreg_m.2.2.2.2.1
                ht_pos (ENNReal.coe_toNNReal htop).le htop (ENNReal.coe_toNNReal htop)
                hzip_p.1 hzip_p.2.2.1 hzip_p.2.2.2.2.1 hzip_p.2.2.2.1 hy
            -- Every nonzero mark on `s.opp` is strictly alive, hence mapped injectively & distinct from `0`-mark!
            have hopp_s : ∀ i j : Fin ((((stepCodePS k s)^[m + 1] (initPS k s v, h)).1.2.1).atSide s.opp).length,
                ((((stepCodePS k s)^[m + 1] (initPS k s v, h)).1.2.1).atSide s.opp |>.get i).1 =
                ((((stepCodePS k s)^[m + 1] (initPS k s v, h)).1.2.1).atSide s.opp |>.get j).1 → i = j := by
              rw [hw_eq_rew]; intro i j heq
              have hlen_opp : ((a.reword st_m.1.2.1 t).atSide s.opp).length = (st_m.1.2.1.atSide s.opp).length := by
                cases s <;> simp [Stage.reword, Word.atSide, Side.opp]
              set i' : Fin (st_m.1.2.1.atSide s.opp).length := Fin.cast hlen_opp i
              set j' : Fin (st_m.1.2.1.atSide s.opp).length := Fin.cast hlen_opp j
              have hval_rew : ∀ l : Fin ((a.reword st_m.1.2.1 t).atSide s.opp).length,
                  (((a.reword st_m.1.2.1 t).atSide s.opp).get l).1 =
                  match s.opp with
                  | .right => MartChar.RealFlow.rightImg a.toDrive.realDriver (((st_m.1.2.1.atSide s.opp).get (Fin.cast hlen_opp l)).1) t - a.W t
                  | .left => -MartChar.RealFlow.rightImg (fun r => -a.toDrive.realDriver r) (-((st_m.1.2.1.atSide s.opp).get (Fin.cast hlen_opp l)).1) t - a.W t := fun l => by
                cases s with
                | left => simpa [Stage.reword, Word.atSide, Side.opp, Word.xR, List.get_eq_getElem] using congrArg (· - a.W t) (hR_eq (Fin.cast hlen_opp l))
                | right => simpa [Stage.reword, Word.atSide, Side.opp, Word.xL, List.get_eq_getElem] using congrArg (· - a.W t) (hL_eq (Fin.cast hlen_opp l))
              have ho_m := (hcm_m.2.1.symm ▸ hcg_m.word_ok).1
              have hxi_j : ((st_m.1.2.1.atSide s.opp).get i').1 = ((st_m.1.2.1.atSide s.opp).get j').1 := by
                have h1 : (((a.reword st_m.1.2.1 t).atSide s.opp).get i).1 = (((a.reword st_m.1.2.1 t).atSide s.opp).get j).1 := heq
                rw [hval_rew i, hval_rew j] at h1
                have halive_opp : ∀ x : ℝ, x ∈ s.opp.ray →
                    (match s.opp with | .right => MartChar.RealFlow.Alive a.toDrive.realDriver x t | .left => MartChar.RealFlow.Alive (fun r => -a.toDrive.realDriver r) (-x) t) := fun x hx => by
                  obtain ⟨hx_r, hx_z, _⟩ := hzip_u x hx
                  have hzc_cl := N42_1ClosedChart.zipChart_closed hreg_m.1 hreg_m.2.1 hreg_m.2.2.1 ht_pos (ENNReal.coe_toNNReal htop).le
                  have hgood := PathMeasurable.good_of_generated hreg_m.1
                  have htrack_sub : pt '' a.track t ⊆ a.path.trace := fun _ ⟨_, ⟨r, hr, rfl⟩, rfl⟩ => by
                    rw [PathMeasurable.path_eq_raw hgood, N4_1.trace_ofRaw]
                    rcases eq_or_lt_of_le hr.2 with rfl | hlt
                    · exact ⟨1, by rw [PathMeasurable.raw_apply, if_pos hgood, N6_2.fromTime_one]; simp [Stage.endPoint, htop, t]⟩
                    · let vr : unitInterval := ⟨(r : ℝ) / (1 + (r : ℝ)), div_nonneg r.coe_nonneg (by positivity), (div_le_one (by positivity)).2 (by linarith)⟩
                      refine ⟨vr, ?_⟩
                      rw [PathMeasurable.raw_apply, if_pos hgood]; unfold Stage.fromTime
                      have h1' : 1 - (vr : ℝ) = 1 / (1 + (r : ℝ)) := by dsimp only [vr]; field_simp [show (1 : ℝ) + r ≠ 0 by positivity]; ring
                      have h2' : ((vr : ℝ) / (1 - (vr : ℝ))).toNNReal = r := by
                        rw [h1']; dsimp only [vr]; rw [div_div_eq_mul_div, mul_one_div, div_self (by positivity), Real.toNNReal_coe]
                      rw [h2', if_pos (by show (vr : ℝ) < 1; dsimp only [vr]; rw [div_lt_one (by positivity)]; linarith)]
                  have hoff : extendFrom QuantumZipper.H (a.unzip t) ((match s.opp with
                      | .right => MartChar.RealFlow.rightImg a.toDrive.realDriver x t - a.W t
                      | .left => -MartChar.RealFlow.rightImg (fun r => -a.toDrive.realDriver r) (-x) t - a.W t : ℝ) : ℂ) ∉ a.track t := fun htr => by
                    have he := hzc_cl.2.2.2.2.2 (N4_5J.realPt_mem_closure _)
                    change a.zipChart t (realPt _) = _ at he
                    rw [hx_z, N4_6Zip.uzChart_coe_of_mem (by simp [QuantumZipper.Hbar])] at he
                    exact Set.disjoint_left.1 hreg_m.2.2.2.2.1 (htrack_sub ⟨_, htr, he.symm⟩) ⟨x, hx, rfl⟩
                  obtain ⟨y, hy_r, hy_ext, u_sol, hu_sol, _⟩ := N7_3Pocket.inverse_live hreg_m.1 hreg_m.2.1 hreg_m.2.2.1 ht_pos (ENNReal.coe_toNNReal htop).le hx_r hoff
                  have hy_eq_x : y = x := by
                    have he := hzc_cl.2.2.2.2.2 (N4_5J.realPt_mem_closure _)
                    change a.zipChart t (realPt _) = _ at he
                    rw [hx_z, N4_6Zip.uzChart_coe_of_mem (by simp [QuantumZipper.Hbar]), hy_ext] at he
                    exact (Complex.ofReal_injective (OnePoint.coe_injective he)).symm
                  rw [hy_eq_x] at hu_sol
                  cases s with
                  | left =>
                    exact (InteractingSLE.Certify2426.exists_isForwardSol_iff_alive hWc' (by rw [hW0']; simpa [Side.opp, Side.ray, Side.sign] using hx)).1 ⟨u_sol, hu_sol⟩
                  | right =>
                    exact (InteractingSLE.Certify2426.exists_isForwardSol_iff_alive hWc'.neg (by change -a.toDrive.realDriver 0 < -x; rw [hW0']; have : 0 < (-1 : ℝ) * x := hx; linarith)).1
                      ((Certify2426.exists_isForwardSol_neg_iff (W := a.toDrive.realDriver)).1 ⟨u_sol, hu_sol⟩)
                by_cases hxi0 : ((st_m.1.2.1.atSide s.opp).get i').1 = 0
                · by_cases hxj0 : ((st_m.1.2.1.atSide s.opp).get j').1 = 0
                  · rw [hxi0, hxj0]
                  · have hxj_r : ((st_m.1.2.1.atSide s.opp).get j').1 ∈ s.opp.ray := by
                      cases s; · exact lt_of_le_of_ne (ho_m.2.1 j') (Ne.symm hxj0)
                      · exact lt_of_le_of_ne (ho_m.1 j') hxj0
                    have hal := halive_opp _ hxj_r
                    cases s with
                    | left =>
                      have hrg : MartChar.RealFlow.rightImg a.toDrive.realDriver (((st_m.1.2.1.atSide .right).get i').1) t =
                          MartChar.RealFlow.gImg a.toDrive.realDriver (((st_m.1.2.1.atSide .right).get j').1) t := by
                        rw [← MartChar.RealFlow.rightImg_eq_gImg hWc' t.coe_nonneg hal]; linarith
                      exact InteractingSLE.Sec7.ColCov.eq_of_rightImg_eq_gImg hWc' t.coe_nonneg hal hrg
                    | right =>
                      have hrg : MartChar.RealFlow.rightImg (fun r => -a.toDrive.realDriver r) (-((st_m.1.2.1.atSide .left).get i').1) t =
                          MartChar.RealFlow.gImg (fun r => -a.toDrive.realDriver r) (-((st_m.1.2.1.atSide .left).get j').1) t := by
                        rw [← MartChar.RealFlow.rightImg_eq_gImg hWc'.neg t.coe_nonneg hal]; linarith
                      linarith [InteractingSLE.Sec7.ColCov.eq_of_rightImg_eq_gImg hWc'.neg t.coe_nonneg hal hrg]
                · have hxi_r : ((st_m.1.2.1.atSide s.opp).get i').1 ∈ s.opp.ray := by
                    cases s; · exact lt_of_le_of_ne (ho_m.2.1 i') (Ne.symm hxi0)
                    · exact lt_of_le_of_ne (ho_m.1 i') hxi0
                  have hal := halive_opp _ hxi_r
                  cases s with
                  | left =>
                    have hrg : MartChar.RealFlow.rightImg a.toDrive.realDriver (((st_m.1.2.1.atSide .right).get j').1) t =
                        MartChar.RealFlow.gImg a.toDrive.realDriver (((st_m.1.2.1.atSide .right).get i').1) t := by
                      rw [← MartChar.RealFlow.rightImg_eq_gImg hWc' t.coe_nonneg hal]; linarith
                    exact (InteractingSLE.Sec7.ColCov.eq_of_rightImg_eq_gImg hWc' t.coe_nonneg hal hrg).symm
                  | right =>
                    have hrg : MartChar.RealFlow.rightImg (fun r => -a.toDrive.realDriver r) (-((st_m.1.2.1.atSide .left).get j').1) t =
                        MartChar.RealFlow.gImg (fun r => -a.toDrive.realDriver r) (-((st_m.1.2.1.atSide .left).get i').1) t := by
                      rw [← MartChar.RealFlow.rightImg_eq_gImg hWc'.neg t.coe_nonneg hal]; linarith
                    linarith [InteractingSLE.Sec7.ColCov.eq_of_rightImg_eq_gImg hWc'.neg t.coe_nonneg hal hrg]
              have hcast := hopp_dist_m i' j' hxi_j
              exact Fin.ext (congrArg Fin.val hcast)
            -- `DistinctNonzero` after `a.reword`: on `s.opp` from `hopp_s`; on `s` since `¬ ready` forces `rightImg (±W) 0 t = ±W t`!
            have hdn_s : DistinctNonzero ((stepCodePS k s)^[m + 1] (initPS k s v, h)).1.2.1 := by
              intro s' i j hi heq
              by_cases hs' : s' = s.opp
              · subst hs'; exact hopp_s i j heq
              · have hs_eq : s' = s := by cases s <;> cases s' <;> simp_all [Side.opp]
                subst hs_eq
                rw [hw_eq_rew] at i j hi heq ⊢
                have hlen_s : ((a.reword st_m.1.2.1 t).atSide s).length = (st_m.1.2.1.atSide s).length := by
                  cases s <;> simp [Stage.reword, Word.atSide]
                set i' : Fin (st_m.1.2.1.atSide s).length := Fin.cast hlen_s i
                set j' : Fin (st_m.1.2.1.atSide s).length := Fin.cast hlen_s j
                -- Since `hrew_ok.2 0 le_rfl` gives `avoid k ≤ (a.reword st_m.1.2.1 t).cum s.opp 0` and `avoid k = k/2 - 2 > -2`,
                -- `¬ (a.reword st_m.1.2.1 t).ready` forces `(a.reword st_m.1.2.1 t).cum s 0 ≤ -2`, whereas `hrdy` gives `st_m.1.2.1.cum s 0 > -2`,
                -- so some `s`-mark hits `0`, forcing `rightImg (±W) 0 t = ±W t`!
                have hcum_s_le : (a.reword st_m.1.2.1 t).cum s 0 ≤ -2 := by
                  have hthr : InteractingSLE.ForceWord.ThresholdCondition (a.reword st_m.1.2.1 t).ρL
                      (a.reword st_m.1.2.1 t).ρR 0 (a.reword st_m.1.2.1 t).xL (a.reword st_m.1.2.1 t).xR := by
                    by_contra hnt; exact hrew_nr ⟨hrew_ok.1, hnt⟩
                  have hs_sum : ∀ d : Side,
                      (∑ l ∈ Finset.univ.filter (fun l => (((a.reword st_m.1.2.1 t).atSide d).get l).1 = 0),
                        (((a.reword st_m.1.2.1 t).atSide d).get l).2) = (a.reword st_m.1.2.1 t).cum d 0 := fun d => by
                    unfold Word.cum; rw [Finset.sum_filter]
                    exact Finset.sum_congr rfl fun _ _ => by simp [abs_nonpos_iff]
                  have hopp_gt : -2 < (a.reword st_m.1.2.1 t).cum s.opp 0 := by
                    have h1 := hrew_ok.2 0 le_rfl; have h2 : -2 < avoid k := by unfold avoid; linarith [hk.1]
                    linarith
                  rcases hthr with hL_thr | hR_thr
                  · cases s
                    · simpa [Word.atSide, Side.select, Word.xL, Word.ρL, hs_sum .left] using hL_thr
                    · have hle' : (a.reword st_m.1.2.1 t).cum .left 0 ≤ -2 := by
                        simpa [Word.atSide, Side.select, Word.xL, Word.ρL, hs_sum .left] using hL_thr
                      linarith
                  · cases s
                    · have hle' : (a.reword st_m.1.2.1 t).cum .right 0 ≤ -2 := by
                        simpa [Word.atSide, Side.select, Word.xR, Word.ρR, hs_sum .right] using hR_thr
                      linarith
                    · simpa [Word.atSide, Side.select, Word.xR, Word.ρR, hs_sum .right] using hR_thr
                have hcum_s_gt : -2 < st_m.1.2.1.cum s 0 := by
                  by_contra hle; push_neg at hle
                  apply hrdy.2
                  have hs_sum : ∀ d : Side,
                      (∑ l ∈ Finset.univ.filter (fun l => ((st_m.1.2.1.atSide d).get l).1 = 0),
                        ((st_m.1.2.1.atSide d).get l).2) = st_m.1.2.1.cum d 0 := fun d => by
                    unfold Word.cum; rw [Finset.sum_filter]
                    exact Finset.sum_congr rfl fun _ _ => by simp [abs_nonpos_iff]
                  cases s
                  · left; simpa [Word.atSide, Side.select, Word.xL, Word.ρL, hs_sum .left] using hle
                  · right; simpa [Word.atSide, Side.select, Word.xR, Word.ρR, hs_sum .right] using hle
                have hex_hit : ∃ l : Fin ((a.reword st_m.1.2.1 t).atSide s).length,
                    (((a.reword st_m.1.2.1 t).atSide s).get l).1 = 0 := by
                  by_contra hnone; push_neg at hnone
                  have hz : (a.reword st_m.1.2.1 t).cum s 0 = 0 := by
                    unfold Word.cum; exact Finset.sum_eq_zero fun l _ => if_neg (by simpa [abs_nonpos_iff] using hnone l)
                  linarith
                obtain ⟨l0, hl0⟩ := hex_hit
                have ho_m := (hcm_m.2.1.symm ▸ hcg_m.word_ok).1
                have hWt : a.toDrive.realDriver t = a.W t := by simp [Drive.realDriver]
                have hcast_eq : i' = j' := by
                  cases s with
                  | left =>
                    have hl0_eq := hL_eq (Fin.cast hlen_s l0)
                    have hzero_l0 : MartChar.RealFlow.rightImg (fun r => -a.toDrive.realDriver r) (-st_m.1.2.1.xL (Fin.cast hlen_s l0)) t = -a.W t := by
                      have : a.toDrive.left st_m.1.2.1 (Fin.cast hlen_s l0) t - a.W t = 0 := by
                        simpa [Stage.reword, Word.atSide, List.get_eq_getElem] using hl0
                      linarith
                    have hedge0 : MartChar.RealFlow.rightImg (fun r => -a.toDrive.realDriver r) 0 t = -a.W t :=
                      le_antisymm
                        ((MartChar.RealFlow.rightImg_mono_index hWc'.neg t.coe_nonneg (neg_nonneg.2 (ho_m.1 _))).trans hzero_l0.le)
                        (by simpa [hWt] using MartChar.RealFlow.le_rightImg hWc'.neg 0 t.coe_nonneg)
                    have hi_neg : (((a.reword st_m.1.2.1 t).atSide .left).get i).1 < 0 :=
                      lt_of_le_of_ne (hrew_ok.1.1 i) hi
                    have hi_val : (((a.reword st_m.1.2.1 t).atSide .left).get i).1 =
                        -MartChar.RealFlow.rightImg (fun r => -a.toDrive.realDriver r) (-st_m.1.2.1.xL i') t - a.W t := by
                      simpa [Stage.reword, Word.atSide, List.get_eq_getElem] using congrArg (· - a.W t) (hL_eq i')
                    have hj_val : (((a.reword st_m.1.2.1 t).atSide .left).get j).1 =
                        -MartChar.RealFlow.rightImg (fun r => -a.toDrive.realDriver r) (-st_m.1.2.1.xL j') t - a.W t := by
                      simpa [Stage.reword, Word.atSide, List.get_eq_getElem] using congrArg (· - a.W t) (hL_eq j')
                    have hM_gt : MartChar.RealFlow.rightImg (fun r => -a.toDrive.realDriver r) 0 t <
                        MartChar.RealFlow.rightImg (fun r => -a.toDrive.realDriver r) (-st_m.1.2.1.xL i') t := by linarith
                    obtain ⟨r_al, hr_pos, hr_al, hrg⟩ := InteractingSLE.Restart.RetAux79.exists_alive_gImg_eq hWc'.neg t.coe_nonneg hM_gt
                    have hri := InteractingSLE.Sec7.ColCov.eq_of_rightImg_eq_gImg hWc'.neg t.coe_nonneg hr_al hrg.symm
                    have hrj := InteractingSLE.Sec7.ColCov.eq_of_rightImg_eq_gImg hWc'.neg t.coe_nonneg hr_al (by linarith)
                    exact hdn_wm .left i' j' (by show st_m.1.2.1.xL i' ≠ 0; linarith) (by show st_m.1.2.1.xL i' = st_m.1.2.1.xL j'; linarith)
                  | right =>
                    have hl0_eq := hR_eq (Fin.cast hlen_s l0)
                    have hzero_l0 : MartChar.RealFlow.rightImg a.toDrive.realDriver (st_m.1.2.1.xR (Fin.cast hlen_s l0)) t = a.W t := by
                      have : a.toDrive.right st_m.1.2.1 (Fin.cast hlen_s l0) t - a.W t = 0 := by
                        simpa [Stage.reword, Word.atSide, List.get_eq_getElem] using hl0
                      linarith
                    have hedge0 : MartChar.RealFlow.rightImg a.toDrive.realDriver 0 t = a.W t :=
                      le_antisymm
                        ((MartChar.RealFlow.rightImg_mono_index hWc' t.coe_nonneg (ho_m.2.1 _)).trans hzero_l0.le)
                        (by simpa [hWt] using MartChar.RealFlow.le_rightImg hWc' 0 t.coe_nonneg)
                    have hi_pos : 0 < (((a.reword st_m.1.2.1 t).atSide .right).get i).1 :=
                      lt_of_le_of_ne (hrew_ok.1.2.1 i) (Ne.symm hi)
                    have hi_val : (((a.reword st_m.1.2.1 t).atSide .right).get i).1 =
                        MartChar.RealFlow.rightImg a.toDrive.realDriver (st_m.1.2.1.xR i') t - a.W t := by
                      simpa [Stage.reword, Word.atSide, List.get_eq_getElem] using congrArg (· - a.W t) (hR_eq i')
                    have hj_val : (((a.reword st_m.1.2.1 t).atSide .right).get j).1 =
                        MartChar.RealFlow.rightImg a.toDrive.realDriver (st_m.1.2.1.xR j') t - a.W t := by
                      simpa [Stage.reword, Word.atSide, List.get_eq_getElem] using congrArg (· - a.W t) (hR_eq j')
                    have hM_gt : MartChar.RealFlow.rightImg a.toDrive.realDriver 0 t <
                        MartChar.RealFlow.rightImg a.toDrive.realDriver (st_m.1.2.1.xR i') t := by linarith
                    obtain ⟨r_al, hr_pos, hr_al, hrg⟩ := InteractingSLE.Restart.RetAux79.exists_alive_gImg_eq hWc' t.coe_nonneg hM_gt
                    have hri := InteractingSLE.Sec7.ColCov.eq_of_rightImg_eq_gImg hWc' t.coe_nonneg hr_al hrg.symm
                    have hrj := InteractingSLE.Sec7.ColCov.eq_of_rightImg_eq_gImg hWc' t.coe_nonneg hr_al (by linarith)
                    exact hdn_wm .right i' j' (by show st_m.1.2.1.xR i' ≠ 0; linarith) (by show st_m.1.2.1.xR i' = st_m.1.2.1.xR j'; linarith)
                exact Fin.ext (congrArg Fin.val hcast_eq)
            -- Unique preimages on `s.opp.physicalRay` via `huniq_m` + `zipChart_unique_preimage_opp`!
            have huniq_s : ∀ w ∈ s.opp.physicalRay,
                ∃ x ∈ s.opp.ray,
                  ((stepCodePS k s)^[m + 1] (initPS k s v, h)).1.1 ⟨realPt x, N4_5J.realPt_mem_closure _⟩ = w ∧
                  ∀ z : N42_1ChartRead.K, ((stepCodePS k s)^[m + 1] (initPS k s v, h)).1.1 z = w →
                    z = ⟨realPt x, N4_5J.realPt_mem_closure _⟩ := fun w hw => by
              obtain ⟨xF, hxF_ray, hxF_eq, huF⟩ := huniq_m w hw
              obtain ⟨hx_ray, hxz, huz⟩ := hzip_u xF hxF_ray
              refine ⟨_, hx_ray, by rw [hch_eq]; simpa [hxz] using hxF_eq, fun z hz => ?_⟩
              rw [hch_eq] at hz
              exact huz z (congrArg Subtype.val (huF _ hz))
            -- Tracked `yF'` invariants at step `m + 1`!
            set yF := st_m.1.2.2.2.2.2.2
            set yF' := ((stepCodePS k s)^[m + 1] (initPS k s v, h)).1.2.2.2.2.2.2
            have hyF'_def : yF' = if yF = 0 then (((a.reword st_m.1.2.1 t).atSide s.opp).getD 0 (0, 0)).1
                else realInvOf (realPt yF) (N42_1StageChartCode.chartCode a t) := by
              show ((stepCodePS k s)^[m + 1] (initPS k s v, h)).1.2.2.2.2.2.2 = _
              rw [hst_next]; simp [activePS, htop]
            have hzc_cl := N42_1ClosedChart.zipChart_closed hreg_m.1 hreg_m.2.1 hreg_m.2.2.1 ht_pos (ENNReal.coe_toNNReal htop).le
            have hZ_real : ∀ r : ℝ, a.zipChart t (realPt r) = pt (extendFrom QuantumZipper.H (a.unzip t) (r : ℂ)) := fun r => by
              have he := hzc_cl.2.2.2.2.2 (N4_5J.realPt_mem_closure r)
              change a.zipChart t (pt (r : ℂ)) = _
              rw [he, N4_6Zip.uzChart_coe_of_mem (by simp [QuantumZipper.Hbar])]; rfl
            -- Exact characterization of `yF'` in BOTH `yF = 0` and `yF ∈ s.opp.ray`!
            have hyF'_exact : yF' = match s.opp with
                | .right => MartChar.RealFlow.rightImg a.toDrive.realDriver yF t - a.W t
                | .left => -MartChar.RealFlow.rightImg (fun r => -a.toDrive.realDriver r) (-yF) t - a.W t := by
              rw [hyF'_def]; by_cases h0 : yF = 0
              · rw [if_pos h0, h0]
                -- When `yF = 0`, ALL marks of `st_m.1.2.1.atSide s.opp` are at `0` (by `hle_yF_m`), and `PassWordOK` ensures nonemptiness (actually `cum s.opp 0 ≥ avoid k`, or wait: for `k = 4, u.bottom = 0`, `st_m.1.2.1.atSide s.opp` ALWAYS starts with a `0`-mark from `initPS` or `atNewRoot` — prove `(st_m.1.2.1.atSide s.opp).length > 0` from `PassWordOK`? Wait: `List.getD 0` gives `0` if empty, so let's verify `0 < (st_m.1.2.1.atSide s.opp).length`!)
                -- Note: if `yF = 0`, then `m = 0` (since every non-terminal connect step moves `yF` into `s.opp.ray` and every non-terminal active step has `a.zipChart t (pt 0) = pt (a.η t) ≠ pt 0`, so `yF` ONLY equals `0` at `m = 0` where `st_0.1.2.1 = passWord k s v` has `atSide s.opp = [(0, avoid k)]`!)
                -- Prove `(st_m.1.2.1.atSide s.opp) ≠ []` directly from `m = 0` OR check `0 < length`:
                have hne_opp : 0 < (st_m.1.2.1.atSide s.opp).length := by
                  have hcur_ne : ∀ j, ((upPass k s v h).cursor j).done = false → 0 < (((upPass k s v h).cursor j).w.atSide s.opp).length := fun j => by
                    induction j with
                    | zero => intro _; cases s <;> simp [upPass, Pass.cursor, Cursor.beginPass, passWord, Word.atSide, Side.opp]
                    | succ j ihj =>
                      intro hnd_j
                      change (((upPass k s v h).cursor j).step k s).done = false at hnd_j
                      unfold Cursor.step at hnd_j
                      by_cases hd_j : ((upPass k s v h).cursor j).done = true
                      · rw [if_pos hd_j] at hnd_j; exact absurd (hd_j.symm.trans hnd_j) Bool.noConfusion
                      · have hnd_j' : ((upPass k s v h).cursor j).done = false := Bool.eq_false_iff.2 hd_j
                        rw [if_neg hd_j] at hnd_j
                        change 0 < ((((upPass k s v h).cursor j).step k s).w.atSide s.opp).length
                        unfold Cursor.step; rw [if_neg hd_j]
                        split_ifs with hr_j
                        · rw [if_pos hr_j] at hnd_j; unfold Cursor.activeStep at hnd_j ⊢; dsimp only at hnd_j ⊢
                          split_ifs at hnd_j with ht_j
                          · simp [Cursor.complete] at hnd_j
                          · rw [if_neg ht_j]; have h1 := ihj hnd_j'; cases s <;> simpa [Stage.reword, Word.atSide, Side.opp] using h1
                        · rw [if_neg hr_j] at hnd_j; unfold Cursor.connect at hnd_j ⊢; dsimp only at hnd_j ⊢
                          split_ifs at hnd_j with hE_j
                          · simp [Cursor.complete] at hnd_j
                          · rw [if_neg hE_j]; cases s <;> simp [Word.atNewRoot, Steps.word, Word.atSide, Side.opp, InteractingSLE.flowLineNL, InteractingSLE.flowLineNR]
                  rw [hcm_m.2.1]; exact hcur_ne m hnd_c
                have h0_fst : ((st_m.1.2.1.atSide s.opp).get ⟨0, hne_opp⟩).1 = 0 := by
                  have hle := hle_yF_m _ (List.get_mem _ ⟨0, hne_opp⟩); rw [h0, abs_zero] at hle; exact abs_nonpos_iff.1 hle
                cases s with
                | left =>
                  have hR0 := hR_eq ⟨0, hne_opp⟩
                  have hget : (((a.reword st_m.1.2.1 t).atSide .right).getD 0 (0, 0)).1 = a.toDrive.right st_m.1.2.1 ⟨0, hne_opp⟩ t - a.W t := by
                    simp [Stage.reword, Word.atSide, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hne_opp)]
                  rw [hget, hR0]; show MartChar.RealFlow.rightImg a.toDrive.realDriver (st_m.1.2.1.xR ⟨0, hne_opp⟩) t - a.W t = _
                  rw [show st_m.1.2.1.xR ⟨0, hne_opp⟩ = 0 from h0_fst]
                | right =>
                  have hL0 := hL_eq ⟨0, hne_opp⟩
                  have hget : (((a.reword st_m.1.2.1 t).atSide .left).getD 0 (0, 0)).1 = a.toDrive.left st_m.1.2.1 ⟨0, hne_opp⟩ t - a.W t := by
                    simp [Stage.reword, Word.atSide, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hne_opp)]
                  rw [hget, hL0]; show -MartChar.RealFlow.rightImg (fun r => -a.toDrive.realDriver r) (-st_m.1.2.1.xL ⟨0, hne_opp⟩) t - a.W t = _
                  rw [show st_m.1.2.1.xL ⟨0, hne_opp⟩ = 0 from h0_fst, neg_zero]
              · rw [if_neg h0]
                obtain ⟨-, hxz, huz⟩ := hzip_u yF (hyF_ray_m.resolve_left h0)
                exact realInvOf_eq (fun z hz => huz z (by rwa [← hzc_eq z])) (by rw [hzc_eq]; exact hxz)
            have hyF'_ray : yF' = 0 ∨ yF' ∈ s.opp.ray := by
              rw [hyF'_exact]
              have hWt : a.toDrive.realDriver t = a.W t := by simp [Drive.realDriver]
              have hnn : 0 ≤ s.opp.sign * (match s.opp with
                  | .right => MartChar.RealFlow.rightImg a.toDrive.realDriver yF t - a.W t
                  | .left => -MartChar.RealFlow.rightImg (fun r => -a.toDrive.realDriver r) (-yF) t - a.W t) := by
                cases s with
                | left =>
                  have h1 := MartChar.RealFlow.le_rightImg hWc' yF t.coe_nonneg
                  simp only [Side.opp, Side.sign, one_mul]; linarith
                | right =>
                  have h1 := MartChar.RealFlow.le_rightImg hWc'.neg (-yF) t.coe_nonneg
                  simp only [Side.opp, Side.sign, neg_one_mul]; change -a.toDrive.realDriver t ≤ _ at h1; linarith
              by_cases hz : (match s.opp with
                  | .right => MartChar.RealFlow.rightImg a.toDrive.realDriver yF t - a.W t
                  | .left => -MartChar.RealFlow.rightImg (fun r => -a.toDrive.realDriver r) (-yF) t - a.W t) = 0
              · exact Or.inl hz
              · exact Or.inr (lt_of_le_of_ne hnn (Ne.symm (mul_ne_zero (by cases s <;> norm_num [Side.opp, Side.sign]) hz)))
            have hle_yF' : ∀ m' ∈ ((stepCodePS k s)^[m + 1] (initPS k s v, h)).1.2.1.atSide s.opp, |m'.1| ≤ |yF'| := by
              rw [hw_eq_rew]; intro m' hm'
              have ho_m := (hcm_m.2.1.symm ▸ hcg_m.word_ok).1
              have hle_s : s.opp.sign * m'.1 ≤ s.opp.sign * yF' := by
                rw [hyF'_exact]
                cases s with
                | left =>
                  obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.1 hm'
                  have hi : idx < st_m.1.2.1.right.length := by simpa [Stage.reword, Word.atSide, Side.opp] using hidx
                  have h1 := hR_eq ⟨idx, hi⟩
                  have hm_le : st_m.1.2.1.xR ⟨idx, hi⟩ ≤ yF := by
                    have hle := hle_yF_m _ (List.get_mem _ ⟨idx, hi⟩)
                    have hnn_y : 0 ≤ yF := by rcases hyF_ray_m with rfl | h'; exact le_rfl; exact le_of_lt h'
                    rw [abs_of_nonneg (ho_m.2.1 ⟨idx, hi⟩), abs_of_nonneg hnn_y] at hle; exact hle
                  have hmono := MartChar.RealFlow.rightImg_mono_index hWc' t.coe_nonneg hm_le
                  simp only [Stage.reword, Word.atSide, Side.opp, List.getElem_ofFn, Side.sign, one_mul, h1]; linarith
                | right =>
                  obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.1 hm'
                  have hi : idx < st_m.1.2.1.left.length := by simpa [Stage.reword, Word.atSide, Side.opp] using hidx
                  have h1 := hL_eq ⟨idx, hi⟩
                  have hm_le : -st_m.1.2.1.xL ⟨idx, hi⟩ ≤ -yF := by
                    have hle := hle_yF_m _ (List.get_mem _ ⟨idx, hi⟩)
                    have hnp_y : yF ≤ 0 := by rcases hyF_ray_m with rfl | h'; exact le_rfl; have : 0 < (-1 : ℝ) * yF := h'; linarith
                    rw [abs_of_nonpos (ho_m.1 ⟨idx, hi⟩), abs_of_nonpos hnp_y] at hle; exact hle
                  have hmono := MartChar.RealFlow.rightImg_mono_index hWc'.neg t.coe_nonneg hm_le
                  simp only [Stage.reword, Word.atSide, Side.opp, List.getElem_ofFn, Side.sign, neg_one_mul, h1]; linarith
              have hm'_nn : 0 ≤ s.opp.sign * m'.1 := by
                obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.1 hm'
                cases s; · exact hrew_ok.1.2.1 ⟨idx, hidx⟩
                · simp only [Side.opp, Side.sign, neg_one_mul]; linarith [hrew_ok.1.1 ⟨idx, hidx⟩]
              have hy'_nn : 0 ≤ s.opp.sign * yF' := by rcases hyF'_ray with h' | h'; simp [h']; exact le_of_lt h'
              have habs : ∀ r : ℝ, 0 ≤ s.opp.sign * r → |r| = s.opp.sign * r := fun r hr => by
                cases s; · simp only [Side.opp, Side.sign, one_mul] at hr ⊢; exact abs_of_nonneg hr
                · simp only [Side.opp, Side.sign, neg_one_mul] at hr ⊢; exact abs_of_nonpos (by linarith)
              rw [habs m'.1 hm'_nn, habs yF' hy'_nn]; exact hle_s
            have hyF'_0 : ((stepCodePS k s)^[m + 1] (initPS k s v, h)).1.1 ⟨realPt yF', N4_5J.realPt_mem_closure _⟩ = pt 0 := by
              rw [hch_eq]
              by_cases h0 : yF = 0
              · -- `a.zipChart t (realPt yF') = pt 0`: approach `yF'` from `s.opp`-side via `x_n → yF'` with `a.zipChart t (realPt x_n) = realPt (s.opp.sign / (n + 1)) → pt 0`!
                have hxn := fun n : ℕ => hzip_u (s.opp.sign * (1 / ((n : ℝ) + 1)))
                  (by show 0 < s.opp.sign * (s.opp.sign * (1 / ((n : ℝ) + 1))); rw [← mul_assoc, Side.sign_sq, one_mul]; positivity)
                have hlim_x : Tendsto (fun n : ℕ => match s.opp with
                    | .right => MartChar.RealFlow.rightImg a.toDrive.realDriver (s.opp.sign * (1 / ((n : ℝ) + 1))) t - a.W t
                    | .left => -MartChar.RealFlow.rightImg (fun r => -a.toDrive.realDriver r) (-(s.opp.sign * (1 / ((n : ℝ) + 1)))) t - a.W t)
                    atTop (𝓝 yF') := by
                  rw [hyF'_exact, h0, neg_zero]
                  rw [Metric.tendsto_atTop]; intro ε hε
                  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
                  refine ⟨N, fun n hn => ?_⟩
                  have h1 : 1 / ((n : ℝ) + 1) < ε := (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)).trans_lt hN
                  cases s with
                  | left =>
                    have hle1 := MartChar.RealFlow.rightImg_mono_index hWc' t.coe_nonneg (show (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) by positivity)
                    have hle2 := InteractingSLE.Restart.FlowStopIdentLL.rightImg_le_add_index hWc' t.coe_nonneg (show (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) by positivity)
                    simp only [Side.opp, Side.sign, one_mul, Real.dist_eq]; rw [abs_of_nonneg (by linarith)]; linarith
                  | right =>
                    have hle1 := MartChar.RealFlow.rightImg_mono_index hWc'.neg t.coe_nonneg (show (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) by positivity)
                    have hle2 := InteractingSLE.Restart.FlowStopIdentLL.rightImg_le_add_index hWc'.neg t.coe_nonneg (show (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) by positivity)
                    simp only [Side.opp, Side.sign, neg_one_mul, neg_neg, Real.dist_eq]; rw [abs_of_nonpos (by linarith)]; linarith
                have hlim_z : Tendsto (fun n : ℕ => a.zipChart t (realPt (match s.opp with
                    | .right => MartChar.RealFlow.rightImg a.toDrive.realDriver (s.opp.sign * (1 / ((n : ℝ) + 1))) t - a.W t
                    | .left => -MartChar.RealFlow.rightImg (fun r => -a.toDrive.realDriver r) (-(s.opp.sign * (1 / ((n : ℝ) + 1)))) t - a.W t)))
                    atTop (𝓝 (a.zipChart t (realPt yF'))) :=
                  (hzip_p.1.continuousWithinAt (N4_5J.realPt_mem_closure yF')).tendsto.comp
                    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
                      ((OnePoint.continuous_coe.comp Complex.continuous_ofReal).tendsto yF' |>.comp hlim_x)
                      (Eventually.of_forall fun _ => N4_5J.realPt_mem_closure _))
                have hlim_0 : Tendsto (fun n : ℕ => realPt (s.opp.sign * (1 / ((n : ℝ) + 1)))) atTop (𝓝 (pt 0)) := by
                  have h0' : Tendsto (fun n : ℕ => s.opp.sign * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
                    simpa using tendsto_const_nhds.mul tendsto_one_div_add_atTop_nhds_zero_nat
                  simpa [realPt] using (OnePoint.continuous_coe.comp Complex.continuous_ofReal).tendsto 0 |>.comp h0'
                have hz0 : a.zipChart t (realPt yF') = pt 0 :=
                  tendsto_nhds_unique hlim_z (hlim_0.congr fun n => (hxn n).2.1.symm)
                rw [show (⟨a.zipChart t (realPt yF'), hzip_p.2.1 _⟩ : N42_1ChartRead.K) = ⟨realPt 0, N4_5J.realPt_mem_closure 0⟩ from Subtype.ext hz0]
                simpa [h0] using hyF_0_m
              · obtain ⟨-, hxz, _⟩ := hzip_u yF (hyF_ray_m.resolve_left h0)
                rw [show (⟨a.zipChart t (realPt yF'), hzip_p.2.1 _⟩ : N42_1ChartRead.K) = ⟨realPt yF, N4_5J.realPt_mem_closure yF⟩ from Subtype.ext (by rw [hyF'_exact]; exact hxz)]
                exact hyF_0_m
            have hyF'_gt : ∀ x : ℝ, s.opp.sign * (x - yF') > 0 →
                ((stepCodePS k s)^[m + 1] (initPS k s v, h)).1.1 ⟨realPt x, N4_5J.realPt_mem_closure _⟩ ∈ s.opp.physicalRay := fun x hx => by
              rw [hch_eq]
              have hx_ray : x ∈ s.opp.ray := by
                have hy_nn : 0 ≤ s.opp.sign * yF' := by rcases hyF'_ray with h' | h'; simp [h']; exact le_of_lt h'
                show 0 < s.opp.sign * x; linarith [mul_sub s.opp.sign x yF']
              have hoff : extendFrom QuantumZipper.H (a.unzip t) (x : ℂ) ∉ a.track t := by
                rw [hyF'_exact] at hx
                cases s with
                | left =>
                  have hnn_y : 0 ≤ yF := by rcases hyF_ray_m with rfl | h'; exact le_rfl; exact le_of_lt h'
                  have hm0 := MartChar.RealFlow.rightImg_mono_index hWc' t.coe_nonneg hnn_y
                  exact N42_1NewBank.right_edge_off hreg_m.1 hreg_m.2.1 hreg_m.2.2.1 ht_pos (ENNReal.coe_toNNReal htop).le
                    (by simp only [Side.opp, Side.sign, one_mul] at hx; linarith)
                | right =>
                  have hnp_y : 0 ≤ -yF := by rcases hyF_ray_m with rfl | h'; exact le_rfl; have : 0 < (-1 : ℝ) * yF := h'; linarith
                  have hm0 := MartChar.RealFlow.rightImg_mono_index hWc'.neg t.coe_nonneg hnp_y
                  exact N42_1NewBank.left_edge_off hreg_m.1 hreg_m.2.1 hreg_m.2.2.1 ht_pos (ENNReal.coe_toNNReal htop).le
                    (by simp only [Side.opp, Side.sign, neg_one_mul] at hx; linarith)
              obtain ⟨y, hy_r, hy_ext, _⟩ := N7_3Pocket.inverse_live hreg_m.1 hreg_m.2.1 hreg_m.2.2.1 ht_pos (ENNReal.coe_toNNReal htop).le hx_ray hoff
              have hzy : a.zipChart t (realPt x) = realPt y := by rw [hZ_real x, hy_ext]; rfl
              have hgt_yF : s.opp.sign * (y - yF) > 0 := by
                by_cases h0 : yF = 0
                · rw [h0, sub_zero]; exact hy_r
                · obtain ⟨-, hxz, _⟩ := hzip_u yF (hyF_ray_m.resolve_left h0)
                  obtain ⟨-, _, hord, hyeq1, hyeq2, _⟩ := N7_3Pocket.inverse_live_outward hreg_m.1 hreg_m.2.1 hreg_m.2.2.1
                    ht_pos (ENNReal.coe_toNNReal htop).le
                    (show yF' ∈ s.opp.ray from by rw [hyF'_exact]; exact (hzip_u yF (hyF_ray_m.resolve_left h0)).1)
                    hx_ray
                    (by
                      have hy'_r := (hzip_u yF (hyF_ray_m.resolve_left h0)).1
                      rw [← hyF'_exact] at hy'_r
                      cases s
                      · simp only [Side.opp, Side.ray, Side.sign] at hy'_r hx_ray hx
                        rw [abs_of_pos (by linarith : 0 < yF'), abs_of_pos (by linarith : 0 < x)]; linarith
                      · simp only [Side.opp, Side.ray, Side.sign] at hy'_r hx_ray hx
                        rw [abs_of_neg (by linarith : yF' < 0), abs_of_neg (by linarith : x < 0)]; linarith)
                    (by
                      intro htr
                      have hgood := PathMeasurable.good_of_generated hreg_m.1
                      have htr_sub : pt '' a.track t ⊆ a.path.trace := fun _ ⟨_, ⟨r, hr, rfl⟩, rfl⟩ => by
                        rw [PathMeasurable.path_eq_raw hgood, N4_1.trace_ofRaw]
                        rcases eq_or_lt_of_le hr.2 with rfl | hlt
                        · exact ⟨1, by rw [PathMeasurable.raw_apply, if_pos hgood, N6_2.fromTime_one]; simp [Stage.endPoint, htop, t]⟩
                        · let vr : unitInterval := ⟨(r : ℝ) / (1 + (r : ℝ)), div_nonneg r.coe_nonneg (by positivity), (div_le_one (by positivity)).2 (by linarith)⟩
                          refine ⟨vr, ?_⟩
                          rw [PathMeasurable.raw_apply, if_pos hgood]; unfold Stage.fromTime
                          have h1' : 1 - (vr : ℝ) = 1 / (1 + (r : ℝ)) := by dsimp only [vr]; field_simp [show (1 : ℝ) + r ≠ 0 by positivity]; ring
                          have h2' : ((vr : ℝ) / (1 - (vr : ℝ))).toNNReal = r := by
                            rw [h1']; dsimp only [vr]; rw [div_div_eq_mul_div, mul_one_div, div_self (by positivity), Real.toNNReal_coe]
                          rw [h2', if_pos (by show (vr : ℝ) < 1; dsimp only [vr]; rw [div_lt_one (by positivity)]; linarith)]
                      have hz1 : a.zipChart t (realPt yF') = realPt yF := by rw [hyF'_exact]; exact hxz
                      rw [hZ_real yF'] at hz1
                      exact Set.disjoint_left.1 hreg_m.2.2.2.2.1 (htr_sub ⟨_, htr, hz1⟩) ⟨yF, hyF_ray_m.resolve_left h0, rfl⟩)
                  have hy1 : _ = yF := Complex.ofReal_injective (OnePoint.coe_injective (by rw [← hyeq1, ← hZ_real yF', hyF'_exact]; exact hxz))
                  have hy2 : _ = y := Complex.ofReal_injective (OnePoint.coe_injective (by rw [← hyeq2, ← hy_ext]))
                  rw [hy1, hy2] at hord
                  have hyF_in := hyF_ray_m.resolve_left h0
                  cases s
                  · simp only [Side.opp, Side.ray, Side.sign] at hyF_in hy_r ⊢
                    rw [abs_of_pos (by linarith : 0 < yF), abs_of_pos (by linarith : 0 < y)] at hord; linarith
                  · simp only [Side.opp, Side.ray, Side.sign] at hyF_in hy_r ⊢
                    rw [abs_of_neg (by linarith : yF < 0), abs_of_neg (by linarith : y < 0)] at hord; linarith
              rw [show (⟨a.zipChart t (realPt x), hzip_p.2.1 _⟩ : N42_1ChartRead.K) = ⟨realPt y, N4_5J.realPt_mem_closure y⟩ from Subtype.ext hzy]
              exact hyF_gt_m y hgt_yF
            have hyF'_le : ∀ x : ℝ, 0 ≤ s.opp.sign * x → s.opp.sign * x ≤ s.opp.sign * yF' →
                ((stepCodePS k s)^[m + 1] (initPS k s v, h)).1.1 ⟨realPt x, N4_5J.realPt_mem_closure _⟩ ∉ s.opp.physicalRay := fun x hx1 hx2 hmem => by
              rw [hch_eq] at hmem
              obtain ⟨xF, hxF_r, hxF_eq, huF⟩ := huniq_m _ hmem
              have hzx := congrArg Subtype.val (huF _ hmem)
              obtain ⟨-, hx_z, hu_z⟩ := hzip_u xF hxF_r
              have hx_eq : x = match s.opp with
                  | .right => MartChar.RealFlow.rightImg a.toDrive.realDriver xF t - a.W t
                  | .left => -MartChar.RealFlow.rightImg (fun r => -a.toDrive.realDriver r) (-xF) t - a.W t :=
                Complex.ofReal_injective (OnePoint.coe_injective (congrArg Subtype.val (hu_z ⟨realPt x, N4_5J.realPt_mem_closure x⟩ hzx)))
              -- Since `st_m.1.1 (realPt xF) ∈ s.opp.physicalRay`, `hyF_le_m` forces `s.opp.sign * yF < s.opp.sign * xF`!
              have hxF_gt_yF : s.opp.sign * yF < s.opp.sign * xF := by
                by_contra hle; push_neg at hle
                exact hyF_le_m xF (le_of_lt hxF_r) hle (hxF_eq ▸ hmem)
              -- Since `xF ∈ s.opp.ray` is strictly alive and `s.opp.sign * yF < s.opp.sign * xF`, `s.opp.sign * yF' < s.opp.sign * x`, contradicting `hx2`!
              have hne_xy : x ≠ yF' := fun heq => by
                rw [heq] at hzx
                have h1 := hyF'_0; rw [hch_eq] at h1
                have h2 := h1.symm.trans (hxF_eq.symm ▸ congrArg st_m.1.1 (Subtype.ext hzx) |> fun h' => h'.trans hxF_eq)
                -- Even simpler: `st_m.1.1 (a.zipChart t (realPt yF')) = pt 0 ∉ s.opp.physicalRay`!
                have h0_mem : pt 0 ∈ s.opp.physicalRay := (h1.symm.trans (by rw [← heq, ← hch_eq]; exact rfl)) ▸ (by rw [hch_eq]; exact hmem)
                rcases h0_mem with ⟨u, hu, he⟩
                have h0u := Complex.ofReal_injective (OnePoint.coe_injective he)
                rw [← h0u] at hu; simp [Side.ray] at hu
              -- Monotonicity of `rightImg` gives `s.opp.sign * yF' ≤ s.opp.sign * x`; combined with `hx2` gives `x = yF'`, contradiction!
              have hy'_le_x : s.opp.sign * yF' ≤ s.opp.sign * x := by
                rw [hyF'_exact, hx_eq]
                cases s with
                | left =>
                  have hle : yF ≤ xF := by simp only [Side.opp, Side.sign, one_mul] at hxF_gt_yF; linarith
                  have hm := MartChar.RealFlow.rightImg_mono_index hWc' t.coe_nonneg hle
                  simp only [Side.opp, Side.sign, one_mul]; linarith
                | right =>
                  have hle : -yF ≤ -xF := by simp only [Side.opp, Side.sign, neg_one_mul] at hxF_gt_yF; linarith
                  have hm := MartChar.RealFlow.rightImg_mono_index hWc'.neg t.coe_nonneg hle
                  simp only [Side.opp, Side.sign, neg_one_mul]; linarith
              exact hne_xy (mul_left_cancel₀ (by cases s <;> norm_num [Side.opp, Side.sign]) (le_antisymm hx2 hy'_le_x))
            exact ⟨hdn_s, hopp_s, huniq_s, hyF'_ray, hle_yF', hyF'_0, hyF'_gt, hyF'_le⟩
        · -- Connect step at `m`!
          have hnr_c : ¬ ((upPass k s v h).cursor m).w.ready := fun h => hrdy (hcm_m.2.1.symm ▸ h)
          by_cases hE : st_m.1.2.1.sites s ∩ s.ray = ∅
          · -- Terminal connect step: `done` becomes `true`!
            have hst_next : (stepCodePS k s)^[m + 1] (initPS k s v, h) = (connectPS k s st_m.1, st_m.2) := by
              rw [hstep_eq]; simp [stepCodePS, hnd_m, hrdy, hE]
            refine ⟨fun hf => by simp [hst_next, connectPS, hE] at hf, fun _ => ?_⟩
            have hlen_m : (upPass k s v h).length = m + 1 := by
              have hterm : (upPass k s v h).terminates := ⟨m + 1, by
                rw [← (hgm_succ.2.2.2.1 (m + 1) le_rfl).2.2.1, hst_next]; simp [connectPS, hE]⟩
              refine le_antisymm (Nat.sInf_le (by rw [← (hgm_succ.2.2.2.1 (m + 1) le_rfl).2.2.1, hst_next]; simp [connectPS, hE])) ?_
              by_contra hlt; push_neg at hlt
              have hle_m : (upPass k s v h).length ≤ m := Nat.lt_succ_iff.1 hlt
              have hdone_m : ((upPass k s v h).cursor m).done = true := by
                have hmono : ∀ d, ((upPass k s v h).cursor ((upPass k s v h).length + d)).done = true := fun d => by
                  induction d with
                  | zero => exact Nat.sInf_mem hterm
                  | succ d ihd => show (((upPass k s v h).cursor ((upPass k s v h).length + d)).step k s).done = true; simp [Cursor.step, ihd]
                simpa [Nat.add_sub_of_le hle_m] using hmono (m - (upPass k s v h).length)
              rw [hnd_c] at hdone_m; exact Bool.noConfusion hdone_m
            have harc_eq : (connectPS k s st_m.1).2.2.2.1 = (upPass k s v h).arc := by
              have h1 := (hgm_succ.2.2.2.1 (m + 1) le_rfl).2.2.2.1
              rw [hst_next] at h1; exact h1.trans (congrArg (fun n => ((upPass k s v h).cursor n).past) hlen_m.symm)
            obtain ⟨lam_s, y₀, hlam_s, haff_c, -, hmean_c⟩ := N7_3Geometry.terminal_connect_affine hk (p := upPass k s v h)
              rfl hv m hlen_m hcg_m (hgm_succ.1 (m + 1) le_rfl) hnd_c hnr_c
            obtain ⟨_, _, _, _, hmaps_m, _⟩ := hcg_m.chart_spec hnd_c
            set yF := st_m.1.2.2.2.2.2.2
            obtain ⟨hy0_eq_ps, a_sc, ha_sc_pos, hlam_eq, hcn_eq, hcn_maps⟩ := hterm_canon hlam_s
              (fun z => by rw [hF_m]; exact hmaps_m z.2)
              (fun z hz => by simpa [localCoord, Function.comp_apply, hF_m] using haff_c z hz)
              (fun z hz => by rw [hF_m]; exact hcg_m.finite_on_cl hnd_c z (le_of_lt hz))
              huniq_m hyF_ray_m hyF_gt_m hyF_le_m
            have hrem_desc := hgu.2.2.2.2.2.2.1
            have hrem_valid : (upPass k s v h).remaining.valid := hrem_desc.1
            have hcan_valid : (canonRemConnect s st_m.1.2.1 yF (lam_s * a_sc)).valid :=
              canonRemConnect_valid (hcm_m.2.1.symm ▸ hcg_m.word_ok).1 hdn_wm (mul_pos hlam_s ha_sc_pos) hyF_ray_m hle_yF_m
            have hrem_eq : (connectPS k s st_m.1).2.2.2.2.2.1 = wallScale a_sc⁻¹ (upPass k s v h).remaining := by
              have heq_can : (connectPS k s st_m.1).2.2.2.2.2.1 = canonRemConnect s st_m.1.2.1 yF (lam_s * a_sc) := by
                simp only [connectPS, hE, ↓reduceIte]; rw [← hlam_eq]
              rw [heq_can]
              have hw_bhe := N4_1.mean_spec' k st_m.1.2.1
              have hrem_bhe := N4_1.mean_spec' k (passWord k s (upPass k s v h).remaining)
              let F_exc : Set ℝ :=
                ((fun x => s.sign * (x - y₀) / (lam_s * a_sc)) '' insert 0 st_m.1.2.1.marks) ∪
                ((fun x => s.sign * x / a_sc) '' (passWord k s (upPass k s v h).remaining).marks)
              have hF_fin : F_exc.Finite :=
                (((N7_1H.finite_marks _).insert 0).image _).union ((N7_1H.finite_marks _).image _)
              have hval_eq : ∀ r : ℝ, 0 ≤ r →
                  (canonRemConnect s st_m.1.2.1 yF (lam_s * a_sc)).val r =
                  (wallScale a_sc⁻¹ (upPass k s v h).remaining).val r :=
                hwall_val_of_cofin hF_fin fun r hr hrF => by
                  rw [wallScale_val (inv_pos.2 ha_sc_pos), inv_inv]
                  have hnot1 : lam_s * (s.sign * (a_sc * r)) + y₀ ∉ insert 0 st_m.1.2.1.marks := fun hm =>
                    hrF (Or.inl ⟨_, hm, by
                      rw [add_sub_cancel_right]; have : s.sign * (lam_s * (s.sign * (a_sc * r))) = (lam_s * a_sc) * r := by
                        have := Side.sign_sq s; nlinarith
                      rw [this, mul_div_cancel_left₀ _ (mul_pos hlam_s ha_sc_pos).ne']⟩)
                  have hnot2 : s.sign * (a_sc * r) ∉ (passWord k s (upPass k s v h).remaining).marks := fun hm =>
                    hrF (Or.inr ⟨_, hm, by
                      have : s.sign * (s.sign * (a_sc * r)) = a_sc * r := by rw [← mul_assoc, Side.sign_sq, one_mul]
                      rw [this, mul_div_cancel_left₀ _ ha_sc_pos.ne']⟩)
                  have hbd := hbhe_bdry_eq hlam_s hw_bhe hrem_bhe
                    (fun z hz => by simpa [hcm_m.2.1] using hmean_c z hz)
                    (fun hm => hnot1 (Set.mem_insert_of_mem _ hm)) hnot2
                  have harg_eq : lam_s * (s.sign * (a_sc * r)) + y₀ = yF + s.sign * (lam_s * a_sc * r) := by
                    rw [hy0_eq_ps]; ring
                  rw [harg_eq] at hbd hnot1
                  have hlhs := canonRemConnect_val_eq (hcm_m.2.1.symm ▸ hcg_m.word_ok).1 hE (mul_pos hlam_s ha_sc_pos)
                    hyF_ray_m hle_yF_m hr (fun hm => hnot1 (Set.mem_insert_of_mem _ hm))
                    (fun h0 => hnot1 (h0 ▸ Set.mem_insert _ _))
                  have hrhs : (passWord k s (upPass k s v h).remaining).heights k (s.sign * (a_sc * r)) =
                      s.sign * InteractingSLE.sleLambda k * (-1 + (upPass k s v h).remaining.val (a_sc * r)) := by
                    have hcum := N7_3Base.passWord_cum_self k s hrem_valid (mul_pos ha_sc_pos hr).le
                    unfold Word.heights InteractingSLE.forceBoundaryData
                    cases s
                    · have hn : (-1 : ℝ) * (a_sc * r) < 0 := by nlinarith [mul_pos ha_sc_pos hr]
                      simp only [Side.sign, hn, ↓reduceIte, abs_of_neg hn, neg_mul, one_mul, neg_neg]
                      have hcum' : (passWord k .left (upPass k .left v h).remaining).cum .left (a_sc * r) =
                          -2 + (upPass k .left v h).remaining.val (a_sc * r) := hcum
                      unfold Word.cum at hcum'; simp only [Word.atSide, Side.select, Word.xL, Word.ρL] at hcum' ⊢; linarith
                    · have hp : 0 < (1 : ℝ) * (a_sc * r) := by nlinarith [mul_pos ha_sc_pos hr]
                      simp only [Side.sign, not_lt.2 hp.le, ↓reduceIte, abs_of_pos hp, one_mul]
                      have hcum' : (passWord k .right (upPass k .right v h).remaining).cum .right (a_sc * r) =
                          -2 + (upPass k .right v h).remaining.val (a_sc * r) := hcum
                      unfold Word.cum at hcum'; simp only [Word.atSide, Side.select, Word.xR, Word.ρR] at hcum' ⊢; linarith
                  have hcomb : s.sign * InteractingSLE.sleLambda k * (-1 + (canonRemConnect s st_m.1.2.1 yF (lam_s * a_sc)).val r) =
                      s.sign * InteractingSLE.sleLambda k * (-1 + (upPass k s v h).remaining.val (a_sc * r)) :=
                    hlhs.trans (hbd.trans hrhs)
                  have hne_sl : s.sign * InteractingSLE.sleLambda k ≠ 0 :=
                    mul_ne_zero (by cases s <;> norm_num [Side.sign])
                      (div_ne_zero Real.pi_ne_zero (Real.sqrt_ne_zero'.2 hk.1))
                  linarith [mul_left_cancel₀ hne_sl hcomb]
              have hnz_can : ∀ i, (canonRemConnect s st_m.1.2.1 yF (lam_s * a_sc)).diff i ≠ 0 := fun i => by
                unfold canonRemConnect Wall.diff; split_ifs with h0
                · exact Fin.elim0 (by simpa [h0] using i)
                · exact of_decide_eq_true (List.mem_filter.1 (List.get_mem _ i)).2
              have hnz_rem : ∀ i, (wallScale a_sc⁻¹ (upPass k s v h).remaining).diff i ≠ 0 := fun i => by
                simpa [wallScale, Wall.diff, List.get_eq_getElem] using hrem_desc.2.1 ⟨i.1, by simpa [wallScale] using i.2⟩
              exact wall_eq_of_val_eq_reduced hcan_valid (wallScale_valid (inv_pos.2 ha_sc_pos) hrem_valid)
                hnz_can hnz_rem hval_eq
            refine ⟨by rw [hst_next, hrem_eq]; exact wallScale_valid (inv_pos.2 ha_sc_pos) hrem_valid,
              by rw [hst_next]; simpa [connectPS, hE] using hcn_maps,
              a_sc, ha_sc_pos, by rw [hst_next]; exact harc_eq,
              by rw [hst_next]; simpa [connectPS, hE] using hcn_eq, by rw [hst_next]; exact hrem_eq⟩
          · -- Non-terminal connect step (`E ≠ ∅`): `done` stays `false`, `F' = F ∘ translate cx`, `w' = w.atNewRoot cx`, `yF' = yF - cx`!
            have hst_next : (stepCodePS k s)^[m + 1] (initPS k s v, h) =
                (connectPS k s st_m.1, pullAdd hWin (fun z => z + (connectX s st_m.1.2.1 : ℂ)) (fun _ => 0) st_m.2) := by
              rw [hstep_eq]; simp [stepCodePS, hnd_m, hrdy, hE]
            refine ⟨fun _ => ?_, fun hf => by simp [hst_next, connectPS, hE] at hf⟩
            set cx := connectX s st_m.1.2.1
            have hcx_ray : cx ∈ s.ray := by
              have hne : (st_m.1.2.1.sites s ∩ s.ray).Nonempty := Set.nonempty_iff_ne_empty.2 hE
              have hfin : (st_m.1.2.1.sites s ∩ s.ray).Finite := (N7_3Base.finite_sites _ _).inter_of_left _
              obtain ⟨x₀, hx₀_in, hx₀_min⟩ := (hfin.image abs).exists_min_image id (hne.image abs)
              have hsInf_eq : sInf (abs '' (st_m.1.2.1.sites s ∩ s.ray)) = x₀ :=
                le_antisymm (csInf_le ⟨0, fun _ ⟨_, _, heq⟩ => heq ▸ abs_nonneg _⟩ hx₀_in)
                  (le_csInf (hne.image abs) hx₀_min)
              obtain ⟨y₀, hy₀, rfl⟩ := hx₀_in
              have hpos : 0 < |y₀| := abs_pos.2 (fun h0 => by rw [h0] at hy₀; simp [Side.ray] at hy₀)
              show 0 < s.sign * (s.sign * sInf (abs '' (st_m.1.2.1.sites s ∩ s.ray)))
              rw [← mul_assoc, Side.sign_sq, one_mul, hsInf_eq]; exact hpos
            -- `atNewRoot` produces strictly distinct positions on BOTH sides (`Fin.cons 0` + `orderEmbOfFin`)!
            have hall_dist : ∀ s' : Side, ∀ i j : Fin ((st_m.1.2.1.atNewRoot k cx).atSide s').length,
                (((st_m.1.2.1.atNewRoot k cx).atSide s').get i).1 =
                (((st_m.1.2.1.atNewRoot k cx).atSide s').get j).1 → i = j := fun s' i j heq => by
              cases s' with
              | left =>
                have hlenL : ((st_m.1.2.1.atNewRoot k cx).atSide .left).length =
                    InteractingSLE.flowLineNL (st_m.1.2.1.heights k) st_m.1.2.1.breaks cx := by
                  simp [Word.atNewRoot, Steps.word, Word.atSide]
                have heq' : InteractingSLE.flowLineXL (st_m.1.2.1.heights k) st_m.1.2.1.breaks cx (Fin.cast hlenL i) =
                    InteractingSLE.flowLineXL (st_m.1.2.1.heights k) st_m.1.2.1.breaks cx (Fin.cast hlenL j) := by
                  simpa [Word.atNewRoot, Steps.word, Word.atSide, List.get_eq_getElem] using heq
                have hinj : Function.Injective (InteractingSLE.flowLineXL (st_m.1.2.1.heights k) st_m.1.2.1.breaks cx) := by
                  intro a b hab
                  cases a using Fin.cases with
                  | zero => cases b using Fin.cases with
                    | zero => rfl
                    | succ b' =>
                      simp only [InteractingSLE.flowLineXL, Fin.cons_zero, Fin.cons_succ] at hab
                      have hlt := (Finset.mem_filter.1 (Finset.orderEmbOfFin_mem _ rfl b'.rev)).2
                      linarith
                  | succ a' => cases b using Fin.cases with
                    | zero =>
                      simp only [InteractingSLE.flowLineXL, Fin.cons_zero, Fin.cons_succ] at hab
                      have hlt := (Finset.mem_filter.1 (Finset.orderEmbOfFin_mem _ rfl a'.rev)).2
                      linarith
                    | succ b' =>
                      simp only [InteractingSLE.flowLineXL, Fin.cons_succ, sub_left_inj] at hab
                      exact congrArg Fin.succ (Fin.rev_injective ((Finset.orderEmbOfFin _ rfl).injective hab))
                exact Fin.ext (congrArg Fin.val (hinj heq'))
              | right =>
                have hlenR : ((st_m.1.2.1.atNewRoot k cx).atSide .right).length =
                    InteractingSLE.flowLineNR (st_m.1.2.1.heights k) st_m.1.2.1.breaks cx := by
                  simp [Word.atNewRoot, Steps.word, Word.atSide]
                have heq' : InteractingSLE.flowLineXR (st_m.1.2.1.heights k) st_m.1.2.1.breaks cx (Fin.cast hlenR i) =
                    InteractingSLE.flowLineXR (st_m.1.2.1.heights k) st_m.1.2.1.breaks cx (Fin.cast hlenR j) := by
                  simpa [Word.atNewRoot, Steps.word, Word.atSide, List.get_eq_getElem] using heq
                have hinj : Function.Injective (InteractingSLE.flowLineXR (st_m.1.2.1.heights k) st_m.1.2.1.breaks cx) := by
                  intro a b hab
                  cases a using Fin.cases with
                  | zero => cases b using Fin.cases with
                    | zero => rfl
                    | succ b' =>
                      simp only [InteractingSLE.flowLineXR, Fin.cons_zero, Fin.cons_succ] at hab
                      have hgt := (Finset.mem_filter.1 (Finset.orderEmbOfFin_mem _ rfl b')).2
                      linarith
                  | succ a' => cases b using Fin.cases with
                    | zero =>
                      simp only [InteractingSLE.flowLineXR, Fin.cons_zero, Fin.cons_succ] at hab
                      have hgt := (Finset.mem_filter.1 (Finset.orderEmbOfFin_mem _ rfl a')).2
                      linarith
                    | succ b' =>
                      simp only [InteractingSLE.flowLineXR, Fin.cons_succ, sub_left_inj] at hab
                      exact congrArg Fin.succ ((Finset.orderEmbOfFin _ rfl).injective hab)
                exact Fin.ext (congrArg Fin.val (hinj heq'))
            have huniq_s : ∀ w ∈ s.opp.physicalRay,
                ∃ x ∈ s.opp.ray,
                  (connectPS k s st_m.1).1 ⟨realPt x, N4_5J.realPt_mem_closure _⟩ = w ∧
                  ∀ z : N42_1ChartRead.K, (connectPS k s st_m.1).1 z = w →
                    z = ⟨realPt x, N4_5J.realPt_mem_closure _⟩ := fun w hw => by
              obtain ⟨xF, hxF_ray, hxF_eq, huF⟩ := huniq_m w hw
              have hx_in : xF - cx ∈ s.opp.ray := by
                cases s <;> simp [Side.opp, Side.ray, Side.sign] at hcx_ray hxF_ray ⊢ <;> linarith
              refine ⟨xF - cx, hx_in, ?_, fun z hz => ?_⟩
              · simp only [connectPS, hE, ↓reduceIte]
                rw [N42_1RecordOperations.compCode_eq (N42_1RecordOperations.translateCode_maps _)]
                have htr : N42_1RecordOperations.translateCode cx ⟨realPt (xF - cx), N4_5J.realPt_mem_closure _⟩ = realPt xF := by
                  show pt (((xF - cx : ℝ) : ℂ) + (cx : ℂ)) = pt (xF : ℂ); push_cast; ring_nf
                simpa [htr] using hxF_eq
              · simp only [connectPS, hE, ↓reduceIte] at hz
                rw [N42_1RecordOperations.compCode_eq (N42_1RecordOperations.translateCode_maps _)] at hz
                have h1 := congrArg Subtype.val (huF _ hz)
                cases hz1 : z.1 using OnePoint.rec with
                | infty =>
                  have : N42_1RecordOperations.translateCode cx z = pole := by simp [N42_1RecordOperations.translateCode, translate, hz1]
                  rw [this] at h1; exact (OnePoint.coe_ne_infty _ h1.symm).elim
                | coe u =>
                  have h2 : u + (cx : ℂ) = (xF : ℂ) := OnePoint.coe_injective (by simpa [N42_1RecordOperations.translateCode, translate, hz1] using h1)
                  apply Subtype.ext; rw [hz1]; show pt u = pt ((xF - cx : ℝ) : ℂ)
                  congr 1; push_cast; linear_combination h2
            set yF := st_m.1.2.2.2.2.2.2
            have hyF'_in : yF - cx ∈ s.opp.ray := by
              rcases hyF_ray_m with h0 | hin <;> cases s <;> simp [Side.opp, Side.ray, Side.sign, h0] at hcx_ray hin ⊢ <;> linarith
            have hle_yF' : ∀ m' ∈ (st_m.1.2.1.atNewRoot k cx).atSide s.opp, |m'.1| ≤ |yF - cx| := by
              intro m' hm'
              by_cases hm0 : m'.1 = 0
              · rw [hm0, abs_zero]; exact abs_nonneg _
              · have hphys : cx + m'.1 ∈ st_m.1.2.1.marks :=
                  N7_3Pocket.connector_mark_physical (by
                    have : m'.1 ∈ (st_m.1.2.1.atNewRoot k cx).sites s.opp := ⟨m'.2, hm'⟩
                    cases s <;> [exact Or.inr this; exact Or.inl this]) hm0
                -- `m'.1 ∈ s.opp.ray`, so either `cx + m'.1 ∈ s.opp.ray` (then `cx + m'.1` is an `s.opp`-mark of `st_m.1.2.1`, hence `|cx + m'.1| ≤ |yF|`)
                -- or `cx + m'.1 ∈ {0} ∪ s.ray` (then `s.opp.sign * (cx + m'.1) ≤ 0 ≤ s.opp.sign * yF`)!
                have hm'_ray : m'.1 ∈ s.opp.ray := by
                  have ho' : (st_m.1.2.1.atNewRoot k cx).ordered := by
                    have hcm_s := hgm_succ.2.2.2.1 (m + 1) le_rfl
                    have hw' : ((upPass k s v h).cursor (m + 1)).w = st_m.1.2.1.atNewRoot k cx := by
                      rw [← hcm_s.2.1, hst_next]; simp [connectPS, hE]
                    exact hw' ▸ (hgm_succ.1 (m + 1) le_rfl).word_ok.1
                  obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.1 hm'
                  cases s; · exact lt_of_le_of_ne (ho'.2.1 ⟨idx, hidx⟩) (Ne.symm hm0)
                  · exact lt_of_le_of_ne (ho'.1 ⟨idx, hidx⟩) hm0
                have hle_s : s.opp.sign * (cx + m'.1) ≤ s.opp.sign * yF := by
                  by_cases hpos_cm : s.opp.sign * (cx + m'.1) ≤ 0
                  · have hy_nn : 0 ≤ s.opp.sign * yF := by rcases hyF_ray_m with h0 | h'; simp [h0]; exact le_of_lt h'
                    linarith
                  · push_neg at hpos_cm
                    have hmem_opp : ∃ b, (cx + m'.1, b) ∈ st_m.1.2.1.atSide s.opp := by
                      have ho_m := (hcm_m.2.1.symm ▸ hcg_m.word_ok).1
                      rcases hphys with ⟨b, hb⟩ | ⟨b, hb⟩
                      · cases s with
                        | left =>
                          obtain ⟨idx, hidx, heq⟩ := List.mem_iff_getElem.1 hb
                          have hle0 := ho_m.1 ⟨idx, hidx⟩
                          have : cx + m'.1 ≤ 0 := by simpa [Word.xL, List.get_eq_getElem, heq] using hle0
                          simp only [Side.opp, Side.sign, one_mul] at hpos_cm; linarith
                        | right => exact ⟨b, hb⟩
                      · cases s with
                        | left => exact ⟨b, hb⟩
                        | right =>
                          obtain ⟨idx, hidx, heq⟩ := List.mem_iff_getElem.1 hb
                          have hge0 := ho_m.2.1 ⟨idx, hidx⟩
                          have : 0 ≤ cx + m'.1 := by simpa [Word.xR, List.get_eq_getElem, heq] using hge0
                          simp only [Side.opp, Side.sign, neg_one_mul] at hpos_cm; linarith
                    obtain ⟨b, hb⟩ := hmem_opp
                    have hle := hle_yF_m _ hb
                    have hy_nn : 0 ≤ s.opp.sign * yF := by rcases hyF_ray_m with h0 | h'; simp [h0]; exact le_of_lt h'
                    cases s
                    · simp only [Side.opp, Side.sign, one_mul] at hpos_cm hy_nn ⊢
                      rw [abs_of_pos hpos_cm, abs_of_nonneg hy_nn] at hle; exact hle
                    · simp only [Side.opp, Side.sign, neg_one_mul] at hpos_cm hy_nn ⊢
                      rw [abs_of_neg (by linarith), abs_of_nonpos (by linarith)] at hle; linarith
                have habs : ∀ r : ℝ, 0 < s.opp.sign * r → |r| = s.opp.sign * r := fun r hr => by
                  cases s; · simp only [Side.opp, Side.sign, one_mul] at hr ⊢; exact abs_of_pos hr
                  · simp only [Side.opp, Side.sign, neg_one_mul] at hr ⊢; exact abs_of_neg (by linarith)
                rw [habs m'.1 hm'_ray, habs (yF - cx) hyF'_in]; linarith [mul_add s.opp.sign cx m'.1, mul_sub s.opp.sign yF cx]
            have htr_apply : ∀ x : ℝ, (connectPS k s st_m.1).1 ⟨realPt x, N4_5J.realPt_mem_closure _⟩ =
                st_m.1.1 ⟨realPt (x + cx), N4_5J.realPt_mem_closure _⟩ := fun x => by
              simp only [connectPS, hE, ↓reduceIte]
              rw [N42_1RecordOperations.compCode_eq (N42_1RecordOperations.translateCode_maps _)]
              congr 1; apply Subtype.ext; show pt ((x : ℂ) + (cx : ℂ)) = pt ((x + cx : ℝ) : ℂ); push_cast; rfl
            have hyF'_0 : (connectPS k s st_m.1).1 ⟨realPt (yF - cx), N4_5J.realPt_mem_closure _⟩ = pt 0 := by
              rw [htr_apply, sub_add_cancel]; exact hyF_0_m
            have hyF'_gt : ∀ x : ℝ, s.opp.sign * (x - (yF - cx)) > 0 →
                (connectPS k s st_m.1).1 ⟨realPt x, N4_5J.realPt_mem_closure _⟩ ∈ s.opp.physicalRay := fun x hx => by
              rw [htr_apply]; exact hyF_gt_m (x + cx) (by linarith [show x + cx - yF = x - (yF - cx) by ring])
            have hyF'_le : ∀ x : ℝ, 0 ≤ s.opp.sign * x → s.opp.sign * x ≤ s.opp.sign * (yF - cx) →
                (connectPS k s st_m.1).1 ⟨realPt x, N4_5J.realPt_mem_closure _⟩ ∉ s.opp.physicalRay := fun x hx1 hx2 => by
              rw [htr_apply]
              by_cases hpos_xc : 0 ≤ s.opp.sign * (x + cx)
              · exact hyF_le_m (x + cx) hpos_xc (by linarith [mul_add s.opp.sign x cx, mul_sub s.opp.sign yF cx])
              · -- `x + cx ∈ s.ray` with `|x + cx| ≤ |cx|` (on the traversed connector line `[0, cx]`!),
                -- so `st_m.1.1 (realPt (x + cx)) ∈ (cursor (m + 1)).past.trace`, disjoint from `s.opp.physicalRay`!
                push_neg at hpos_xc
                have hcx_neg : s.opp.sign * cx < 0 := by cases s <;> simp [Side.opp, Side.ray, Side.sign] at hcx_ray ⊢ <;> linarith
                have ht_mem : (x + cx) / cx ∈ unitInterval := by
                  have hcx_ne : cx ≠ 0 := fun h0 => by rw [h0] at hcx_ray; simp [Side.ray] at hcx_ray
                  have h1 : s.opp.sign * cx ≤ s.opp.sign * (x + cx) := by linarith [mul_add s.opp.sign x cx]
                  cases s
                  · have hcxn : cx < 0 := by have : 0 < (-1 : ℝ) * cx := hcx_ray; linarith
                    simp only [Side.opp, Side.sign, one_mul] at hpos_xc h1
                    exact ⟨div_nonneg_of_nonpos hpos_xc.le hcxn.le, (div_le_one_of_neg hcxn).2 h1⟩
                  · have hcxp : 0 < cx := by simpa [Side.ray, Side.sign] using hcx_ray
                    simp only [Side.opp, Side.sign, neg_one_mul] at hpos_xc h1
                    exact ⟨div_nonneg (by linarith) hcxp.le, (div_le_one hcxp).2 (by linarith)⟩
                have hmem_line : realPt (x + cx) ∈ (linePiece 0 cx).trace := by
                  rw [← N42_1RecordOperations.linePiece_eq cx, N4_1.trace_ofRaw]
                  have hcx_ne : cx ≠ 0 := fun h0 => by rw [h0] at hcx_ray; simp [Side.ray] at hcx_ray
                  refine ⟨⟨(x + cx) / cx, ht_mem⟩, ?_⟩
                  show realPt ((x + cx) / cx * cx) = realPt (x + cx)
                  rw [div_mul_cancel₀ _ hcx_ne]
                have hmem_past : st_m.1.1 ⟨realPt (x + cx), N4_5J.realPt_mem_closure _⟩ ∈
                    ((upPass k s v h).cursor (m + 1)).past.trace := by
                  have hp_eq : ((upPass k s v h).cursor (m + 1)).past =
                      ((upPass k s v h).cursor m).past.join ((linePiece 0 cx).map ((upPass k s v h).cursor m).chart) := by
                    show (((upPass k s v h).cursor m).step k s).past = _
                    simp [Cursor.step, hnd_c, hnr_c, Cursor.connect, hcm_m.2.1.symm ▸ hE, cx, connectX]
                  have hline_cl : (linePiece 0 cx).trace ⊆ closure half := by
                    rw [← N42_1RecordOperations.linePiece_eq cx, N4_1.trace_ofRaw]
                    rintro _ ⟨t, rfl⟩; exact N4_5J.realPt_mem_closure _
                  have hinc : ((upPass k s v h).cursor m).past.finish =
                      ((linePiece 0 cx).map ((upPass k s v h).cursor m).chart).start := by
                    obtain ⟨_, _, _, hcont_m, _⟩ := hcg_m.chart_spec hnd_c
                    rw [start_map_cl hcont_m hline_cl,
                        show (linePiece 0 cx).start = pt 0 from by
                          rw [← N42_1RecordOperations.linePiece_eq cx, N4_3Rep.start_ofRaw]
                          simp [N42_1RecordOperations.rawLine, realPt]]
                    simpa [hnd_c] using hcg_m.finish_eq
                  rw [hp_eq, N7_3Pocket.trace_join hinc]
                  right
                  obtain ⟨_, _, _, hcont_m, _⟩ := hcg_m.chart_spec hnd_c
                  rw [trace_map_cl hcont_m hline_cl, hF_m]
                  exact ⟨realPt (x + cx), hmem_line, rfl⟩
                exact Set.disjoint_left.1 (hgm_succ.1 (m + 1) le_rfl).piece.disj_opp hmem_past
            refine ⟨by rw [hst_next]; simp only [connectPS, hE, ↓reduceIte]; exact fun s' i j _ => hall_dist s' i j,
              by rw [hst_next]; simp only [connectPS, hE, ↓reduceIte]; exact hall_dist s.opp,
              by rw [hst_next]; exact huniq_s,
              by rw [hst_next]; simp only [connectPS, hE, ↓reduceIte]; exact Or.inr hyF'_in,
              by rw [hst_next]; simp only [connectPS, hE, ↓reduceIte]; exact hle_yF',
              by rw [hst_next]; simp only [connectPS, hE, ↓reduceIte]; exact hyF'_0,
              by rw [hst_next]; simp only [connectPS, hE, ↓reduceIte]; exact hyF'_gt,
              by rw [hst_next]; simp only [connectPS, hE, ↓reduceIte]; exact hyF'_le⟩
  refine ⟨fun m => ?_, ?_⟩
  · filter_upwards [hgm m, hInv_ae m] with h hh hinv
    exact ⟨hgood_of_inv m h hh.1 (hh.2.2.2.1 m le_rfl) hh.2.2.2.2 hinv,
      fun hdn => (hinv.2 hdn).2.2⟩
  · filter_upwards [hgm (u.steps.length + 1), hgood_up] with h hh hgu
    have hdone : ((upPass k s v h).cursor (u.steps.length + 1)).done = true := by
      by_contra hnot
      have hfalse : ((upPass k s v h).cursor (u.steps.length + 1)).done = false := Bool.eq_false_iff.2 hnot
      have hle := hh.2.1 hfalse
      omega
    have hcm := hh.2.2.2.1 (u.steps.length + 1) le_rfl
    have hlen_le : (upPass k s v h).length ≤ u.steps.length + 1 := Nat.sInf_le hdone
    have hpast_eq : ((upPass k s v h).cursor (u.steps.length + 1)).past = (upPass k s v h).arc := by
      have hconst : ∀ d, (upPass k s v h).cursor ((upPass k s v h).length + d) = (upPass k s v h).cursor (upPass k s v h).length := fun d => by
        induction d with
        | zero => rfl
        | succ d ihd =>
          show ((upPass k s v h).cursor ((upPass k s v h).length + d)).step k s = _
          rw [ihd]; simp [Cursor.step, Nat.sInf_mem hgu.1]
      have := hconst (u.steps.length + 1 - (upPass k s v h).length)
      rw [Nat.add_sub_of_le hlen_le] at this
      exact congrArg Cursor.past this
    exact ⟨hcm.2.2.1.trans hdone, hcm.2.2.2.1.trans hpast_eq⟩

theorem ae_goodState_passKerPS {k : ℝ} (hk : ordinary k) (h73 : N7_3Stmt k) (s : Side)
    {u v : Wall} (hv : v.valid) (hb : v.bottom = u.bottom) (hs : v.steps.map Prod.snd = u.steps.map Prod.snd)
    (m : ℕ) :
    ∀ᵐ x ∂passKerPS k s u m (encodePS k u (initPS k s v)), GoodState k s u x := by
  rw [← passKerPS_eq_upPass hk h73 s hv hb hs m]
  have hm_m : Measurable fun h : HField => encodePS k u ((stepCodePS k s)^[m] (initPS k s v, h)).1 :=
    (measurable_encodePS k u).comp (measurable_fst.comp
      ((measurable_stepCodePS k s).iterate m |>.comp (measurable_const.prodMk measurable_id)))
  exact ae_map_of_ae hm_m.aemeasurable (((ae_upPass_good_and_canon hk h73 s hv hb hs).1 m).mono fun _ h => h.1)

theorem ae_goodDone_passKerPS {k : ℝ} (hk : ordinary k) (h73 : N7_3Stmt k) (s : Side)
    {u v : Wall} (hv : v.valid) (hb : v.bottom = u.bottom) (hs : v.steps.map Prod.snd = u.steps.map Prod.snd) :
    ∀ᵐ x ∂passKerPS k s u (u.steps.length + 1) (encodePS k u (initPS k s v)),
      GoodState k s u x ∧ (decodePS x).2.2.1 = true := by
  rw [← passKerPS_eq_upPass hk h73 s hv hb hs (u.steps.length + 1)]
  have hm_m : Measurable fun h : HField => encodePS k u ((stepCodePS k s)^[u.steps.length + 1] (initPS k s v, h)).1 :=
    (measurable_encodePS k u).comp (measurable_fst.comp
      ((measurable_stepCodePS k s).iterate (u.steps.length + 1) |>.comp (measurable_const.prodMk measurable_id)))
  have hinv := ae_upPass_good_and_canon hk h73 s hv hb hs
  refine ae_map_of_ae hm_m.aemeasurable ?_
  filter_upwards [hinv.1 (u.steps.length + 1), hinv.2, ae_upPass_geom_match hk h73 s hv hb hs (u.steps.length + 1)] with h h1 h2 hgm
  exact ⟨h1.1, by rw [decodePS_encodePS hgm.2.2.2.2]; exact h2.1⟩

theorem bind_integral_stepKerPS {k : ℝ} (hk : ordinary k) (h73 : N7_3Stmt k) (s : Side) (u : Wall)
    {v : ℕ → Wall} (hm : WallMoving u v) (m : ℕ)
    (f : PS_u k u → ℝ)
    (hf : ∀ y, ∀ ε > 0, ∃ δ > 0, ∀ y', dist y y' < δ → |f y - f y'| < ε)
    (hfb : ∃ C, ∀ y, |f y| ≤ C) :
    AEMeasurable (fun x => ∫ y, f y ∂stepKerPS k s u x) (passKerPS k s u m (encodePS k u (initPS k s u))) ∧
    (∀ n, AEMeasurable (fun x => ∫ y, f y ∂stepKerPS k s u x) (passKerPS k s u m (encodePS k u (initPS k s (v n))))) ∧
    (∀ n, ∫ y, f y ∂(passKerPS k s u m (encodePS k u (initPS k s (v n)))).bind (stepKerPS k s u) =
      ∫ x, (∫ y, f y ∂stepKerPS k s u x) ∂passKerPS k s u m (encodePS k u (initPS k s (v n)))) ∧
    ∫ y, f y ∂(passKerPS k s u m (encodePS k u (initPS k s u))).bind (stepKerPS k s u) =
      ∫ x, (∫ y, f y ∂stepKerPS k s u x) ∂passKerPS k s u m (encodePS k u (initPS k s u)) := by
  have hf_cont : Continuous f := Metric.continuous_iff.2 fun y ε hε => by
    obtain ⟨δ, hδ, h⟩ := hf y ε hε
    exact ⟨δ, hδ, fun y' hy' => by
      rw [Real.dist_eq, abs_sub_comm]
      exact h y' (by rw [← CurveBorel.dist_eq_fd, dist_comm]; exact hy')⟩
  obtain ⟨C, hC⟩ := hfb
  have hint_m : Measurable fun x : PS_u k u => ∫ y, f y ∂stepKerPS k s u x :=
    ((hf_cont.stronglyMeasurable.comp_measurable measurable_snd).integral_kernel_prod_right'
      (κ := ⟨stepKerPS k s u, measurable_stepKerPS hk s u⟩)).measurable
  have hbind : ∀ {w : Wall} (hw : w.valid) (hb : w.bottom = u.bottom) (hs : w.steps.map Prod.snd = u.steps.map Prod.snd),
      ∫ y, f y ∂(passKerPS k s u m (encodePS k u (initPS k s w))).bind (stepKerPS k s u) =
      ∫ x, (∫ y, f y ∂stepKerPS k s u x) ∂passKerPS k s u m (encodePS k u (initPS k s w)) := fun {w} hw hb hs => by
    haveI : IsProbabilityMeasure (passKerPS k s u m (encodePS k u (initPS k s w))) :=
      isProbabilityMeasure_passKerPS hk h73 s hw hb hs m
    have hC0 : 0 ≤ C := le_trans (abs_nonneg _) (hC (encodePS k u (initPS k s w)))
    have hKprob : ∀ᵐ x ∂passKerPS k s u m (encodePS k u (initPS k s w)), IsProbabilityMeasure (stepKerPS k s u x) :=
      (ae_goodState_passKerPS hk h73 s hw hb hs m).mono fun _ hx => isProbabilityMeasure_stepKerPS hk s u hx
    exact integral_bind_of_bounded (measurable_stepKerPS hk s u) hKprob hf_cont.measurable hC0 hC
  exact ⟨hint_m.aemeasurable, fun _ => hint_m.aemeasurable,
    fun n => hbind (hm.2.1 n).1 (hm.2.1 n).2.1 (hm.2.1 n).2.2, hbind hm.1 rfl rfl⟩

/-! ### 6. Upward-arc law, exact positive-dilation invariance `upArcLaw_scale`, and downward shield disintegration -/

theorem upArcLaw_eq_map_passKerPS {k : ℝ} (hk : ordinary k) (h73 : N7_3Stmt k) (s : Side)
    {u v : Wall} (hv : v.valid) (hb : v.bottom = u.bottom) (hs : v.steps.map Prod.snd = u.steps.map Prod.snd) :
    upArcLaw k s v = (passKerPS k s u (u.steps.length + 1) (encodePS k u (initPS k s v))).map
      (fun x => (decodePS x).2.2.2.1) := by
  have hproj_m : Measurable fun x : PS_u k u => (decodePS x).2.2.2.1 :=
    (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))).comp (measurable_decodePS k u)
  have hst_m : Measurable fun h : HField => encodePS k u ((stepCodePS k s)^[u.steps.length + 1] (initPS k s v, h)).1 :=
    (measurable_encodePS k u).comp (measurable_fst.comp
      ((measurable_stepCodePS k s).iterate (u.steps.length + 1) |>.comp (measurable_const.prodMk measurable_id)))
  rw [← passKerPS_eq_upPass hk h73 s hv hb hs (u.steps.length + 1), Measure.map_map hproj_m hst_m]
  refine Measure.map_congr ?_
  filter_upwards [(ae_upPass_good_and_canon hk h73 s hv hb hs).2,
    ae_upPass_geom_match hk h73 s hv hb hs (u.steps.length + 1)] with h h2 hgm
  show (upPass k s v h).arc = (decodePS (encodePS k u ((stepCodePS k s)^[u.steps.length + 1] (initPS k s v, h)).1)).2.2.2.1
  rw [decodePS_encodePS hgm.2.2.2.2]; exact h2.2.symm

theorem upArcLawCode_eq_upArcLaw {k : ℝ} (hk : ordinary k) (h73 : N7_3Stmt k) (s : Side)
    {v : Wall} (hv : v.valid) : upArcLawCode k s v = upArcLaw k s v := by
  unfold upArcLawCode upArcLaw
  refine Measure.map_congr ?_
  filter_upwards [(ae_upPass_good_and_canon hk h73 s hv rfl rfl).2] with _ h2
  exact h2.2

theorem downShieldKer_eq_upArcLaw {k : ℝ} (hk : ordinary k) (h73 : N7_3Stmt k) (s : Side)
    {p : C(N42_1ChartRead.K, Sph) × Wall} (hp : p.2.valid) :
    downShieldKer k s p = (upArcLaw k s.opp p.2.flip).map fun γ =>
      (N42_1RecordOperations.mapCurve (N42_1RecordOperations.compCode (p.1, exCodePS)) γ).rev := by
  unfold downShieldKer; rw [upArcLawCode_eq_upArcLaw hk h73 s.opp (N7_2Algebra.Wall.valid_flip hp)]

theorem isProbabilityMeasure_upArcLaw {k : ℝ} (hk : ordinary k) (h73 : N7_3Stmt k) (s : Side)
    {v : Wall} (hv : v.valid) : IsProbabilityMeasure (upArcLaw k s v) := by
  rw [upArcLaw_eq_map_passKerPS hk h73 s hv rfl rfl]
  haveI := isProbabilityMeasure_passKerPS hk h73 s hv rfl rfl (v.steps.length + 1)
  exact (Measure.isProbabilityMeasure_map_iff
    ((measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))).comp (measurable_decodePS k v)).aemeasurable).2 inferInstance

theorem ae_trace_closure_upArcLaw {k : ℝ} (hk : ordinary k) (h73 : N7_3Stmt k) (s : Side)
    {v : Wall} (hv : v.valid) : ∀ᵐ γ ∂upArcLaw k s v, γ.trace ⊆ closure half := by
  rw [upArcLaw_eq_map_passKerPS hk h73 s hv rfl rfl]
  have hproj_m : Measurable fun x : PS_u k v => (decodePS x).2.2.2.1 :=
    (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))).comp (measurable_decodePS k v)
  exact ae_map_of_ae hproj_m.aemeasurable ((ae_goodState_passKerPS hk h73 s hv rfl rfl (v.steps.length + 1)).mono fun x hx => hx.2.2.1)

/-- Helper: positive dilation leaves `alongRay s` invariant as a parametrized `Curve` (via the
order-isomorphism `t ↦ c * t / (1 - t + c * t)` of `[0, 1]`). -/
theorem alongRay_map_dilation (s : Side) {c : ℝ} (hc : 0 < c) :
    (alongRay s).map (dilation c) = alongRay s := by
  have hG_mem : ∀ u : unitInterval, c * (u : ℝ) / (1 - (u : ℝ) + c * (u : ℝ)) ∈ unitInterval := fun u => by
    have hden : 0 < 1 - (u : ℝ) + c * (u : ℝ) := by
      rcases eq_or_lt_of_le u.2.1 with h0 | hpos
      · rw [← h0]; norm_num
      · linarith [u.2.2, mul_pos hc hpos]
    refine ⟨div_nonneg (mul_nonneg hc.le u.2.1) hden.le, (div_le_one hden).2 ?_⟩
    linarith [u.2.2]
  have hG_inv_mem : ∀ u : unitInterval, c⁻¹ * (u : ℝ) / (1 - (u : ℝ) + c⁻¹ * (u : ℝ)) ∈ unitInterval := fun u => by
    have hci : 0 < c⁻¹ := inv_pos.2 hc
    have hden : 0 < 1 - (u : ℝ) + c⁻¹ * (u : ℝ) := by
      rcases eq_or_lt_of_le u.2.1 with h0 | hpos
      · rw [← h0]; norm_num
      · linarith [u.2.2, mul_pos hci hpos]
    refine ⟨div_nonneg (mul_nonneg hci.le u.2.1) hden.le, (div_le_one hden).2 ?_⟩
    linarith [u.2.2]
  let G : unitInterval ≃o unitInterval :=
    { toFun := fun u => ⟨c * (u : ℝ) / (1 - (u : ℝ) + c * (u : ℝ)), hG_mem u⟩
      invFun := fun u => ⟨c⁻¹ * (u : ℝ) / (1 - (u : ℝ) + c⁻¹ * (u : ℝ)), hG_inv_mem u⟩
      left_inv := fun u => Subtype.ext <| by
        have hden : 1 - (u : ℝ) + c * (u : ℝ) ≠ 0 := by
          rcases eq_or_lt_of_le u.2.1 with h0 | hpos
          · rw [← h0]; norm_num
          · linarith [u.2.2, mul_pos hc hpos]
        field_simp [hc.ne', hden]; ring
      right_inv := fun u => Subtype.ext <| by
        have hci : 0 < c⁻¹ := inv_pos.2 hc
        have hden : 1 - (u : ℝ) + c⁻¹ * (u : ℝ) ≠ 0 := by
          rcases eq_or_lt_of_le u.2.1 with h0 | hpos
          · rw [← h0]; norm_num
          · linarith [u.2.2, mul_pos hci hpos]
        field_simp [hc.ne', hden]; ring
      map_rel_iff' := fun {u v} => by
        have hdu : 0 < 1 - (u : ℝ) + c * (u : ℝ) := by
          rcases eq_or_lt_of_le u.2.1 with h0 | hpos; · rw [← h0]; norm_num
          · linarith [u.2.2, mul_pos hc hpos]
        have hdv : 0 < 1 - (v : ℝ) + c * (v : ℝ) := by
          rcases eq_or_lt_of_le v.2.1 with h0 | hpos; · rw [← h0]; norm_num
          · linarith [v.2.2, mul_pos hc hpos]
        show c * (u : ℝ) / (1 - (u : ℝ) + c * (u : ℝ)) ≤ c * (v : ℝ) / (1 - (v : ℝ) + c * (v : ℝ)) ↔ (u : ℝ) ≤ (v : ℝ)
        rw [div_le_div_iff₀ hdu hdv]
        constructor <;> intro h <;> nlinarith }
  -- `((alongRay s).map (dilation c)).fd (alongRay s) = 0` via order-iso `G` on `rawAlongRay s`!
  refine IGBlueprint.Lib.eq_of_fd_eq_zero (le_antisymm ?_ (IGBlueprint.Lib.fd_nonneg _ _))
  rw [alongRay_eq_ofRaw,
      N17_2Chart.map_ofRaw (K := univ) isCompact_univ (fun _ => trivial) (N17_2Rev.continuous_dilation hc).continuousOn,
      CurveBorel.fd_ofRaw]
  refine (CurveBorel.matchCost_le_mc _ _ G).trans (CurveBorel.mc_le _ _ G (r := 0) fun u => ?_)
  have hmatch : dilation c (rawAlongRay s u) = rawAlongRay s (G u) := by
    dsimp only [rawAlongRay, ContinuousMap.coe_mk]
    by_cases hu1 : (u : ℝ) < 1
    · have hGu1 : (G u : ℝ) < 1 := by
        show c * (u : ℝ) / (1 - (u : ℝ) + c * (u : ℝ)) < 1
        have hden : 0 < 1 - (u : ℝ) + c * (u : ℝ) := by
          rcases eq_or_lt_of_le u.2.1 with h0 | hpos; · rw [← h0]; norm_num
          · linarith [u.2.2, mul_pos hc hpos]
        rw [div_lt_one hden]; linarith
      simp only [hu1, hGu1, ↓reduceIte]
      show pt ((c : ℂ) * ((s.sign * (u : ℝ) / (1 - (u : ℝ)) : ℝ) : ℂ)) =
          pt ((s.sign * (G u : ℝ) / (1 - (G u : ℝ)) : ℝ) : ℂ)
      congr 1; rw [← Complex.ofReal_mul]; congr 1
      show c * (s.sign * (u : ℝ) / (1 - (u : ℝ))) =
        s.sign * (c * (u : ℝ) / (1 - (u : ℝ) + c * (u : ℝ))) / (1 - c * (u : ℝ) / (1 - (u : ℝ) + c * (u : ℝ)))
      have hden : 1 - (u : ℝ) + c * (u : ℝ) ≠ 0 := by
        rcases eq_or_lt_of_le u.2.1 with h0 | hpos; · rw [← h0]; norm_num
        · linarith [u.2.2, mul_pos hc hpos]
      have h1mu : 1 - (u : ℝ) ≠ 0 := sub_ne_zero.2 hu1.ne'
      field_simp [hden, h1mu]; ring
    · have hu_eq : (u : ℝ) = 1 := le_antisymm u.2.2 (not_lt.1 hu1)
      have hGu_eq : (G u : ℝ) = 1 := by
        show c * (u : ℝ) / (1 - (u : ℝ) + c * (u : ℝ)) = 1
        rw [hu_eq]; simp [div_self hc.ne']
      simp [hu_eq, hGu_eq, dilation]
  show sdist (dilation c (rawAlongRay s u)) (rawAlongRay s (G u)) ≤ 0
  rw [hmatch, IGBlueprint.Lib.sdist_self]

/-- Helper: continuous mapping commutes with `Curve.join` (`(a.join b).map f = (a.map f).join (b.map f)`). -/
theorem curve_map_join {a b : Curve} {f : Sph → Sph} (hf : ContinuousOn f (closure half))
    (ha : a.trace ⊆ closure half) (hb : b.trace ⊆ closure half) (hinc : a.finish = b.start) :
    (a.join b).map f = (a.map f).join (b.map f) := by
  have hj_cl : (a.join b).trace ⊆ closure half := by
    rw [N7_3Pocket.trace_join hinc]; exact Set.union_subset ha hb
  have hrep_m : a.rep 1 = b.rep 0 := by
    rw [← N1_2.run_eq_rep a 1, ← N1_2.run_eq_rep b 0]; exact hinc
  have hpa : a.map f = Curve.ofRaw (N17_2Chart.comp f a.rep hf fun u => ha (N17_2Chart.rep_mem_trace a u)) :=
    N17_2Chart.map_eq isClosed_closure.isCompact ha hf
  have hpb : b.map f = Curve.ofRaw (N17_2Chart.comp f b.rep hf fun u => hb (N17_2Chart.rep_mem_trace b u)) :=
    N17_2Chart.map_eq isClosed_closure.isCompact hb hf
  have hconc_mem : ∀ u : unitInterval, N1_1J.conc (a.rep, b.rep) u ∈ closure half := fun u => by
    have : N1_1J.conc (a.rep, b.rep) u ∈ (a.join b).trace := by
      rw [← N1_1J.joinC_eq_join hinc]; unfold N1_1J.joinC; rw [N4_1.trace_ofRaw]; exact ⟨u, rfl⟩
    exact hj_cl this
  have hcomp_eq : N17_2Chart.comp f (N1_1J.conc (a.rep, b.rep)) hf hconc_mem =
      N1_1J.conc (N17_2Chart.comp f a.rep hf fun u => ha (N17_2Chart.rep_mem_trace a u),
                  N17_2Chart.comp f b.rep hf fun u => hb (N17_2Chart.rep_mem_trace b u)) := by
    ext u
    have hcomp_m : (N17_2Chart.comp f a.rep hf fun u => ha (N17_2Chart.rep_mem_trace a u)) 1 =
        (N17_2Chart.comp f b.rep hf fun u => hb (N17_2Chart.rep_mem_trace b u)) 0 := congrArg f hrep_m
    simp only [N17_2Chart.comp, N1_1J.conc, dif_pos hrep_m, dif_pos hcomp_m, ContinuousMap.coe_mk, N1_1J.concF]
    split_ifs <;> rfl
  rw [← N1_1J.joinC_eq_join hinc]; unfold N1_1J.joinC
  rw [N17_2Chart.map_ofRaw isClosed_closure.isCompact hconc_mem hf, hcomp_eq,
      conc_ofRaw_eq_join (congrArg f hrep_m), ← hpa, ← hpb]

/-- Helper: positive scaling commutes with `connectX` (`connectX s (wdil c w) = c * connectX s w`). -/
theorem connectX_wdil {s : Side} {w : Word} {c : ℝ} (hc : 0 < c) :
    connectX s (N61_1.wdil c w) = c * connectX s w := by
  have hsites : (N61_1.wdil c w).sites s ∩ s.ray = (c * ·) '' (w.sites s ∩ s.ray) := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_image, Word.sites, N61_1.atSide_wdil, List.mem_map]
    constructor
    · rintro ⟨⟨b, ⟨p, hp, hpeq⟩⟩, hxr⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpeq
      refine ⟨p.1, ⟨⟨p.2, hp⟩, ?_⟩, rfl⟩
      cases s <;> simp [Side.ray] at hxr ⊢ <;> nlinarith
    · rintro ⟨y, ⟨⟨b, hy⟩, hyr⟩, rfl⟩
      refine ⟨⟨b, ⟨(y, b), hy, rfl⟩⟩, ?_⟩
      cases s <;> simp [Side.ray] at hyr ⊢ <;> nlinarith
  have habs : abs '' ((N61_1.wdil c w).sites s ∩ s.ray) = (c * ·) '' (abs '' (w.sites s ∩ s.ray)) := by
    rw [hsites, ← Set.image_comp, ← Set.image_comp]
    refine Set.image_congr fun y _ => by simp [Function.comp_def, abs_mul, abs_of_pos hc]
  unfold connectX; rw [habs, Real.sInf_smul_of_nonneg hc.le]; ring

/-- Helper: positive scaling commutes with `Word.atNewRoot` (`(wdil c w).atNewRoot k (c * x) = wdil c (w.atNewRoot k x)`). -/
theorem atNewRoot_wdil {k x c : ℝ} (hc : 0 < c) (w : Word) :
    (N61_1.wdil c w).atNewRoot k (c * x) = N61_1.wdil c (w.atNewRoot k x) := by
  have hht : ∀ y : ℝ, (N61_1.wdil c w).heights k (c * y) = w.heights k y := fun y => by
    unfold Word.heights InteractingSLE.forceBoundaryData
    have hcum : ∀ s' : Side, (N61_1.wdil c w).cum s' |c * y| = w.cum s' |y| := fun s' => by
      rw [abs_mul, abs_of_pos hc]; exact N61_1.cum_wdil c w s' |y|
    by_cases hy : y < 0
    · have hcy : c * y < 0 := mul_neg_of_pos_of_neg hc hy
      simp [hy, hcy, hcum]
    · have hcy : ¬ c * y < 0 := not_lt.2 (mul_nonneg hc.le (not_lt.1 hy))
      simp [hy, hcy, hcum]
  -- Clean exact scaling of `leftLim` and `rightLim` using `OrderIso.mulLeft₀` (works for ANY `w : Word`, ordered or not!):
  have hmap_lt : ∀ y : ℝ, Filter.map (c * ·) (𝓝[<] y) = 𝓝[<] (c * y) := fun y => by
    let e := OrderIso.mulLeft₀ c hc
    simpa [e] using e.toHomeomorph.map_nhdsWithin_eq (Set.Iio y) y |>.trans (by
      congr 1; ext z; simp only [Set.mem_image, Set.mem_Iio, e, OrderIso.mulLeft₀_apply]
      constructor
      · rintro ⟨u, hu, rfl⟩; exact mul_lt_mul_of_pos_left hu hc
      · intro hz; exact ⟨c⁻¹ * z, by rw [← mul_lt_mul_left hc, mul_inv_cancel_left₀ hc.ne']; exact hz, mul_inv_cancel_left₀ hc.ne' z⟩)
  have hmap_gt : ∀ y : ℝ, Filter.map (c * ·) (𝓝[>] y) = 𝓝[>] (c * y) := fun y => by
    let e := OrderIso.mulLeft₀ c hc
    simpa [e] using e.toHomeomorph.map_nhdsWithin_eq (Set.Ioi y) y |>.trans (by
      congr 1; ext z; simp only [Set.mem_image, Set.mem_Ioi, e, OrderIso.mulLeft₀_apply]
      constructor
      · rintro ⟨u, hu, rfl⟩; exact mul_lt_mul_of_pos_left hu hc
      · intro hz; exact ⟨c⁻¹ * z, by rw [← mul_lt_mul_left hc, mul_inv_cancel_left₀ hc.ne']; exact hz, mul_inv_cancel_left₀ hc.ne' z⟩)
  have hleft_sc : ∀ y : ℝ, InteractingSLE.PiecewiseConstantBoundaryData.leftLim ((N61_1.wdil c w).heights k) (c * y) =
      InteractingSLE.PiecewiseConstantBoundaryData.leftLim (w.heights k) y := fun y => by
    unfold InteractingSLE.PiecewiseConstantBoundaryData.leftLim
    rw [← hmap_lt y, limUnder_map]
    exact congrArg (limUnder (𝓝[<] y)) (funext hht)
  have hright_sc : ∀ y : ℝ, InteractingSLE.PiecewiseConstantBoundaryData.rightLim ((N61_1.wdil c w).heights k) (c * y) =
      InteractingSLE.PiecewiseConstantBoundaryData.rightLim (w.heights k) y := fun y => by
    unfold InteractingSLE.PiecewiseConstantBoundaryData.rightLim
    rw [← hmap_gt y, limUnder_map]
    exact congrArg (limUnder (𝓝[>] y)) (funext hht)
  have hbreaks_sc : (N61_1.wdil c w).breaks = w.breaks.image (c * ·) := by
    ext z; simp only [Word.breaks, N61_1.wdil, Finset.mem_image, Finset.mem_insert, List.mem_toFinset,
      List.mem_map, List.mem_append]
    constructor
    · rintro (rfl | ⟨p, (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩), rfl⟩)
      · exact ⟨0, Or.inl rfl, mul_zero c⟩
      · exact ⟨q.1, Or.inr ⟨q, Or.inl hq, rfl⟩, rfl⟩
      · exact ⟨q.1, Or.inr ⟨q, Or.inr hq, rfl⟩, rfl⟩
    · rintro ⟨u, rfl | ⟨q, hq | hq, rfl⟩, rfl⟩
      · left; exact (mul_zero c).symm
      · right; exact ⟨(c * q.1, q.2), Or.inl ⟨q, hq, rfl⟩, rfl⟩
      · right; exact ⟨(c * q.1, q.2), Or.inr ⟨q, hq, rfl⟩, rfl⟩
  have hjump_sc : InteractingSLE.PiecewiseConstantBoundaryData.jumpSet ((N61_1.wdil c w).heights k) (N61_1.wdil c w).breaks =
      (InteractingSLE.PiecewiseConstantBoundaryData.jumpSet (w.heights k) w.breaks).image (c * ·) := by
    ext z; simp only [InteractingSLE.PiecewiseConstantBoundaryData.jumpSet, hbreaks_sc, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨u, hu, rfl⟩, hne⟩; exact ⟨u, ⟨hu, by rwa [hleft_sc, hright_sc] at hne⟩, rfl⟩
    · rintro ⟨u, ⟨hu, hne⟩, rfl⟩; exact ⟨⟨u, hu, rfl⟩, by rwa [hleft_sc, hright_sc]⟩
  have hfiltL : (InteractingSLE.PiecewiseConstantBoundaryData.jumpSet ((N61_1.wdil c w).heights k) (N61_1.wdil c w).breaks).filter (· < c * x) =
      ((InteractingSLE.PiecewiseConstantBoundaryData.jumpSet (w.heights k) w.breaks).filter (· < x)).image (c * ·) := by
    rw [hjump_sc]; ext z; simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨u, hu, rfl⟩, hlt⟩; exact ⟨u, ⟨hu, (mul_lt_mul_left hc).1 hlt⟩, rfl⟩
    · rintro ⟨u, ⟨hu, hlt⟩, rfl⟩; exact ⟨⟨u, hu, rfl⟩, (mul_lt_mul_left hc).2 hlt⟩
  have hfiltR : (InteractingSLE.PiecewiseConstantBoundaryData.jumpSet ((N61_1.wdil c w).heights k) (N61_1.wdil c w).breaks).filter (c * x < ·) =
      ((InteractingSLE.PiecewiseConstantBoundaryData.jumpSet (w.heights k) w.breaks).filter (x < ·)).image (c * ·) := by
    rw [hjump_sc]; ext z; simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨u, hu, rfl⟩, hlt⟩; exact ⟨u, ⟨hu, (mul_lt_mul_left hc).1 hlt⟩, rfl⟩
    · rintro ⟨u, ⟨hu, hlt⟩, rfl⟩; exact ⟨⟨u, hu, rfl⟩, (mul_lt_mul_left hc).2 hlt⟩
  have hord_img : ∀ (S : Finset ℝ),
      let hcard : (S.image (c * ·)).card = S.card := Finset.card_image_of_injective S (mul_right_injective₀ hc.ne')
      ∀ i : Fin (S.image (c * ·)).card,
        (S.image (c * ·)).orderEmbOfFin rfl i = c * S.orderEmbOfFin rfl (Fin.cast hcard i) := fun S hcard i => by
    have hsm : StrictMono (fun j : Fin (S.image (c * ·)).card => c * S.orderEmbOfFin rfl (Fin.cast hcard j)) :=
      fun a b hab => mul_lt_mul_of_pos_left ((S.orderEmbOfFin rfl).strictMono hab) hc
    have hmem : ∀ j : Fin (S.image (c * ·)).card,
        c * S.orderEmbOfFin rfl (Fin.cast hcard j) ∈ S.image (c * ·) := fun j =>
      Finset.mem_image_of_mem _ (Finset.orderEmbOfFin_mem S rfl _)
    exact (congrFun (Finset.orderEmbOfFin_unique rfl hmem hsm) i).symm
  have hcardL : ((InteractingSLE.PiecewiseConstantBoundaryData.jumpSet ((N61_1.wdil c w).heights k) (N61_1.wdil c w).breaks).filter (· < c * x)).card =
      ((InteractingSLE.PiecewiseConstantBoundaryData.jumpSet (w.heights k) w.breaks).filter (· < x)).card := by
    rw [hfiltL]; exact Finset.card_image_of_injective _ (mul_right_injective₀ hc.ne')
  have hcardR : ((InteractingSLE.PiecewiseConstantBoundaryData.jumpSet ((N61_1.wdil c w).heights k) (N61_1.wdil c w).breaks).filter (c * x < ·)).card =
      ((InteractingSLE.PiecewiseConstantBoundaryData.jumpSet (w.heights k) w.breaks).filter (x < ·)).card := by
    rw [hfiltR]; exact Finset.card_image_of_injective _ (mul_right_injective₀ hc.ne')
  have hNL : InteractingSLE.flowLineNL ((N61_1.wdil c w).heights k) (N61_1.wdil c w).breaks (c * x) =
      InteractingSLE.flowLineNL (w.heights k) w.breaks x := by
    unfold InteractingSLE.flowLineNL; omega
  have hNR : InteractingSLE.flowLineNR ((N61_1.wdil c w).heights k) (N61_1.wdil c w).breaks (c * x) =
      InteractingSLE.flowLineNR (w.heights k) w.breaks x := by
    unfold InteractingSLE.flowLineNR; omega
  unfold Word.atNewRoot Steps.word N61_1.wdil
  congr 1
  · refine List.ext_getElem (by simp [hNL]) fun i hi1 hi2 => ?_
    simp only [List.getElem_ofFn, List.getElem_map]
    have hi : i < InteractingSLE.flowLineNL (w.heights k) w.breaks x := by simpa using hi2
    cases i with
    | zero =>
      simp only [InteractingSLE.flowLineXL, InteractingSLE.flowLineRhoL, Fin.cons_zero, mul_zero, hleft_sc]
    | succ j =>
      have hj1 : j < ((InteractingSLE.PiecewiseConstantBoundaryData.jumpSet ((N61_1.wdil c w).heights k) (N61_1.wdil c w).breaks).filter (· < c * x)).card := by
        unfold InteractingSLE.flowLineNL at hi1; simpa using hi1
      have hj2 : j < ((InteractingSLE.PiecewiseConstantBoundaryData.jumpSet (w.heights k) w.breaks).filter (· < x)).card := by
        omega
      have hemb : ((InteractingSLE.PiecewiseConstantBoundaryData.jumpSet ((N61_1.wdil c w).heights k) (N61_1.wdil c w).breaks).filter (· < c * x)).orderEmbOfFin rfl
          (Fin.rev ⟨j, hj1⟩) =
          c * ((InteractingSLE.PiecewiseConstantBoundaryData.jumpSet (w.heights k) w.breaks).filter (· < x)).orderEmbOfFin rfl
          (Fin.rev ⟨j, hj2⟩) := by
        have h1 := hord_img ((InteractingSLE.PiecewiseConstantBoundaryData.jumpSet (w.heights k) w.breaks).filter (· < x))
          (Fin.rev ⟨j, hfiltL ▸ hj1⟩)
        have hcast_rev : Fin.cast (Finset.card_image_of_injective _ (mul_right_injective₀ hc.ne')) (Fin.rev ⟨j, hfiltL ▸ hj1⟩) = Fin.rev ⟨j, hj2⟩ :=
          Fin.ext (by simp [Fin.rev]; omega)
        rw [hcast_rev] at h1
        simpa [hfiltL] using h1
      simp only [InteractingSLE.flowLineXL, InteractingSLE.flowLineRhoL, Fin.cons_succ]
      rw [hemb, hleft_sc, hright_sc]
      exact Prod.ext (by ring) rfl
  · refine List.ext_getElem (by simp [hNR]) fun i hi1 hi2 => ?_
    simp only [List.getElem_ofFn, List.getElem_map]
    cases i with
    | zero =>
      simp only [InteractingSLE.flowLineXR, InteractingSLE.flowLineRhoR, Fin.cons_zero, mul_zero, hright_sc]
    | succ j =>
      have hj1 : j < ((InteractingSLE.PiecewiseConstantBoundaryData.jumpSet ((N61_1.wdil c w).heights k) (N61_1.wdil c w).breaks).filter (c * x < ·)).card := by
        unfold InteractingSLE.flowLineNR at hi1; simpa using hi1
      have hj2 : j < ((InteractingSLE.PiecewiseConstantBoundaryData.jumpSet (w.heights k) w.breaks).filter (x < ·)).card := by
        omega
      have hemb : ((InteractingSLE.PiecewiseConstantBoundaryData.jumpSet ((N61_1.wdil c w).heights k) (N61_1.wdil c w).breaks).filter (c * x < ·)).orderEmbOfFin rfl
          ⟨j, hj1⟩ =
          c * ((InteractingSLE.PiecewiseConstantBoundaryData.jumpSet (w.heights k) w.breaks).filter (x < ·)).orderEmbOfFin rfl
          ⟨j, hj2⟩ := by
        have h1 := hord_img ((InteractingSLE.PiecewiseConstantBoundaryData.jumpSet (w.heights k) w.breaks).filter (x < ·))
          ⟨j, hfiltR ▸ hj1⟩
        simpa [hfiltR] using h1
      simp only [InteractingSLE.flowLineXR, InteractingSLE.flowLineRhoR, Fin.cons_succ]
      rw [hemb, hleft_sc, hright_sc]
      exact Prod.ext (by ring) rfl

/-- **Exact positive-dilation invariance of `upArcLaw`**:
`upArcLaw k s (wallScale a v) = (upArcLaw k s v).map (fun γ => γ.map (dilation a⁻¹))`!
Proved cleanly via the 4-component reduced Markov kernel `passKer4` on `(F, w, done, past)`
(independent of terminal `(f_ret, u_rem)` so positive scaling commutes identically at every step!). -/
theorem upArcLaw_scale {k : ℝ} (hk : ordinary k) (h73 : N7_3Stmt k) (s : Side)
    {a : ℝ} (ha : 0 < a) {v : Wall} (hv : v.valid) :
    upArcLaw k s (wallScale a v) = (upArcLaw k s v).map (fun γ => γ.map (dilation a⁻¹)) := by
  have hb : (wallScale a v).bottom = v.bottom := rfl
  have hs : (wallScale a v).steps.map Prod.snd = v.steps.map Prod.snd := by
    simp [wallScale, List.map_map, Function.comp_def]
  have hva : (wallScale a v).valid := wallScale_valid ha hv
  set c : ℝ := a⁻¹
  have hc : 0 < c := inv_pos.2 ha
  -- Reduced 4-component state `(F, w, done, past)` and its Markov kernel `stepKer4` / `passKer4`:
  let State4 := C(N42_1ChartRead.K, Sph) × Word × Bool × Curve
  let proj4 : CodedPassState → State4 := fun cs => (cs.1, cs.2.1, cs.2.2.1, cs.2.2.2.1)
  have hproj4_m : Measurable proj4 :=
    measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
      ((measurable_fst.comp (measurable_snd.comp measurable_snd)).prodMk
        (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))))
  let lift4 : State4 → CodedPassState := fun y => (y.1, y.2.1, y.2.2.1, y.2.2.2, idCodePS, (v, 0))
  have hlift4_m : Measurable lift4 :=
    measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
      ((measurable_fst.comp (measurable_snd.comp measurable_snd)).prodMk
        ((measurable_snd.comp (measurable_snd.comp measurable_snd)).prodMk (measurable_const.prodMk measurable_const))))
  let stepKer4 : State4 → Measure State4 := fun y => (stepKer k s (lift4 y)).map proj4
  have hstepKer4_m : Measurable stepKer4 := by
    refine Measure.measurable_of_measurable_coe _ fun S hS => ?_
    have heq : (fun y : State4 => stepKer4 y S) = fun y =>
        if y.2.2.1 then (Measure.dirac y) S
        else if y.2.1.ready then (y.2.1.field k) {h : HField | proj4 (activePS k s (lift4 y) (sampleStage (k, y.2.1, h))) ∈ S}
        else (Measure.dirac (proj4 (connectPS k s (lift4 y)))) S := by
      funext y; unfold stepKer4 stepKer
      by_cases hd : y.2.2.1 = true
      · simp [hd, lift4, proj4, Measure.map_dirac hproj4_m]
      · have hnd : y.2.2.1 = false := Bool.eq_false_iff.2 hd
        simp only [lift4, hnd, Bool.false_eq_true, ↓reduceIte]
        by_cases hr : y.2.1.ready
        · simp only [hr, ↓reduceIte, Measure.map_map hproj4_m (measurable_activePS k s (lift4 y)),
            Measure.map_apply (hproj4_m.comp (measurable_activePS k s (lift4 y))) hS]
          have hstage_eq : stageLaw k y.2.1 = (y.2.1.field k).map (fun h => sampleStage (k, y.2.1, h)) := by
            have h1 := congrArg (Measure.map Prod.fst) (N7_3ActiveStep.map_sampleStage_field_eq_coupled hk hr)
            rw [Measure.map_map measurable_fst (N7_3Base.sampler_sampleStage.1.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)) |>.prodMk measurable_id)] at h1
            have hfst : (coupled k y.2.1).map Prod.fst = stageLaw k y.2.1 := by
              obtain ⟨e, X, h, ⟨hXm, ⟨F, B, hSC⟩, hfg⟩, -, hlaw⟩ : IsCoupledLaw k y.2.1 (coupled k y.2.1) :=
                Classical.epsilon_spec (n2_3.1 k hk.1 y.2.1 hr.1).1.exists
              rw [← hlaw, Measure.map_map measurable_fst (hXm.prodMk hSC.2.1.2.1)]
              exact N4_5ZN.map_stageLaw hk.1 hr.1 hSC hXm hfg
            exact hfst.symm.trans h1.symm
          rw [hstage_eq, Measure.map_apply (N7_3Base.sampler_sampleStage.1.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
            ((hproj4_m.comp (measurable_activePS k s (lift4 y))) hS)]; rfl
        · simp [hr, Measure.map_dirac hproj4_m]
    rw [heq]
    refine Measurable.ite (measurableSet_eq_fun (measurable_fst.comp (measurable_snd.comp measurable_snd)) measurable_const)
      ((Measure.measurable_coe hS).comp Measure.measurable_dirac) ?_
    refine Measurable.ite (N7_3Base.measurableSet_word_ready.preimage (measurable_fst.comp measurable_snd)) ?_
      ((Measure.measurable_coe hS).comp (Measure.measurable_dirac.comp (hproj4_m.comp ((measurable_connectPS k s).comp hlift4_m))))
    have hS_joint : MeasurableSet {p : State4 × HField |
        proj4 (activePS k s (lift4 p.1) (sampleStage (k, p.1.2.1, p.2))) ∈ S} :=
      (hproj4_m.comp ((measurable_activePS_joint k s).comp
        ((hlift4_m.comp measurable_fst).prodMk (N7_3Base.sampler_sampleStage.1.comp
          (measurable_const.prodMk (((measurable_fst.comp measurable_snd).comp measurable_fst).prodMk measurable_snd)))))) hS
    let κ_f : ProbabilityTheory.Kernel State4 HField :=
      ⟨fun y => y.2.1.field k, (N7_3Base.measurable_word_field k hk.1).comp (measurable_fst.comp measurable_snd)⟩
    have hker := ProbabilityTheory.Kernel.measurable_lintegral_kernel_prod_left (κ := κ_f)
      (f := hS_joint.indicator (1 : State4 × HField → ℝ≥0∞)) (measurable_const.indicator hS_joint)
    refine hker.congr fun y => ?_
    have hind : (fun h : HField => hS_joint.indicator (1 : State4 × HField → ℝ≥0∞) (y, h)) =
        ({h : HField | proj4 (activePS k s (lift4 y) (sampleStage (k, y.2.1, h))) ∈ S}).indicator 1 := by
      ext h; by_cases hm : proj4 (activePS k s (lift4 y) (sampleStage (k, y.2.1, h))) ∈ S <;> simp [hm, hS_joint]
    show (∫⁻ h, hS_joint.indicator (1 : State4 × HField → ℝ≥0∞) (y, h) ∂(y.2.1.field k)) = _
    rw [hind, lintegral_indicator_one (hS_joint.preimage (measurable_const.prodMk measurable_id))]
  let rec passKer4 : ℕ → State4 → Measure State4
    | 0, y => Measure.dirac y
    | n + 1, y => (passKer4 n y).bind stepKer4
  -- `passKerPS` projects onto `passKer4` identically (`proj4 (activePS/connectPS cs)` depends only on `proj4 cs`)!
  have hproj_step : ∀ x : PS_u k v, GoodState k s v x →
      (stepKerPS k s v x).map (proj4 ∘ decodePS) = stepKer4 (proj4 (decodePS x)) := fun x hx => by
    unfold stepKerPS stepKer4 stepKer
    rw [Measure.map_map (hproj4_m.comp (measurable_decodePS k v)) (measurable_encodePS k v)]
    by_cases hdn : (decodePS x).2.2.1 = true
    · simp only [hdn, ↓reduceIte, lift4, Measure.map_dirac (hproj4_m.comp ((measurable_decodePS k v).comp (measurable_encodePS k v))),
        Measure.map_dirac hproj4_m, Function.comp_apply, decodePS_encodePS hx.1]; rfl
    · have hnd : (decodePS x).2.2.1 = false := Bool.eq_false_iff.2 hdn
      simp only [hnd, Bool.false_eq_true, ↓reduceIte, lift4]
      by_cases hr : (decodePS x).2.1.ready
      · simp only [hr, ↓reduceIte, Measure.map_map (hproj4_m.comp ((measurable_decodePS k v).comp (measurable_encodePS k v)))
            (measurable_activePS k s (decodePS x)),
          Measure.map_map hproj4_m (measurable_activePS k s (lift4 (proj4 (decodePS x))))]
        refine Measure.map_congr (Eventually.of_forall fun st => ?_)
        have hZa := inZSpan_activePS s hx.1 st
        show proj4 (decodePS (encodePS k v (activePS k s (decodePS x) st))) =
            proj4 (activePS k s (lift4 (proj4 (decodePS x))) st)
        rw [decodePS_encodePS hZa]; unfold activePS proj4 lift4; split_ifs <;> rfl
      · simp only [hr, ↓reduceIte,
          Measure.map_dirac (hproj4_m.comp ((measurable_decodePS k v).comp (measurable_encodePS k v))),
          Measure.map_dirac hproj4_m]
        have hZc := inZSpan_connectPS hk s hx.1 (hx.2.2.2.1 hnd).1.1
        show Measure.dirac (proj4 (decodePS (encodePS k v (connectPS k s (decodePS x))))) =
            Measure.dirac (proj4 (connectPS k s (lift4 (proj4 (decodePS x)))))
        rw [decodePS_encodePS hZc]; unfold connectPS proj4 lift4; split_ifs <;> rfl
  have hproj_pass : ∀ {w : Wall} (hw : w.valid) (hbw : w.bottom = v.bottom) (hsw : w.steps.map Prod.snd = v.steps.map Prod.snd) (m : ℕ),
      (passKerPS k s v m (encodePS k v (initPS k s w))).map (proj4 ∘ decodePS) =
      passKer4 m (proj4 (initPS k s w)) := by
    intro w hw hbw hsw m; induction m with
    | zero =>
      simp only [passKerPS, passKer4, Measure.map_dirac (hproj4_m.comp (measurable_decodePS k v)), Function.comp_apply,
        decodePS_encodePS (inZSpan_initPS s hbw hsw)]
    | succ m ih =>
      simp only [passKerPS, passKer4, ← ih]
      rw [Measure.map_bind (measurable_stepKerPS hk s v).aemeasurable (hproj4_m.comp (measurable_decodePS k v)).aemeasurable,
          Measure.bind_map (hproj4_m.comp (measurable_decodePS k v)).aemeasurable hstepKer4_m.aemeasurable]
      exact Measure.bind_congr_right ((ae_goodState_passKerPS hk h73 s hw hbw hsw m).mono fun x hx => hproj_step x hx)
  -- Positive scaling map `scale4 : State4 → State4`:
  let scale4 : State4 → State4 := fun y =>
    (N42_1RecordOperations.compCode (dilCode c, N42_1RecordOperations.compCode (y.1, dilCode c⁻¹)),
      N61_1.wdil c y.2.1, y.2.2.1, N42_1RecordOperations.mapCurve (dilCode c) y.2.2.2)
  have hwdil_m : Measurable (N61_1.wdil c) := by
    have hml : Measurable fun l : List (ℝ × ℝ) => l.map fun p : ℝ × ℝ => (c * p.1, p.2) :=
      N42_1ListCode.measurable_map_list ((measurable_const.mul measurable_fst).prodMk measurable_snd)
    exact N7_3Base.measurable_word_mk.comp
      ((hml.comp (measurable_word_atSide .left)).prodMk (hml.comp (measurable_word_atSide .right)))
  have hsc4_m : Measurable scale4 :=
    (N42_1RecordOperations.measurable_compCode.comp (measurable_const.prodMk
      (N42_1RecordOperations.measurable_compCode.comp (measurable_fst.prodMk measurable_const)))).prodMk
    ((hwdil_m.comp (measurable_fst.comp measurable_snd)).prodMk
    ((measurable_fst.comp (measurable_snd.comp measurable_snd)).prodMk
    (N42_1RecordOperations.measurable_mapCurve.comp (measurable_const.prodMk
      (measurable_snd.comp (measurable_snd.comp measurable_snd))))))
  -- Regular domain `Good4 y` preserved by `passKer4` (image of `GoodState`):
  let Good4 : State4 → Prop := fun y =>
    y.2.2.2.trace ⊆ closure half ∧
    (y.2.2.1 = false → PassWordOK k s y.2.1 ∧ (∀ z : N42_1ChartRead.K, y.1 z ∈ closure half) ∧
      y.2.2.2.finish = y.1 ⟨pt 0, N1_1.pt_mem_cl le_rfl⟩)
  -- Exact 1-step scaling intertwining on `State4`: `(stepKer4 y).map scale4 = stepKer4 (scale4 y)`!
  have hstep4_comm : ∀ y : State4, Good4 y → (stepKer4 y).map scale4 = stepKer4 (scale4 y) := by
    intro y hy
    by_cases hdn : y.2.2.1 = true
    · unfold stepKer4 stepKer
      simp only [lift4, scale4, hdn, ↓reduceIte, Measure.map_dirac hproj4_m, Measure.map_dirac hsc4_m]; rfl
    · have hnd : y.2.2.1 = false := Bool.eq_false_iff.2 hdn
      obtain ⟨hy_ok, hy_maps, hy_fin⟩ := hy.2 hnd
      have hrdy_iff : (N61_1.wdil c y.2.1).ready ↔ y.2.1.ready :=
        ⟨fun hr => by
          have h1 := wdil_ready (inv_pos.2 hc) hr
          have hinv : N61_1.wdil c⁻¹ (N61_1.wdil c y.2.1) = y.2.1 := by
            cases y.2.1 with | mk L R =>
              simp only [N61_1.wdil, List.map_map]; congr 1 <;>
                refine List.map_id'' (fun p => by simp [Function.comp_def, inv_mul_cancel_left₀ hc.ne']) _
          rwa [hinv] at h1, wdil_ready hc⟩
      have hsc_apply : ∀ z : N42_1ChartRead.K,
          N42_1RecordOperations.compCode (dilCode c, N42_1RecordOperations.compCode (y.1, dilCode c⁻¹)) z =
          dilation c (y.1 ⟨dilation c⁻¹ z.1, mapsTo_dilation (inv_pos.2 hc) z.2⟩) := fun z => by
        rw [N42_1RecordOperations.compCode_eq (compCode_maps hy_maps (dilCode_maps _)) z,
            dilCode_apply hc, N42_1RecordOperations.compCode_eq (dilCode_maps _) z]
        congr 1; congr 1; exact Subtype.ext (dilCode_apply (inv_pos.2 hc) z)
      have hmap_dil : ∀ {γ : Curve}, γ.trace ⊆ closure half →
          N42_1RecordOperations.mapCurve (dilCode c) γ = γ.map (dilation c) := fun {γ} hγ => by
        rw [mapCurve_eq_map hγ]
        exact curve_map_congr_trace fun z hz => by rw [eval_at, dilCode_apply hc ⟨z, hz⟩]
      have hmap_F_cl : ∀ {γ : Curve}, γ.trace ⊆ closure half →
          (N42_1RecordOperations.mapCurve y.1 γ).trace ⊆ closure half := fun {γ} hγ => by
        rw [mapCurve_eq_map hγ, trace_map_cl (eval_cont y.1) hγ]
        rintro _ ⟨z, hz, rfl⟩; rw [eval_at]; exact hy_maps ⟨z, hγ hz⟩
      unfold stepKer4 stepKer
      simp only [lift4, scale4, hnd, Bool.false_eq_true, ↓reduceIte, hrdy_iff]
      by_cases hrdy : y.2.1.ready
      · -- Active step on `State4`!
        simp only [hrdy, ↓reduceIte]
        set c_nn : ℝ≥0 := ⟨c, hc.le⟩
        have hc_nn : 0 < c_nn := hc
        have hsdil_m : Measurable (N61_1.sdil (c_nn⁻¹ ^ 2)) := N61_1.measurable_sdil (pow_ne_zero 2 (inv_ne_zero hc_nn.ne'))
        rw [← map_sdil_inv_sq_stageLaw hk.1 hrdy.1 hc_nn,
            Measure.map_map hsc4_m hproj4_m, Measure.map_map (hsc4_m.comp hproj4_m) (measurable_activePS k s (lift4 y)),
            Measure.map_map hproj4_m (measurable_activePS k s (lift4 (scale4 y))),
            Measure.map_map (hproj4_m.comp (measurable_activePS k s (lift4 (scale4 y)))) hsdil_m]
        -- Use `N7_3ActiveStep.exists_measurable_regular_set` (exact regularity bundle on `stageLaw k y.2.1`)!
        obtain ⟨GoodReg, -, hGood_sub, hGood_full⟩ := N7_3ActiveStep.exists_measurable_regular_set hk s
        have hstage_eq : stageLaw k y.2.1 = (y.2.1.field k).map (fun h => sampleStage (k, y.2.1, h)) := by
          have h1 := congrArg (Measure.map Prod.fst) (N7_3ActiveStep.map_sampleStage_field_eq_coupled hk hrdy)
          rw [Measure.map_map measurable_fst (N7_3Base.sampler_sampleStage.1.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)) |>.prodMk measurable_id)] at h1
          have hfst : (coupled k y.2.1).map Prod.fst = stageLaw k y.2.1 := by
            obtain ⟨e, X, h, ⟨hXm, ⟨F, B, hSC⟩, hfg⟩, -, hlaw⟩ : IsCoupledLaw k y.2.1 (coupled k y.2.1) :=
              Classical.epsilon_spec (n2_3.1 k hk.1 y.2.1 hrdy.1).1.exists
            rw [← hlaw, Measure.map_map measurable_fst (hXm.prodMk hSC.2.1.2.1)]
            exact N4_5ZN.map_stageLaw hk.1 hrdy.1 hSC hXm hfg
          exact hfst.symm.trans h1.symm
        have hae_reg : ∀ᵐ st ∂stageLaw k y.2.1,
            st.generated ∧ Continuous st.W ∧ st.W 0 = 0 ∧
            (st.life ≠ ⊤ → ContinuousOn (st.zipChart st.life.toNNReal) (closure half) ∧
              MapsTo (st.zipChart st.life.toNNReal) (closure half) (closure half) ∧
              (∀ z ∈ QuantumZipper.H, st.zipChart st.life.toNNReal (pt z) = pt (st.unzip st.life.toNNReal z)) ∧
              ¬ (st.reword y.2.1 st.life.toNNReal).ready ∧
              (∀ i : Fin y.2.1.left.length, st.toDrive.left y.2.1 i st.life.toNNReal =
                -MartChar.RealFlow.rightImg (fun r => -st.toDrive.realDriver r) (-y.2.1.xL i) st.life.toNNReal) ∧
              (∀ j : Fin y.2.1.right.length, st.toDrive.right y.2.1 j st.life.toNNReal =
                MartChar.RealFlow.rightImg st.toDrive.realDriver (y.2.1.xR j) st.life.toNNReal)) := by
          rw [hstage_eq]
          refine ae_map_of_ae (N7_3Base.sampler_sampleStage.1.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))).aemeasurable ?_
          filter_upwards [hGood_full hy_ok] with h hh
          obtain ⟨hgen, hWc, hW0, -, -, -, hfp, hnt⟩ := hGood_sub hh hrdy
          refine ⟨hgen, hWc, hW0, fun hne => ?_⟩
          have h1 := hnt hne; have h2 := hfp _ (ENNReal.coe_toNNReal hne)
          exact ⟨h1.1, h1.2.1, h1.2.2.1, h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2⟩
        refine Measure.map_congr ?_
        filter_upwards [hae_reg] with st ⟨hgen, hWc, hW0, hnt⟩
        set bs := N61_1.sdil (c_nn⁻¹ ^ 2) st
        have hc_ne : c_nn⁻¹ ^ 2 ≠ 0 := pow_ne_zero 2 (inv_ne_zero hc_nn.ne')
        have hlife_bs : bs.life = (c_nn : ℝ≥0∞) ^ 2 * st.life := by
          simp [bs, N61_1.sdil, inv_pow, inv_inv]
        have htop_iff : bs.life = ⊤ ↔ st.life = ⊤ := by
          rw [hlife_bs, ENNReal.mul_eq_top]
          simp [pow_ne_zero 2 (ENNReal.coe_ne_zero.2 hc_nn.ne'), ENNReal.pow_ne_top ENNReal.coe_ne_top]
        have hgen_bs : bs.generated := N61_1.generated_sdil hc_ne hgen
        have hpath_bs : Curve.ofRaw (PathMeasurable.raw bs) = (Curve.ofRaw (PathMeasurable.raw st)).map (dilation c) := by
          rw [← PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated hgen_bs),
              ← PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated hgen),
              N61_1.path_sdil hc_ne hgen, inv_sqrt_inv_sq hc_nn]
        have hpath_cl : (Curve.ofRaw (PathMeasurable.raw st)).trace ⊆ closure half := by
          rw [← PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated hgen)]
          exact N7_3Geometry.path_in_closure_half hgen
        have hpath_bs_cl : (Curve.ofRaw (PathMeasurable.raw bs)).trace ⊆ closure half := by
          rw [← PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated hgen_bs)]
          exact N7_3Geometry.path_in_closure_half hgen_bs
        have hd_eq : N42_1RecordOperations.mapCurve (dilCode c) (N42_1RecordOperations.mapCurve y.1 (Curve.ofRaw (PathMeasurable.raw st))) =
            N42_1RecordOperations.mapCurve (scale4 y).1 (Curve.ofRaw (PathMeasurable.raw bs)) := by
          rw [hmap_dil (hmap_F_cl hpath_cl), mapCurve_eq_map hpath_cl,
              mapCurve_eq_map hpath_bs_cl, hpath_bs,
              map_map_cl isClosed_closure.isCompact isCompact_univ (N17_2Rev.continuous_dilation hc).continuousOn (eval_cont y.1)
                (by rw [trace_map_cl (eval_cont y.1) hpath_cl]; rintro _ ⟨z, hz, rfl⟩; rw [eval_at]; exact hy_maps ⟨z, hpath_cl hz⟩)
                hpath_cl,
              map_map_cl isClosed_closure.isCompact isClosed_closure.isCompact (eval_cont (scale4 y).1) (N17_2Rev.continuous_dilation hc).continuousOn
                (by rw [← hpath_bs]; exact hpath_bs_cl) hpath_cl]
          refine curve_map_congr_trace fun z hz => ?_
          simp only [Function.comp_apply, eval_at, scale4, hsc_apply]
          congr 2; apply Subtype.ext
          cases z using OnePoint.rec with | infty => rfl | coe w =>
            show pt ((c⁻¹ : ℂ) * ((c : ℂ) * w)) = pt w
            rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hc.ne', Complex.ofReal_one, one_mul]
        have hpast_eq : N42_1RecordOperations.mapCurve (dilCode c) (y.2.2.2.join (N42_1RecordOperations.mapCurve y.1 (Curve.ofRaw (PathMeasurable.raw st)))) =
            (N42_1RecordOperations.mapCurve (dilCode c) y.2.2.2).join (N42_1RecordOperations.mapCurve (scale4 y).1 (Curve.ofRaw (PathMeasurable.raw bs))) := by
          have hinc_p : y.2.2.2.finish = (N42_1RecordOperations.mapCurve y.1 (Curve.ofRaw (PathMeasurable.raw st))).start := by
            rw [hy_fin, mapCurve_eq_map hpath_cl,
                start_map_cl (eval_cont y.1) hpath_cl,
                ← PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated hgen), start_path_of_gen hgen,
                eval_at]
          rw [hmap_dil (by rw [N7_3Pocket.trace_join hinc_p]; exact Set.union_subset hy.1 (hmap_F_cl hpath_cl)),
              curve_map_join (N17_2Rev.continuous_dilation hc).continuousOn hy.1 (hmap_F_cl hpath_cl) hinc_p,
              ← hmap_dil hy.1, ← hmap_dil (hmap_F_cl hpath_cl), hd_eq]
        show scale4 (proj4 (activePS k s (lift4 y) st)) = proj4 (activePS k s (lift4 (scale4 y)) bs)
        unfold activePS proj4 lift4
        by_cases htop : st.life = ⊤
        · simp only [htop, htop_iff.2 htop, ↓reduceIte, scale4]; exact Prod.ext rfl (Prod.ext rfl (Prod.ext rfl hpast_eq))
        · have hnt_bs : bs.life ≠ ⊤ := fun h => htop (htop_iff.1 h)
          simp only [htop, hnt_bs, ↓reduceIte, scale4]
          obtain ⟨hzc, hzmaps, hze, hnr_rew, hL, hR⟩ := hnt htop
          set t := st.life.toNNReal
          have ht_bs : bs.life.toNNReal = c_nn ^ 2 * t := by
            rw [hlife_bs, ENNReal.toNNReal_mul, ENNReal.toNNReal_pow, ENNReal.toNNReal_coe]
          have hW_bs : ∀ u : ℝ≥0, bs.W (c_nn ^ 2 * u) = c_nn * st.W u := fun u => by
            simp only [bs, N61_1.sdil, mul_comm (c_nn⁻¹ ^ 2), ← mul_assoc,
              show c_nn⁻¹ ^ 2 * c_nn ^ 2 = 1 from by rw [← mul_pow, inv_mul_cancel₀ hc_nn.ne', one_pow], one_mul,
              inv_sqrt_inv_sq hc_nn]
          have hWc_bs : Continuous bs.W := by
            have heq : bs.W = fun r : ℝ≥0 => (c_nn : ℝ) * st.W (c_nn⁻¹ ^ 2 * r) := by
              funext r; simp [bs, N61_1.sdil, inv_sqrt_inv_sq hc_nn]
            rw [heq]; exact continuous_const.mul (hWc.comp (continuous_const.mul continuous_id))
          have hW0_bs : bs.W 0 = 0 := by simpa [mul_zero] using hW_bs 0
          have hzc_bs : ContinuousOn (bs.zipChart (c_nn ^ 2 * t)) (closure half) ∧
              MapsTo (bs.zipChart (c_nn ^ 2 * t)) (closure half) (closure half) ∧
              (∀ z ∈ QuantumZipper.H, bs.zipChart (c_nn ^ 2 * t) (pt z) = pt (bs.unzip (c_nn ^ 2 * t) z)) := by
            have ht_pos : 0 < t := by
              by_contra h0; simp only [not_lt, le_zero_iff] at h0
              have hrew0 : st.reword y.2.1 t = y.2.1 := by
                unfold Stage.reword; cases hw_y : y.2.1 with | mk L R =>
                  congr 1 <;> refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
                  · have hi : i < L.length := by simpa using hi1
                    have h1 := hL ⟨i, by simpa [hw_y] using hi⟩
                    have hnn : 0 ≤ -y.2.1.xL ⟨i, by simpa [hw_y] using hi⟩ := neg_nonneg.2 (hrdy.1.1 _)
                    rw [h0] at h1
                    have hr0 := MartChar.RealFlow.rightImg_zero (hWc.comp continuous_real_toNNReal).neg (by simp [Drive.realDriver, hW0]) hnn
                    simp only [List.getElem_ofFn, h0, hW0, sub_zero, Word.ρL, List.get_eq_getElem]
                    refine Prod.ext ?_ (by simp [hw_y])
                    have h1' : st.toDrive.left ⟨L, R⟩ ⟨i, hi⟩ 0 = L[i].1 := by simpa [hw_y, hr0, Word.xL, List.get_eq_getElem] using h1
                    simpa [hw_y] using h1'
                  · have hi : i < R.length := by simpa using hi1
                    have h1 := hR ⟨i, by simpa [hw_y] using hi⟩
                    have hnn : 0 ≤ y.2.1.xR ⟨i, by simpa [hw_y] using hi⟩ := hrdy.1.2.1 _
                    rw [h0] at h1
                    have hr0 := MartChar.RealFlow.rightImg_zero (hWc.comp continuous_real_toNNReal) (by simp [Drive.realDriver, hW0]) hnn
                    simp only [List.getElem_ofFn, h0, hW0, sub_zero, Word.ρR, List.get_eq_getElem]
                    refine Prod.ext ?_ (by simp [hw_y])
                    have h1' : st.toDrive.right ⟨L, R⟩ ⟨i, hi⟩ 0 = R[i].1 := by simpa [hw_y, hr0, Word.xR, List.get_eq_getElem] using h1
                    simpa [hw_y] using h1'
              exact hnr_rew (hrew0.symm ▸ hrdy)
            have h1 := N42_1ClosedChart.zipChart_closed hgen_bs hWc_bs hW0_bs (mul_pos (pow_pos hc_nn 2) ht_pos)
              (by rw [← ht_bs]; exact (ENNReal.coe_toNNReal hnt_bs).le)
            exact ⟨h1.1, h1.2.1, h1.2.2.1⟩
          refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext rfl hpast_eq))
          · -- Chart composition scaling via `align_zipChart`!
            ext z
            have hza := align_zipChart hc_nn (ENNReal.coe_toNNReal htop).le hWc hWc_bs hW0 hW0_bs
              (fun u _ => hW_bs u) hzc hzc_bs.1 hze hzc_bs.2.2 z z.2
            rw [← ht_bs] at hza
            have hcc_st : ∀ w : N42_1ChartRead.K, N42_1StageChartCode.chartCode st t w ∈ closure half := fun w => by
              rw [N42_1StageChartCode.chartCode_eq hWc hW0 t hzc hze w]; exact hzmaps w.2
            have hcc_bs : ∀ w : N42_1ChartRead.K, N42_1StageChartCode.chartCode bs bs.life.toNNReal w ∈ closure half := fun w => by
              rw [N42_1StageChartCode.chartCode_eq hWc_bs hW0_bs bs.life.toNNReal hzc_bs.1 hzc_bs.2.2 w]; exact hzc_bs.2.1 w.2
            rw [N42_1RecordOperations.compCode_eq (compCode_maps (compCode_maps hy_maps hcc_st) (dilCode_maps _)) z,
                dilCode_apply hc,
                N42_1RecordOperations.compCode_eq (dilCode_maps _) z,
                N42_1RecordOperations.compCode_eq hcc_st,
                N42_1RecordOperations.compCode_eq hcc_bs z,
                hsc_apply, N42_1StageChartCode.chartCode_eq hWc_bs hW0_bs bs.life.toNNReal hzc_bs.1 hzc_bs.2.2 z, hza,
                N42_1StageChartCode.chartCode_eq hWc hW0 t hzc hze ⟨dilCode c⁻¹ z, dilCode_maps _ z⟩]
            congr 1; congr 1; apply Subtype.ext
            rw [dilCode_apply (inv_pos.2 hc) z]
            cases st.zipChart t (dilation c⁻¹ z.1) using OnePoint.rec with | infty => rfl | coe w =>
              show pt ((c : ℂ) * w) = pt ((c : ℂ) * ((c⁻¹ : ℂ) * ((c : ℂ) * w)))
              rw [← mul_assoc (c⁻¹ : ℂ), ← Complex.ofReal_mul, inv_mul_cancel₀ hc.ne', Complex.ofReal_one, one_mul]
          · -- `wdil c (st.reword y.2.1 t) = bs.reword (wdil c y.2.1) (bs.life.toNNReal)` directly from `sdil` + `dilPath`!
            rw [ht_bs]
            have hmul_inv : c_nn⁻¹ ^ 2 * (c_nn ^ 2 * t) = t := by
              rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hc_nn.ne', one_pow, one_mul]
            unfold Stage.reword N61_1.wdil
            congr 1 <;> refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
            · simp only [List.getElem_map, List.getElem_ofFn, Drive.left, bs, N61_1.sdil,
                InteractingSLE.Sec7.Dilation.dilPath, hmul_inv, inv_sqrt_inv_sq hc_nn, Word.ρL, List.get_eq_getElem]
              exact Prod.ext (by change c * (st.V .left i t - st.W t) = c * st.V .left i t - c * st.W t; ring) rfl
            · simp only [List.getElem_map, List.getElem_ofFn, Drive.right, bs, N61_1.sdil,
                InteractingSLE.Sec7.Dilation.dilPath, hmul_inv, inv_sqrt_inv_sq hc_nn, Word.ρR, List.get_eq_getElem]
              exact Prod.ext (by change c * (st.V .right i t - st.W t) = c * st.V .right i t - c * st.W t; ring) rfl
      · -- Connect step on `State4`!
        have hE_iff : (N61_1.wdil c y.2.1).sites s ∩ s.ray = ∅ ↔ y.2.1.sites s ∩ s.ray = ∅ := by
          have hsites : (N61_1.wdil c y.2.1).sites s ∩ s.ray = (c * ·) '' (y.2.1.sites s ∩ s.ray) := by
            ext x; simp only [Set.mem_inter_iff, Set.mem_image, Word.sites, N61_1.atSide_wdil, List.mem_map]
            constructor
            · rintro ⟨⟨b, ⟨p, hp, hpeq⟩⟩, hxr⟩; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpeq
              refine ⟨p.1, ⟨⟨p.2, hp⟩, ?_⟩, rfl⟩; cases s <;> simp [Side.ray] at hxr ⊢ <;> nlinarith
            · rintro ⟨z, ⟨⟨b, hz⟩, hzr⟩, rfl⟩
              refine ⟨⟨b, ⟨(z, b), hz, rfl⟩⟩, ?_⟩; cases s <;> simp [Side.ray] at hzr ⊢ <;> nlinarith
          rw [hsites, Set.image_eq_empty]
        simp only [hrdy, ↓reduceIte, Measure.map_dirac hproj4_m, Measure.map_dirac hsc4_m]
        congr 1; show scale4 (proj4 (connectPS k s (lift4 y))) = proj4 (connectPS k s (lift4 (scale4 y)))
        unfold connectPS proj4 lift4; simp only [scale4, hE_iff]
        by_cases hE : y.2.1.sites s ∩ s.ray = ∅
        · simp only [hE, ↓reduceIte]
          have halong_cl : (alongRay s).trace ⊆ closure half := fun _ ⟨t, _, rfl⟩ => by
            unfold alongRay; by_cases ht1 : t < 1
            · rw [if_pos ht1]; exact N4_5J.realPt_mem_closure _
            · rw [if_neg ht1]; exact N1_1.pole_mem_closure_half
          have halong_start : (alongRay s).start = pt 0 := alongRay_start s
          have hinc_a : y.2.2.2.finish = (N42_1RecordOperations.mapCurve y.1 (alongRay s)).start := by
            rw [hy_fin, mapCurve_eq_map halong_cl,
                start_map_cl (eval_cont y.1) halong_cl, halong_start, eval_at]
          refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))
          rw [hmap_dil (by rw [N7_3Pocket.trace_join hinc_a]; exact Set.union_subset hy.1 (hmap_F_cl halong_cl)),
              curve_map_join (N17_2Rev.continuous_dilation hc).continuousOn hy.1 (hmap_F_cl halong_cl) hinc_a,
              ← hmap_dil hy.1]
          congr 1
          rw [mapCurve_eq_map halong_cl, mapCurve_eq_map halong_cl,
              map_map_cl isClosed_closure.isCompact isCompact_univ (N17_2Rev.continuous_dilation hc).continuousOn (eval_cont y.1)
                (by rw [trace_map_cl (eval_cont y.1) halong_cl]; rintro _ ⟨z, hz, rfl⟩; rw [eval_at]; exact hy_maps ⟨z, halong_cl hz⟩)
                halong_cl]
          conv_rhs => rw [← alongRay_map_dilation s hc]
          rw [map_map_cl isClosed_closure.isCompact isClosed_closure.isCompact (eval_cont _) (N17_2Rev.continuous_dilation hc).continuousOn
                (by rw [alongRay_map_dilation s hc]; exact halong_cl) halong_cl]
          refine curve_map_congr_trace fun z hz => ?_
          simp only [Function.comp_apply, eval_at, hsc_apply]
          congr 2; apply Subtype.ext
          cases z using OnePoint.rec with | infty => rfl | coe w =>
            show pt ((c⁻¹ : ℂ) * ((c : ℂ) * w)) = pt w
            rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hc.ne', Complex.ofReal_one, one_mul]
        · simp only [hE, ↓reduceIte, connectX_wdil hc, atNewRoot_wdil hc]
          set cx := connectX s y.2.1
          have hline_cl : ∀ r : ℝ, (Curve.ofRaw (N42_1RecordOperations.rawLine r)).trace ⊆ closure half := fun r => by
            rw [N4_1.trace_ofRaw]; rintro _ ⟨t, rfl⟩; exact N4_5J.realPt_mem_closure _
          have hline_sc : Curve.ofRaw (N42_1RecordOperations.rawLine (c * cx)) =
              (Curve.ofRaw (N42_1RecordOperations.rawLine cx)).map (dilation c) := by
            rw [N17_2Chart.map_ofRaw (K := univ) isCompact_univ (fun _ => trivial) (N17_2Rev.continuous_dilation hc).continuousOn]
            congr 1; ext u
            show realPt ((u : ℝ) * (c * cx)) = dilation c (realPt ((u : ℝ) * cx))
            show pt (((u : ℝ) * (c * cx) : ℝ) : ℂ) = pt ((c : ℂ) * (((u : ℝ) * cx : ℝ) : ℂ))
            congr 1; push_cast; ring
          refine Prod.ext ?_ (Prod.ext rfl (Prod.ext rfl ?_))
          · ext z
            rw [N42_1RecordOperations.compCode_eq (compCode_maps (compCode_maps hy_maps (N42_1RecordOperations.translateCode_maps _)) (dilCode_maps _)) z,
                dilCode_apply hc, N42_1RecordOperations.compCode_eq (dilCode_maps _) z,
                N42_1RecordOperations.compCode_eq (N42_1RecordOperations.translateCode_maps _),
                N42_1RecordOperations.compCode_eq (N42_1RecordOperations.translateCode_maps _), hsc_apply]
            congr 1; congr 1; apply Subtype.ext
            rw [dilCode_apply (inv_pos.2 hc) z]
            cases z.1 using OnePoint.rec with | infty => rfl | coe w =>
              show pt ((c⁻¹ : ℂ) * w + (cx : ℂ)) = pt ((c⁻¹ : ℂ) * (w + ((c * cx : ℝ) : ℂ)))
              congr 1; push_cast; field_simp [Complex.ofReal_ne_zero.2 hc.ne']; ring
          · have hinc_l : y.2.2.2.finish = (N42_1RecordOperations.mapCurve y.1 (Curve.ofRaw (N42_1RecordOperations.rawLine cx))).start := by
              rw [hy_fin, mapCurve_eq_map (hline_cl cx),
                  start_map_cl (eval_cont y.1) (hline_cl cx),
                  show (Curve.ofRaw (N42_1RecordOperations.rawLine cx)).start = pt 0 from by
                    rw [N4_3Rep.start_ofRaw]; simp [N42_1RecordOperations.rawLine, realPt],
                  eval_at]
            rw [hmap_dil (by rw [N7_3Pocket.trace_join hinc_l]; exact Set.union_subset hy.1 (hmap_F_cl (hline_cl cx))),
                curve_map_join (N17_2Rev.continuous_dilation hc).continuousOn hy.1 (hmap_F_cl (hline_cl cx)) hinc_l,
                ← hmap_dil hy.1]
            congr 1
            rw [mapCurve_eq_map (hline_cl cx), mapCurve_eq_map (hline_cl (c * cx)),
                hline_sc,
                map_map_cl isClosed_closure.isCompact isCompact_univ (N17_2Rev.continuous_dilation hc).continuousOn (eval_cont y.1)
                  (by rw [trace_map_cl (eval_cont y.1) (hline_cl cx)]; rintro _ ⟨z, hz, rfl⟩; rw [eval_at]; exact hy_maps ⟨z, hline_cl cx hz⟩)
                  (hline_cl cx),
                map_map_cl isClosed_closure.isCompact isClosed_closure.isCompact (eval_cont _) (N17_2Rev.continuous_dilation hc).continuousOn
                  (by rw [← hline_sc]; exact hline_cl (c * cx)) (hline_cl cx)]
            refine curve_map_congr_trace fun z hz => ?_
            simp only [Function.comp_apply, eval_at, hsc_apply]
            congr 2; apply Subtype.ext
            cases z using OnePoint.rec with | infty => rfl | coe w =>
              show pt ((c⁻¹ : ℂ) * ((c : ℂ) * w)) = pt w
              rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hc.ne', Complex.ofReal_one, one_mul]
  -- Induction on `m`: `(passKer4 m (proj4 (initPS v))).map scale4 = passKer4 m (proj4 (initPS (wallScale a v)))`!
  have hpass4_comm : ∀ m, (passKer4 m (proj4 (initPS k s v))).map scale4 =
      passKer4 m (proj4 (initPS k s (wallScale a v))) := by
    intro m; induction m with
    | zero =>
      simp only [passKer4, Measure.map_dirac hsc4_m]
      congr 1
      have hpw := passWord_wallScale_inv ha s v
      have hid_sc : N42_1RecordOperations.compCode (dilCode c, N42_1RecordOperations.compCode (idCodePS, dilCode c⁻¹)) = idCodePS := by
        ext z
        rw [N42_1RecordOperations.compCode_eq (compCode_maps (dilCode_maps _) (dilCode_maps _)) z,
            dilCode_apply hc, N42_1RecordOperations.compCode_eq (dilCode_maps _) z, dilCode_apply (inv_pos.2 hc)]
        cases z.1 using OnePoint.rec with | infty => rfl | coe w =>
          show pt ((c : ℂ) * ((c⁻¹ : ℂ) * w)) = pt w
          rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hc.ne', Complex.ofReal_one, one_mul]
      have hconst0 : N42_1RecordOperations.mapCurve (dilCode c) (.const (pt 0)) = .const (pt 0) := by
        rw [mapCurve_eq_map (by intro z hz; simp [curve_trace_const] at hz; rw [hz]; exact N1_1.pt_mem_cl le_rfl)]
        simp [curve_map_const, eval_at, dilCode_apply hc]
        show Curve.const (pt ((c : ℂ) * 0)) = Curve.const (pt 0); simp
      simp only [scale4, proj4, initPS, hpw, hid_sc, hconst0]
    | succ m ih =>
      simp only [passKer4, ← ih]
      rw [Measure.map_bind hstepKer4_m.aemeasurable hsc4_m.aemeasurable,
          Measure.bind_map hsc4_m.aemeasurable hstepKer4_m.aemeasurable]
      have hae_g4 : ∀ᵐ y ∂passKer4 m (proj4 (initPS k s v)), Good4 y := by
        rw [← hproj_pass hv rfl rfl m]
        exact ae_map_of_ae (hproj4_m.comp (measurable_decodePS k v)).aemeasurable
          ((ae_goodState_passKerPS hk h73 s hv rfl rfl m).mono fun x hx =>
            ⟨hx.2.2.1, fun hnd => let hg := hx.2.2.2.1 hnd; ⟨hg.1, hg.2.2.1, hg.2.2.2.2.1⟩⟩)
      exact Measure.bind_congr_right (hae_g4.mono fun y hy => hstep4_comm y hy)
  -- Project `hpass4_comm (v.steps.length + 1)` to the 4th component (`past`)!
  have h4th_m : Measurable fun y : State4 => y.2.2.2 := measurable_snd.comp (measurable_snd.comp measurable_snd)
  have hup_from4 : ∀ {w : Wall} (hw : w.valid) (hbw : w.bottom = v.bottom) (hsw : w.steps.map Prod.snd = v.steps.map Prod.snd),
      upArcLaw k s w = (passKer4 (v.steps.length + 1) (proj4 (initPS k s w))).map (fun y : State4 => y.2.2.2) := by
    intro w hw hbw hsw
    rw [upArcLaw_eq_map_passKerPS hk h73 s hw hbw hsw, ← hproj_pass hw hbw hsw (v.steps.length + 1),
        Measure.map_map h4th_m (hproj4_m.comp (measurable_decodePS k v))]; rfl
  rw [hup_from4 hva hb hs, ← hpass4_comm (v.steps.length + 1),
      Measure.map_map h4th_m hsc4_m]
  have hcongr : (upArcLaw k s v).map (fun γ => γ.map (dilation a⁻¹)) =
      (upArcLaw k s v).map (fun γ => N42_1RecordOperations.mapCurve (dilCode c) γ) := by
    refine Measure.map_congr ?_
    filter_upwards [ae_trace_closure_upArcLaw hk h73 s hv] with γ hγ
    rw [mapCurve_eq_map hγ]
    exact curve_map_congr_trace fun z hz => by rw [eval_at, dilCode_apply hc ⟨z, hz⟩]
  rw [hcongr, hup_from4 hv rfl rfl,
      Measure.map_map (N42_1RecordOperations.measurable_mapCurve.comp (measurable_const.prodMk measurable_id)) h4th_m]; rfl

/-- **Exact downward-shield disintegration identity**:
`(directWalkLaw k s v).map shield = (passKerPS k s u (u.steps.length + 1) (encodePS k u (initPS k s v))).bind downShieldKerPS`! -/
theorem directWalkLaw_shield_eq_bind_passKerPS {k : ℝ} (hk : ordinary k) (h73 : N7_3Stmt k) (s : Side)
    {u v : Wall} (hv : v.valid) (hb : v.bottom = u.bottom) (hs : v.steps.map Prod.snd = u.steps.map Prod.snd) :
    (directWalkLaw k s v).map shield =
    (passKerPS k s u (u.steps.length + 1) (encodePS k u (initPS k s v))).bind
      (fun x => downShieldKer k s ((decodePS x).2.2.2.2.1, (decodePS x).2.2.2.2.2.1)) := by
  set P := (passWord k s v).field k
  haveI : IsProbabilityMeasure P := (h73 s v hv).2.1
  have hfresh_up_end := (h73 s v hv).2.2.2.1.2
  have hfresh_dn := (h73 s v hv).2.2.2.2.1
  have hgood_ae := (h73 s v hv).2.2.1
  have hst_m : Measurable fun h : HField => encodePS k u ((stepCodePS k s)^[u.steps.length + 1] (initPS k s v, h)).1 :=
    (measurable_encodePS k u).comp (measurable_fst.comp
      ((measurable_stepCodePS k s).iterate (u.steps.length + 1) |>.comp (measurable_const.prodMk measurable_id)))
  have hdk_m : Measurable fun x : PS_u k u => downShieldKer k s ((decodePS x).2.2.2.2.1, (decodePS x).2.2.2.2.2.1) :=
    (measurable_downShieldKer hk s).comp
      (((measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))).comp (measurable_decodePS k u)).prodMk
       ((measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))))).comp (measurable_decodePS k u)))
  rw [← passKerPS_eq_upPass hk h73 s hv hb hs (u.steps.length + 1),
      Measure.bind_map hst_m.aemeasurable hdk_m.aemeasurable]
  refine Measure.ext fun S hS => ?_
  rw [Measure.map_apply (N17_2Rev.continuous_rev.measurable.comp measurable_snd) hS,
      Measure.bind_apply hS (hdk_m.comp hst_m).aemeasurable]
  have hboth_ae : AEMeasurable (bothPasses k s v) P := N7_3OnePass.aemeasurable_bothPasses hk hv
  rw [directWalkLaw, Measure.map_apply_of_aemeasurable hboth_ae ((N17_2Rev.continuous_rev.measurable.comp measurable_snd) hS)]
  -- Disintegrate `P {h | shield (bothPasses k s v h) ∈ S}` using `N7_3OnePass.lintegral_comp_of_given hfresh_up_end`!
  let Z := Unit × (ℕ → Curve × Word × Bool × (Sph → Sph)) × Side × Wall
  let retCode : Z → C(N42_1ChartRead.K, Sph) := fun z =>
    N7_3Pocket.wallChartAt s.opp s.opp.sign (N7_3Geometry.arcOf z.2.1)
  have hret_m : Measurable retCode :=
    (N7_3Pocket.measurable_wallChartAt s.opp s.opp.sign).comp (N7_3Geometry.measurable_arcOf.comp (measurable_fst.comp measurable_snd))
  let dnArcCode : Z × HField → Curve := fun p =>
    let w := p.1.2.2.2.flip
    let h_t := N7_3Base.turnedField k s p.2
    ((stepCodePS k s.opp)^[w.steps.length + 1] (initPS k s.opp w, h_t)).1.2.2.2.1
  have hiter_m : Measurable fun q : Wall × HField =>
      ((stepCodePS k s.opp)^[q.1.steps.length + 1] (initPS k s.opp q.1, q.2)).1.2.2.2.1 := by
    rw [measurable_iff_comap_le]; intro T hT
    have heq : (fun q : Wall × HField => ((stepCodePS k s.opp)^[q.1.steps.length + 1] (initPS k s.opp q.1, q.2)).1.2.2.2.1) ⁻¹' T =
        ⋃ n : ℕ, {q : Wall × HField | q.1.steps.length = n ∧
          ((stepCodePS k s.opp)^[n + 1] (initPS k s.opp q.1, q.2)).1.2.2.2.1 ∈ T} := by ext q; simp
    rw [heq]; refine MeasurableSet.iUnion fun n =>
      (measurableSet_eq_fun (N42_1ListCode.measurable_length.comp (measurable_wall_steps.comp measurable_fst)) measurable_const).inter
      (((measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))).comp
        (measurable_fst.comp (((measurable_stepCodePS k s.opp).iterate (n + 1)).comp
          (((measurable_initPS k s.opp).comp measurable_fst).prodMk measurable_snd)))) hT)
  have hdnArc_m : Measurable dnArcCode :=
    hiter_m.comp ((N7_3Base.measurable_wall_flip.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_fst)))).prodMk
      ((N7_3Base.measurable_turnedField hk.1 s).comp measurable_snd))
  let shieldCode : Z × HField → Curve := fun p =>
    (N42_1RecordOperations.mapCurve (N42_1RecordOperations.compCode (retCode p.1, exCodePS)) (dnArcCode p)).rev
  have hshC_m : Measurable shieldCode :=
    N17_2Rev.continuous_rev.measurable.comp (N42_1RecordOperations.measurable_mapCurve.comp
      ((N42_1RecordOperations.measurable_compCode.comp ((hret_m.comp measurable_fst).prodMk measurable_const)).prodMk hdnArc_m))
  let f_sh : Z × HField → ℝ≥0∞ := (shieldCode ⁻¹' S).indicator 1
  have hf_sh_m : Measurable f_sh := measurable_const.indicator (hshC_m hS)
  have hdis_inner : ∀ z : Z, z.2.2.1 = s → z.2.2.2.valid →
      ∫⁻ h', f_sh (z, h') ∂((passWord k z.2.2.1 z.2.2.2).field k) =
      downShieldKer k s (retCode z, z.2.2.2) S := fun z hzs hzv => by
    rw [hzs]
    have hm_t : Measurable (N7_3Base.turnedField k s) := N7_3Base.measurable_turnedField hk.1 s
    have hlaw_t : ((passWord k s z.2.2.2).field k).map (N7_3Base.turnedField k s) = (passWord k s.opp z.2.2.2.flip).field k :=
      (N7_3Base.hasLawOn_turnedField hk.1 s hzv).2
    have hmap_sh_m : Measurable fun γ : Curve =>
        (N42_1RecordOperations.mapCurve (N42_1RecordOperations.compCode (retCode z, exCodePS)) γ).rev :=
      N17_2Rev.continuous_rev.measurable.comp (N42_1RecordOperations.measurable_mapCurve.comp (measurable_const.prodMk measurable_id))
    have hdn_z_m : Measurable fun h_t : HField =>
        ((stepCodePS k s.opp)^[z.2.2.2.flip.steps.length + 1] (initPS k s.opp z.2.2.2.flip, h_t)).1.2.2.2.1 :=
      hiter_m.comp (measurable_const.prodMk measurable_id)
    have hind : (fun h' : HField => f_sh (z, h')) =
        (fun h' : HField => (S.indicator 1)
          ((N42_1RecordOperations.mapCurve (N42_1RecordOperations.compCode (retCode z, exCodePS))
            (((stepCodePS k s.opp)^[z.2.2.2.flip.steps.length + 1] (initPS k s.opp z.2.2.2.flip, N7_3Base.turnedField k s h')).1.2.2.2.1)).rev)) := by
      ext h'; by_cases hm : shieldCode (z, h') ∈ S <;> simp [f_sh, shieldCode, dnArcCode, hm]
    rw [hind, ← lintegral_map (measurable_const.indicator ((hmap_sh_m.comp hdn_z_m) hS)) hm_t, hlaw_t,
        ← lintegral_map (measurable_const.indicator (hmap_sh_m hS)) hdn_z_m]
    show (∫⁻ γ, S.indicator 1 ((N42_1RecordOperations.mapCurve (N42_1RecordOperations.compCode (retCode z, exCodePS)) γ).rev) ∂upArcLawCode k s.opp z.2.2.2.flip) = _
    rw [← lintegral_map (measurable_const.indicator hS) hmap_sh_m, lintegral_indicator_one hS]; rfl
  -- Match `shield (bothPasses k s v h)` with `shieldCode (((), endHistory, side, remaining), noise)` a.e. under `P`
  -- by applying `stepCodePS_matches_stepCode` + `N7_3OnePass.ae_step_geom_and_count` directly to `down` via `hfresh_dn`!
  have hsh_ae : ∀ᵐ h ∂P, shield (bothPasses k s v h) =
      shieldCode (((), (upPass k s v h).endHistory, (upPass k s v h).side, (upPass k s v h).remaining), (upPass k s v h).noise) := by
    have hdn_geom : ∀ n : ℕ, ∀ᵐ h ∂P,
        (∀ j ≤ n, N7_3Geometry.CursorGeom k s.opp (upPass k s v h).remaining.flip (upPass k s v h).turnedField
          ((upPass k s v h).down.cursor j)) ∧
        (((upPass k s v h).down.cursor n).done = false →
          N7_3Base.sepSiteCount s.opp ((upPass k s v h).down.cursor n).w + n ≤ (upPass k s v h).remaining.flip.steps.length) ∧
        (∀ j < n, ((upPass k s v h).down.cursor j).done = false → ((upPass k s v h).down.cursor j).w.ready →
          let a := sampleStage (k, ((upPass k s v h).down.cursor j).w, ((upPass k s v h).down.cursor j).h)
          a.generated ∧ Continuous a.W ∧ a.W 0 = 0 ∧
          (a.life ≠ ⊤ → ContinuousOn (a.zipChart a.life.toNNReal) (closure half) ∧
            MapsTo (a.zipChart a.life.toNNReal) (closure half) (closure half) ∧
            (∀ z ∈ QuantumZipper.H, a.zipChart a.life.toNNReal (pt z) = pt (a.unzip a.life.toNNReal z)) ∧
            a.zipChart a.life.toNNReal (pt 0) = pt (a.η a.life.toNNReal) ∧
            a.zipChart a.life.toNNReal pole = pole)) := by
      intro n; induction n with
      | zero =>
        filter_upwards [hgood_ae] with h hgh
        refine ⟨fun j hj => by rw [Nat.eq_zero_of_le_zero hj]; exact N7_3Geometry.cursorGeom_beginPass hk s.opp (N7_2Algebra.Wall.valid_flip hgh.1.2.2.2.2.2.2.1.1) _,
          fun _ => by simpa [Pass.down, Pass.cursor, Cursor.beginPass] using N7_3Base.sepSiteCount_passWord_le k s.opp _,
          fun _ hj => (Nat.not_lt_zero _ hj).elim⟩
      | succ m ih =>
        have hdone_dn_ae : AEMeasurable (fun h : HField => ((upPass k s v h).down.cursor m).done) P := by
          have hm_rem : AEMeasurable (fun h => (upPass k s v h).remaining.flip) P :=
            N7_3Base.measurable_wall_flip.comp_aemeasurable ((measurable_snd.comp (measurable_snd.comp measurable_snd)).comp_aemeasurable hfresh_up_end.1)
          have hm_tf : AEMeasurable (fun h => (upPass k s v h).turnedField) P :=
            (N7_3Base.measurable_turnedField hk.1 s).comp_aemeasurable hfresh_up_end.2.1
          have hm_step : Measurable fun q : Wall × HField =>
              ((stepCodePS k s.opp)^[m] (initPS k s.opp q.1, q.2)).1.2.2.1 :=
            (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))).comp
              (((measurable_stepCodePS k s.opp).iterate m).comp (((measurable_initPS k s.opp).comp measurable_fst).prodMk measurable_snd))
          refine (hm_step.comp_aemeasurable (hm_rem.prodMk hm_tf)).congr ?_
          filter_upwards [ih] with h ⟨hcg, -, hreg⟩
          have hcm := N7_3Geometry.stepCode_matches_cursor hk (p := (upPass k s v h).down) rfl m hcg hreg
          have hms := stepCodePS_matches_stepCode k s.opp (upPass k s v h).remaining.flip m (upPass k s v h).turnedField
          exact (hms.2.2.1.trans hcm.2.2.1)
        have hstep := N7_3OnePass.ae_step_geom_and_count hk s.opp (fun h => (upPass k s v h).down)
          (fun _ => rfl) (fun _ => rfl) m (hfresh_dn.1 m) (ih.mono fun _ h => h.1 m le_rfl)
          (ih.mono fun _ h => h.2.1) hdone_dn_ae
        filter_upwards [ih, hstep] with h ⟨hcg, _, hreg⟩ ⟨hcg_s, hcnt_s, hreg_s⟩
        refine ⟨fun j hj => by rcases Nat.le_succ_iff.1 hj with hle | rfl; exact hcg j hle; exact hcg_s,
          hcnt_s,
          fun j hj => by rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hlt | rfl; exact hreg j hlt; exact hreg_s⟩
    have hdn_all : ∀ᵐ h ∂P, ∀ n : ℕ,
        (∀ j ≤ n, N7_3Geometry.CursorGeom k s.opp (upPass k s v h).remaining.flip (upPass k s v h).turnedField
          ((upPass k s v h).down.cursor j)) ∧
        (((upPass k s v h).down.cursor n).done = false →
          N7_3Base.sepSiteCount s.opp ((upPass k s v h).down.cursor n).w + n ≤ (upPass k s v h).remaining.flip.steps.length) ∧
        (∀ j < n, ((upPass k s v h).down.cursor j).done = false → ((upPass k s v h).down.cursor j).w.ready →
          let a := sampleStage (k, ((upPass k s v h).down.cursor j).w, ((upPass k s v h).down.cursor j).h)
          a.generated ∧ Continuous a.W ∧ a.W 0 = 0 ∧
          (a.life ≠ ⊤ → ContinuousOn (a.zipChart a.life.toNNReal) (closure half) ∧
            MapsTo (a.zipChart a.life.toNNReal) (closure half) (closure half) ∧
            (∀ z ∈ QuantumZipper.H, a.zipChart a.life.toNNReal (pt z) = pt (a.unzip a.life.toNNReal z)) ∧
            a.zipChart a.life.toNNReal (pt 0) = pt (a.η a.life.toNNReal) ∧
            a.zipChart a.life.toNNReal pole = pole)) := ae_all_iff.2 hdn_geom
    filter_upwards [hgood_ae, hdn_all] with h hgh hdn_h
    set n_dn := (upPass k s v h).remaining.flip.steps.length + 1
    obtain ⟨hcg_dn, hcnt_dn, hreg_dn⟩ := hdn_h n_dn
    have hcm_dn := N7_3Geometry.stepCode_matches_cursor hk (p := (upPass k s v h).down) rfl n_dn hcg_dn hreg_dn
    have hms_dn := stepCodePS_matches_stepCode k s.opp (upPass k s v h).remaining.flip n_dn (upPass k s v h).turnedField
    have hdone_dn : ((upPass k s v h).down.cursor n_dn).done = true := by
      by_contra hnot; have hle := hcnt_dn (Bool.eq_false_iff.2 hnot); omega
    have hlen_le : (upPass k s v h).down.length ≤ n_dn := Nat.sInf_le hdone_dn
    have hpast_dn : ((upPass k s v h).down.cursor n_dn).past = (upPass k s v h).down.arc := by
      have hconst : ∀ d, (upPass k s v h).down.cursor ((upPass k s v h).down.length + d) =
          (upPass k s v h).down.cursor (upPass k s v h).down.length := fun d => by
        induction d with
        | zero => rfl
        | succ d ihd =>
          show ((upPass k s v h).down.cursor ((upPass k s v h).down.length + d)).step k s.opp = _
          rw [ihd]; simp [Cursor.step, Nat.sInf_mem hgh.2.1.1]
      have := hconst (n_dn - (upPass k s v h).down.length)
      rw [Nat.add_sub_of_le hlen_le] at this
      exact congrArg Cursor.past this
    have hdn_eq : dnArcCode (((), (upPass k s v h).endHistory, (upPass k s v h).side, (upPass k s v h).remaining), (upPass k s v h).noise) =
        (upPass k s v h).down.arc :=
      (hms_dn.2.2.2.1.trans hcm_dn.2.2.2.1).trans hpast_dn
    have hdn_cl : (upPass k s v h).down.arc.trace ⊆ closure half := hgh.2.1.2.1.2.2
    have hfp := N7_3Pocket.full_ray_pocket hgh.1.2.2.1 hgh.1.2.1 hgh.1.2.2.2.1
    have hspec := N7_3Pocket.wallChartAt_spec (show s.opp.sign ∈ s.opp.ray by cases s <;> simp [Side.opp, Side.ray, Side.sign]) hfp.1
    have hret_eq : retCode ((), (upPass k s v h).endHistory, (upPass k s v h).side, (upPass k s v h).remaining) =
        N7_3Pocket.wallChartAt s.opp s.opp.sign (upPass k s v h).arc := rfl
    show ((upPass k s v h).downArc).rev = (N42_1RecordOperations.mapCurve (N42_1RecordOperations.compCode (retCode _, exCodePS)) (dnArcCode _)).rev
    rw [hret_eq, hdn_eq]; congr 1
    exact (N42_1RecordOperations.mapCurve_eq
      (hgh.1.2.2.2.2.1.2.2.2.2.1.1.1.2.comp N17_2Rev.continuous_exchange.continuousOn fun _ hz => N7_3Pocket.exchange_mem_closure_half hz)
      (fun z => by
        rw [N42_1RecordOperations.compCode_eq (fun w => N7_3Pocket.exchange_mem_closure_half w.2) z,
            ← fillChart_apply, hspec (N7_3Pocket.exchange_mem_closure_half z.2)]; rfl)
      hdn_cl).symm
  have hlhs_eq : P ((bothPasses k s v) ⁻¹' ((fun p : Curve × Curve => p.2.rev) ⁻¹' S)) =
      ∫⁻ h, f_sh (((), (upPass k s v h).endHistory, (upPass k s v h).side, (upPass k s v h).remaining), (upPass k s v h).noise) ∂P := by
    rw [← lintegral_indicator_one_of_nullMeasurableSet
      (hboth_ae.nullMeasurable ((N17_2Rev.continuous_rev.measurable.comp measurable_snd) hS))]
    refine lintegral_congr_ae (hsh_ae.mono fun h hh => ?_)
    show ((bothPasses k s v) ⁻¹' ((fun p : Curve × Curve => p.2.rev) ⁻¹' S)).indicator 1 h = _
    have hmem : shield (bothPasses k s v h) ∈ S ↔
        shieldCode (((), (upPass k s v h).endHistory, (upPass k s v h).side, (upPass k s v h).remaining), (upPass k s v h).noise) ∈ S := by
      rw [hh]
    by_cases hm : shield (bothPasses k s v h) ∈ S <;> simp [f_sh, shield, hmem.1, hm]
  rw [hlhs_eq, N7_3OnePass.lintegral_comp_of_given hfresh_up_end hf_sh_m]
  refine lintegral_congr_ae ?_
  have hinv := ae_upPass_good_and_canon hk h73 s hv hb hs
  filter_upwards [hgood_ae, hinv.1 (u.steps.length + 1), hinv.2,
    ae_upPass_geom_match hk h73 s hv hb hs (u.steps.length + 1)] with h hgh h1 h2 hgm
  have hrem_valid : (upPass k s v h).remaining.valid := hgh.1.2.2.2.2.2.2.1.1
  rw [hdis_inner _ rfl hrem_valid]
  obtain ⟨a, ha_pos, -, hfret_eq, hurem_eq⟩ := h1.2 h2.1
  have hZ := hgm.2.2.2.2
  have hflip_sc : (decodePS (encodePS k u ((stepCodePS k s)^[u.steps.length + 1] (initPS k s v, h)).1)).2.2.2.2.2.1.flip =
      wallScale a⁻¹ (upPass k s v h).remaining.flip := by
    rw [decodePS_encodePS hZ, hurem_eq]; exact wallScale_flip (inv_pos.2 ha_pos) _
  have hf_eq : (decodePS (encodePS k u ((stepCodePS k s)^[u.steps.length + 1] (initPS k s v, h)).1)).2.2.2.2.1 =
      N42_1RecordOperations.compCode (N7_3Pocket.wallChartAt s.opp s.opp.sign (upPass k s v h).arc, dilCode a) := by
    rw [decodePS_encodePS hZ]; exact hfret_eq
  rw [downShieldKer_eq_upArcLaw hk h73 s hrem_valid,
      downShieldKer_eq_upArcLaw hk h73 s (by rw [decodePS_encodePS hZ, hurem_eq]; exact wallScale_valid (inv_pos.2 ha_pos) hrem_valid),
      hflip_sc, hf_eq, upArcLaw_scale hk h73 s.opp (inv_pos.2 ha_pos) (N7_2Algebra.Wall.valid_flip hrem_valid)]
  have hmaps_ex : ∀ z : N42_1ChartRead.K, exCodePS z ∈ closure half := fun z => N17_2Raw.mapsTo_exchange z.2
  have hmap1_m : Measurable fun γ : Curve => (N42_1RecordOperations.mapCurve
      (N42_1RecordOperations.compCode (N42_1RecordOperations.compCode (N7_3Pocket.wallChartAt s.opp s.opp.sign (upPass k s v h).arc, dilCode a), exCodePS)) γ).rev :=
    N17_2Rev.continuous_rev.measurable.comp (N42_1RecordOperations.measurable_mapCurve.comp (measurable_const.prodMk measurable_id))
  have hmap2_m : Measurable fun γ : Curve => γ.map (dilation a⁻¹⁻¹) :=
    (N42_1RecordOperations.measurable_mapCurve.comp (measurable_const.prodMk measurable_id)).congr fun _ => rfl
  rw [Measure.map_map hmap1_m hmap2_m]
  congr 1; refine Measure.map_congr ?_
  filter_upwards [ae_trace_closure_upArcLaw hk h73 s.opp (N7_2Algebra.Wall.valid_flip hrem_valid)] with γ hγ
  have hγ_dil : (γ.map (dilation a)).trace ⊆ closure half := by
    rw [trace_map_univ (N17_2Rev.continuous_dilation ha_pos).continuousOn (subset_univ _)]
    rintro _ ⟨z, hz, rfl⟩; exact mapsTo_dilation ha_pos (hγ hz)
  rw [inv_inv]; congr 1
  rw [mapCurve_eq_map hγ_dil, mapCurve_eq_map hγ,
      map_map_cl isClosed_closure.isCompact isClosed_closure.isCompact (eval_cont _) (N17_2Rev.continuous_dilation ha_pos).continuousOn hγ_dil hγ]
  refine curve_map_congr_trace fun z hz => ?_
  have hfp := N7_3Pocket.full_ray_pocket hgh.1.2.2.1 hgh.1.2.1 hgh.1.2.2.2.1
  have hspec := N7_3Pocket.wallChartAt_spec (show s.opp.sign ∈ s.opp.ray by cases s <;> simp [Side.opp, Side.ray, Side.sign]) hfp.1
  rw [Function.comp_apply, eval_at, eval_at,
      N42_1RecordOperations.compCode_eq hmaps_ex,
      N42_1RecordOperations.compCode_eq hmaps_ex,
      N42_1RecordOperations.compCode_eq (dilCode_maps a),
      dilCode_apply ha_pos, ← fillChart_apply, ← fillChart_apply,
      hspec (hmaps_ex _), hspec (dilCode_maps a _)]
  show (upPass k s v h).retained.chart (exchange z) = (upPass k s v h).retained.chart (dilation a (exchange (dilation a z)))
  rw [dilation_exchange_cancel ha_pos.ne' (upPass k s v h).retained.chart z]

theorem isProbabilityMeasure_downShieldKer {k : ℝ} (hk : ordinary k) (h73 : N7_3Stmt k) (s : Side)
    {u : Wall} {x : PS_u k u} (hx : GoodState k s u x ∧ (decodePS x).2.2.1 = true) :
    IsProbabilityMeasure (downShieldKer k s ((decodePS x).2.2.2.2.1, (decodePS x).2.2.2.2.2.1)) := by
  rw [downShieldKer_eq_upArcLaw hk h73 s (hx.1.2.2.2.2 hx.2).1]
  haveI := isProbabilityMeasure_upArcLaw hk h73 s.opp (N7_2Algebra.Wall.valid_flip (hx.1.2.2.2.2 hx.2).1)
  exact (Measure.isProbabilityMeasure_map_iff (N17_2Rev.continuous_rev.measurable.comp
    (N42_1RecordOperations.measurable_mapCurve.comp (measurable_const.prodMk measurable_id))).aemeasurable).2 inferInstance

theorem bind_integral_downShieldKer {k : ℝ} (hk : ordinary k) (h73 : N7_3Stmt k) (s : Side) (u : Wall)
    {v : ℕ → Wall} (hm : WallMoving u v)
    (f : Curve → ℝ)
    (hf : ∀ y, ∀ ε > 0, ∃ δ > 0, ∀ y', Curve.fd y y' < δ → |f y - f y'| < ε)
    (hfb : ∃ C, ∀ y, |f y| ≤ C) :
    let K : PS_u k u → Measure Curve := fun x => downShieldKer k s ((decodePS x).2.2.2.2.1, (decodePS x).2.2.2.2.2.1)
    AEMeasurable (fun x => ∫ y, f y ∂K x) (passKerPS k s u (u.steps.length + 1) (encodePS k u (initPS k s u))) ∧
    (∀ n, AEMeasurable (fun x => ∫ y, f y ∂K x) (passKerPS k s u (u.steps.length + 1) (encodePS k u (initPS k s (v n))))) ∧
    (∀ n, ∫ y, f y ∂(passKerPS k s u (u.steps.length + 1) (encodePS k u (initPS k s (v n)))).bind K =
      ∫ x, (∫ y, f y ∂K x) ∂passKerPS k s u (u.steps.length + 1) (encodePS k u (initPS k s (v n)))) ∧
    ∫ y, f y ∂(passKerPS k s u (u.steps.length + 1) (encodePS k u (initPS k s u))).bind K =
      ∫ x, (∫ y, f y ∂K x) ∂passKerPS k s u (u.steps.length + 1) (encodePS k u (initPS k s u)) := by
  intro K
  have hf_cont : Continuous f := Metric.continuous_iff.2 fun y ε hε => by
    obtain ⟨δ, hδ, h⟩ := hf y ε hε
    exact ⟨δ, hδ, fun y' hy' => by
      rw [Real.dist_eq, abs_sub_comm]
      exact h y' (by rw [← CurveBorel.dist_eq_fd, dist_comm]; exact hy')⟩
  obtain ⟨C, hC⟩ := hfb
  have hKm : Measurable K := (measurable_downShieldKer hk s).comp
    (((measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))).comp (measurable_decodePS k u)).prodMk
     ((measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))))).comp (measurable_decodePS k u)))
  have hint_m : Measurable fun x : PS_u k u => ∫ y, f y ∂K x :=
    ((hf_cont.stronglyMeasurable.comp_measurable measurable_snd).integral_kernel_prod_right'
      (κ := ⟨K, hKm⟩)).measurable
  have hbind : ∀ {w : Wall} (hw : w.valid) (hb : w.bottom = u.bottom) (hs : w.steps.map Prod.snd = u.steps.map Prod.snd),
      ∫ y, f y ∂(passKerPS k s u (u.steps.length + 1) (encodePS k u (initPS k s w))).bind K =
      ∫ x, (∫ y, f y ∂K x) ∂passKerPS k s u (u.steps.length + 1) (encodePS k u (initPS k s w)) := fun {w} hw hb hs => by
    haveI : IsProbabilityMeasure (passKerPS k s u (u.steps.length + 1) (encodePS k u (initPS k s w))) :=
      isProbabilityMeasure_passKerPS hk h73 s hw hb hs (u.steps.length + 1)
    have hC0 : 0 ≤ C := le_trans (abs_nonneg _) (hC (Curve.const (pt 0)))
    have hKprob : ∀ᵐ x ∂passKerPS k s u (u.steps.length + 1) (encodePS k u (initPS k s w)),
        IsProbabilityMeasure (K x) :=
      (ae_goodDone_passKerPS hk h73 s hw hb hs).mono fun _ hx => isProbabilityMeasure_downShieldKer hk h73 s hx
    exact integral_bind_of_bounded hKm hKprob hf_cont.measurable hC0 hC
  exact ⟨hint_m.aemeasurable, fun _ => hint_m.aemeasurable,
    fun n => hbind (hm.2.1 n).1 (hm.2.1 n).2.1 (hm.2.1 n).2.2, hbind hm.1 rfl rfl⟩

end IGBlueprint.Lib.N8_1PassKer
