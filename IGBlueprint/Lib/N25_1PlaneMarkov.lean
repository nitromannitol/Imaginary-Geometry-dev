import IGBlueprint.Lib.N25_2Plane
import IGBlueprint.Lib.N30_2ReadIndependence
import InteractingSLE.GFF.Markov
import InteractingSLE.Spec.Sobolev.GFFRegularity
import LQGMetric.Field.GermSplitA
import LQGMetric.Field.MarkovGermVer3F
import LQGMetric.Field.GFFInvariance
import LQGMetric.Field.HarmLocA

/-! Plane Markov decomposition and germ cutoff inclusion for `b.gauge = .turns r` (`r > 0`):

1. `indepFun_fst_fract_add`: on `P₀.prod (volume.restrict (Icc 0 1))`, for any measurable
   `a : Ω₀ → ℝ`, `Int.fract (a ω + u)` is independent of `ω`.
2. `exists_plane_markovMap`: for any `V : Opens ℂ` with `ZBAdmissible V`, there is a single
   constant-shift-invariant Borel map `G_V : PlaneField → PlaneField` such that for any `r > 0`
   and any `h : Ω → PlaneField` with `HasLawOn P h ((Gauge.turns r).planeLaw ⊤)`:
   * `X := G_V ∘ h` is `IsZBGFFExtOn V ⊤`,
   * `X` vanishes off `closure V`,
   * `X` is independent of `(Gauge.turns r).pin ∘ (h - X)`,
   * `h - X` is harmonic on `V` a.s.
3. `plane_markovCompl_measurable_of_thickening`: when `thickening ε (Vᶜ) ⊆ O` and `O` contains
   a nonempty open `O'` disjoint from `closure V`, `(Gauge.turns r).pin ∘ (h - G_V ∘ h)` is
   `readSigma P ((Gauge.turns r).localize O ∘ h)`-measurable. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
open scoped NNReal ENNReal Real Classical RealInnerProductSpace
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.Blueprint LQGMetric.MarkovZB LQGMetric.MarkovHarm
open LQGMetric.MarkovExt LQGMetric.MarkovGauss LQGMetric.MarkovGerm LQGMetric.MarkovGermVer LQGMetric.MarkovAsm
open InteractingSLE.GFF

namespace IGBlueprint.Lib.N25_1

open N25_2 N25_2Pin N30_2ReadIndependence

private theorem top_nonempty : (points (⊤ : Window)).Nonempty := Set.univ_nonempty

private theorem isGaussianProcess_of_map_eq {Ω₁ Ω₂ α T : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace α]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {f₁ : Ω₁ → α} {f₂ : Ω₂ → α}
    (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) (hmap : P₁.map f₁ = P₂.map f₂)
    {g : T → α → ℝ} (hg : ∀ t, Measurable (g t))
    (hG : IsGaussianProcess (fun t ω => g t (f₁ ω)) P₁) :
    IsGaussianProcess (fun t ω => g t (f₂ ω)) P₂ := by
  refine ⟨fun I => ?_⟩
  have hG1 := hG.hasGaussianLaw I
  have hφ : Measurable (fun a : α => I.restrict (fun t => g t a)) :=
    measurable_pi_iff.2 fun i => hg i.1
  have heq : P₂.map (fun ω => I.restrict (fun t => g t (f₂ ω))) =
      P₁.map (fun ω => I.restrict (fun t => g t (f₁ ω))) := by
    rw [show (fun ω => I.restrict (fun t => g t (f₂ ω))) = (fun a => I.restrict (fun t => g t a)) ∘ f₂ from rfl,
      show (fun ω => I.restrict (fun t => g t (f₁ ω))) = (fun a => I.restrict (fun t => g t a)) ∘ f₁ from rfl,
      ← Measure.map_map hφ hf₂, ← Measure.map_map hφ hf₁, hmap]
  exact ⟨(hφ.comp hf₂).aemeasurable, heq ▸ hG1.isGaussian_map⟩

/-- Translation invariance of `volume.restrict (Icc 0 1)` under `u ↦ Int.fract (c + u)`. -/
theorem map_fract_add_Icc (c : ℝ) :
    (volume.restrict (Icc (0 : ℝ) 1)).map (fun u : ℝ => Int.fract (c + u)) =
      volume.restrict (Ico (0 : ℝ) 1) := by
  have hm : Measurable (fun u : ℝ => Int.fract (c + u)) :=
    measurable_fract.comp (measurable_const.add measurable_id)
  have hIcc_Ico : volume.restrict (Icc (0 : ℝ) 1) = volume.restrict (Ico (0 : ℝ) 1) :=
    Measure.restrict_congr_set Ico_ae_eq_Icc.symm
  rw [hIcc_Ico]
  refine Measure.ext fun s hs => ?_
  rw [Measure.map_apply hm hs, Measure.restrict_apply' measurableSet_Ico,
    Measure.restrict_apply' measurableSet_Ico]
  set α := Int.fract c
  have hα0 : 0 ≤ α := Int.fract_nonneg c
  have hα1 : α < 1 := Int.fract_lt_one c
  let s₁ := s ∩ Ico α 1
  let s₂ := s ∩ Ico 0 α
  have hs_split : s ∩ Ico 0 1 = s₁ ∪ s₂ := by
    ext x
    simp only [s₁, s₂, mem_inter_iff, mem_union, mem_Ico]
    constructor
    · rintro ⟨hxs, hx0, hx1⟩
      rcases lt_or_ge x α with h | h
      · exact Or.inr ⟨hxs, hx0, h⟩
      · exact Or.inl ⟨hxs, h, hx1⟩
    · rintro (⟨hxs, h1, h2⟩ | ⟨hxs, h1, h2⟩)
      · exact ⟨hxs, hα0.trans h1, h2⟩
      · exact ⟨hxs, h1, h2.trans hα1⟩
  have hdisj_s : Disjoint s₁ s₂ := Set.disjoint_left.2 fun x h1 h2 => not_lt.2 h1.2.1 h2.2.2
  have hpre_split : (fun u => Int.fract (c + u)) ⁻¹' s ∩ Ico 0 1 =
      ((fun x => x - α) '' s₁) ∪ ((fun x => x + (1 - α)) '' s₂) := by
    ext u
    dsimp only [s₁, s₂]
    simp only [mem_inter_iff, mem_preimage, mem_union, mem_image, mem_Ico]
    have hfr : Int.fract (c + u) = Int.fract (α + u) := by
      have : c + u = (α + u) + (⌊c⌋ : ℤ) := by
        change c + u = (c - (⌊c⌋ : ℝ) + u) + (⌊c⌋ : ℤ); ring
      rw [this, Int.fract_add_intCast]
    rw [hfr]
    constructor
    · rintro ⟨hu_s, hu0, hu1⟩
      by_cases hlt : α + u < 1
      · have heq : Int.fract (α + u) = α + u :=
          Int.fract_eq_self.2 ⟨by linarith, hlt⟩
        rw [heq] at hu_s
        exact Or.inl ⟨α + u, ⟨hu_s, by linarith, hlt⟩, by ring⟩
      · push_neg at hlt
        have heq : Int.fract (α + u) = α + u - 1 := by
          calc Int.fract (α + u) = Int.fract ((α + u - 1) + ((1 : ℤ) : ℝ)) := by congr 1; push_cast; ring
            _ = Int.fract (α + u - 1) := Int.fract_add_intCast _ _
            _ = α + u - 1 := Int.fract_eq_self.2 ⟨by linarith, by linarith⟩
        rw [heq] at hu_s
        exact Or.inr ⟨α + u - 1, ⟨hu_s, by linarith, by linarith⟩, by ring⟩
    · rintro (⟨x, ⟨hxs, hxα, hx1⟩, rfl⟩ | ⟨x, ⟨hxs, hx0, hxα⟩, rfl⟩)
      · have h1 : α + (x - α) = x := by ring
        rw [h1, Int.fract_eq_self.2 ⟨hα0.trans hxα, hx1⟩]
        exact ⟨hxs, by linarith, by linarith⟩
      · have h1 : α + (x + (1 - α)) = x + ((1 : ℤ) : ℝ) := by push_cast; ring
        rw [h1, Int.fract_add_intCast, Int.fract_eq_self.2 ⟨hx0, hxα.trans hα1⟩]
        exact ⟨hxs, by linarith, by linarith⟩
  have hdisj_pre : Disjoint ((fun x => x - α) '' s₁) ((fun x => x + (1 - α)) '' s₂) := by
    refine Set.disjoint_left.2 ?_
    rintro u ⟨x, ⟨_, _, hx1⟩, rfl⟩ ⟨y, ⟨_, hy0, _⟩, hyu⟩
    linarith
  have hm1 : MeasurableSet s₁ := hs.inter measurableSet_Ico
  have hm2 : MeasurableSet s₂ := hs.inter measurableSet_Ico
  have hm1' : MeasurableSet ((fun x => x - α) '' s₁) :=
    (MeasurableEquiv.subRight α).measurableSet_image.2 hm1
  have hm2' : MeasurableSet ((fun x => x + (1 - α)) '' s₂) :=
    (MeasurableEquiv.addRight (1 - α)).measurableSet_image.2 hm2
  rw [hs_split, hpre_split, measure_union hdisj_pre hm2', measure_union hdisj_s hm2]
  have hv1 : volume ((fun x => x - α) '' s₁) = volume s₁ := by
    have hpre : (fun x => x - α) '' s₁ = (fun x => x + α) ⁻¹' s₁ := by
      ext y; simp only [mem_image, mem_preimage]
      exact ⟨fun ⟨x, hx, h⟩ => by subst h; simpa using hx, fun h => ⟨y + α, h, by ring⟩⟩
    rw [hpre, measure_preimage_add_right]
  have hv2 : volume ((fun x => x + (1 - α)) '' s₂) = volume s₂ := by
    have hpre : (fun x => x + (1 - α)) '' s₂ = (fun x => x + (-(1 - α))) ⁻¹' s₂ := by
      ext y; simp only [mem_image, mem_preimage]
      exact ⟨fun ⟨x, hx, h⟩ => by subst h; convert hx using 1; ring, fun h => ⟨y + -(1 - α), h, by ring⟩⟩
    rw [hpre, measure_preimage_add_right]
  rw [hv1, hv2]

/-- On `P₀.prod (volume.restrict (Icc 0 1))`, `Int.fract (a ω + u)` is independent of `ω`. -/
theorem indepFun_fst_fract_add {Ω₀ : Type*} [MeasurableSpace Ω₀] (P₀ : Measure Ω₀)
    [IsProbabilityMeasure P₀] {a : Ω₀ → ℝ} (ha : Measurable a) :
    IndepFun (Prod.fst : Ω₀ × ℝ → Ω₀) (fun p : Ω₀ × ℝ => Int.fract (a p.1 + p.2))
      (P₀.prod (volume.restrict (Icc (0 : ℝ) 1))) := by
  let ν : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  haveI : IsProbabilityMeasure ν := N25_2.isProb_unif
  let μ := P₀.prod ν
  have hU : Measurable (fun p : Ω₀ × ℝ => Int.fract (a p.1 + p.2)) :=
    measurable_fract.comp ((ha.comp measurable_fst).add measurable_snd)
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro A B hA hB
  have hAB : Prod.fst ⁻¹' A ∩ (fun p : Ω₀ × ℝ => Int.fract (a p.1 + p.2)) ⁻¹' B =
      {p : Ω₀ × ℝ | p.1 ∈ A ∧ Int.fract (a p.1 + p.2) ∈ B} := rfl
  have hmeas_set : MeasurableSet {p : Ω₀ × ℝ | p.1 ∈ A ∧ Int.fract (a p.1 + p.2) ∈ B} :=
    (measurable_fst hA).inter (hU hB)
  have hsec : ∀ ω, ν (Prod.mk ω ⁻¹' {p : Ω₀ × ℝ | p.1 ∈ A ∧ Int.fract (a p.1 + p.2) ∈ B}) =
      A.indicator (fun _ => volume.restrict (Ico (0 : ℝ) 1) B) ω := fun ω => by
    by_cases hω : ω ∈ A
    · rw [indicator_of_mem hω]
      have he : Prod.mk ω ⁻¹' {p : Ω₀ × ℝ | p.1 ∈ A ∧ Int.fract (a p.1 + p.2) ∈ B} =
          (fun u : ℝ => Int.fract (a ω + u)) ⁻¹' B := by
        ext u; simp [hω]
      have hm' : Measurable (fun u : ℝ => Int.fract (a ω + u)) :=
        measurable_fract.comp (measurable_const.add measurable_id)
      rw [he, ← Measure.map_apply hm' hB, map_fract_add_Icc]
    · rw [indicator_of_notMem hω]
      have he : Prod.mk ω ⁻¹' {p : Ω₀ × ℝ | p.1 ∈ A ∧ Int.fract (a p.1 + p.2) ∈ B} = ∅ := by
        ext u; simp [hω]
      rw [he, measure_empty]
  have hlhs : μ (Prod.fst ⁻¹' A ∩ (fun p : Ω₀ × ℝ => Int.fract (a p.1 + p.2)) ⁻¹' B) =
      P₀ A * volume.restrict (Ico (0 : ℝ) 1) B := by
    rw [hAB, Measure.prod_apply hmeas_set]
    simp_rw [hsec]
    rw [lintegral_indicator_const hA, mul_comm]
  have hU_tot : μ ((fun p : Ω₀ × ℝ => Int.fract (a p.1 + p.2)) ⁻¹' B) =
      volume.restrict (Ico (0 : ℝ) 1) B := by
    have h1 := Measure.prod_apply (μ := P₀) (ν := ν) (hU hB)
    have hsec' : ∀ ω, ν (Prod.mk ω ⁻¹' ((fun p : Ω₀ × ℝ => Int.fract (a p.1 + p.2)) ⁻¹' B)) =
        volume.restrict (Ico (0 : ℝ) 1) B := fun ω => by
      change ν ((fun u : ℝ => Int.fract (a ω + u)) ⁻¹' B) = _
      have hm' : Measurable (fun u : ℝ => Int.fract (a ω + u)) :=
        measurable_fract.comp (measurable_const.add measurable_id)
      rw [← Measure.map_apply hm' hB, map_fract_add_Icc]
    rw [h1]
    simp_rw [hsec']
    rw [lintegral_const, measure_univ, mul_one]
  have hA_tot : μ (Prod.fst ⁻¹' A) = P₀ A := by
    rw [← Measure.map_apply measurable_fst hA, Measure.map_fst_prod, measure_univ, one_smul]
  rw [hlhs, hA_tot, hU_tot]

/-- **Whole-plane Markov decomposition modulo `r > 0`**:
for any `V : Opens ℂ` with `ZBAdmissible V`, there is a single constant-shift-invariant Borel map
`G_V : PlaneField → PlaneField` such that for any `r > 0` and any `h : Ω → PlaneField` with
law `(Gauge.turns r).planeLaw ⊤`:
1. `X := G_V ∘ h` is `IsZBGFFExtOn V ⊤`,
2. `restrictDist (outsideOpens V ⊤) (X ω) = 0` a.s.,
3. `X` is independent of `(Gauge.turns r).pin ∘ (h - X)`,
4. `h - X` is harmonic on `V` a.s. -/
theorem exists_plane_markovMap (V : Opens ℂ) (hV : ZBAdmissible V) :
    ∃ G : PlaneField → PlaneField, Measurable G ∧
      (∀ T c, G (shift T c) = G T) ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {r : ℝ} (hr : 0 < r) {h : Ω → PlaneField}
        (hh : HasLawOn P h ((Gauge.turns r).planeLaw ⊤)),
        let h' := hh.1.mk h
        let X := fun ω => G (h' ω)
        IsZBGFFExtOn V ⊤ X P ∧
        (∀ᵐ ω ∂P, restrictDist (outsideOpens V ⊤) (X ω) = 0) ∧
        IndepFun X (fun ω => (Gauge.turns r).pin (h' ω - X ω)) P ∧
        (∀ᵐ ω ∂P, HarmonicDist (h' ω - X ω) (points V)) := by
  obtain ⟨Ω₀, _, P₀, h₀, hP₀, hh₀⟩ := GFFExist.exists_wholePlaneGFF
  letI := hP₀
  -- Pin `h₀` by constants so `h_pin` is a whole-plane GFF with `Gauge.constants.pin ∘ h_pin = h_pin`
  let h_pin : Ω₀ → PlaneField := fun ω => Gauge.constants.pin (h₀ ω)
  have hh_pin : IsWholePlaneGFF h_pin P₀ := by
    have heq : h_pin = fun ω => LQGMetric.addConst (h₀ ω) (-(h₀ ω (unitTest ⊤))) := by
      funext ω
      exact N25_2Pin.fld_ext fun φ => by
        rw [N25_2Pin.pin_constants_apply, GFFInv.addConst_apply]; unfold mass; ring
    rw [heq]
    exact hh₀.addConst ((measurable_distOn_apply (unitTest ⊤)).comp hh₀.measurable).neg
  obtain ⟨F, hFm, hFae, hFsupp⟩ :=
    SupercriticalConformalCovariance.Markov.exists_measurable_zeroExtension_map hh_pin hV
  let G : PlaneField → PlaneField := fun T => F (Gauge.constants.pin T)
  have hGm : Measurable G := hFm.comp N25_2Pin.measurable_pin_constants
  have hGshift : ∀ T c, G (shift T c) = G T := fun T c => by
    dsimp only [G]
    rw [N25_2Pin.pin_constants_shift top_nonempty T c]
  refine ⟨G, hGm, hGshift, fun {Ω} _ {P} _ {r} hr {h} hh => ?_⟩
  let h' := hh.1.mk h
  have hh'm : Measurable h' := hh.1.measurable_mk
  have hh'law : P.map h' = (Gauge.turns r).planeLaw ⊤ := by
    rw [← Measure.map_congr hh.1.ae_eq_mk, hh.2]
  -- Build the model space `μ = P₀ × Unif[0, 1]` with `H_mod (ω, u) = (Gauge.turns r).pin (shift (h_pin ω) (r * u))`
  let ν : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  haveI : IsProbabilityMeasure ν := N25_2.isProb_unif
  let μ := P₀.prod ν
  let H_mod : Ω₀ × ℝ → PlaneField := fun p => (Gauge.turns r).pin (shift (h_pin p.1) (r * p.2))
  have hH_mod_m : Measurable H_mod :=
    (N25_2Pin.measurable_pin_turns top_nonempty hr).comp
      (N25_2.measurable_shiftMap.comp ((hh_pin.measurable.comp measurable_fst).prodMk
        (measurable_const.mul measurable_snd)))
  have hH_mod_law : μ.map H_mod = (Gauge.turns r).planeLaw ⊤ := by
    have hpe := N25_2.planeLaw_eq (V := ⊤) top_nonempty (g := .turns r) hr hh_pin
    have hres_id : (fun ω => restrictDist (D := ⊤) ⊤ (h_pin ω)) = h_pin := by
      funext ω; exact N25_2Pin.fld_ext fun φ => by
        rw [restrictDist_apply]; congr 1; ext z; exact congrFun (coe_testIncl le_rfl φ) z
    rw [hres_id] at hpe
    have hmap_prod : (P₀.map h_pin).prod ν = μ.map (Prod.map h_pin id) := by
      rw [← Measure.map_prod_map _ _ hh_pin.measurable measurable_id, Measure.map_id]
    have hstep_m : Measurable (fun p : PlaneField × ℝ =>
        (Gauge.turns r).pin (shift p.1 (N25_2.period (Gauge.turns r) * p.2))) :=
      (N25_2Pin.measurable_pin_turns top_nonempty hr).comp
        (N25_2.measurable_shiftMap.comp (measurable_fst.prodMk (measurable_const.mul measurable_snd)))
    rw [hpe, hmap_prod, Measure.map_map hstep_m (hh_pin.measurable.prodMap measurable_id)]
    rfl
  -- Key identity: `G (H_mod p) = F (h_pin p.1)` for ALL `p`!
  have hGH : ∀ p : Ω₀ × ℝ, G (H_mod p) = F (h_pin p.1) := fun p => by
    dsimp only [H_mod, G]
    rw [N25_2Pin.pin_turns top_nonempty hr]
    unfold N25_2Pin.canon
    rw [N25_2Pin.shift_shift, N25_2Pin.pin_constants_shift top_nonempty]
    have hfix : Gauge.constants.pin (h_pin p.1) = h_pin p.1 := by
      dsimp only [h_pin]
      exact N25_2Pin.fld_ext fun φ => by
        rw [N25_2Pin.pin_constants_apply, N25_2Pin.pin_constants_apply,
          N25_2Pin.pin_constants_apply, N25_2Pin.mass_unitTest top_nonempty]
        ring
    rw [hfix]
  -- 1. `IsZBGFFExtOn V ⊤ (G ∘ H_mod) μ`, then transfer to `P` along `hH_mod_law.trans hh'law.symm`!
  have hExt_mod : IsZBGFFExtOn V ⊤ (fun p => G (H_mod p)) μ := by
    have hF_ext : IsZBGFFExtOn V ⊤ (fun ω => F (h_pin ω)) P₀ := by
      refine ⟨hFm.comp hh_pin.measurable, ?_, fun φ => ?_, fun φ ψ => ?_⟩
      · exact ((isGaussianProcess_zbExt_sumElim hh_pin V).comp_right
          (fun φ : TestC => Sum.inl φ)).congr fun φ => (hFae φ).symm
      · rw [integral_congr_ae (hFae φ)]; exact integral_zbExt hh_pin V φ
      · rw [covariance_congr_of_ae_eq (hFae φ) (hFae ψ),
          SupercriticalConformalCovariance.Markov.covariance_zbExt_general hh_pin hV]
    have hcomp : (fun p : Ω₀ × ℝ => F (h_pin p.1)) = (fun p : Ω₀ × ℝ => G (H_mod p)) :=
      funext fun p => (hGH p).symm
    have hfst : μ.map Prod.fst = P₀ := by rw [Measure.map_fst_prod, measure_univ, one_smul]
    have h0 := hF_ext.of_map_eq measurable_id measurable_fst (by rw [Measure.map_id, hfst]) (hFm.comp hh_pin.measurable)
    rwa [← hcomp]
  have hExt : IsZBGFFExtOn V ⊤ (fun ω => G (h' ω)) P :=
    hExt_mod.of_map_eq hH_mod_m hh'm (hH_mod_law.trans hh'law.symm) hGm
  -- 2. Vanishing off `closure V`
  have hOut : ∀ᵐ ω ∂P, restrictDist (outsideOpens V ⊤) (G (h' ω)) = 0 :=
    hExt.ae_restrictDist_outside_eq_zero
  -- 3. Independence of `G ∘ H_mod` and `(Gauge.turns r).pin ∘ (H_mod - G ∘ H_mod)` on `μ`, then transfer!
  have hInd_mod : IndepFun (fun p => G (H_mod p))
      (fun p => (Gauge.turns r).pin (H_mod p - G (H_mod p))) μ := by
    let Y₀ : Ω₀ → PlaneField := fun ω => Gauge.constants.pin (h_pin ω - F (h_pin ω))
    let a : Ω₀ → ℝ := fun ω => (h_pin ω - F (h_pin ω)) (unitTest ⊤) / r
    have hsub_m : Measurable (fun ω => h_pin ω - F (h_pin ω)) :=
      measurable_distOn_iff.2 fun φ =>
        ((measurable_distOn_apply φ).comp hh_pin.measurable).sub
          ((measurable_distOn_apply φ).comp (hFm.comp hh_pin.measurable))
    have hY₀_m : Measurable Y₀ := N25_2Pin.measurable_pin_constants.comp hsub_m
    have ha_m : Measurable a := ((measurable_distOn_apply (unitTest ⊤)).comp hsub_m).div_const r
    -- (3a) `F ∘ h_pin` and `Y₀` are independent on `P₀` (orthogonal Gaussian processes!)
    have hFY₀ : IndepFun (fun ω => F (h_pin ω)) Y₀ P₀ := by
      let mk0 (ψ : TestC) : TestC0 :=
        ⟨ψ - (mass ψ) • unitTest ⊤, by
          change ∫ z, (ψ z - mass ψ * unitTest ⊤ z) = 0
          rw [integral_sub (ψ.continuous.integrable_of_hasCompactSupport ψ.hasCompactSupport)
              (((unitTest ⊤).continuous.integrable_of_hasCompactSupport (unitTest ⊤).hasCompactSupport).const_mul _),
            integral_const_mul]
          have hu := N25_2Pin.mass_unitTest top_nonempty
          unfold mass at hu ⊢; rw [hu, mul_one, sub_self]⟩
      let W₁ : TestC → Lp ℝ 2 P₀ := fun φ => extVec hh_pin V ((V : Set ℂ).indicator φ)
      let W₂ : TestC → Lp ℝ 2 P₀ := fun ψ =>
        (memLp_pair hh_pin (mk0 ψ)).toLp (pairProc h_pin (mk0 ψ)) -
          extVec hh_pin V ((V : Set ℂ).indicator (mk0 ψ).1)
      have hW₁ : ∀ φ, W₁ φ ∈ gaussSpace (pairProc h_pin) (memLp_pair hh_pin) := fun φ =>
        extVec_mem_gaussSpace hh_pin V _
      have hW₂ : ∀ ψ, W₂ ψ ∈ gaussSpace (pairProc h_pin) (memLp_pair hh_pin) := fun ψ =>
        Submodule.sub_mem _ (toLp_mem_gaussSpace _ _) (extVec_mem_gaussSpace hh_pin V _)
      let Wsum : TestC ⊕ TestC → Lp ℝ 2 P₀ := Sum.elim W₁ W₂
      have hG := isGaussianProcess_of_mem_gaussSpace (gaussian_pairProc hh_pin)
        (centered_pairProc hh_pin) (memLp_pair hh_pin) Wsum (fun s => by cases s <;> simp [Wsum, hW₁, hW₂])
      have hG' : IsGaussianProcess
          (Sum.elim (fun φ => (W₁ φ : Ω₀ → ℝ)) (fun ψ => (W₂ ψ : Ω₀ → ℝ))) P₀ := by
        have he : (fun s => (Wsum s : Ω₀ → ℝ)) =
            Sum.elim (fun φ => (W₁ φ : Ω₀ → ℝ)) (fun ψ => (W₂ ψ : Ω₀ → ℝ)) := by
          funext s; cases s <;> rfl
        rwa [← he]
      have horth : ∀ φ ψ : TestC, ⟪W₁ φ, W₂ ψ⟫ = 0 := fun φ ψ => by
        change ⟪cmIso hh_pin V ⟨rieszFun V ((V : Set ℂ).indicator φ), rieszFun_mem V _⟩, W₂ ψ⟫ = 0
        refine (denseRange_gradLin V).induction_on
          ⟨rieszFun V ((V : Set ℂ).indicator φ), rieszFun_mem V _⟩
          (isClosed_eq ((cmIso hh_pin V).continuous.inner continuous_const)
            continuous_const) fun f => ?_
        dsimp only [W₂]
        rw [inner_sub_right]
        have h1 : ⟪cmIso hh_pin V (gradLin V f), (memLp_pair hh_pin (mk0 ψ)).toLp (pairProc h_pin (mk0 ψ))⟫ =
            ∫ z, (mk0 ψ).1 z * f.1 z :=
          LQGMetric.MarkovZB.inner_cmIso_gradLin hh_pin V f (mk0 ψ)
        have h2 : ⟪cmIso hh_pin V (gradLin V f), extVec hh_pin V ((V : Set ℂ).indicator (mk0 ψ).1)⟫ =
            ∫ z, (mk0 ψ).1 z * f.1 z := by
          by_cases hpos : 0 < dirichletEnergyOn V f.1
          · rw [extVec, LinearIsometry.inner_map_map, Submodule.coe_inner, real_inner_comm]
            exact SupercriticalConformalCovariance.Markov.inner_rieszFun_indicator_gradFeat hh_pin hV
              ⟨f.1, f.2, hpos⟩ (mk0 ψ).1 f.2
          · have h0 : gradLin V f = 0 := by
              have hn : ‖gradLin V f‖ ^ 2 = dirichletEnergyOn V f.1 :=
                norm_gradFeat_sq ((isDNSpace_zeroSpace _).smooth f f.2) ((isDNSpace_zeroSpace _).energy f f.2)
              exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 (le_antisymm (hn ▸ not_lt.1 hpos) (sq_nonneg _)))
            rw [h0, map_zero, inner_zero_left]
            have hf0 : ∀ z, f.1 z = 0 := by
              have := InteractingSLE.Sobolev.eq_zero_of_dirichletEnergyOn_eq_zero (D := V) f.2
                (le_antisymm (not_lt.1 hpos) (mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _)))
              exact fun z => congrFun this z
            simp [hf0]
        rw [h1, h2, sub_self]
      have hind := hG'.indepFun_of_covariance_eq_zero
        (fun _ => (Lp.aestronglyMeasurable _).aemeasurable)
        (fun _ => (Lp.aestronglyMeasurable _).aemeasurable) fun φ ψ => by
          rw [covariance_eq_inner _ (Lp.memLp _)
            (isCGauss_of_mem_gaussSpace (gaussian_pairProc hh_pin) (centered_pairProc hh_pin)
              (memLp_pair hh_pin) (hW₁ φ)).2, Lp.toLp_coeFn]
          exact horth φ ψ
      have hp := hind.process_congr
        (X' := fun (φ : TestC) ω => F (h_pin ω) φ)
        (Y' := fun (ψ : TestC) ω => Y₀ ω ψ)
        (fun φ => (zbExt_ae hh_pin V φ).symm.trans (hFae φ).symm)
        (fun ψ => by
          filter_upwards [Lp.coeFn_sub ((memLp_pair hh_pin (mk0 ψ)).toLp (pairProc h_pin (mk0 ψ)))
            (extVec hh_pin V ((V : Set ℂ).indicator (mk0 ψ).1)),
            (memLp_pair hh_pin (mk0 ψ)).coeFn_toLp, zbExt_ae hh_pin V (mk0 ψ).1, hFae (mk0 ψ).1] with ω h1 h2 h3 h4
          rw [h1, Pi.sub_apply, h2, ← h3, ← h4]
          change h_pin ω (mk0 ψ).1 - F (h_pin ω) (mk0 ψ).1 = Gauge.constants.pin (h_pin ω - F (h_pin ω)) ψ
          rw [N25_2Pin.pin_constants_apply (h_pin ω - F (h_pin ω)) ψ]
          have hsub1 : (h_pin ω - F (h_pin ω)) ψ = h_pin ω ψ - F (h_pin ω) ψ := rfl
          have hsub2 : (h_pin ω - F (h_pin ω)) (unitTest ⊤) =
              h_pin ω (unitTest ⊤) - F (h_pin ω) (unitTest ⊤) := rfl
          rw [hsub1, hsub2]
          dsimp only [mk0]
          simp only [map_sub, map_smul, smul_eq_mul]
          ring)
      rw [IndepFun_iff_Indep] at hp ⊢
      simp only [DistOn.measurableSpace, MeasurableSpace.comap_comp]
      exact hp
    -- (3b) Combine `IndepFun (F ∘ h_pin) Y₀ P₀` with `IndepFun Prod.fst (Int.fract (a ω + u)) μ`!
    let U_phase : Ω₀ × ℝ → ℝ := fun p => Int.fract (a p.1 + p.2)
    have hU_ind : IndepFun (fun p : Ω₀ × ℝ => (F (h_pin p.1), Y₀ p.1)) U_phase μ :=
      (indepFun_fst_fract_add P₀ ha_m).comp ((hFm.comp hh_pin.measurable).prodMk hY₀_m) measurable_id
    have hFY_μ : IndepFun (fun p : Ω₀ × ℝ => F (h_pin p.1)) (fun p : Ω₀ × ℝ => Y₀ p.1) μ := by
      have hfst : μ.map Prod.fst = P₀ := by rw [Measure.map_fst_prod, measure_univ, one_smul]
      exact indepFun_comp_of_map_eq measurable_id measurable_fst (by rw [Measure.map_id, hfst])
        (hFm.comp hh_pin.measurable) hY₀_m hFY₀
    have hF_YU : IndepFun (fun p : Ω₀ × ℝ => F (h_pin p.1)) (fun p : Ω₀ × ℝ => (Y₀ p.1, U_phase p)) μ := by
      have hF1m : Measurable (fun p : Ω₀ × ℝ => F (h_pin p.1)) := (hFm.comp hh_pin.measurable).comp measurable_fst
      have hY1m : Measurable (fun p : Ω₀ × ℝ => Y₀ p.1) := hY₀_m.comp measurable_fst
      have hUm : Measurable U_phase := measurable_fract.comp ((ha_m.comp measurable_fst).add measurable_snd)
      refine (indepFun_iff_map_prod_eq_prod_map_map hF1m.aemeasurable (hY1m.prodMk hUm).aemeasurable).2 ?_
      have h1 := (indepFun_iff_map_prod_eq_prod_map_map (hF1m.prodMk hY1m).aemeasurable hUm.aemeasurable).1 hU_ind
      have h2 := (indepFun_iff_map_prod_eq_prod_map_map hF1m.aemeasurable hY1m.aemeasurable).1 hFY_μ
      have h3 := (indepFun_iff_map_prod_eq_prod_map_map hY1m.aemeasurable hUm.aemeasurable).1
        (hU_ind.comp measurable_snd measurable_id)
      have hlhs : μ.map (fun p => (F (h_pin p.1), (Y₀ p.1, U_phase p))) =
          (μ.map (fun p => ((F (h_pin p.1), Y₀ p.1), U_phase p))).map MeasurableEquiv.prodAssoc := by
        rw [Measure.map_map MeasurableEquiv.prodAssoc.measurable ((hF1m.prodMk hY1m).prodMk hUm)]
        rfl
      rw [hlhs, h1, h2, h3, Measure.prodAssoc_prod]
    -- Now express `(Gauge.turns r).pin (H_mod p - G (H_mod p))` as a measurable function of `(Y₀ p.1, U_phase p)`!
    let recPin : PlaneField × ℝ → PlaneField := fun q => (Gauge.turns r).pin (shift q.1 (r * q.2))
    have hrecPin_m : Measurable recPin :=
      (N25_2Pin.measurable_pin_turns top_nonempty hr).comp
        (N25_2.measurable_shiftMap.comp (measurable_fst.prodMk (measurable_const.mul measurable_snd)))
    have hrec_eq : (fun p : Ω₀ × ℝ => (Gauge.turns r).pin (H_mod p - G (H_mod p))) =
        recPin ∘ fun p => (Y₀ p.1, U_phase p) := by
      funext p
      dsimp only [Function.comp_apply, recPin, Y₀, U_phase]
      rw [hGH p]
      set j₁ : ℤ := -⌊shift (h_pin p.1) (r * p.2) (unitTest ⊤) / r⌋
      set j₂ : ℤ := ⌊a p.1 + p.2⌋
      have hH_eq : H_mod p = shift (shift (h_pin p.1) (r * p.2)) ((j₁ : ℝ) * r) := by
        dsimp only [H_mod]
        rw [N25_2Pin.pin_turns top_nonempty hr]
        rfl
      rw [hH_eq]
      have h1 : shift (shift (h_pin p.1) (r * p.2)) ((j₁ : ℝ) * r) - F (h_pin p.1) =
          shift (shift (Gauge.constants.pin (h_pin p.1 - F (h_pin p.1))) (r * Int.fract (a p.1 + p.2))) (((j₁ + j₂ : ℤ) : ℝ) * r) := by
        refine N25_2Pin.fld_ext fun φ => ?_
        have hsubL : (shift (shift (h_pin p.1) (r * p.2)) ((j₁ : ℝ) * r) - F (h_pin p.1)) φ =
            shift (shift (h_pin p.1) (r * p.2)) ((j₁ : ℝ) * r) φ - F (h_pin p.1) φ := rfl
        have hsubR1 : (h_pin p.1 - F (h_pin p.1)) φ = h_pin p.1 φ - F (h_pin p.1) φ := rfl
        have hsubR2 : (h_pin p.1 - F (h_pin p.1)) (unitTest ⊤) =
            h_pin p.1 (unitTest ⊤) - F (h_pin p.1) (unitTest ⊤) := rfl
        rw [hsubL, N25_2Pin.shift_apply, N25_2Pin.shift_apply,
          N25_2Pin.shift_apply, N25_2Pin.shift_apply]
        conv_rhs => rw [N25_2Pin.pin_constants_apply]
        rw [hsubR1, hsubR2]
        have hfr : Int.fract (a p.1 + p.2) = a p.1 + p.2 - (j₂ : ℝ) := rfl
        have ha_mul : r * a p.1 = h_pin p.1 (unitTest ⊤) - F (h_pin p.1) (unitTest ⊤) := by
          dsimp only [a]; rw [hsubR2]; field_simp [hr.ne']
        rw [hfr, mul_sub, mul_add, ha_mul]
        push_cast
        ring
      rw [h1, N25_2Pin.pin_turns_shift top_nonempty hr]
    rw [show (fun p => G (H_mod p)) = fun p => F (h_pin p.1) from funext hGH, hrec_eq]
    exact hF_YU.comp measurable_id hrecPin_m
  have hInd : IndepFun (fun ω => G (h' ω)) (fun ω => (Gauge.turns r).pin (h' ω - G (h' ω))) P :=
    indepFun_comp_of_map_eq (F₁ := G) (F₂ := fun T : PlaneField => (Gauge.turns r).pin (T - G T))
      hH_mod_m hh'm (hH_mod_law.trans hh'law.symm) hGm
      ((N25_2Pin.measurable_pin_turns top_nonempty hr).comp
        (measurable_distOn_iff.2 fun φ =>
          (measurable_distOn_apply φ).sub ((measurable_distOn_apply φ).comp hGm)))
      hInd_mod
  -- 4. Harmonicity of `h' - G ∘ h'` on `V`
  have hHarm_mod : ∀ᵐ p ∂μ, HarmonicDist (H_mod p - G (H_mod p)) (points V) := by
    have hkey : ∀ j : ℕ × ℕ, ∀ᵐ ω ∂P₀,
        restrictDist V (h_pin ω - F (h_pin ω)) (cmTestOn (toZs (distGen V j))) = 0 := fun j => by
      set f := toZs (distGen V j)
      have e : extC V (cmTestOn f) = cmTest (zsTest f.2) := by
        ext z; rw [coe_extC]; rfl
      filter_upwards [hFae (cmTest (zsTest f.2)), zbExt_ae_eq_zbProc hh_pin (cmTestOn f),
        zbProc_cmTestOn_ae hh_pin hV f] with ω h1 h2 h3
      rw [restrictDist_apply, ContinuousLinearMap.sub_apply]
      have hT : testIncl V ⊤ (cmTestOn f) = cmTest (zsTest f.2) := by
        ext z; rw [coe_testIncl le_top]; rfl
      rw [hT, h1, ← e, h2, h3, e, sub_self]
    have hprod_ae : ∀ᵐ p ∂μ, ∀ j : ℕ × ℕ,
        restrictDist V (h_pin p.1 - F (h_pin p.1)) (cmTestOn (toZs (distGen V j))) = 0 := by
      have hfst : μ.map Prod.fst = P₀ := by rw [Measure.map_fst_prod, measure_univ, one_smul]
      exact ae_of_ae_map
        (p := fun ω : Ω₀ => ∀ j : ℕ × ℕ,
          restrictDist V (h_pin ω - F (h_pin ω)) (cmTestOn (toZs (distGen V j))) = 0)
        measurable_fst.aemeasurable (hfst.symm ▸ ae_all_iff.2 hkey)
    filter_upwards [hprod_ae] with p hp
    -- `H_mod p - G (H_mod p) = shift (h_pin p.1 - F (h_pin p.1)) c` for a constant `c`,
    -- and shifting by a constant preserves harmonicity on `V`!
    obtain ⟨g, hg, hgrep⟩ := exists_harmonic_of_distGen (restrictDist V (h_pin p.1 - F (h_pin p.1))) hp
    set c : ℝ := r * p.2 + ((-⌊shift (h_pin p.1) (r * p.2) (unitTest ⊤) / r⌋ : ℤ) : ℝ) * r
    refine ⟨fun z => g z + c, fun z hz => (hg z hz).add (InnerProductSpace.harmonicAt_const c), fun φ hφV => ?_⟩
    let φV : TestOn V := ⟨φ, φ.contDiff, φ.hasCompactSupport, hφV⟩
    have hφ_eq : testIncl V ⊤ φV = φ := by ext z; exact congrFun (coe_testIncl le_top φV) z
    have hshift_eq : H_mod p - G (H_mod p) = shift (h_pin p.1 - F (h_pin p.1)) c := by
      dsimp only [H_mod, c]
      rw [hGH p, N25_2Pin.pin_turns top_nonempty hr]
      unfold N25_2Pin.canon
      exact N25_2Pin.fld_ext fun ψ => by
        simp only [ContinuousLinearMap.sub_apply, N25_2Pin.shift_apply]; ring
    rw [hshift_eq, N25_2Pin.shift_apply, ← hφ_eq, ← restrictDist_apply V, hgrep φV]
    have hint1 : Integrable (fun z => g z * φV z) :=
      N25_2.integrable_mul_test (N25_2.continuousOn_of_harmonic hg) φV
    have hint2 : Integrable (fun z => c * (testIncl V ⊤ φV) z) :=
      ((testIncl V ⊤ φV).continuous.integrable_of_hasCompactSupport (testIncl V ⊤ φV).hasCompactSupport).const_mul c
    have hfun : (fun z => (g z + c) * (testIncl V ⊤ φV) z) = fun z => g z * φV z + c * (testIncl V ⊤ φV) z :=
      funext fun z => by rw [congrFun (coe_testIncl le_top φV) z]; ring
    rw [hfun, integral_add hint1 hint2, integral_const_mul]
    rfl
  have hHarm : ∀ᵐ ω ∂P, HarmonicDist (h' ω - G (h' ω)) (points V) := by
    -- Transfer along equal laws via the countable Laplacian-annihilation characterization!
    have hkeyP : ∀ j : ℕ × ℕ, ∀ᵐ ω ∂P,
        restrictDist V (h' ω - G (h' ω)) (cmTestOn (toZs (distGen V j))) = 0 := fun j => by
      have hΦ : Measurable fun T : PlaneField =>
          restrictDist V (T - G T) (cmTestOn (toZs (distGen V j))) :=
        (measurable_distOn_apply _).comp ((measurable_restrictDist V).comp
          (measurable_distOn_iff.2 fun ψ =>
            (measurable_distOn_apply ψ).sub ((measurable_distOn_apply ψ).comp hGm)))
      refine ae_of_map_eq hH_mod_m hh'm (hH_mod_law.trans hh'law.symm)
        (measurableSet_eq_fun hΦ measurable_const) ?_
      filter_upwards [hHarm_mod] with p ⟨g, hg, hrep⟩
      rw [restrictDist_apply, hrep (testIncl V ⊤ (cmTestOn (toZs (distGen V j))))
        (by rw [show ((testIncl V ⊤ (cmTestOn (toZs (distGen V j))) : TestC) : ℂ → ℝ) =
              cmTestOn (toZs (distGen V j)) from coe_testIncl le_top _]; exact (cmTestOn _).tsupport_subset)]
      let f := toZs (distGen V j)
      have hcm_eq : ((testIncl V ⊤ (cmTestOn f) : TestC) : ℂ → ℝ) =
          fun z => -(2 * Real.pi)⁻¹ * Laplacian.laplacian f.1 z := funext fun z => by
        rw [congrFun (coe_testIncl le_top (cmTestOn f)) z, cmTestOn_apply, cmTest_apply]; rfl
      rw [hcm_eq]
      have hpull : (fun z => g z * (-(2 * Real.pi)⁻¹ * Laplacian.laplacian f.1 z)) =
          fun z => -(2 * Real.pi)⁻¹ * (g z * Laplacian.laplacian f.1 z) := by
        funext z; ring
      rw [hpull, integral_const_mul,
        LQGMetric.HarmLoc.integral_mul_laplacian_of_harmonic V.isOpen hg
          (f.2.1.of_le (by norm_num)) f.2.2.1 f.2.2.2,
        mul_zero]
    filter_upwards [ae_all_iff.2 hkeyP] with ω hω
    obtain ⟨g, hg, hrep⟩ := exists_harmonic_of_distGen (restrictDist V (h' ω - G (h' ω))) hω
    refine ⟨g, hg, fun φ hφV => ?_⟩
    let φV : TestOn V := ⟨φ, φ.contDiff, φ.hasCompactSupport, hφV⟩
    have hφ_eq : testIncl V ⊤ φV = φ := by ext z; exact congrFun (coe_testIncl le_top φV) z
    rw [← hφ_eq, ← restrictDist_apply V, hrep φV]
    congr 1; funext z; exact congrArg (g z * ·) (congrFun (coe_testIncl le_top φV) z).symm
  exact ⟨hExt, hOut, hInd, hHarm⟩

/-- Any field with law `(Gauge.turns r).planeLaw ⊤` (`r > 0`) is a whole-plane GFF (`IsWholePlaneGFF`). -/
theorem isWholePlaneGFF_of_turnsLaw {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {r : ℝ} (hr : 0 < r) {h : Ω → PlaneField}
    (hh : HasLawOn P h ((Gauge.turns r).planeLaw ⊤)) :
    IsWholePlaneGFF (hh.1.mk h) P := by
  obtain ⟨Ω₀, _, P₀, h₀, hP₀, hh₀⟩ := GFFExist.exists_wholePlaneGFF
  letI := hP₀
  let h_pin : Ω₀ → PlaneField := fun ω => Gauge.constants.pin (h₀ ω)
  have hh_pin : IsWholePlaneGFF h_pin P₀ := by
    have heq : h_pin = fun ω => LQGMetric.addConst (h₀ ω) (-(h₀ ω (unitTest ⊤))) := by
      funext ω
      exact N25_2Pin.fld_ext fun φ => by
        rw [N25_2Pin.pin_constants_apply, GFFInv.addConst_apply]; unfold mass; ring
    rw [heq]
    exact hh₀.addConst ((measurable_distOn_apply (unitTest ⊤)).comp hh₀.measurable).neg
  let ν : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  haveI : IsProbabilityMeasure ν := N25_2.isProb_unif
  let μ := P₀.prod ν
  let H_mod : Ω₀ × ℝ → PlaneField := fun p => (Gauge.turns r).pin (shift (h_pin p.1) (r * p.2))
  have hH_mod_m : Measurable H_mod :=
    (N25_2Pin.measurable_pin_turns top_nonempty hr).comp
      (N25_2.measurable_shiftMap.comp ((hh_pin.measurable.comp measurable_fst).prodMk
        (measurable_const.mul measurable_snd)))
  have hH_mod_law : μ.map H_mod = (Gauge.turns r).planeLaw ⊤ := by
    have hpe := N25_2.planeLaw_eq (V := ⊤) top_nonempty (g := .turns r) hr hh_pin
    have hres_id : (fun ω => restrictDist (D := ⊤) ⊤ (h_pin ω)) = h_pin := by
      funext ω; exact N25_2Pin.fld_ext fun φ => by
        rw [restrictDist_apply]; congr 1; ext z; exact congrFun (coe_testIncl le_rfl φ) z
    rw [hres_id] at hpe
    have hmap_prod : (P₀.map h_pin).prod ν = μ.map (Prod.map h_pin id) := by
      rw [← Measure.map_prod_map _ _ hh_pin.measurable measurable_id, Measure.map_id]
    have hstep_m : Measurable (fun p : PlaneField × ℝ =>
        (Gauge.turns r).pin (shift p.1 (N25_2.period (Gauge.turns r) * p.2))) :=
      (N25_2Pin.measurable_pin_turns top_nonempty hr).comp
        (N25_2.measurable_shiftMap.comp (measurable_fst.prodMk (measurable_const.mul measurable_snd)))
    rw [hpe, hmap_prod, Measure.map_map hstep_m (hh_pin.measurable.prodMap measurable_id)]
    rfl
  let h' := hh.1.mk h
  have hh'm : Measurable h' := hh.1.measurable_mk
  have hh'law : P.map h' = μ.map H_mod := by
    rw [← Measure.map_congr hh.1.ae_eq_mk, hh.2, hH_mod_law]
  -- `H_mod` has the exact same mean-zero pairings as `h_pin ∘ Prod.fst`!
  have hH_wp : IsWholePlaneGFF H_mod μ := by
    have hpair : ∀ χ : TestC0, ∀ p : Ω₀ × ℝ, H_mod p χ.1 = h_pin p.1 χ.1 := fun χ p => by
      dsimp only [H_mod]
      rw [N25_2Pin.pin_turns top_nonempty hr]
      unfold N25_2Pin.canon
      rw [N25_2Pin.shift_apply, N25_2Pin.shift_apply]
      have hm0 : mass χ.1 = 0 := χ.2
      rw [hm0]; ring
    have hfst : μ.map Prod.fst = P₀ := by rw [Measure.map_fst_prod, measure_univ, one_smul]
    refine ⟨hH_mod_m, ?_, fun χ => ?_, fun χ ψ => ?_⟩
    · rw [show (fun (χ : TestC0) p => H_mod p χ.1) = fun (χ : TestC0) p => h_pin (Prod.fst p) χ.1 from
        funext fun χ => funext fun p => hpair χ p]
      exact isGaussianProcess_of_map_eq measurable_id measurable_fst (by rw [Measure.map_id, hfst])
        (fun (χ : TestC0) => (measurable_distOn_apply χ.1).comp hh_pin.measurable) hh_pin.gaussian
    · have he : (fun p : Ω₀ × ℝ => H_mod p χ.1) = ((fun h : PlaneField => h χ.1) ∘ h_pin) ∘ Prod.fst := funext (hpair χ)
      rw [he]
      change ∫ p, ((fun h : PlaneField => h χ.1) ∘ h_pin) (Prod.fst p) ∂μ = 0
      rw [← integral_map measurable_fst.aemeasurable
        ((measurable_distOn_apply χ.1).comp hh_pin.measurable).aestronglyMeasurable, hfst]
      exact hh_pin.centered χ
    · have he1 : (fun p : Ω₀ × ℝ => H_mod p χ.1) = ((fun h : PlaneField => h χ.1) ∘ h_pin) ∘ Prod.fst := funext (hpair χ)
      have he2 : (fun p : Ω₀ × ℝ => H_mod p ψ.1) = ((fun h : PlaneField => h ψ.1) ∘ h_pin) ∘ Prod.fst := funext (hpair ψ)
      rw [he1, he2, ← covariance_map
        ((measurable_distOn_apply χ.1).comp hh_pin.measurable).aestronglyMeasurable
        ((measurable_distOn_apply ψ.1).comp hh_pin.measurable).aestronglyMeasurable
        measurable_fst.aemeasurable, hfst]
      exact hh_pin.covariance_eq χ ψ
  refine ⟨hh'm, ?_, fun χ => ?_, fun χ ψ => ?_⟩
  · exact isGaussianProcess_of_map_eq hH_mod_m hh'm hh'law.symm (fun (χ : TestC0) => measurable_distOn_apply χ.1) hH_wp.gaussian
  · change ∫ ω, (fun T : PlaneField => T χ.1) (h' ω) ∂P = 0
    rw [← integral_map hh'm.aemeasurable (measurable_distOn_apply χ.1).aestronglyMeasurable,
      hh'law, integral_map hH_mod_m.aemeasurable (measurable_distOn_apply χ.1).aestronglyMeasurable]
    exact hH_wp.centered χ
  · change cov[(fun T : PlaneField => T χ.1) ∘ h', (fun T : PlaneField => T ψ.1) ∘ h'; P] = logCov χ.1 ψ.1
    rw [← covariance_map (measurable_distOn_apply χ.1).aestronglyMeasurable
      (measurable_distOn_apply ψ.1).aestronglyMeasurable hh'm.aemeasurable, hh'law,
      covariance_map (measurable_distOn_apply χ.1).aestronglyMeasurable
      (measurable_distOn_apply ψ.1).aestronglyMeasurable hH_mod_m.aemeasurable]
    exact hH_wp.covariance_eq χ ψ

/-- **Whole-plane germ cutoff inclusion (`H_m ≤ G_{m-1}`)**:
When `thickening ε Vᶜ ⊆ O` and `O` contains a nonempty open `O'` disjoint from `closure V`,
for `h` with law `(Gauge.turns r).planeLaw ⊤` and any Markov decomposition `X = G_V ∘ h`:
every pairing `(Gauge.turns r).pin (h' ω - X ω) φ` is `readSigma P ((Gauge.turns r).localize O ∘ h')`-measurable! -/
theorem plane_markovCompl_measurable_of_thickening {Ω : Type} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {r : ℝ} (hr : 0 < r)
    {V O O' : Window} (hV : ZBAdmissible V) {ε : ℝ} (hε : 0 < ε)
    (hThick : thickening ε (points V)ᶜ ⊆ points O)
    (hO'_ne : (points O').Nonempty) (hO'_O : O' ≤ O)
    (hO'_V : Disjoint (points O') (closure (points V)))
    {h : Ω → PlaneField} (hh : HasLawOn P h ((Gauge.turns r).planeLaw ⊤))
    {X : Ω → PlaneField}
    (hExt : IsZBGFFExtOn V ⊤ X P)
    (hOut : ∀ᵐ ω ∂P, restrictDist (outsideOpens V ⊤) (X ω) = 0)
    (hInd : IndepFun X (fun ω => (Gauge.turns r).pin (hh.1.mk h ω - X ω)) P)
    (hHarm : ∀ᵐ ω ∂P, HarmonicDist (hh.1.mk h ω - X ω) (points V)) :
    ∀ φ : PlaneTest, ∃ Y : Ω → ℝ,
      Measurable[readSigma P (fun ω => (Gauge.turns r).localize O (hh.1.mk h ω))] Y ∧
      (fun ω => (Gauge.turns r).pin (hh.1.mk h ω - X ω) φ) =ᵐ[P] Y := by
  let h' := hh.1.mk h
  have hh' : IsWholePlaneGFF h' P := isWholePlaneGFF_of_turnsLaw hr hh
  have hO_ne : (points O).Nonempty := hO'_ne.mono hO'_O
  let h_loc : Ω → Fld O := fun ω => (Gauge.turns r).localize O (h' ω)
  have hh_loc_m : Measurable h_loc :=
    (N25_2Pin.measurable_pin_turns hO_ne hr).comp ((N25_2.measurable_restrictField le_top).comp hh'.measurable)
  let M : Ω → PlaneField := fun ω => h' ω - X ω
  have hM_m : Measurable M :=
    measurable_distOn_iff.2 fun φ =>
      ((measurable_distOn_apply φ).comp hh'.measurable).sub
        ((measurable_distOn_apply φ).comp hExt.measurable)
  -- Step 1: Every `w ∈ germSpan hh' (points O)` has a `readSigma P h_loc`-measurable version!
  have hgerm_meas : ∀ w : Lp ℝ 2 P, w ∈ germSpan hh' (points O) →
      ∃ Y : Ω → ℝ, Measurable[readSigma P h_loc] Y ∧ (w : Ω → ℝ) =ᵐ[P] Y := fun w hw => by
    have hS_sub : germSpan hh' (points O) ≤
        {u : Lp ℝ 2 P | ∃ Y : Ω → ℝ, Measurable[readSigma P h_loc] Y ∧ (u : Ω → ℝ) =ᵐ[P] Y} := by
      let sub : Submodule ℝ (Lp ℝ 2 P) :=
        { carrier := {u | ∃ Y, Measurable[readSigma P h_loc] Y ∧ (u : Ω → ℝ) =ᵐ[P] Y}
          add_mem' := by
            rintro u v ⟨Y₁, hY₁, h1⟩ ⟨Y₂, hY₂, h2⟩
            refine ⟨Y₁ + Y₂, ?_, (Lp.coeFn_add u v).trans ?_⟩
            · letI : MeasurableSpace Ω := readSigma P h_loc
              exact hY₁.add hY₂
            · filter_upwards [h1, h2] with ω ha hb; simp [ha, hb]
          zero_mem' := ⟨0, by letI : MeasurableSpace Ω := readSigma P h_loc; exact measurable_const,
            Lp.coeFn_zero ℝ 2 P⟩
          smul_mem' := by
            rintro c u ⟨Y, hY, h1⟩
            refine ⟨fun ω => c * Y ω, ?_, (Lp.coeFn_smul c u).trans ?_⟩
            · letI : MeasurableSpace Ω := readSigma P h_loc
              exact hY.const_mul c
            · filter_upwards [h1] with ω ha; simp [ha] }
      have hsub_closed : IsClosed (sub : Set (Lp ℝ 2 P)) := by
        rw [← isSeqClosed_iff_isClosed]
        intro seq l hseq hlim
        choose Y hYm hYe using hseq
        have hsubseq := tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num)
          (fun n => Lp.aestronglyMeasurable (seq n)) (Lp.aestronglyMeasurable l)
          (by simpa [Lp.tendsto_Lp_iff_tendsto_eLpNorm'] using hlim)
        obtain ⟨ns, _, hae⟩ := hsubseq.exists_seq_tendsto_ae
        refine ⟨fun ω => limsup (fun k => Y (ns k) ω) atTop, ?_, ?_⟩
        · letI : MeasurableSpace Ω := readSigma P h_loc
          exact Measurable.limsup (fun k => hYm (ns k))
        · filter_upwards [hae, ae_all_iff.2 fun k => hYe (ns k)] with ω hlimω heqω
          have hlimY : Tendsto (fun k => Y (ns k) ω) atTop (𝓝 ((l : Ω → ℝ) ω)) := by
            refine hlimω.congr fun k => heqω k
          exact hlimY.limsup_eq.symm
      -- Now show every generator `pairProc h' χ` with `tsupport χ ⊆ points O` lies in `sub`!
      have hgen : ∀ χ : TestC0, tsupport (χ.1 : ℂ → ℝ) ⊆ points O →
          (memLp_pair hh' χ).toLp (pairProc h' χ) ∈ sub := fun χ hχO => by
        let χO : TestOn O := ⟨χ.1, χ.1.contDiff, χ.1.hasCompactSupport, hχO⟩
        have heq_loc : ∀ ω, pairProc h' χ ω = h_loc ω χO := fun ω => by
          change h' ω χ.1 = (Gauge.turns r).pin (restrictField O (h' ω)) χO
          rw [N25_2Pin.pin_turns hO_ne hr]
          unfold N25_2Pin.canon
          rw [N25_2Pin.shift_apply, N25_2.restrictField_eq le_top, restrictDist_apply]
          have hmass : mass χO = 0 := χ.2
          rw [hmass, mul_zero, add_zero]
          congr 1; ext z; exact (congrFun (coe_testIncl le_top χO) z).symm
        refine ⟨fun ω => h_loc ω χO, ?_, ?_⟩
        · have hrl := measurable_readSigma (P := P) hh_loc_m
          letI : MeasurableSpace Ω := readSigma P h_loc
          exact (measurable_distOn_apply χO).comp hrl
        · filter_upwards [(memLp_pair hh' χ).coeFn_toLp] with ω h1
          rw [h1, heq_loc ω]
      have hle : germSpan hh' (points O) ≤ sub := by
        unfold germSpan
        intro u hu
        refine closure_minimal ?_ hsub_closed hu
        have hsp : Submodule.span ℝ ((fun χ : TestC0 => (memLp_pair hh' χ).toLp (pairProc h' χ)) ''
            {χ : TestC0 | tsupport (χ.1 : ℂ → ℝ) ⊆ points O}) ≤ sub := by
          rw [Submodule.span_le]
          rintro _ ⟨χ, hχ, rfl⟩
          exact hgen χ hχ
        exact hsp
      exact fun u hu => hle hu
    exact hS_sub hw
  -- Step 2: Pick a ball `closedBall z₀ ρ ⊆ O'`, so `sphere z₀ ρ ⊆ O' ⊆ Vᶜ`, and apply `mem_range_cmIso_of_orth_unbdd`
  -- to `haff = affineComp ρ z₀ h'`!
  obtain ⟨z₀, hz₀⟩ := hO'_ne
  obtain ⟨ρ₀, hρ₀, hball₀⟩ := Metric.isOpen_iff.1 O'.isOpen z₀ hz₀
  set ρ : ℝ := ρ₀ / 2
  have hρ : 0 < ρ := by positivity
  have hsphere_sub : sphere z₀ ρ ⊆ points O' := fun z hz =>
    hball₀ (by rw [Metric.mem_ball, mem_sphere.1 hz]; dsimp only [ρ]; linarith)
  have hV_disj_sphere : Disjoint (points V) (sphere z₀ ρ) :=
    Set.disjoint_left.2 fun z hzV hzs =>
      Set.disjoint_left.1 hO'_V (hsphere_sub hzs) (subset_closure hzV)
  -- Define affine rescaled open `Vaff = {w | ρ * w + z₀ ∈ V}` and rescaled field `haff = affineComp ρ z₀ ∘ h'`
  let aff : ℂ → ℂ := fun w => (ρ : ℂ) * w + z₀
  have haff_cont : Continuous aff := (continuous_const.mul continuous_id).add continuous_const
  let Vaff : Opens ℂ := ⟨aff ⁻¹' (points V), V.isOpen.preimage haff_cont⟩
  have hVaff_disj : Disjoint (Vaff : Set ℂ) (sphere 0 1) := by
    refine Set.disjoint_left.2 fun w hwV hws => ?_
    have hmem : aff w ∈ sphere z₀ ρ := by
      rw [mem_sphere_iff_norm, sub_zero] at hws
      rw [mem_sphere_iff_norm]
      simp only [aff, add_sub_cancel_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hρ, hws, mul_one]
    exact Set.disjoint_left.1 hV_disj_sphere hwV hmem
  let haff : Ω → PlaneField := fun ω => LQGMetric.affineComp ρ z₀ (h' ω)
  have hhaff : IsWholePlaneGFF haff P := hh'.affineComp hρ z₀
  have hgerm_aff_sub : germSpan hhaff (nbhdO (ε / ρ) (Vaff : Set ℂ)ᶜ) ≤ germSpan hh' (points O) := by
    unfold germSpan
    intro u hu
    refine closure_minimal ?_ (Submodule.isClosed_topologicalClosure _) hu
    have hsp : Submodule.span ℝ ((fun χ : TestC0 => (memLp_pair hhaff χ).toLp (pairProc haff χ)) ''
        {χ : TestC0 | tsupport (χ.1 : ℂ → ℝ) ⊆ nbhdO (ε / ρ) (Vaff : Set ℂ)ᶜ}) ≤ germSpan hh' (points O) := by
      rw [Submodule.span_le]
      rintro _ ⟨χ, hχ, rfl⟩
      let ψ := GFFInv.pull0 ρ z₀ hρ χ
      have hψ_supp : tsupport (ψ.1 : ℂ → ℝ) ⊆ points O := by
        have haff_inv : Continuous (fun x : ℂ => (x - z₀) / (ρ : ℂ)) :=
          (continuous_id.sub continuous_const).div_const _
        have hsub : tsupport (ψ.1 : ℂ → ℝ) ⊆ (fun x : ℂ => (x - z₀) / (ρ : ℂ)) ⁻¹' tsupport (χ.1 : ℂ → ℝ) := by
          refine closure_minimal (fun x hx => ?_) ((isClosed_tsupport _).preimage haff_inv)
          rw [Function.mem_support] at hx
          have hval : ψ.1 x = χ.1 ((x - z₀) / (ρ : ℂ)) := testAffinePull_apply ρ z₀ hρ.ne' χ.1 x
          rw [hval] at hx
          exact subset_tsupport _ hx
        intro x hx
        have hmem : (x - z₀) / (ρ : ℂ) ∈ nbhdO (ε / ρ) (Vaff : Set ℂ)ᶜ := hχ (hsub hx)
        obtain ⟨y, hyVc, hdist⟩ := Metric.mem_thickening_iff.1 hmem
        refine hThick (Metric.mem_thickening_iff.2 ⟨aff y, hyVc, ?_⟩)
        have hsub_eq : x - aff y = (ρ : ℂ) * ((x - z₀) / (ρ : ℂ) - y) := by
          have hρc : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
          dsimp only [aff]; field_simp [hρc]; ring
        rw [dist_eq_norm, hsub_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ]
        rw [dist_eq_norm] at hdist
        calc ρ * ‖(x - z₀) / (ρ : ℂ) - y‖ < ρ * (ε / ρ) := mul_lt_mul_of_pos_left hdist hρ
          _ = ε := mul_div_cancel₀ ε hρ.ne'
      -- Rewrite `pairProc haff χ = (ρ^2)⁻¹ • pairProc h' ψ`!
      have hpair_eq : (memLp_pair hhaff χ).toLp (pairProc haff χ) =
          (ρ ^ 2)⁻¹ • (memLp_pair hh' ψ).toLp (pairProc h' ψ) := by
        rw [← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ (Eventually.of_forall fun ω => rfl)
      dsimp only
      rw [hpair_eq]
      exact Submodule.smul_mem _ _ (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨ψ, hψ_supp, rfl⟩))
    exact hsp
  -- Step 3: Show `M ω χ.1` (for mean-zero `χ : TestC0`) is in `germSpan hh' (points O)`!
  have hM_mem_O : ∀ χ : TestC0,
      ∃ Y : Ω → ℝ, Measurable[readSigma P h_loc] Y ∧ (fun ω => M ω χ.1) =ᵐ[P] Y := fun χ => by
    have hmem_h : MemLp (pairProc h' χ) 2 P := memLp_pair hh' χ
    have hmem_X : MemLp (fun ω => X ω χ.1) 2 P :=
      (hExt.gaussian.hasGaussianLaw_eval χ.1).memLp_two
    have hmem_M : MemLp (fun ω => M ω χ.1) 2 P := by
      have he : (fun ω => M ω χ.1) = (pairProc h' χ) - (fun ω => X ω χ.1) := by
        funext ω; simp [M, pairProc]
      rw [he]; exact hmem_h.sub hmem_X
    let W_h : Lp ℝ 2 P := hmem_h.toLp _
    let W_X : Lp ℝ 2 P := hmem_X.toLp _
    let W_M : Lp ℝ 2 P := hmem_M.toLp _
    let P_V : Lp ℝ 2 P := extVec hh' V ((V : Set ℂ).indicator χ.1)
    let Q_V : Lp ℝ 2 P := W_h - P_V
    have hWh_split : W_h = W_M + W_X := by
      rw [← MemLp.toLp_add]
      refine MemLp.toLp_congr _ _ (Eventually.of_forall fun ω => ?_)
      change h' ω χ.1 = (h' ω - X ω) χ.1 + X ω χ.1
      simp
    have hM_pin : ∀ (ψ : TestC0) (ω : Ω), M ω ψ.1 = (Gauge.turns r).pin (M ω) ψ.1 := fun ψ ω => by
      rw [N25_2Pin.pin_turns top_nonempty hr]
      unfold N25_2Pin.canon
      rw [N25_2Pin.shift_apply]
      have hm0 : mass ψ.1 = 0 := ψ.2
      rw [hm0, mul_zero, add_zero]
    have hM_ind_X : ∀ φ : PlaneTest, ⟪W_M, (hExt.gaussian.hasGaussianLaw_eval φ).memLp_two.toLp (fun ω => X ω φ)⟫ = 0 := fun φ => by
      rw [L2.inner_def]
      have hmul : (fun ω => ⟪(W_M : Ω → ℝ) ω, (((hExt.gaussian.hasGaussianLaw_eval φ).memLp_two.toLp (fun ω => X ω φ)) : Ω → ℝ) ω⟫) =ᵐ[P]
          (fun ω => (Gauge.turns r).pin (M ω) χ.1) * (fun ω => X ω φ) := by
        filter_upwards [hmem_M.coeFn_toLp, (hExt.gaussian.hasGaussianLaw_eval φ).memLp_two.coeFn_toLp] with ω h1 h2
        rw [h1, h2, hM_pin χ ω, RCLike.inner_apply, conj_trivial, mul_comm]; rfl
      rw [integral_congr_ae hmul]
      have hind : IndepFun (fun ω => (Gauge.turns r).pin (M ω) χ.1) (fun ω => X ω φ) P :=
        hInd.symm.comp (measurable_distOn_apply χ.1) (measurable_distOn_apply φ)
      rw [hind.integral_mul_eq_mul_integral
          ((measurable_distOn_apply χ.1).comp ((N25_2Pin.measurable_pin_turns top_nonempty hr).comp hM_m)).aestronglyMeasurable
          ((measurable_distOn_apply φ).comp hExt.measurable).aestronglyMeasurable,
        hExt.centered φ, mul_zero]
    have hMX : ⟪W_M, W_X⟫ = 0 := hM_ind_X χ.1
    have hM_orth_cm : ∀ v : gradClosure (V : Set ℂ) (zeroSpace (V : Set ℂ)), ⟪W_M, cmIso hh' V v⟫ = 0 := fun v => by
      refine (denseRange_gradLin V).induction_on v
        (isClosed_eq (continuous_const.inner (cmIso hh' V).continuous) continuous_const) fun f => ?_
      rw [cmIso_gradLin]
      have hharm0 : ∀ᵐ ω ∂P, M ω (cmTest (zsTest f.2)) = 0 := by
        filter_upwards [hHarm] with ω ⟨g, hg, hrep⟩
        have hsupp : tsupport (cmTest (zsTest f.2) : ℂ → ℝ) ⊆ points V :=
          (tsupport_cmTest_subset f.2).trans f.2.2.2
        rw [hrep (cmTest (zsTest f.2)) hsupp]
        have hcm_eq : (cmTest (zsTest f.2) : ℂ → ℝ) = fun z => -(2 * Real.pi)⁻¹ * Laplacian.laplacian f.1 z :=
          funext fun z => cmTest_apply _ z
        rw [hcm_eq]
        have hpull : (fun z => g z * (-(2 * Real.pi)⁻¹ * Laplacian.laplacian f.1 z)) =
            fun z => -(2 * Real.pi)⁻¹ * (g z * Laplacian.laplacian f.1 z) := by
          funext z; ring
        rw [hpull, integral_const_mul,
          LQGMetric.HarmLoc.integral_mul_laplacian_of_harmonic V.isOpen hg
            (f.2.1.of_le (by norm_num)) f.2.2.1 f.2.2.2,
          mul_zero]
      have hXeq : (cmLin hh' V f : Lp ℝ 2 P) =
          (hExt.gaussian.hasGaussianLaw_eval (cmTest (zsTest f.2))).memLp_two.toLp
            (fun ω => X ω (cmTest (zsTest f.2))) := by
        change (memLp_pair hh' (cmTest0 (zsTest f.2))).toLp _ = _
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [hharm0] with ω hω
        change h' ω (cmTest (zsTest f.2)) = X ω (cmTest (zsTest f.2))
        have : h' ω (cmTest (zsTest f.2)) - X ω (cmTest (zsTest f.2)) = 0 := hω
        linarith
      rw [hXeq]
      exact hM_ind_X (cmTest (zsTest f.2))
    have hMPV : ⟪W_M, P_V⟫ = 0 := hM_orth_cm _
    have hQPV : ⟪Q_V, P_V⟫ = 0 := by
      have hQ_orth : ∀ v : gradClosure (V : Set ℂ) (zeroSpace (V : Set ℂ)), ⟪cmIso hh' V v, Q_V⟫ = 0 := fun v => by
        refine (denseRange_gradLin V).induction_on v
          (isClosed_eq ((cmIso hh' V).continuous.inner continuous_const) continuous_const) fun f => ?_
        dsimp only [Q_V]
        rw [inner_sub_right]
        have h1 : ⟪cmIso hh' V (gradLin V f), W_h⟫ = ∫ z, χ.1 z * f.1 z :=
          LQGMetric.MarkovZB.inner_cmIso_gradLin hh' V f χ
        have h2 : ⟪cmIso hh' V (gradLin V f), P_V⟫ = ∫ z, χ.1 z * f.1 z := by
          by_cases hpos : 0 < dirichletEnergyOn V f.1
          · dsimp only [P_V, extVec]
            rw [LinearIsometry.inner_map_map, Submodule.coe_inner, real_inner_comm]
            exact SupercriticalConformalCovariance.Markov.inner_rieszFun_indicator_gradFeat hh' hV
              ⟨f.1, f.2, hpos⟩ χ.1 f.2
          · have h0 : gradLin V f = 0 := by
              have hn : ‖gradLin V f‖ ^ 2 = dirichletEnergyOn V f.1 :=
                norm_gradFeat_sq ((isDNSpace_zeroSpace _).smooth f f.2) ((isDNSpace_zeroSpace _).energy f f.2)
              exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 (le_antisymm (hn ▸ not_lt.1 hpos) (sq_nonneg _)))
            rw [h0, map_zero, inner_zero_left]
            have hf0 : ∀ z, f.1 z = 0 := fun z =>
              congrFun (InteractingSLE.Sobolev.eq_zero_of_dirichletEnergyOn_eq_zero (D := V) f.2
                (le_antisymm (not_lt.1 hpos) (mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _)))) z
            simp [hf0]
        rw [h1, h2, sub_self]
      rw [real_inner_comm]; exact hQ_orth _
    have hX_norm : ‖W_X‖ ^ 2 = ‖P_V‖ ^ 2 := by
      have hXsq : ‖W_X‖ ^ 2 = zeroGFFTestCov V ((V : Set ℂ).indicator χ.1) ((V : Set ℂ).indicator χ.1) := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        have hsq : (fun ω => ⟪(W_X : Ω → ℝ) ω, (W_X : Ω → ℝ) ω⟫) =ᵐ[P] fun ω => (X ω χ.1) ^ 2 := by
          filter_upwards [hmem_X.coeFn_toLp] with ω h1
          rw [h1, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
        have hXm : AEMeasurable (fun ω => X ω χ.1) P :=
          ((measurable_distOn_apply χ.1).comp hExt.measurable).aemeasurable
        rw [integral_congr_ae hsq,
          ← variance_of_integral_eq_zero hXm (hExt.centered χ.1),
          ← covariance_self hXm,
          hExt.covariance_eq χ.1 χ.1]
      have hPVsq : ‖P_V‖ ^ 2 = zeroGFFTestCov V ((V : Set ℂ).indicator χ.1) ((V : Set ℂ).indicator χ.1) := by
        rw [← real_inner_self_eq_norm_sq,
          ← SupercriticalConformalCovariance.Markov.covariance_zbExt_general hh' hV χ.1 χ.1,
          covariance_congr_of_ae_eq (zbExt_ae hh' V χ.1) (zbExt_ae hh' V χ.1),
          covariance_eq_inner _ (Lp.memLp _)
            (isCGauss_of_mem_gaussSpace (gaussian_pairProc hh') (centered_pairProc hh')
              (memLp_pair hh') (extVec_mem_gaussSpace hh' V _)).2,
          Lp.toLp_coeFn]
      rw [hXsq, hPVsq]
    have hMQV : ⟪W_M, Q_V⟫ = ‖W_M‖ ^ 2 := by
      have : Q_V = W_M + W_X - P_V := by rw [← hWh_split]
      rw [this, inner_sub_right, inner_add_right, real_inner_self_eq_norm_sq, hMX, hMPV, add_zero, sub_zero]
    have hQV_norm : ‖Q_V‖ ^ 2 = ‖W_M‖ ^ 2 := by
      have h1 : ‖W_h‖ ^ 2 = ‖W_M‖ ^ 2 + ‖W_X‖ ^ 2 := by rw [hWh_split, norm_add_sq_real, hMX]; ring
      have h2 : ‖W_h‖ ^ 2 = ‖Q_V‖ ^ 2 + ‖P_V‖ ^ 2 := by
        have hsp : W_h = Q_V + P_V := by simp [Q_V]
        rw [hsp, norm_add_sq_real, hQPV]; ring
      linarith
    have hWM_eq_QV : W_M = Q_V := sub_eq_zero.1 (norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1
      (by rw [norm_sub_sq_real, hMQV, hQV_norm]; ring)))
    have hWM_gauss' : W_M ∈ gaussSpace (pairProc h') (memLp_pair hh') := by
      rw [hWM_eq_QV]
      exact Submodule.sub_mem _ (toLp_mem_gaussSpace _ _) (extVec_mem_gaussSpace hh' V _)
    -- Transfer `W_M` into `gaussSpace (pairProc haff)` and show `W_M ⊥ range (cmIso hhaff Vaff)`!
    have hgauss_le : gaussSpace (pairProc h') (memLp_pair hh') ≤ gaussSpace (pairProc haff) (memLp_pair hhaff) := by
      unfold gaussSpace
      intro u hu
      refine closure_minimal ?_ (Submodule.isClosed_topologicalClosure _) hu
      have hsp : Submodule.span ℝ (Set.range fun ψ : TestC0 => (memLp_pair hh' ψ).toLp (pairProc h' ψ)) ≤
          gaussSpace (pairProc haff) (memLp_pair hhaff) := by
        rw [Submodule.span_le]
        rintro _ ⟨ψ, rfl⟩
        have hρinv : 0 < ρ⁻¹ := inv_pos.2 hρ
        let ψ' : TestC0 := GFFInv.pull0 ρ⁻¹ (-(ρ⁻¹ : ℂ) * z₀) hρinv ψ
        have hpull_eq : testAffinePull ρ z₀ ψ'.1 = ψ.1 := by
          ext x
          rw [testAffinePull_apply ρ z₀ hρ.ne', show ψ'.1 ((x - z₀) / (ρ : ℂ)) =
            ψ.1 ((((x - z₀) / (ρ : ℂ)) - (-(ρ⁻¹ : ℂ) * z₀)) / ((ρ⁻¹ : ℝ) : ℂ)) from
            testAffinePull_apply ρ⁻¹ (-(ρ⁻¹ : ℂ) * z₀) hρinv.ne' ψ.1 _]
          congr 1
          have hρc : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
          push_cast; field_simp [hρc]; ring
        have hpair : (memLp_pair hh' ψ).toLp (pairProc h' ψ) =
            (ρ ^ 2) • (memLp_pair hhaff ψ').toLp (pairProc haff ψ') := by
          rw [← MemLp.toLp_const_smul]
          refine MemLp.toLp_congr _ _ (Eventually.of_forall fun ω => ?_)
          change h' ω ψ.1 = ρ ^ 2 * ((ρ ^ 2)⁻¹ * h' ω (testAffinePull ρ z₀ ψ'.1))
          rw [hpull_eq, mul_inv_cancel_left₀ (by positivity)]
        dsimp only
        rw [hpair]
        exact Submodule.smul_mem _ _ (toLp_mem_gaussSpace (memLp_pair hhaff) ψ')
      exact hsp
    have hWM_gauss_tilde : W_M ∈ gaussSpace (pairProc haff) (memLp_pair hhaff) := hgauss_le hWM_gauss'
    have hWM_orth_tilde : ∀ v : gradClosure (Vaff : Set ℂ) (zeroSpace (Vaff : Set ℂ)), ⟪W_M, cmIso hhaff Vaff v⟫ = 0 := fun v => by
      refine (denseRange_gradLin Vaff).induction_on v
        (isClosed_eq (continuous_const.inner (cmIso hhaff Vaff).continuous) continuous_const) fun f => ?_
      rw [cmIso_gradLin]
      let g : TestC := testAffinePull ρ z₀ (zsTest f.2)
      have hg_mem : (g : ℂ → ℝ) ∈ zeroSpace (V : Set ℂ) := by
        refine ⟨g.contDiff, g.hasCompactSupport, ?_⟩
        have haff_inv : Continuous (fun x : ℂ => (x - z₀) / (ρ : ℂ)) :=
          (continuous_id.sub continuous_const).div_const _
        change closure (Function.support (g : ℂ → ℝ)) ⊆ (V : Set ℂ)
        refine (closure_minimal (fun x hx => ?_) ((isClosed_tsupport f.1).preimage haff_inv)).trans ?_
        · rw [Function.mem_support] at hx
          have hval : g x = f.1 ((x - z₀) / (ρ : ℂ)) := testAffinePull_apply ρ z₀ hρ.ne' (zsTest f.2) x
          rw [hval] at hx
          exact subset_tsupport f.1 hx
        · intro x hx
          have h1 : (x - z₀) / (ρ : ℂ) ∈ (Vaff : Set ℂ) := f.2.2.2 hx
          have haff_eq : aff ((x - z₀) / (ρ : ℂ)) = x := by
            have hρc : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
            dsimp only [aff]; field_simp [hρc]; ring
          change aff ((x - z₀) / (ρ : ℂ)) ∈ points V at h1
          rwa [haff_eq] at h1
      have hlap_eq : ∀ x : ℂ, testAffinePull ρ z₀ (cmTest (zsTest f.2)) x =
          ρ ^ 2 * cmTest (zsTest hg_mem) x := fun x => by
        rw [testAffinePull_apply ρ z₀ hρ.ne', cmTest_apply, cmTest_apply]
        have hg_fun : (zsTest hg_mem : ℂ → ℝ) = fun y => f.1 ((y - z₀) / (ρ : ℂ)) :=
          funext fun y => testAffinePull_apply ρ z₀ hρ.ne' (zsTest f.2) y
        rw [hg_fun]
        have hlap_scale : Laplacian.laplacian (fun y : ℂ => f.1 ((y - z₀) / (ρ : ℂ))) x =
            (ρ ^ 2)⁻¹ * Laplacian.laplacian f.1 ((x - z₀) / (ρ : ℂ)) := by
          let L : ℂ →L[ℝ] ℂ := ρ⁻¹ • ContinuousLinearMap.id ℝ ℂ
          let fShift : ℂ → ℝ := fun w => f.1 (w + (-(z₀ / (ρ : ℂ))))
          have hf2 : ContDiff ℝ 2 f.1 := f.2.1.of_le (by norm_num)
          have hfShift2 : ContDiff ℝ 2 fShift := hf2.comp (contDiff_id.add contDiff_const)
          have hT : (fun y : ℂ => f.1 ((y - z₀) / (ρ : ℂ))) = fShift ∘ L := by
            funext y
            change f.1 ((y - z₀) / (ρ : ℂ)) = f.1 (ρ⁻¹ • y + -(z₀ / (ρ : ℂ)))
            congr 1
            rw [Complex.real_smul, sub_div, ← sub_eq_add_neg, div_eq_inv_mul]
            push_cast; ring
          have hLx : L x + -(z₀ / (ρ : ℂ)) = (x - z₀) / (ρ : ℂ) := by
            change ρ⁻¹ • x + -(z₀ / (ρ : ℂ)) = (x - z₀) / (ρ : ℂ)
            rw [Complex.real_smul, sub_div, ← sub_eq_add_neg, div_eq_inv_mul]
            push_cast; ring
          rw [hT, InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane,
            InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
          simp only
          rw [L.iteratedFDeriv_comp_right hfShift2 x (by norm_num)]
          simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
          have hshift_deriv : iteratedFDeriv ℝ 2 fShift (L x) = iteratedFDeriv ℝ 2 f.1 ((x - z₀) / (ρ : ℂ)) := by
            dsimp only [fShift]
            rw [iteratedFDeriv_comp_add_right, hLx]
          rw [hshift_deriv]
          have e : ∀ v : ℂ, (fun i : Fin 2 => L (![v, v] i)) = fun i => ρ⁻¹ • ![v, v] i := by
            intro v; funext i; simp [L]
          rw [e, e, ContinuousMultilinearMap.map_smul_univ, ContinuousMultilinearMap.map_smul_univ]
          simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, inv_pow]
          ring
        rw [hlap_scale]
        have hf_fun : (zsTest f.2 : ℂ → ℝ) = f.1 := rfl
        rw [hf_fun]
        field_simp [hρ.ne']
      have hcm_eq : (cmLin hhaff Vaff f : Lp ℝ 2 P) = cmIso hh' V (gradLin V ⟨g, hg_mem⟩) := by
        rw [cmIso_gradLin]
        change (memLp_pair hhaff (cmTest0 (zsTest f.2))).toLp _ =
          (memLp_pair hh' (cmTest0 (zsTest hg_mem))).toLp _
        refine MemLp.toLp_congr _ _ (Eventually.of_forall fun ω => ?_)
        change (ρ ^ 2)⁻¹ * h' ω (testAffinePull ρ z₀ (cmTest (zsTest f.2))) =
          h' ω (cmTest (zsTest hg_mem))
        have hteq : testAffinePull ρ z₀ (cmTest (zsTest f.2)) =
            (ρ ^ 2) • cmTest (zsTest hg_mem) := by
          ext x; exact hlap_eq x
        rw [hteq, map_smul, smul_eq_mul, inv_mul_cancel_left₀ (by positivity)]
      rw [hcm_eq]
      exact hM_orth_cm (gradLin V ⟨g, hg_mem⟩)
    -- Now project `W_M` onto `T := germSpan hhaff (nbhdO (ε / ρ) Vaffᶜ)` and apply `mem_range_cmIso_of_orth_unbdd`!
    set T := germSpan hhaff (nbhdO (ε / ρ) (Vaff : Set ℂ)ᶜ)
    haveI : CompleteSpace T := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
    set z := W_M - T.starProjection W_M with hz
    have hzT : z ∈ Tᗮ := T.sub_starProjection_mem_orthogonal W_M
    have hzG : z ∈ gaussSpace (pairProc haff) (memLp_pair hhaff) :=
      Submodule.sub_mem _ hWM_gauss_tilde (germSpan_le_gaussSpace hhaff _ (T.starProjection_apply_mem W_M))
    have hz_cm : z ∈ Set.range (cmIso hhaff Vaff) := by
      have hn := GermSplit.isNormalized_gsRec hhaff
      rw [← GermSplit.gaussSpace_gsRec hhaff] at hzG
      obtain ⟨v, hv⟩ := gaussSpace_le_range_cmIso_top hn.1 (pair_mem_range_cmIso_top hn.1) hzG
      have hz_orth : ∀ u ∈ germSpan hn.1 (nbhdO (ε / ρ) (Vaff : Set ℂ)ᶜ), ⟪u, cmIso hn.1 ⊤ v⟫ = 0 := fun u hu => by
        rw [hv, GermSplit.germSpan_gsRec hhaff] at *
        exact (Submodule.mem_orthogonal T z).1 hzT u hu
      obtain ⟨v', hv'⟩ := mem_range_cmIso_of_orth_unbdd hn hVaff_disj (by positivity : 0 < ε / ρ) v hz_orth
      refine ⟨v', ?_⟩
      -- `cmIso hn.1 Vaff v' = cmIso hhaff Vaff v'` since `gsRec haff` and `haff` have identical mean-zero pairings!
      have hcm_gsRec : cmIso hn.1 Vaff v' = cmIso hhaff Vaff v' := by
        refine (denseRange_gradLin Vaff).induction_on v'
          (isClosed_eq (cmIso hn.1 Vaff).continuous (cmIso hhaff Vaff).continuous) fun f => ?_
        rw [cmIso_gradLin, cmIso_gradLin]
        change (memLp_pair hn.1 (cmTest0 (zsTest f.2))).toLp _ =
          (memLp_pair hhaff (cmTest0 (zsTest f.2))).toLp _
        exact MemLp.toLp_congr _ _ (Eventually.of_forall fun ω => GermSplit.gsRec_pair haff ω _)
      rw [← hcm_gsRec, hv', hv]
    obtain ⟨v', hv'⟩ := hz_cm
    have hz_WM : ⟪z, W_M⟫ = 0 := by rw [← hv', real_inner_comm]; exact hWM_orth_tilde v'
    have hz_proj : ⟪z, (T.starProjection W_M : Lp ℝ 2 P)⟫ = 0 :=
      by rw [real_inner_comm]; exact (Submodule.mem_orthogonal T z).1 hzT _ (T.starProjection_apply_mem W_M)
    have hz0 : z = 0 := (inner_self_eq_zero (𝕜 := ℝ)).1 (by
      conv_lhs => arg 2; rw [hz]
      rw [inner_sub_right, hz_WM, hz_proj, sub_zero])
    have hWM_mem_T : W_M ∈ T := by
      have : W_M = T.starProjection W_M := sub_eq_zero.1 hz0
      rw [this]; exact T.starProjection_apply_mem W_M
    obtain ⟨Y, hYm, hYe⟩ := hgerm_meas W_M (hgerm_aff_sub hWM_mem_T)
    exact ⟨Y, hYm, hmem_M.coeFn_toLp.symm.trans hYe⟩
  -- Step 4: Decompose an arbitrary `φ : PlaneTest` using ONE unit-mass test `ψ₀ := unitTest O'`!
  intro φ
  let ψ₀ : TestOn O' := unitTest O'
  have hψ₀_mass : mass ψ₀ = 1 := N25_2Pin.mass_unitTest ⟨z₀, hz₀⟩
  let ψ₀C : PlaneTest := extC O' ψ₀
  have hψ₀_massC : mass ψ₀C = 1 := by
    unfold mass ψ₀C
    rw [coe_extC]
    exact hψ₀_mass
  have hX_ψ₀_zero : ∀ᵐ ω ∂P, X ω ψ₀C = 0 := by
    filter_upwards [hOut] with ω hω
    let ψ₀_out : TestOn (outsideOpens V ⊤) :=
      ⟨ψ₀C, ψ₀C.contDiff, ψ₀C.hasCompactSupport, fun z hz => by
        have h1 : z ∈ points O' := by
          have hs : tsupport (ψ₀C : ℂ → ℝ) = tsupport (ψ₀ : ℂ → ℝ) := by
            congr 1; exact coe_extC ψ₀
          rw [hs] at hz; exact ψ₀.tsupport_subset hz
        exact ⟨trivial, fun hcl => Set.disjoint_left.1 hO'_V h1 hcl⟩⟩
    have hteq : testIncl (outsideOpens V ⊤) ⊤ ψ₀_out = ψ₀C := by
      ext z; exact congrFun (coe_testIncl le_top ψ₀_out) z
    have := congrArg (fun T : Fld (outsideOpens V ⊤) => T ψ₀_out) hω
    simpa [restrictDist_apply, hteq] using this
  let χ_φ : TestC0 := ⟨φ - (mass φ) • ψ₀C, by
    change ∫ z, (φ z - mass φ * ψ₀C z) = 0
    rw [integral_sub (φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport)
        ((ψ₀C.continuous.integrable_of_hasCompactSupport ψ₀C.hasCompactSupport).const_mul _),
      integral_const_mul]
    have h1 : ∫ z, ψ₀C z = 1 := hψ₀_massC
    unfold mass; rw [h1, mul_one, sub_self]⟩
  let χ_u : TestC0 := ⟨unitTest ⊤ - ψ₀C, by
    change ∫ z, (unitTest ⊤ z - ψ₀C z) = 0
    rw [integral_sub ((unitTest ⊤).continuous.integrable_of_hasCompactSupport (unitTest ⊤).hasCompactSupport)
        (ψ₀C.continuous.integrable_of_hasCompactSupport ψ₀C.hasCompactSupport)]
    have h1 : ∫ z, unitTest ⊤ z = 1 := N25_2Pin.mass_unitTest top_nonempty
    have h2 : ∫ z, ψ₀C z = 1 := hψ₀_massC
    rw [h1, h2, sub_self]⟩
  obtain ⟨Y_φ, hY_φ_m, hY_φ_ae⟩ := hM_mem_O χ_φ
  obtain ⟨Y_u, hY_u_m, hY_u_ae⟩ := hM_mem_O χ_u
  let L_ψ₀ : Ω → ℝ := fun ω => h_loc ω (testIncl O' O ψ₀)
  have hL_ψ₀_m : Measurable[readSigma P h_loc] L_ψ₀ := by
    have hrl := measurable_readSigma (P := P) hh_loc_m
    letI : MeasurableSpace Ω := readSigma P h_loc
    exact (measurable_distOn_apply (testIncl O' O ψ₀)).comp hrl
  let Y : Ω → ℝ := fun ω =>
    Y_φ ω + mass φ * L_ψ₀ ω + (-(⌊(Y_u ω + L_ψ₀ ω) / r⌋ : ℤ) : ℝ) * r * mass φ
  have hY_m : Measurable[readSigma P h_loc] Y := by
    letI : MeasurableSpace Ω := readSigma P h_loc
    exact (hY_φ_m.add (hL_ψ₀_m.const_mul (mass φ))).add
      (((((measurable_from_top (f := fun k : ℤ => (-(k : ℤ) : ℝ))).comp
        (Int.measurable_floor.comp ((hY_u_m.add hL_ψ₀_m).div_const r))).mul_const r)).mul_const (mass φ))
  refine ⟨Y, hY_m, ?_⟩
  filter_upwards [hX_ψ₀_zero, hY_φ_ae, hY_u_ae] with ω hX0 hφe hue
  dsimp only [Y, L_ψ₀]
  rw [← hφe, ← hue]
  set K : ℤ := -⌊(restrictField O (h' ω)) (unitTest O) / r⌋
  have hloc_ψ₀ : h_loc ω (testIncl O' O ψ₀) = M ω ψ₀C + (K : ℝ) * r := by
    have h1 : h_loc ω (testIncl O' O ψ₀) =
        (restrictField O (h' ω)) (testIncl O' O ψ₀) + (K : ℝ) * r * mass (testIncl O' O ψ₀) := by
      dsimp only [h_loc, Gauge.localize]
      rw [N25_2Pin.pin_turns hO_ne hr]
      unfold N25_2Pin.canon
      rw [N25_2Pin.shift_apply]
    have hmass_t : mass (testIncl O' O ψ₀) = 1 := by
      unfold mass
      have heq : (testIncl O' O ψ₀ : ℂ → ℝ) = ψ₀ := coe_testIncl hO'_O ψ₀
      rw [heq]; exact hψ₀_mass
    have hres : (restrictField O (h' ω)) (testIncl O' O ψ₀) = h' ω ψ₀C := by
      rw [N25_2.restrictField_eq le_top, restrictDist_apply]
      congr 1; ext z
      rw [congrFun (coe_testIncl le_top _) z, congrFun (coe_testIncl hO'_O _) z]
      exact (congrFun (coe_extC ψ₀) z).symm
    have hMψ₀ : M ω ψ₀C = h' ω ψ₀C := by
      change h' ω ψ₀C - X ω ψ₀C = h' ω ψ₀C; rw [hX0, sub_zero]
    rw [h1, hmass_t, mul_one, hres, hMψ₀]
  rw [hloc_ψ₀]
  have hMφ_split : M ω φ = M ω χ_φ.1 + mass φ * M ω ψ₀C := by
    dsimp only [χ_φ]; simp only [map_sub, map_smul, smul_eq_mul]; ring
  have hMu_split : M ω (unitTest ⊤) = M ω χ_u.1 + M ω ψ₀C := by
    dsimp only [χ_u]; simp only [map_sub]; ring
  have hfloor : ⌊(M ω χ_u.1 + (M ω ψ₀C + (K : ℝ) * r)) / r⌋ =
      ⌊M ω (unitTest ⊤) / r⌋ + K := by
    rw [← add_assoc, ← hMu_split, add_div, mul_div_cancel_right₀ _ hr.ne', Int.floor_add_intCast]
  rw [hfloor, N25_2Pin.pin_turns top_nonempty hr]
  unfold N25_2Pin.canon
  rw [N25_2Pin.shift_apply]
  have hMeq : hh.1.mk h ω - X ω = M ω := rfl
  simp only [hMeq, hMφ_split]
  push_cast
  ring

end IGBlueprint.Lib.N25_1
