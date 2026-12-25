import MoT.S15A51A
import MoT.Sk13Join

/-!
# 15.A51, part C: one field with an independent arm

`arm γ w` is the law of the arm, `SLE_k(w-2; k-w)`. `mean γ w f h`: the mean of `f` of the left sector of the field `h`, over the arm. It is a Borel
function of `h`, it does not see dilations (`mean_dil`), and its mean over the wedge of weight `k + 2` is the mean of `f` under `P_w`
(`mean_wedge`: 13.1 and 13.3).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT.Anc
open scoped NNReal ENNReal Real Classical

namespace MoT.S15A51

open MoT.S16RB (mul)

variable {γ w : ℝ}

/-- The law of the arm. -/
abbrev arm (γ w : ℝ) : Measure Curve := adjLaw (γ ^ 2) (w - 2) (γ ^ 2 - w)

theorem flow (hγ : γ ∈ Ioo 0 2) : flowing (γ ^ 2) :=
  ⟨by have := hγ.1; positivity, by nlinarith [hγ.1, hγ.2]⟩

theorem prob_arm (hγ : γ ∈ Ioo 0 2) (w : ℝ) : IsProbabilityMeasure (arm γ w) := Lib.N3_2.prob_adj (flow hγ).1 _ _

instance prob_one (μ : Measure Curve) [IsProbabilityMeasure μ] : IsProbabilityMeasure (oneCurve μ) := by unfold oneCurve; infer_instance

/-- The arm is good, and every stub of it touches the left ray (12.G). -/
theorem ae_arm (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) :
    ∀ᵐ c ∂arm γ w, Sk15.ArmGood c ∧ ∀ r : ℝ, 0 < r → ∃ y : ℝ, 0 < y ∧ realPt (-y) ∈ (c.stub r).trace := by
  have hk := (flow hγ).1
  filter_upwards [(S12G.chord_geometry (flow hγ) (l := w - 2) (r := γ ^ 2 - w) (by linarith) (by linarith)).1] with c hc
  refine ⟨⟨hc.simple, hc.chord, hc.order⟩, fun r hr => ?_⟩
  exact contact_stub hc.simple hc.chord.1 (hc.many .left (show w - 2 < γ ^ 2 / 2 - 2 by linarith)).2.2.1 hr

/-! ## One bead as a chain -/

theorem measurable_one : Measurable fun q : HField × Curve => one q.1 q.2 :=
  RawChain.measurable_single.comp (measurable_fst.prodMk (measurable_pi_iff.2 fun _ => measurable_snd))

/-- One field with an independent curve is the decorated chain with one bead. -/
theorem one_law (κ : Measure HField) [IsProbabilityMeasure κ] (μ : Measure Curve) [IsProbabilityMeasure μ] :
    (κ.prod μ).map (fun q => one q.1 q.2) = decorate (κ.map RawChain.single) (oneCurve μ) := by
  have hs := RawChain.measurable_single (X := HField)
  have hc : Measurable fun (c : Curve) (_ : Fin 1) => c := measurable_pi_iff.2 fun _ => measurable_id
  have hS : Measurable fun q : HField × (Fin 1 → Curve) => (RawChain.single (q.1, q.2) : RawChain (Dec hWin 1)) := RawChain.measurable_single
  unfold decorate
  rw [asProb_eq]
  set M : Measure (ℕ → Fin 1 → Curve) := Measure.infinitePi fun _ => oneCurve μ
  have e1 : (κ.map RawChain.single).prod M = (κ.prod M).map (Prod.map RawChain.single id) := by
    have := Measure.map_prod_map κ M hs measurable_id
    rwa [Measure.map_id] at this
  have e2 : κ.prod (oneCurve μ) = (κ.prod M).map (Prod.map id fun c => c 0) := by
    have := Measure.map_prod_map κ M measurable_id (measurable_pi_apply 0)
    rwa [Measure.map_id, Measure.infinitePi_map_eval] at this
  have e3 : κ.prod (oneCurve μ) = (κ.prod μ).map (Prod.map id fun (c : Curve) (_ : Fin 1) => c) := by
    have := Measure.map_prod_map κ μ measurable_id hc
    rwa [Measure.map_id] at this
  rw [e1, Measure.map_map S15O1.measurable_attach (hs.prodMap measurable_id)]
  have e4 : (attach ∘ Prod.map RawChain.single id : HField × (ℕ → Fin 1 → Curve) → RawChain (Dec hWin 1)) =
      (fun q : HField × (Fin 1 → Curve) => (RawChain.single (q.1, q.2) : RawChain (Dec hWin 1))) ∘ Prod.map id fun c => c 0 := by
    funext q i
    by_cases hi : i = 0
    · subst hi; rfl
    · simp [attach, RawChain.single, hi]
  rw [e4, ← Measure.map_map hS (measurable_id.prodMap (measurable_pi_apply 0)), ← e2, e3,
    Measure.map_map hS (measurable_id.prodMap hc)]
  rfl

/-- **The arm has no length**, for every law of the field (12.N). -/
theorem ae_null (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) (κ : Measure HField) [IsProbabilityMeasure κ] :
    ∀ᵐ q ∂κ.prod (arm γ w), qLen γ q.1 q.2.realTrace = 0 := by
  have := prob_arm hγ w
  have hk := (flow hγ).1
  have h1 := (MoT.S12N.null_sets hγ).2.1 (w - 2) (γ ^ 2 - w) (by linarith) (by linarith) (κ.map RawChain.single)
  rw [← one_law κ (arm γ w)] at h1
  filter_upwards [ae_of_ae_map measurable_one.aemeasurable h1] with q hq
  exact (hq 0 0 q.1 (fun _ => q.2) rfl).2

theorem fan_eq (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) :
    fanLaw γ ![w, γ ^ 2 + 2 - w] = oneCurve (arm γ w) := by
  have hk := (flow hγ).1
  rw [SRO4.fanLaw_one hγ hw (by linarith), show γ ^ 2 + 2 - w - 2 = γ ^ 2 - w by ring]

/-- **The left sector is a Borel function** of the field and the arm, off a null set of arms (13.C2). -/
theorem exists_borel (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) :
    ∃ T : HField × Curve → Chain (Bead γ), Measurable T ∧ ∀ᵐ c ∂arm γ w, ∀ h, T (h, c) = sector γ 0 (one h c) := by
  have hk := (flow hγ).1
  have hv : ∀ i, 0 < (![w, γ ^ 2 + 2 - w] : Fin 2 → ℝ) i := by
    intro i; fin_cases i
    · exact hw
    · show 0 < γ ^ 2 + 2 - w; linarith
  obtain ⟨G, hG, hGa, -, hm⟩ := MoT.S13C2.sectors_measurable hγ _ hv
  have hc : Measurable fun (c : Curve) (_ : Fin 1) => c := measurable_pi_iff.2 fun _ => measurable_id
  rw [fan_eq hγ hw hw'] at hGa
  have hGa' : ∀ᵐ c ∂arm γ w, (fun _ : Fin 1 => c) ∈ G := ae_of_ae_map hc.aemeasurable hGa
  set S : Set (HField × Curve) := {q | (fun _ : Fin 1 => q.2) ∈ G}
  have hS : MeasurableSet S := (hc.comp measurable_snd) hG
  have h1 : Measurable fun q : S => sector γ 0 (one q.1.1 q.1.2) := by
    refine (hm 0).comp (g := fun r : {r : RawChain (Dec hWin 1) // S13C0.Labelled r ∧ ∀ j l h c, r j = some (l, h, c) → c ∈ G} => sector γ 0 r.1)
      (f := fun q : S => ⟨one q.1.1 q.1.2, S13C0.labelled_single _, fun j l h c e => ?_⟩) ?_
    · obtain ⟨-, e'⟩ := S13C0.single_eq e
      obtain ⟨-, rfl⟩ := Prod.mk.inj e'
      exact q.2
    · exact (measurable_one.comp measurable_subtype_coe).subtype_mk
  refine ⟨S.piecewise (fun q => sector γ 0 (one q.1 q.2)) fun _ => default, ?_, ?_⟩
  · refine measurable_of_restrict_of_restrict_compl hS ?_ ?_
    · rw [domRestrict_piecewise]; exact h1
    · rw [domRestrict_piecewise_compl]; exact measurable_const
  · filter_upwards [hGa'] with c hc h
    exact piecewise_eq_of_mem _ _ _ hc

/-! ## The mean over the arm -/

/-- The mean of `f` of the left sector over the arm. -/
def mean (γ w : ℝ) (f : Chain (Bead γ) → ℝ) (h : HField) : ℝ := ∫ c, f (sector γ 0 (one h c)) ∂arm γ w

variable {f : Chain (Bead γ) → ℝ} {C : ℝ}

theorem abs_mean_le {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] {g : X → ℝ} (hg : ∀ x, |g x| ≤ C) :
    |∫ x, g x ∂μ| ≤ C := by
  have := norm_integral_le_of_norm_le_const (μ := μ) (f := g) (C := C) (ae_of_all _ hg)
  simpa using this

theorem mean_eq {T : HField × Curve → Chain (Bead γ)} (hT : ∀ᵐ c ∂arm γ w, ∀ h, T (h, c) = sector γ 0 (one h c)) (h : HField) :
    mean γ w f h = ∫ c, f (T (h, c)) ∂arm γ w :=
  integral_congr_ae (hT.mono fun c hc => by simp only [hc h])

theorem measurable_mean (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) (hf : Measurable f) : Measurable (mean γ w f) := by
  have := prob_arm hγ w
  obtain ⟨T, hT, hTe⟩ := exists_borel hγ hw hw'
  rw [show mean γ w f = fun h => ∫ c, f (T (h, c)) ∂arm γ w from funext fun h => mean_eq hTe h]
  exact (hf.comp hT).stronglyMeasurable.integral_prod_right'.measurable

/-- **The mean does not see dilations**: the law of the arm is scale invariant. -/
theorem mean_dil (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) (hf : Measurable f) {a : ℝ} (ha : 0 < a) (h : HField) :
    mean γ w f (chg γ hWin (mulChart (a : ℂ)) h) = mean γ w f h := by
  have hk := (flow hγ).1
  obtain ⟨T, hT, hTe⟩ := exists_borel hγ hw hw'
  have hm : Measurable fun c : Curve => c.map (mul (a : ℂ)) :=
    Lib.N61_1.measurable_cmap (continuous_mulSph (Complex.ofReal_ne_zero.2 ha.ne'))
  have hg := ae_arm hγ hw hw'
  have h1 : (arm γ w).map (fun c => c.map (mul (a : ℂ))) = arm γ w := Lib.N16_1Fin.adj_dil hk ha
  have hgT : ∀ᵐ c ∂arm γ w, (Sk15.ArmGood c ∧ ∀ r : ℝ, 0 < r → ∃ y : ℝ, 0 < y ∧ realPt (-y) ∈ (c.stub r).trace) ∧
      ∀ h, T (h, c) = sector γ 0 (one h c) := hg.and hTe
  have h2 := hgT
  rw [← h1] at h2
  have h3 := ae_of_ae_map hm.aemeasurable h2
  have e1 : mean γ w f (chg γ hWin (mulChart (a : ℂ)) h) = ∫ c, f (T (h, c.map (mul (a : ℂ)))) ∂arm γ w := by
    refine integral_congr_ae ?_
    filter_upwards [hg, h3] with c hc hc'
    show f _ = f _
    rw [hc'.2 h, sector_dil ha h hc.1 hc'.1.1]
  have hF : Measurable fun c : Curve => f (T (h, c)) := hf.comp (hT.comp (measurable_const.prodMk measurable_id))
  rw [e1, mean_eq hTe h, ← integral_map (φ := fun c : Curve => c.map (mul (a : ℂ))) (f := fun c => f (T (h, c))) hm.aemeasurable
    hF.aestronglyMeasurable, h1]

/-- **The mean over the wedge of weight `k + 2 = w + (k + 2 - w)`** is the mean under `P_w` (13.1 and 13.3). -/
theorem mean_wedge (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) (hf : Measurable f) (hC : ∀ x, |f x| ≤ C) :
    ∫ h, mean γ w f h ∂thickField γ (γ ^ 2 + 2) = ∫ x, f x ∂auxLaw γ w := by
  have := prob_arm hγ w
  have hk := (flow hγ).1
  have hW : γ ^ 2 / 2 ≤ γ ^ 2 + 2 := by linarith
  have pa : ∀ u, IsProbabilityMeasure (auxLaw γ u) := fun u => by unfold auxLaw cutWedge; infer_instance
  have hr : Represents γ (w + (γ ^ 2 + 2 - w)) ((thickField γ (γ ^ 2 + 2)).map RawChain.single) := by
    rw [show w + (γ ^ 2 + 2 - w) = γ ^ 2 + 2 by ring]
    refine ⟨(measurable_plainBeads γ).aemeasurable, ?_⟩
    rw [(MoT.Sk13.text_13_1 hγ).1 _ hW]
    unfold wedge rawWedge
    rw [ite_eq_left hW]
  have h1 := (MoT.Sk13.text_13_3 hγ hw (b := γ ^ 2 + 2 - w) (by linarith) hr).1
  have e : cutAux γ w (γ ^ 2 + 2 - w) ((thickField γ (γ ^ 2 + 2)).map RawChain.single) =
      ((thickField γ (γ ^ 2 + 2)).prod (arm γ w)).map fun q => one q.1 q.2 := by
    unfold cutAux
    rw [show γ ^ 2 + 2 - w - 2 = γ ^ 2 - w by ring, one_law]
  rw [e] at h1
  have h2 : AEMeasurable (fun q : HField × Curve => sector γ 0 (one q.1 q.2)) ((thickField γ (γ ^ 2 + 2)).prod (arm γ w)) :=
    measurable_fst.comp_aemeasurable (h1.1.comp_aemeasurable measurable_one.aemeasurable)
  have h3 : ((thickField γ (γ ^ 2 + 2)).prod (arm γ w)).map (fun q => sector γ 0 (one q.1 q.2)) = auxLaw γ w := by
    have h4 := congrArg (Measure.map Prod.fst) h1.2
    rw [Measure.map_fst_prod, measure_univ, one_smul, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable h1.1,
      AEMeasurable.map_map_of_aemeasurable (measurable_fst.comp_aemeasurable h1.1) measurable_one.aemeasurable] at h4
    exact h4
  rw [← h3, integral_map h2 hf.aestronglyMeasurable]
  refine (integral_prod _ (Integrable.of_bound (hf.comp_aemeasurable h2).aestronglyMeasurable C (ae_of_all _ fun q => hC _))).symm

end MoT.S15A51
