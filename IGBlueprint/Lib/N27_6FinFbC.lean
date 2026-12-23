import IGBlueprint.Lib.N27_6FinFbB
import IGBlueprint.Lib.N37_2FinHar

/-!
# Node 27.6: two means with vanishing residuals agree at a bank

`nice_diff`: if the field minus each of two harmonic means vanishes at the bank of a chart, then the difference of the means tends
to zero there. `FibL.nice`: the residual given the whole ray vanishes at the banks of all charts. `wall_nice`: the field minus the
original mean vanishes at the wall. `to_fibres`: a sure property of the pair holds in the fibres.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N27_6Fin

open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N37_2Fin (Nice fibre_nice oddAcross_of_nice)
open IGBlueprint.Lib.N30_4Fin (HD.cont)

variable {p : Seed} {U V : Window} {m : ℂ → ℝ}

theorem nice_diff (hVU : V ≤ U) {r : ℝ} {f : ℂ → ℂ} (hf : bankChart (points V) r f) {h M N : Fld U} {g g' : ℂ → ℝ}
    (hg : Harmonic (points V) g) (hg' : Harmonic (points V) g') (hM : Represents M (points V) g)
    (hN : Represents N (points V) g') (h1 : Nice r (pullAdd (hCap r) f (fun _ => 0) (h - M)))
    (h2 : Nice r (pullAdd (hCap r) f (fun _ => 0) (h - N))) {y : ℝ} (hy : y ∈ Ioo (-r) r) :
    Tendsto (fun w => g (f w) - g' (f w)) (𝓝[halfDisk r] (y : ℂ)) (𝓝 0) := by
  have hO : points (hCap r) = halfDisk r := N25_5Fin.coe_hCap r
  have ho : IsOpen (halfDisk r) := by rw [← hO]; exact (hCap r).isOpen
  have hd : DifferentiableOn ℂ f (points (hCap r)) := by rw [hO]; exact hf.2.1
  have hi : InjOn f (points (hCap r)) := by rw [hO]; exact hf.2.2.1
  have hmV : MapsTo f (points (hCap r)) (points V) := by rw [hO]; exact hf.2.2.2.1
  have hmU : MapsTo f (points (hCap r)) (points U) := fun w hw => hVU (hmV hw)
  have k1 : ∀ {u : ℂ → ℝ}, Harmonic (points V) u → Harmonic (halfDisk r) fun w => u (f w) := fun hu w hw =>
    N4_1.harmonicAt_comp (hu _ (hf.2.2.2.1 hw)) (hf.2.1.analyticAt (ho.mem_nhds hw))
  refine odd_zero (oddAcross_of_nice (h2.sub h1) (fun w hw => (k1 hg w hw).sub (k1 hg' w hw)) fun φ hφ => ?_) hy
  obtain ⟨ψ, hψ, hψs⟩ := N21_2Fin.exists_push hd hi hmU φ
  have hψV : tsupport (ψ : ℂ → ℝ) ⊆ points V := hψs.trans fun _ ⟨w, hw, e⟩ => e ▸ hmV (φ.tsupport_subset hw)
  have e1 : ∀ k : Fld U, pullAdd (hCap r) f (fun _ => 0) k φ = k ψ := fun k => by
    rw [hψ.apply hd hi hmU continuousOn_const]; simp
  have i1 := N27_1Fin.integrable_harm (HD.cont (k1 hg)) φ hφ
  have i2 := N27_1Fin.integrable_harm (HD.cont (k1 hg')) φ hφ
  show pullAdd (hCap r) f (fun _ => 0) (h - N) φ - pullAdd (hCap r) f (fun _ => 0) (h - M) φ = ∫ w, (g (f w) - g' (f w)) * φ w
  rw [e1, e1]
  show (h ψ - N ψ) - (h ψ - M ψ) = _
  have e2 : M ψ = ∫ w, g (f w) * φ w := (hM ψ hψV).trans (hψ.integral hd hi hmU _)
  have e3 : N ψ = ∫ w, g' (f w) * φ w := (hN ψ hψV).trans (hψ.integral hd hi hmU _)
  simp only [sub_mul]
  rw [integral_sub i1 i2, e2, e3]; ring

/-- A Gaussian field minus its mean vanishes at the banks of all charts. -/
theorem char_nice (hU : ZBAdmissible U) {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → Fld U}
    (hX : Measurable X) (hVU : V ≤ U) {M : Fld U}
    (hc : ∀ φ : Test U, ∫ k, cis (X k φ) ∂μ = charGaussian (M φ) (greenCov (points V) φ φ)) {r : ℝ} {f : ℂ → ℂ}
    (hf : bankChart (points V) r f) : ∀ᵐ k ∂μ, Nice r (pullAdd (hCap r) f (fun _ => 0) (X k - M)) := by
  have hm : Measurable fun k => X k - M :=
    (N27_3K1.measurable_sub_fld2 measurable_fst measurable_snd).comp (hX.prodMk (measurable_const (a := M)))
  have : IsProbabilityMeasure (μ.map fun k => X k - M) := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  have hcis : Continuous cis := by unfold cis; fun_prop
  refine ae_of_ae_map hm.aemeasurable (fibre_nice (InteractingSLE.GFF.zbAdmissible_mono hVU hU) hVU hf (μ.map fun k => X k - M)
    fun φ => ?_)
  rw [integral_map (f := fun k : Fld U => cis (k φ)) hm.aemeasurable (hcis.measurable.comp (measurable_distOn_apply φ)).aestronglyMeasurable]
  have e : ∀ k, cis ((X k - M) φ) = cis (-(M φ)) * cis (X k φ) := fun k => by
    show cis (X k φ - M φ) = _
    unfold cis; rw [← Complex.exp_add]; congr 1; push_cast; ring
  simp only [e]
  rw [integral_const_mul, hc φ]
  unfold charGaussian cis
  rw [← Complex.exp_add]
  congr 1; push_cast; ring

theorem FibL.nice {γ : Ray} {μ : Measure (Fld U)} {g : ℂ → ℝ} {M : Fld U} (F : FibL U γ μ V g M) (hU : ZBAdmissible U)
    {r : ℝ} {f : ℂ → ℂ} (hf : bankChart (points V) r f) : ∀ᵐ h ∂μ, Nice r (pullAdd (hCap r) f (fun _ => 0) (h - M)) := by
  have := F.prob
  exact char_nice (X := id) hU measurable_id F.sub F.chr hf

theorem har_int {A : Set ℂ} (hA : IsOpen A) {g : ℂ → ℝ} (hg : Harmonic A g) : LocallyIntegrableOn g A :=
  (HD.cont hg).locallyIntegrableOn hA.measurableSet

theorem reg_rep (hU : properData U m) : Represents (regular U m) (points U) m := fun φ _ =>
  N25_2.regular_apply (har_int U.isOpen hU.2.2.2.2) φ

/-- **The field minus the original mean at the wall.** -/
theorem wall_nice (hp : p.good) (hU : properData U m) {r : ℝ} {f : ℂ → ℂ} (hf : bankChart (points U) r f) :
    ∀ᵐ x ∂maximal p U m, Nice r (pullAdd (hCap r) f (fun _ => 0) (x.2 - regular U m)) := by
  have hE := N25_1Fin.exitLaws_of N22_1Fin.n22_1_of hp hU
  have hG := (hE.pres _ (hE.ex.1 0).1).1
  have hprob := hG.1
  have h1 := char_nice (μ := exitJoint p m (exhauster U 0) U) (X := Prod.snd) (V := U) (M := regular U m) hU.1.2 measurable_snd le_rfl
    (fun φ => by rw [N26_1Fin.gff_char hU.1.2 hG φ, reg_rep hU φ φ.tsupport_subset]) hf
  rw [← (hE.max.2.2 0).2] at h1
  exact ae_of_ae_map (N25_6Land.measurable_pr 0).aemeasurable h1

/-- A sure property of the pair is sure in the fibres. -/
theorem to_fibres (hp : p.good) (hq : p.q < 4) (hU : properData U m) {K : Ray → Measure (Fld U)}
    (hK : Given (maximal p U m) Prod.fst Prod.snd K) {Q : Ray → Fld U → Prop} (h : ∀ᵐ x ∂maximal p U m, Q x.1 x.2) :
    ∀ᵐ γ ∂(maximal p U m).map Prod.fst, ∀ᵐ k ∂K γ, Q γ k := by
  have hprob : IsProbabilityMeasure (maximal p U m) := (rec_lawG hp hq hU 0 0).1
  obtain ⟨κ, hκ, hκK, hj⟩ := N1_1.map_pair_eq_compProd hK
  have e : (maximal p U m).map (fun x => (x.1, x.2)) = maximal p U m := Measure.map_id
  rw [e] at hj
  have h1 : ∀ᵐ x ∂((maximal p U m).map Prod.fst) ⊗ₘ κ, Q x.1 x.2 := by rw [← hj]; exact h
  filter_upwards [Measure.ae_ae_of_ae_compProd h1, hκK] with γ a b
  rwa [← b]

end IGBlueprint.Lib.N27_6Fin
