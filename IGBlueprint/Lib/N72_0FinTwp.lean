import IGBlueprint.Lib.N72_0FinTwg
import IGBlueprint.Lib.N24_3Fin

/-!
# Node 72.0: the exit law of a ray under a chart, any seed

`law_img1`: the exit law in the image window is the image of the exit law; the field is corrected by `cor`, which contains the change of the
singular part. As `N24_3FinPush` and `N24_3Fin`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped NNReal Real

namespace IGBlueprint.Lib.N72_0Fin.Cov

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N22_1Fin
open IGBlueprint.Lib.N24_3Fin hiding chartTerm_eq extMean_eq extMean_harmonic DM DM_harmonic DM_eq DM_tendsto bank_tendsto DD mean_img DD_harmonic DD_small mean_img' banks_img green_DD grounded_img
open IGBlueprint.Lib.N26_1Fin IGBlueprint.Lib.N21_2Fin
open LQGMetric (ZBAdmissible)

section Fld
variable {U V : Window} {f g : ℂ → ℂ} {a : ℂ → ℝ} (c : Ch (points U) (points V) f g a) {κ : ℂ → ℝ} (hκ : Harmonic (points V) κ)
include c hκ

theorem fldI_meas1 : Measurable (fldI V g κ 1 : Fld U → Fld V) := by
  refine N25_2.measurable_fld_iff.2 fun φ => ?_
  obtain ⟨ψ,hp,-⟩ := push_ex c φ
  have e : (fun M : Fld U => fldI V g κ 1 M φ) = fun M => M ψ + ∫ z, -1*κ z*φ z := funext fun M => fldI_ap1 c hκ M hp
  rw [e]
  exact (N25_2.measurable_eval ψ).add_const _

theorem meanI_pair1 {m₀ : ℂ → ℝ} (hm : Harmonic (points U) m₀) {φ : Test V} {ψ : Test U} (hp : IsPush g V φ ψ) :
    ∫ z, meanI g κ 1 m₀ z*φ z = (∫ z, m₀ z*ψ z) + ∫ z, -1*κ z*φ z := by
  rw [hp.integral c.gd c.gbij.injOn c.gbij.mapsTo,← integral_add]
  · refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    show (m₀ (g z) - 1*κ z)*φ z = m₀ (g z)*φ z + -1*κ z*φ z
    ring
  · exact integrable_mul_test φ fun z hz => ContinuousAt.comp (g := m₀)
      (HarmonicAt.analyticAt (hm _ (c.gmem (φ.tsupport_subset hz)))).continuousAt
      (c.gd.continuousOn.continuousAt (c.oV.mem_nhds (φ.tsupport_subset hz)))
  · exact integrable_mul_test φ fun z hz => continuousAt_const.mul (HarmonicAt.analyticAt (hκ z (φ.tsupport_subset hz))).continuousAt

theorem fldI_gff1 (hU : ZBAdmissible U) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {H : Ω → Fld U} {m₀ : ℂ → ℝ}
    (hm : Harmonic (points U) m₀) (hG : GFF P H m₀) : GFF P (fun ω => fldI V g κ 1 (H ω)) (meanI g κ 1 m₀) := by
  have := hG.1
  refine gff_of_char (adm_img c hU) (harm_loc (meanI_harm1 c hκ hm)) ((fldI_meas1 c hκ).comp hG.2.1) fun φ => ?_
  obtain ⟨ψ,hp,-⟩ := push_ex c φ
  have h1 := gff_char hU hG ψ
  simp only [fldI_ap1 c hκ _ hp]
  have e : ∀ ω, cis (H ω ψ + ∫ z, -1*κ z*φ z) = cis (H ω ψ)*cis (∫ z, -1*κ z*φ z) := fun ω => by
    unfold cis; rw [← Complex.exp_add]; congr 1; push_cast; ring
  simp only [e]
  rw [integral_mul_const,h1,meanI_pair1 c hκ hm hp,green_img c φ φ hp hp]
  unfold charGaussian cis
  rw [← Complex.exp_add]; congr 1; push_cast; ring

theorem img_data1 {m₀ : ℂ → ℝ} (hm : properData U m₀) : properData V (meanI g κ 1 m₀) := by
  refine ⟨⟨⟨0,c.zV⟩,adm_img c hm.1.2⟩,⟨⟨0,c.zV⟩,c.scV.isPreconnected⟩,c.zV,?_,meanI_harm1 c hκ hm.2.2.2.2⟩
  intro h
  exact c.scV.ne_univ (by rw [h]; rfl)

variable {Ω : Type} {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure[mΩ] Ω}

/-- Conditional Gaussian fields are transported, on the same space. -/
theorem green_fldI1 [IsFiniteMeasure P] {H M : Ω → Fld U} {K : Ω → Set ℂ}
    (hK : ∀ᵐ ω ∂P, IsCompact (K ω) ∧ K ω ⊆ points U) (hG : GreenGiven P G H M (fun ω => points U \ K ω)) :
    GreenGiven P G (fun ω => fldI V g κ 1 (H ω)) (fun ω => fldI V g κ 1 (M ω)) (fun ω => points V \ f '' K ω) := by
  obtain ⟨h1,h2,h3⟩ := hG
  refine ⟨(fldI_meas1 c hκ).comp_aemeasurable h1,fun B hB => h2 _ (fldI_meas1 c hκ hB),fun φ => ?_⟩
  obtain ⟨ψ,hp,-⟩ := push_ex c φ
  simp only [fldI_ap1 c hκ _ hp,cis_mul,charG_add]
  have e1 : (fun ω => cis (H ω ψ)*cis (∫ z, -1*κ z*φ z)) = cis (∫ z, -1*κ z*φ z) • fun ω => cis (H ω ψ) :=
    funext fun ω => mul_comm _ _
  rw [e1]
  refine (condExp_smul _ _ G).trans ?_
  filter_upwards [h3 ψ,hK] with ω h4 h5
  have h6 : IsCompact (f '' K ω) := h5.1.image_of_continuousOn (c.fd.continuousOn.mono h5.2)
  have h7 : greenCov (points U \ K ω) ψ ψ = greenCov (points V \ f '' K ω) φ φ :=
    green_push c.gd c.gbij h5.1.isClosed h6.isClosed
      (fun z hz => ⟨fun h => ⟨g z,h,c.fg hz⟩,fun ⟨y,hy,hyz⟩ => by rw [← hyz,c.gf (h5.2 hy)]; exact hy⟩) hp hp
  rw [Pi.smul_apply,h4,h7,smul_eq_mul,mul_comm]

end Fld

variable {U V : Window} {f g : ℂ → ℂ} {a : ℂ → ℝ} {C O : Set ℂ} {h : ℝ} {C' O' : Set ℂ} {h' : ℝ} {B : Window} {ℓ : ℂ → ℂ}
  (X : Ctx U V f g a C O h C' O' h' B) {p : Seed} {m₀ : ℂ → ℝ} {J : Measure (ExitPair U)}

/-- The map of exit pairs. -/
def push1 (X : Ctx U V f g a C O h C' O' h' B) (p : Seed) (ℓ : ℂ → ℂ) (x : ExitPair U) : ExitPair V :=
  (imgM X x.1,fldI V g (cor p a ℓ g) 1 x.2)

section
variable (hκ : Harmonic (points V) (cor p a ℓ g))
include hκ

theorem push_meas1 : Measurable (push1 X p ℓ) :=
  ((imgM_meas X).comp measurable_fst).prodMk ((fldI_meas1 X.S.c hκ).comp measurable_snd)

theorem ae_push1 [IsFiniteMeasure J] (hJ : ∀ᵐ x ∂J, Adm p B x.1) {q : ExitPair V → Prop}
    (hq : ∀ᵐ x ∂J, q (imgE f a h B x.1,fldI V g (cor p a ℓ g) 1 x.2)) : ∀ᵐ y ∂J.map (push1 X p ℓ), q y := by
  have h1 : ∀ᵐ y ∂J.map (push1 X p ℓ), y.1 ∈ Good := by
    refine (ae_map_iff (push_meas1 X hκ).aemeasurable (measurable_fst measurableSet_good)).2 ?_
    filter_upwards [hJ] with x hx
    show imgM X x.1 ∈ Good
    rw [imgM_eq X hx]; exact img_good X.S (emb_of X hx) hx.good
  refine ae_map_of_ae' (push_meas1 X hκ) (stdAe_pair (hJ.mono fun _ h => h.good)) (stdAe_pair h1) ?_
  filter_upwards [hq,hJ] with x h2 h3
  show q (imgM X x.1,_)
  rwa [imgM_eq X h3]

theorem pull_stop1 (hE : ExitPrescription p m₀ B J) (hQ : ∀ J', ExitPrescription p m₀ B J' → J' = J) (hUd : properData U m₀)
    {τ : PlaneRay → ℝ} (hτ : exitStop (win (f '' points B)) (J.map (push1 X p ℓ)) τ) : exitStop B J (pullT f a h B τ) ∧
      ∀ᵐ x ∂J, τ (imgE f a h B x.1) ≤ (imgE f a h B x.1).exitTime (win (f '' points B)) := by
  have := hE.1.1
  have hJ : ∀ᵐ x ∂J, Adm p B x.1 := hE.2.1
  refine pull_stop X hE hQ hUd p.σ ⟨?_,?_⟩
  · have e1 : (J.map (push X p.σ)).map Prod.fst = (J.map (push1 X p ℓ)).map Prod.fst := by
      rw [Measure.map_map measurable_fst (push_meas X p.σ),Measure.map_map measurable_fst (push_meas1 X hκ)]; rfl
    rw [e1]; exact hτ.1
  · refine ae_push X hJ p.σ (q := fun y => τ y.1 ≤ y.1.exitTime (win (f '' points B))) ?_
    filter_upwards [ae_of_ae_map (push_meas1 X hκ).aemeasurable hτ.2,hJ] with x h2 h3
    have h4 : τ (imgM X x.1) ≤ (imgM X x.1).exitTime (win (f '' points B)) := h2
    rwa [imgM_eq X h3] at h4

end

variable (t : Twist (points U) f a ℓ) (hz : (0 : ℂ) ∈ interior C)
include t hz

/-- **The pushed law satisfies the exit prescription of the image window.** -/
theorem push_prescr1 (hE : ExitPrescription p m₀ B J) (hQ : ∀ J', ExitPrescription p m₀ B J' → J' = J)
    (hUd : properData U m₀) : ExitPrescription p (meanI g (cor p a ℓ g) 1 m₀) (win (f '' points B)) (J.map (push1 X p ℓ)) := by
  have R : Src (points U) (points V) f g a C O h C' O' h' ℓ := ⟨X.S,t,hz⟩
  have hκ := R.cor_harmonic p
  have := hE.1.1
  have hJ : ∀ᵐ x ∂J, Adm p B x.1 := hE.2.1
  have hg := ae_good hJ
  have hUz : LQGMetric.ZBAdmissible U := hUd.1.2
  have hm := hUd.2.2.2.2
  have hΦ := push_meas1 X hκ
  have hprob : IsProbabilityMeasure (J.map (push1 X p ℓ)) := ⟨by rw [Measure.map_apply hΦ MeasurableSet.univ,preimage_univ]; exact measure_univ⟩
  have hadm : ∀ᵐ y ∂J.map (push1 X p ℓ), Adm p (win (f '' points B)) y.1 :=
    ae_push1 X hκ hJ (hJ.mono fun x hx => adm_ray X hx)
  have hg' := ae_good hadm
  refine ⟨gff_map (harm_loc (meanI_harm1 X.S.c hκ hm)) (fldI_gff1 X.S.c hκ hUz hm hE.1) hprob measurable_snd ?_,hadm,fun τ hτ => ?_⟩
  · rw [Measure.map_map measurable_snd hΦ]; rfl
  · obtain ⟨hσ,hle⟩ := pull_stop1 X hκ hE hQ hUd hτ
    obtain ⟨M,hMg,hMG⟩ := hE.2.2 _ hσ
    set F' : ExitPair V → ℝ × PlaneRay := fun y => (τ y.1,y.1.absolute (τ y.1)) with hF'
    have hFe : ∀ᵐ x ∂J, F' (push1 X p ℓ x) = (τ (imgE f a h B x.1),(imgE f a h B x.1).absolute (τ (imgE f a h B x.1))) := by
      filter_upwards [hJ] with x hx
      show (τ (imgM X x.1),(imgM X x.1).absolute (τ (imgM X x.1))) = _
      rw [imgM_eq X hx]
    -- the two records determine one another
    have hsw : Measurable fun z : ℝ × PlaneRay => (z.2,z.1) := measurable_snd.prodMk measurable_fst
    have hσe : readSigma J (rec (pullT f a h B τ)) = readSigma J (fun x => F' (push1 X p ℓ x)) := by
      refine readSigma_eq (G := fun z => (clkM X (z.2,z.1),rayM X (z.2,z.1))) (G' := fun z => (clkM X.symm (z.2,z.1),rayM X.symm (z.2,z.1)))
        (((clkM_meas X).comp hsw).prodMk ((rayM_meas X).comp hsw)) (((clkM_meas X.symm).comp hsw).prodMk ((rayM_meas X.symm).comp hsw)) ?_ ?_
      · filter_upwards [hFe,hle,hJ] with x h1 h2 h3
        rw [h1]; exact rec_fwd X h3 h2
      · filter_upwards [hFe,hle,hJ] with x h1 h2 h3
        rw [h1]; exact rec_bwd X h3 h2
    have hKc : ∀ᵐ x ∂J, IsCompact (x.1.trace (pullT f a h B τ x.1)) ∧ x.1.trace (pullT f a h B τ x.1) ⊆ points U := by
      filter_upwards [hJ,hσ.2] with x h1 h2 using adm_trace h1 X.exB h2
    have h1 := green_fldI1 X.S.c hκ hKc hMG
    rw [show readSigma J (fun x : ExitPair U => (pullT f a h B τ x.1,x.1.absolute (pullT f a h B τ x.1))) = _ from hσe] at h1
    obtain ⟨k,hk,hkM,hkG⟩ := greenGiven_map (h' := Prod.snd) hΦ (stdAe_pair hg) (stdAe_pair hg') (aemeasurable_record hg' hτ.1.1)
      (F' := F') (Eventually.of_forall fun _ => rfl) measurable_snd (fun _ => rfl) (A' := fun y => points V \ y.1.trace (τ y.1)) (by
        filter_upwards [hJ,hle] with x h2 h3
        obtain ⟨h4,h5⟩ := pullT_spec X h2 h3
        show _ = points V \ (imgM X x.1).trace (τ (imgM X x.1))
        rw [imgM_eq X h2,← h5]
        exact congrArg _ (img_trace X.S (emb_of X h2) h4).symm) h1
    refine ⟨fun y => k (F' y),?_,hkG⟩
    refine ae_push1 X hκ hJ (q := fun y => y.1.grounded p (meanI g (cor p a ℓ g) 1 m₀) (τ y.1) (k (F' y))) ?_
    filter_upwards [hMg,hkM,hFe,hle,hJ] with x h2 h3 h4 h5 h6
    obtain ⟨h7,h8⟩ := pullT_spec X h6 h5
    have h9 := grounded_img R (emb_of X h6) hUz hm p h7 h2
    rw [h8,h3,h4] at h9
    exact h9

/-- **The image of the exit law is the exit law of the image.** -/
theorem law_img1 (hO : OneExit p) (hm : properData U m₀) :
    exitJoint p (meanI g (cor p a ℓ g) 1 m₀) (win (f '' points B)) V = (exitJoint p m₀ B U).map (push1 X p ℓ) := by
  have R : Src (points U) (points V) f g a C O h C' O' h' ℓ := ⟨X.S,t,hz⟩
  obtain ⟨h1,h2⟩ := joint_spec hO hm X.exB
  exact ((joint_spec hO (img_data1 X.S.c (R.cor_harmonic p) hm) (img_exit X.S.c X.exB)).2 _ (push_prescr1 X t hz h1 h2 hm)).symm

end IGBlueprint.Lib.N72_0Fin.Cov
