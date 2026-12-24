import IGBlueprint.Lib.P10bChartGround

/-! # The exit law through a chart, for every good seed

The image of the exit law under the chart, with the chart correction added to the field, is the
exit law of the image (`chartExitLaw`). -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped NNReal Real

namespace IGBlueprint.PrintedIV.P10bChart
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N24_3Fin IGBlueprint.Lib.N26_1Fin IGBlueprint.Lib.N21_2Fin
open IGBlueprint.Lib.N22_1Fin
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm

section Same
variable {U V : Window} {f g : ℂ → ℂ} {a χ : ℂ → ℝ} (c : Ch (points U) (points V) f g a)
  (hχ : Harmonic (points V) χ)
include c hχ

omit c in
theorem chi_cont : ContinuousOn χ (points V) := fun z hz =>
  (HarmonicAt.analyticAt (hχ z hz)).continuousAt.continuousWithinAt

theorem fldN_ap (M : Fld U) {φ : Test V} {ψ : Test U} (hp : IsPush g V φ ψ) :
    pullAdd V g χ M φ = M ψ + ∫ z, χ z*φ z :=
  hp.apply c.gd c.gbij.injOn c.gbij.mapsTo (chi_cont hχ) M

theorem fldN_meas : Measurable (pullAdd V g χ : Fld U → Fld V) := by
  refine N25_2.measurable_fld_iff.2 fun φ => ?_
  obtain ⟨ψ,hp,-⟩ := push_ex c φ
  have e : (fun M : Fld U => pullAdd V g χ M φ) = fun M => M ψ + ∫ z, χ z*φ z :=
    funext fun M => fldN_ap c hχ M hp
  rw [e]
  exact (N25_2.measurable_eval ψ).add_const _

theorem meanN_pair {m₀ : ℂ → ℝ} (hm : Harmonic (points U) m₀) {φ : Test V} {ψ : Test U} (hp : IsPush g V φ ψ) :
    ∫ z, meanN g χ m₀ z*φ z = (∫ z, m₀ z*ψ z) + ∫ z, χ z*φ z := by
  rw [hp.integral c.gd c.gbij.injOn c.gbij.mapsTo,← integral_add]
  · refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    show (m₀ (g z) + χ z)*φ z = m₀ (g z)*φ z + χ z*φ z
    ring
  · exact integrable_mul_test φ fun z hz => ContinuousAt.comp (g := m₀)
      (HarmonicAt.analyticAt (hm _ (c.gmem (φ.tsupport_subset hz)))).continuousAt
      (c.gd.continuousOn.continuousAt (c.oV.mem_nhds (φ.tsupport_subset hz)))
  · exact integrable_mul_test φ fun z hz => (chi_cont hχ).continuousAt (c.oV.mem_nhds (φ.tsupport_subset hz))

theorem fldN_gff (hU : ZBAdmissible U) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {H : Ω → Fld U} {m₀ : ℂ → ℝ}
    (hm : Harmonic (points U) m₀) (hG : GFF P H m₀) : GFF P (fun ω => pullAdd V g χ (H ω)) (meanN g χ m₀) := by
  have := hG.1
  refine gff_of_char (adm_img c hU) (harm_loc (meanN_harm c hm hχ)) ((fldN_meas c hχ).comp hG.2.1) fun φ => ?_
  obtain ⟨ψ,hp,-⟩ := push_ex c φ
  have h1 := gff_char hU hG ψ
  simp only [fldN_ap c hχ _ hp]
  have e : ∀ ω, cis (H ω ψ + ∫ z, χ z*φ z) = cis (H ω ψ)*cis (∫ z, χ z*φ z) := fun ω => cis_mul _ _
  simp only [e]
  rw [integral_mul_const,h1,meanN_pair c hχ hm hp,green_img c φ φ hp hp]
  unfold charGaussian cis
  rw [← Complex.exp_add]; congr 1; push_cast; ring

theorem green_fldN {Ω : Type} {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure[mΩ] Ω}
    [IsFiniteMeasure P] {H M : Ω → Fld U} {K : Ω → Set ℂ}
    (hK : ∀ᵐ ω ∂P, IsCompact (K ω) ∧ K ω ⊆ points U) (hG : GreenGiven P G H M (fun ω => points U \ K ω)) :
    GreenGiven P G (fun ω => pullAdd V g χ (H ω)) (fun ω => pullAdd V g χ (M ω)) (fun ω => points V \ f '' K ω) := by
  obtain ⟨h1,h2,h3⟩ := hG
  refine ⟨(fldN_meas c hχ).comp_aemeasurable h1,fun B hB => h2 _ (fldN_meas c hχ hB),fun φ => ?_⟩
  obtain ⟨ψ,hp,-⟩ := push_ex c φ
  simp only [fldN_ap c hχ _ hp,cis_mul,charG_add]
  have e1 : (fun ω => cis (H ω ψ)*cis (∫ z, χ z*φ z)) = cis (∫ z, χ z*φ z) • fun ω => cis (H ω ψ) :=
    funext fun ω => mul_comm _ _
  rw [e1]
  refine (condExp_smul _ _ G).trans ?_
  filter_upwards [h3 ψ,hK] with ω h4 h5
  have h6 : IsCompact (f '' K ω) := h5.1.image_of_continuousOn (c.fd.continuousOn.mono h5.2)
  have h7 : greenCov (points U \ K ω) ψ ψ = greenCov (points V \ f '' K ω) φ φ :=
    green_push c.gd c.gbij h5.1.isClosed h6.isClosed
      (fun z hz => ⟨fun h => ⟨g z,h,c.fg hz⟩,fun ⟨y,hy,hyz⟩ => by rw [← hyz,c.gf (h5.2 hy)]; exact hy⟩) hp hp
  rw [Pi.smul_apply,h4,h7,smul_eq_mul,mul_comm]

theorem img_dataN {m₀ : ℂ → ℝ} (hm : properData U m₀) : properData V (meanN g χ m₀) := by
  refine ⟨⟨⟨0,c.zV⟩,adm_img c hm.1.2⟩,⟨⟨0,c.zV⟩,c.scV.isPreconnected⟩,c.zV,?_,meanN_harm c hm.2.2.2.2 hχ⟩
  intro h
  exact c.scV.ne_univ (by rw [h]; rfl)

end Same

variable {U V : Window} {f g : ℂ → ℂ} {a ℓ χ : ℂ → ℝ} {C O : Set ℂ} {h : ℝ} {C' O' : Set ℂ} {h' : ℝ} {B : Window}
  (X : Ctx U V f g a C O h C' O' h' B) {p : Seed} {m₀ : ℂ → ℝ} {J : Measure (ExitPair U)}

/-- The map of exit pairs with the correction `χ`. -/
def pushN (X : Ctx U V f g a C O h C' O' h' B) (χ : ℂ → ℝ) (x : ExitPair U) : ExitPair V :=
  (imgM X x.1,pullAdd V g χ x.2)

section Push
variable (hχ : Harmonic (points V) χ)
include X hχ

theorem pushN_meas : Measurable (pushN X χ) :=
  ((imgM_meas X).comp measurable_fst).prodMk ((fldN_meas X.S.c hχ).comp measurable_snd)

theorem ae_pushN [IsFiniteMeasure J] (hJ : ∀ᵐ x ∂J, Adm p B x.1) {q : ExitPair V → Prop}
    (hq : ∀ᵐ x ∂J, q (imgE f a h B x.1,pullAdd V g χ x.2)) : ∀ᵐ y ∂J.map (pushN X χ), q y := by
  have h1 : ∀ᵐ y ∂J.map (pushN X χ), y.1 ∈ Good := by
    refine (ae_map_iff (pushN_meas X hχ).aemeasurable (measurable_fst measurableSet_good)).2 ?_
    filter_upwards [hJ] with x hx
    show imgM X x.1 ∈ Good
    rw [imgM_eq X hx]; exact img_good X.S (emb_of X hx) hx.good
  refine ae_map_of_ae' (pushN_meas X hχ) (stdAe_pair (hJ.mono fun _ h => h.good)) (stdAe_pair h1) ?_
  filter_upwards [hq,hJ] with x h2 h3
  show q (imgM X x.1,_)
  rwa [imgM_eq X h3]

theorem of_ae_pushN (hJ : ∀ᵐ x ∂J, Adm p B x.1) {q : ExitPair V → Prop} (hq : ∀ᵐ y ∂J.map (pushN X χ), q y) :
    ∀ᵐ x ∂J, q (imgE f a h B x.1,pullAdd V g χ x.2) := by
  filter_upwards [ae_of_ae_map (pushN_meas X hχ).aemeasurable hq,hJ] with x h2 h3
  have h4 : q (imgM X x.1,_) := h2
  rwa [imgM_eq X h3] at h4

/-- A stop of the image law pulls back to a stop: it only sees the ray. -/
theorem pull_stopN (hE : ExitPrescription p m₀ B J) (hQ : ∀ J', ExitPrescription p m₀ B J' → J' = J)
    (hUd : properData U m₀) {τ : PlaneRay → ℝ} (hτ : exitStop (win (f '' points B)) (J.map (pushN X χ)) τ) :
    exitStop B J (pullT f a h B τ) ∧
      ∀ᵐ x ∂J, τ (imgE f a h B x.1) ≤ (imgE f a h B x.1).exitTime (win (f '' points B)) := by
  have := hE.1.1
  have hJ : ∀ᵐ x ∂J, Adm p B x.1 := hE.2.1
  have hle := of_ae_pushN X hχ hJ (q := fun y => τ y.1 ≤ y.1.exitTime (win (f '' points B))) hτ.2
  have e : (J.map (push X 0)).map Prod.fst = (J.map (pushN X χ)).map Prod.fst := by
    rw [Measure.map_map measurable_fst (push_meas X 0),Measure.map_map measurable_fst (pushN_meas X hχ)]; rfl
  refine pull_stop X hE hQ hUd 0 (τ := τ) ⟨?_,?_⟩
  · rw [e]; exact hτ.1
  · exact ae_push X hJ 0 (q := fun y => τ y.1 ≤ y.1.exitTime (win (f '' points B))) hle

end Push

/-- **The pushed law satisfies the exit prescription of the image window.** -/
theorem push_prescrN (hq0 : 0 < p.q) (hℓ : ChartTurn (InteriorChart.mk U V f g a) ℓ)
    (hE : ExitPrescription p m₀ B J) (hQ : ∀ J', ExitPrescription p m₀ B J' → J' = J)
    (hUd : properData U m₀) :
    ExitPrescription p (meanN g (chartAdd g a ℓ p) m₀) (win (f '' points B))
      (J.map (pushN X (chartAdd g a ℓ p))) := by
  obtain ⟨hℓc,hℓ0,hℓa⟩ := hℓ
  have hχ := chart_harm X.S hℓc hℓa p
  set χ := chartAdd g a ℓ p with hχd
  have := hE.1.1
  have hJ : ∀ᵐ x ∂J, Adm p B x.1 := hE.2.1
  have hg := ae_good hJ
  have hUz : LQGMetric.ZBAdmissible U := hUd.1.2
  have hm := hUd.2.2.2.2
  have hΦ := pushN_meas X hχ
  have hprob : IsProbabilityMeasure (J.map (pushN X χ)) :=
    ⟨by rw [Measure.map_apply hΦ MeasurableSet.univ,preimage_univ]; exact measure_univ⟩
  have hadm : ∀ᵐ y ∂J.map (pushN X χ), Adm p (win (f '' points B)) y.1 :=
    ae_pushN X hχ hJ (hJ.mono fun x hx => adm_ray X hx)
  have hg' := ae_good hadm
  refine ⟨gff_map (harm_loc (meanN_harm X.S.c hm hχ)) (fldN_gff X.S.c hχ hUz hm hE.1) hprob measurable_snd ?_,
    hadm,fun τ hτ => ?_⟩
  · rw [Measure.map_map measurable_snd hΦ]; rfl
  · obtain ⟨hσ,hle⟩ := pull_stopN X hχ hE hQ hUd hτ
    obtain ⟨M,hMg,hMG⟩ := hE.2.2 _ hσ
    set F' : ExitPair V → ℝ × PlaneRay := fun y => (τ y.1,y.1.absolute (τ y.1)) with hF'
    have hFe : ∀ᵐ x ∂J, F' (pushN X χ x) = (τ (imgE f a h B x.1),(imgE f a h B x.1).absolute (τ (imgE f a h B x.1))) := by
      filter_upwards [hJ] with x hx
      show (τ (imgM X x.1),(imgM X x.1).absolute (τ (imgM X x.1))) = _
      rw [imgM_eq X hx]
    -- the two records determine one another
    have hsw : Measurable fun z : ℝ × PlaneRay => (z.2,z.1) := measurable_snd.prodMk measurable_fst
    have hσe : readSigma J (rec (pullT f a h B τ)) = readSigma J (fun x => F' (pushN X χ x)) := by
      refine readSigma_eq (G := fun z => (clkM X (z.2,z.1),rayM X (z.2,z.1))) (G' := fun z => (clkM X.symm (z.2,z.1),rayM X.symm (z.2,z.1)))
        (((clkM_meas X).comp hsw).prodMk ((rayM_meas X).comp hsw)) (((clkM_meas X.symm).comp hsw).prodMk ((rayM_meas X.symm).comp hsw)) ?_ ?_
      · filter_upwards [hFe,hle,hJ] with x h1 h2 h3
        rw [h1]; exact rec_fwd X h3 h2
      · filter_upwards [hFe,hle,hJ] with x h1 h2 h3
        rw [h1]; exact rec_bwd X h3 h2
    have hKc : ∀ᵐ x ∂J, IsCompact (x.1.trace (pullT f a h B τ x.1)) ∧ x.1.trace (pullT f a h B τ x.1) ⊆ points U := by
      filter_upwards [hJ,hσ.2] with x h1 h2 using adm_trace h1 X.exB h2
    have h1 := green_fldN X.S.c hχ hKc hMG
    rw [show readSigma J (fun x : ExitPair U => (pullT f a h B τ x.1,x.1.absolute (pullT f a h B τ x.1))) = _ from hσe] at h1
    obtain ⟨k,hk,hkM,hkG⟩ := greenGiven_map (h' := Prod.snd) hΦ (stdAe_pair hg) (stdAe_pair hg') (aemeasurable_record hg' hτ.1.1)
      (F' := F') (Eventually.of_forall fun _ => rfl) measurable_snd (fun _ => rfl) (A' := fun y => points V \ y.1.trace (τ y.1)) (by
        filter_upwards [hJ,hle] with x h2 h3
        obtain ⟨h4,h5⟩ := pullT_spec X h2 h3
        show _ = points V \ (imgM X x.1).trace (τ (imgM X x.1))
        rw [imgM_eq X h2,← h5]
        exact congrArg _ (img_trace X.S (emb_of X h2) h4).symm) h1
    refine ⟨fun y => k (F' y),?_,hkG⟩
    refine ae_pushN X hχ hJ (q := fun y => y.1.grounded p (meanN g χ m₀) (τ y.1) (k (F' y))) ?_
    filter_upwards [hMg,hkM,hFe,hle,hJ] with x h2 h3 h4 h5 h6
    obtain ⟨h7,h8⟩ := pullT_spec X h6 h5
    have h9 := grounded_c X.S (emb_of X h6) hℓc hℓ0 hℓa hUz hm p hq0 h7 h2
    rw [h8,h3,h4] at h9
    exact h9

/-- **The image of the exit law is the exit law of the image, for every good seed.** -/
theorem chartExitLaw : ChartExitLaw := by
  intro p hp hO U V f g a ℓ C O h C' O' h' B X m hm hℓ
  have hχ := chart_harm X.S hℓ.1 hℓ.2.2 p
  obtain ⟨h1,h2⟩ := joint_spec hO hm X.exB
  exact ((joint_spec hO (img_dataN X.S.c hχ hm) (img_exit X.S.c X.exB)).2 _
    (push_prescrN X hp.1 hℓ h1 h2 hm)).symm

end IGBlueprint.PrintedIV.P10bChart
