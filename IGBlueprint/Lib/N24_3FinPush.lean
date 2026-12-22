import IGBlueprint.Lib.N24_3FinPull

/-! # Node 24.3: the image of the exit law is the exit law of the image

The pushed law satisfies the exit prescription in the image window (`push_prescr`). -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped NNReal Real

namespace IGBlueprint.Lib.N24_3Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N22_1Fin

theorem cis_mul (x y : ℝ) : cis (x+y) = cis x*cis y := by
  unfold cis; rw [← Complex.exp_add]; congr 1; push_cast; ring

theorem charG_add (x y v : ℝ) : charGaussian (x+y) v = charGaussian x v*cis y := by
  unfold charGaussian cis; rw [← Complex.exp_add]; congr 1; push_cast; ring

section Same
variable {U V : Window} {f g : ℂ → ℂ} {a : ℂ → ℝ} (c : Ch (points U) (points V) f g a)
  {Ω : Type} {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure[mΩ] Ω}
include c

/-- Conditional Gaussian fields are transported, on the same space. -/
theorem green_fldI [IsFiniteMeasure P] (σ : ℝ) {H M : Ω → Fld U} {K : Ω → Set ℂ}
    (hK : ∀ᵐ ω ∂P, IsCompact (K ω) ∧ K ω ⊆ points U) (hG : GreenGiven P G H M (fun ω => points U \ K ω)) :
    GreenGiven P G (fun ω => fldI V g a σ (H ω)) (fun ω => fldI V g a σ (M ω)) (fun ω => points V \ f '' K ω) := by
  obtain ⟨h1,h2,h3⟩ := hG
  refine ⟨(fldI_meas c σ).comp_aemeasurable h1,fun B hB => h2 _ (fldI_meas c σ hB),fun φ => ?_⟩
  obtain ⟨ψ,hp,-⟩ := push_ex c φ
  simp only [fldI_ap c _ hp,cis_mul,charG_add]
  have e1 : (fun ω => cis (H ω ψ)*cis (∫ z, -σ*a z*φ z)) = cis (∫ z, -σ*a z*φ z) • fun ω => cis (H ω ψ) :=
    funext fun ω => mul_comm _ _
  rw [e1]
  refine (condExp_smul _ _ G).trans ?_
  filter_upwards [h3 ψ,hK] with ω h4 h5
  have h6 : IsCompact (f '' K ω) := h5.1.image_of_continuousOn (c.fd.continuousOn.mono h5.2)
  have h7 : greenCov (points U \ K ω) ψ ψ = greenCov (points V \ f '' K ω) φ φ :=
    green_push c.gd c.gbij h5.1.isClosed h6.isClosed
      (fun z hz => ⟨fun h => ⟨g z,h,c.fg hz⟩,fun ⟨y,hy,hyz⟩ => by rw [← hyz,c.gf (h5.2 hy)]; exact hy⟩) hp hp
  rw [Pi.smul_apply,h4,h7,smul_eq_mul,mul_comm]

end Same

/-- Two records that determine one another give the same observed events. -/
theorem readSigma_eq {Ω H H' : Type} [MeasurableSpace Ω] [MeasurableSpace H] [MeasurableSpace H'] {P : Measure Ω}
    {F : Ω → H} {F' : Ω → H'} {G : H → H'} {G' : H' → H} (hG : Measurable G) (hG' : Measurable G')
    (h1 : ∀ᵐ x ∂P, F' x = G (F x)) (h2 : ∀ᵐ x ∂P, F x = G' (F' x)) : readSigma P F = readSigma P F' := by
  refine MeasurableSpace.ext fun A => ?_
  rw [mem_readSigma,mem_readSigma]
  refine and_congr_right fun _ => ⟨fun ⟨D,hD,hDe⟩ => ⟨G' ⁻¹' D,hG' hD,?_⟩,fun ⟨D,hD,hDe⟩ => ⟨G ⁻¹' D,hG hD,?_⟩⟩
  · filter_upwards [hDe,h2] with x h3 h4
    rw [h3,h4]; rfl
  · filter_upwards [hDe,h1] with x h3 h4
    rw [h3,h4]; rfl

variable {U V : Window} {f g : ℂ → ℂ} {a : ℂ → ℝ} {C O : Set ℂ} {h : ℝ} {C' O' : Set ℂ} {h' : ℝ} {B : Window}
  (X : Ctx U V f g a C O h C' O' h' B) {p : Seed} {m₀ : ℂ → ℝ} {J : Measure (ExitPair U)}

/-- The image record is read from the record. -/
theorem rec_fwd {e : PlaneRay} (hA : Adm p B e) {τ : PlaneRay → ℝ}
    (hτ : τ (imgE f a h B e) ≤ (imgE f a h B e).exitTime (win (f '' points B))) :
    (τ (imgE f a h B e),(imgE f a h B e).absolute (τ (imgE f a h B e))) =
      (clkM X (e.absolute (pullT f a h B τ e),pullT f a h B τ e),rayM X (e.absolute (pullT f a h B τ e),pullT f a h B τ e)) := by
  obtain ⟨h1,h2⟩ := pullT_spec X hA hτ
  set s := pullT f a h B τ e
  have m := emb_of X hA
  have ms := (m.mono h1).congr (SamePast.absolute e s)
  have hg := good_absolute hA.good s
  rw [clkM_eq X hg ms,rayM_eq X hg ms,clk_congr (SamePast.absolute e s) le_rfl,h2]
  refine Prod.ext rfl ?_
  show (imgE f a h B e).absolute _ = _
  rw [← h2]; exact img_hist X.S m h1

/-- The record is read from the image record. -/
theorem rec_bwd {e : PlaneRay} (hA : Adm p B e) {τ : PlaneRay → ℝ}
    (hτ : τ (imgE f a h B e) ≤ (imgE f a h B e).exitTime (win (f '' points B))) :
    (pullT f a h B τ e,e.absolute (pullT f a h B τ e)) =
      (clkM X.symm ((imgE f a h B e).absolute (τ (imgE f a h B e)),τ (imgE f a h B e)),
        rayM X.symm ((imgE f a h B e).absolute (τ (imgE f a h B e)),τ (imgE f a h B e))) := by
  obtain ⟨h1,h2⟩ := pullT_spec X hA hτ
  set s := pullT f a h B τ e
  have m := emb_of X hA
  have ms := m.mono h1
  have hg : (imgE f a h B e).absolute (τ (imgE f a h B e)) ∈ Good := good_absolute (img_good X.S m hA.good) _
  have hi : (imgE f a h B e).absolute (τ (imgE f a h B e)) = imgRay f a h e s := by rw [← h2]; exact img_past X.S m h1
  have mi : Emb g C' C ((imgE f a h B e).absolute (τ (imgE f a h B e))) (τ (imgE f a h B e)) := by
    rw [hi,← h2]; exact Emb.img X.S ms
  rw [clkM_eq X.symm hg mi,rayM_eq X.symm hg mi]
  refine Prod.ext ?_ ?_
  · show s = _
    rw [hi,← h2]; exact (clk_img X.S ms le_rfl).symm
  · show e.absolute s = _
    rw [← h2]; exact (hist_inv X.S m h1).symm

/-- **The pushed law satisfies the exit prescription of the image window.** -/
theorem push_prescr (hp : Flat p) (hE : ExitPrescription p m₀ B J) (hQ : ∀ J', ExitPrescription p m₀ B J' → J' = J)
    (hUd : properData U m₀) : ExitPrescription p (meanI g a p.σ m₀) (win (f '' points B)) (J.map (push X p.σ)) := by
  have := hE.1.1
  have hJ : ∀ᵐ x ∂J, Adm p B x.1 := hE.2.1
  have hg := ae_good hJ
  have hUz : LQGMetric.ZBAdmissible U := hUd.1.2
  have hm := hUd.2.2.2.2
  have hΦ := push_meas X p.σ
  have hprob : IsProbabilityMeasure (J.map (push X p.σ)) := ⟨by rw [Measure.map_apply hΦ MeasurableSet.univ,preimage_univ]; exact measure_univ⟩
  have hadm : ∀ᵐ y ∂J.map (push X p.σ), Adm p (win (f '' points B)) y.1 :=
    ae_push X hJ p.σ (hJ.mono fun x hx => adm_ray X hx)
  have hg' := ae_good hadm
  refine ⟨gff_map (harm_loc (meanI_harm' X.S.c hm)) (fldI_gff X.S.c hUz hm p.σ hE.1) hprob measurable_snd ?_,hadm,fun τ hτ => ?_⟩
  · rw [Measure.map_map measurable_snd hΦ]; rfl
  · obtain ⟨hσ,hle⟩ := pull_stop X hE hQ hUd p.σ hτ
    obtain ⟨M,hMg,hMG⟩ := hE.2.2 _ hσ
    set F' : ExitPair V → ℝ × PlaneRay := fun y => (τ y.1,y.1.absolute (τ y.1)) with hF'
    have hFe : ∀ᵐ x ∂J, F' (push X p.σ x) = (τ (imgE f a h B x.1),(imgE f a h B x.1).absolute (τ (imgE f a h B x.1))) := by
      filter_upwards [hJ] with x hx
      show (τ (imgM X x.1),(imgM X x.1).absolute (τ (imgM X x.1))) = _
      rw [imgM_eq X hx]
    -- the two records determine one another
    have hsw : Measurable fun z : ℝ × PlaneRay => (z.2,z.1) := measurable_snd.prodMk measurable_fst
    have hσe : readSigma J (rec (pullT f a h B τ)) = readSigma J (fun x => F' (push X p.σ x)) := by
      refine readSigma_eq (G := fun z => (clkM X (z.2,z.1),rayM X (z.2,z.1))) (G' := fun z => (clkM X.symm (z.2,z.1),rayM X.symm (z.2,z.1)))
        (((clkM_meas X).comp hsw).prodMk ((rayM_meas X).comp hsw)) (((clkM_meas X.symm).comp hsw).prodMk ((rayM_meas X.symm).comp hsw)) ?_ ?_
      · filter_upwards [hFe,hle,hJ] with x h1 h2 h3
        rw [h1]; exact rec_fwd X h3 h2
      · filter_upwards [hFe,hle,hJ] with x h1 h2 h3
        rw [h1]; exact rec_bwd X h3 h2
    have hKc : ∀ᵐ x ∂J, IsCompact (x.1.trace (pullT f a h B τ x.1)) ∧ x.1.trace (pullT f a h B τ x.1) ⊆ points U := by
      filter_upwards [hJ,hσ.2] with x h1 h2 using adm_trace h1 X.exB h2
    have h1 := green_fldI X.S.c p.σ hKc hMG
    rw [show readSigma J (fun x : ExitPair U => (pullT f a h B τ x.1,x.1.absolute (pullT f a h B τ x.1))) = _ from hσe] at h1
    obtain ⟨k,hk,hkM,hkG⟩ := greenGiven_map (h' := Prod.snd) hΦ (stdAe_pair hg) (stdAe_pair hg') (aemeasurable_record hg' hτ.1.1)
      (F' := F') (Eventually.of_forall fun _ => rfl) measurable_snd (fun _ => rfl) (A' := fun y => points V \ y.1.trace (τ y.1)) (by
        filter_upwards [hJ,hle] with x h2 h3
        obtain ⟨h4,h5⟩ := pullT_spec X h2 h3
        show _ = points V \ (imgM X x.1).trace (τ (imgM X x.1))
        rw [imgM_eq X h2,← h5]
        exact congrArg _ (img_trace X.S (emb_of X h2) h4).symm) h1
    refine ⟨fun y => k (F' y),?_,hkG⟩
    refine ae_push X hJ p.σ (q := fun y => y.1.grounded p (meanI g a p.σ m₀) (τ y.1) (k (F' y))) ?_
    filter_upwards [hMg,hkM,hFe,hle,hJ] with x h2 h3 h4 h5 h6
    obtain ⟨h7,h8⟩ := pullT_spec X h6 h5
    have h9 := grounded_img X.S (emb_of X h6) hUz hm hp h7 h2
    rw [h8,h3,h4] at h9
    exact h9

end IGBlueprint.Lib.N24_3Fin
