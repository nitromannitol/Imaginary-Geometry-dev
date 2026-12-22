import IGBlueprint.Lib.N22_1EntranceAbsolute
import IGBlueprint.Lib.N22_1AbsoluteLaw
import IGBlueprint.Lib.N22_1GivenPullAE
import IGBlueprint.Lib.N22_1GreenPush
import IGBlueprint.Lib.N22_1GreenOfGiven
import IGBlueprint.Lib.N25_1EntranceAligned
import IGBlueprint.Lib.N25_1Positive
import IGBlueprint.Lib.N29_2IndexExtension
import IGBlueprint.Lib.N29_1AlignmentOrbit
import IGBlueprint.Lib.N27_1_CutHelpers
import IGBlueprint.Lib.N27_1_CutPlane
import IGBlueprint.Lib.N21_3Char
import IGBlueprint.Lib.N21_3Adm
import IGBlueprint.Lib.N26_1ShiftInvariance
import IGBlueprint.Lib.N21_2PlaneCode
import IGBlueprint.Lib.AeFactor
import IGBlueprint.Lib.N20_0RecordMeas

/-! Node 27.5 banks: the conditional law of a plane sample at a fixed time of
its entrance ray, for every good seed. The pair made of the ray and the lift of
the field aligned with it has the same law as the pair built from the absolute
entrance data, so the conditional Gaussian field given the record at that time
is carried to the sample. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped Real Classical

namespace IGBlueprint.Lib.N27_5
open IGBlueprint IGBlueprint.Lib

/-- The complement of the ray at time `q`, read from countably many points. -/
def slitWindow (q : ℝ) (e : PlaneRay) : Window :=
  win (closure (insert 0 (range fun r : ℚ => e.η (min (r:ℝ) q))))ᶜ

theorem points_slitWindow (q : ℝ) (e : PlaneRay) :
    points (slitWindow q e) = (closure (insert 0 (range fun r : ℚ => e.η (min (r:ℝ) q))))ᶜ :=
  isClosed_closure.isOpen_compl.interior_eq

theorem measurable_planeEta (u : ℝ) : Measurable fun e : PlaneRay => e.η u :=
  (measurable_pi_apply u).comp
    ((measurable_fst.comp (measurable_snd.comp (measurable_snd.comp N21_3.measurable_rayObs))))

theorem measurable_slitWindow (q : ℝ) : Measurable (slitWindow q) := by
  refine measurable_generateFrom ?_
  rintro _ ⟨W, hW, rfl⟩
  have he : slitWindow q ⁻¹' {V : Window | (W \ points V).Nonempty} =
      {_e : PlaneRay | (0:ℂ) ∈ W} ∪ ⋃ r : ℚ, (fun e : PlaneRay => e.η (min (r:ℝ) q)) ⁻¹' W := by
    ext e
    rw [mem_preimage, mem_setOf_eq, points_slitWindow, sdiff_compl, inter_comm,
      closure_inter_open_nonempty_iff hW]
    constructor
    · rintro ⟨z, hz, hzW⟩
      rcases hz with rfl | ⟨r, rfl⟩
      · exact Or.inl hzW
      · exact Or.inr (mem_iUnion.2 ⟨r, hzW⟩)
    · rintro (h | h)
      · exact ⟨0, mem_insert _ _, h⟩
      · obtain ⟨r, hr⟩ := mem_iUnion.1 h
        exact ⟨_, mem_insert_of_mem _ ⟨r, rfl⟩, hr⟩
  rw [he]
  exact (MeasurableSet.const _).union
    (MeasurableSet.iUnion fun r => measurable_planeEta _ hW.measurableSet)

theorem slitWindow_eq {q : ℝ} {e : PlaneRay} (hg : e.geometricTo q) :
    points (slitWindow q e) = e.outside q := by
  rw [points_slitWindow]
  change _ = (e.trace q)ᶜ
  congr 1
  apply Subset.antisymm
  · refine closure_minimal (insert_subset_insert (range_subset_iff.2 fun r => ?_))
      (N21_3.isClosed_trace e q hg.1 hg.2.2.1)
    exact ⟨_, mem_Iic.2 (min_le_right _ _), rfl⟩
  · rintro z (rfl | ⟨s, hs, rfl⟩)
    · exact subset_closure (mem_insert _ _)
    · apply closure_mono (subset_insert _ _)
      have hs' : s ∈ closure (range fun r : ℚ => min (r:ℝ) q) := by
        have h := map_mem_closure (f := fun x : ℝ => min x q) (t := range fun r : ℚ => min (r:ℝ) q)
          (continuous_id.min continuous_const) (Rat.denseRange_cast (𝕜 := ℝ) s)
          (by rintro _ ⟨r, rfl⟩; exact ⟨r, rfl⟩)
        simpa only [min_eq_left (show s ≤ q from hs)] using h
      have hsub : range (fun r : ℚ => min (r:ℝ) q) ⊆ Iic q := by
        rintro _ ⟨r, rfl⟩
        exact mem_Iic.2 (min_le_right _ _)
      have h := ((hg.2.2.1 s hs).mono hsub).mem_closure_image hs'
      rw [← range_comp] at h
      exact h

theorem measurable_planeIndex (q : ℝ) : Measurable fun e : PlaneRay => e.index q := by
  have h2 : fullTurn ≠ 0 := by
    unfold fullTurn
    positivity
  have he : (fun e : PlaneRay => e.index q) =
      fun e => ⌊(e.U q - (cis (e.U q)).arg) / fullTurn⌋ := by
    funext e
    have h : e.U q - (cis (e.U q)).arg = (e.index q : ℝ) * fullTurn := N22_1.index_spec e q
    rw [h, mul_div_cancel_right₀ _ h2, Int.floor_intCast]
  rw [he]
  have hU : Measurable fun e : PlaneRay => e.U q :=
    (measurable_pi_apply q).comp (measurable_fst.comp N21_3.measurable_rayObs)
  have hcis : Continuous cis := by
    unfold cis
    fun_prop
  exact ((hU.sub (Complex.measurable_arg.comp (hcis.measurable.comp hU))).div_const _).floor

theorem measurable_planeRecord (ρ q : ℝ) : Measurable fun e : PlaneRay => e.record ρ q := by
  have eq : (fun e : PlaneRay => e.record ρ q) = N21_3.recMap ρ q ∘
      (fun e : PlaneRay => (q, e.past q, CircleWord.reciprocal 0 0 ρ)) :=
    funext fun e => N21_3.record_eq e ρ (le_refl _)
  rw [eq]
  exact (N21_3.measurable_recMap ρ q).comp
    (measurable_const.prodMk ((N21_3.measurable_past q).prodMk measurable_const))

theorem measurable_shift_pair {X : Type} [MeasurableSpace X] {g : X → PlaneField} {c : X → ℝ}
    (hg : Measurable g) (hc : Measurable c) : Measurable fun x => shift (g x) (c x) := by
  refine LQGMetric.measurable_distOn_iff.2 fun ψ => ?_
  have e : (fun x => shift (g x) (c x) ψ) = fun x => g x ψ + c x * mass ψ := by
    funext x
    rw [N21_2.shift_apply_window]
  rw [e]
  exact ((LQGMetric.measurable_distOn_apply ψ).comp hg).add (hc.mul_const _)

/-- At a fixed time of the entrance ray, the aligned field is the recorded mean
plus a field which is a zero boundary Gaussian field given the record. -/
theorem plane_stage {p : Seed} (hp : p.good) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {H : Ω → PlaneField} {e : Ω → PlaneRay}
    (hlaw : HasLawOn P (fun x => (e x, reduceField p.r (H x))) (entrance p))
    (hal : ∀ᵐ x ∂P, ∃ i : ℤ, ((e x).addIndex i).aligned p (H x)) (q : ℝ) :
    ∃ Y : Ω → PlaneField, AEMeasurable Y P ∧
      GreenGiven P (readSigma P (fun x => (e x).record p.ρ q)) Y (fun _ => 0)
        (fun x => (e x).outside q) ∧
      ∀ᵐ x ∂P, (e x).generated ∧ (e x).hasBanks p q ∧
        ∀ i : ℤ, ((e x).addIndex i).aligned p (H x) →
          Represents (H x - Y x) ((e x).outside q)
            (fun z => ((e x).addIndex i).mean p q z) := by
  have hr : 0 < p.r := N21_2.seed_r_pos hp
  have hent := N24_5.isEntrance hp
  have hgen : ∀ᵐ z ∂entrance p, z.1.generated :=
    hent.2.2.1.mono fun z hz t => (hz.2 t).1
  obtain ⟨Q, hQ, F, hF, hRay, hCuts, hRed, hAnchor, hBanks, hData⟩ :=
    N22_1.exists_absolute_entrance_data p hp
  obtain ⟨Ω₀, _, P₀, _, h₀, hh⟩ := LQGMetric.GFFExist.exists_normalizedWPGFF
  have hlawQ := N22_1.absolute_law_from_entrance_data p hp hh.1 Q F hF hRay hCuts hRed hAnchor
    hBanks hData
  have hJoin := hlawQ.1
  have hA := N25_1.entrance_aligned_of_absolute_law p hp Q F hF hJoin hRed hlawQ.2.2.2.2
  have hτ : RecordStop p.rayLaw PlaneRay.past (fun _ => q) := by
    have h := N21_3.recordStop_const (entrance p) q
    rwa [hent.1.1] at h
  obtain ⟨K, hK, hGiven, hGauss, hRep⟩ := hData _ hτ
  letI := hK
  obtain ⟨I, hI, hIspec⟩ := N29_2.exists_measurable_alignedIndex hp
  -- the aligned lift as a measurable function of the ray and the reduced field
  let r0 := N21_2.anchorLift (N21_2.seed_r_pos hp) N21_2.mass_entrancePlaneAnchor
  have hr0 : Measurable r0 := N21_2.measurable_anchorLift _ _
  let Φ : PlaneRay × WPField p.r → PlaneRay × PlaneField := fun z =>
    (z.1, shift (r0 z.2) (-(I (z.1, r0 z.2) : ℝ) * p.r))
  have hΦ : Measurable Φ := by
    have h0 : Measurable fun z : PlaneRay × WPField p.r => r0 z.2 := hr0.comp measurable_snd
    have hIm : Measurable fun z : PlaneRay × WPField p.r => (I (z.1, r0 z.2) : ℝ) :=
      (measurable_from_top (f := fun n : ℤ => (n:ℝ))).comp
        (hI.comp (measurable_fst.prodMk h0))
    exact measurable_fst.prodMk (measurable_shift_pair h0 (hIm.neg.mul_const _))
  have hlift : ∀ (a : PlaneRay) (h : PlaneField), a.generated → ∀ i : ℤ,
      (a.addIndex i).aligned p h → Φ (a, reduceField p.r h) = (a, shift h (-(i:ℝ) * p.r)) := by
    intro a h ha i hi
    obtain ⟨k, hk⟩ : ∃ k : ℤ, r0 (reduceField p.r h) = shift h ((k:ℝ) * p.r) :=
      ⟨_, rfl⟩
    have hf := (N24_5Ray.atTip_of_generated ha 0).1
    have h1 := N29_1.aligned_add_int hf hi k
    have h2 := hIspec a _ ha _ h1
    refine Prod.ext rfl ?_
    change shift (r0 (reduceField p.r h)) (-(I (a, r0 (reduceField p.r h)) : ℝ) * p.r) = _
    rw [hk, h2, N21_2.shift_shift]
    congr 1
    push_cast
    ring
  -- the model pair
  let φQ : N21_2.EntranceSample → PlaneRay × PlaneField := fun y => ((N21_2.entranceJoin p y).1, F y)
  have hφQ : Measurable φQ :=
    (measurable_fst.comp (N21_2.measurable_entranceJoin p)).prodMk hF
  have hQgen : ∀ᵐ y ∂Q, (N21_2.entranceJoin p y).1.generated :=
    ae_of_ae_map (N21_2.measurable_entranceJoin p).aemeasurable (hJoin.symm ▸ hgen)
  have hQΦ : (fun y => Φ (N21_2.entranceJoin p y)) =ᵐ[Q] φQ := by
    filter_upwards [hQgen, hA, hRed] with y hy ha hred
    have h0 : ((N21_2.entranceJoin p y).1.addIndex 0).aligned p (F y) := by
      have he : (N21_2.entranceJoin p y).1.addIndex 0 = (N21_2.entranceJoin p y).1 := by
        unfold PlaneRay.addIndex
        simp
      rwa [he]
    have h := hlift _ _ hy 0 h0
    have hz : N21_2.entranceJoin p y =
        ((N21_2.entranceJoin p y).1, reduceField p.r (F y)) :=
      Prod.ext rfl hred.symm
    rw [hz]
    refine h.trans (Prod.ext rfl ?_)
    change shift (F y) (-((0:ℤ):ℝ) * p.r) = F y
    rw [show -((0:ℤ):ℝ) * p.r = 0 by simp, N21_2.shift_zero]
  -- the sample pair
  set ψ := fun x => Φ (e x, reduceField p.r (H x)) with hψdef
  have hψ : AEMeasurable ψ P := hΦ.comp_aemeasurable hlaw.1
  set ψm := hψ.mk ψ with hψmdef
  have hψm : Measurable ψm := hψ.measurable_mk
  have hlawψ : P.map ψm = Q.map φQ := by
    rw [← Measure.map_congr hψ.ae_eq_mk]
    have h1 : P.map ψ = (entrance p).map Φ := by
      rw [← hlaw.2, AEMeasurable.map_map_of_aemeasurable hΦ.aemeasurable hlaw.1]
      rfl
    rw [h1, ← hJoin, Measure.map_map hΦ (N21_2.measurable_entranceJoin p)]
    exact Measure.map_congr hQΦ
  have hPgen : ∀ᵐ x ∂P, (e x).generated :=
    ae_of_ae_map hlaw.1 (hlaw.2.symm ▸ hgen)
  have hrel : ∀ᵐ x ∂P, (ψm x).1 = e x ∧
      ∀ i : ℤ, ((e x).addIndex i).aligned p (H x) →
        (ψm x).2 = shift (H x) (-(i:ℝ) * p.r) := by
    filter_upwards [hPgen, hψ.ae_eq_mk] with x hx hm
    have hm' : ψm x = ψ x := hm.symm
    refine ⟨by rw [hm'], fun i hi => ?_⟩
    rw [hm']
    exact congrArg Prod.snd (hlift _ _ hx i hi)
  -- the law given the record, carried to the sample
  let H' : PlaneRay × PlaneField → N21_2.CutRec := fun z => z.1.record p.ρ q
  have hH' : Measurable H' := (measurable_planeRecord p.ρ q).comp measurable_fst
  let G' : PlaneRay × PlaneField → PlaneField := fun z =>
    shift z.2 (-(z.1.index q : ℝ) * p.r)
  have hG' : Measurable G' := by
    have hi : Measurable fun z : PlaneRay × PlaneField => (z.1.index q : ℝ) :=
      (measurable_from_top (f := fun n : ℤ => (n:ℝ))).comp
        ((measurable_planeIndex q).comp measurable_fst)
    exact measurable_shift_pair measurable_snd (hi.neg.mul_const _)
  have hμ : Given (Q.map φQ) H' G' K :=
    N20_0.given_map_of_comp (R := φQ) hφQ hH'.aemeasurable hG'.aemeasurable K.measurable hGiven
  have hPm : Given (P.map ψm) H' G' K := by
    rw [hlawψ]
    exact hμ
  have hP : Given P (H' ∘ ψm) (G' ∘ ψm) K := N22_1.given_pull_ae hψm K hPm
  let M : N21_2.CutRec → PlaneField := N21_2.kernelMean ⊤ K
  have hM : Measurable M := N21_2.measurable_kernelMean ⊤ K
  set R := H' ∘ ψm with hRdef
  have hGG : GreenGiven P (readSigma P R) (G' ∘ ψm) (M ∘ R) (fun x => (e x).outside q) := by
    have hMm : AEMeasurable (M ∘ R) P := hM.comp_aemeasurable hP.1
    refine ⟨hMm, ?_, ?_⟩
    · intro B hB
      let N := hMm.mk (M ∘ R)
      have hNm : Measurable N := hMm.measurable_mk
      have hRead : Measurable[readSigma P R] N := by
        intro D hD
        exact MeasurableSpace.measurableSet_generateFrom ⟨hNm hD, R ⁻¹' (M ⁻¹' D),
          ⟨_, hM hD, rfl⟩, by
            filter_upwards [hMm.ae_eq_mk] with x hx
            simpa [N, ← hx]⟩
      exact ⟨N ⁻¹' B, hRead hB, by
        filter_upwards [hMm.ae_eq_mk] with x hx
        change M (R x) = N x at hx
        change M (R x) ∈ B ↔ N x ∈ B
        rw [hx]⟩
    · intro φ
      let f (T : PlaneField) := cis (T φ)
      have hf : Measurable f :=
        N21_2.continuous_cis.measurable.comp (LQGMetric.measurable_distOn_apply _)
      refine (N22_1.condExp_readSigma_given_ae hP hf (fun _ => le_of_eq (Complex.norm_exp_ofReal_mul_I _))).trans ?_
      have hv : AEMeasurable (fun z : PlaneRay × PlaneField =>
          greenCov (points (slitWindow q z.1)) φ φ) (Q.map φQ) := by
        have hW : Measurable fun z : PlaneRay × PlaneField => slitWindow q z.1 :=
          (measurable_slitWindow q).comp measurable_fst
        have h := N25_1.aemeasurable_greenCov_window (U := (⊤ : Window))
          (μ := (Q.map φQ).map (fun z => slitWindow q z.1)) (ae_of_all _ fun _ => le_top) φ
        exact h.comp_aemeasurable hW.aemeasurable
      set vm := hv.mk _ with hvmdef
      let S : Set (PlaneRay × PlaneField) :=
        {z | (∫ T, f T ∂K (H' z)) = charGaussian (M (H' z) φ) (vm z)}
      have hS : MeasurableSet S := by
        refine measurableSet_eq_fun ?_ ?_
        · exact ((hf.stronglyMeasurable.integral_kernel (κ := K)).measurable).comp hH'
        · unfold charGaussian
          have h1 : Measurable fun z => (M (H' z)) φ :=
            (LQGMetric.measurable_distOn_apply φ).comp (hM.comp hH')
          have h2 : Measurable vm := hv.measurable_mk
          exact Complex.measurable_exp.comp
            ((measurable_const.mul (Complex.measurable_ofReal.comp h1)).sub
              ((Complex.measurable_ofReal.comp h2).div_const _))
      have hQS : ∀ᵐ y ∂Q, φQ y ∈ S := by
        filter_upwards [hGauss φ, hQgen, ae_of_ae_map hφQ.aemeasurable hv.ae_eq_mk]
          with y hy hgy hvy
        have hc := N27_1.Q025.Items.covSelf_nonneg_to (hgy q) φ
        have hvm : vm (φQ y) = greenCov ((N21_2.entranceJoin p y).1.outside q) φ φ := by
          refine hvy.symm.trans ?_
          change greenCov (points (slitWindow q (N21_2.entranceJoin p y).1)) φ φ = _
          rw [slitWindow_eq (hgy q)]
        change (∫ T, cis (T φ) ∂K (H' (φQ y))) = charGaussian (M (H' (φQ y)) φ) (vm (φQ y))
        rw [hvm, ← integral_map (LQGMetric.measurable_distOn_apply φ).aemeasurable
          N21_2.continuous_cis.measurable.aestronglyMeasurable]
        erw [hy]
        have h := charFun_gaussianReal (μ := M (H' (φQ y)) φ)
          (v := (greenCov ((N21_2.entranceJoin p y).1.outside q) φ φ).toNNReal) 1
        rw [charFun_apply_real] at h
        simp at h
        rw [max_eq_left hc] at h
        simpa [cis, charGaussian, mul_comm Complex.I] using h
      have hμS : ∀ᵐ z ∂Q.map φQ, z ∈ S := (ae_map_iff hφQ.aemeasurable hS).2 hQS
      have hPS : ∀ᵐ x ∂P, ψm x ∈ S := ae_of_ae_map hψm.aemeasurable (by rw [hlawψ]; exact hμS)
      have hPv : ∀ᵐ x ∂P, greenCov (points (slitWindow q (ψm x).1)) φ φ = vm (ψm x) :=
        ae_of_ae_map hψm.aemeasurable (by rw [hlawψ]; exact hv.ae_eq_mk)
      filter_upwards [hPS, hPv, hrel, hPgen] with x hx hvx hrx hgx
      refine Eq.trans hx ?_
      change charGaussian (M (R x) φ) (vm (ψm x)) =
        charGaussian (M (R x) φ) (greenCov ((e x).outside q) φ φ)
      rw [← hvx, hrx.1, slitWindow_eq (hgx q)]
  have hres := N27_1.Q025.Items.greenGiven_residual (readSigma P R) (mΩ := ‹MeasurableSpace Ω›)
    (N21_3.readSigma_le P R) (hG'.comp hψm).aemeasurable hGG
  have hRR : R =ᵐ[P] fun x => (e x).record p.ρ q := by
    filter_upwards [hrel] with x hx
    change (ψm x).1.record p.ρ q = _
    rw [hx.1]
  have hsig : readSigma P R = readSigma P (fun x => (e x).record p.ρ q) :=
    N21_1Pair.disk_readSigma_congr hRR
  refine ⟨fun x => (G' ∘ ψm) x - (M ∘ R) x, ?_, hsig ▸ hres, ?_⟩
  · have hsub : Measurable fun z : PlaneField × PlaneField => z.1 - z.2 :=
      LQGMetric.measurable_distOn_iff.2 fun φ => ((LQGMetric.measurable_distOn_apply φ).comp measurable_fst).sub
        ((LQGMetric.measurable_distOn_apply φ).comp measurable_snd)
    exact hsub.comp_aemeasurable
      ((hG'.comp hψm).aemeasurable.prodMk (hM.comp_aemeasurable hP.1))
  have hbanks : ∀ᵐ x ∂P, (e x).hasBanks p q := by
    obtain ⟨M₀, hM₀, -⟩ := hent.2.1.2.2.2 (fun _ => q) (by rw [hent.1.1]; exact hτ)
    have h : ∀ᵐ z ∂entrance p, z.1.hasBanks p q := hM₀.mono fun z hz => hz.1
    exact ae_of_ae_map (p := fun z : PlaneRay × WPField p.r => z.1.hasBanks p q) hlaw.1
      (hlaw.2.symm ▸ h)
  have hPRep : ∀ᵐ x ∂P, Represents (M (R x)) ((e x).outside q)
      (fun z => (e x).mean p q z + (-((e x).index q) : ℤ) * p.r) := by
    -- the property depends on the ray only, so it passes through the ray code
    let T : PlaneRay → Prop := fun a => Represents (M (a.record p.ρ q)) (a.outside q)
      (fun z => a.mean p q z + (-(a.index q) : ℤ) * p.r)
    have hray : ∀ᵐ a ∂p.rayLaw, a ∈ N20_0.planeCont :=
      (N21_3.rayLaw_planeLaw p hp).2.1.mono fun a ha =>
        ⟨N20_0.continuous_of_generated ha.1, ha.2.1⟩
    let eQ : N21_2.EntranceSample → PlaneRay := fun y => (N21_2.entranceJoin p y).1
    have heQ : Measurable eQ := measurable_fst.comp (N21_2.measurable_entranceJoin p)
    have hQc : ∀ᵐ y ∂Q, eQ y ∈ N20_0.planeCont := ae_of_ae_map heQ.aemeasurable (hRay.symm ▸ hray)
    let πQ : N21_2.EntranceSample → N21_2.PlaneCode := fun y => N21_2.encodePlane (eQ y)
    have hπQ : Measurable πQ := N21_2.measurable_encodePlane.comp heQ
    have hQT : ∀ᵐ y ∂Q, T (N21_2.decodePlane (πQ y)) := by
      filter_upwards [hRep, hQc] with y hy hc
      change T (N21_2.decodePlane (N21_2.encodePlane (eQ y)))
      rw [N21_2.decodePlane_encode hc]
      exact hy
    have hmap := AeFactor.ae_map_of_ae hπQ (p := fun c => T (N21_2.decodePlane c)) hQT
    have heP : AEMeasurable e P := measurable_fst.comp_aemeasurable hlaw.1
    have hePlaw : P.map e = p.rayLaw := by
      have h := congrArg (Measure.map Prod.fst) hlaw.2
      rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hlaw.1, hent.1.1] at h
      exact h
    have hlawπ : Q.map πQ = P.map (fun x => N21_2.encodePlane (e x)) := by
      have h1 : Q.map πQ = (Q.map eQ).map N21_2.encodePlane :=
        (Measure.map_map N21_2.measurable_encodePlane heQ).symm
      have h2 : P.map (fun x => N21_2.encodePlane (e x)) = (P.map e).map N21_2.encodePlane :=
        (AEMeasurable.map_map_of_aemeasurable N21_2.measurable_encodePlane.aemeasurable heP).symm
      rw [h1, h2, hePlaw]
      exact congrArg (fun μ => μ.map N21_2.encodePlane) hRay
    have hPT : ∀ᵐ x ∂P, T (N21_2.decodePlane (N21_2.encodePlane (e x))) :=
      ae_of_ae_map (N21_2.measurable_encodePlane.comp_aemeasurable heP) (hlawπ ▸ hmap)
    have hPc : ∀ᵐ x ∂P, e x ∈ N20_0.planeCont := ae_of_ae_map heP (hePlaw.symm ▸ hray)
    filter_upwards [hPT, hPc, hRR] with x hx hc hR
    rw [N21_2.decodePlane_encode hc] at hx
    rw [hR]
    exact hx
  filter_upwards [hPgen, hbanks, hrel, hPRep] with x hx hb hrx hrep
  refine ⟨hx, hb, fun i hi => ?_⟩
  have hsum := (N26_1.addIndex_hasBanks_and_mean (e := e x) hp i
    (N21_3.isClosed_trace (e x) q (hx q).1 (hx q).2.2.1) hb).2
  intro φ hφ
  have h2 := hrep φ hφ
  have h3 : (G' ∘ ψm) x = shift (H x) (-(i + (e x).index q : ℝ) * p.r) := by
    change shift (ψm x).2 (-((ψm x).1.index q : ℝ) * p.r) = _
    rw [hrx.1, hrx.2 i hi, N21_2.shift_shift]
    congr 1
    ring
  have h4 : (H x - ((G' ∘ ψm) x - (M ∘ R) x)) φ =
      H x φ - (G' ∘ ψm) x φ + M (R x) φ := by
    change H x φ - ((G' ∘ ψm) x φ - M (R x) φ) = _
    ring
  have hsupp : Function.support φ ⊆ tsupport φ := subset_tsupport _
  have hmc : ContinuousOn ((e x).mean p q) ((e x).outside q) := fun z hz => (hb.1 z hz).1.continuousAt.continuousWithinAt
  have hint : Integrable (fun z => (e x).mean p q z * φ z) := by
    refine (integrableOn_iff_integrable_of_support_subset (s := tsupport φ) ?_).1 ?_
    · exact (Function.support_mul_subset_right _ _).trans hsupp
    · exact ((hmc.mono hφ).mul φ.continuous.continuousOn).integrableOn_compact
        φ.hasCompactSupport
  have hφi : Integrable (fun z => φ z) :=
    φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
  have hsplit (c : ℝ) : (∫ z, ((e x).mean p q z + c) * φ z) =
      (∫ z, (e x).mean p q z * φ z) + c * mass φ := by
    rw [show (fun z => ((e x).mean p q z + c) * φ z) =
      fun z => (e x).mean p q z * φ z + c * φ z from funext fun z => by ring,
      integral_add hint (hφi.const_mul c), integral_const_mul]
    rfl
  have hi : (∫ z, ((e x).addIndex i).mean p q z * φ z) =
      ∫ z, ((e x).mean p q z + (i:ℝ) * p.r) * φ z := by
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    by_cases hz : z ∈ tsupport φ
    · change ((e x).addIndex i).mean p q z * φ z = ((e x).mean p q z + (i:ℝ) * p.r) * φ z
      rw [hsum z (hφ hz)]
    · have h0 : φ z = 0 := image_eq_zero_of_notMem_tsupport hz
      simp [h0]
  rw [h4, h3, h2, N21_2.shift_apply_window, hi, hsplit, hsplit]
  push_cast
  ring

end IGBlueprint.Lib.N27_5
