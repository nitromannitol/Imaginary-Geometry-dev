import IGBlueprint.Lib.N27_1_FiniteLaw
import IGBlueprint.Lib.N27_1_FrameNull
import IGBlueprint.Lib.N27_1_RationalNest
import IGBlueprint.Lib.N22_1ExitRead

/-! All finite windows of one frame have a coupling of the two rays on which the marked
turns agree (Node 27.1, piece 12i). -/

set_option autoImplicit false
-- products of several ray codes exceed the default instance size
set_option synthInstance.maxSize 1000
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1.Q025

open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N27_1 N25_6
open RefLaw RefScale
open N20_0 N21_2

namespace Items
namespace Transfer

/-- Code of a whole stage sequence. -/
private def codeRay (v : Ray) : ℕ → PlaneCode := fun i => encodePlane (v i)

private def decodeRay (c : ℕ → PlaneCode) : Ray := fun i => decodePlane (c i)

private theorem measurable_codeRay : Measurable codeRay :=
  measurable_pi_iff.2 fun i => measurable_encodePlane.comp (measurable_pi_apply i)

private theorem measurable_decodeRay : Measurable decodeRay :=
  measurable_pi_iff.2 fun i => measurable_decodePlane.comp (measurable_pi_apply i)

private theorem decode_codeRay {v : Ray} (hv : ∀ i, v i ∈ N20_0.planeCont) :
    decodeRay (codeRay v) = v :=
  funext fun i => decodePlane_encode (hv i)

private theorem absolute_cont {a : PlaneRay} (h : a ∈ N20_0.planeCont) (t : ℝ) :
    a.absolute t ∈ N20_0.planeCont := by
  have hm : Continuous fun s : ℝ => min t s := continuous_const.min continuous_id
  exact ⟨⟨h.1.1.comp hm, h.1.2.comp hm⟩, h.2.comp hm⟩

/-- Condition the whole stage sequence of a random ray on the code of one stopped ray. -/
private theorem ray_split (P : Measure Ray) [IsProbabilityMeasure P]
    (hP : ∀ᵐ v ∂P, ∀ i, v i ∈ N20_0.planeCont) (m : ℕ) (B : Window) :
    ∃ (f : Ray → PlaneRay) (κ : Kernel PlaneCode (ℕ → PlaneCode)),
      Measurable f ∧ IsMarkovKernel κ ∧ (∀ v, f v ∈ N20_0.planeCont) ∧
      (∀ᵐ v ∂P, (v m).exitRay B = f v) ∧
      (∀ S, MeasurableSet S →
        (∫⁻ a, κ a S ∂P.map (fun v => encodePlane (f v))) = P.map codeRay S) ∧
      (∀ᵐ a ∂P.map (fun v => encodePlane (f v)), ∀ᵐ c ∂κ a,
        encodePlane (f (decodeRay c)) = a) := by
  obtain ⟨f, hf⟩ : ∃ f : Ray → PlaneRay, f = fun v => (planeContinuous (v m)).exitRay B :=
    ⟨_, rfl⟩
  have hfm : Measurable f := by
    rw [hf]
    exact (N22_1.measurable_exitRay_version B).comp (measurable_pi_apply m)
  have hfc : ∀ v, f v ∈ N20_0.planeCont := fun v => by
    rw [hf]
    exact absolute_cont (planeContinuous_cont (v m)) _
  have hfe : ∀ᵐ v ∂P, (v m).exitRay B = f v := by
    refine hP.mono fun v hv => ?_
    rw [hf]
    simp [planeContinuous, hv m]
  have hcf : Measurable fun v => encodePlane (f v) := measurable_encodePlane.comp hfm
  obtain ⟨κ, hκ⟩ : ∃ κ : Kernel PlaneCode (ℕ → PlaneCode),
      κ = condDistrib codeRay (fun v => encodePlane (f v)) P := ⟨_, rfl⟩
  have hκm : IsMarkovKernel κ := by rw [hκ]; infer_instance
  have hmm : (P.map fun v => encodePlane (f v)) ⊗ₘ κ =
      P.map (fun v => (encodePlane (f v), codeRay v)) := by
    rw [hκ]
    exact compProd_map_condDistrib (μ := P) hcf.aemeasurable measurable_codeRay.aemeasurable
  refine ⟨f, κ, hfm, hκm, hfc, hfe, fun S hS => ?_, ?_⟩
  · have h1 := congrArg (fun μ : Measure (PlaneCode × (ℕ → PlaneCode)) => μ (univ ×ˢ S)) hmm
    rw [Measure.compProd_apply_prod MeasurableSet.univ hS, Measure.restrict_univ,
      Measure.map_apply (hcf.prodMk measurable_codeRay) (MeasurableSet.univ.prod hS)] at h1
    rw [h1, Measure.map_apply measurable_codeRay hS]
    congr 1
    ext v
    simp
  · have hG : MeasurableSet
        {p : PlaneCode × (ℕ → PlaneCode) | encodePlane (f (decodeRay p.2)) = p.1} :=
      measurableSet_eq_fun (hcf.comp (measurable_decodeRay.comp measurable_snd)) measurable_fst
    have h1 : ∀ᵐ p ∂(P.map fun v => encodePlane (f v)) ⊗ₘ κ,
        encodePlane (f (decodeRay p.2)) = p.1 := by
      rw [hmm]
      refine (ae_map_iff (hcf.prodMk measurable_codeRay).aemeasurable hG).2 ?_
      refine hP.mono fun v hv => ?_
      change encodePlane (f (decodeRay (codeRay v))) = encodePlane (f v)
      rw [decode_codeRay hv]
    exact (Measure.ae_compProd_iff hG).1 h1

/-- A coupling of two stopped rays with a property extends to a coupling of the two whole
stage sequences whose stopped rays have the property. -/
private theorem glue_ray {P Q : Measure Ray} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : ∀ᵐ v ∂P, ∀ i, v i ∈ N20_0.planeCont) (hQ : ∀ᵐ v ∂Q, ∀ i, v i ∈ N20_0.planeCont)
    (m n : ℕ) (B B' : Window) {M : Measure (PlaneRay × PlaneRay)}
    (hM : Coupling M (P.map fun v => (v m).exitRay B) (Q.map fun v => (v n).exitRay B'))
    {Φ : PlaneRay → PlaneRay → Prop} (h : ∀ᵐ u ∂M, Φ u.1 u.2) :
    ∃ N, Coupling N P Q ∧ ∀ᵐ u ∂N, Φ ((u.1 m).exitRay B) ((u.2 n).exitRay B') := by
  obtain ⟨f, κ, hfm, hκm, hfc, hfe, hκi, hκa⟩ := ray_split P hP m B
  obtain ⟨g, η, hgm, hηm, hgc, hge, hηi, hηa⟩ := ray_split Q hQ n B'
  have hcf : Measurable fun v => encodePlane (f v) := measurable_encodePlane.comp hfm
  have hcg : Measurable fun v => encodePlane (g v) := measurable_encodePlane.comp hgm
  have hM1 : M.map Prod.fst = P.map f := hM.1.trans (Measure.map_congr hfe)
  have hM2 : M.map Prod.snd = Q.map g := hM.2.trans (Measure.map_congr hge)
  have hMp : IsProbabilityMeasure M := by
    constructor
    have h1 := congrArg (fun μ : Measure PlaneRay => μ univ) hM1
    rw [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ,
      Measure.map_apply hfm MeasurableSet.univ, preimage_univ, measure_univ (μ := P)] at h1
    exact h1
  have henc : Measurable fun u : PlaneRay × PlaneRay => (encodePlane u.1, encodePlane u.2) :=
    (measurable_encodePlane.comp measurable_fst).prodMk
      (measurable_encodePlane.comp measurable_snd)
  obtain ⟨Mc, hMc⟩ : ∃ Mc : Measure (PlaneCode × PlaneCode),
      Mc = M.map (fun u => (encodePlane u.1, encodePlane u.2)) := ⟨_, rfl⟩
  have hMcp : IsProbabilityMeasure Mc := by
    rw [hMc]; exact (Measure.isProbabilityMeasure_map_iff henc.aemeasurable).2 inferInstance
  have hMc1 : Mc.map Prod.fst = P.map (fun v => encodePlane (f v)) := by
    have h1 : Mc.map Prod.fst = (M.map Prod.fst).map encodePlane := by
      rw [hMc, Measure.map_map measurable_fst henc,
        Measure.map_map measurable_encodePlane measurable_fst]
      rfl
    rw [h1, hM1, Measure.map_map measurable_encodePlane hfm]
    rfl
  have hMc2 : Mc.map Prod.snd = Q.map (fun v => encodePlane (g v)) := by
    have h1 : Mc.map Prod.snd = (M.map Prod.snd).map encodePlane := by
      rw [hMc, Measure.map_map measurable_snd henc,
        Measure.map_map measurable_encodePlane measurable_snd]
      rfl
    rw [h1, hM2, Measure.map_map measurable_encodePlane hgm]
    rfl
  obtain ⟨K, hK⟩ : ∃ K : Kernel (PlaneCode × PlaneCode) ((ℕ → PlaneCode) × (ℕ → PlaneCode)),
      K = (κ.comap Prod.fst measurable_fst) ×ₖ (η.comap Prod.snd measurable_snd) := ⟨_, rfl⟩
  have hKm : IsMarkovKernel K := by rw [hK]; infer_instance
  have hKc : ∀ c, K c = (κ c.1).prod (η c.2) := fun c => by
    rw [hK, Kernel.prod_apply, Kernel.comap_apply, Kernel.comap_apply]
  obtain ⟨N0, hN0⟩ : ∃ N0 : Measure
      ((PlaneCode × PlaneCode) × ((ℕ → PlaneCode) × (ℕ → PlaneCode))), N0 = Mc ⊗ₘ K :=
    ⟨_, rfl⟩
  have hN0p : IsProbabilityMeasure N0 := by rw [hN0]; infer_instance
  have hN0f : N0.map Prod.fst = Mc := by
    rw [hN0]; exact Measure.fst_compProd Mc K
  -- the stage sequences have the right laws
  have hs1 : N0.map (fun r => r.2.1) = P.map codeRay := by
    refine Measure.ext fun S hS => ?_
    have hm : Measurable fun r : (PlaneCode × PlaneCode) × ((ℕ → PlaneCode) × (ℕ → PlaneCode)) =>
        r.2.1 := measurable_fst.comp measurable_snd
    rw [Measure.map_apply hm hS, hN0, Measure.compProd_apply (hm hS), ← hκi S hS, ← hMc1,
      lintegral_map (κ.measurable_coe hS) measurable_fst]
    refine lintegral_congr fun c => ?_
    have h1 : Prod.mk c ⁻¹' ((fun r : (PlaneCode × PlaneCode) ×
        ((ℕ → PlaneCode) × (ℕ → PlaneCode)) => r.2.1) ⁻¹' S) = S ×ˢ univ := by
      ext p; simp
    rw [h1, hKc, Measure.prod_prod, measure_univ, mul_one]
  have hs2 : N0.map (fun r => r.2.2) = Q.map codeRay := by
    refine Measure.ext fun S hS => ?_
    have hm : Measurable fun r : (PlaneCode × PlaneCode) × ((ℕ → PlaneCode) × (ℕ → PlaneCode)) =>
        r.2.2 := measurable_snd.comp measurable_snd
    rw [Measure.map_apply hm hS, hN0, Measure.compProd_apply (hm hS), ← hηi S hS, ← hMc2,
      lintegral_map (η.measurable_coe hS) measurable_snd]
    refine lintegral_congr fun c => ?_
    have h1 : Prod.mk c ⁻¹' ((fun r : (PlaneCode × PlaneCode) ×
        ((ℕ → PlaneCode) × (ℕ → PlaneCode)) => r.2.2) ⁻¹' S) = univ ×ˢ S := by
      ext p; simp
    rw [h1, hKc, Measure.prod_prod, measure_univ, one_mul]
  have hd : Measurable fun r : (PlaneCode × PlaneCode) × ((ℕ → PlaneCode) × (ℕ → PlaneCode)) =>
      (decodeRay r.2.1, decodeRay r.2.2) :=
    (measurable_decodeRay.comp (measurable_fst.comp measurable_snd)).prodMk
      (measurable_decodeRay.comp (measurable_snd.comp measurable_snd))
  obtain ⟨N, hN⟩ : ∃ N : Measure (Ray × Ray),
      N = N0.map (fun r => (decodeRay r.2.1, decodeRay r.2.2)) := ⟨_, rfl⟩
  have hback : ∀ (R : Measure Ray), (∀ᵐ v ∂R, ∀ i, v i ∈ N20_0.planeCont) →
      (R.map codeRay).map decodeRay = R := by
    intro R hR
    rw [Measure.map_map measurable_decodeRay measurable_codeRay]
    conv_rhs => rw [← Measure.map_id (μ := R)]
    exact Measure.map_congr (hR.mono fun v hv => decode_codeRay hv)
  have hN1 : N.map Prod.fst = P := by
    have h1 : N.map Prod.fst = (N0.map (fun r => r.2.1)).map decodeRay := by
      rw [hN, Measure.map_map measurable_fst hd]
      exact (Measure.map_map measurable_decodeRay (measurable_fst.comp measurable_snd)).symm
    rw [h1, hs1]
    exact hback P hP
  have hN2 : N.map Prod.snd = Q := by
    have h1 : N.map Prod.snd = (N0.map (fun r => r.2.2)).map decodeRay := by
      rw [hN, Measure.map_map measurable_snd hd]
      exact (Measure.map_map measurable_decodeRay (measurable_snd.comp measurable_snd)).symm
    rw [h1, hs2]
    exact hback Q hQ
  -- the property
  have ha : ∀ᵐ r ∂N0, encodePlane (f (decodeRay r.2.1)) = r.1.1 := by
    have hG : MeasurableSet {r : (PlaneCode × PlaneCode) ×
        ((ℕ → PlaneCode) × (ℕ → PlaneCode)) | encodePlane (f (decodeRay r.2.1)) = r.1.1} :=
      measurableSet_eq_fun (hcf.comp (measurable_decodeRay.comp
        (measurable_fst.comp measurable_snd))) (measurable_fst.comp measurable_fst)
    rw [hN0]
    refine (Measure.ae_compProd_iff hG).2 ?_
    have h1 : ∀ᵐ c ∂Mc, ∀ᵐ x ∂κ c.1, encodePlane (f (decodeRay x)) = c.1 := by
      rw [← hMc1] at hκa
      exact ae_of_ae_map measurable_fst.aemeasurable hκa
    refine h1.mono fun c hc => ?_
    rw [hKc]
    exact Measure.quasiMeasurePreserving_fst.ae hc
  have hb : ∀ᵐ r ∂N0, encodePlane (g (decodeRay r.2.2)) = r.1.2 := by
    have hG : MeasurableSet {r : (PlaneCode × PlaneCode) ×
        ((ℕ → PlaneCode) × (ℕ → PlaneCode)) | encodePlane (g (decodeRay r.2.2)) = r.1.2} :=
      measurableSet_eq_fun (hcg.comp (measurable_decodeRay.comp
        (measurable_snd.comp measurable_snd))) (measurable_snd.comp measurable_fst)
    rw [hN0]
    refine (Measure.ae_compProd_iff hG).2 ?_
    have h1 : ∀ᵐ c ∂Mc, ∀ᵐ x ∂η c.2, encodePlane (g (decodeRay x)) = c.2 := by
      rw [← hMc2] at hηa
      exact ae_of_ae_map measurable_snd.aemeasurable hηa
    refine h1.mono fun c hc => ?_
    rw [hKc]
    exact Measure.quasiMeasurePreserving_snd.ae hc
  have hMf : ∀ᵐ u ∂M, u.1 ∈ N20_0.planeCont := by
    have h1 : ∀ᵐ x ∂M.map Prod.fst, x ∈ N20_0.planeCont := by
      rw [hM1]
      exact (ae_map_iff hfm.aemeasurable N20_0.measurableSet_planeCont).2
        (Eventually.of_forall hfc)
    exact ae_of_ae_map measurable_fst.aemeasurable h1
  have hMg : ∀ᵐ u ∂M, u.2 ∈ N20_0.planeCont := by
    have h1 : ∀ᵐ x ∂M.map Prod.snd, x ∈ N20_0.planeCont := by
      rw [hM2]
      exact (ae_map_iff hgm.aemeasurable N20_0.measurableSet_planeCont).2
        (Eventually.of_forall hgc)
    exact ae_of_ae_map measurable_snd.aemeasurable h1
  obtain ⟨T, hTs, hTm, hT0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  have hdec : Measurable fun c : PlaneCode × PlaneCode =>
      (decodePlane c.1, decodePlane c.2) :=
    (measurable_decodePlane.comp measurable_fst).prodMk
      (measurable_decodePlane.comp measurable_snd)
  have hc : ∀ᵐ c ∂Mc, (decodePlane c.1, decodePlane c.2) ∉ T := by
    rw [hMc]
    refine (ae_map_iff henc.aemeasurable (hdec hTm).compl).2 ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hT0, hMf, hMg] with u h1 h2 h3
    change (decodePlane (encodePlane u.1), decodePlane (encodePlane u.2)) ∉ T
    rw [decodePlane_encode h2, decodePlane_encode h3]
    exact h1
  have hc0 : ∀ᵐ r ∂N0, (decodePlane r.1.1, decodePlane r.1.2) ∉ T := by
    rw [← hN0f] at hc
    exact ae_of_ae_map measurable_fst.aemeasurable hc
  have hfg : Measurable fun u : Ray × Ray => (f u.1, g u.2) :=
    (hfm.comp measurable_fst).prodMk (hgm.comp measurable_snd)
  have hNT : ∀ᵐ u ∂N, (f u.1, g u.2) ∉ T := by
    rw [hN]
    refine (ae_map_iff hd.aemeasurable (hfg hTm).compl).2 ?_
    filter_upwards [ha, hb, hc0] with r h1 h2 h3
    change (f (decodeRay r.2.1), g (decodeRay r.2.2)) ∉ T
    have e1 : f (decodeRay r.2.1) = decodePlane r.1.1 := by
      rw [← h1, decodePlane_encode (hfc _)]
    have e2 : g (decodeRay r.2.2) = decodePlane r.1.2 := by
      rw [← h2, decodePlane_encode (hgc _)]
    rw [e1, e2]
    exact h3
  have hNf : ∀ᵐ u ∂N, (u.1 m).exitRay B = f u.1 := by
    have h1 : ∀ᵐ v ∂N.map Prod.fst, (v m).exitRay B = f v := by rw [hN1]; exact hfe
    exact ae_of_ae_map measurable_fst.aemeasurable h1
  have hNg : ∀ᵐ u ∂N, (u.2 n).exitRay B' = g u.2 := by
    have h1 : ∀ᵐ v ∂N.map Prod.snd, (v n).exitRay B' = g v := by rw [hN2]; exact hge
    exact ae_of_ae_map measurable_snd.aemeasurable h1
  refine ⟨N, ⟨hN1, hN2⟩, ?_⟩
  filter_upwards [hNT, hNf, hNg] with u h1 h2 h3
  rw [h2, h3]
  by_contra h4
  exact h1 (hTs h4)

/-- Translating two nested windows keeps them nested with compact closure. -/
private theorem points_around' (W : Window) (z : ℂ) :
    points (around W z) = {w | w + z ∈ points W} := by
  unfold around
  split_ifs with h
  · subst h
    rfl
  · change interior {w | w + z ∈ points W} = _
    exact (W.isOpen.preimage (continuous_id.add continuous_const)).interior_eq

private theorem around_inside {V W : Window} (h : insideCompactly V W) (z : ℂ) :
    insideCompactly (around V z) (around W z) := by
  have hc : closure {w : ℂ | w + z ∈ points V} = (Homeomorph.addRight z) ⁻¹' closure (points V) :=
    ((Homeomorph.addRight z).preimage_closure (points V)).symm
  unfold insideCompactly
  rw [points_around', points_around', hc]
  exact ⟨(Homeomorph.addRight z).isCompact_preimage.2 h.1, preimage_mono h.2⟩

private theorem image_inside {C : InteriorChart} {B O Y : Window}
    (hf : ContinuousOn C.f (points C.U)) (hB : insideCompactly B O) (hO : points O ⊆ points C.U)
    (hBi : points (C.image B) = C.f '' points B) (hY : C.f '' points O ⊆ points Y) :
    insideCompactly (C.image B) Y := by
  have hK : IsCompact (C.f '' closure (points B)) :=
    hB.1.image_of_continuousOn (hf.mono (hB.2.trans hO))
  have hcl : closure (points (C.image B)) ⊆ C.f '' closure (points B) := by
    refine closure_minimal ?_ hK.isClosed
    rw [hBi]
    exact image_mono subset_closure
  exact ⟨hK.of_isClosed_subset isClosed_closure hcl,
    hcl.trans ((image_mono hB.2).trans hY)⟩

variable {k : ℝ} {Ω : Type} [MeasurableSpace Ω] {d : Exp Ω} {j : ℕ} {p : d.Plan}

theorem allFinite (hk : flowing k) (ten : I10) (eleven : I11 k)
    (hv : d.valid k) (hp : d.prepared k j p)
    {W : HField → Measure Ray} (hw : refConditional k d.e W)
    {r : Rc} (hr : allLabels d p k r)
    {c : Frame d.b} (hc : d.goodFrame k p r c) :
    ∀ᶠ n in atTop,
      let z := d.z (r.2.2.2 n)
      ∃ V, nestAt V z (c.cap n '' trialDisk) ∧
        ∀ᵐ x ∂p.R r, through d.b.U z (c.cap n) (c.mark n) V
          ((p.K x.1).map (fun v => v (r.2.2.2 n))) (W (c.scaled n x.1)) := by
  filter_upwards [frameNull hk hv hp hc, fromFrame hk hv hp hc] with n hfn hff
  intro z
  obtain ⟨hcap, htr⟩ := hff
  obtain ⟨V, hV⟩ := rationalNest hcap
  refine ⟨V, hV, ?_⟩
  obtain ⟨C, hC⟩ : ∃ C : InteriorChart, C = capChart z (c.cap n) (c.a ∘ c.aff n) := ⟨_, rfl⟩
  have hgood : C.good := by rw [hC]; exact hcap.2.2.2.2.2.2.1
  have hgm : MapsTo (c.cap n) (closure trialDisk) (points d.b.U) := hcap.2.2.1
  have hopen : IsOpen (c.cap n '' trialDisk) := hcap.2.2.2.2.1
  have hfc : ContinuousOn C.f (points C.U) := hgood.2.2.2.1.continuousOn
  have hfm : ∀ m, ∀ᵐ x ∂p.R r,
      let B := around (V m) z
      let H := c.scaled n x.1
      ∃ (R : Measure PlaneRay) (R' : Measure PlaneRay),
        linked d.b.U z ((p.K x.1).map (fun v => v (r.2.2.2 n))) B R ∧
        linked hWin Complex.I (W H) (C.image B) R' ∧ joined C B (c.mark n) R R' := by
    intro m
    have hVsub : ∀ i, points (V i) ⊆ c.cap n '' trialDisk := fun i => by
      rw [← hV.2]
      exact subset_iUnion (fun i => points (V i)) i
    have hin : insideCompactly (V (m + 1)) (V (m + 2)) := (hV.1 (m + 1)).2.2.2
    have hV1 : closure (points (V (m + 1))) ⊆ c.cap n '' trialDisk :=
      hin.2.trans (hVsub _)
    have hVU : insideCompactly (V (m + 1)) d.b.U := by
      refine ⟨hin.1, hV1.trans ?_⟩
      exact (image_mono subset_closure).trans (image_subset_iff.2 hgm)
    have hVW : insideCompactly (V (m + 1)) (win (c.cap n '' trialDisk)) := by
      refine ⟨hin.1, ?_⟩
      change _ ⊆ interior (c.cap n '' trialDisk)
      rw [hopen.interior_eq]
      exact hV1
    have hBO : exitWindow (around (V m) z) (around (V (m + 1)) z) := by
      refine ⟨?_, ?_, around_inside (hV.1 m).2.2.2 z⟩
      · rw [points_around']
        change (0 : ℂ) + z ∈ points (V m)
        rw [zero_add]
        exact (hV.1 m).2.1
      · have h1 : points (around (V m) z) = (fun w => w - z) '' points (V m) := by
          rw [points_around']
          ext w
          constructor
          · intro h
            exact ⟨w + z, h, add_sub_cancel_right w z⟩
          · rintro ⟨u, hu, rfl⟩
            change u - z + z ∈ points (V m)
            rwa [sub_add_cancel]
        rw [h1]
        exact (hV.1 m).2.2.1.image _ (continuous_id.sub continuous_const).continuousOn
    have hOU : insideCompactly (around (V (m + 1)) z) (around d.b.U z) := around_inside hVU z
    have hOC : insideCompactly (around (V (m + 1)) z) C.U := by
      rw [hC]
      exact around_inside hVW z
    obtain ⟨K, hK, hKae⟩ := hr (r.2.2.2 n) (V m) (V (m + 1)) (hV.1 m).1 (hV.1 (m + 1)).1
      hBO hOU
    have hOsub : points (around (V (m + 1)) z) ⊆ points C.U := subset_closure.trans hOC.2
    have hBO' : points (around (V m) z) ⊆ points (around (V (m + 1)) z) :=
      subset_closure.trans hBO.2.2.2
    have hBsub : points (around (V m) z) ⊆ points C.U := hBO'.trans hOsub
    have hOle : around (V (m + 1)) z ≤ C.U := hOsub
    have hBle : around (V m) z ≤ C.U := hBsub
    have hBi := (N24_3.image_points hgood hBle).1
    have hOi := (N24_3.image_points hgood hOle).1
    have hfbij := (N24_3.chart_bijections hgood).1
    have hBO2 : exitWindow (C.image (around (V m) z)) (C.image (around (V (m + 1)) z)) := by
      refine ⟨?_, ?_, image_inside hfc hBO.2.2 hOsub hBi (by rw [hOi])⟩
      · rw [hBi]
        exact ⟨0, hBO.1, hgood.2.2.1⟩
      · rw [hBi]
        exact hBO.2.1.image _ (hfc.mono hBsub)
    have hO2 : insideCompactly (C.image (around (V (m + 1)) z))
        (around (win trialDisk) Complex.I) := by
      have h1 : insideCompactly (C.image (around (V (m + 1)) z)) C.V :=
        image_inside hfc hOC subset_rfl hOi (image_subset_iff.2 hfbij.2.mapsTo)
      rw [hC] at h1 ⊢
      exact h1
    obtain ⟨D, hD, A1, hA1m, hA10, hA1⟩ := wallLink hk ten hw hBO2 hO2
    subst hC
    obtain ⟨A2, hA2m, hA20, hA2⟩ := finiteLaw hk eleven hcap hBO hOC hK hD
    have hA : ∀ᵐ x ∂p.R r, c.scaled n x.1 ∉ (A1 ∩ A2)ᶜ :=
      hfn _ (hA1m.inter hA2m).compl (by
        rw [compl_inter]
        exact measure_union_null hA10 hA20)
    filter_upwards [hA, hKae, htr _ hOC] with x h1 h2 h3
    have h4 : c.scaled n x.1 ∈ A1 ∩ A2 := not_not.1 h1
    refine ⟨_, _, ?_, hA1 _ h4.1, hA2 _ h4.2⟩
    rw [← h3]
    exact h2
  filter_upwards [ae_all_iff.2 hfm] with x hx
  obtain ⟨R0, R0', h10, h20, -⟩ := hx 0
  have : IsProbabilityMeasure ((p.K x.1).map (fun v => v (r.2.2.2 n))) := h10.1
  have : IsProbabilityMeasure (W (c.scaled n x.1)) := h20.1
  have hPc : ∀ᵐ v ∂(p.K x.1).map (fun v => v (r.2.2.2 n)), ∀ i, v i ∈ N20_0.planeCont :=
    h10.2.1.mono fun v hv i => (hv.2.2.1 i).1
  have hQc : ∀ᵐ v ∂W (c.scaled n x.1), ∀ i, v i ∈ N20_0.planeCont :=
    h20.2.1.mono fun v hv i => (hv.2.2.1 i).1
  refine ⟨⟨h10.1, h20.1⟩, h10.2.1, h20.2.1, fun m => ?_⟩
  obtain ⟨R, R', h1, h2, M, hM, hfin⟩ := hx m
  rw [← h1.2.2.2, ← h2.2.2.2] at hM
  subst hC
  exact glue_ray hPc hQc _ _ _ _ hM
    (Φ := fun a b => finalTurn (capChart z (c.cap n) (c.a ∘ c.aff n)) (around (V m) z)
      (centerL (c.mark n)) a b) hfin

end Transfer
end Items

end IGBlueprint.Lib.N27_1.Q025
