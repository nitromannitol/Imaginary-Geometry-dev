import IGBlueprint.Lib.N78_MofSed
import IGBlueprint.Lib.N78_MofRay
import IGBlueprint.Lib.N78_KerFin

/-!
# Node 78.1, `OneField`: the image of the ray of a side is measurable in the pair and the ray

`seed_height`, `exists_joint`: the text of `N78_TrlFinAux` for the side lens at a general log point. `side_kernel`: the law of the ray of a
side is a kernel in the pair, and the image of the ray in the plane is a.e. measurable in the pair and the ray.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Mof.Sid
open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib
open IGBlueprint.Lib.N78_KerFin (W0 Codes dec measurable_dec exists_family maximal_window lens_add measurable_lens)

attribute [-instance] curveTopology
attribute [local instance] CurveMeas.sph_borel

theorem seed_height {e : Bool} {x : DirectedPair} {j : ℂ} (h : ∃ l, lensProp e x j l) :
    (chartSeed e x j).im = 1 := by
  have hl : lensProp e x j (lensOf e x j) := Classical.epsilon_spec h
  obtain ⟨hinc, ⟨u0, hu0, him, he0⟩, -⟩ := hl
  have hv : (lensOf e x j).valid := hinc.1
  obtain ⟨-, hmaps, -, hbij, -⟩ := hv
  have hs : chartSeed e x j ∈ H ∧ (lensOf e x j).liftMap (chartSeed e x j) = j :=
    Classical.epsilon_spec (p := fun u => u ∈ H ∧ (lensOf e x j).liftMap u = j) ⟨u0, hu0, he0⟩
  have key : ∀ u ∈ H, packed ((lensOf e x j).liftMap u) = (lensOf e x j).chart (pt u) := by
    intro u hu
    obtain ⟨z, -, hz⟩ := hmaps (mem_image_of_mem pt hu)
    show packed (unpack ((lensOf e x j).chart (pt u))) = _
    rw [← hz, N29_5.unpack_packed]
  have h2 : (lensOf e x j).chart (pt (chartSeed e x j)) = (lensOf e x j).chart (pt u0) := by
    rw [← key _ hs.1, ← key _ hu0, hs.2, he0]
  have h3 : pt (chartSeed e x j) = pt u0 :=
    hbij.injOn (subset_closure (mem_image_of_mem pt hs.1)) (subset_closure (mem_image_of_mem pt hu0)) h2
  rw [OnePoint.coe_injective h3]
  exact him

theorem exists_joint (e : Bool) (j : ℂ) (P : Measure DirectedPair)
    (hAn : NullMeasurableSet {x | ∃ l, lensProp e x j l} P)
    (h : ∀ z ∈ closure half,
      AEMeasurable (fun x => (lensOf e x j).chart z) (P.restrict {x | ∃ l, lensProp e x j l})) :
    ∃ G : Sph × DirectedPair → Sph, Measurable G ∧
      ∀ᵐ x ∂ P.restrict {x | ∃ l, lensProp e x j l}, ∀ w ∈ closure half, G (w, x) = (lensOf e x j).chart w := by
  have _ : SecondCountableTopology Sph := CurveBorel.sph_secondCountable
  have _ : TopologicalSpace.MetrizableSpace Sph := by
    let _ := CurveBorel.sphMetric
    infer_instance
  set A := {x : DirectedPair | ∃ l, lensProp e x j l} with hAdef
  have hne : Nonempty (closure half : Set Sph) :=
    ⟨⟨pt Complex.I, subset_closure ⟨Complex.I, show 0 < Complex.I.im by simp, rfl⟩⟩⟩
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq (closure half : Set Sph)
  have hg : ∀ n, AEMeasurable (fun x => (lensOf e x j).chart (d n).1) (P.restrict A) :=
    fun n => h _ (d n).2
  have hae : ∀ᵐ x ∂ P.restrict A, x ∈ A ∧ ∀ n, (lensOf e x j).chart (d n).1 = (hg n).mk _ x := by
    have h1 : ∀ᵐ x ∂ P.restrict A, x ∈ A := ae_restrict_mem₀ hAn
    exact h1.and (ae_all_iff.2 fun n => (hg n).ae_eq_mk)
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hae)
  set M := Nᶜ with hM
  have hMm : MeasurableSet M := hNm.compl
  have hMgood : ∀ x ∈ M, x ∈ A ∧ ∀ n, (lensOf e x j).chart (d n).1 = (hg n).mk _ x := by
    intro x hx
    by_contra hc
    exact hx (hN hc)
  let u : ↥(closure half : Set Sph) → DirectedPair → Sph :=
    fun w x => if x ∈ M then (lensOf e x j).chart w.1 else pt 0
  have hcont : ∀ x, Continuous fun w => u w x := by
    intro x
    by_cases hx : x ∈ M
    · have hl : lensProp e x j (lensOf e x j) := Classical.epsilon_spec (hMgood x hx).1
      have hv : (lensOf e x j).valid := hl.1.1
      have e1 : (fun w => u w x) = fun w : (closure half : Set Sph) => (lensOf e x j).chart w.1 :=
        funext fun w => ite_eq_left hx
      rw [e1]
      exact hv.2.2.1.domRestrict
    · have e1 : (fun w => u w x) = fun _ => pt 0 := funext fun w => ite_eq_right hx
      rw [e1]
      exact continuous_const
  have hdm : ∀ n, Measurable (u (d n)) := by
    intro n
    have e1 : u (d n) = fun x => if x ∈ M then (hg n).mk _ x else pt 0 := by
      funext x
      by_cases hx : x ∈ M
      · simp only [u, ite_eq_left hx]
        exact (hMgood x hx).2 n
      · simp only [u, ite_eq_right hx]
    rw [e1]
    exact Measurable.ite hMm (hg n).measurable_mk measurable_const
  have hum : ∀ w, Measurable (u w) := by
    intro w
    obtain ⟨y, hy, hlim⟩ := mem_closure_iff_seq_limit.1 (hd w)
    choose n hn using hy
    refine measurable_of_tendsto_metrizable (fun k => hdm (n k)) ?_
    rw [tendsto_pi_nhds]
    intro x
    have h1 := ((hcont x).tendsto w).comp hlim
    refine h1.congr fun k => ?_
    show u (y k) x = u (d (n k)) x
    rw [hn k]
  have hG : Measurable (Function.uncurry u) :=
    (stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable hcont
      fun w => (hum w).stronglyMeasurable).measurable
  let k0 : (closure half : Set Sph) := Classical.choice hne
  let r : Sph → (closure half : Set Sph) := fun w => if hw : w ∈ closure half then ⟨w, hw⟩ else k0
  have hr : Measurable r :=
    Measurable.dite (s := closure half) measurable_id' measurable_const isClosed_closure.measurableSet
  refine ⟨fun p => Function.uncurry u (r p.1, p.2),
    hG.comp ((hr.comp measurable_fst).prodMk measurable_snd), ?_⟩
  have hMae : ∀ᵐ x ∂ P.restrict A, x ∈ M := by
    rw [ae_iff]
    refine measure_mono_null (fun x hx => ?_) hN0
    exact not_not.1 hx
  filter_upwards [hMae] with x hx w hw
  show u (r w) x = _
  have e2 : (r w).1 = w := by simp only [r, dite_eq_left hw]
  simp only [u, ite_eq_left hx, e2]

/-- **The law of the ray of a side is a measurable function of the real part of the seed.** -/
theorem law_eq {p : PairParameters} (hp : p.good) (σ i : Bool) :
    ∃ G : ℝ → Measure Codes, Measurable G ∧ (∀ t, IsProbabilityMeasure (G t)) ∧
      ∀ u : ℂ, u.im = 1 → sideRayLaw p σ i u = (G u.re).map dec := by
  have hk : flowing p.q := ⟨hp.1.1, hp.1.2⟩
  set L := bankL p σ with hL
  set R := bankR p σ with hR
  set c := rayAngle p σ i * (Seed.flow p.q 0 0).σ with hc
  let m : ℝ → ℂ → ℝ := fun t w => lensMean (L + c) (R + c) (w + ((t : ℂ) + Complex.I))
  have hm : Measurable fun y : ℝ × ℂ => m y.1 y.2 := (measurable_lens _ _).comp
    (measurable_snd.add ((Complex.measurable_ofReal.comp measurable_fst).add measurable_const))
  have him : ∀ t : ℝ, ((t : ℂ) + Complex.I).im = 1 := fun t => by simp
  have hpr : ∀ t, properData W0 (m t) := fun t => by
    have h1 : ((t : ℂ) + Complex.I) ∈ H := show 0 < ((t : ℂ) + Complex.I).im by rw [him]; exact one_pos
    have h2 := N25_6Fin.proper_around (m := lensMean (L + c) (R + c)) (fun z hz => RayW.lens_harmonicAt _ _ hz) h1
    rw [around_height (him t)] at h2
    exact h2
  obtain ⟨G, hG, hGp, h⟩ := exists_family hk hm hpr
  refine ⟨G, hG, hGp, fun u hu1 => ?_⟩
  have hue : u = (u.re : ℂ) + Complex.I := Complex.ext (by simp) (by simp [hu1])
  rw [← h u.re]
  have e1 : (fun w => lensMean L R (w + u) + c) = m u.re := by
    funext w
    show _ = lensMean (L + c) (R + c) (w + ((u.re : ℂ) + Complex.I))
    rw [← hue, lens_add]
  show (maximal (Seed.flow p.q 0 0) (around hWin u) (fun w => lensMean L R (w + u) + c)).map Prod.fst = _
  rw [e1]
  exact maximal_window (around_height hu1) _

/-- The rays of a side are regular and their limit paths stay in the closed half plane. -/
theorem ae_side {p : PairParameters} (hp : p.good) (σ i : Bool) {u : ℂ} (hu : u ∈ H) :
    ∀ᵐ γ ∂sideRayLaw p σ i u, (∀ i, γ i ∈ N22_1.PrefixRegular) ∧ (Ray.limitPath hWin u γ).trace ⊆ closure half := by
  have hk : flowing p.q := ⟨hp.1.1, hp.1.2⟩
  have hb : (bnk p σ).valid := N63_3Fin.two_valid _ _
  have hr := (N43_2Fin.version (θ := rayAngle p σ i) hk hb hu).1
  have h1 : ∀ᵐ γ ∂sideRayLaw p σ i u, ∀ i, γ i ∈ N22_1.PrefixRegular := by
    rw [sideLaw_eq hk σ i hu]
    exact (ae_map_iff hr.aemeasurable RayW.measurableSet_regular).2 (N78_Mpk.ae_regular (θ := rayAngle p σ i) hk hb hu)
  filter_upwards [h1, ae_gd hp σ i hu] with γ a b using ⟨a, b.1⟩

attribute [local irreducible] stage CurveMeas.limitCurve Ray.limitPath lensOf chartSeed

/-- The image in the plane of the ray `γ` from the seed of the side lens. -/
def img (e : Bool) (s : ℂ) (q : DirectedPair × Ray) : Curve :=
  (Ray.limitPath hWin (chartSeed e q.1 s) q.2).map (atInfinity (lensOf e q.1 s).project)

/-- **The rays of a side: the law is a kernel, and the image is measurable.** -/
theorem side_kernel {p : PairParameters} (hp : p.good) {P : Measure DirectedPair} [IsProbabilityMeasure P] (hP : ∀ᵐ x ∂P, SeedM.Good x)
    (e : Bool) (s : ℂ) (σ i : Bool) : ∃ κ : Kernel DirectedPair Ray, IsMarkovKernel κ ∧
      (∀ᵐ x ∂P.restrict {x | ∃ l, lensProp e x s l}, κ x = sideRayLaw p σ i (chartSeed e x s)) ∧
      AEMeasurable (img e s) ((P.restrict {x | ∃ l, lensProp e x s l}) ⊗ₘ κ) := by
  obtain ⟨hAn, hs⟩ := seedMeasurable P hP e s
  obtain ⟨F, hFm, hF⟩ := exists_joint e s P hAn (chartEval P hP e s)
  obtain ⟨G, hG, hGp, h⟩ := law_eq hp σ i
  set A := {x : DirectedPair | ∃ l, lensProp e x s l} with hA
  set v := hs.mk with hv
  have hvm : Measurable v := hs.measurable_mk
  have hmem : ∀ᵐ x ∂P.restrict A, x ∈ A := ae_restrict_mem₀ hAn
  have hN : Measurable fun x => (G (v x).re).map dec :=
    (Measure.measurable_map _ measurable_dec).comp (hG.comp (Complex.measurable_re.comp hvm))
  let κ : Kernel DirectedPair Ray := ⟨_, hN⟩
  have hκ : ∀ x, κ x = (G (v x).re).map dec := fun _ => rfl
  have hM : IsMarkovKernel κ := ⟨fun x => by
    have := hGp (v x).re
    exact (Measure.isProbabilityMeasure_map_iff measurable_dec.aemeasurable).2 inferInstance⟩
  have hlaw : ∀ᵐ x ∂P.restrict A, κ x = sideRayLaw p σ i (chartSeed e x s) := by
    filter_upwards [hmem, hs.ae_eq_mk] with x h1 h2
    rw [hκ, h _ (seed_height h1), h2]
  refine ⟨κ, hM, hlaw, ?_⟩
  set μ := (P.restrict A) ⊗ₘ κ with hμ
  have hq : Measure.QuasiMeasurePreserving (Prod.fst : DirectedPair × Ray → DirectedPair) μ (P.restrict A) :=
    ⟨measurable_fst, by
      show (μ.fst).AbsolutelyContinuous _
      rw [hμ, Measure.fst_compProd]⟩
  obtain ⟨c, hc⟩ : ∃ c : DirectedPair × Ray → Curve, c = fun q => CurveMeas.limitCurve
      (stage (fun i => exhauster (around hWin Complex.I) i) (v q.1) q.2) := ⟨_, rfl⟩
  have hcm : AEMeasurable c μ := by
    rw [hc]
    exact aem_limit (fun i => exhauster (around hWin Complex.I) i) (hvm.comp measurable_fst).aemeasurable measurable_snd
  have hlim : ∀ x ∈ A, chartSeed e x s = v x → ∀ γ : Ray, (∀ i, γ i ∈ N22_1.PrefixRegular) →
      Ray.limitPath hWin (chartSeed e x s) γ = c (x, γ) := fun x hx hxv γ hγ => by
    have hV : ∀ i, exhauster (around hWin (chartSeed e x s)) i = exhauster (around hWin Complex.I) i := by
      intro i
      rw [around_height (seed_height hx)]
    rw [hc, limitPath_eq hV hγ, hxv]
  have hcl : MeasurableSet {c : Curve | c.trace ⊆ closure half} := (N17_2Chart.isClosed_traceIn isClosed_closure).measurableSet
  have hgood : ∀ᵐ q ∂μ, (∀ i, q.2 i ∈ N22_1.PrefixRegular) ∧ (hcm.mk c q).trace ⊆ closure half := by
    have hTm : MeasurableSet {q : DirectedPair × Ray | (∀ i, q.2 i ∈ N22_1.PrefixRegular) ∧ (hcm.mk c q).trace ⊆ closure half} :=
      (measurable_snd RayW.measurableSet_regular).inter (hcm.measurable_mk hcl)
    refine (Measure.ae_compProd_iff hTm).2 ?_
    filter_upwards [hmem, hs.ae_eq_mk, hlaw, Measure.ae_ae_of_ae_compProd hcm.ae_eq_mk] with x h1 h2 h3 h4
    have hu : chartSeed e x s ∈ H := show 0 < (chartSeed e x s).im by rw [seed_height h1]; exact one_pos
    have h5 := ae_side hp σ i hu
    rw [← h3] at h5
    filter_upwards [h4, h5] with γ a b
    refine ⟨b.1, ?_⟩
    rw [← a, ← hlim x h1 h2 γ b.1]
    exact b.2
  have hcg : ∀ᵐ q ∂μ, (c q).trace ⊆ closure half ∧ ∀ w ∈ closure half, F (w, q.1) = (lensOf e q.1 s).chart w := by
    filter_upwards [hgood, hcm.ae_eq_mk, hq.ae hF] with q h1 h2 h3
    exact ⟨h2 ▸ h1.2, h3⟩
  have key := aem_project (Ω := DirectedPair × Ray) (β := DirectedPair) (μ := μ)
    (fun q => lensOf e q.1 s) c Prod.fst measurable_fst F hFm (closure half) hcm hcg
  refine key.congr ?_
  filter_upwards [hgood, hq.ae hmem, hq.ae hs.ae_eq_mk] with q h1 h2 h3
  show _ = (Ray.limitPath hWin (chartSeed e q.1 s) q.2).map (atInfinity (lensOf e q.1 s).project)
  rw [hlim q.1 h2 h3 q.2 h1.1]

end IGBlueprint.Lib.N78_Mof.Sid
