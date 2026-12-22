import IGBlueprint.Lib.Stm29_2
import IGBlueprint.Lib.Stm29_1
import IGBlueprint.Lib.Stm29_5
import IGBlueprint.Lib.N29_9FinAsm

/-!
# Node 29.9: the statement for a sample on a standard space, and for every sample

`core`: the three conclusions of 29.9 for a sample of three rays on a standard space. `of_standard`: they pass to every
space on which the rays are the same functions of the sample.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N29_9Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N29_8Geo IGBlueprint.Lib.N28_4Fin
  IGBlueprint.Lib.N29_8Fin IGBlueprint.Lib.N29_8Plane
open IGBlueprint.Lib.N22_1Fin (rayCode rayDecode RayPath StdAe ae_map_of_ae' measurable_rayDecode measurable_rayCode Good
  rayDecode_rayCode measurable_addIndexP rayDecode_good measurableSet_good
  exitCurve measurable_exitCurve exitCurve_eq)
open IGBlueprint.Lib.N28_2Fin (encR decR measurable_encR measurable_decR decR_encR RayStd)

/-- The grounded first and third ray, the paths of the two rays, and the grounded second ray. -/
def obsZ (g : Fin 3 → Ray) : Ray × Ray := ((g 0).ground, (g 0).companion (g 2))
def obsC (g : Fin 3 → Ray) : OpenPath × OpenPath := (Ray.geometry ⊤ 0 (g 0), Ray.geometry ⊤ 0 (g 2))
def obsY (g : Fin 3 → Ray) : Ray := (g 0).companion (g 1)

/-- The conclusion of 29.9. -/
def Concl {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (p : Seed) (θ : Fin 3 → ℝ) (γ : Ω → Fin 3 → Ray) : Prop :=
  Recovers P (fun x => obsC (γ x)) (fun x => obsZ (γ x)) ∧ Recovers P (fun x => obsZ (γ x)) (fun x => obsC (γ x)) ∧
    Conditional P (fun x => obsZ (γ x)) (fun x => obsY (γ x)) (MiddleLaw p θ)

/-- **The conclusion passes to every space on which the rays are the same functions of the sample.** -/
theorem of_standard {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {p : Seed} {θ : Fin 3 → ℝ}
    {γ : Ω → Fin 3 → Ray} {γ' : Ω' → Fin 3 → Ray} {R : Ω → Ω'} (hR : Measurable R) (he : ∀ᵐ x ∂P, γ' (R x) = γ x)
    (H : Concl (P.map R) p θ γ') : Concl P p θ γ := by
  have hc : ∀ {X : Type} (f : (Fin 3 → Ray) → X), (fun x => f (γ' x)) ∘ R =ᵐ[P] fun x => f (γ x) := fun f =>
    he.mono fun x hx => congrArg f hx
  obtain ⟨⟨h1, f, hf, hf'⟩, ⟨h2, g, hg, hg'⟩, K, hK, hKR⟩ := H
  refine ⟨⟨(h1.comp_measurable hR).congr (hc obsC), f, hf, ?_⟩, ⟨(h2.comp_measurable hR).congr (hc obsZ), g, hg, ?_⟩, K,
    RMk.given_congr (N73_1Fin.given_pull hR.aemeasurable hK) (hc obsZ) (hc obsY), ?_⟩
  · filter_upwards [ae_of_ae_map hR.aemeasurable hf', he] with x a1 a2
    rwa [a2] at a1
  · filter_upwards [ae_of_ae_map hR.aemeasurable hg', he] with x a1 a2
    rwa [a2] at a1
  · rw [AEMeasurable.map_map_of_aemeasurable h2 hR.aemeasurable, Measure.map_congr (hc obsZ)] at hKR
    exact hKR

theorem stdAe_rays {μ : Measure (Ray × Ray)} (h : ∀ᵐ x ∂μ, (∀ n, x.1 n ∈ Good) ∧ ∀ n, x.2 n ∈ Good) : StdAe μ :=
  ⟨RayStd × RayStd, inferInstance, inferInstance, fun x => (encR x.1, encR x.2), fun s => (decR s.1, decR s.2),
    (measurable_encR.comp measurable_fst).prodMk (measurable_encR.comp measurable_snd),
    (measurable_decR.comp measurable_fst).prodMk (measurable_decR.comp measurable_snd),
    h.mono fun _ hx => Prod.ext (decR_encR hx.1) (decR_encR hx.2)⟩

/-- A sequence of stopped copies determines the canonical ray and the index. -/
theorem sequence_inj {E E' : PlaneRay} {i j : ℤ} (h : Nice E) (h' : Nice E')
    (hs : (E.addIndex i).sequence = (E'.addIndex j).sequence) : E = E' ∧ i = j := by
  refine ⟨eq_of_exitPath h h' fun n => ?_, ?_⟩
  · rw [← geometry_sequence h i n, ← geometry_sequence h' j n, hs]
  · have h1 := groundIndex_sequence h i
    rw [hs, groundIndex_sequence h' j] at h1
    omega

theorem sequence_inj₀ {E E' : PlaneRay} (h : Nice E) (h' : Nice E') (hs : E.sequence = E'.sequence) : E = E' :=
  (sequence_inj (i := 0) (j := 0) h h' (by rw [N26_1Fin.addIndex_zero, N26_1Fin.addIndex_zero]; exact hs)).1

variable {Ω : Type} [MeasurableSpace Ω] {p : Seed} {P : Measure Ω} {θ : Fin 3 → ℝ} {h : Ω → PlaneField}
  {γ : Ω → Fin 3 → Ray} {e : Ω → Fin 3 → PlaneRay} {j : Ω → Fin 3 → ℤ}

theorem Smp3.obs (S : Smp3 P p θ h γ e j) : ∀ᵐ x ∂P, obsZ (γ x) = ((e x 0).sequence, (nu3 e j 2 x).sequence) ∧
    obsY (γ x) = (nu3 e j 1 x).sequence ∧
    obsC (γ x) = (fun n => (e x 0).exitPath (exhauster ⊤ n), fun n => (e x 2).exitPath (exhauster ⊤ n)) := by
  filter_upwards [(S.pair (s := ![0, 1]) (by decide)).frozen, (S.pair (s := ![0, 2]) (by decide)).frozen, S.seq, S.nice]
    with x a1 a2 a3 a4
  refine ⟨Prod.ext a1.1 a2.2.1, a1.2.1, Prod.ext (funext fun n => ?_) (funext fun n => ?_)⟩
  · show Ray.geometry ⊤ 0 (γ x 0) n = _
    rw [a3 0, geometry_sequence (a4 0).1]
  · show Ray.geometry ⊤ 0 (γ x 2) n = _
    rw [a3 2, geometry_sequence (a4 2).1]

/-- **The conclusion for a sample on a standard space.** -/
theorem core (h291 : IGBlueprint.Lib.Stm.n29_1) (h292 : IGBlueprint.Lib.Stm.n29_2)
    (h295 : IGBlueprint.Lib.Stm.n29_5) (hPl : PlaneGraphs) (S : Smp3 P p θ h γ e j) (hP : StdAe P)
    (hl : 0 ≤ θ 0) (h₁ : θ 0 < θ 1) (h₂ : θ 1 < θ 2) (hr : θ 2 < p.r / p.σ) : Concl P p θ γ := by
  have hp := S.good
  have hk := S.lt
  have hPp : IsProbabilityMeasure P := S.fam.2.1
  have S2 := S.pair (s := ![0, 2]) (by decide)
  have hd2 : (θ ∘ ![(0 : Fin 3), 2]) 1 - (θ ∘ ![(0 : Fin 3), 2]) 0 ∈ Ioo 0 (p.r / p.σ) := by
    show θ 2 - θ 0 ∈ _; exact ⟨by linarith, by linarith⟩
  obtain ⟨Z, K, hK, hZm, hZe, hgiv, hmid⟩ := exists_middle h291 h292 h295 hPl S hP hl h₁ h₂ hr
  -- one Borel version of the sequences
  obtain ⟨T, hT, hTg, hTe⟩ := exists_sq (μ := P.map (fun x => e x 0) + (P.map (nu3 e j 1) + P.map (nu3 e j 2))) (by
    refine ae_add_measure_iff.2 ⟨(ae_map_iff (S.meas_e 0) measurableSet_good).2 ?_,
      ae_add_measure_iff.2 ⟨(ae_map_iff (aem_nu3 S 1) measurableSet_good).2 ?_,
        (ae_map_iff (aem_nu3 S 2) measurableSet_good).2 ?_⟩⟩
    · exact S.nice.mono fun x h1 => (h1 0).1.full.st.1
    · exact S.nice.mono fun x h1 => N26_1Fin.good_addIndex (h1 1).1.full.st.1 _
    · exact S.nice.mono fun x h1 => N26_1Fin.good_addIndex (h1 2).1.full.st.1 _)
  obtain ⟨hT0, hT1⟩ := ae_add_measure_iff.1 hTe
  obtain ⟨hT1, hT2⟩ := ae_add_measure_iff.1 hT1
  set s : RayPath → Ray := fun c => T (rayDecode c) with hs
  have hsm : Measurable s := hT.comp measurable_rayDecode
  have hread : ∀ᵐ x ∂P, s (Z x).1.1 = (e x 0).sequence ∧ s (Z x).1.2 = (nu3 e j 2 x).sequence ∧
      s (Z x).2.1 = (nu3 e j 1 x).sequence := by
    filter_upwards [hZe, S.nice, ae_of_ae_map (S.meas_e 0) hT0, ae_of_ae_map (aem_nu3 S 1) hT1,
      ae_of_ae_map (aem_nu3 S 2) hT2] with x a1 a2 a3 a4 a5
    rw [a1]
    refine ⟨?_, ?_, ?_⟩
    · show T (rayDecode (rayCode _)) = _
      rw [rayDecode_rayCode (a2 0).1.full.st.1, a3]
    · show T (rayDecode (rayCode _)) = _
      rw [rayDecode_rayCode (show nu3 e j 2 x ∈ Good from N26_1Fin.good_addIndex (a2 2).1.full.st.1 _), a5]
    · show T (rayDecode (rayCode _)) = _
      rw [rayDecode_rayCode (show nu3 e j 1 x ∈ Good from N26_1Fin.good_addIndex (a2 1).1.full.st.1 _), a4]
  have hZs : ∀ᵐ x ∂P, obsZ (γ x) = (s (Z x).1.1, s (Z x).1.2) := by
    filter_upwards [S.obs, hread] with x a1 a2
    rw [a1.1, a2.1, a2.2.1]
  let sq : RayPath × RayPath → Ray × Ray := fun z => (s z.1, s z.2)
  have hsq : Measurable sq := (hsm.comp measurable_fst).prodMk (hsm.comp measurable_snd)
  have hZ1 : Measurable fun x => (Z x).1 := measurable_fst.comp hZm
  have hZa : AEMeasurable (fun x => obsZ (γ x)) P := (hsq.comp hZ1).aemeasurable.congr (hZs.mono fun _ hx => hx.symm)
  let enc : Ray × Ray → RayStd × RayStd := fun x => (encR x.1, encR x.2)
  have henc : Measurable enc := (measurable_encR.comp measurable_fst).prodMk (measurable_encR.comp measurable_snd)
  have hdec : ∀ a, decR (encR (s a)) = s a := fun a => decR_encR (hTg _)
  have hencinj : ∀ z z', enc (sq z) = enc (sq z') → sq z = sq z' := fun z z' he =>
    Prod.ext ((hdec _).symm.trans ((congrArg (fun q => decR q.1) he).trans (hdec _)))
      ((hdec _).symm.trans ((congrArg (fun q => decR q.2) he).trans (hdec _)))
  -- the paths
  let C : Ω → (ℕ → Curve) × (ℕ → Curve) := fun x =>
    (fun n => exitCurve (exhauster ⊤ n) (e x 0), fun n => exitCurve (exhauster ⊤ n) (e x 2))
  have hC : AEMeasurable C P :=
    ((measurable_pi_iff.2 fun n => measurable_exitCurve _).comp_aemeasurable (S.meas_e 0)).prodMk
      ((measurable_pi_iff.2 fun n => measurable_exitCurve _).comp_aemeasurable (S.meas_e 2))
  have hCn : ∀ᵐ x ∂P, C x = (fun n => (e x 0).exitPath (exhauster ⊤ n), fun n => (e x 2).exitPath (exhauster ⊤ n)) :=
    S.nice.mono fun x a1 => Prod.ext (funext fun n => exitCurve_eq _ (a1 0).1.full.st)
      (funext fun n => exitCurve_eq _ (a1 2).1.full.st)
  have hCe : ∀ᵐ x ∂P, obsC (γ x) = C x := by
    filter_upwards [S.obs, hCn] with x a1 a2
    rw [a1.2.2, a2]
  -- the good points
  let E : Set Ω := {x | (Nice (e x 0) ∧ Nice (e x 2) ∧ Fine (e x 2)) ∧
    C x = (fun n => (e x 0).exitPath (exhauster ⊤ n), fun n => (e x 2).exitPath (exhauster ⊤ n)) ∧
    (sq (Z x).1 = ((e x 0).sequence, (nu3 e j 2 x).sequence)) ∧ (Z x).1 = (rayCode (e x 0), rayCode (nu3 e j 2 x)) ∧
    Pair p (θ 0) (θ 2) (e x 0) (nu3 e j 2 x)}
  have hE : ∀ᵐ x ∂P, x ∈ E := by
    filter_upwards [S.nice, hCn, hread, hZe, N29_8Geo.ae_pair h291 h292 hp hk S2.fam hd2, S2.frozen, S2.nu_fine]
      with x a1 a2 a3 a4 a5 a6 a7
    exact ⟨⟨(a1 0).1, (a1 2).1, (a1 2).2⟩, a2, Prod.ext a3.1 a3.2.1, by rw [a4]; rfl, a5 _ _ (a1 0).2 a7 a6.1 a6.2.1⟩
  have hpaths : ∀ x ∈ E, ∀ y ∈ E, C x = C y → e x 0 = e y 0 ∧ e x 2 = e y 2 := by
    rintro x ⟨a1, a2, -⟩ y ⟨b1, b2, -⟩ he
    rw [a2, b2] at he
    exact ⟨eq_of_exitPath a1.1 b1.1 fun n => congrFun (congrArg Prod.fst he) n,
      eq_of_exitPath a1.2.1 b1.2.1 fun n => congrFun (congrArg Prod.snd he) n⟩
  have hseq : ∀ x ∈ E, ∀ y ∈ E, enc (sq (Z x).1) = enc (sq (Z y).1) →
      e x 0 = e y 0 ∧ e x 2 = e y 2 ∧ nu3 e j 2 x = nu3 e j 2 y := by
    rintro x ⟨a1, -, a3, -⟩ y ⟨b1, -, b3, -⟩ he
    have h1 := hencinj _ _ he
    rw [a3, b3] at h1
    obtain ⟨h2, h3⟩ := sequence_inj a1.2.1 b1.2.1 (congrArg Prod.snd h1)
    exact ⟨sequence_inj₀ a1.1 b1.1 (congrArg Prod.fst h1), h2, by unfold nu3; rw [h2, h3]⟩
  have hFm : AEMeasurable (fun x => enc (sq (Z x).1)) P := (henc.comp (hsq.comp hZ1)).aemeasurable
  -- the codes from the paths
  obtain ⟨g₁, hg₁, hg₁e⟩ := N26_1Fin.inj_factor hP hC (G := fun x => (Z x).1) hZ1.aemeasurable (c := id) (d := id)
    measurable_id measurable_id (ae_of_all _ fun _ => rfl) hE (by
      intro x hx y hy he
      obtain ⟨h1, h2⟩ := hpaths x hx y hy he
      have h3 := hx.2.2.2.2
      have h4 := hy.2.2.2.2
      rw [← h1] at h4
      unfold nu3 at h3 h4
      rw [← h2] at h4
      have h5 := turn_unique hx.1.2.2 h3 h4
      show (Z x).1 = (Z y).1
      rw [hx.2.2.2.1, hy.2.2.2.1, h1]
      unfold nu3
      rw [h5, h2])
  -- the paths from the sequences
  obtain ⟨g₂, hg₂, hg₂e⟩ := N26_1Fin.inj_factor hP hFm (G := C) hC (c := id) (d := id)
    measurable_id measurable_id (ae_of_all _ fun _ => rfl) hE (by
      intro x hx y hy he
      obtain ⟨h1, h2, -⟩ := hseq x hx y hy he
      rw [hx.2.1, hy.2.1, h1, h2])
  -- the codes from the sequences
  obtain ⟨g₃, hg₃, hg₃e⟩ := N26_1Fin.inj_factor hP hFm (G := fun x => (Z x).1) hZ1.aemeasurable (c := id) (d := id)
    measurable_id measurable_id (ae_of_all _ fun _ => rfl) hE (by
      intro x hx y hy he
      obtain ⟨h1, -, h3⟩ := hseq x hx y hy he
      show (Z x).1 = (Z y).1
      rw [hx.2.2.2.1, hy.2.2.2.1, h1, h3])
  refine ⟨⟨hC.congr (hCe.mono fun _ hx => hx.symm), sq ∘ g₁, hsq.comp hg₁, ?_⟩, ⟨hZa, g₂ ∘ enc, hg₂.comp henc, ?_⟩, ?_⟩
  · filter_upwards [hCe, hZs, hg₁e] with x a1 a2 a3
    show sq (g₁ (obsC (γ x))) = _
    rw [a1, ← a3, a2]
  · filter_upwards [hCe, hZs, hg₂e] with x a1 a2 a3
    show g₂ (enc (obsZ (γ x))) = _
    rw [a1, a2, a3]
  -- the kernel
  · have hs2 : Measurable fun y : RayPath × PlaneField => s y.1 := hsm.comp measurable_fst
    let k : Ray × Ray → Measure Ray := fun t => (K (g₃ (enc t))).map fun y => s y.1
    have hkm : Measurable k := ((Measure.measurable_map _ hs2).comp K.measurable).comp (hg₃.comp henc)
    have hkp : ∀ t, IsProbabilityMeasure (k t) := fun t =>
      (Measure.isProbabilityMeasure_map_iff hs2.aemeasurable).2 inferInstance
    have hkk : ∀ᵐ x ∂P, k (sq (Z x).1) = (K (Z x).1).map fun y => s y.1 := by
      filter_upwards [hg₃e] with x a1
      show (K (g₃ (enc (sq (Z x).1)))).map _ = _
      rw [← a1]
    have g1 := N73_1Fin.given_push (N73_1Fin.given_map_right hgiv hs2) hsq (F' := fun x => obsZ (γ x)) hZs hkm hkp hkk
    refine ⟨k, RMk.given_congr g1 (EventuallyEq.refl _ _) ?_, ?_⟩
    · filter_upwards [S.obs, hread] with x a1 a2
      show s (Z x).2.1 = _
      rw [a1.2.1, a2.2.2]
    · have hsZ := hsq.comp hZ1
      rw [Measure.map_congr hZs]
      refine ae_map_of_ae' (f := fun x => sq (Z x).1) hsZ hP (stdAe_rays ?_) ?_
      · exact (ae_map_iff hsZ.aemeasurable ((measurable_fst meas_goodSeq).inter (measurable_snd meas_goodSeq))).2
          (ae_of_all _ fun x => ⟨hTg _, hTg _⟩)
      · filter_upwards [hmid s hsm (fun c => hTg _) (hread.mono fun _ hx => hx.2.2), hkk, hread] with x a1 a2 a3
        rw [a2]
        show MiddleLaw p θ (s (Z x).1.1, s (Z x).1.2) _
        rw [a3.1, a3.2.1]
        exact a1

end IGBlueprint.Lib.N29_9Fin
