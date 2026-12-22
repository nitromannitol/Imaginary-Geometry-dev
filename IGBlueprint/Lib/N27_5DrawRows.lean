import IGBlueprint.Lib.N27_5CaptureDefs
import IGBlueprint.Lib.N27_1Fields
import IGBlueprint.Lib.N27_1History
import IGBlueprint.Lib.N25_1LocalExits
import IGBlueprint.Lib.N14_4Kernel
import IGBlueprint.Lib.N4_6FieldCompose
import IGBlueprint.Lib.N21_3Cross
import IGBlueprint.Lib.N21_2PlaneCode
import IGBlueprint.Lib.N21_2GoodCode
import IGBlueprint.Lib.N22_1AdmissibleBall
import LQGMetric.Field.StandardBorelRange

/-! The helper ensemble exists (Node 27.5, capture, `drawRows`). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_5

open IGBlueprint IGBlueprint.Lib LQGMetric InteractingSLE.GFF

/-- Translation carries the zero-boundary law of `U` to the law of the translated window
with the constant mean `c`. -/
theorem map_moveField_gffLaw {U V : Window} (z : ℂ) (c : ℝ) (hU : ZBAdmissible U)
    (hV : ZBAdmissible V) (hpts : points V = {w : ℂ | w + z ∈ points U}) :
    (gffLaw U fun _ => 0).map (moveField V z c) = gffLaw V fun _ => c := by
  have hm : MapsTo (fun w : ℂ => w + z) (points V) (points U) := fun w hw => by
    rwa [hpts] at hw
  have hd : DifferentiableOn ℂ (fun w : ℂ => w + z) (points V) :=
    (differentiable_id.add_const _).differentiableOn
  have hi : InjOn (fun w : ℂ => w + z) (points V) := fun a _ b _ h => add_right_cancel h
  obtain ⟨P, hPs, hPv, -, hPd⟩ := N4_6FieldCompose.pullAdd_rule
    (U := U) (b := fun _ => c) hd hi hm continuousOn_const
  have hder : ∀ w : ℂ, deriv (fun w : ℂ => w + z) w = 1 := fun w => by simp
  have hP : ∀ φ u, P φ u = φ (u - z) := by
    intro φ u
    by_cases hu : u ∈ points U
    · have hmem : u - z ∈ points V := by
        rw [hpts]
        show u - z + z ∈ points U
        rwa [sub_add_cancel]
      have h := hPd φ (u - z) hmem
      rw [hder, norm_one, one_pow, mul_one, sub_add_cancel] at h
      exact h
    · have h1 : u ∉ tsupport (P φ : ℂ → ℝ) := fun h => hu (by
        obtain ⟨w, hw, rfl⟩ := hPs φ h
        exact hm hw)
      have h2 : u - z ∉ tsupport (φ : ℂ → ℝ) := fun h => hu (by
        have h3 : u - z ∈ points V := φ.tsupport_subset h
        rw [hpts] at h3
        change u - z + z ∈ points U at h3
        rwa [sub_add_cancel] at h3)
      rw [image_eq_zero_of_notMem_tsupport h1, image_eq_zero_of_notMem_tsupport h2]
  have h0 : LocallyIntegrableOn (fun _ : ℂ => c) (points V) := locallyIntegrableOn_const c
  have hZ := N25_2.isZeroBoundaryGFF_gffLaw_zero hU
  have hprob : IsProbabilityMeasure (gffLaw U fun _ => 0) :=
    N25_2.isProbabilityMeasure_gffLaw hU locallyIntegrableOn_zero
  have hmv : Measurable (moveField (U := U) V z c) := N25_1.measurable_moveField z c hm
  have hG : GFF (gffLaw U fun _ => 0) (moveField (U := U) V z c) (fun _ => c) := by
    refine (N25_2.gff_iff h0).2 ⟨hprob, hmv, ?_⟩
    refine ⟨(N25_2.measurable_sub_fld _).comp hmv, ?_⟩
    have hX : IsZBGFFProcess V (fun (φ : TestOn V) (T : Fld U) => T (P φ))
        (gffLaw U fun _ => 0) := by
      have hX0 := hZ.process
      refine ⟨fun φ => hX0.measurable _, hX0.gaussian.comp_right P,
        fun φ => hX0.centered _, fun φ ψ => ?_⟩
      refine (hX0.covariance_eq (P φ) (P ψ)).trans ?_
      have hUV : ((U : Window) : Set ℂ) = (fun w => w - z) ⁻¹' (V : Set ℂ) := by
        ext w
        have e : points V = {w : ℂ | w + z ∈ points U} := hpts
        change w ∈ points U ↔ w - z ∈ points V
        rw [e]
        show _ ↔ w - z + z ∈ points U
        rw [sub_add_cancel]
      have hf : ∀ χ : TestOn V, (P χ : ℂ → ℝ) = fun w => χ (w - z) := fun χ =>
        funext fun w => hP χ w
      rw [hUV, hf φ, hf ψ]
      exact N21_3.zeroGFFTestCov_translate_cross _ _ φ.contDiff.continuous ψ.contDiff.continuous
    have e : (fun (φ : TestOn V) (T : Fld U) =>
        (moveField V z c T - regular V fun _ => c) φ) = fun φ T => T (P φ) := by
      funext φ T
      show moveField V z c T φ - regular V (fun _ => c) φ = T (P φ)
      have h1 : moveField V z c T φ = T (P φ) + ∫ w, c * φ w := hPv T φ
      rw [h1, N25_2.regular_apply h0, add_sub_cancel_right]
    show IsZBGFFProcess V (fun (φ : TestOn V) (T : Fld U) =>
        (moveField V z c T - regular V fun _ => c) φ) (gffLaw U fun _ => 0)
    rw [e]
    exact hX
  exact N27_1.map_eq_gffLaw_of hV h0 hG

/-- A countable product of Markov kernels depends measurably on the parameter. -/
theorem measurable_infinitePi_kernel {α ι : Type} [MeasurableSpace α] {X : ι → Type}
    [∀ i, MeasurableSpace (X i)] (κ : ∀ i, Kernel α (X i)) [∀ i, IsMarkovKernel (κ i)] :
    Measurable (fun a => Measure.infinitePi (fun i => κ i a)) := by
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    (S := squareCylinders (fun i => {s : Set (X i) | MeasurableSet s}))
    generateFrom_squareCylinders.symm
    (isPiSystem_squareCylinders (fun i => MeasurableSpace.isPiSystem_measurableSet)
      (fun i => MeasurableSet.univ)) ?_
  rintro _ ⟨s, t, ht, rfl⟩
  have hm : ∀ i ∈ s, MeasurableSet (t i) := fun i _ => ht i (mem_univ i)
  have e : (fun a => Measure.infinitePi (fun i => κ i a) ((s : Set ι).pi t)) =
      fun a => ∏ i ∈ s, κ i a (t i) := by
    funext a
    exact Measure.infinitePi_pi (μ := fun i => κ i a) hm
  rw [e]
  exact Finset.measurable_prod s fun i hi => (κ i).measurable_coe (hm i hi)

/-- One label: a Markov kernel from the field of `U` to rays whose joint law with the
translated field is the maximal law on the translated window. -/
theorem label_kernel {k : ℝ} (hk : flowing k) (U : Window) (hUadm : ZBAdmissible U)
    (hbg : (Background.proper U (fun _ => 0)).valid) (hconn : IsConnected (points U))
    (htop : U ≠ ⊤) (z : ℂ) (hz : z ∈ points U) (θ : ℝ) :
    ∃ κ : Kernel (Fld U) Ray, IsMarkovKernel κ ∧
      ((diskLaw0 U) ⊗ₘ κ).map
          (fun x => (x.2, moveField (around U z) z (θ * (Seed.flow k 0 0).σ) x.1)) =
        maximal (.flow k 0 0) (around U z)
          (fun w => (fun _ => (0 : ℝ)) (w + z) + θ * (Seed.flow k 0 0).σ) := by
  have h22 : N27_1.H22 := fun p U m hp hU => IGBlueprint.n22_1 p U m hp hU
  set c : ℝ := θ * (Seed.flow k 0 0).σ with hc
  set V : Window := around U z with hV
  have hprop : properData V (fun w => (fun _ => (0 : ℝ)) (w + z) + c) :=
    N25_1.properData_around (b := Background.proper U (fun _ => 0)) hbg hconn htop hz c
  simp only [zero_add] at hprop ⊢
  have hp := N27_1.flow_good' hk
  have hVadm : ZBAdmissible V := hprop.1.2
  have hpts : points V = {w : ℂ | w + z ∈ points U} := by
    rw [hV]
    unfold around
    rw [if_neg htop]
    exact (U.isOpen.preimage (continuous_id.add continuous_const)).interior_eq
  have hm1 : MapsTo (fun w : ℂ => w + z) (points V) (points U) := fun w hw => by
    rwa [hpts] at hw
  have hm2 : MapsTo (fun w : ℂ => w + (-z)) (points U) (points V) := fun u hu => by
    rw [hpts]; simpa using hu
  set Φ : Fld U → Fld V := moveField V z c with hΦ
  set Ψ : Fld V → Fld U := moveField U (-z) (-c) with hΨ
  have hΦm : Measurable Φ := N25_1.measurable_moveField z c hm1
  have hΨm : Measurable Ψ := N25_1.measurable_moveField (-z) (-c) hm2
  have hΨΦ : ∀ f, Ψ (Φ f) = f := fun f => N25_1.moveField_inv z c hm1 hm2 f
  have hΦΨ : ∀ g, Φ (Ψ g) = g := by
    intro g
    have h := N25_1.moveField_inv (U := V) (V := U) (-z) (-c) hm2
      (by simpa only [neg_neg] using hm1) g
    exact (by simpa only [neg_neg] using h :
      moveField V z c (moveField U (-z) (-c) g) = g)
  set M : Measure (MaxPair V) := maximal (.flow k 0 0) V (fun _ => c) with hM
  have hMprob : IsProbabilityMeasure M := N27_1.isProb_maximal h22 hp hprop
  have hfield : M.map Prod.snd = gffLaw V fun _ => c :=
    N27_1.maximal_field h22 hp hprop (locallyIntegrableOn_const c)
  have hspec := N27_1.maximal_spec h22 hp hprop
  have hex := N27_1.exhausts_exhauster h22 hp hprop
  have hcont : ∀ᵐ x ∂M, ∀ i, x.1 i ∈ N20_0.planeCont :=
    N27_1.ae_planeCont_of_exitLaws hspec.2.2
      (fun n => N27_1.exitJoint_spec h22 hp hprop (hex.1 n).1)
  set code : Ray → ℕ → N21_2.PlaneCode := fun v m => N21_2.encodePlane (v m) with hcode
  set dec : (ℕ → N21_2.PlaneCode) → Ray := fun d m => N21_2.decodePlane (d m) with hdec
  have hcm : Measurable code :=
    Measurable.of_eval fun m => N21_2.measurable_encodePlane.comp (measurable_pi_apply m)
  have hdm : Measurable dec :=
    Measurable.of_eval fun m => N21_2.measurable_decodePlane.comp (measurable_pi_apply m)
  letI : MeasurableSpace (Fld U × (ℕ → N21_2.PlaneCode)) :=
    @Prod.instMeasurableSpace _ _ inferInstance MeasurableSpace.pi
  letI : StandardBorelSpace (ℕ → N21_2.PlaneCode) :=
    @StandardBorelSpace.pi_countable ℕ inferInstance (fun _ => N21_2.PlaneCode)
      (fun _ => inferInstance) (fun _ => inferInstance)
  set F : MaxPair V → Fld U × (ℕ → N21_2.PlaneCode) := fun x => (Ψ x.2, code x.1) with hF
  have hFm : Measurable F := (hΨm.comp measurable_snd).prodMk (hcm.comp measurable_fst)
  set N : Measure (Fld U × (ℕ → N21_2.PlaneCode)) := M.map F with hN
  have hNprob : IsProbabilityMeasure N :=
    (Measure.isProbabilityMeasure_map_iff hFm.aemeasurable).2 hMprob
  have hNfst : N.fst = diskLaw0 U := by
    have h1 : N.fst = (M.map Prod.snd).map Ψ := by
      rw [Measure.fst, hN, Measure.map_map measurable_fst hFm,
        Measure.map_map hΨm measurable_snd]
      rfl
    rw [h1, hfield, ← map_moveField_gffLaw z c hUadm hVadm hpts,
      Measure.map_map hΨm hΦm]
    have hid : Ψ ∘ Φ = id := funext hΨΦ
    rw [hid, Measure.map_id]
    rfl
  set κ' : Kernel (Fld U) (ℕ → N21_2.PlaneCode) := N.condKernel with hκ'
  set κ : Kernel (Fld U) Ray := κ'.map dec with hκ
  have hκM : IsMarkovKernel κ := Kernel.IsMarkovKernel.map κ' hdm
  refine ⟨κ, hκM, ?_⟩
  have hdis : diskLaw0 U ⊗ₘ κ' = N := by
    rw [← hNfst]
    exact N.disintegrate N.condKernel
  have hdf : IsProbabilityMeasure (diskLaw0 U) :=
    N25_2.isProbabilityMeasure_gffLaw hUadm locallyIntegrableOn_zero
  have hcomp : diskLaw0 U ⊗ₘ κ = N.map (Prod.map id dec) := by
    rw [hκ, Measure.compProd_map hdm, hdis]
  have hG : Measurable (fun x : Fld U × Ray => (x.2, Φ x.1)) :=
    measurable_snd.prodMk (hΦm.comp measurable_fst)
  have hpm : Measurable (Prod.map (id : Fld U → Fld U) dec) := measurable_id.prodMap hdm
  show (diskLaw0 U ⊗ₘ κ).map (fun x => (x.2, Φ x.1)) = M
  rw [hcomp, hN, Measure.map_map hG hpm, Measure.map_map (hG.comp hpm) hFm]
  have hae : ((fun x : Fld U × Ray => (x.2, Φ x.1)) ∘ Prod.map id dec) ∘ F =ᵐ[M] id := by
    filter_upwards [hcont] with x hx
    have e : dec (code x.1) = x.1 := by
      funext m
      exact N21_2.decodePlane_encode (hx m)
    show (dec (code x.1), Φ (Ψ x.2)) = x
    rw [e, hΦΨ]
  rw [Measure.map_congr hae, Measure.map_id]

/-- **`drawRows`**: the helper ensemble exists. -/
theorem drawRows {k : ℝ} (hk : flowing k) (U : Window) (hU : Disk U)
    (z : List2) (hz : ∀ i, denseList U (z i)) (θ : Fin 2 → ℝ) :
    ∃ μ Q, Ensemble k U z θ μ Q := by
  obtain ⟨c0, ρ0, hρ0, hball⟩ := hU
  have hUne : (points U).Nonempty := by
    rw [hball]; exact ⟨c0, mem_ball_self hρ0⟩
  have hUadm : ZBAdmissible U := by
    refine N22_1.zbAdmissible_of_disjoint_ball (c := c0 + ((ρ0 + 2 : ℝ) : ℂ))
      one_pos ?_
    rw [hball]
    refine ball_disjoint_ball ?_
    rw [dist_self_add_right, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    linarith
  have hconn : IsConnected (points U) := by
    rw [hball]
    exact (convex_ball c0 ρ0).isConnected ⟨c0, mem_ball_self hρ0⟩
  have htop : U ≠ ⊤ := by
    intro e
    have hu : points U = univ := by rw [e]; rfl
    have hb : Bornology.IsBounded (univ : Set ℂ) := by
      rw [← hu, hball]; exact isBounded_ball
    exact NormedSpace.unbounded_univ ℝ ℂ hb
  have hbg : (Background.proper U (fun _ => 0)).valid :=
    Or.inl ⟨⟨hUne, hUadm⟩, htop, fun _ _ => InnerProductSpace.harmonicAt_const _, rfl⟩
  have hzU : ∀ i : Lab, z i.1 i.2.1 ∈ points U := fun i => (hz i.1).1 ⟨i.2.1, rfl⟩
  choose κ hκM hκ using fun i : Lab =>
    label_kernel hk U hUadm hbg hconn htop (z i.1 i.2.1) (hzU i) (θ i.1)
  have : ∀ i, IsMarkovKernel (κ i) := hκM
  have hdf : IsProbabilityMeasure (diskLaw0 U) :=
    N25_2.isProbabilityMeasure_gffLaw hUadm locallyIntegrableOn_zero
  let Q : Kernel (Fld U) Draw :=
    ⟨fun f => Measure.infinitePi (fun i => κ i f), measurable_infinitePi_kernel κ⟩
  have hQ : ∀ f, Q f = Measure.infinitePi (fun i => κ i f) := fun _ => rfl
  have hQM : IsMarkovKernel Q := ⟨fun f => by rw [hQ]; infer_instance⟩
  have hind : ∀ f, iIndepFun (fun i (y : Draw) => y i) (Q f) := by
    intro f
    rw [hQ]
    exact iIndepFun_infinitePi (P := fun i => κ i f) (X := fun _ y => y)
      (fun _ => measurable_id)
  set μ : Measure (Fld U × Draw) := diskLaw0 U ⊗ₘ Q with hμ
  have hμprob : IsProbabilityMeasure μ := by rw [hμ]; infer_instance
  have hfst : μ.map Prod.fst = diskLaw0 U := Measure.fst_compProd _ _
  have hone : ∀ i, μ.map (fun x => (x.1, x.2 i)) = diskLaw0 U ⊗ₘ κ i := by
    intro i
    have hev : Measurable (fun y : Draw => y i) := measurable_pi_apply i
    have h1 : Q.map (fun y : Draw => y i) = κ i := by
      ext f : 1
      rw [Kernel.map_apply Q hev, hQ]
      exact Measure.infinitePi_map_eval (μ := fun i => κ i f) i
    have h2 := Measure.compProd_map (μ := diskLaw0 U) (κ := Q) hev
    rw [h1] at h2
    exact h2.symm
  refine ⟨μ, Q, ?_, hQM, rfl, Eventually.of_forall hind⟩
  refine ⟨hk, ⟨hbg, hconn, fun e => (htop e).elim⟩, hμprob, ?_, fun i => ?_, ?_⟩
  · refine ⟨measurable_fst.aemeasurable, ?_⟩
    change μ.map Prod.fst = (Background.proper U (fun _ => 0)).law
    rw [hfst]
    unfold Background.law
    rw [if_neg (show (Background.proper U (fun _ => 0)).U ≠ ⊤ from htop)]
    rfl
  · have hγm : Measurable (fun x : Fld U × Draw => x.2 i) :=
      (measurable_pi_apply i).comp measurable_snd
    refine ⟨hzU i, hγm.aemeasurable, ?_⟩
    dsimp only
    split_ifs with hT
    · exact (htop hT).elim
    set c : ℝ := θ i.1 * (Seed.flow k 0 0).σ with hc
    have hm1 : MapsTo (fun w : ℂ => w + z i.1 i.2.1) (points (around U (z i.1 i.2.1)))
        (points U) := by
      intro w hw
      unfold around at hw
      rw [if_neg htop] at hw
      exact interior_subset (s := (fun w => w + z i.1 i.2.1) ⁻¹' points U) hw
    have hΦm : Measurable (moveField (U := U) (around U (z i.1 i.2.1)) (z i.1 i.2.1) c) :=
      N25_1.measurable_moveField _ c hm1
    have hG : Measurable (fun x : Fld U × Ray =>
        (x.2, moveField (around U (z i.1 i.2.1)) (z i.1 i.2.1) c x.1)) :=
      measurable_snd.prodMk (hΦm.comp measurable_fst)
    have hpair : Measurable (fun x : Fld U × Draw => (x.1, x.2 i)) :=
      measurable_fst.prodMk hγm
    refine ⟨(hG.comp hpair).aemeasurable, ?_⟩
    have h := hκ i
    rw [← hone i, Measure.map_map hG hpair] at h
    exact h
  · refine ⟨Q, ?_, ?_⟩
    · exact N14_4.given_compProd (diskLaw0 U) Q
    · exact Eventually.of_forall hind

end IGBlueprint.Lib.N27_5
