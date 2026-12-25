import IGBlueprint.Lib.P8fForward
import IGBlueprint.Lib.N22_1AbsoluteExitExistence
import IGBlueprint.Lib.N22_1Fin
import IGBlueprint.Lib.N22_1FinExistsExit
import IGBlueprint.Lib.N78_MriGra

/-!
# A flow line stopped at the exit of a window is read from the field near that window

For `p = Seed.flow κ 0 0` and a window `V` compactly inside `O` there are one window `A ≤ O` and one
function `G` of the field on `A` such that, in every proper domain `U ⊇ O` and for every harmonic mean `m`,
the ray stopped at the exit of `V` (path and winding integer) is `G` of the field on `A`. The same `A` and `G`
read the ray from the whole plane field, for every absolute exit law of `V`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Real Classical
open LQGMetric InteractingSLE.GFF
namespace IGBlueprint.Lib.P8f
open IGBlueprint IGBlueprint.Lib N21_2 N25_2

/-- The seam data of a small domain serves every larger domain, with the same collar. -/
def seamMono {U U' O : Window} {K : Set ℂ} (G : N22_1.ExitSeamSetup U O K) (h : U ≤ U') :
    N22_1.ExitSeamSetup U' O K :=
  { r := G.r, pos := G.pos, I := G.I, J := G.J, B := G.B, C := G.C, W := G.W
    Xne := G.Xne, Yne := G.Yne, XB := G.XB, YC := G.YC, BC := G.BC, BCbounded := G.BCbounded
    BCne := G.BCne, AW := G.AW, WO := G.WO, WU := ⟨G.WU.1, G.WU.2.trans h⟩, KA := G.KA, BW := G.BW
    CW := G.CW, KB := G.KB, KC := G.KC, ψ := G.ψ, θ := G.θ
    ψplateau := ⟨G.ψplateau.1, G.ψplateau.2.1, G.ψplateau.2.2.1.trans h, G.ψplateau.2.2.2⟩
    ψone := G.ψone
    θplateau := ⟨G.θplateau.1, G.θplateau.2.1, G.θplateau.2.2.1.trans h, G.θplateau.2.2.2⟩
    θsupport := G.θsupport }

/-- In one proper domain the ray stopped at the exit of `V` is a function of the field. -/
theorem exit_ray_of_field {κ : ℝ} (hk : flowing κ) {V U : Window} {m : ℂ → ℝ} (hV : exitWindow V U)
    (hU : properData U m) (c : PlaneRay → ℝ) (hc : Measurable c) :
    ∃ φ : Fld U → ℝ, Measurable φ ∧
      ∀ᵐ x ∂exitJoint (Seed.flow κ 0 0) m V U, c x.1 = φ x.2 := by
  have hp : (Seed.flow κ 0 0).good := N26_1Fin.flow_good κ hk
  have hW : Exhausts U (exhauster U) :=
    Classical.epsilon_spec (N22_1Fin.exists_exhausts_of_proper hU)
  have hE : ∀ V', exitWindow V' U →
      ∃ J : Measure (ExitPair U), ExitPrescription (Seed.flow κ 0 0) m V' J :=
    fun V' hV' => N22_1Fin.exists_exit _ hp U m hU V' hV'
  have hQ : ∀ V', exitWindow V' U → N22_1Fin.UniqueExit (Seed.flow κ 0 0) U m V' :=
    fun V' hV' => N22_1Fin.uniqueExit _ hp U m hU V' hV'
  have hM : Maximal (Seed.flow κ 0 0) U m (exhauster U) (maximal (Seed.flow κ 0 0) U m) :=
    Classical.epsilon_spec (N22_1Fin.maximal_spec hU hE hQ hW).exists
  obtain ⟨-, F, hF, hFae⟩ := N78_Mri.rayGraphStep κ hk U m hU
  obtain ⟨n, hn⟩ : ∃ n, closure (points V) ⊆ points (exhauster U n) := by
    have hcov : closure (points V) ⊆ ⋃ i, points (exhauster U i) := hW.2.symm ▸ hV.2.2.2
    have hmono : Monotone fun i => points (exhauster U i) :=
      monotone_nat_of_le_succ fun i => subset_closure.trans (hW.1 i).2.2
    exact hV.2.2.1.elim_directed_cover _ (fun i => (exhauster U i).isOpen) hcov hmono.directed_le
  have hVn : points V ⊆ points (exhauster U n) := subset_closure.trans hn
  have hres := N22_1Fin.exitJoint_restrict (V := V) (O := exhauster U n) hU (hQ V hV) hV
    (hE _ (hW.1 n).1) hVn
  have hlaw : HasLawOn (maximal (Seed.flow κ 0 0) U m) (fun y => (y.1 n, y.2))
      (exitJoint (Seed.flow κ 0 0) m (exhauster U n) U) := hM.2.2 n
  have hJn := N22_1Fin.exitJoint_spec (hE _ (hW.1 n).1)
  have hgood := N22_1Fin.ae_good hJn
  rw [N22_1Fin.map_exitRestrict hgood V] at hres
  let k : Ray × Fld U → ExitPair U := fun y => N22_1Fin.restr V (y.1 n, y.2)
  have hk' : AEMeasurable k (maximal (Seed.flow κ 0 0) U m) :=
    (N22_1Fin.measurable_restr V).comp_aemeasurable hlaw.1
  have hmap : (maximal (Seed.flow κ 0 0) U m).map k = exitJoint (Seed.flow κ 0 0) m V U := by
    rw [← hres, ← hlaw.2, AEMeasurable.map_map_of_aemeasurable
      (N22_1Fin.measurable_restr V).aemeasurable hlaw.1]
    rfl
  have hcore : Measurable fun e : PlaneRay => c ((N20_0.planeContinuous e).exitRay V) :=
    hc.comp (N22_1.measurable_exitRay_version V)
  refine ⟨fun h => c ((N20_0.planeContinuous (F h n)).exitRay V),
    hcore.comp ((measurable_pi_apply n).comp hF), ?_⟩
  rw [← hmap]
  refine (ae_map_iff hk' (measurableSet_eq_fun (hc.comp measurable_fst)
    ((hcore.comp ((measurable_pi_apply n).comp hF)).comp measurable_snd))).2 ?_
  have hg : ∀ᵐ y ∂maximal (Seed.flow κ 0 0) U m, y.1 n ∈ N22_1Fin.Good := by
    have h1 : ∀ᵐ x ∂(maximal (Seed.flow κ 0 0) U m).map (fun y => (y.1 n, y.2)),
        x.1 ∈ N22_1Fin.Good := hlaw.2.symm ▸ hgood
    exact ae_of_ae_map hlaw.1 h1
  filter_upwards [hg, hFae] with y hy hFy
  have he : F y.2 n = y.1 n := congrFun hFy n
  have hpc : N20_0.planeContinuous (y.1 n) = y.1 n := by
    have : y.1 n ∈ N20_0.planeCont := ⟨⟨hy.1, hy.2.1⟩, hy.2.2⟩
    simp [N20_0.planeContinuous, this]
  have hr : (k y).1 = (y.1 n).exitRay V := by
    change (N22_1Fin.restr V (y.1 n, y.2)).1 = _
    rw [N22_1Fin.restr_eq V (x := (y.1 n, y.2)) hy]
    rfl
  change c (k y).1 = c ((N20_0.planeContinuous (F y.2 n)).exitRay V)
  rw [hr, he, hpc]

/-- **The stopped flow line is local.** One collar window and one reading serve every proper domain
which contains `O`, with any harmonic mean, and every absolute exit law of `V` in the plane. -/
theorem exit_ray_local {κ : ℝ} (hk : flowing κ) {V O : Window} (hV : exitWindow V O)
    (hO : properData O 0) :
    ∃ A : Window, A ≤ O ∧ ∃ G : Fld A → PlaneRay, Measurable G ∧
      (∀ (U : Window) (m : ℂ → ℝ), properData U m → O ≤ U →
        ∀ᵐ x ∂exitJoint (Seed.flow κ 0 0) m V U, x.1 = G (restrictDist A x.2)) ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → PlaneField),
        IsNormalizedWPGFF h P → ∀ S : Measure (PlaneRay × PlaneField),
        N22_1.AbsoluteExitLaw (Seed.flow κ 0 0) V S → S.map Prod.snd = (P.prod volume).map (model 1 h) →
          ∀ᵐ x ∂S, x.1 = G (restrictDist A x.2) := by
  have hp : (Seed.flow κ 0 0).good := N26_1Fin.flow_good κ hk
  have hKne : (closure (points V)).Nonempty := ⟨0, subset_closure hV.1⟩
  obtain ⟨S0⟩ := N22_1.exists_exit_seam_setup (U := O) (O := O) hV.2.2.1 hKne hV.2.2.2 le_rfl
  obtain ⟨Ω, mΩ, P, hP, h, hh⟩ := GFFExist.exists_normalizedWPGFF
  letI := mΩ
  letI := hP
  obtain ⟨Q, hQ, F, hF, hJoin, hRed, hS, hField⟩ :=
    N22_1.exists_absolute_exit_with_source (Seed.flow κ 0 0) hp hV hh.1
  letI := hQ
  let S := (ENNReal.ofReal (Seed.flow κ 0 0).r • (Q.prod (Measure.count : Measure ℤ))).map
    (fun x => ((N22_1.absoluteSampler (Seed.flow κ 0 0) F x).1.exitRay V,
      (N22_1.absoluteSampler (Seed.flow κ 0 0) F x).2))
  have hS' : N22_1.AbsoluteExitLaw (Seed.flow κ 0 0) V S := hS
  have hField' : S.map Prod.snd = (P.prod volume).map (model 1 h) := hField
  obtain ⟨f, hf⟩ := MeasureTheory.exists_measurableEmbedding_real PlaneCode
  have hc : Measurable fun e : PlaneRay => f (encodePlane e) := hf.measurable.comp measurable_encodePlane
  obtain ⟨φ, hφ, hφae⟩ := exit_ray_of_field hk hV hO _ hc
  obtain ⟨J₁, hJ₁, h1S, hS1, hlocal⟩ :=
    N22_1.forward_absolute_exit_joint hh hO hV S0 hS' hField'
  have e1 : J₁ = exitJoint (Seed.flow κ 0 0) 0 V O :=
    N22_1Fin.eq_exitJoint (N22_1Fin.uniqueExit _ hp O 0 hO V hV) hJ₁
  obtain ⟨ψ, hψ, hψae⟩ := hlocal _ φ hc hφ (e1.symm ▸ hφae)
  have hdec : Measurable (Function.extend f id (fun _ => encodePlane ⟨0, 0, 0⟩)) :=
    hf.measurable_extend measurable_id measurable_const
  refine ⟨S0.A, S0.A_U, fun a => decodePlane (Function.extend f id (fun _ => encodePlane ⟨0, 0, 0⟩) (ψ a)),
    measurable_decodePlane.comp (hdec.comp hψ), ?_, ?_⟩
  swap
  · intro Ω' _ P' _ h' hh' S' hSl hSf
    haveI : SigmaFinite S' := hSl.1
    obtain ⟨J₂, hJ₂, -, hS2, -⟩ := N22_1.forward_absolute_exit_joint hh' hO hV S0 hSl hSf
    have e3 : J₂ = J₁ :=
      (N22_1Fin.eq_exitJoint (N22_1Fin.uniqueExit _ hp O 0 hO V hV) hJ₂).trans e1.symm
    have hm : Measurable fun x : PlaneRay × Fld O => (x.1, restrictDist S0.A x.2) :=
      measurable_fst.prodMk ((measurable_restrictDist S0.A).comp measurable_snd)
    have hm' : Measurable fun x : PlaneRay × PlaneField => (x.1, restrictDist S0.A x.2) :=
      measurable_fst.prodMk ((measurable_restrictDist S0.A).comp measurable_snd)
    have hset : MeasurableSet {z : PlaneRay × Fld S0.A | f (encodePlane z.1) = ψ z.2} :=
      measurableSet_eq_fun (hc.comp measurable_fst) (hψ.comp measurable_snd)
    have t1 : ∀ᵐ z ∂J₁.map (fun x => (x.1, restrictDist S0.A x.2)),
        f (encodePlane z.1) = ψ z.2 := (ae_map_iff hm.aemeasurable hset).2 hψae
    rw [e3] at hS2
    have t3 : ∀ᵐ x ∂S', f (encodePlane x.1) = ψ (restrictDist S0.A x.2) :=
      ae_of_ae_map hm'.aemeasurable (hS2.ae_le t1)
    filter_upwards [t3, hSl.2.1] with x hx hxa
    have hxc : x.1 ∈ N20_0.planeCont := N22_1.continuous_stopped_plane hxa.1 hxa.2.1
    change x.1 = decodePlane (Function.extend f id (fun _ => encodePlane ⟨0, 0, 0⟩) (ψ (restrictDist S0.A x.2)))
    rw [← hx, hf.injective.extend_apply]
    exact (decodePlane_encode hxc).symm
  intro U m hU hOU
  have hVU : exitWindow V U := ⟨hV.1, hV.2.1, hV.2.2.1, hV.2.2.2.trans hOU⟩
  obtain ⟨J, hJ, hJS, -, -⟩ :=
    N22_1.forward_absolute_exit_joint hh hU hVU (seamMono S0 hOU) hS' hField'
  have e2 : J = exitJoint (Seed.flow κ 0 0) m V U :=
    N22_1Fin.eq_exitJoint (N22_1Fin.uniqueExit _ hp U m hU V hVU) hJ
  rw [← e2]
  -- the identity of codes, moved from the reference domain to the plane and then to `U`
  have hset : MeasurableSet {z : PlaneRay × Fld S0.A | f (encodePlane z.1) = ψ z.2} :=
    measurableSet_eq_fun (hc.comp measurable_fst) (hψ.comp measurable_snd)
  have hm (W : Window) : Measurable fun x : PlaneRay × Fld W => (x.1, restrictDist S0.A x.2) :=
    measurable_fst.prodMk ((measurable_restrictDist S0.A).comp measurable_snd)
  have t1 : ∀ᵐ z ∂J₁.map (fun x => (x.1, restrictDist S0.A x.2)),
      f (encodePlane z.1) = ψ z.2 := (ae_map_iff (hm O).aemeasurable hset).2 hψae
  have t2 := hJS.ae_le (hS1.ae_le t1)
  have t3 : ∀ᵐ x ∂J, f (encodePlane x.1) = ψ (restrictDist S0.A x.2) :=
    ae_of_ae_map (hm U).aemeasurable t2
  have hcont : ∀ᵐ x ∂J, x.1 ∈ N20_0.planeCont :=
    hJ.2.1.mono fun x hx => N22_1.continuous_stopped_plane hx.1 hx.2.1
  filter_upwards [t3, hcont] with x hx hxc
  change x.1 = decodePlane (Function.extend f id (fun _ => encodePlane ⟨0, 0, 0⟩) (ψ (restrictDist S0.A x.2)))
  rw [← hx, hf.injective.extend_apply]
  exact (decodePlane_encode hxc).symm

end IGBlueprint.Lib.P8f
