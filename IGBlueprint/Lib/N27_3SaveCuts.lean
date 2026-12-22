import IGBlueprint.Lib.N27_3JointDefs
import IGBlueprint.Lib.N25_1Seeds
import IGBlueprint.Lib.N25_1Root
import IGBlueprint.Lib.N25_1RecordMeas
import IGBlueprint.Lib.N25_1Replay
import IGBlueprint.Lib.N22_1AmbientGaussian
import IGBlueprint.Lib.N22_1PlaneAmbientLaw
import IGBlueprint.Lib.N22_1ExitRead
import IGBlueprint.Lib.N21_2ConditionalGaussian
import IGBlueprint.Lib.N27_1Fields
import IGBlueprint.Lib.N4_1CorrH

/-! Step A2 of `indexedJoint` (27.3): a measurable version of each pair of stopped cuts,
and the law of the field given it. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_3

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N20_0 InteractingSLE.GFF LQGMetric

variable {k : ℝ} {Ω : Type} [MeasurableSpace Ω]

/-- The completed read σ-algebra depends only on the class of the observation. -/
private theorem readSigma_congr_ae {H : Type} [MeasurableSpace H] {P : Measure Ω}
    {F G : Ω → H} (h : F =ᵐ[P] G) : readSigma P F = readSigma P G := by
  have key : ∀ {F G : Ω → H}, F =ᵐ[P] G → ∀ A, Known P (observed F) A →
      Known P (observed G) A := by
    intro F G h A ⟨B, hB, hAB⟩
    obtain ⟨T, hT, rfl⟩ := hB
    refine ⟨G ⁻¹' T, ⟨T, hT, rfl⟩, ?_⟩
    filter_upwards [hAB, h] with x hx hx'
    rw [hx, mem_preimage, mem_preimage, hx']
  unfold readSigma
  congr 1
  ext A
  exact ⟨fun hA => ⟨hA.1, key h A hA.2⟩, fun hA => ⟨hA.1, key h.symm A hA.2⟩⟩

/-- The zero boundary field of a subwindow, carried by the fields of a bounded window or
of the plane. -/
private theorem ambient_law {U V : Window} (hU : ZBAdmissible U ∨ U = ⊤)
    (hV : ZBAdmissible V) (hVU : V ≤ U) :
    ∃ ν : Measure (Fld U), IsProbabilityMeasure ν ∧ IsZBGFFExtOn V U id ν ∧
      ∀ φ : Test U, (∫ T, cis (T φ) ∂ν) = charGaussian 0 (greenCov (points V) φ φ) := by
  rcases hU with hU | rfl
  · exact N22_1.exists_ambient_zb_law hU hVU
  · exact N22_1.exists_plane_ambient_zb_law hV

/-- A field with the centred Green law given `R`, translated by a mean on a subwindow,
has the Gaussian free field law there. -/
private theorem law_given {H : Type} [MeasurableSpace H] {P : Measure Ω}
    [IsProbabilityMeasure P] {U : Window} (hU : ZBAdmissible U ∨ U = ⊤)
    {Y : Ω → Fld U} {R : Ω → H} (hY : AEMeasurable Y P) (hR : Measurable R)
    {A : Ω → Window} (hG : GreenGiven P (readSigma P R) Y (fun _ => 0) (points ∘ A)) :
    ∀ᵐ x ∂P, A x ≤ U → Greenian (A x) →
      ∀ (m₀ : Fld U) (m : ℂ → ℝ), Harmonic (points (A x)) m →
        Represents m₀ (points (A x)) m →
        (condDistrib Y R P (R x)).map (fun y => restrictField (A x) (y + m₀)) =
          gffLaw (A x) m := by
  have hC (c : CoordJ) : ∀ᵐ x ∂P,
      (∫ T, cis (T (comb U c)) ∂condDistrib Y R P (R x)) =
        charGaussian 0 (greenCov (points (A x)) (comb U c) (comb U c)) := by
    have h1 := N21_2.condExp_readSigma_condDistrib (P := P) (H := R) (F := Y)
      (f := fun T : Fld U => cis (T (comb U c))) hR hY
      (N21_2.continuous_cis.measurable.comp (measurable_distOn_apply _))
      (fun _ => (norm_cis _).le)
    exact h1.symm.trans (hG.2.2 (comb U c))
  filter_upwards [ae_all_iff.2 hC] with x hx hAU hAg m₀ m hm hm₀
  have hV : ZBAdmissible (A x) := hAg.2
  obtain ⟨ν, hν, hZ, hchar⟩ := ambient_law hU hV hAU
  haveI := hν
  have hlaw : condDistrib Y R P (R x) = ν := by
    apply N22_1.fld_measure_eq_of_comb_char
    intro c
    rw [hx c, hchar]
  have hmloc : LocallyIntegrableOn m (points (A x)) :=
    (N25_2.continuousOn_of_harmonic hm).locallyIntegrableOn (A x).isOpen.measurableSet
  have hrm : restrictField (A x) m₀ = regular (A x) m := by
    rw [N25_2.restrictField_eq hAU]
    refine N25_2.fld_ext fun φ => ?_
    rw [restrictDist_apply, N25_2.regular_apply hmloc]
    rw [hm₀ (testIncl (A x) U φ) (by rw [coe_testIncl hAU]; exact φ.tsupport_subset),
      coe_testIncl hAU]
  have hfun : (fun y : Fld U => restrictField (A x) (y + m₀)) =
      fun y => restrictDist (A x) y + regular (A x) m := by
    funext y
    rw [N4_1.restrictField_add hAU, N25_2.restrictField_eq hAU y, hrm]
  rw [hlaw, hfun]
  have hmeas : Measurable fun y : Fld U => restrictDist (A x) y + regular (A x) m :=
    (N25_2.measurable_add_fld _).comp (measurable_restrictDist _)
  refine N27_1.map_eq_gffLaw_of hV hmloc ⟨hν, hmeas, ?_⟩
  have h0 := hZ.isZeroBoundaryGFF_restrictDist hAU
  have he : (fun (φ : Test (A x)) (y : Fld U) =>
      (restrictDist (A x) y + regular (A x) m) φ - ∫ z, m z * φ z) =
      fun φ y => restrictDist (A x) (id y) φ := by
    funext φ y
    rw [ContinuousLinearMap.add_apply, N25_2.regular_apply hmloc]
    simp
  rw [he]
  exact h0.process

/-- Whether the exit of `V` happens by time `t` is read from the path stopped at `t`. -/
private theorem exit_le_iff {e f : PlaneRay} {V : Window} {t : ℝ} (hs : e.stoppedAt V)
    (hf : f.η = fun s => e.η (min t s)) :
    e.exitTime V ≤ t ↔ f.η (f.exitTime V) ∉ points V := by
  set T := e.exitTime V with hT
  constructor
  · intro hTt
    have hfT : f.η T ∉ points V := by
      rw [hf]
      simpa only [min_eq_right hTt] using hs.1
    have hex : f.exitTime V = T := by
      refine IsLeast.csInf_eq ⟨hfT, fun s hsm => le_of_not_gt fun hlt => hsm ?_⟩
      rw [hf]
      simpa only [min_eq_right (hlt.le.trans hTt)] using hs.2.1 s hlt
    rwa [hex]
  · intro h
    by_contra hTt
    refine h ?_
    rw [hf]
    exact hs.2.1 _ ((min_le_left _ _).trans_lt (not_le.1 hTt))

/-- The paths that have left `V` when they end. -/
private def Exited (V : Window) : Set PlaneRay :=
  {e | (planeContinuous e).η ((planeContinuous e).exitTime V) ∉ points V}

private theorem measurableSet_exited (V : Window) : MeasurableSet (Exited V) := by
  have h1 : Measurable (fun e : PlaneRay =>
      (planeContinuous e).η ((planeContinuous e).exitTime V)) :=
    (measurable_planeEval measurable_planeContinuous planeContinuous_cont
      (N22_1.measurable_exitTime_version V)).2.2
  exact (V.isOpen.measurableSet.preimage h1).compl

private theorem measurable_cuts (U : Window) (z : Fin 2 → ℂ) (c : CutCode) :
    Measurable (fun g : Fin 2 → Ray => fun i : Fin 2 =>
      (⟨i, .cut (min ((c i).1 : ℝ)
        ((planeContinuous (g i (c i).2)).exitTime
          (exhauster (around U (z i)) (c i).2))), true⟩ : Request 2)) := by
  refine measurable_pi_iff.2 fun i => ?_
  have ht : Measurable (fun g : Fin 2 → Ray => min ((c i).1 : ℝ)
      ((planeContinuous (g i (c i).2)).exitTime (exhauster (around U (z i)) (c i).2))) :=
    measurable_const.min ((N22_1.measurable_exitTime_version _).comp
      ((measurable_pi_apply _).comp (measurable_pi_apply i)))
  have hcut : Measurable (fun s : ℝ => RayCut.cut s) :=
    measurable_comap_iff.2
    (N25_1.measurable_option_some.comp N25_1.measurable_option_some)
  exact measurable_comap_iff.2
    (measurable_const.prodMk ((hcut.comp ht).prodMk measurable_const))

theorem saveCuts (d : Background) (P : Measure Ω) [IsProbabilityMeasure P]
    (z : Fin 2 → ℂ) (θ : Fin 2 → ℝ) (h : Ω → Fld d.U) (γ : Ω → Fin 2 → Ray)
    (ho : OrdinaryFamily d k P z θ h γ) :
    ∃ (R : CutCode → Ω → Store d.U) (M : CutCode → Ω → Fld d.U),
      ∀ c, Saved d P z h γ c (R c) (M c) := by
  have h22 := N25_1.n22_1_hyp
  obtain ⟨hcont, hcons, -⟩ := N25_1.ordinaryFamily_ray_regularity ho h22
  have hfits := ho.2.1
  have hlaw := ho.2.2.2.1
  have hSam := ho.2.2.2.2.1
  have hγ : AEMeasurable γ P := aemeasurable_pi_iff.2 fun i => (hSam i).2.1
  have hcont' : ∀ᵐ x ∂P, ∀ i m, γ x i m ∈ planeCont :=
    hcont.mono fun x hx i m => (hx i m).1
  suffices H : ∀ c : CutCode, ∃ (R : Ω → Store d.U) (M : Ω → Fld d.U),
      Saved d P z h γ c R M by
    choose R M hRM using H
    exact ⟨R, M, hRM⟩
  intro c
  set s : Ω → Schedule 2 2 := fun x => cuts d.U z c (γ x) with hsdef
  have hs : AEMeasurable s P := by
    refine ((measurable_cuts d.U z c).comp_aemeasurable hγ).congr ?_
    filter_upwards [hcont'] with x hx
    funext i
    simp only [Function.comp_apply, hsdef, cuts, Ray.endTime, planeContinuous,
      if_pos (hx i (c i).2)]
  -- every record of requests taken from the cuts is measurable
  have hrec : ∀ {l : ℕ} (s' : Ω → Schedule 2 l), AEMeasurable s' P →
      AEMeasurable (fun x => Request.report d.U z (γ x) (List.ofFn (s' x)) .all) P :=
    fun s' hs' => N25_1.aemeasurable_schedule_record hγ hs' hcont' .all
  have had : Schedule.adapted d.U z P γ s .all := by
    refine ⟨hs, fun j => ?_⟩
    have hsj : ∀ i : Fin 2, AEMeasurable (fun x => s x i) P := fun i =>
      (measurable_pi_apply i).comp_aemeasurable hs
    have htake : AEMeasurable
        (fun x => Request.report d.U z (γ x) ((List.ofFn (s x)).take j.val) .all) P := by
      have hl : ∀ x, (List.ofFn (s x)).take j.val =
          List.ofFn (fun i : Fin j.val => s x (Fin.castLE j.isLt.le i)) := by
        intro x
        fin_cases j <;> simp [List.ofFn_succ]
      simp only [hl]
      exact hrec _ (AEMeasurable.of_eval fun i => hsj _)
    have hsnoc : ∀ (r : Ω → Request 2), AEMeasurable r P → AEMeasurable
        (fun x => Request.report d.U z (γ x)
          ((List.ofFn (s x)).take j.val ++ [r x]) .all) P := by
      intro r hr
      have hl : ∀ x, (List.ofFn (s x)).take j.val ++ [r x] =
          List.ofFn (Fin.snoc (α := fun _ => Request 2)
            (fun i : Fin j.val => s x (Fin.castLE j.isLt.le i)) (r x)) := by
        intro x
        fin_cases j <;> simp [List.ofFn_succ, Fin.snoc]
      simp only [hl]
      refine hrec _ (AEMeasurable.of_eval fun i => ?_)
      induction i using Fin.lastCases with
      | last => simpa only [Fin.snoc_last] using hr
      | cast i => simpa only [Fin.snoc_castSucc] using hsj _
    have hlab : ∀ x, (s x j).label = j := fun x => rfl
    have hatc : ∀ x, (s x j).atCut = .cut (min ((c j).1 : ℝ)
        (Ray.endTime (around d.U (z j)) (γ x j) (c j).2)) := fun x => rfl
    have hmark : ∀ x, (s x j).showMark = true := fun x => rfl
    dsimp only
    simp only [hlab, hatc, hmark]
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact ae_of_all _ fun x => ⟨(c j).2, min_le_right _ _⟩
    · refine ⟨htake, fun _ => (j, false), measurable_const, ae_of_all _ fun x => ?_⟩
      simp
    · refine ⟨hsnoc (fun x => ⟨j, (s x j).atCut, true⟩) ?_, fun _ => true,
        measurable_const, ae_of_all _ fun _ => rfl⟩
      have : (fun x => (⟨j, (s x j).atCut, true⟩ : Request 2)) = fun x => s x j := rfl
      rw [this]
      exact hsj j
    · intro t
      change Known P _ {x | min ((c j).1 : ℝ)
        (Ray.endTime (around d.U (z j)) (γ x j) (c j).2) ≤ t}
      by_cases hq : ((c j).1 : ℝ) ≤ t
      · refine ⟨univ, MeasurableSet.univ, ae_of_all _ fun x => ?_⟩
        exact iff_of_true (show min _ _ ≤ t from (min_le_left _ _).trans hq) trivial
      set W : Window := exhauster (around d.U (z j)) (c j).2 with hW
      let pick : Reports 2 → Ray := fun l => (l[j.val]?.getD default).2.2.2
      let E : Set (Reports 2) := {l | pick l (c j).2 ∈ Exited W}
      have hE : MeasurableSet E := by
        have hpick : Measurable pick :=
          (measurable_snd.comp (measurable_snd.comp measurable_snd)).comp
            ((N25_1.measurable_option_getD (default : Fin 2 × RayCut × Bool × Ray)).comp
              (N25_1.measurable_list_getElem? j.val))
        exact (measurableSet_exited W).preimage ((measurable_pi_apply _).comp hpick)
      refine ⟨_, ⟨E, hE, rfl⟩, ?_⟩
      filter_upwards [hcons, hcont'] with x hx hxc
      set L := (List.ofFn (s x)).take j.val ++ [(⟨j, .cut t, true⟩ : Request 2)] with hL
      have hLj : L[j.val]? = some ⟨j, .cut t, true⟩ := by
        rw [hL, List.getElem?_append_right (by simp)]
        simp [Nat.min_eq_left j.isLt.le]
      set ref := Request.origin d.U z (γ x) L with href
      set v : Ray := Ray.addIndex ((RayCut.cut t).sample (γ x j)) (-ref) with hv
      have hpick : pick (Request.report d.U z (γ x) L .all) = v := by
        simp only [pick, Request.report, List.getElem?_map, hLj, Option.map_some,
          Option.getD_some, Request.shows, reduceCtorEq, ↓reduceIte, ← href, hv]
      have hst : (γ x j (c j).2).stoppedAt W := (hx j (c j).2).1
      have hvc : v (c j).2 ∈ planeCont := by
        have hc0 := hxc j (c j).2
        have hm : Continuous fun s : ℝ => min s t := continuous_id.min continuous_const
        have hm' : Continuous fun s : ℝ => min t s := continuous_const.min continuous_id
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · exact (hc0.1.1.comp hm').add continuous_const
        · exact hc0.1.2.comp hm'
        · exact hc0.2.comp hm'
      have hveta : (v (c j).2).η = fun s => (γ x j (c j).2).η (min t s) := rfl
      have key := exit_le_iff hst hveta
      have hmin : min ((c j).1 : ℝ) (Ray.endTime (around d.U (z j)) (γ x j) (c j).2) ≤ t ↔
          (γ x j (c j).2).exitTime W ≤ t := by
        rw [min_le_iff]
        exact or_iff_right hq
      show min _ _ ≤ t ↔ pick (Request.report d.U z (γ x) L .all) (c j).2 ∈ Exited W
      rw [hmin, key, hpick]
      simp only [Exited, mem_setOf_eq, planeContinuous, if_pos hvc]
  have hSK := IGBlueprint.n25_1 d k P 2 2 z θ h γ s ho had .all
  obtain ⟨hZm, -, ⟨M, hM⟩, -, -⟩ := hSK
  have hpos : {x | Schedule.positive (s x)} = univ := by
    refine eq_univ_of_forall fun x => ⟨0, ?_⟩
    simp [hsdef, cuts]
  have hM2 := hM.2
  rw [hpos, Measure.restrict_univ] at hM2
  obtain ⟨-, hMm, hpin, -, hGG⟩ := hM2
  have hpair := hZm.prodMk hpin.1
  set R : Ω → Store d.U := hpair.mk _ with hRdef
  have hRm : Measurable R := hpair.measurable_mk
  have hRae := hpair.ae_eq_mk
  have hsig := readSigma_congr_ae hRae
  have hM3 : SplitMean d P (readSigma P R) h
      (fun x => Schedule.outside d.U z (γ x) (s x)) M := by
    rw [← hsig]
    exact hM.2 |> fun h' => by rwa [hpos, Measure.restrict_univ] at h'
  have hY : AEMeasurable (fun x => h x - M x) P :=
    (show Measurable (fun p : Fld d.U × Fld d.U => p.1 - p.2) from
      N25_2.measurable_fld_iff.2 fun φ => by
        simp only [ContinuousLinearMap.sub_apply]
        exact ((N25_2.measurable_eval φ).comp measurable_fst).sub
          ((N25_2.measurable_eval φ).comp measurable_snd)).comp_aemeasurable
      (hlaw.1.prodMk hMm)
  refine ⟨R, M, hRm, hRae.symm, hM3, hY, ?_⟩
  have hU : ZBAdmissible d.U ∨ d.U = ⊤ := by
    rcases hfits.1 with h1 | h1
    · exact Or.inl h1.1.2
    · exact Or.inr h1.1
  exact law_given hU hY hRm hM3.2.2.2.2

end IGBlueprint.Lib.N27_3
