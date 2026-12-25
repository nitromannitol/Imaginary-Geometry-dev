import IGBlueprint.Lib.P8fLastStep
import IGBlueprint.Lib.P8fHarmonic
import IGBlueprint.Lib.PrintedP7Proper
import IGBlueprint.Lib.N26_3_ReadAbsolute
import IGBlueprint.Lib.N26_3_ReadIndex
import IGBlueprint.Lib.N28_4FinTrace
import IGBlueprint.Lib.N30_5FinRan
import IGBlueprint.Lib.N26_3FinThick
import IGBlueprint.Lib.N27_5SeedFields
import IGBlueprint.Lib.N25_2Pin

/-!
# Given the second line, the first line is a flow line of the field on its side

Simply connected proper domain. The whole second line is read back from the record of the survey which asks for
it, the survey theorem gives the field given that record as a zero boundary field plus a harmonic function off
the line, and the first line, read in windows exhausting its side, is read from that field near the window.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open InteractingSLE.GFF

namespace IGBlueprint.Lib.P8f

open IGBlueprint IGBlueprint.Lib IGBlueprint.PrintedIV

theorem thick_of_simply {U : Window} (hu : U ≠ ⊤) (hsc : IsSimplyConnected (points U)) {z : ℂ}
    (hz : z ∈ points U) : thickBoundary U := by
  have hW : points U ≠ univ := fun h => hu (TopologicalSpace.Opens.ext h)
  have : SimplyConnectedSpace (points U) := hsc
  have hpc : IsPathConnected (points U) := isPathConnected_iff_pathConnectedSpace.2 inferInstance
  obtain ⟨φ, ⟨h1, h2⟩, -⟩ := InteractingSLE.exists_isConformalBijection_ball_onto U.isOpen
    hpc.isConnected hsc hW hz
  have hc := N26_3Fin.compl_preconnected (S := points U) ⟨φ, h1, h2⟩
  obtain ⟨w, hw⟩ : ∃ w, w ∉ points U := by
    by_contra hno
    push Not at hno
    exact hu (TopologicalSpace.Opens.ext (eq_univ_of_forall hno))
  rintro _ ⟨x, hx, rfl⟩
  have e := hc.subset_connectedComponentIn hx Subset.rfl
  exact ⟨pt w, e fun ⟨v, hv, he⟩ => hw (OnePoint.coe_injective he ▸ hv), pole,
    e fun ⟨_, _, he⟩ => OnePoint.coe_ne_infty _ he, OnePoint.coe_ne_infty _⟩

theorem divergent_ray {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {b : Background} {κ θ : ℝ} {z : ℂ}
    {h : Ω → Fld b.U} {γ : Ω → Ray} (hk : flowing κ) (hf : b.fits (.flow κ 0 0)) (hu : b.U ≠ ⊤)
    (hth : thickBoundary b.U) (hs : RaySample b (.flow κ 0 0) P z θ h γ) :
    ∀ᵐ x ∂P, divergent b.U (Ray.geometry b.U z (γ x)) := by
  obtain ⟨hE, hae⟩ := PrintedP7Proper.ray_facts hk hf hu hs
  have hP : thickInPlane b.U := fun v hv =>
    hth _ ⟨pt v, by rintro ⟨w, hw, e⟩; exact hv (OnePoint.coe_injective e ▸ hw), rfl⟩
  filter_upwards [hae] with x hx
  obtain ⟨-, hg, hc⟩ := hx
  obtain ⟨h1, h2, h3⟩ := PrintedP7Proper.trace_facts hu hE hc hg
  exact capacity_of_no_punctures hP (Or.inl fun A hA _ => hth A hA) hs.1 h1 h2 h3

/-- A ray which leaves every compact set, about its own point. -/
theorem escapes_of_zero {U : Window} {z : ℂ} {γ : Ray} (h : Ray.escapes (around U z) 0 γ) :
    Ray.escapes U z γ := by
  intro L hL hLc
  obtain ⟨i, hi⟩ := h ((fun w => w - z) '' L) (by
      rintro _ ⟨w, hw, rfl⟩
      exact N25_1Fin.mem_around.2 (by simpa using hL hw))
    (hLc.image (by fun_prop))
  refine ⟨i, fun t ht hlt hmem => hi t (by rwa [N27_5.around_zero]) (by rwa [N27_5.around_zero])
    ⟨_, hmem, ?_⟩⟩
  show Ray.atPoint U z γ t - z = Ray.atPoint (around U z) 0 γ t
  unfold Ray.atPoint
  rw [N27_5.around_zero, add_sub_cancel_right, add_zero]

theorem readSigma_congr {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure Ω} {F : Ω → X} {G : Ω → Y} (f : Y → X) (hf : Measurable f) (g : X → Y)
    (hg : Measurable g) (h1 : ∀ᵐ x ∂P, f (G x) = F x) (h2 : ∀ᵐ x ∂P, g (F x) = G x) :
    readSigma P F = readSigma P G := by
  unfold readSigma
  congr 1
  ext A
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨B, ⟨C, hC, rfl⟩, hA⟩
    refine ⟨G ⁻¹' (f ⁻¹' C), ⟨f ⁻¹' C, hf hC, rfl⟩, ?_⟩
    filter_upwards [hA, h1] with x hx e
    rw [hx]; show F x ∈ C ↔ f (G x) ∈ C; rw [e]
  · rintro ⟨B, ⟨C, hC, rfl⟩, hA⟩
    refine ⟨F ⁻¹' (g ⁻¹' C), ⟨g ⁻¹' C, hg hC, rfl⟩, ?_⟩
    filter_upwards [hA, h2] with x hx e
    rw [hx]; show G x ∈ C ↔ g (F x) ∈ C; rw [e]

theorem independent_one {Ω Y X : Type} [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace X]
    {P : Measure Ω} {h : Ω → Y} {γ : Ω → Fin 2 → X} (H : IndependentOver P h γ) :
    IndependentOver P h (fun x (_ : Fin 1) => γ x 1) := by
  obtain ⟨K, ⟨hF, hG, hK, hprob, hrect⟩, -⟩ := H
  let q : (Fin 2 → X) → (Fin 1 → X) := fun z _ => z 1
  have hq : Measurable q := Measurable.of_eval fun _ => measurable_pi_apply 1
  have hm : ∀ᵐ y ∂P.map h, IsProbabilityMeasure ((K y).map q) :=
    hprob.mono fun y hy => (Measure.isProbabilityMeasure_map_iff hq.aemeasurable).2 hy
  have hK' : AEMeasurable (fun y => (K y).map q) (P.map h) :=
    (Measure.measurable_map q hq).comp_aemeasurable hK
  refine ⟨fun y => (K y).map q, ⟨hF, hq.comp_aemeasurable hG, hK', hm, fun A B hA hB => ?_⟩,
    hm.mono fun y hy => ?_⟩
  · refine (hrect A _ hA (hq hB)).trans (lintegral_congr fun ω => ?_)
    rw [Measure.map_apply hq hB]
  · have := hy
    exact iIndepFun.of_subsingleton

/-- **Given the second line, the first line up to its exit of its side is a flow line there.** -/
theorem secondLineDomain : SecondLineDomainStmt := by
  intro b κ θ₁ θ₂ z₁ z₂ hκ0 hκ4 hf hu hsc hz₁ hz₂ hne
  have hk : flowing κ := ⟨hκ0, hκ4⟩
  obtain ⟨c, k, hkm, hW⟩ := exists_side_exhaustion b.U z₁
  refine ⟨fun y n => c (k y n), hW, ?_⟩
  intro Ω _ P h γ hfam
  intro e R
  have : IsProbabilityMeasure P := hfam.2.1
  have hlaw := hfam.2.2.1
  have hs0 : RaySample b (.flow κ 0 0) P z₁ θ₁ h (fun x => γ x 0) := by
    simpa using hfam.2.2.2.1 0
  have hs1 : RaySample b (.flow κ 0 0) P z₂ θ₂ h (fun x => γ x 1) := by
    simpa using hfam.2.2.2.1 1
  have hGr : Greenian b.U := by
    rcases hf.1 with h | h
    · exact h.1
    · exact absurd h.1 hu
  have hm : Harmonic (points b.U) b.m := by
    rcases hf.1 with h | h
    · exact h.2.2.1
    · exact absurd h.1 hu
  have hthick : thickBoundary b.U := thick_of_simply hu hsc hz₁
  have hdiv := divergent_ray hk hf hu hthick hs1
  set V := around b.U z₂ with hV
  -- the second line is read from its windows
  have habs := fun n => N26_3.read_absolute hk hf hu hs1 hdiv n
  have he : AEMeasurable e P := (habs 0).1
  choose fa hfa hfae using fun n => (habs n).2
  obtain ⟨-, go, hgo, hge⟩ := N26_3.read_index hk hf hu hs1 hdiv
  obtain ⟨-, hray⟩ := PrintedP7Proper.ray_facts hk hf hu hs1
  -- the survey which asks for the whole second line
  let d : Survey 1 := ⟨b, Seed.flow κ 0 0, fun _ => z₂, fun _ => θ₂⟩
  let r : SurveyRun d 1 Ω := ⟨h, fun x _ => γ x 1, fun _ _ => ⟨0, .full, true⟩⟩
  have hsamp : d.samples P h (fun x _ => γ x 1) :=
    ⟨N26_1.flow_seed_good hk, hk.2, Or.inl rfl, hf, inferInstance, hlaw, fun _ => hs1,
      independent_one hfam.2.2.2.2⟩
  have hgeo : r.geometric P := by
    refine ⟨aemeasurable_const, fun j => ?_⟩
    fin_cases j
    have hrec : AEMeasurable (N30_3Fin.snocRun (N30_4FinCur.run0 (d := d) h (fun x _ => γ x 1))
        (fun _ => (0 : Fin 1)) fun _ => .full).Z P := by
      refine N30_4FinJoi.aem_rec (r := N30_4FinCur.run0 (d := d) h (fun x _ => γ x 1)) hsamp ?_
        aemeasurable_const aemeasurable_const
      exact aemeasurable_const' (ae_of_all _ fun _ => ae_of_all _ fun _ => rfl)
    refine ⟨ae_of_all _ fun _ => trivial,
      ⟨aemeasurable_const, fun _ => (0, false), measurable_const, ae_of_all _ fun x => ?_⟩,
      ⟨hrec, fun _ => true, measurable_const, ae_of_all _ fun x => rfl⟩,
      fun t => N37_2Fin.known_live_geo hsamp 0 t⟩
    show ((0 : Fin 1), false) = (0, decide (RayCut.full = .seed))
    simp
  have hleg : r.legal P := ⟨hsamp, Or.inl hgeo⟩
  have hall : r.allLabels P := ae_of_all _ fun _ i => ⟨0, Subsingleton.elim _ _, rfl⟩
  have hpos : r.positive = univ := eq_univ_of_forall fun x => ⟨0, fun h => RayCut.noConfusion h⟩
  obtain ⟨-, Mr, hmark, -, hrecM, hG0, -⟩ :=
    IGBlueprint.PrintedIV.complete_lines_paths_thick P r hleg hthick rfl hgeo hall
  have hharm := hmark.2.2.2.2.2.1
  rw [hpos, Measure.restrict_univ] at hrecM hG0 hharm
  have hfield : r.field = h := by
    funext x
    have h0 : r.origin x = 0 := by
      show Request.origin b.U _ _ _ = 0
      unfold Request.origin
      rw [if_neg hu]
    show shift (h x) (-(r.origin x : ℝ) * d.p.r) = h x
    rw [h0, Int.cast_zero, neg_zero, zero_mul]
    exact N25_2Pin.shift_zero _
  have hcomp : ∀ x, points (r.complement x) = lineCompl b.U (e x) := by
    intro x
    have e2 : (⋃ i, (r.s x i).seen b.U (fun _ => z₂) (r.γ x)) = ⋃ i, (e x i).finiteTrace := by
      show (⋃ _ : Fin 1, Ray.rangeAt b.U z₂ (γ x 1)) = _
      rw [iUnion_const]; rfl
    have e1 : points b.U \ Schedule.union b.U (fun _ => z₂) (r.γ x) (r.s x) = lineCompl b.U (e x) := by
      ext w
      simp only [Schedule.union, e2]
      show (w ∈ points b.U ∧ ¬ (w ∈ points b.U ∧ w ∈ closure (⋃ i, (e x i).finiteTrace))) ↔
        (w ∈ points b.U ∧ w ∉ closure (⋃ i, (e x i).finiteTrace))
      tauto
    show points (win (points b.U \ Schedule.union b.U (fun _ => z₂) (r.γ x) (r.s x))) = _
    rw [e1]
    exact points_win_open (isOpen_lineCompl _ _)
  -- the record and the line determine each other
  have hZ : ∀ x, r.Z x = List.ofFn (fun _ : Fin 1 => ((0 : Fin 1), RayCut.full, false,
      Ray.addIndex (γ x 1) (-(Ray.indices V (γ x 1) 0)))) := by
    intro x
    have hseed : (RayCut.full ≠ RayCut.seed) := fun h => RayCut.noConfusion h
    simp [SurveyRun.Z, SurveyRun.record, Schedule.record, Request.report, List.ofFn_succ, Request.shows,
      Request.index, RayCut.sample, RayCut.index, RayCut.baseTime, Ray.indices, hseed, r, d, hV]
  let F : OpenPath → Ray := fun y n => (fa n y).2
  let o : OpenPath → ℤ := fun y => go y 0
  have hF : Measurable F := Measurable.of_eval fun n => (hfa n).snd
  have ho : Measurable o := (measurable_pi_apply 0).comp hgo
  let t : OpenPath → Fin 1 × RayCut × Bool × Ray := fun y =>
    (0, .full, false, Ray.addIndex (fun m => N20_0.planeContinuous (F y m)) (-(o y)))
  let Z₁ : OpenPath → Reports 1 := fun y => List.ofFn (fun _ : Fin 1 => t y)
  have hZ₁ : Measurable Z₁ :=
    N25_1.measurable_list_ofFn (f := fun _ y => t y) fun _ =>
      measurable_const.prodMk (measurable_const.prodMk (measurable_const.prodMk
        (N25_1.measurable_ray_addIndex_cont hF ho.neg)))
  let proj : Reports 1 → Ray := fun L => (N30_2Rec.entry L 0).2.2.2
  have hproj : Measurable proj :=
    measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (N30_2Rec.measurable_entry 0)))
  let G' : Ray → OpenPath := fun w i => (rdV (exhauster V i) z₂ (w i)).1
  have hG' : Measurable G' := Measurable.of_eval fun i =>
    ((measurable_rdV (exhauster V i) z₂).comp (measurable_pi_apply i)).fst
  have hae : ∀ᵐ x ∂P, r.Z x = Z₁ (e x) ∧ G' (proj (r.Z x)) = e x := by
    have h1 : ∀ᵐ x ∂P, ∀ n, fa n (e x)
        = (Ray.endTime V (γ x 1) n, (γ x 1 n).absolute (Ray.endTime V (γ x 1) n)) :=
      ae_all_iff.2 hfae
    filter_upwards [h1, hge, hray] with x h1 h2 h3
    have hF' : F (e x) = γ x 1 := by
      funext n
      show (fa n (e x)).2 = γ x 1 n
      rw [h1 n]
      exact ((h3.2.1 n).1).2.2
    have ho' : o (e x) = Ray.indices V (γ x 1) 0 := congrFun h2 0
    have hpc : (fun m => N20_0.planeContinuous (F (e x) m)) = γ x 1 := by
      rw [hF']; funext m; exact if_pos (h3.1 m)
    have hZ1 : r.Z x = Z₁ (e x) := by
      rw [hZ x]
      show _ = List.ofFn fun _ : Fin 1 => ((0 : Fin 1), RayCut.full, false,
        Ray.addIndex (fun m => N20_0.planeContinuous (F (e x) m)) (-(o (e x))))
      rw [hpc, ho']
    refine ⟨hZ1, ?_⟩
    have hreg : ∀ i, Ray.addIndex (γ x 1) (-(o (e x))) i ∈ N22_1.PrefixRegular := by
      intro i
      have h := N22_1.prefixRegular_of_cont (h3.1 i) (h3.2.1 i).2.1
      exact ⟨⟨⟨h.1.1.1.add continuous_const, h.1.1.2⟩, h.1.2⟩, h.2⟩
    have hp : proj (Z₁ (e x))
        = Ray.addIndex (fun m => N20_0.planeContinuous (F (e x) m)) (-(o (e x))) := by
      simp [proj, Z₁, t, N30_2Rec.entry, List.ofFn_succ]
    rw [hZ1, hp, hpc]
    funext i
    show (rdV (exhauster V i) z₂ (Ray.addIndex (γ x 1) (-(o (e x))) i)).1 = e x i
    rw [rdV_eq _ _ (hreg i)]
    rfl
  have hσ : readSigma P r.Z = readSigma P e :=
    readSigma_congr Z₁ hZ₁ (fun L => G' (proj L)) (hG'.comp hproj) (hae.mono fun x hx => hx.1.symm)
      (hae.mono fun x hx => hx.2)
  obtain ⟨-, fM, hfM, hfMe⟩ := hrecM
  let M : OpenPath → Fld b.U := fun y => fM (Z₁ y)
  have hM : Measurable M := hfM.comp hZ₁
  have hMe : ∀ᵐ x ∂P, Mr x = M (e x) := by
    filter_upwards [hfMe, hae] with x h1 h2
    show Mr x = fM (Z₁ (e x))
    rw [← h2.1]; exact h1.symm
  have hG : GreenGiven P (readSigma P e) h (fun x => M (e x)) (fun x => lineCompl b.U (e x)) := by
    obtain ⟨g1, g2, g3⟩ := hG0
    rw [hσ] at g2 g3
    rw [hfield] at g3
    refine ⟨g1.congr hMe, fun B hB => ?_, fun φ => ?_⟩
    · obtain ⟨C, hC, hCe⟩ := g2 B hB
      refine ⟨C, hC, ?_⟩
      filter_upwards [hCe, hMe] with x h4 h5
      rw [← h4]
      show M (e x) ∈ B ↔ Mr x ∈ B
      rw [h5]
    · refine (g3 φ).trans ?_
      filter_upwards [hMe] with x h5
      rw [h5, hcomp x]
  have hH : ∀ᵐ y ∂P.map e, HarmonicDist (M y) (lineCompl b.U y) := by
    refine (ae_map_iff he (measurableSet_harmonic_lineCompl b.U hM)).2 ?_
    filter_upwards [hharm, hMe] with x h1 h2
    rw [← h2, ← hcomp x]; exact h1
  have hA : ∀ᵐ y ∂P.map e, ∀ A : Window, points A = lineCompl b.U y → LQGMetric.ZBAdmissible A := by
    refine ae_of_all _ fun y A hA => ?_
    refine InteractingSLE.GFF.zbAdmissible_mono (show A ≤ b.U from fun w hw => ?_) hGr.2
    have hw' : w ∈ lineCompl b.U y := hA ▸ hw
    exact hw'.1
  -- the second line does not come near the first starting point
  have hside : ∀ᵐ x ∂P, z₁ ∈ points (otherSide b.U z₁ (e x)) := by
    have hav : ∀ᵐ x ∂P, z₁ ∉ Ray.rangeAt b.U z₂ (γ x 1) := by
      have h := (N28_4Fin.traceDimension b (Seed.flow κ 0 0) (N26_1.flow_seed_good hk) hk.2 P
        ![z₁, z₂] ![θ₁, θ₂] h γ hfam).2 1 z₁ hz₁ (by simpa using hne)
      simpa using h
    obtain ⟨-, hrg⟩ := N30_2FinG.ae_rays hsamp
    have hesc : ∀ᵐ x ∂P, Ray.escapes b.U z₂ (γ x 1) := by
      obtain ⟨hprop, -⟩ := N26_3.proper_sample hk hf hu hs1
      have hl : HasLawOn P (fun x => (γ x 1, moveField V z₂ (θ₂ * (Seed.flow κ 0 0).σ) (h x)))
          (maximal (Seed.flow κ 0 0) V (fun w => b.m (w + z₂) + θ₂ * (Seed.flow κ 0 0).σ)) := by
        have h := hs1.2.2
        simp only [if_neg hu] at h
        exact h
      have hn := N37_1Fin.n37_1 (Seed.flow κ 0 0) V _ hk (N26_1.flow_seed_good hk) hprop
      rw [← hl.2] at hn
      exact (ae_of_ae_map hl.1 hn).mono fun x hx => escapes_of_zero hx
    filter_upwards [hav, hrg, hesc] with x h1 h2 h3
    have hcl := N30_5Fin.range_closed (U := b.U) (z := z₂) (g := γ x 1)
      (fun L hL hLc => N30_5Fin.range_local (h2 0) h3 hL hLc)
    rw [points_otherSide]
    refine mem_connectedComponentIn ⟨hz₁, fun hz => h1 (hcl ⟨hz₁, ?_⟩)⟩
    exact hz
  -- the first line is read near its windows
  have hread : ∀ (W O : Window) (hW : exitWindow W O) (hO : properData O 0),
      ∀ᵐ x ∂P, O ≤ around (otherSide b.U z₁ (e x)) z₁ →
        Ray.stop (around b.U z₁) W (γ x 0) =
          locG hk hW hO (restrictDist (locA hk hW hO)
            (moveField (around b.U z₁) z₁ (θ₁ * (Seed.flow κ 0 0).σ) (h x))) := by
    intro W O hW' hO
    by_cases hOU : O ≤ around b.U z₁
    · have hWU : exitWindow W (around b.U z₁) :=
        ⟨hW'.1, hW'.2.1, hW'.2.2.1, hW'.2.2.2.trans hOU⟩
      have t1 := ae_reading_side (S := b.U) (m := b.m) hk (θ₁ * (Seed.flow κ 0 0).σ) hGr hu hf.2.1 hm
        hz₁ ⟨hW', hO⟩ hOU hWU
      have hl : HasLawOn P (fun x => (γ x 0,
            moveField (around b.U z₁) z₁ (θ₁ * (Seed.flow κ 0 0).σ) (h x)))
          (maximal (Seed.flow κ 0 0) (around b.U z₁)
            (fun w => b.m (w + z₁) + θ₁ * (Seed.flow κ 0 0).σ)) := by
        have h := hs0.2.2
        simp only [if_neg hu] at h
        exact h
      rw [← hl.2] at t1
      filter_upwards [ae_of_ae_map hl.1 t1] with x hx _
      rw [hx.1]
      exact dif_pos ⟨hW', hO⟩
    · refine ae_of_all _ fun x h' => absurd (h'.trans (around_mono z₁ ?_)) hOU
      show points (otherSide b.U z₁ (e x)) ⊆ points b.U
      rw [points_otherSide]
      exact (connectedComponentIn_subset _ _).trans sdiff_subset
  exact ⟨he, last_step hk b.U z₁ hz₁ θ₁ c k hkm hW P e he h hlaw.1 (fun x => γ x 0) M hM hside hA hH
    hG hread⟩

end IGBlueprint.Lib.P8f

