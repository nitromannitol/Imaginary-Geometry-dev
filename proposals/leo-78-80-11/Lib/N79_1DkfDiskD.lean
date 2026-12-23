import IGBlueprint.Lib.N79_1DkfDiskC

/-! Taken over from the other group: `IGBlueprint/Lib/N79_1DiskFollowed.lean`, branch `group-a/open-pieces`, commit a7d34a9e, text and names unchanged (lines 1938 to 2331). -/

set_option autoImplicit false


section File_RayStops

/-! The rays read from the field are the rays of a family, stopped at the exit of a disc. The first two
parts below are copies of the library modules `N79_1RayWindow` and `N79_1RayMember` (the latter only its
lemmas on discs), which are not yet in the tree; drop the copies once they are. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Real Classical
open LQGMetric InteractingSLE.GFF
namespace IGBlueprint.Lib.N79_1
open IGBlueprint IGBlueprint.Lib N20_0 N21_2 N21_3 N22_1 N25_2

/-- The same seam collar inside a larger ambient window. -/
private def widen {O U : Window} {C : Set ℂ} (G : ExitSeamSetup O O C) (h : O ≤ U) :
    ExitSeamSetup U O C :=
  { G with
    WU := ⟨G.WU.1, G.WU.2.trans h⟩
    ψplateau := ⟨G.ψplateau.1, G.ψplateau.2.1, G.ψplateau.2.2.1.trans h, G.ψplateau.2.2.2⟩
    θplateau := ⟨G.θplateau.1, G.θplateau.2.1, G.θplateau.2.2.1.trans h, G.θplateau.2.2.2⟩ }

/-- A property of the ray and the local field which holds almost surely holds under their law. -/
private theorem ae_joint {U A : Window} {J : Measure (PlaneRay × Fld U)}
    [SigmaFinite (J.map (fun x => (x.1, restrictDist A x.2)))]
    (hc : ∀ᵐ x ∂J, x.1 ∈ planeCont) {q : PlaneRay × Fld A → Prop}
    (hq : ∀ᵐ x ∂J, q (x.1, restrictDist A x.2)) :
    ∀ᵐ y ∂J.map (fun x => (x.1, restrictDist A x.2)), q y := by
  let E (x : PlaneRay × Fld U) : PlaneCode × Fld U := (encodePlane x.1, x.2)
  let D (x : PlaneCode × Fld U) : PlaneRay × Fld U := (decodePlane x.1, x.2)
  let A₀ (x : PlaneRay × Fld U) : PlaneRay × Fld A := (x.1, restrictDist A x.2)
  have hE : Measurable E := (measurable_encodePlane.comp measurable_fst).prodMk measurable_snd
  have hD : Measurable D := (measurable_decodePlane.comp measurable_fst).prodMk measurable_snd
  have hA : Measurable A₀ := measurable_fst.prodMk ((measurable_restrictDist A).comp measurable_snd)
  have hBD : (J.map E).map D = J := by
    have hDE : D ∘ E =ᵐ[J] id := hc.mono fun x hx => by
      change (decodePlane (encodePlane x.1), x.2) = x
      exact Prod.ext (decodePlane_encode hx) rfl
    rw [Measure.map_map hD hE, Measure.map_congr hDE, Measure.map_id]
  have hm : (J.map E).map (A₀ ∘ D) = J.map A₀ := by
    rw [← Measure.map_map hA hD, hBD]
  haveI : SigmaFinite ((J.map E).map (A₀ ∘ D)) := by
    rw [hm]; infer_instance
  have hc' : ∀ᵐ z ∂J.map E, ((A₀ ∘ D) z).1 ∈ planeCont :=
    ae_of_ae_map (p := fun x : PlaneRay × Fld U => x.1 ∈ planeCont) hD.aemeasurable
      (hBD.symm ▸ hc)
  have hq' : ∀ᵐ z ∂J.map E, q ((A₀ ∘ D) z) :=
    ae_of_ae_map (p := fun x : PlaneRay × Fld U => q (A₀ x)) hD.aemeasurable (hBD.symm ▸ hq)
  have h := ae_map_continuous_pair_sigmaFinite (hA.comp hD).aemeasurable hc' hq'
  rwa [hm] at h

/-- The exit law of a proper window and the law of the whole plane have the same null sets
for the ray and the field in the collar. -/
private theorem collar_law {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω → PlaneField} (hh : IsNormalizedWPGFF h P) {p : Seed} {U V O : Window} {m : ℂ → ℝ}
    (hU : properData U m) (hV : exitWindow V U) (G : ExitSeamSetup U O (closure (points V)))
    {J : Measure (ExitPair U)} (hJ : ExitPrescription p m V J) :
    ∃ S : Measure (PlaneRay × PlaneField), AbsoluteExitLaw p V S ∧
      S.map Prod.snd = (P.prod volume).map (model 1 h) ∧
      SigmaFinite (S.map (fun z => (z.1, restrictDist G.A z.2))) ∧
      J.map (fun z => (z.1, restrictDist G.A z.2)) ≪ S.map (fun z => (z.1, restrictDist G.A z.2)) ∧
      S.map (fun z => (z.1, restrictDist G.A z.2)) ≪ J.map (fun z => (z.1, restrictDist G.A z.2)) := by
  letI := hJ.1.1
  have hKne : (closure (points V)).Nonempty := ⟨0, subset_closure hV.1⟩
  obtain ⟨S, hS, hF, _, hR⟩ := reverse_absolute_exit_retained hh hU hV G hJ
  obtain ⟨d, hd, hR'⟩ : ∃ d : Fld G.A → ℝ≥0∞, Measurable d ∧
      (S.map (fun z => (z.1, restrictDist G.A z.2))).withDensity (d ∘ Prod.snd) =
        J.map (fun z => (z.1, restrictDist G.A z.2)) :=
    ⟨_, (Measure.measurable_rnDeriv _ _).comp (measurable_restrictDist _), hR⟩
  have hm : LocallyIntegrableOn m (points U) :=
    (continuousOn_of_harmonic hU.2.2.2.2).locallyIntegrableOn U.isOpen.measurableSet
  have hField : J.map Prod.snd = gffLaw U m := proper_field_marginal hm hU.1.2 hJ.1
  have hA₀ : Measurable (fun z : PlaneRay × Fld U => (z.1, restrictDist G.A z.2)) :=
    measurable_fst.prodMk ((measurable_restrictDist G.A).comp measurable_snd)
  have hA₁ : Measurable (fun z : PlaneRay × PlaneField => (z.1, restrictDist G.A z.2)) :=
    measurable_fst.prodMk ((measurable_restrictDist G.A).comp measurable_snd)
  have hWne : (points G.W).Nonempty := (G.A_nonempty hKne).mono G.A_W
  have hEq₁ := proper_equiv_ref hU.1.2 hU.2.2.2.2
    (fun z hz => G.WU.2 (subset_closure hz)) G.AW.1 G.AW.2 hWne
  have hEq₂ := unpinned_local_equiv G.Wbounded hWne G.AW hh.1
  change Equivalent ((gffLaw U m).map (restrictField G.A))
    ((gffLaw G.W (fun _ => 0)).map (restrictField G.A)) at hEq₁
  rw [show (restrictField (U := U) G.A) = restrictDist G.A from
      funext (restrictField_eq G.A_U),
    show (restrictField (U := G.W) G.A) = restrictDist G.A from
      funext (restrictField_eq G.A_W)] at hEq₁
  have hWQ : ((P.prod volume).map (model 1 h)).map (restrictDist G.A) ≪
      (gffLaw U m).map (restrictDist G.A) := hEq₂.1.trans hEq₁.2
  have hμW : (S.map (fun z => (z.1, restrictDist G.A z.2))).map Prod.snd =
      ((P.prod volume).map (model 1 h)).map (restrictDist G.A) := by
    rw [Measure.map_map measurable_snd hA₁, ← hF,
      Measure.map_map (measurable_restrictDist G.A) measurable_snd]
    rfl
  have hνQ : (J.map (fun z => (z.1, restrictDist G.A z.2))).map Prod.snd =
      (gffLaw U m).map (restrictDist G.A) := by
    rw [Measure.map_map measurable_snd hA₀, ← hField,
      Measure.map_map (measurable_restrictDist G.A) measurable_snd]
    rfl
  haveI : SigmaFinite (((P.prod volume).map (model 1 h)).map (restrictDist G.A)) :=
    sigmaFinite_local_unpinned hh.1.measurable (G.A_nonempty hKne)
  have hsf : SigmaFinite (S.map (fun z => (z.1, restrictDist G.A z.2))) := by
    apply SigmaFinite.of_map _ measurable_snd.aemeasurable
    rw [hμW]; infer_instance
  have hT : MeasurableSet {y : Fld G.A | d y = 0} := hd (measurableSet_singleton 0)
  have hQ0 : (gffLaw U m).map (restrictDist G.A) {y | d y = 0} = 0 := by
    rw [← hνQ, Measure.map_apply measurable_snd hT, ← hR',
      withDensity_apply _ (measurable_snd hT)]
    exact setLIntegral_eq_zero (measurable_snd hT) (fun z hz => hz)
  have hpos : ∀ᵐ y ∂((P.prod volume).map (model 1 h)).map (restrictDist G.A), d y ≠ 0 := by
    rw [ae_iff]
    simpa only [ne_eq, not_not] using hWQ hQ0
  have hpos' : ∀ᵐ z ∂S.map (fun z => (z.1, restrictDist G.A z.2)), (d ∘ Prod.snd) z ≠ 0 :=
    ae_of_ae_map (p := fun y => d y ≠ 0) measurable_snd.aemeasurable (hμW.symm ▸ hpos)
  refine ⟨S, hS, hF, hsf, ?_, ?_⟩
  · rw [← hR']
    exact withDensity_absolutelyContinuous _ _
  · rw [← hR']
    exact withDensity_absolutelyContinuous' (hd.comp measurable_snd).aemeasurable hpos'



section Discs
open Metric






end Discs
end IGBlueprint.Lib.N79_1

namespace IGBlueprint.AnnularCut
open IGBlueprint


end IGBlueprint.AnnularCut

namespace IGBlueprint.QLines
open IGBlueprint IGBlueprint.Lib






theorem stops_win_ne_top (c : ℂ) (r : ℝ) : win (Metric.ball c r) ≠ ⊤ := by
  intro h
  have h1 : points (win (Metric.ball c r)) = univ := by rw [h]; rfl
  rw [IGBlueprint.Lib.N79_1.points_disc] at h1
  have h2 : Bornology.IsBounded (univ : Set ℂ) := h1 ▸ Metric.isBounded_ball
  exact NormedSpace.unbounded_univ ℝ ℂ h2

/-- **The rays read from the field are the rays of a family**, stopped at the exit of the disc, given the
plane graph property of the seed. -/
theorem rayStops (p : PairParameters) (hp : p.good) (hG : PlaneGraph (.flow p.q 0 0)) : RayStops p := by
  intro Ω _ P c ε z h γ hf
  have hk : flowing p.q := ⟨hp.1.1, hp.1.2⟩
  have hps : (Seed.flow p.q 0 0).good := IGBlueprint.Lib.N26_1Fin.flow_good p.q hk
  have hfine := family_fine p hp P _ z h γ hf
  suffices H : ∀ (i : ℕ) (a b δ' η' ε' : ℚ), ∀ᵐ x ∂P, δ' < η' → η' < ε' →
      Metric.ball ((a : ℂ) + (b : ℂ) * Complex.I) ε' ⊆ Metric.ball c ε →
      z i ∈ Metric.ball ((a : ℂ) + (b : ℂ) * Complex.I) δ' →
      StoppedPath (famRay (win (Metric.ball c ε)) p.q z (γ x) i) (z i) ((a : ℂ) + (b : ℂ) * Complex.I) δ'
        (fieldRay p (win (Metric.ball ((a : ℂ) + (b : ℂ) * Complex.I) δ'))
          (win (Metric.ball ((a : ℂ) + (b : ℂ) * Complex.I) η'))
          (win (Metric.ball ((a : ℂ) + (b : ℂ) * Complex.I) ε')) (z i)
          (restrictField (win (Metric.ball ((a : ℂ) + (b : ℂ) * Complex.I) η')) (h x))) by
    have H' := ae_all_iff.2 fun i => ae_all_iff.2 fun a => ae_all_iff.2 fun b => ae_all_iff.2 fun d =>
      ae_all_iff.2 fun e => ae_all_iff.2 fun f => H i a b d e f
    filter_upwards [H'] with x hx i c' δ' η' ε' hc' h1 h2 h3 h4
    obtain ⟨a, b, rfl⟩ := hc'
    exact hx i a b δ' η' ε' h1 h2 h3 h4
  intro i a b δ' η' ε'
  generalize (a : ℂ) + (b : ℂ) * Complex.I = c₁
  by_cases hyp : δ' < η' ∧ η' < ε' ∧ Metric.ball c₁ ε' ⊆ Metric.ball c ε ∧ z i ∈ Metric.ball c₁ δ'
  swap
  · exact Eventually.of_forall fun x h1 h2 h3 h4 => absurd ⟨h1, h2, h3, h4⟩ hyp
  obtain ⟨h1, h2, h3, h4⟩ := hyp
  have h1r : (δ' : ℝ) < η' := by exact_mod_cast h1
  have h2r : (η' : ℝ) < ε' := by exact_mod_cast h2
  let V : Window := win (Metric.ball c (ε : ℝ))
  have hVdef : V = win (Metric.ball c (ε : ℝ)) := rfl
  set z₀ : ℂ := z i with hz₀
  set W := around V z₀ with hWdef
  set B := around (win (Metric.ball c₁ (δ' : ℝ))) z₀ with hBdef
  set O := around (win (Metric.ball c₁ (η' : ℝ))) z₀ with hOdef
  set U := around (win (Metric.ball c₁ (ε' : ℝ))) z₀ with hUdef
  have hW : W = win (Metric.ball (c - z₀) ε) := IGBlueprint.Lib.N79_1.around_disc _ _ _
  have hB : B = win (Metric.ball (c₁ - z₀) δ') := IGBlueprint.Lib.N79_1.around_disc _ _ _
  have hO : O = win (Metric.ball (c₁ - z₀) η') := IGBlueprint.Lib.N79_1.around_disc _ _ _
  have hU : U = win (Metric.ball (c₁ - z₀) ε') := IGBlueprint.Lib.N79_1.around_disc _ _ _
  have hd : ∀ (a w : ℂ) (r : ℝ), w ∈ Metric.ball (a - z₀) r ↔ w + z₀ ∈ Metric.ball a r := fun a w r => by
    rw [Metric.mem_ball, Metric.mem_ball, dist_eq_norm, dist_eq_norm, sub_sub_eq_add_sub]
  have h0 : (0 : ℂ) ∈ Metric.ball (c₁ - z₀) (δ' : ℝ) := by
    rw [hd, zero_add]; exact h4
  have hδ : (0 : ℝ) < δ' := Metric.pos_of_mem_ball h0
  have hsub : Metric.ball (c₁ - z₀) (ε' : ℝ) ⊆ Metric.ball (c - z₀) ε := fun w hw =>
    (hd _ _ _).2 (h3 ((hd _ _ _).1 hw))
  have hUd : properData U (fun _ => 0) :=
    hU ▸ IGBlueprint.Lib.N79_1.disc_properData (Metric.ball_subset_ball (h1r.trans h2r).le h0)
  have hWd : properData W (fun _ => 0) :=
    hW ▸ IGBlueprint.Lib.N79_1.disc_properData (hsub (Metric.ball_subset_ball (h1r.trans h2r).le h0))
  have hBU : exitWindow B U := by
    rw [hB, hU]; exact IGBlueprint.Lib.N79_1.disc_exitWindow h0 (h1r.trans h2r)
  have hOUe : exitWindow O U := by
    rw [hO, hU]; exact IGBlueprint.Lib.N79_1.disc_exitWindow (Metric.ball_subset_ball h1r.le h0) h2r
  have hOU : insideCompactly O U := by
    rw [hO, hU]; exact IGBlueprint.Lib.N79_1.disc_compactly _ (hδ.trans h1r) h2r
  have hBO : insideCompactly B O := by
    rw [hB, hO]; exact IGBlueprint.Lib.N79_1.disc_compactly _ hδ h1r
  have hUW : points U ⊆ points W := by
    rw [hU, hW, IGBlueprint.Lib.N79_1.points_disc, IGBlueprint.Lib.N79_1.points_disc]; exact hsub
  have hBW : exitWindow B W := ⟨hBU.1, hBU.2.1, hBU.2.2.1, hBU.2.2.2.trans hUW⟩
  have hOW : insideCompactly O W := ⟨hOU.1, hOU.2.trans hUW⟩
  have hGraph : ∀ A : Window, exitWindow A U → insideCompactly B A →
      ExitGraph (.flow p.q 0 0) (fun _ => 0) B A U := fun A hA hBA =>
    (((n22_1 _ U (fun _ => 0) hps hUd).1 B hBU).2.2 A hA hBA).2 hG
  have hver : ∃ F, AnnularCut.RayVersion p (win (Metric.ball c₁ (δ' : ℝ))) (win (Metric.ball c₁ (η' : ℝ)))
      (win (Metric.ball c₁ (ε' : ℝ))) z₀ F := by
    obtain ⟨-, f, hfm, hfae⟩ := hGraph O hOUe hBO
    exact ⟨fun k => f (reduceField _ k), hfm.comp (fun _ hs => hs), hfae⟩
  have hF := Classical.epsilon_spec hver
  set F := Classical.epsilon (AnnularCut.RayVersion p (win (Metric.ball c₁ (δ' : ℝ)))
    (win (Metric.ball c₁ (η' : ℝ))) (win (Metric.ball c₁ (ε' : ℝ))) z₀) with hFdef
  have hwin : ∀ᵐ q ∂exitJoint (.flow p.q 0 0) (fun _ => 0) B W, F (restrictField O q.2) = q.1.exitPath B :=
    IGBlueprint.Lib.N79_1.ray_window hps hUd hWd hBU hBO hOU hOW hGraph hF.1 hF.2
  obtain ⟨hex, -, hae, hlawB⟩ := IGBlueprint.Lib.N27_5.maximal_exit_law hps hWd
  have hdir : Directed (· ⊆ ·) fun n => points (exhauster W n) :=
    (monotone_nat_of_le_succ (f := fun n => points (exhauster W n)) fun n =>
      subset_closure.trans (hex.1 n).2.2).directed_le
  obtain ⟨n, hn⟩ := hBW.2.2.1.elim_directed_cover (fun n => points (exhauster W n))
    (fun n => (exhauster W n).isOpen) (hex.2 ▸ hBW.2.2.2) hdir
  have hmax : ∀ᵐ y ∂maximal (.flow p.q 0 0) W (fun _ => 0),
      F (restrictField O y.2) = ((IGBlueprint.Lib.N20_0.planeContinuous (y.1 n)).exitRay B).exitPath B := by
    have hl := hlawB B n hBW ⟨hBW.2.2.1, hn⟩
    exact ae_of_ae_map (p := fun q : ExitPair W => F (restrictField O q.2) = q.1.exitPath B) hl.1
      (by rw [hl.2]; exact hwin)
  have hVt : V ≠ ⊤ := stops_win_ne_top _ _
  have hs : HasLawOn P (fun x => (γ x i, moveField W z₀ 0 (h x)))
      (maximal (.flow p.q 0 0) W (fun _ => 0)) := by
    have e := (hf.2.2.2.2.1 i).2.2
    rw [if_neg (show (Background.proper V 0).U ≠ ⊤ from hVt)] at e
    simp only [Background.proper, zero_mul, add_zero, Pi.zero_apply] at e
    exact e
  have hP : ∀ᵐ x ∂P,
      F (restrictField O (moveField W z₀ 0 (h x))) =
          ((IGBlueprint.Lib.N20_0.planeContinuous (γ x i n)).exitRay B).exitPath B ∧
        γ x i n ∈ IGBlueprint.Lib.N22_1.PrefixRegular ∧ (γ x i n).stoppedAt (exhauster W n) := by
    refine ae_of_ae_map (p := fun y : Ray × Fld W =>
      F (restrictField O y.2) = ((IGBlueprint.Lib.N20_0.planeContinuous (y.1 n)).exitRay B).exitPath B ∧
        y.1 n ∈ IGBlueprint.Lib.N22_1.PrefixRegular ∧ (y.1 n).stoppedAt (exhauster W n)) hs.1 ?_
    rw [hs.2]
    filter_upwards [hmax, hae] with y h1 h2
    exact ⟨h1, h2.2 n⟩
  filter_upwards [hP, hfine] with x hx hxf _ _ _ _
  obtain ⟨hx1, hpr, hst⟩ := hx
  have hFi : IGBlueprint.Lib.N28_2Fin.Fine W (γ x i) := hxf i
  set e := γ x i n with he
  have hcont : Continuous e.η := hpr.1.1.2
  have h0e : Tendsto e.η atBot (𝓝 0) := (hFi.walks.geo n).1
  have hBpts : points B = Metric.ball (c₁ - z₀) δ' := by rw [hB, IGBlueprint.Lib.N79_1.points_disc]
  have hBo : IsOpen (points B) := hBpts ▸ Metric.isOpen_ball
  set E : Set ℝ := {s | e.η s ∉ points B} with hE
  have hEc : IsClosed E := (hBo.preimage hcont).isClosed_compl
  have hE1 : Ray.endTime W (γ x i) n ∈ E := fun hc => hst.1 (hn (subset_closure hc))
  have hEbdd : BddBelow E := by
    have : ∀ᶠ s in atBot, e.η s ∈ points B := h0e (hBo.mem_nhds hBW.1)
    obtain ⟨N, hN⟩ := eventually_atBot.1 this
    exact ⟨N, fun s hs => le_of_not_ge fun h => hs (hN s h)⟩
  set T := e.exitTime B with hT
  have hTE : T ∈ E := hEc.csInf_mem ⟨_, hE1⟩ hEbdd
  have hTle : T ≤ Ray.endTime W (γ x i) n := csInf_le hEbdd hE1
  have hin : ∀ s < T, e.η s ∈ points B := fun s hs =>
    by_contra fun h => not_lt.2 (csInf_le hEbdd (show s ∈ E from h)) hs
  have hcl : e.η T ∈ closure (points B) :=
    map_mem_closure hcont (show T ∈ closure (Iio T) by rw [closure_Iio]; exact self_mem_Iic)
      (fun s hs => hin s hs)
  have hy : (e.absolute T).exitTime B = T := by
    have : {s | (e.absolute T).η s ∉ points B} = Ici T := by
      ext s
      change e.η (min T s) ∉ points B ↔ T ≤ s
      rcases lt_or_ge s T with h | h
      · rw [min_eq_right h.le]; exact iff_of_false (fun h' => h' (hin s h)) (not_le.2 h)
      · rw [min_eq_left h]; exact iff_of_true hTE h
    change sInf {s | (e.absolute T).η s ∉ points B} = T
    rw [this, csInf_Ici]
  have hfield : moveField O z₀ 0 (restrictField (win (Metric.ball c₁ (η' : ℝ))) (h x)) =
      restrictField O (moveField W z₀ 0 (h x)) := by
    have hle : (win (Metric.ball c₁ (η' : ℝ)) : Window) ≤ V := by
      intro w hw
      change w ∈ points (win (Metric.ball c₁ (η' : ℝ))) at hw
      change w ∈ points V
      rw [IGBlueprint.Lib.N79_1.points_disc] at hw
      rw [hVdef, IGBlueprint.Lib.N79_1.points_disc]
      exact h3 (Metric.ball_subset_ball h2r.le hw)
    have hOW' : O ≤ W := fun w hw => hOW.2 (subset_closure hw)
    have hmO : MapsTo (fun w => w + z₀) (points O) (points (win (Metric.ball c₁ (η' : ℝ)))) := by
      intro w hw
      rw [hO, IGBlueprint.Lib.N79_1.points_disc] at hw
      rw [IGBlueprint.Lib.N79_1.points_disc]
      exact (hd _ _ _).1 hw
    have hmW : MapsTo (fun w => w + z₀) (points W) (points V) := by
      intro w hw
      rw [hW, IGBlueprint.Lib.N79_1.points_disc] at hw
      rw [hVdef, IGBlueprint.Lib.N79_1.points_disc]
      exact (hd _ _ _).1 hw
    have hdf : ∀ s : Set ℂ, DifferentiableOn ℂ (fun w => w + z₀) s := fun s =>
      (differentiable_id.add_const z₀).differentiableOn
    have hin' : ∀ s : Set ℂ, InjOn (fun w => w + z₀) s := fun s => (add_left_injective z₀).injOn
    unfold moveField
    rw [IGBlueprint.Lib.N27_1.pullAdd_restrict_input hle (hdf _) (hin' _) hmO continuousOn_const,
      IGBlueprint.Lib.N21_2.restrictField_pullAdd hOW' (hdf _) (hin' _) hmW continuousOn_const]
  have hC : fieldRay p (win (Metric.ball c₁ (δ' : ℝ))) (win (Metric.ball c₁ (η' : ℝ)))
      (win (Metric.ball c₁ (ε' : ℝ))) z₀ (restrictField (win (Metric.ball c₁ (η' : ℝ))) (h x)) =
      ((e.absolute T).prefixTo T).map (translate z₀) := by
    change (F (moveField O z₀ 0 (restrictField (win (Metric.ball c₁ (η' : ℝ))) (h x)))).map (translate z₀) = _
    rw [hfield, hx1, show IGBlueprint.Lib.N20_0.planeContinuous e = e from if_pos hpr.1]
    change ((e.absolute T).prefixTo ((e.absolute T).exitTime B)).map (translate z₀) = _
    rw [hy]
  set st : ℝ → ℂ := fun u => if u ≤ 0 then 0 else e.η (T + Real.log u) with hst_def
  have hstc : ContinuousOn st unitInterval := by
    intro u hu
    rcases hu.1.eq_or_lt with h | h
    · subst h
      refine (continuousWithinAt_Ioi_iff_Ici.1 ?_).mono fun w hw => hw.1
      change Tendsto st (𝓝[>] 0) (𝓝 (st 0))
      have h00 : st 0 = 0 := if_pos le_rfl
      rw [h00]
      refine (h0e.comp (tendsto_atBot_add_const_left _ T Real.tendsto_log_nhdsGT_zero)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with w hw
      exact (if_neg (not_le.2 hw)).symm
    · have : st =ᶠ[𝓝 u] fun w => e.η (T + Real.log w) := by
        filter_upwards [Ioi_mem_nhds h] with w hw
        exact if_neg (not_le.2 hw)
      exact ((hcont.continuousAt.comp (continuousAt_const.add (Real.continuousAt_log h.ne'))).congr
        this.symm).continuousWithinAt
  have htr : Continuous (translate z₀) := IGBlueprint.Lib.N5_2.continuous_translate z₀
  have hφ : ContinuousOn (fun u => pt (st u)) unitInterval := OnePoint.continuous_coe.comp_continuousOn hstc
  have hψ : ContinuousOn (translate z₀ ∘ fun u => pt (st u)) unitInterval := htr.comp_continuousOn hφ
  have hpre : (e.absolute T).prefixTo T = Curve.ofFun (fun u => pt (st u)) := by
    refine IGBlueprint.Lib.N5_2.ofFun_congr fun u hu => ?_
    by_cases h : u ≤ 0
    · simp only [hst_def, if_pos h]
    · have hl : Real.log u ≤ 0 := Real.log_nonpos hu.1 hu.2
      simp only [hst_def, if_neg h]
      change pt (e.η (min T (T + Real.log u))) = _
      rw [min_eq_right (by linarith)]
  have hpos : ∀ t ≤ T, (famRay V p.q z (γ x) i).pos t = e.η t + z₀ := by
    intro t ht
    have e1 : (famRay V p.q z (γ x) i).pos t = IGBlueprint.Lib.N25_6Fin.posAt W (γ x i) t + z₀ :=
      hFi.pos_eq (p := .flow p.q 0 0) (θ := 0) (j := 0) ⟨n, ht.trans hTle⟩
    rw [e1, (hFi.walks.read (ht.trans hTle)).2]
  rw [hC, hpre, IGBlueprint.Lib.N5_2.map_ofFun hφ htr, IGBlueprint.Lib.N27_5.ofFun_eq_ofRaw _ hψ]
  refine ⟨_, fun u => T + Real.log u, T, rfl, ⟨n, hTle⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u hu v hv huv
    have := Real.strictMonoOn_log hu.1 hv.1 huv
    simpa using this
  · exact continuousOn_const.add (Real.continuousOn_log.mono fun u hu => ne_of_gt hu.1)
  · ext s
    constructor
    · rintro ⟨u, hu, rfl⟩
      have := Real.log_nonpos hu.1.le hu.2
      exact mem_Iic.2 (by linarith)
    · intro hs'
      have hs'' : s ≤ T := hs'
      refine ⟨Real.exp (s - T), ⟨Real.exp_pos _, Real.exp_le_one_iff.2 (by linarith)⟩, ?_⟩
      simp [Real.log_exp]
  · intro u hu
    change translate z₀ (pt (st u)) = pt z₀
    rw [show st u = 0 from if_pos hu.le]
    change pt (0 + z₀) = pt z₀
    rw [zero_add]
  · intro u hu
    change translate z₀ (pt (st u)) = pt ((famRay V p.q z (γ x) i).pos (T + Real.log u))
    have hl : Real.log u ≤ 0 := Real.log_nonpos hu.le u.2.2
    rw [show st u = e.η (T + Real.log u) from if_neg (not_le.2 hu), hpos _ (by linarith)]
    rfl
  · intro t ht
    rw [hpos t ht.le]
    exact (hd _ _ _).1 (hBpts ▸ hin t ht)
  · rw [hpos T le_rfl, Metric.mem_sphere]
    refine le_antisymm ?_ ?_
    · have h5 := Metric.closure_ball_subset_closedBall (hBpts ▸ hcl)
      rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_eq_add_sub] at h5
      rwa [dist_eq_norm]
    · exact not_lt.1 fun h => hTE (hBpts.symm ▸ (hd _ _ _).2 h)

end IGBlueprint.QLines
end


end File_RayStops
