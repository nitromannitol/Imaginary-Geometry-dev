import IGBlueprint.Lib.N27_5PlaneTransfer
import IGBlueprint.Lib.N25_1FinSeq
import IGBlueprint.Lib.N29_7FinRec
import IGBlueprint.Lib.N30_4FinCodRay

/-!
# In the plane, a flow line stopped at the exit of a window is read from the field near that window

A function that reads the stopped ray from the field near the window under every absolute exit law reads
the rays of a plane sample too, whatever integer the winding index of the ray and the field are lowered by.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Real Classical
namespace IGBlueprint.Lib.P8f
open IGBlueprint IGBlueprint.Lib N21_2 N22_1 N25_2 LQGMetric InteractingSLE.GFF

/-- **From the absolute exit laws to the samples.** A property holding almost everywhere for every
intensity whose exits have the absolute exit laws holds at the aligned lift of every plane sample. -/
theorem plane_samples_abs {p : Seed} (hp : p.good) (Qx : PlaneRay × PlaneField → Prop)
    (hQx : ∀ {Ω₀ : Type} [MeasurableSpace Ω₀] (W : Measure Ω₀) [IsProbabilityMeasure W] (h₀ : Ω₀ → PlaneField),
      IsNormalizedWPGFF h₀ W → ∀ J : Measure (PlaneRay × PlaneField), SigmaFinite J →
      (∀ᵐ x ∂J, x.1 ∈ N20_0.planeCont) →
      (∀ V : Window, exitWindow V ⊤ → N22_1.AbsoluteExitLaw p V (J.map fun x => (x.1.exitRay V, x.2)) ∧
        (J.map fun x => (x.1.exitRay V, x.2)).map Prod.snd = (W.prod volume).map (model 1 h₀)) →
      ∀ᵐ z ∂J, Qx z)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {e : Ω → PlaneRay} {H : Ω → PlaneField}
    (hlaw : HasLawOn P (fun x => (e x, reduceField p.r (H x))) (entrance p)) :
    ∀ᵐ ω ∂P, (e ω).generated ∧ e ω ∈ N20_0.planeCont ∧
      ∀ i : ℤ, ((e ω).addIndex i).aligned p (H ω) → Qx ((e ω).addIndex i, H ω) := by
  have hr : 0 < p.r := N21_2.seed_r_pos hp
  obtain ⟨Ω0, mΩ0, W, hW, h, hh⟩ := GFFExist.exists_normalizedWPGFF
  letI := mΩ0
  letI := hW
  obtain ⟨Q, hQ, F, hF, hRay, hCuts, hRed, hAnchor, hBanks, hData, L, hL, hRaw⟩ :=
    N22_1.exists_absolute_entrance_raw_data p hp
  letI := hQ
  set T := Q.prod (Measure.count : Measure ℤ) with hT
  set I := N22_1.absoluteSampler p F with hIdef
  set J := ENNReal.ofReal p.r • T.map I with hJdef
  obtain ⟨hJoin, hMarg, hFin, hCan, hGiven⟩ :=
    N22_1.absolute_law_from_entrance_data p hp hh.1 Q F hF hRay hCuts hRed hAnchor hBanks hData
  letI : SigmaFinite J := hFin
  have hI : Measurable I := N22_1.measurable_absoluteSampler p hF
  have hJmap : (ENNReal.ofReal p.r • T).map I = J := Measure.map_smul _ hI.aemeasurable
  have hCont : ∀ᵐ x ∂J, x.1 ∈ N20_0.planeCont := by
    rw [← hJmap]
    exact (ae_map_iff hI.aemeasurable (N20_0.measurableSet_planeCont.preimage measurable_fst)).2
      (ae_of_all _ fun x => N22_1.liftRay_cont (N21_2.decodePlane_cont (x.1.1 0).1) _)
  have hAbs : ∀ V : Window, exitWindow V ⊤ →
      N22_1.AbsoluteExitLaw p V (J.map fun x => (x.1.exitRay V, x.2)) ∧
        (J.map fun x => (x.1.exitRay V, x.2)).map Prod.snd = (W.prod volume).map (model 1 h) := by
    intro V hV
    have hClip : AEMeasurable (fun x : PlaneRay × PlaneField => (x.1.exitRay V, x.2)) J :=
      (N22_1.aemeasurable_exitRay measurable_fst hCont V).prodMk measurable_snd.aemeasurable
    have hClipEq : J.map (fun x => (x.1.exitRay V, x.2)) =
        (ENNReal.ofReal p.r • T).map ((fun x : PlaneRay × PlaneField => (x.1.exitRay V, x.2)) ∘ I) := by
      rw [← hJmap, AEMeasurable.map_map_of_aemeasurable (hJmap.symm ▸ hClip) hI.aemeasurable]
    rw [hClipEq]
    exact N22_1.absolute_exit_from_law p hp hV hh.1 Q F hF hMarg hCan hGiven
  have hQJ : ∀ᵐ z ∂J, Qx z := hQx W h hh J hFin hCont hAbs
  have hAl := N25_1.entrance_aligned_of_absolute_law p hp Q F hF hJoin hRed hGiven
  have hent : ∀ᵐ q ∂entrance p, q.1.generated ∧ q.1 ∈ N20_0.planeCont := by
    have hgen : ∀ᵐ q ∂entrance p, q.1.generated :=
      (N24_5.isEntrance hp).2.2.1.mono fun q hq t => (hq.2 t).1
    have hX : ∀ᵐ q ∂entrance p, Continuous q.1.X :=
      ae_of_ae_map measurable_fst.aemeasurable
        (((N24_5.isEntrance hp).1.1.symm ▸ (N21_3.rayLaw_planeLaw p hp).2.1).mono
          fun _ h => h.2.1)
    filter_upwards [hgen, hX] with q hg hx
    exact ⟨hg, ⟨N24_5.continuous_U_of_generated hg, N24_5.continuous_η_of_generated hg⟩, hx⟩
  set bad := toMeasurable (entrance p) {q | ¬ (q.1.generated ∧ q.1 ∈ N20_0.planeCont)} with hbad
  set G' : Set (PlaneRay × WPField p.r) := badᶜ with hG'
  have hG'm : MeasurableSet G' := (measurableSet_toMeasurable _ _).compl
  have hG'good : ∀ q ∈ G', q.1.generated ∧ q.1 ∈ N20_0.planeCont := by
    intro q hq
    by_contra hc
    exact hq (subset_toMeasurable (entrance p) _ hc)
  have hG'ae : ∀ᵐ q ∂entrance p, q ∈ G' := by
    have h0 : entrance p bad = 0 := by
      rw [hbad, measure_toMeasurable]
      exact ae_iff.1 hent
    rw [ae_iff]
    simpa only [hG', mem_compl_iff, not_not, setOf_mem_eq] using h0
  obtain ⟨J', hJ', hJ'al⟩ := N29_2.exists_measurable_alignedIndex_on_generated hp
  set Jx : PlaneRay × WPField p.r → ℤ := fun q =>
    if h : q ∈ G' then J' (⟨q.1, (hG'good q h).1⟩, q.2.rep) else 0 with hJx
  have hJxm : Measurable Jx := by
    refine Measurable.dite (s := G') (f := fun q : G' => J' (⟨q.1.1, (hG'good q.1 q.2).1⟩, q.1.2.rep))
      (g := fun _ => 0) ?_ measurable_const hG'm
    exact hJ'.comp (((measurable_fst.comp measurable_subtype_coe).subtype_mk).prodMk
      ((N21_2.measurable_rep hr).comp (measurable_snd.comp measurable_subtype_coe)))
  set Φ : ℤ → PlaneRay × WPField p.r → PlaneRay × PlaneField := fun m q =>
    (N22_1.liftRay (N20_0.planeContinuous q.1) (Jx q + m), shift q.2.rep ((m : ℝ) * p.r)) with hΦ
  have hΦm : ∀ m, Measurable (Φ m) := by
    intro m
    refine Measurable.prodMk ?_ ?_
    · exact N22_1.measurable_liftRay (N20_0.measurable_planeContinuous.comp measurable_fst)
        (fun _ => N20_0.planeContinuous_cont _) (hJxm.add_const m)
    · exact N21_2.measurable_shift_eval.comp
        ((measurable_const (a := (m : ℝ) * p.r)).prodMk
          ((N21_2.measurable_rep hr).comp measurable_snd))
  set D0 := toMeasurable J {x | ¬ Qx x} with hD0
  have hD0m : MeasurableSet D0 := measurableSet_toMeasurable _ _
  have hD00 : J D0 = 0 := by
    rw [hD0, measure_toMeasurable]
    exact ae_iff.1 hQJ
  have hIpre : T (I ⁻¹' D0) = 0 := by
    rw [hJdef, Measure.smul_apply, Measure.map_apply hI hD0m, smul_eq_mul, mul_eq_zero] at hD00
    exact hD00.resolve_left (ENNReal.ofReal_ne_zero_iff.2 hr)
  have hIae : ∀ᵐ y ∂Q, ∀ n : ℤ, I (y, n) ∉ D0 := by
    have h1 := (Measure.measure_prod_null (hI hD0m)).1 hIpre
    filter_upwards [h1] with y hy n hn
    have h2 := Measure.count_eq_zero_iff.1 hy
    have : n ∈ Prod.mk y ⁻¹' (I ⁻¹' D0) := hn
    rw [h2] at this
    exact this
  have hQent : ∀ᵐ q ∂entrance p, ∀ m : ℤ, Φ m q ∉ D0 := by
    have hset : MeasurableSet {q | ∀ m : ℤ, Φ m q ∉ D0} := by
      rw [show {q | ∀ m : ℤ, Φ m q ∉ D0} = ⋂ m : ℤ, (Φ m ⁻¹' D0)ᶜ by ext; simp]
      exact MeasurableSet.iInter fun m => (hΦm m hD0m).compl
    rw [← hJoin, ae_map_iff (N21_2.measurable_entranceJoin p).aemeasurable hset]
    have hG'Q : ∀ᵐ y ∂Q, N21_2.entranceJoin p y ∈ G' :=
      ae_of_ae_map (N21_2.measurable_entranceJoin p).aemeasurable (hJoin.symm ▸ hG'ae)
    filter_upwards [hIae, hAl, hRed, hG'Q] with y hIy hay hry hGy m
    set q := N21_2.entranceJoin p y with hqd
    have hgood := hG'good q hGy
    set n : ℤ := -⌊(F y) (unitTest ⊤) / p.r⌋ with hn
    have hq2 : q.2 = reduceField p.r (F y) := by
      rw [hry]
      rfl
    have hrep : q.2.rep = shift (F y) ((n : ℝ) * p.r) := by
      rw [hq2, N25_2Pin.rep_reduce (V := ⊤) ⟨0, trivial⟩ hr, hn]
      unfold N25_2Pin.canon
      push_cast
      ring_nf
    have halq : (q.1.addIndex n).aligned p q.2.rep := by
      rw [hrep]
      have hf := (N24_5Ray.atTip_of_generated hgood.1 0).1
      have h0 : (q.1.addIndex 0).aligned p (F y) := by
        rw [N27_1.planeRay_addIndex_zero]
        exact hay
      have := N29_1.aligned_add_int (p := p) hf h0 n
      rwa [zero_add] at this
    have hJq : Jx q = n := by
      simp only [hJx, dif_pos hGy]
      exact hJ'al (⟨q.1, _⟩, q.2.rep) n halq
    have hΦI : Φ m q = I (y, n + m) := by
      have h1 : N20_0.planeContinuous q.1 = q.1 := if_pos hgood.2
      have h2 : shift q.2.rep ((m : ℝ) * p.r) = shift (F y) (((n + m : ℤ) : ℝ) * p.r) := by
        rw [hrep, N25_2Pin.shift_shift]
        congr 1
        push_cast
        ring
      show (N22_1.liftRay (N20_0.planeContinuous q.1) (Jx q + m), shift q.2.rep ((m : ℝ) * p.r))
        = (N22_1.liftRay q.1 (n + m), shift (F y) (((n + m : ℤ) : ℝ) * p.r))
      rw [h1, hJq, h2]
    rw [hΦI]
    exact hIy (n + m)
  have hPent : ∀ᵐ ω ∂P, ∀ m : ℤ, Φ m (e ω, reduceField p.r (H ω)) ∉ D0 :=
    ae_of_ae_map hlaw.1 (hlaw.2.symm ▸ hQent)
  have hPG : ∀ᵐ ω ∂P, (e ω, reduceField p.r (H ω)) ∈ G' :=
    ae_of_ae_map hlaw.1 (hlaw.2.symm ▸ hG'ae)
  filter_upwards [hPent, hPG] with ω hω hGω
  have hgood := hG'good _ hGω
  refine ⟨hgood.1, hgood.2, fun i hi => ?_⟩
  set q : PlaneRay × WPField p.r := (e ω, reduceField p.r (H ω)) with hqd
  set n : ℤ := -⌊(H ω) (unitTest ⊤) / p.r⌋ with hn
  have hrep : q.2.rep = shift (H ω) ((n : ℝ) * p.r) := by
    show (reduceField p.r (H ω)).rep = _
    rw [N25_2Pin.rep_reduce (V := ⊤) ⟨0, trivial⟩ hr, hn]
    unfold N25_2Pin.canon
    push_cast
    ring_nf
  have halq : (q.1.addIndex (i + n)).aligned p q.2.rep := by
    rw [hrep]
    have hf := (N24_5Ray.atTip_of_generated hgood.1 0).1
    exact N29_1.aligned_add_int (p := p) hf hi n
  have hJq : Jx q = i + n := by
    simp only [hJx, dif_pos hGω]
    exact hJ'al (⟨q.1, _⟩, q.2.rep) (i + n) halq
  have hΦq : Φ (-n) q = ((e ω).addIndex i, H ω) := by
    have h1 : N20_0.planeContinuous q.1 = q.1 := if_pos hgood.2
    have h2 : shift q.2.rep (((-n : ℤ) : ℝ) * p.r) = H ω := by
      rw [hrep, N25_2Pin.shift_shift]
      convert N25_2Pin.shift_zero (H ω) using 2
      push_cast
      ring
    show (N22_1.liftRay (N20_0.planeContinuous q.1) (Jx q + -n),
      shift q.2.rep (((-n : ℤ) : ℝ) * p.r)) = _
    rw [h1, hJq, h2, add_neg_cancel_right]
    rfl
  have h := hω (-n)
  rw [hΦq] at h
  by_contra hc
  exact h (subset_toMeasurable _ _ hc)

/-- **The stopped ray of a plane sample is read from the field near the window.** -/
theorem plane_read {κ : ℝ} (hk : flowing κ) {V A : Window} (hV : exitWindow V ⊤) {G : Fld A → PlaneRay}
    (hG : ∀ {Ω₀ : Type} [MeasurableSpace Ω₀] (W : Measure Ω₀) [IsProbabilityMeasure W] (h₀ : Ω₀ → PlaneField),
      IsNormalizedWPGFF h₀ W → ∀ S : Measure (PlaneRay × PlaneField),
      N22_1.AbsoluteExitLaw (Seed.flow κ 0 0) V S → S.map Prod.snd = (W.prod volume).map (model 1 h₀) →
        ∀ᵐ x ∂S, x.1 = G (restrictDist A x.2))
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → PlaneField} {γ : Ω → Ray} {z : ℂ} {θ : ℝ}
    (hs : RaySample (Background.plane (Seed.flow κ 0 0).r) (Seed.flow κ 0 0) P z θ h γ) (n : Ω → ℤ) :
    ∀ᵐ x ∂P, Ray.stop ⊤ V (Ray.addIndex (γ x) (n x)) =
      G (restrictDist A (moveField ⊤ z (θ * (Seed.flow κ 0 0).σ)
        (shift (h x) ((n x : ℝ) * (Seed.flow κ 0 0).r)))) := by
  have hp : (Seed.flow κ 0 0).good := N27_1.flow_good' hk
  obtain ⟨-, -, hs⟩ := hs
  obtain ⟨e, hlaw, hal⟩ := (ite_eq_left rfl ▸ hs : ∃ e : Ω → PlaneRay, _)
  have hlaw' : HasLawOn P (fun x => (e x, reduceField (Seed.flow κ 0 0).r
      (shift (moveField ⊤ z (θ * (Seed.flow κ 0 0).σ) (h x)) ((n x : ℝ) * (Seed.flow κ 0 0).r)))) (entrance (Seed.flow κ 0 0)) := by
    convert hlaw using 1
    exact funext fun x => Prod.ext rfl (N25_2Pin.reduce_eq_iff.2 ⟨n x, rfl⟩).symm
  have h1 := plane_samples_abs hp (fun x => x.1.exitRay V = G (restrictDist A x.2))
    (fun W _ h₀ hh J _ hc hJ => by
      have hClip : AEMeasurable (fun x : PlaneRay × PlaneField => (x.1.exitRay V, x.2)) J :=
        (N22_1.aemeasurable_exitRay measurable_fst hc V).prodMk measurable_snd.aemeasurable
      exact ae_of_ae_map hClip (hG W h₀ hh _ (hJ V hV).1 (hJ V hV).2)) hlaw'
  have h2 : ∀ᵐ x ∂P, N25_1Fin.Full (e x) := by
    have := N28_4Fin.ae_nice hp hk.2
    rw [← hlaw.2] at this
    exact (ae_of_ae_map hlaw.1 this).mono fun x hx => hx.full
  filter_upwards [h1, h2, hal] with x ⟨hg, _, hx⟩ hf ⟨i, hi, hγ⟩
  have h3 := N29_1.aligned_add_int (N24_5Ray.atTip_of_generated hg 0).1 hi (n x)
  have h4 : ((e x).addIndex (i + n x)).exitRay V = G (restrictDist A (shift (moveField ⊤ z (θ * (Seed.flow κ 0 0).σ) (h x))
      ((n x : ℝ) * (Seed.flow κ 0 0).r))) := hx _ h3
  rw [N30_4FinCod.moveField_shift, ← h4, hγ]
  exact N25_1Fin.stop_plane hf i (n x) hV.1 hV.2.2.1

end IGBlueprint.Lib.P8f
