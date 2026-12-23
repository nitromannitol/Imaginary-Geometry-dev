import IGBlueprint.Lib.N63_1FinCvd
import IGBlueprint.Lib.N63_1FinLau
import IGBlueprint.Lib.N47_2FinPieCel
import IGBlueprint.Lib.N47_2FinPieRay
import IGBlueprint.Lib.N47_2FinPieStr
import IGBlueprint.Lib.N43_1FinPce

/-!
# Node 63.1: the arcs follow the curves of the field, in a fixed chart

`arc_fix`: let `F` be conformal from the half-plane into the window `U`. For almost every field of the word with the depths `e` the interior
stretches of the arc of the side `s` are carried by `F` to stretches of the curves (`cds`) of each field on `U` which `F` carries to the native field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N63_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N19_1Cor (outS outS_valid)
open IGBlueprint (jointGraph)
open IGBlueprint.Lib.N47_2Fin.Pie (cds Ix)
open IGBlueprint.Lib.N43_1Fin (Conf Basis ChartOk Hits RepW)

variable {K : ℝ} {e : Side → ℝ} {s : Side}

/-- The data of the launched piece. -/
def bk (K : ℝ) (e : Side → ℝ) (s : Side) : Steps := (outS K (wd K e)).moved (pos e s)

theorem bk_valid : (bk K e s).valid := moved_valid outS_valid _

/-- The outward field at the switch. -/
def mov (K : ℝ) (e : Side → ℝ) (s : Side) (g : HField) : HField := moveField hWin (pos e s) 0 (centeredOut (dual K) g)

theorem mov_law (K : ℝ) (e : Side → ℝ) (s : Side) :
    AEMeasurable (mov K e s) ((wd K e).field K) ∧ ((wd K e).field K).map (mov K e s) = (bk K e s).law := by
  have hP := N7_1F.isProb_word K (wd K e)
  have h3 := InteractingSLE.Supp9.IsGFFWithBoundaryData.recenter outS_valid (pos e s) (N47_2Fin.out_gff K (wd K e))
  have h : mov K e s = fun g => InteractingSLE.Exist.flowField (pos e s) 0 (centeredOut (dual K) g) := funext fun g => N47_2Fin.moveField_eq _ _
  rw [h]
  exact ⟨h3.1.aemeasurable, N47_2Fin.law_of_gff (moved_valid outS_valid _) h3⟩

theorem real_maps (y : ℝ) : ∀ w ∈ points hWin, w + (y : ℂ) ∈ points hWin := fun w hw => by
  show 0 < (w + (y : ℂ)).im
  rw [Complex.add_im, Complex.ofReal_im, add_zero]; exact hw

theorem mov_shift (g : HField) : moveField hWin (pos e s) 0 (nat K g s) = shift (mov K e s g) (s.θ * chi (dual K)) := by
  unfold nat mov
  rw [N29_8Prop.moveField_shift (real_maps _), ← zero_add (s.θ * chi (dual K)), ← N29_8Prop.moveField_shift (real_maps _), zero_add,
    N29_12Fin.move_shift (real_maps _)]

/-- **A point of the closed half-plane whose value is an interior value is an interior point.** -/
theorem back_half {V : Window} {F G : ℂ → ℂ} {A : ℂ → ℝ} (C : Conf hWin V F G A) {Ψ : SphereMap} (hΨ : ContinuousOn Ψ (closure half))
    (hF : ∀ z ∈ H, Ψ (pt z) = pt (F z)) {x : Sph} (hx : x ∈ closure half) (h : Ψ x ∈ Ψ '' half) : x ∈ half := by
  obtain ⟨_, ⟨z, hz, rfl⟩, e⟩ := h
  have hne : (𝓝[half] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hx
  have h1 : Tendsto Ψ (𝓝[half] x) (𝓝 (pt (F z))) := by
    rw [← hF z hz, e]; exact (hΨ x hx).mono subset_closure
  have hV : F z ∈ points V := C.bij.mapsTo hz
  have h2 : Tendsto (fun y => atInfinity G (Ψ y)) (𝓝[half] x) (𝓝 (pt z)) := by
    have h3 : ContinuousAt (atInfinity G) (pt (F z)) :=
      (N43_1Fin.contOn_atInfinity V.isOpen C.gd.continuousOn).continuousAt
        ((OnePoint.isOpenEmbedding_coe.isOpenMap _ V.isOpen).mem_nhds ⟨_, hV, rfl⟩)
    have h4 := h3.tendsto.comp h1
    rwa [show atInfinity G (pt (F z)) = pt z from congrArg pt (C.inv.1 hz)] at h4
  have h5 : Tendsto (fun y => atInfinity G (Ψ y)) (𝓝[half] x) (𝓝 x) := by
    refine (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    obtain ⟨u, hu, rfl⟩ := hy
    rw [hF u hu]
    exact (congrArg pt (C.inv.1 hu)).symm
  rw [tendsto_nhds_unique h5 h2]
  exact ⟨z, hz, rfl⟩

/-- **The arcs in a fixed chart.** -/
theorem arc_fix (hK : narrow K) (he : Dep e) (hs : ft e s ≠ pole) {U V : Window} (hV : V ≤ U) {F G : ℂ → ℂ} {A : ℂ → ℝ} (C : Conf hWin V F G A)
    {Ψ : SphereMap} (hΨ : ContinuousOn Ψ (closure half)) (hF : ∀ z ∈ H, Ψ (pt z) = pt (F z)) {ι : Type} [Countable ι] {q : ℕ → ℂ}
    (hq : denseList U q) {w : ι → Window × Window} (hw : Basis (points U) w) :
    ∀ᵐ g ∂(wd K e).field K, ∀ h : Fld U, (∀ O : Window, IsCompact (closure (points O)) → closure (points O) ⊆ points hWin →
      restrictField O (centeredOut (dual K) g) = pullAdd O F (fun v => -chi (dual K) * A v) h) →
      Cvd (arc K e g s) Ψ (cds (dual K) s.θ q w h) := by
  have hk := dual_flow hK
  have hPv := N47_2Fin.Pie.planeVersion hk
  have hS : ShortHelpers (dual K) := N47_2Fin.Pie.shortHelpers hk
  set k := dual K with hkd
  set p := pos e s with hp
  have hb : (bk K e s).valid := bk_valid
  have hlau : lau K e s = (bk K e s).word k 0 s.θ := lau_eq s
  have hleg : ((bk K e s).word k 0 s.θ).legal := hlau ▸ lau_legal hK he hs
  have hr := N5_2.ready_of_legal hleg
  -- the chart at the switch
  have hTm : MapsTo (fun z : ℂ => z + (p : ℂ)) (points hWin) (points hWin) := fun z hz => real_maps p z hz
  have hTb : ∀ z ∈ points hWin, z + ((-p : ℝ) : ℂ) ∈ points hWin := fun z hz => real_maps (-p) z hz
  have hd : ∀ z : ℂ, HasDerivAt (fun z : ℂ => z + (p : ℂ)) 1 z := fun z => (hasDerivAt_id z).add_const _
  have hF'd : DifferentiableOn ℂ (fun z => F (z + (p : ℂ))) (points hWin) := C.fd.comp (differentiableOn_id.add_const _) hTm
  have hF'i : InjOn (fun z => F (z + (p : ℂ))) (points hWin) := fun x hx y hy h => add_right_cancel (C.bij.injOn (hTm hx) (hTm hy) h)
  have hA'c : ContinuousOn (fun z => A (z + (p : ℂ))) (points hWin) := C.acont.comp (by fun_prop) hTm
  have hA' : ∀ z ∈ points hWin, ArgOf (A (z + (p : ℂ))) (deriv (fun z => F (z + (p : ℂ))) z) := fun z hz => by
    have h1 : HasDerivAt (fun z => F (z + (p : ℂ))) (deriv F (z + p) * 1) z :=
      ((C.fd _ (hTm hz)).differentiableAt (hWin.isOpen.mem_nhds (hTm hz))).hasDerivAt.comp z (hd z)
    rw [h1.deriv, mul_one]; exact C.arg _ (hTm hz)
  obtain ⟨hV', C'⟩ := N43_1Fin.conf_of N43_1Fin.half_sc hF'd hF'i hA'c hA'
  set V' := N43_1Fin.imW (fun z => F (z + (p : ℂ))) hWin with hVd
  have hVU : V' ≤ U := by
    show points V' ⊆ points U
    rw [hV']; rintro _ ⟨z, hz, rfl⟩; exact hV (C.bij.mapsTo (hTm hz))
  obtain ⟨hHG, hHt, hHc, -⟩ := N43_1Fin.half_greenian
  have hne : (points V').Nonempty := by
    obtain ⟨x, hx⟩ := hHG.1
    exact ⟨_, C'.bij.mapsTo hx⟩
  obtain ⟨en, hen⟩ := N43_1Fin.exists_enum_dense hq hVU hne
  have hHm : Harmonic (points hWin) (bk K e s).mean := (N25_6Fin.mean_spec hb).1
  have f1 := N43_1Fin.ae_chart hk hPv C' hHG hHt hHc le_rfl hHm s.θ hw hVU (q := q) (e := en)
  have hbl : gffLaw hWin (bk K e s).mean = (bk K e s).law := rfl
  rw [hbl] at f1
  -- the stage
  have f2 := N43_1Fin.chord_claims hk hS hPv hr (C'.pull_dense hq hVU hen) (C'.pull_basis hw hVU)
  have f3 : ∀ᵐ a ∂coupled k ((bk K e s).word k 0 s.θ), jointGraph ((k, (bk K e s).word k 0 s.θ), a.2) = a.1.path :=
    ae_of_ae_map (N4_1.aemeasurable_pathPair hk.1 hr.1) (N47_2Fin.Wal.jointGraph_spec.2 k _ hk.1 hr.1).2
  have f4 : ∀ᵐ a ∂coupled k ((bk K e s).word k 0 s.θ), a.1.life = ⊤ := by
    have h2 := N7_2Fin.ae_facts ⟨hk.1, hk.2.le⟩ hr
    rw [← N15_6.coupled_fst hk.1 hr.1] at h2
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable h2] with a ha using ha.2.2.2.2.2 hleg
  have f5 := N43_1Fin.ae_sample hk hb hr (f2.and (f3.and f4))
  obtain ⟨hm, hl⟩ := mov_law K e s
  rw [← hl] at f1 f5
  have : Nonempty (Ix q w) := N47_2Fin.Pie.ix_nonempty hq hw
  obtain ⟨en', hen'⟩ := exists_surjective_nat (Ix q w)
  filter_upwards [ae_of_ae_map hm f1, ae_of_ae_map hm f5] with g g1 ⟨⟨a1, a2, a3⟩, a4, a5⟩ h hh
  set a := boundarySample k s.θ (bk K e s) (mov K e s g) with had
  set f : SphereMap := Ψ ∘ translate (p : ℂ) with hf
  have htr : MapsTo (translate (p : ℂ)) (closure half) (closure half) := by
    have h1 := (N5_2.continuous_translate (p : ℂ))
    refine fun x hx => closure_mono ?_ (image_closure_subset_closure_image h1 ⟨x, hx, rfl⟩)
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨_, hTm hz, rfl⟩
  have hfc : ContinuousOn f (closure half) := hΨ.comp (N5_2.continuous_translate _).continuousOn htr
  have hfF : ∀ z ∈ H, f (pt z) = pt (F (z + (p : ℂ))) := fun z hz => hF _ (hTm hz)
  have hfi : InjOn f half := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ h
    rw [hfF x hx, hfF y hy] at h
    exact congrArg pt (hF'i hx hy (OnePoint.coe_injective h))
  -- the codes of `h`
  have hch : ChartOk k (s.θ * (Seed.flow k 0 0).σ) hWin V' (fun z => F (z + (p : ℂ))) _ q en w (mov K e s g) h :=
    g1 U h hVU fun O hO1 hO2 => by
      set O' : Window := N43_1Fin.imW (fun z => z + (p : ℂ)) O with hO'
      have hOw : O ≤ hWin := subset_closure.trans hO2
      have hpO : points O' = (fun z => z + (p : ℂ)) '' points O := ((Homeomorph.addRight (p : ℂ)).isOpenMap _ O.isOpen).interior_eq
      have hcl : closure (points O') = (fun z => z + (p : ℂ)) '' closure (points O) := by
        rw [hpO]; exact ((Homeomorph.addRight (p : ℂ)).image_closure _).symm
      have hO'w : O' ≤ hWin := by
        show points O' ⊆ _
        rw [hpO]; rintro _ ⟨z, hz, rfl⟩; exact hTm (hOw hz)
      have h1 := hh O' (by rw [hcl]; exact hO1.image (by fun_prop)) (by rw [hcl]; rintro _ ⟨z, hz, rfl⟩; exact hTm (hO2 hz))
      have dT : DifferentiableOn ℂ (fun z : ℂ => z + (p : ℂ)) (points O) := differentiableOn_id.add_const _
      have iT : InjOn (fun z : ℂ => z + (p : ℂ)) (points O) := fun x _ y _ h => add_right_cancel h
      have mT : MapsTo (fun z : ℂ => z + (p : ℂ)) (points O) (points O') := fun z hz => by rw [hpO]; exact ⟨z, hz, rfl⟩
      have h2 : restrictField O (mov K e s g) = pullAdd O (fun z => z + (p : ℂ)) (fun _ => 0) (restrictField O' (centeredOut k g)) := by
        rw [← N27_3Fin.pullAdd_self hOw, ← N27_3Fin.pullAdd_self hO'w,
          N4_6FieldCompose.pullAdd_comp (U := hWin) (V := O') (W := O) (f := fun z => z) (g := fun z => z + (p : ℂ)) (a := fun _ => 0) (b := fun _ => 0)
            differentiableOn_id (injOn_id _) (fun z hz => hO'w hz) continuousOn_const dT iT mT continuousOn_const]
        exact N4_6FieldCompose.pullAdd_comp (U := hWin) (V := hWin) (W := O) (f := fun z => z + (p : ℂ)) (g := fun z => z) (a := fun _ => 0) (b := fun _ => 0)
          (differentiableOn_id.add_const _) (fun x _ y _ h => add_right_cancel h) hTm continuousOn_const differentiableOn_id (injOn_id _)
          (fun z hz => hOw hz) continuousOn_const _
      rw [h2, h1, N4_6FieldCompose.pullAdd_comp (U := U) (V := O') (W := O) (f := F) (g := fun z => z + (p : ℂ)) (a := fun v => -chi k * A v) (b := fun _ => 0) (C.fd.mono hO'w) (C.bij.injOn.mono hO'w)
        (fun z hz => hV (C.bij.mapsTo (hO'w hz))) (continuousOn_const.mul (C.acont.mono hO'w)) dT iT mT continuousOn_const]
      exact N14_1.pullAdd_congrOn (fun v _ => rfl) (fun v _ => add_zero _) h
  have hpc : a.interiorPieces f fun _ n => cds k s.θ q w h (en' n) := by
    refine N43_1Fin.stage_pieces a1 a2 C'.fd.continuousOn C'.bij.injOn hfF fun T r v n B' hB' c1 c2 c3 c4 c5 c6 => ?_
    have h1 := a3 T r v n B' hB' c1 c2 c3 c4 c5 c6
    have h2 : Hits RepW (.flow k 0 0) (s.θ * (Seed.flow k 0 0).σ) _ _ (mov K e s g) B' (points hWin) _ :=
      N43_1Fin.Hits.shift (h := mov K e s g) subset_rfl (by
        have e1 : s.θ * (Seed.flow k 0 0).σ = s.θ * chi k := rfl
        rw [e1]; exact h1)
    have hη : Continuous a.η := N4_3Start.eta_continuous a1
    have hα : Continuous (N43_1Fin.tr a) := hη.comp continuous_real_toNNReal
    have hrv : (N43_1Fin.qn r : ℝ) ≤ N43_1Fin.qn v := NNReal.coe_le_coe.2 c3.le
    have him := N43_1Fin.im_all hη (NNReal.coe_lt_coe.2 (c2.trans c3)) c5
    have hKH : N43_1Fin.tr a '' Icc (N43_1Fin.qn r : ℝ) (N43_1Fin.qn v) ⊆ points hWin := by
      rintro _ ⟨y, hy, rfl⟩
      exact lt_of_lt_of_le (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity)
        (him y ⟨(NNReal.coe_le_coe.2 c2.le).trans hy.1, hy.2⟩)
    have hKT : (N43_1Fin.cut a (N43_1Fin.qn r) (N43_1Fin.qn v)).trace ⊆ pt '' (N43_1Fin.tr a '' Icc (N43_1Fin.qn r : ℝ) (N43_1Fin.qn v)) := by
      rw [N43_1Fin.cut_eq a1 a2 (c1.trans c2) c3 c4, N43_1Fin.trace_arc hrv hα.continuousOn]
    obtain ⟨j, l, j1, -, j3⟩ := hch.push C' hw hVU hen (isCompact_Icc.image hα) hKH hKT h2
    obtain ⟨m, hm⟩ := hen' ⟨(j, l), j1⟩
    refine ⟨0, m, ?_⟩
    show RepW _ _ (cds k s.θ q w h (en' m))
    rw [hm]
    exact j3
  -- the arc
  have harc : arc K e g s = Curve.ofFun (translate (p : ℂ) ∘ a.fromTime) := by
    have h1 : pre K e g s = a.path := by
      unfold pre
      rw [mov_shift, hlau]; exact a4
    unfold arc
    rw [ite_eq_left hs, h1]
    exact N5_2.map_ofFun (N4_3Start.fromTime_continuousOn a1) (N5_2.continuous_translate _)
  have hγ : ContinuousOn (translate (p : ℂ) ∘ a.fromTime) unitInterval :=
    (N5_2.continuous_translate _).comp_continuousOn (N4_3Start.fromTime_continuousOn a1)
  have hηc : ∀ t, pt (a.η t) ∈ closure half := fun t => N8_4Fin.half_pt.2 (N4_6PathTip.eta_mem_Hbar a1 t)
  have him : Ψ '' half = f '' half := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      refine ⟨pt (z + ((-p : ℝ) : ℂ)), ⟨_, hTb z hz, rfl⟩, ?_⟩
      show Ψ (pt (z + ((-p : ℝ) : ℂ) + (p : ℂ))) = _
      congr 2; push_cast; ring
    · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨_, ⟨_, hTm hz, rfl⟩, rfl⟩
  rw [harc]
  refine cvd_of_fol hγ (hΨ.mono ?_) ?_
  · rintro _ ⟨x, hx, rfl⟩
    refine htr (N4_1.trace_path_subset a1 ?_)
    rw [N9_2Path.trace_path a1]; exact ⟨x, hx, rfl⟩
  · rw [him]
    refine N47_2Fin.Pie.fol_strand (a := a) (N4_3Start.eta_continuous a1) a2 hfc hfi hpc (fun _ n => ⟨_, rfl⟩)
      (τ := fun x => (x / (1 - x)).toNNReal) ?_ ?_ (fun x _ => by rw [a5]; exact ENNReal.coe_lt_top) (fun x hx => ?_) fun t _ _ hin => ?_
    · intro x hx y hy hxy
      have h1 : 0 < 1 - x := by linarith [hx.2]
      have h2 : 0 < 1 - y := by linarith [hy.2]
      refine (Real.toNNReal_lt_toNNReal_iff (div_pos hy.1 h2)).2 ?_
      rw [div_lt_div_iff₀ h1 h2]; nlinarith
    · refine continuous_real_toNNReal.comp_continuousOn (continuousOn_id.div (continuousOn_const.sub continuousOn_id) fun x hx => ?_)
      have h1 : 0 < 1 - x := by linarith [hx.2]
      exact h1.ne'
    · show Ψ (translate (p : ℂ) (a.fromTime x)) = _
      unfold Stage.fromTime
      rw [ite_eq_left hx.2]; rfl
    · have h1 := back_half C' hfc hfF (hηc t) hin
      obtain ⟨z, hz, h2⟩ := h1
      rw [← OnePoint.coe_injective h2]; exact hz

end IGBlueprint.Lib.N63_1Fin
