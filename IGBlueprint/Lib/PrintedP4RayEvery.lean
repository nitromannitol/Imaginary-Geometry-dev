import IGBlueprint.Boundary
import IGBlueprint.Capacity
import IGBlueprint.Lib.N27_5Closed
import IGBlueprint.Lib.N27_5Fam
import IGBlueprint.Lib.N27_5FinFam
import IGBlueprint.Lib.N42_1WordField
import IGBlueprint.Lib.N62_8FinPrHlp
import IGBlueprint.Lib.N65_3FinBnk

/-!
# An interior ray has flow line heights on every stretch in the half-plane

The ray is put into a family with rays from a dense list in the same field. Every stretch contains a
fresh interval, another ray of the list follows the ray from a time of that interval without having met
its past, and at such a meeting both rays have the flow line heights of the field.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology InteractingSLE
open scoped NNReal ENNReal Real

namespace IGBlueprint.PrintedIV

open IGBlueprint IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N28_2Fin
  IGBlueprint.Lib.N62_8Fin

/-- An ordinary family over a proper field with harmonic boundary mean, with the joint law of the
field and of each of its rays. -/
theorem exists_family_mean {k : ℝ} (hk : flowing k) {V : Window} (hV : Greenian V) (hVt : V ≠ ⊤)
    (hVc : IsConnected (points V)) {m : ℂ → ℝ} (h0 : Harmonic (points V) m) (z : ℕ → ℂ)
    (hz : ∀ i, z i ∈ points V) (θ : ℝ) :
    ∃ Λ : Measure (Fld V × (ℕ → RayStd)),
      OrdinaryFamily (.proper V m) k Λ z (fun _ => θ) Prod.fst (fun e i => decR (e.2 i)) ∧
      ∀ i, Λ.map (fun e => (e.1, e.2 i)) =
        (maximal (.flow k 0 0) (around V (z i))
          (fun w => m (w + z i) + θ * (Seed.flow k 0 0).σ)).map
          (fun x => (moveField V (-z i) (-(θ * (Seed.flow k 0 0).σ)) x.2, encR x.1)) := by
  set p := Seed.flow k 0 0 with hpd
  have hp : p.good := IGBlueprint.Lib.N26_1Fin.flow_good k hk
  set c : ℝ := θ * p.σ with hc
  have h0c : ContinuousOn m (points V) := IGBlueprint.Lib.N25_2.continuousOn_of_harmonic h0
  have E : ∀ i, ExitLaws p (around V (z i)) (fun w => m (w + z i) + c) := fun i =>
    exitLaws_of n22_1_of hp
      (IGBlueprint.Lib.N30_2Around.properData_around c hV hVt hVc h0 (hz i))
  let M : ∀ i, Measure (MaxPair (around V (z i))) := fun i =>
    maximal p (around V (z i)) (fun w => m (w + z i) + c)
  have hMp : ∀ i, IsProbabilityMeasure (M i) := fun i => (E i).max.1
  let G : Measure (Fld V) := gffLaw V m
  have hG : IsProbabilityMeasure G :=
    IGBlueprint.Lib.N25_2.isProbabilityMeasure_gffLaw hV.2
      (h0c.locallyIntegrableOn V.isOpen.measurableSet)
  have hB : ∀ i, Measurable (moveField V (-z i) (-c) : Fld (around V (z i)) → Fld V) :=
    fun i => measurable_moveField maps_around
  have hF : ∀ i, Measurable (moveField (around V (z i)) (z i) c : Fld V → Fld (around V (z i))) :=
    fun i => measurable_moveField around_maps
  let T : ∀ i, MaxPair (around V (z i)) → Fld V × RayStd := fun i x =>
    (moveField V (-z i) (-c) x.2, encR x.1)
  have hT : ∀ i, Measurable (T i) := fun i =>
    ((hB i).comp measurable_snd).prodMk (measurable_encR.comp measurable_fst)
  have hfst : ∀ i, ((M i).map (T i)).map Prod.fst = G := fun i => by
    rw [Measure.map_map measurable_fst (hT i)]
    have e1 : (M i).map (Prod.fst ∘ T i) = ((M i).map Prod.snd).map (moveField V (-z i) (-c)) := by
      rw [Measure.map_map (hB i) measurable_snd]; rfl
    rw [e1, maximal_snd (E i), ← moveField_law hV h0c, Measure.map_map (hB i) (hF i)]
    have e2 : (moveField V (-z i) (-c) ∘ moveField (around V (z i)) (z i) c : Fld V → Fld V) = id :=
      funext fun h => move_back_self h
    rw [e2, Measure.map_id]
  obtain ⟨Λ, hΛ, hΛf, hΛi, hInd⟩ := exists_noise_family G (fun i => (M i).map (T i))
    (fun i => inferInstance) hfst
  have key : ∀ i, Λ.map (fun e => (decR (e.2 i), moveField (around V (z i)) (z i) c e.1)) = M i := by
    intro i
    have hS : Measurable fun y : Fld V × RayStd =>
        (decR y.2, moveField (around V (z i)) (z i) c y.1) :=
      (measurable_decR.comp measurable_snd).prodMk ((hF i).comp measurable_fst)
    have hpi : Measurable fun e : Fld V × (ℕ → RayStd) => (e.1, e.2 i) :=
      measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)
    have e1 : Λ.map (fun e => (decR (e.2 i), moveField (around V (z i)) (z i) c e.1)) =
        (Λ.map fun e => (e.1, e.2 i)).map fun y =>
          (decR y.2, moveField (around V (z i)) (z i) c y.1) := by
      rw [Measure.map_map hS hpi]; rfl
    rw [e1, hΛi i, Measure.map_map hS (hT i)]
    refine (Measure.map_congr ?_).trans Measure.map_id
    filter_upwards [ae_good_maximal (E i)] with x hx
    show (decR (encR x.1), moveField _ _ c (moveField V (-z i) (-c) x.2)) = x
    rw [decR_encR hx, move_forth]
  have hlaw : (Background.proper V m).law = G := ite_eq_right hVt
  refine ⟨Λ, ⟨hk, ⟨Or.inl ⟨hV, hVt, h0, rfl⟩, hVc, fun h => absurd h hVt⟩, hΛ,
    ⟨measurable_fst.aemeasurable, hΛf.trans hlaw.symm⟩, fun i => ?_, ?_⟩, hΛi⟩
  · have hm : Measurable fun e : Fld V × (ℕ → RayStd) => decR (e.2 i) :=
      measurable_decR.comp ((measurable_pi_apply i).comp measurable_snd)
    refine ⟨hz i, hm.aemeasurable, ?_⟩
    refine (ite_eq_right hVt).mpr ?_
    exact ⟨(hm.prodMk ((hF i).comp measurable_fst)).aemeasurable, key i⟩
  · exact IGBlueprint.Lib.N29_2.independentOver_coordinate_map hInd (fun _ => decR)
      fun _ => measurable_decR

/-- The start of a piece of a path. -/
private theorem start_of_path {a : Passage} {s t : ℝ} (pa : IsPath a) (hs : s ∈ a.I)
    (ht : t ∈ a.I) (hst : s ≤ t) : (a.piece s t).start = pt (a.pos s) := by
  unfold Passage.piece
  rw [IGBlueprint.Lib.N4_3Rep.start_ofFun]
  · simp
  · refine OnePoint.continuous_coe.comp_continuousOn ((pa.contIcc hs ht).comp
      (Continuous.continuousOn (by fun_prop)) fun x hx => ⟨?_, ?_⟩)
    · have := mul_nonneg (sub_nonneg.2 hst) hx.1; linarith
    · have := mul_le_mul_of_nonneg_left hx.2 (sub_nonneg.2 hst); linarith

/-- The interior ray has flow line heights at some time of every stretch which lies in the
half-plane. -/
theorem ray_banked_on_every_stretch {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (k θ : ℝ) (z : ℂ) (hk : flowing k) (b : Steps) (hb : b.valid)
    (h : Ω → HField) (hlaw : HasLawOn P h b.law)
    (γ : Ω → Ray) (hγ : RaySample (Background.proper hWin b.mean) (.flow k 0 0) P z θ h γ) :
    ∀ᵐ ω ∂P,
      let A := Passage.ray hWin z (γ ω) k θ
      IsPath A ∧ ∀ s u : ℝ, s < u → Icc s u ⊆ A.I → (∀ r ∈ Icc s u, A.pos r ∈ H) →
        ∃ r ∈ Ioo s u, Banked k (h ω) A r := by
  obtain ⟨hz, hγm, hlaw0⟩ := hγ
  have hVt : (hWin : Window) ≠ ⊤ := IGBlueprint.Lib.N25_6Fin.hWin_ne_top
  have hcH : IsConnected (points hWin) :=
    (convex_halfSpace_im_gt 0).isConnected ⟨Complex.I, by simp⟩
  have h0 : Harmonic (points hWin) b.mean :=
    (IGBlueprint.Lib.N42_1WordField.steps_mean_spec hb).1
  -- a dense list of starting points, with the given one in front
  have : Nonempty (points hWin) := hcH.nonempty.to_subtype
  set d : ℕ → ℂ := fun n => (TopologicalSpace.denseSeq (points hWin) n : ℂ) with hd
  have hdH : ∀ n, d n ∈ points hWin := fun n => (TopologicalSpace.denseSeq (points hWin) n).2
  have hdd : points hWin ⊆ closure (range d) := by
    intro w hw
    have h1 := mem_closure_image (f := (Subtype.val : points hWin → ℂ))
      continuous_subtype_val.continuousAt (TopologicalSpace.denseRange_denseSeq _ ⟨w, hw⟩)
    rwa [← range_comp] at h1
  set zs : ℕ → ℂ := fun n => Nat.casesOn n z d with hzsd
  have hzs : ∀ i, zs i ∈ points hWin := fun i => by
    cases i with
    | zero => exact hz
    | succ n => exact hdH n
  have hden : denseList hWin zs := ⟨range_subset_iff.2 hzs,
    hdd.trans (closure_mono (range_subset_iff.2 fun n => ⟨n+1, rfl⟩))⟩
  obtain ⟨Λ, hΛ, hkey⟩ := exists_family_mean hk IGBlueprint.Lib.N6_4Fin.greenian_hWin hVt hcH h0
    zs hzs θ
  have hΛp : IsProbabilityMeasure Λ := hΛ.2.2.1
  set p := Seed.flow k 0 0 with hpd
  have hp : p.good := IGBlueprint.Lib.N26_1Fin.flow_good k hk
  -- the statement for the first ray of the family
  have hQ : ∀ᵐ y ∂Λ,
      let A := Passage.ray hWin z (decR (y.2 0)) k θ
      IsPath A ∧ ∀ s u : ℝ, s < u → Icc s u ⊆ A.I → (∀ r ∈ Icc s u, A.pos r ∈ H) →
        ∃ r ∈ Ioo s u, Banked k y.1 A r := by
    have hfine := IGBlueprint.Lib.N28_2Fin.ae_fine n22_1_of IGBlueprint.Lib.N23_1Fin.n23_1 hp
      (show p.q < 4 from hk.2) hΛ.2.1 (hΛ.2.2.2.2.1 0)
    have hcf := IGBlueprint.Lib.N27_5Fin.ae_confined
      (IGBlueprint.Lib.N27_5Closed.shortHelpers hk) hΛ hden 0
    have hbk := IGBlueprint.Lib.N65_3Fin.ray_banks (.proper hWin b.mean) k Λ zs (fun _ => θ)
      Prod.fst (fun e i => decR (e.2 i))
      ⟨hΛ.1, hΛ.2.1, hΛ.2.2.1, hΛ.2.2.2.1, hΛ.2.2.2.2.1⟩
    filter_upwards [hfine, hcf, hbk] with y f cf bk
    intro A
    have pa : IsPath A := f.isPath
    refine ⟨pa, fun s u hsu hI hH => ?_⟩
    obtain ⟨r, v, hsr, hrv, hvu, hfr⟩ := f.exists_fresh (p := p) (θ := θ) (j := 0) (s₀ := s)
      (s := u) (hI (right_mem_Icc.2 hsu.le)) hsu
    obtain ⟨⟨i, hi⟩, s', hs', t, ht, w, hw, htw, -, hag, -, hdis⟩ :=
      cf r ((r + v) / 2) v (by linarith) (by linarith) hfr univ univ_mem
    set B := Passage.ray hWin (zs i) (decR (y.2 i)) k θ with hBd
    have pb : IsPath B := (bk i 0).1
    have hs'v : s' < v := by linarith [hs'.2]
    have hs'su : s' ∈ Ioo s u := ⟨hsr.trans hs'.1, hs'v.trans hvu⟩
    have hs'I : s' ∈ A.I := hfr.2.1 ⟨hs'.1.le, hs'v.le⟩
    have hvI : v ∈ A.I := hfr.2.1 (right_mem_Icc.2 hfr.1.le)
    have hpos : A.pos s' = B.pos t := by
      have e := congrArg Curve.start (show A.piece s' v = B.piece t w from hag.1)
      rw [start_of_path pa hs'I hvI hs'v.le, start_of_path pb ht hw htw.le] at e
      exact OnePoint.coe_injective e
    have hns : ¬ A.sameIn B s' t := by
      rintro ⟨u0, hu0, v0, hv0, hus, hvt, he⟩
      have e := congrArg Curve.start he
      rw [start_of_path pa hu0 hs'I hus.le, start_of_path pb hv0 ht hvt.le] at e
      have e' : A.pos u0 = B.pos v0 := OnePoint.coe_injective e
      exact disjoint_left.1 hdis ⟨v0, ⟨hv0, hvt⟩, e'.symm⟩
        (subset_closure ⟨u0, ⟨hu0, (hus.trans hs'v).le⟩, rfl⟩)
    obtain ⟨A', C, s'', t'', hT, -, hev, -⟩ := (bk 0 i).2 s' hs'I t ht hpos hns
    have hb' : Banked k y.1 A' s'' := hev.self_of_nhds
    refine ⟨s', hs'su, ?_⟩
    -- the heights of the twin are those of the ray
    obtain ⟨hoff, ε, hε, σ, hσ, hsub, hmap, hcont, hmono, hap, harg⟩ := hT.fwd
    have hN : Icc (s' - ε) (s' + ε) ∩ Icc s u ∈ 𝓝 s' :=
      inter_mem (Icc_mem_nhds (by linarith) (by linarith)) (Icc_mem_nhds hs'su.1 hs'su.2)
    refine banked_carry (V := hWin) (W := hWin) (f := id) (β := fun _ => 0) (T := fun _ _ => 0)
      (c := 0) (v := A') (u := s'') (t := σ) (I := Icc (s' - ε) (s' + ε) ∩ Icc s u) le_rfl
      differentiableOn_id (injOn_id _) (fun z hz => hz) continuousOn_const
      ⟨continuousOn_const, fun z _ w _ hzw => ⟨?_, rfl⟩⟩ (fun _ _ => tendsto_const_nhds) ?_
      ⟨fun r hr => hsub hr.1, fun r hr => hmap hr.1, hmono.mono inter_subset_left,
        hcont.mono inter_subset_left, fun r hr => ⟨?_, hap r hr.1⟩, fun r hr w hw hrw => ?_⟩
      hN hσ hb'
    · show IGBlueprint.ArgOf 0 ((w - z) / (w - z))
      rw [div_self (sub_ne_zero.2 (Ne.symm hzw))]
      exact ⟨one_ne_zero, by simp [cis]⟩
    · rw [IGBlueprint.Lib.N25_2Pin.shift_zero, coord_id le_rfl, restrict_self]
    · rw [hap r hr.1]
      exact hH r hr.2
    · have h1 : A.offset = A'.offset := hoff
      have h2 : A.arg r w = A'.arg (σ r) (σ w) := harg r hr.1 w hw.1 hrw
      rw [h1, h2, add_zero, add_zero]
  -- back to the given space
  set c : ℝ := θ * p.σ with hc
  have hlawγ : HasLawOn P (fun x => (γ x, moveField (around hWin z) z c (h x)))
      (maximal p (around hWin z) (fun w => b.mean (w + z) + c)) := (ite_eq_right hVt).mp hlaw0
  have E : ExitLaws p (around hWin z) (fun w => b.mean (w + z) + c) :=
    exitLaws_of n22_1_of hp
      (IGBlueprint.Lib.N30_2Around.properData_around c IGBlueprint.Lib.N6_4Fin.greenian_hWin hVt
        hcH h0 hz)
  have hgood : ∀ᵐ x ∂P, ∀ n, γ x n ∈ Good := by
    have h1 := ae_good_maximal E
    rw [← hlawγ.2] at h1
    exact ae_of_ae_map hlawγ.1 h1
  have : StandardBorelSpace (Fld hWin) := LQGMetric.standardBorelSpace_distOn hWin
  have hF : AEMeasurable (fun x => (h x, encR (γ x))) P :=
    hlaw.1.prodMk (measurable_encR.comp_aemeasurable hγm)
  have hR : Measurable fun e : Fld hWin × (ℕ → RayStd) => (e.1, e.2 0) :=
    measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd)
  have hT : Measurable fun x : MaxPair (around hWin z) =>
      (moveField hWin (-z) (-c) x.2, encR x.1) :=
    ((measurable_moveField maps_around).comp measurable_snd).prodMk
      (measurable_encR.comp measurable_fst)
  have e : P.map (fun x => (h x, encR (γ x))) =
      Λ.map (fun e : Fld hWin × (ℕ → RayStd) => (e.1, e.2 0)) := by
    rw [hkey 0]
    show _ = (maximal p (around hWin z) (fun w => b.mean (w + z) + c)).map
      (fun x => (moveField hWin (-z) (-c) x.2, encR x.1))
    rw [← hlawγ.2, AEMeasurable.map_map_of_aemeasurable hT.aemeasurable hlawγ.1]
    refine Measure.map_congr (Eventually.of_forall fun x => ?_)
    show (h x, encR (γ x)) =
      (moveField hWin (-z) (-c) (moveField (around hWin z) z c (h x)), encR (γ x))
    rw [move_back_self]
  obtain ⟨J, hJ, j1, j2, j3, j4, -⟩ := exists_conditional_sample P Λ hF hR (by rw [e])
  have hJQ : ∀ᵐ e ∂J,
      let A := Passage.ray hWin z (γ e.1) k θ
      IsPath A ∧ ∀ s u : ℝ, s < u → Icc s u ⊆ A.I → (∀ r ∈ Icc s u, A.pos r ∈ H) →
        ∃ r ∈ Ioo s u, Banked k (h e.1) A r := by
    rw [← j1] at hgood
    filter_upwards [ae_of_ae_map measurable_snd.aemeasurable (j2.ae_le hQ), j3,
      ae_of_ae_map measurable_fst.aemeasurable hgood] with e q1 q2 q3
    have a1 : e.2.1 = h e.1 := (Prod.mk.inj q2).1
    have a2 : e.2.2 0 = encR (γ e.1) := (Prod.mk.inj q2).2
    rw [a1, a2, decR_encR q3] at q1
    exact q1
  filter_upwards [j4 (fun q =>
    let A := Passage.ray hWin z (γ q.1) k θ
    IsPath A ∧ ∀ s u : ℝ, s < u → Icc s u ⊆ A.I → (∀ r ∈ Icc s u, A.pos r ∈ H) →
      ∃ r ∈ Ioo s u, Banked k (h q.1) A r) hJQ] with x ⟨_, hx⟩
  exact hx

end IGBlueprint.PrintedIV
