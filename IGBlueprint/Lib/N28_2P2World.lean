import IGBlueprint.Lib.N28_2P2Pock
import IGBlueprint.Lib.N37_3KillM
import IGBlueprint.Lib.N6_3FinLines

/-!
# Node 28.2, piece P2: the scene behind the first contact and its past

`Past`: the coordinate of the pocket is read from an observation of the past, which is independent of the strand in
the pocket with its field. `world_past`: the scene of node 27.4 together with its picture `Raw` and its past.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace IGBlueprint.Lib.N28_2P2

open IGBlueprint IGBlueprint.Lib.N5_2 IGBlueprint.Lib.N27_4Fin InteractingSLE InteractingSLE.Restart
open InteractingSLE.Supp9B

/-- **The past of a scene.** The coordinate `W` of the pocket is `F y` for an observation `y`, which is independent of
the strand with the field of the pocket. -/
structure Past {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y] (P : Measure Ω) (k θ m : ℝ) (e : Side)
    (h : Ω → HField) (E : Set Ω) (W : Ω → ℂ → ℂ) (α : Ω → ℂ → ℝ) (a : Ω → Stage) (y : Ω → Y) (F : Y → ℂ → ℂ)
    (β : Y → ℂ → ℝ) : Prop where
  my : AEMeasurable y (P.restrict E)
  mF : ∀ z ∈ QuantumZipper.H, Measurable fun v => F v z
  cF : ∀ v, ContinuousOn (F v) QuantumZipper.H
  eq : ∀ᵐ ω ∂P.restrict E, W ω = F (y ω) ∧ α ω = β (y ω)
  mx : AEMeasurable (fun ω => (a ω, coordField hWin (W ω) (α ω) (chi k) (shift (h ω) (θ * chi k)))) (P.restrict E)
  law : (P.restrict E).map (fun ω => (y ω, (a ω, coordField hWin (W ω) (α ω) (chi k) (shift (h ω) (θ * chi k))))) =
    ((P.restrict E).map y).prod (coupled k (Word.one e.opp 0 m))

/-- From the conditional law to the law on the event. -/
theorem law_of_cond {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y] {P : Measure Ω}
    [IsProbabilityMeasure P] {E : Set Ω} {y : Ω → Y} {x : Ω → X} {μ : Measure X} [SFinite μ]
    (h : P E ≠ 0 → AEMeasurable y (P[|E]) ∧ AEMeasurable x (P[|E]) ∧ IndepFun y x (P[|E]) ∧ (P[|E]).map x = μ) :
    AEMeasurable y (P.restrict E) ∧ AEMeasurable x (P.restrict E) ∧
      (P.restrict E).map (fun ω => (y ω, x ω)) = ((P.restrict E).map y).prod μ := by
  by_cases h0 : P E = 0
  · rw [Measure.restrict_eq_zero.2 h0]
    simp
  · obtain ⟨h1, h2, h3, h4⟩ := h h0
    have hp : IsProbabilityMeasure (P[|E]) := cond_isProbabilityMeasure h0
    have hr : P.restrict E = P E • P[|E] := by
      rw [ProbabilityTheory.cond, smul_smul, ENNReal.mul_inv_cancel h0 (measure_ne_top P E), one_smul]
    have h5 := (indepFun_iff_map_prod_eq_prod_map_map h1 h2).1 h3
    refine ⟨?_, ?_, ?_⟩
    · rw [hr]; exact h1.smul_measure _
    · rw [hr]; exact h2.smul_measure _
    · rw [hr, Measure.map_smul, Measure.map_smul, h5, h4, Measure.prod_smul_left]
      all_goals first | exact h1 | exact h1.prodMk h2

variable {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **The scene with its past.** -/
theorem world_past {k m θ : ℝ} (hk : flowing k) (hm : -2 < m) {e : Side} {wa wb : Word}
    (hla : wa.legal) (hlb : wb.legal) (hca : ∀ s r, 0 ≤ r → 0 ≤ wa.cum s r)
    (hcb : ∀ s r, 0 ≤ r → 0 ≤ wb.cum s r) (hb0 : ∀ r, 0 ≤ r → wb.cum e r = 0)
    {d : PairData Ω} (hd : d.IsMeasGood) {h : Ω → HField} (mh : Measurable h) {Γ Δ : Ω → ℝ≥0 → ℂ} {xa xb : ℝ}
    (hx : 0 < e.sign * (xb - xa)) {s₀ t₀ : Ω → ℝ≥0} {A B : Ω → Curve} {cA : ℝ}
    (mE : MeasurableSet (meetSet d))
    (mΓ : ∀ t, AEMeasurable (fun ω => Γ ω t) P) (mΔ : ∀ t, AEMeasurable (fun ω => Δ ω t) P)
    (ms : Measurable s₀) (mt : Measurable t₀)
    (hit : ∀ᵐ ω ∂P, (∃ s t, Γ ω s = Δ ω t) → ω ∈ meetSet d)
    (hF : ∀ᵐ ω ∂P, ω ∈ meetSet d → Front e (Γ ω) (Δ ω) xa xb (d.inv ω) (s₀ ω) (t₀ ω) (d.K ω) (A ω) (B ω))
    (hA : P (meetSet d) ≠ 0 → PathOf k wa (P[|meetSet d]) (fun ω => shift (hd.chartField k h ω) cA) A)
    (hB : P (meetSet d) ≠ 0 → PathOf k wb (P[|meetSet d]) (fun ω => shift (hd.chartField k h ω) (θ * chi k)) B)
    (hC : P (meetSet d) ≠ 0 → Conditional (P[|meetSet d]) A
      (fun ω => (B ω, shift (hd.chartField k h ω) (θ * chi k))) (ReadsSecond k e wb m))
    {R : Type} [MeasurableSpace R] {r : Ω → R} (mr : AEMeasurable r P)
    (hind : P (meetSet d) ≠ 0 → IndepFun r (hd.chartField k h) (P[|meetSet d]))
    {F₀ : R → ℂ → ℂ} (mF₀ : ∀ p : Curve → ℂ, Measurable p → (∀ c, p c ∈ QuantumZipper.H) →
      Measurable fun q : R × Curve => F₀ q.1 (p q.2)) (cF₀ : ∀ v, ContinuousOn (F₀ v) QuantumZipper.H)
    (eF : ∀ᵐ ω ∂P, (d.chart ω).2.1 = F₀ (r ω)) {b₀ : R → ℂ → ℝ} (eb : ∀ ω, backArg d ω = b₀ (r ω)) :
    ∃ (W : Ω → ℂ → ℂ) (α : Ω → ℂ → ℝ) (a : Ω → Stage),
      World k e m P h Γ Δ xb θ (meetSet d) W α s₀ t₀ a ∧
      (∀ᵐ ω ∂P, ω ∈ meetSet d → ∃ (ψ : ℂ → ℂ) (φ : ℂ → ℝ) (A B : Curve),
        Raw e (Γ ω) (Δ ω) xa xb ψ φ (s₀ ω) (t₀ ω) A B (Word.one e.opp 0 m) (a ω) ∧ W ω = ψ ∘ markCoord e A ∧
          α ω = fun z => φ (markCoord e A z) + markArg e A z) ∧
      ∃ (Y : Type) (_ : MeasurableSpace Y) (y : Ω → Y) (F : Y → ℂ → ℂ) (β : Y → ℂ → ℝ),
        Past P k θ m e h (meetSet d) W α a y F β := by
  let W : Ω → ℂ → ℂ := fun ω z => (d.chart ω).2.1 (fullCoord e (A ω) z)
  let α : Ω → ℂ → ℝ := fun ω z => backArg d ω (markCoord e (A ω) z) + markArg e (A ω) z
  have hac : P[|meetSet d] ≪ P := ProbabilityTheory.cond_absolutelyContinuous
  have hE : ∀ ω ∈ meetSet d, ω ∈ d.E := fun ω hω => (mem_meetSet_iff.1 hω).1
  have hpair : ∃ a : Ω → Stage, P (meetSet d) ≠ 0 →
      HasLawOn (P[|meetSet d]) (fun ω => (a ω, markField k e (A ω, shift (hd.chartField k h ω) (θ * chi k))))
        (coupled k (Word.one e.opp 0 m)) ∧
      ∀ᵐ ω ∂(P[|meetSet d]), A ω ∈ Clear e ∧ (∀ x : ℝ, x ≠ 0 → realPt x ∉ (A ω).trace) ∧
        (∀ x : ℝ, x ≠ 0 → realPt x ∉ (B ω).trace) ∧ Pasted (A ω) (B ω) e ∧
        (a ω).path = markPath e (A ω, B ω) ∧ (a ω).life = ⊤ ∧
        N42_1Fin.StrandOK k (Word.one e.opp 0 m) (a ω) ∧
        (∀ t : ℝ≥0, 0 < t → ∀ x : ℚ, (a ω).η t ≠ ((x : ℝ) : ℂ)) ∧
        ∀ t, ∀ x ∈ e.ray, (a ω).η t ≠ (x : ℂ) := by
    by_cases h0 : P (meetSet d) = 0
    · exact ⟨fun _ => default, fun h => absurd h0 h⟩
    · have : IsProbabilityMeasure (P[|meetSet d]) := cond_isProbabilityMeasure h0
      obtain ⟨a, ha⟩ := pocket_strand hk hm hla hlb hca hcb hb0 (hA h0) (hB h0) (hC h0)
      exact ⟨a, fun _ => ha⟩
  obtain ⟨a, ha⟩ := hpair
  have hr1 := N5_2.ready_of_legal (one_legal (s := e.opp) hm)
  have key := ae_of_cond mE fun h0 => (ha h0).2
  have hfld : P (meetSet d) ≠ 0 → (fun ω => markField k e (A ω, shift (hd.chartField k h ω) (θ * chi k)))
      =ᵐ[P[|meetSet d]] fun ω => coordField hWin (W ω) (α ω) (chi k) (shift (h ω) (θ * chi k)) := fun h0 => by
    filter_upwards [(ha h0).2, ae_cond_mem mE] with ω h3 h4
    have h5 : W ω = d.inv ω ∘ markCoord e (A ω) := by
      funext z
      show (d.chart ω).2.1 (fullCoord e (A ω) z) = _
      rw [PairData.chart_of_mem (hE ω h4), fullCoord_eq h3.1]
      rfl
    rw [chart_field hd k θ h h3.1 (hE ω h4), h5]
  have hRaw : ∀ᵐ ω ∂P, ω ∈ meetSet d → ∃ (ψ : ℂ → ℂ) (φ : ℂ → ℝ) (A B : Curve),
      Raw e (Γ ω) (Δ ω) xa xb ψ φ (s₀ ω) (t₀ ω) A B (Word.one e.opp 0 m) (a ω) ∧ W ω = ψ ∘ markCoord e A ∧
        α ω = fun z => φ (markCoord e A z) + markArg e A z := by
    filter_upwards [key, hF] with ω h1 h2 h3
    obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9⟩ := h1 h3
    have hf := h2 h3
    have hω := hE ω h3
    have h5 : W ω = d.inv ω ∘ markCoord e (A ω) := by
      funext z
      show (d.chart ω).2.1 (fullCoord e (A ω) z) = _
      rw [PairData.chart_of_mem hω, fullCoord_eq c1]
      rfl
    have hO := contact_outer' hd hω
    rw [hf.pre] at hO
    have hR : Raw e (Γ ω) (Δ ω) xa xb (d.inv ω) (backArg d ω) (s₀ ω) (t₀ ω) (A ω) (B ω)
        (Word.one e.opp 0 m) (a ω) :=
      { side := hx, Γ0 := hf.Γ0, Δ0 := hf.Δ0, Γc := hf.Γp.1, Δc := hf.Δp.1, Γi := hf.Γp.2.1, Δi := hf.Δp.2.1
        Γf := hf.Γp.2.2.2, Δf := hf.Δp.2.2.2, outer := hO, plate := contact_plate hd hω
        small := fun δ hδ => contact_small hd hω hδ
        zero := hf.zero, meet := hf.meet, first := hf.first, A1 := hf.A.1, A2 := hf.A.2, B1 := hf.B.1
        B2 := hf.B.2, clear := c1, missA := c2, missB := c3, paste := c4, reg := c7.reg, life := c6
        path := c5, missa := c9, thin := c8 }
    exact ⟨_, _, _, _, hR, h5, rfl⟩
  refine ⟨W, α, a, ⟨mE, mΓ, mΔ, ms, mt, fun z hz => ?_, hit, fun h0 => ?_,
    hF.mono fun ω h1 h2 => (h1 h2).first, ?_, ?_, ?_⟩, hRaw, ?_⟩
  · by_cases h0 : P (meetSet d) = 0
    · rw [Measure.restrict_eq_zero.2 h0]
      exact aemeasurable_zero_measure
    · have h1 : AEMeasurable A (P.restrict (meetSet d)) := by
        have h2 : AEMeasurable A (P[|meetSet d]) := measurable_fst.comp_aemeasurable (hA h0).1
        exact h2.mono_ac (Measure.absolutelyContinuous_smul (ENNReal.inv_ne_zero.2 (measure_ne_top P _)))
      exact meas_chart_at hd ((meas_fullCoord e z).comp_aemeasurable h1) fun ω => (full_facts k e (A ω)).2.2.1 hz
  · obtain ⟨h1, h2⟩ := ha h0
    have h3 : (fun ω => (a ω, markField k e (A ω, shift (hd.chartField k h ω) (θ * chi k)))) =ᵐ[P[|meetSet d]]
        fun ω => (a ω, coordField hWin (W ω) (α ω) (chi k) (shift (h ω) (θ * chi k))) :=
      (hfld h0).mono fun ω h3 => Prod.ext rfl h3
    exact ⟨h1.1.congr h3, by rw [← Measure.map_congr h3]; exact h1.2⟩
  · filter_upwards [key] with ω h1 h3
    obtain ⟨c1, c2, -⟩ := h1 h3
    have hω := hE ω h3
    have h5 : W ω = d.inv ω ∘ markCoord e (A ω) := by
      funext z
      show (d.chart ω).2.1 (fullCoord e (A ω) z) = _
      rw [PairData.chart_of_mem hω, fullCoord_eq c1]
      rfl
    rw [h5]
    exact (contact_plate hd hω).comp (pocket_map c1 fun x hx => c2 x (ray_ne hx)).plate
  · filter_upwards [hRaw] with ω h1 h3 hs ht
    obtain ⟨ψ, φ, A', B', hR, h5, h6⟩ := h1 h3
    obtain ⟨ρ, hρ⟩ := hR.scene hs ht
    exact ⟨ρ, by rw [h5, h6]; exact hρ⟩
  · refine ae_of_cond mE fun h0 => ?_
    have h1 := landing_futures hk.1 hm e.opp
    rw [← (ha h0).1.2] at h1
    exact ae_of_ae_map (ha h0).1.1 h1
  -- the past
  refine ⟨R × Curve, inferInstance, fun ω => (r ω, A ω), fun v z => F₀ v.1 (fullCoord e v.2 z),
    fun v z => b₀ v.1 (markCoord e v.2 z) + markArg e v.2 z, ?_⟩
  have hsf : SFinite (coupled k (Word.one e.opp 0 m)) := by
    have := N2_3KK.isProbabilityMeasure_coupled hk.1 hr1.1
    infer_instance
  have hL := law_of_cond (P := P) (E := meetSet d) (y := fun ω => (r ω, A ω))
    (x := fun ω => (a ω, coordField hWin (W ω) (α ω) (chi k) (shift (h ω) (θ * chi k))))
    (μ := coupled k (Word.one e.opp 0 m)) fun h0 => by
      have : IsProbabilityMeasure (P[|meetSet d]) := cond_isProbabilityMeasure h0
      obtain ⟨h1, h2⟩ := ha h0
      have hAm : AEMeasurable A (P[|meetSet d]) := measurable_fst.comp_aemeasurable (hA h0).1
      have hcf := hd.measurable_chartField k mh
      have hGood : ∀ᵐ ω ∂P[|meetSet d], N5_3Fin.Good (B ω) := by
        have h3 := ae_miss hk hlb hcb
        rw [← N15_6.paired_fst hk.1 hlb.1, ← (hB h0).2] at h3
        exact (ae_of_ae_map (hB h0).1 (ae_of_ae_map measurable_fst.aemeasurable h3)).mono fun _ h => h.1
      obtain ⟨q1, q2⟩ := pocket_prod ⟨hk.1, hk.2.le⟩ hm hb0 (hC h0) (h2.mono fun _ h => h.1) hGood
      obtain ⟨Φ, hΦ, hΦe⟩ := exists_markField k e
      obtain ⟨G, hG, -, -, hGe⟩ := N37_3Kl.exists_graph1 hk.1 hr1.1
      set f : Ω → HField := fun ω => markField k e (A ω, shift (hd.chartField k h ω) (θ * chi k)) with hf
      have hfm : AEMeasurable f (P[|meetSet d]) := measurable_snd.comp_aemeasurable q1
      -- the first line and the field of the pocket are read from the chart field
      let g : HField → Curve × HField := fun T =>
        (graphPath k wa (shift T cA), Φ (graphPath k wa (shift T cA), shift T (θ * chi k)))
      have hsh : ∀ c : ℝ, Measurable fun T : HField => shift T c := fun c => by
        have he : (fun g : HField => shift g c) = fun g => Exist.flowField 0 c g := by
          funext g; exact (ExtWangWuLevel.flowField_eq_shift _ g).symm
        rw [he]
        exact Exist.measurable_flowField 0 _
      have hg : Measurable g := by
        have h3 : Measurable fun T : HField => graphPath k wa (shift T cA) :=
          (N15_6.fieldGraph_graphPath hk.1 hla.1).1.comp (hsh cA)
        exact h3.prodMk (hΦ.comp (h3.prodMk (hsh _)))
      have hge : (fun ω => g (hd.chartField k h ω)) =ᵐ[P[|meetSet d]] fun ω => (A ω, f ω) := by
        filter_upwards [N6_3Fin.ae_graph hk.1 hla.1 (hA h0), h2] with ω h3 h4
        show (graphPath k wa _, Φ (graphPath k wa _, _)) = _
        rw [h3, hΦe _ h4.1]
      have i1 : IndepFun r (fun ω => (A ω, f ω)) (P[|meetSet d]) :=
        ((hind h0).comp measurable_id hg).congr (ae_eq_refl _) hge
      have i2 : IndepFun A (fun ω => (markPath e (A ω, B ω), f ω)) (P[|meetSet d]) := by
        refine (indepFun_iff_map_prod_eq_prod_map_map hAm q1).2 ?_
        have hpp : IsProbabilityMeasure (paired k (Word.one e.opp 0 m)) := N4_5K.isProb_paired ⟨hk.1, hk.2.le⟩ hr1
        rw [q2]
        congr 1
        have h3 := congrArg Measure.snd q2
        have hpr : IsProbabilityMeasure ((P[|meetSet d]).map A) := (Measure.isProbabilityMeasure_map_iff hAm).2 inferInstance
        rw [Measure.snd_prod, Measure.snd, AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable
          (hAm.prodMk q1)] at h3
        exact h3.symm
      have i3 : IndepFun (fun ω => (r ω, A ω)) f (P[|meetSet d]) :=
        indep_assoc (mr.mono_ac hac) hAm hfm i1 (i2.comp measurable_id measurable_snd)
      have h4 : ∀ᵐ ω ∂P[|meetSet d], G (f ω) = a ω := by
        rw [← h1.2] at hGe
        exact ae_of_ae_map h1.1 hGe
      have h5 : (fun ω => (G (f ω), f ω)) =ᵐ[P[|meetSet d]]
          fun ω => (a ω, coordField hWin (W ω) (α ω) (chi k) (shift (h ω) (θ * chi k))) := by
        filter_upwards [h4, hfld h0] with ω h5 h6
        exact Prod.ext h5 h6
      have h6 : (fun ω => (a ω, f ω)) =ᵐ[P[|meetSet d]]
          fun ω => (a ω, coordField hWin (W ω) (α ω) (chi k) (shift (h ω) (θ * chi k))) :=
        (hfld h0).mono fun ω h6 => Prod.ext rfl h6
      refine ⟨(mr.mono_ac hac).prodMk hAm, h1.1.congr h6, ?_, by rw [← Measure.map_congr h6]; exact h1.2⟩
      exact (i3.comp measurable_id (hG.prodMk measurable_id)).congr (ae_eq_refl _) h5
  refine ⟨hL.1, fun z hz => ?_, fun v => ?_, ?_, hL.2.1, hL.2.2⟩
  · exact mF₀ (fun c => fullCoord e c z) (meas_fullCoord e z) fun c => (full_facts k e c).2.2.1 hz
  · exact (cF₀ v.1).comp (full_facts k e v.2).1.continuousOn (full_facts k e v.2).2.2.1
  · refine ae_restrict_of_ae (eF.mono fun ω h1 => ⟨?_, ?_⟩)
    · funext z
      show (d.chart ω).2.1 _ = _
      rw [h1]
    · funext z
      show backArg d ω _ + _ = _
      rw [eb]

end IGBlueprint.Lib.N28_2P2
