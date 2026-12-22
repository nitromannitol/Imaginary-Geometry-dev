import IGBlueprint.Lib.N4_5ConditionalAll
import IGBlueprint.Lib.N4_3Start
import IGBlueprint.Lib.N4_3Rep

/-!
# Node 6.3, final assembly: the conditional field in every pocket of a completed chord

Node 4.5 gives the field given the chord in the eligible pockets. A chord of a word that is not
legal but reaches `pole` has a last pocket that is not eligible by the letter of `Pocket.eligible`.
The frozen value of node 4.5 (`N4_5ZL.frozen_good`) covers it, since the lifetime is infinite, and
the argument of `N4_5ConditionalAll.C2` applies to it one pocket at a time
(IG.tex 2394: "also on completion by avoidance").

* **`completed_pocket`**: for every ready word and almost every chord `c` ending at `pole`, the
  field given `c` is in every pocket of `c` the free field with the pocket heights.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N6_3Fin

open IGBlueprint IGBlueprint.Lib.N4_5J IGBlueprint.Lib.N4_5L
open IGBlueprint.Lib.N4_5ZR IGBlueprint.Lib.N4_5ZQ IGBlueprint.Lib.N4_5K
open IGBlueprint.Lib.N4_5ClosingMean IGBlueprint.Lib.N4_5MeanObserve IGBlueprint.Lib.N4_5ZE
open IGBlueprint.Lib.N4_5MeanAtTime IGBlueprint.Lib.N4_5KernelMean

/-- The path of a generated stage ends at its end point. -/
theorem path_finish_eq {a : Stage} (hg : a.generated) : a.path.finish = a.endPoint := by
  have hpath : a.path = Curve.ofRaw (N1_1.rawOf (N4_3Start.fromTime_continuousOn hg)) :=
    N1_1.ofFun_eq_rawOf _
  rw [hpath, N4_3Rep.finish_ofRaw]
  show a.fromTime 1 = _
  exact ite_eq_right (lt_irrefl _)

/-- The closing time of a pocket of the flow chain is the censored swallowing time of its
points (`N4_5ClosingMean.closing_eq` without eligibility). -/
theorem closing_eq_good {k : ℝ} {w : Word} {a : Stage} {p : Pocket}
    (ha : a.generated) (hs : N2_8.SimpleStage a) (hp : p.ofChord a.path)
    (hG : N4_5ZF.Good a p) (hF : N4_5ZL.Frozen k w a p) {z : ℂ}
    (hz : z ∈ points p.dom) : closing a z = closeTime a p := by
  have hH : z ∈ QuantumZipper.H := (pocket_sub_offTr hp hz).1
  have hs₁ : closeTime a p ≤ QuantumZipper.swallowTime (fun s : ℝ => a.W s.toNNReal) z := by
    refine ENNReal.le_of_forall_nnreal_lt fun t ht => ?_
    have hd := N4_5ZM.disjoint_hull hp hF ht
    have hn : z ∉ QuantumZipper.fwdHull (fun s : ℝ => a.W s.toNNReal) (t : ℝ) :=
      fun h => Set.disjoint_left.1 hd hz h
    have hi : ENNReal.ofReal (t : ℝ) < QuantumZipper.swallowTime (fun s : ℝ => a.W s.toNNReal) z :=
      lt_of_not_ge fun h => hn ⟨hH, h⟩
    rw [ENNReal.ofReal_coe_nnreal] at hi
    exact hi.le
  refine le_antisymm ?_ (le_min hF.1 hs₁)
  rcases hF.1.eq_or_lt with he | he
  · exact (min_le_left _ _).trans_eq he.symm
  · have h := (pocket_sub_hull ha hs hp hG he hz).2
    rw [ENNReal.ofReal_coe_nnreal, ENNReal.coe_toNNReal (ne_top_of_lt he)] at h
    exact (min_le_right _ _).trans h

/-- Countably many connected compact sets suffice for the mean identity of a fixed test in every
pocket. -/
theorem mean_of_compacts' {k : ℝ} {w : Word} [IsFiniteMeasure (paired k w)]
    (C : Curve → Prop) (Φ : HTest)
    (h : ∀ s : Finset (ℚ × ℚ × ℚ), tsupport Φ ⊆ Kc s → Kc s ⊆ H → IsPreconnected (Kc s) →
      (Kc s).Nonempty → ∀ᵐ c ∂(paired k w).map Prod.fst, C c → ∀ p : Pocket, p.ofChord c →
        Kc s ⊆ points p.dom → ∀ m, PointMean k w p m → kernelMean k w Φ c = ∫ z, m z * Φ z) :
    ∀ᵐ c ∂(paired k w).map Prod.fst, C c → ∀ p : Pocket, p.ofChord c →
      tsupport Φ ⊆ points p.dom → ∀ m, PointMean k w p m →
        kernelMean k w Φ c = ∫ z, m z * Φ z := by
  have hall : ∀ s : Finset (ℚ × ℚ × ℚ), ∀ᵐ c ∂(paired k w).map Prod.fst, tsupport Φ ⊆ Kc s →
      Kc s ⊆ H → IsPreconnected (Kc s) → (Kc s).Nonempty → C c →
      ∀ p : Pocket, p.ofChord c → Kc s ⊆ points p.dom → ∀ m, PointMean k w p m →
        kernelMean k w Φ c = ∫ z, m z * Φ z := fun s => by
    by_cases hs : tsupport Φ ⊆ Kc s ∧ Kc s ⊆ H ∧ IsPreconnected (Kc s) ∧ (Kc s).Nonempty
    · filter_upwards [h s hs.1 hs.2.1 hs.2.2.1 hs.2.2.2] with c hc _ _ _ _ using hc
    · exact ae_of_all _ fun c h1 h2 h3 h4 => absurd ⟨h1, h2, h3, h4⟩ hs
  filter_upwards [ae_all_iff.2 hall] with c hc hC p hp hΦ
  obtain ⟨z, hz, e⟩ := hp.2.2.2.1
  have hpo : IsOpen (points p.dom) := p.dom.isOpen
  have hpc : IsPreconnected (points p.dom) := e ▸ isPreconnected_connectedComponentIn
  have hzp : z ∈ points p.dom := e ▸ mem_connectedComponentIn hz
  have hpH : points p.dom ⊆ H := e ▸ (connectedComponentIn_subset _ _).trans sdiff_subset
  obtain ⟨s, hKs, hsp, hsc, hzs⟩ := exists_Kc hpo hpc hzp Φ.hasCompactSupport hΦ
  exact hc s hKs (hsp.trans hpH) hsc ⟨z, hzs⟩ hC p hp hsp

/-- The free field of one pocket from the field off the trace. -/
theorem pocket_gff {k : ℝ} {w : Word} {c : Curve} {p : Pocket} {μ : Measure HField} {m : ℂ → ℝ}
    (hp : p.ofChord c) (hm : PointMean k w p m)
    (hG : LQGMetric.IsZBGFFProcess p.dom (offProc p.dom m) μ) :
    InteractingSLE.IsGFFWithBoundaryData μ (p.inPocket k) (p.pocketHeights w k) (p.changes w) := by
  have hc := pc_conformal hp
  have hUH : p.dom ≤ hWin := fun z hz => (pocket_sub_offTr hp hz).1
  have hdU : (pc p).dom ≤ p.dom := fun z hz => by
    have h : z ∈ ((pc p).dom : Set ℂ) := hz
    rw [coe_pc_dom hp] at h
    exact h
  have hsplit : IsOpen ((p.dom : Set ℂ) \ (pc p).dom) := by
    have e : ((p.dom : Set ℂ) \ (pc p).dom) = ∅ := by
      rw [coe_pc_dom hp]
      exact Set.sdiff_self
    rw [e]
    exact isOpen_empty
  refine ⟨?_, fun u₀ hu₀ => ?_⟩
  · have e : p.inPocket k = InteractingSLE.Chart.chartTransport hc 1 0 (-chi k) := funext fun h =>
      pullAdd_eq_pchart hc (pocket_facts hp).2.2.1 (pocket_facts hp).2.2.2.2 (chi k) h
    rw [e]
    exact InteractingSLE.Chart.measurable_chartTransport hc 1 0 (-chi k)
  · have hz := zbgff_pull hc hdU hsplit hG
    convert hz using 2 with φ
    funext h
    rw [inPocket_eq, pull_apply hc (pocket_facts hp).2.2.1 (pocket_facts hp).2.2.2.2
      hdU hUH (chi k) m h φ, pocketMean_of_point hp hm u₀ hu₀ φ]
    ring

section Transfer

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {w : Word} {P : Measure Ω}
  {F : Filtration ℝ≥0 mΩ} {X : Ω → Stage} {B : ℝ≥0 → Ω → ℝ} {h : Ω → HField}
  {k : ℝ} [IsFiniteMeasure (paired k w)]

/-- For a fixed connected compact set, all pockets of a completed path containing that set have
the required kernel mean for tests supported in it. -/
theorem ae_mean_conn (hk : ordinary k) (hw : w.ready)
    (hC : SignedCoupling k w P F X B h) (hXm : Measurable X)
    (hfg : ∀ᵐ ω ∂P, (X ω).toDrive.frozen w ∧ (X ω).generated) (r : RecordedDrive w X)
    {S : ℕ → Ω → ℝ≥0∞} (hS : ∀ n, IsStoppingTime (driveInfo P w X r) (S n))
    (hmono : ∀ n, S n ≤ S (n + 1)) (hSl : ∀ n, ∀ᵐ ω ∂P, S n ω < (X ω).life)
    (hSt : ∀ᵐ ω ∂P, Tendsto (fun n => S n ω) atTop (𝓝 (X ω).life))
    {Z : Ω → Curve} (hZA : Measurable[⨆ n, (hS n).measurableSpace] Z)
    (hZe : ∀ᵐ ω ∂P, Z ω = (X ω).path)
    (hPair : P.map (fun ω => (Z ω, h ω)) = paired k w)
    {G : Curve → Stage} (hGm : Measurable G) (hGZ : X =ᵐ[P] G ∘ Z)
    (hGa : ∀ᵐ c ∂(paired k w).map Prod.fst, (G c).path = c ∧ (G c).toDrive.frozen w ∧
      (G c).generated ∧ N2_8.SimpleStage (G c) ∧ (G c).W 0 = 0 ∧
      (G c).toDrive.transports w ∧ (w.legal → (G c).life = ⊤))
    (Φ : HTest) {K : Set ℂ} (hK : IsCompact K) (hKp : IsPreconnected K) (hKH : K ⊆ H)
    {z₀ : ℂ} (hz₀ : z₀ ∈ K) (hΦ : tsupport Φ ⊆ K) :
    ∀ᵐ c ∂(paired k w).map Prod.fst, (G c).life = ⊤ → ∀ p : Pocket, p.ofChord c →
      K ⊆ points p.dom → ∀ m, PointMean k w p m → kernelMean k w Φ c = ∫ z, m z * Φ z := by
  have : IsProbabilityMeasure P := hC.1
  have hle : (⨆ n, (hS n).measurableSpace) ≤ mΩ := iSup_le fun n => (hS n).measurableSpace_le
  have hZm := hZA.mono hle le_rfl
  have hhm := hC.2.1.2.1
  have hZlaw : P.map Z = (paired k w).map Prod.fst := by
    rw [← hPair, Measure.map_map measurable_fst (hZm.prodMk hhm)]
    rfl
  have hFD := N4_5EndChord.driveInfo_le_chord_null hXm r hZm hGm hGZ
  obtain ⟨τ, hτ, hτlim, hlimit⟩ := N4_5CompactMeanLimit.exists_compact_mean_limit hk hw hC hXm hfg r
    hS hmono hSl hSt Φ hK hKp hKH hz₀ hΦ
  choose TS hTS hTSe using fun n => N4_5StopRead.exists_stop_read hFD (hS n)
  choose Tτ hTτ hTτe using fun n => N4_5StopRead.exists_stop_read hFD (hτ n)
  let C : Curve → ℝ≥0∞ := fun c => closeObs (z₀, G c)
  have hCm : Measurable C := measurable_closeObs.comp (measurable_const.prodMk hGm)
  let U : ℕ → Curve → ℝ≥0∞ := fun n c =>
    if C c < (G c).life then Tτ n c else TS n c
  have hUm (n : ℕ) : Measurable (U n) := Measurable.ite
    (measurableSet_lt hCm ((N2_3.measurable_drive_life.comp N2_3.measurable_toDrive).comp hGm))
    (hTτ n) (hTS n)
  let A : ℕ → Curve → ℝ := fun n c => pairAtTime k w Φ (G c, (U n c).toNNReal)
  have hAm (n : ℕ) : Measurable (A n) := (measurable_pairAtTime k w Φ).comp
    (hGm.prodMk (ENNReal.measurable_toNNReal.comp (hUm n)))
  have hUae : ∀ᵐ ω ∂P, C (Z ω) = closing (X ω) z₀ ∧ ∀ n, U n (Z ω) =
      if closing (X ω) z₀ < (X ω).life then τ n ω else S n ω := by
    filter_upwards [hfg, hGZ, ae_all_iff.2 hTSe, ae_all_iff.2 hTτe] with ω hf he hs ht
    change X ω = G (Z ω) at he
    have hCeq : C (Z ω) = closing (X ω) z₀ := by
      change closeObs (z₀, G (Z ω)) = _
      rw [← he, closeObs_eq hf.1.1 (hKH hz₀)]
    exact ⟨hCeq, fun n => by simp only [U, hCeq, ← he, hs n, ht n]⟩
  have hULim : ∀ᵐ c ∂(paired k w).map Prod.fst,
      (∀ n, U n c < C c) ∧ Tendsto (fun n => U n c) atTop (𝓝 (C c)) := by
    rw [← hZlaw]
    have hm : MeasurableSet {c | (∀ n, U n c < C c) ∧
        Tendsto (fun n => U n c) atTop (𝓝 (C c))} := by
      rw [ofPred_and, ofPred_forall]
      exact (MeasurableSet.iInter fun n => measurableSet_lt (hUm n) hCm).inter
        (measurableSet_tendsto_fun (l := atTop) hUm hCm)
    refine (ae_map_iff hZm.aemeasurable hm).2 ?_
    filter_upwards [hUae, hτlim, ae_all_iff.2 hSl, hSt] with ω hU hτ hSlt hSlimit
    by_cases hc : closing (X ω) z₀ < (X ω).life
    · simpa only [hU.1, hU.2, ite_eq_left hc] using hτ
    · have he : closing (X ω) z₀ = (X ω).life := le_antisymm (min_le_left _ _) (not_lt.1 hc)
      simpa only [hU.1, hU.2, ite_eq_right hc, he, lt_irrefl, ite_false] using And.intro hSlt hSlimit
  have hi := N4_5T.integrable_eval hC Φ
  have hJ := (N4_5EndChord.condExp_end_eq_chord hk hw hC hXm hfg r hS hZA hZe hi).trans
    (condExp_kernelMean hZm hhm hPair Φ hi)
  have hALim : ∀ᵐ c ∂(paired k w).map Prod.fst, K ⊆ (offTr c : Set ℂ) →
      Tendsto (fun n => A n c) atTop (𝓝 (kernelMean k w Φ c)) := by
    rw [← hZlaw]
    have hm : MeasurableSet {c : Curve | K ⊆ (offTr c : Set ℂ) →
        Tendsto (fun n => A n c) atTop (𝓝 (kernelMean k w Φ c))} := by
      have e : {c : Curve | K ⊆ (offTr c : Set ℂ) → Tendsto (fun n => A n c) atTop
          (𝓝 (kernelMean k w Φ c))} = {c | K ⊆ (offTr c : Set ℂ)}ᶜ ∪
          {c | Tendsto (fun n => A n c) atTop (𝓝 (kernelMean k w Φ c))} := by
        ext c; simp only [mem_ofPred_eq, mem_union, mem_compl_iff, imp_iff_not_or]
      rw [e]
      exact (N4_5ZV.measurableSet_compact_subset_offTr hK).compl.union
        (measurableSet_tendsto_fun (l := atTop) hAm (measurable_kernelMean Φ))
    refine (ae_map_iff hZm.aemeasurable hm).2 ?_
    filter_upwards [hlimit, hZe, hGZ, hUae, hJ] with ω hl he hg hU hj hKT
    have hKT' : K ⊆ H \ (X ω).path.finiteTrace := by rwa [← he]
    have h := hl hKT'
    rw [hj] at h
    refine h.congr fun n => ?_
    change X ω = G (Z ω) at hg
    simp only [A, hU.2, ← hg]
  filter_upwards [hGa, hULim, hALim] with c hGa hU hA hlt p hp hKp' m hm
  obtain ⟨hpath, hf, hg, hs, hW0, htr, hl⟩ := hGa
  have hp' : p.ofChord (G c).path := by rwa [hpath]
  have hgood : N4_5ZF.Good (G c) p := Or.inl (Or.inl hlt)
  have hF := N4_5ZL.frozen_good k w hg hf hs hW0 htr hp' hgood
  have hc : C c = closeTime (G c) p := by
    change closeObs (z₀, G c) = _
    rw [closeObs_eq hf.1 (hKH hz₀), closing_eq_good hg hs hp' hgood hF (hKp' hz₀)]
  have hU' (n : ℕ) : U n c < closeTime (G c) p := hc ▸ hU.1 n
  have hseq : Tendsto (fun n => (U n c).toNNReal) atTop
      (Filter.comap (fun s : ℝ≥0 => (s : ℝ≥0∞)) (𝓝[<] closeTime (G c) p)) := by
    rw [tendsto_comap_iff]
    have e : ((fun s : ℝ≥0 => (s : ℝ≥0∞)) ∘ fun n => (U n c).toNNReal) = fun n => U n c :=
      funext fun n => ENNReal.coe_toNNReal (ne_top_of_lt (hU' n))
    rw [e]
    exact tendsto_nhdsWithin_iff.2 ⟨hc ▸ hU.2, Eventually.of_forall hU'⟩
  have hlim := N4_5ZM.tendsto_pair_frozen k w (hf.1.comp continuous_real_toNNReal)
    hW0 hp' hF hm Φ (hΦ.trans hKp')
  have hfin : Tendsto (fun n => A n c) atTop (𝓝 (∫ z, m z * Φ z)) := by
    refine (hlim.comp hseq).congr fun n => ?_
    have ht : ((U n c).toNNReal : ℝ≥0∞) < closeTime (G c) p := by
      rw [ENNReal.coe_toNNReal (ne_top_of_lt (hU' n))]
      exact hU' n
    have hd := (N4_5ZM.disjoint_hull hp' hF ht).mono_left (hΦ.trans hKp')
    exact (pairAtTime_eq hf htr (ht.trans_le hF.1) Φ hd).symm
  exact tendsto_nhds_unique (hA (hKp'.trans (pocket_sub_offTr hp))) hfin

end Transfer

open InteractingSLE.Certify2426 in
/-- **The field given a completed chord, in every pocket.** -/
theorem completed_pocket {k : ℝ} {w : Word} (hk : ordinary k) (hw : w.ready)
    [IsFiniteMeasure (paired k w)] :
    ∀ᵐ c ∂(paired k w).map Prod.fst, c.finish = pole → ∀ p : Pocket, p.ofChord c →
      InteractingSLE.IsGFFWithBoundaryData ((paired k w).condKernel c) (p.inPocket k)
        (p.pocketHeights w k) (p.changes w) := by
  have : IsProbabilityMeasure (paired k w) := isProb_paired hk hw
  obtain ⟨e, X, h, ⟨hXm, ⟨F, B, hSC⟩, hfg⟩, -, hlaw⟩ : IsCoupledLaw k w (coupled k w) :=
    Classical.epsilon_spec (n2_3.1 k hk.1 w hw.1).1.exists
  have : IsProbabilityMeasure e.law := hSC.1
  have hhm := hSC.2.1.2.1
  obtain ⟨-, r, hann, hstop⟩ := n2_2 k w hk.1 hw.1 e.law F X B h hSC
  obtain ⟨R, hR, hRae⟩ := hann hw
  let S := runMax R
  have hS := runMax_stop hR
  have hmono := runMax_le_succ R
  have hSl : ∀ n, ∀ᵐ ω ∂e.law, S n ω < (X ω).life := fun n => by
    filter_upwards [hRae] with ω hω
    exact runMax_lt (fun j => (hω.2.1 j).1) n
  have hSt : ∀ᵐ ω ∂e.law, Tendsto (fun n => S n ω) atTop (𝓝 (X ω).life) := by
    filter_upwards [hRae] with ω hω
    have he : (fun n => S n ω) = fun n => R n ω := funext (runMax_eq hω.1)
    rw [he]
    exact hω.2.2
  have hA : ∀ n, ∃ Mn : e.space → HField, GreenGiven e.law (hS n).measurableSpace h Mn
      fun ω => offAt (X ω) (S n ω) := fun n => by
    obtain ⟨-, -, -, Mn, hG, -⟩ := hstop (S n) (hS n) (hSl n)
    exact ⟨Mn, hG⟩
  choose Mn hG using hA
  obtain ⟨Z, hZA, hZe⟩ := N4_5N.exists_path_measurable hSC hXm hfg r S hS hmono hSl hSt
  have hle : (⨆ n, (hS n).measurableSpace) ≤ e.sigma := iSup_le fun n => (hS n).measurableSpace_le
  have hZm : Measurable Z := hZA.mono hle le_rfl
  have hPair : e.law.map (fun ω => (Z ω, h ω)) = paired k w := by
    have ha := aem_pair hk.1 hw.1
    rw [← hlaw] at ha
    unfold paired
    rw [← hlaw, AEMeasurable.map_map_of_aemeasurable ha (hXm.prodMk hhm).aemeasurable]
    apply Measure.map_congr
    filter_upwards [hZe] with ω hω
    simp only [Function.comp_apply, hω]
  have hZlaw : e.law.map Z = (paired k w).map Prod.fst := by
    rw [← hPair, Measure.map_map measurable_fst (hZm.prodMk hhm)]
    rfl
  obtain ⟨G, hGm, hGmap, hGa⟩ := N4_5ObservableMean.exists_stage_reader hk hw
  rw [← N4_5ZT.paired_fst hk.1 hw.1] at hGa
  have hGsample := ae_of_ae_map hZm.aemeasurable (hZlaw.symm ▸ hGa)
  have hXlaw := N4_5ZN.map_stageLaw hk.1 hw.1 hSC hXm hfg
  have hsimple := n2_8 k w hk hw
  rw [← hXlaw] at hsimple
  have htr := N2_1.ae_reciprocal_transports (X := Stage.toDrive ∘ X) (F := F) (B := B) ⟨hSC.1, hSC.2.1.1⟩
  have hGZ : X =ᵐ[e.law] G ∘ Z := by
    filter_upwards [hGsample, hfg, hSC.2.1.1.2.2.2.2, ae_of_ae_map hXm.aemeasurable hsimple,
      htr, hZe, hSl 0] with ω hGω hfgω hinit hs htr he hpos
    obtain ⟨hp, hf, hg, hsG, hW0, htrG, hl⟩ := hGω
    have he' : (X ω).path = (G (Z ω)).path := he.symm.trans hp.symm
    have hlife := (N4_5CapacityRead.life_eta_eq_of_path_eq hfgω.2 hg hs.1 hsG.1 hfgω.1.1 hf.1
      hinit.1 hW0 he').1
    have hposG : (0 : ℝ≥0∞) < (G (Z ω)).life := hlife ▸ (bot_le.trans_lt hpos)
    have hregX : N2_3.Regular w (X ω) := ⟨hfgω.1, hfgω.2, hinit.1, hinit.2.1, hinit.2.2.1⟩
    have hregG : N2_3.Regular w (G (Z ω)) := by
      refine ⟨hf, hg, hW0, ?_, ?_⟩
      · intro i
        obtain ⟨v, hv, heq⟩ := (htrG 0 (by simpa only [ENNReal.coe_zero] using hposG)).1 i
        exact (heq ⟨le_rfl, le_rfl⟩).trans (IsLeftForceImage.apply_zero hv)
      · intro j
        obtain ⟨v, hv, heq⟩ := (htrG 0 (by simpa only [ENNReal.coe_zero] using hposG)).2 j
        exact (heq ⟨le_rfl, le_rfl⟩).trans (IsRightForceImage.apply_zero hv)
    exact N4_5CapacityRead.stage_eq_of_path_eq hregX hregG hs hsG htr.2 htrG he'
  have hmean (Φ : HTest) : ∀ᵐ c ∂(paired k w).map Prod.fst, (G c).life = ⊤ → ∀ p : Pocket,
      p.ofChord c → tsupport Φ ⊆ points p.dom → ∀ m, PointMean k w p m →
        kernelMean k w Φ c = ∫ z, m z * Φ z := by
    refine mean_of_compacts' (fun c => (G c).life = ⊤) Φ fun s hΦ hH hc ⟨z, hz⟩ => ?_
    exact ae_mean_conn hk hw hSC hXm hfg r hS hmono hSl hSt hZA hZe hPair hGm hGZ hGa
      Φ (isCompact_Kc s) hc hH hz hΦ
  have hint (Φ : HTest) : ∀ᵐ c ∂(paired k w).map Prod.fst,
      Integrable (fun u : HField => u Φ) ((paired k w).condKernel c) := by
    have hm : Measurable (fun p : Curve × HField => p.2 Φ) :=
      (LQGMetric.measurable_distOn_apply Φ).comp measurable_snd
    have hi : Integrable (fun p : Curve × HField => p.2 Φ) (paired k w) := by
      rw [← hPair, integrable_map_measure hm.aestronglyMeasurable (hZm.prodMk hhm).aemeasurable]
      exact N4_5T.integrable_eval hSC Φ
    exact hi.condKernel_ae
  have hchar (Φ : HTest) : ∀ᵐ c ∂(paired k w).map Prod.fst,
      ∫ u, cis (u Φ) ∂(paired k w).condKernel c =
        charGaussian (kernelMean k w Φ c) (QuantumZipper.zeroGFFTestCov (offTr c) Φ Φ) := by
    let f : HField → ℂ := fun u => cis (u Φ)
    have hf : Measurable f := by
      convert measurable_cexp Φ using 1
      funext u
      simp [f, cis, mul_comm]
    have hfi : Integrable (f ∘ h) e.law := Integrable.of_bound (hf.comp hhm).aestronglyMeasurable 1
      (Eventually.of_forall fun ω => norm_cis_le (h ω Φ))
    have hi := N4_5T.integrable_eval hSC Φ
    have hce := N4_5EndChord.condExp_end_eq_chord hk hw hSC hXm hfg r hS hZA hZe hfi
    have hJ := (N4_5EndChord.condExp_end_eq_chord hk hw hSC hXm hfg r hS hZA hZe hi).trans
      (condExp_kernelMean hZm hhm hPair Φ hi)
    have hK := condExp_ae_eq_integral_condDistrib hZm hhm.aemeasurable hf.stronglyMeasurable hfi
    have hKD (μ ν : Measure (Curve × HField)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
        (e : μ = ν) : μ.condKernel = ν.condKernel := by subst ν; rfl
    have heK : condDistrib h Z e.law = (paired k w).condKernel := by
      rw [condDistrib]
      exact hKD _ _ hPair
    rw [heK] at hK
    have hχ := condChar_end hSC hfg r hS hmono hSl hSt hG Φ
    rw [← hZlaw]
    refine (ae_map_iff hZm.aemeasurable (measurableSet_eq_fun
      (hf.stronglyMeasurable.integral_kernel (κ := (paired k w).condKernel)).measurable
      (continuous_charGaussian.measurable.comp ((measurable_kernelMean Φ).prodMk
        (N4_5M.measurable_cov_offTr Φ Φ))))).2 ?_
    filter_upwards [hce.trans hK, hχ, hJ, hZe] with ω h1 h2 h3 he
    exact h1.symm.trans (h2.trans (by rw [h3, ← he]; rfl))
  have hall := ae_all_iff.2 fun s => ae_all_iff.2 fun j => (hchar (ψt s j)).and (hmean (ψt s j))
  filter_upwards [hall, hGa] with c hc hGc hfin p hp
  have hlt : (G c).life = ⊤ := by
    by_contra hne
    have h1 := path_finish_eq hGc.2.2.1
    rw [hGc.1, hfin, Stage.endPoint, ite_eq_right hne] at h1
    exact OnePoint.coe_ne_infty _ h1.symm
  obtain ⟨m, hm⟩ := N4_5PointMean.exists_pointMean hp k w
  have hsub : (p.dom : Set ℂ) ⊆ offTr c := pocket_sub_offTr hp
  have hG' := zbgff_of_char (U := offTr c) (W := p.dom) (offTr_sub c) hsub
    (isOpen_diff_comp (offTr c).isOpen hp.2.2.2.1)
    ((N4_5PointMean.continuousOn_pointMean hp hm).locallyIntegrableOn p.dom.isOpen.measurableSet)
    (μ := (paired k w).condKernel c) fun s j hs => by
      have h1 := hc s j
      rw [gCF_eq, ← h1.2 hlt p hp ((tsupport_ψt s j).trans hs) m hm]
      simpa only [cis, mul_comm] using h1.1
  exact pocket_gff hp hm hG'

end IGBlueprint.Lib.N6_3Fin

