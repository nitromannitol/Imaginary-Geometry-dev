import IGBlueprint.Lib.N36_3CutCore
import IGBlueprint.Lib.N27_1DiskCongr
import IGBlueprint.Lib.N36_3CutLevel
import IGBlueprint.Lib.N36_3Level
import IGBlueprint.Lib.N36_3CutSeeds
import IGBlueprint.Lib.N36_3CutValid
import IGBlueprint.Lib.N36_3CutSep
import IGBlueprint.Lib.N35_3Transfer

/-!
# Node 36.3: the restart at the cut

The level of the cut, the new probes and the chart are chosen here, and the conditions of
`CutMatchAt` are proved from the two cases of a probe: probe `0` and the others. The agreement
of pairs of probes is a hypothesis.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N36_3

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_1Pair IGBlueprint.Lib.OneStrong
open IGBlueprint.Lib.N33_1Fin IGBlueprint.Lib.N35_3 IGBlueprint.Lib.N35_3.Reb

theorem measurableSet_inHalfSeeds : MeasurableSet {y : SeedList | inHalf y} := by
  have hH : IsOpen H := isOpen_lt continuous_const Complex.continuous_im
  set s : Set ℂ := H ∩ range (TopologicalSpace.denseSeq ℂ) with hs
  have hsc : s.Countable := (countable_range _).mono inter_subset_right
  have hHs : H ⊆ closure s := (TopologicalSpace.denseRange_denseSeq ℂ).open_subset_closure_inter hH
  have e : {y : SeedList | inHalf y} =
      (⋂ q, {y : SeedList | y q ∈ H}) ∩
      (⋂ d ∈ s, ⋂ k : ℕ, ⋃ q, {y : SeedList | dist d (y q) < 1 / ((k : ℝ) + 1)}) ∩
      (⋂ p, ⋂ q, ⋂ (_ : p ≠ q), {y : SeedList | y p = y q}ᶜ) := by
    ext y
    have h1 : range y ⊆ H ↔ ∀ q, y q ∈ H := range_subset_iff
    have h2 : H ⊆ closure (range y) ↔
        ∀ d ∈ s, ∀ k : ℕ, ∃ q, dist d (y q) < 1 / ((k : ℝ) + 1) := by
      constructor
      · intro h d hd k
        obtain ⟨_, ⟨q, rfl⟩, hq⟩ := Metric.mem_closure_iff.1 (h hd.1)
          (1 / ((k : ℝ) + 1)) (by positivity)
        exact ⟨q, hq⟩
      · intro h
        refine hHs.trans (closure_minimal (fun d hd => ?_) isClosed_closure)
        refine Metric.mem_closure_iff.2 fun ε hε => ?_
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
        obtain ⟨q, hq⟩ := h d hd k
        exact ⟨y q, mem_range_self q, hq.trans hk⟩
    have h3 : Function.Injective y ↔ ∀ p q, p ≠ q → ¬ y p = y q :=
      ⟨fun h p q hpq e => hpq (h e), fun h p q e => by_contra fun hpq => h p q hpq e⟩
    show (range y ⊆ H ∧ H ⊆ closure (range y)) ∧ Function.Injective y ↔ _
    rw [h1, h2, h3]
    simp only [mem_inter_iff, mem_iInter, mem_iUnion, mem_compl_iff, mem_setOf_eq]
  rw [e]
  refine (MeasurableSet.inter (MeasurableSet.inter ?_ ?_) ?_)
  · exact MeasurableSet.iInter fun q => hH.measurableSet.preimage (measurable_pi_apply q)
  · refine MeasurableSet.biInter hsc fun d _ => MeasurableSet.iInter fun k =>
      MeasurableSet.iUnion fun q => ?_
    exact measurableSet_lt (measurable_const.dist (measurable_pi_apply q)) measurable_const
  · exact MeasurableSet.iInter fun p => MeasurableSet.iInter fun q => MeasurableSet.iInter fun _ =>
      (measurableSet_eq_fun (measurable_pi_apply p) (measurable_pi_apply q)).compl

/-- Strong Markov at the cut, coordinate change and target change, given the agreement of the
pairs of probes. -/
theorem cut_restart_of_pairs {K : ℝ} (hK : narrow K) {z : ℕ → ℂ} (hz : inHalf z) (n : ℕ)
    (hPA : ∀ m, z m ≠ z 0 → ∀ᵐ h ∂(cleWord K).field K,
      PairAgree K (cleWord K) 2 h (z 0) (z m)) :
    ∃ (b : ℝ) (R : Type) (_ : MeasurableSpace R) (E : HField → R) (T : HField → HField)
      (Y : R → SeedList) (Φ : R → Sph → Sph),
      b ∈ Ioo (1/((n:ℝ)+2)) (1/((n:ℝ)+1)) ∧
      AEMeasurable E ((cleWord K).field K) ∧ AEMeasurable T ((cleWord K).field K) ∧ Measurable Y ∧
      ((cleWord K).field K).map (fun h => (E h, T h)) =
        (((cleWord K).field K).map E).prod (Word.bare.field K) ∧
      (∀ᵐ r ∂((cleWord K).field K).map E, inHalf (Y r)) ∧
      ∀ᵐ h ∂(cleWord K).field K,
        ContinuousOn (Φ (E h)) (closure half) ∧
        MapsTo (Φ (E h)) (closure half) (closure half) ∧
        InjOn (Φ (E h)) half ∧
        (∀ x ∈ closure half \ half, Φ (E h) x ∉ Φ (E h) '' half) ∧
        gapAt (radialTarget K (cleWord K) (z 0) h) 2 (levelTime K z h b) = b ∧
        0 < levelTime K z h b ∧ levelTime K z h b ≤ cutTime K z h n ∧
        (∀ q, (radialTarget K (cleWord K) (z q) h).life = ⊤ ∧
          (radialTarget K (cleWord K) (z q) h).valid) ∧
        (∀ q, (radialTarget K .bare (Y (E h) q) (T h)).life = ⊤ ∧
          (radialTarget K .bare (Y (E h) q) (T h)).valid) ∧
        CutMatchAt K z h (levelTime K z h b) (T h) (Φ (E h)) (Y (E h)) := by
  have hK4 : 4 < K := hK.1
  have hK0 : 0 < K := by linarith
  have hu (q : ℕ) : z q ∈ H := hz.1.1 (mem_range_self _)
  have hint (q : ℕ) := N35_3.interiorGraph_of_branching hK4 (cle_branching K hK4) (hu q)
  set μc := (cleWord K).field K with hμc
  set a : ℕ → CircleWord := fun q => (cleWord K).circular K (z q) with hadef
  set C : ℕ → ℝ := fun q => (cleWord K).diskConstant K (z q) with hCdef
  set X : ℕ → HField → DiskPair := fun q h =>
    (radialTarget K (cleWord K) (z q) h, diskTargetField K (z q) h) with hXdef
  have ha (q : ℕ) : (a q).legal := (hint q).1
  have htot (q : ℕ) : -2 < (a q).total := by
    have e : (a q).total = K - 6 := (hint q).2.1
    rw [e]
    linarith
  have hXm (q : ℕ) : AEMeasurable (X q) μc := (hint q).2.2.2.2.1.1
  have hP (q : ℕ) : μc.map (X q) = diskK K 0 (C q) (a q) := (hint q).2.2.2.2.1.2
  have hcoup (q : ℕ) : (diskK K 0 (C q) (a q)).map Prod.fst = radial K 0 (a q) := by
    have h1 := diskK_fst K hK0 (a q) (ha q) (C q)
    rwa [zero_div] at h1
  have todk (q : ℕ) {p : DiskPair → Prop} (hp : ∀ᵐ x ∂diskK K 0 (C q) (a q), p x) :
      ∀ᵐ h ∂μc, p (X q h) := by
    rw [← hP q] at hp
    exact ae_of_ae_map (hXm q) hp
  have torad (q : ℕ) {p : Radial → Prop} (hp : ∀ᵐ r ∂radial K 0 (a q), p r) :
      ∀ᵐ h ∂μc, p (X q h).1 := by
    rw [← hcoup q] at hp
    exact todk q (ae_of_ae_map measurable_fst.aemeasurable hp)
  have hlife (q : ℕ) : ∀ᵐ x ∂diskK K 0 (C q) (a q), x.1.life = ⊤ := by
    have hLm : MeasurableSet {x : DiskPair | x.1.life = ⊤} :=
      (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp
        RadTransfer.measurable_obs))).comp measurable_fst (measurableSet_singleton ⊤)
    rw [← hP q, ae_map_iff (hXm q) hLm]
    exact (hint q).2.2.2.2.2.mono fun h hh => hh.1
  have hlr (q : ℕ) : ∀ᵐ r ∂radial K 0 (a q), r.life = ⊤ := by
    have hLm : MeasurableSet {r : Radial | r.life = ⊤} :=
      (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp
        RadTransfer.measurable_obs))) (measurableSet_singleton ⊤)
    rw [← hcoup q, ae_map_iff measurable_fst.aemeasurable hLm]
    exact hlife q
  have hmarks (q : ℕ) := cle_marks K (z q)
  have hlevel (q : ℕ) {b : ℝ} (hb0 : 0 < b) (hbπ : b < π) : ∀ᵐ r ∂radial K 0 (a q),
      Continuous r.W ∧ Continuous (r.V 2) ∧ (r.life = ⊤ → ∃ s, gapAt r 2 s = b) := by
    obtain ⟨hgap, ht, hρ⟩ := hmarks q
    exact ae_hit_level hK4 hb0 hbπ (ha q) (jcle K (z q)) hgap ht hρ
  have hfine (q : ℕ) : ∀ᵐ r ∂radial K 0 (a q),
      Full r ∧ Continuous r.W ∧ Continuous (r.V 2) := by
    have htip := N35_2.ae_allword_tip_convergence (μ := 0) hK0 (ha q) (htot q)
    have hclean : ∀ᵐ r ∂radial K 0 (a q), r.valid := by
      have e : radial K 0 (a q) = radial K (0/Real.sqrt K) (a q) := by rw [zero_div]
      rw [e]
      filter_upwards [N24_2.ae_clean hK0 (ha q)] with r h3
      obtain ⟨h4, -⟩ := h3
      exact h4
    filter_upwards [htip, hclean, hlr q,
      hlevel q (b := π / 2) (by positivity) (by linarith [Real.pi_pos])] with r h1 h2 h3 h4
    exact ⟨⟨h3, h2, h1⟩, h4.1, h4.2.1⟩
  have hfin (q : ℕ) : IsProbabilityMeasure (radial K 0 (a q)) := by
    have hL : DiskKernels K 0 (C q) (diskK K 0 (C q)) :=
      Classical.epsilon_spec (exists_diskKernels_all K 0 _ hK0)
    have : IsProbabilityMeasure (diskK K 0 (C q) (a q)) := hL.1.2 (a q) (ha q).1
    rw [← hcoup q]
    exact (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 inferInstance
  -- the level
  set am : ℕ → ℂ := fun m => hd (z 0) (z m) with hamdef
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hlu : 1/((n:ℝ)+2) < 1/((n:ℝ)+1) :=
    one_div_lt_one_div_of_lt (by positivity) (by linarith)
  have := hfin 0
  obtain ⟨b, hbI, hlev⟩ := exists_level (radial K 0 (a 0))
    ((hfine 0).mono fun r hr => ⟨hr.1, hr.2.1⟩) 2 ((hfine 0).mono fun r hr => hr.2.2) am hlu
  have hb0 : 0 < b := lt_trans (by positivity) hbI.1
  have hu1 : 1/((n:ℝ)+1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  have hπ3 := Real.pi_gt_three
  have hbπ : b < π := lt_of_lt_of_le hbI.2 (by linarith)
  have hb2π : b ∈ Ioo 0 (2 * π) := ⟨hb0, by linarith⟩
  obtain ⟨T, hEm, hTm, hmap, hae⟩ := cut_zero hK4 hb0 hbπ (hu 0)
  set E : HField → CutRec := fun h => cutRecord (a 0) 2 b (X 0 h) with hEdef
  set u' := cis (b / 2) with hu'def
  have hu' : u' ∈ H := cis_half_mem hb0 (by linarith)
  -- the per-field facts
  have hgood : ∀ᵐ h ∂μc, ∀ q,
      Good (radialTarget K (cleWord K) (z q) h) ((cleWord K).circular K (z q)) :=
    ae_all_iff.2 fun q => good_ae hK4 (hint q)
  have hlevh : ∀ᵐ h ∂μc, ∀ q, ∀ τ : ℝ≥0, gapAt (X 0 h).1 2 τ = b →
      (∀ s < τ, am q ∈ radialDomain (X 0 h).1.W s) → am q ∈ radialDomain (X 0 h).1.W τ :=
    ae_all_iff.2 fun q => torad 0 (hlev q)
  have hn1 : (0 : ℝ) < 1/((n:ℝ)+1) := by positivity
  have hhit1 : ∀ᵐ h ∂μc, ∃ s, gapAt (X 0 h).1 2 s = 1/((n:ℝ)+1) := by
    refine torad 0 (p := fun r => ∃ s, gapAt r 2 s = 1/((n:ℝ)+1)) ?_
    filter_upwards [hlevel 0 hn1 (lt_of_le_of_lt hu1 (by linarith)), hlr 0] with r hr hl
    exact hr.2.2 hl
  have hPA' : ∀ᵐ h ∂μc, ∀ m, z m ≠ z 0 → PairAgree K (cleWord K) 2 h (z 0) (z m) := by
    refine ae_all_iff.2 fun m => ?_
    by_cases hm : z m = z 0
    · exact Eventually.of_forall fun h hne => absurd hm hne
    · filter_upwards [hPA m hm] with h hh using fun _ => hh
  have hreb : ∀ᵐ h ∂μc, ∀ m, z m ≠ z 0 →
      ∀ p σ : ℝ≥0, (z m - z 0)/(z m - star (z 0)) ∈ (X 0 h).1.dom p →
      radialCut35 (X m h).1 (z m) σ = radialCut35 (X 0 h).1 (z 0) p →
      ∃ θ : ℝ, ∃ c' ∈ D,
        (X m h).1.atCut (a m) σ = pull35 θ c' ((X 0 h).1.atCut (a 0) p) ∧
        mob35 θ c' 0 = (X 0 h).1.g p ((z m - z 0)/(z m - star (z 0))) ∧
        (X m h).1.rechart ((a m).strength K) (chi K) 0 σ (diskTargetField K (z m) h) =
          coordField dWin (mob35 θ c') (marg35 θ c') (chi K)
            ((X 0 h).1.rechart ((a 0).strength K) (chi K) 0 p (diskTargetField K (z 0) h)) ∧
        ∀ d ∈ closure D, diskToHalf (z m) (pt ((X m h).1.inv σ d))
          = diskToHalf (z 0) (pt ((X 0 h).1.inv p (mob35 θ c' d))) := by
    refine ae_all_iff.2 fun m => ?_
    by_cases hm : z m = z 0
    · exact Eventually.of_forall fun h hne => absurd hm hne
    · filter_upwards [rebaseLift35 K (cleWord K) hK4 (cle_branching K hK4) (z 0) (z m) (hu 0)
        (hu m) hm (hint 0) (hint m)] with h hh using fun _ => hh
  have hstop : ∀ᵐ h ∂μc, ∀ m k,
      let r2 := (X m h).1
      let σ := stopO (tgt (z m) (z 0)) 2 b k r2
      r2.resume σ ∧ (r2.rest σ).valid ∧ (gapAt r2 2 σ ∈ Ioo 0 (2 * π) →
        let β := gapAt r2 2 σ
        let W2 := r2.W σ
        let Cb := Word.bare.diskConstant K (cis (β / 2))
        let rb := jointDisk K 0 ((Cb, Word.bare.circular K (cis (β / 2))),
          rotField β (-(β * (K - 4) / (2 * Real.sqrt K)))
            (rotField (-W2) (Cb - (cleWord K).diskConstant K (z m)
                + W2 * (K - 4) / (2 * Real.sqrt K))
              (r2.rechart (((cleWord K).circular K (z m)).strength K) (chi K) 0 σ
                (diskTargetField K (z m) h))))
        rb.life = ⊤ ∧ (∀ t, rb.W t = r2.W (σ + t) - W2 + β) ∧
          ∀ t, rb.V 1 t = r2.V 2 (σ + t) - W2 + β) := by
    refine ae_all_iff.2 fun m => ae_all_iff.2 fun k => ?_
    set τ := stopO (tgt (z m) (z 0)) 2 b k with hτ
    have hRS : RecordStop (radial K 0 (a m)) Radial.past τ := recordStop_stopO k (hfine m)
    have h1 : ∀ᵐ h ∂μc, (X m h).1.resume (τ (X m h).1) := by
      have h2 := (radialMarkov_all (μ := 0) hK0 (ha m).1 τ hRS).1
      rw [Measure.restrict_eq_self_of_ae_mem (show ∀ᵐ r ∂radial K 0 (a m),
        r ∈ {r : Radial | (τ r : ℝ≥0∞) < r.life} from (hlr m).mono fun r hr => by
          show (τ r : ℝ≥0∞) < r.life
          rw [hr]
          exact ENNReal.coe_lt_top)] at h2
      exact torad m (p := fun r => r.resume (τ r)) h2
    have h3 := todk m (ae_rest_valid (C0 := C m) hK4 (ha m) hRS)
    obtain ⟨hgap, ht, hρ⟩ := hmarks m
    have h4 := todk m (restart_bare (C0 := C m) hK4 (ha m) (jcle K (z m)) ht hρ (hlife m) hRS)
    filter_upwards [h1, h3, h4] with h e1 e3 e4
    exact ⟨e1, e3, e4⟩
  -- assembly
  refine ⟨b, CutRec, inferInstance, E, T, newSeeds b am, cutMap b (z 0), hbI, hEm, hTm,
    measurable_newSeeds b am, hmap, ?_, ?_⟩
  · rw [ae_map_iff hEm (p := fun e => inHalf (newSeeds b am e))
      (measurable_newSeeds b am measurableSet_inHalfSeeds)]
    filter_upwards [hgood] with h hg
    have hc : Continuous (E h).2.1.1 :=
      (hg 0).cW.comp (continuous_const.min continuous_id)
    exact (newSeeds_spec hz (hu 0) hb2π (E h) hc).2.2.1
  have hV0 : ∀ᵐ h ∂μc, Continuous (X 0 h).1.W ∧ Continuous ((X 0 h).1.V 2) :=
    torad 0 (p := fun r => Continuous r.W ∧ Continuous (r.V 2))
      ((hfine 0).mono fun r hr => ⟨hr.2.1, hr.2.2⟩)
  filter_upwards [hae, hgood, hlevh, hhit1, hPA', hreb, hstop, hV0]
    with h hh hg hlv hh1 hpa hrb hst hV
  obtain ⟨p1, p2, p3, p4, hgapc, hv0, hvb, hfollow0, hgap0, hfield⟩ := hh
  set r0 := radialTarget K (cleWord K) (z 0) h with hr0
  set c := hitTime 2 b r0 with hcdef
  have hlt : levelTime K z h b = c := rfl
  have hcW : Continuous r0.W := (hg 0).cW
  have hcV : Continuous (r0.V 2) := hV.2
  have hg0 : gapAt r0 2 0 = 0 := by
    have h1 : r0.W 0 = (a 0).w := (hg 0).w0
    have h2 : r0.V 2 0 = (a 0).v (jcle K (z 0)) := (hg 0).v0 (jcle K (z 0))
    have h3 : (a 0).v (jcle K (z 0)) = (a 0).w + 2 * π := by
      have h4 : (a 0).gap (jcle K (z 0)) = 2 * π := (hmarks 0).1
      have h5 : (a 0).offset (jcle K (z 0)) = 0 := by
        have h6 : (a 0).turns (jcle K (z 0)) = 0 := (hmarks 0).2.1
        simp [CircleWord.offset, h6]
      unfold CircleWord.gap at h4
      rw [h5] at h4
      linarith
    unfold gapAt fullTurn
    rw [h1, h2, h3]
    ring
  have hc0 : 0 < c := by
    refine pos_iff_ne_zero.2 fun e => ?_
    rw [e, hg0] at hgapc
    exact hb0.ne hgapc
  have hfirst : ∀ p < c, gapAt r0 2 p ≠ b := fun p hp e =>
    not_lt.2 (csInf_le (OrderBot.bddBelow _) (show p ∈ {s | gapAt r0 2 s = b} from e)) hp
  have hcn : c ≤ cutTime K z h n := by
    have h1 : gapAt r0 2 (cutTime K z h n) = 1/((n:ℝ)+1) := gapAt_hitTime hcW hcV hh1
    have h2 : b ∈ Icc (gapAt r0 2 0) (gapAt r0 2 (cutTime K z h n)) := by
      rw [hg0, h1]
      exact ⟨hb0.le, hbI.2.le⟩
    obtain ⟨s, hs, he⟩ := intermediate_value_Icc (zero_le : (0 : ℝ≥0) ≤ cutTime K z h n)
      (continuous_gapAt hcW hcV).continuousOn h2
    exact (csInf_le (OrderBot.bddBelow _) (show s ∈ {s | gapAt r0 2 s = b} from he)).trans hs.2
  have hEc : Continuous (E h).2.1.1 := hcW.comp (continuous_const.min continuous_id)
  obtain ⟨hsur, hval, hin, hnth, hex⟩ := newSeeds_spec hz (hu 0) hb2π (E h) hEc
  have heq : EqOn (E h).2.1.1 r0.W (Iic c) := fun s hs => by
    show r0.W (min c s) = r0.W s
    rw [min_eq_right hs]
  have hdom (m : ℕ) : survives am (E h) m ↔ am m ∈ radialDomain r0.W c := by
    rw [hsur m]
    change am m ∈ radialDomain (E h).2.1.1 c ↔ _
    rw [IGBlueprint.Lib.N27_1.DiskCongr.radialDomain_congr heq]
  have hval' (m : ℕ) (hm : am m ∈ radialDomain r0.W c) :
      newSeed b am (E h) m = dh u' (cis (b - r0.W c) * radialMap r0.W c (am m)) := by
    have h1 : am m ∈ radialDomain (E h).2.1.1 (E h).1 := by
      change am m ∈ radialDomain (E h).2.1.1 c
      rw [IGBlueprint.Lib.N27_1.DiskCongr.radialDomain_congr heq]
      exact hm
    have h2 := hval m h1
    have h3 : (E h).2.1.1 (E h).1 = r0.W c := heq (Set.mem_Iic.2 le_rfl)
    rw [h3] at h2
    change newSeed b am (E h) m = dh u' (cis (b - r0.W c) * radialMap (E h).2.1.1 c (am m)) at h2
    rw [IGBlueprint.Lib.N27_1.DiskCongr.radialMap_congr heq] at h2
    exact h2
  have hΦ : cutMap b (z 0) (E h) = fun y => diskToHalf (z 0) (pt (radialInv r0.W c
      (cis (r0.W c - b) * backDisk u' y))) := cutMap_record b (z 0) (a 0) 2 (X 0 h)
  have hgen : diskGenerated r0.W c := (hg 0).full.gen c
  have hpiece0 : pieceAt K (cleWord K) z h ⟨0, 0, 0⟩ 0 c = seg (path (z 0) r0) 0 c := by
    rw [pieceAt_eq K z (cleWord K) h ⟨0, 0, 0⟩ (zero_le : (0 : ℝ≥0) ≤ c), NNReal.coe_zero]
  have hpieceq (q : ℕ) (s : ℝ≥0) : pieceAt K (cleWord K) z h ⟨q, 0, 0⟩ 0 s =
      seg (path (z q) (radialTarget K (cleWord K) (z q) h)) 0 s := by
    rw [pieceAt_eq K z (cleWord K) h ⟨q, 0, 0⟩ (zero_le : (0 : ℝ≥0) ≤ s), NNReal.coe_zero]
  have key (q' : ℕ) : ∃ s : ℝ≥0,
      Follows K z h (T h) (cutMap b (z 0) (E h)) (newSeeds b am (E h))
        (Nat.nth (survives am (E h)) q') q' s ∧
      pieceAt K (cleWord K) z h ⟨Nat.nth (survives am (E h)) q', 0, 0⟩ 0 s
        = pieceAt K (cleWord K) z h ⟨0, 0, 0⟩ 0 c ∧
      (radialTarget K .bare (newSeeds b am (E h) q') (T h)).life = ⊤ ∧
      (radialTarget K .bare (newSeeds b am (E h) q') (T h)).valid := by
    set m := Nat.nth (survives am (E h)) q' with hmdef
    have ham : am m ∈ radialDomain r0.W c := (hdom m).1 (hnth q')
    have hy : newSeeds b am (E h) q' ∈ H := hin.1.1 (mem_range_self q')
    have hyv : newSeeds b am (E h) q'
        = dh u' (cis (b - r0.W c) * radialMap r0.W c (am m)) := hval' m ham
    by_cases hm : z m = z 0
    · have hm0 : m = 0 := hz.2 hm
      have h0 : am m = 0 := by
        show (z m - z 0) / (z m - star (z 0)) = 0
        rw [hm, sub_self, zero_div]
      have hyu : newSeeds b am (E h) q' = u' := by
        rw [hyv, h0, N21_3.radialMap_zero, mul_zero]
        simp [dh]
      rw [hm0]
      refine ⟨c, ?_, rfl, ?_⟩
      · unfold Follows
        rw [hyu]
        exact ⟨hfollow0, hgap0⟩
      · rw [hyu]
        exact hvb
    · obtain ⟨σ, hvrb, htip, hgp, hcut⟩ := follow_other (K := K) (h := h) (T := T h)
        (u0 := z 0) (v := z m) hK4 (hu 0) (hu m) hm hb0 hbπ (r0 := r0)
        (r2 := radialTarget K (cleWord K) (z m) h) rfl rfl (hg 0) (hg m) (c := c) hgapc hfirst
        hfield ham (hpa m hm) (hrb m hm) (hst m) hy hyv
      refine ⟨σ, ⟨fun t => ?_, hgp⟩, ?_, hvrb⟩
      · rw [hΦ]
        exact htip t
      · have hFm := path_trace (hu m) (hg m).full.1 (hg m).full.2.1
        have hcm : Continuous (radialTarget K (cleWord K) (z m) h).tip := by
          have h1 := (hg m).full.2.1.1
          have e : {t : ℝ≥0 | (t : ℝ≥0∞) < (radialTarget K (cleWord K) (z m) h).life} = univ := by
            ext t
            simp [(hg m).full.1]
          rw [e] at h1
          exact continuousOn_univ.1 h1
        have hc00 : Continuous r0.tip := by
          have h1 := (hg 0).full.2.1.1
          have e : {t : ℝ≥0 | (t : ℝ≥0∞) < r0.life} = univ := by
            ext t
            simp only [mem_setOf_eq, mem_univ, iff_true]
            rw [show r0.life = ⊤ from (hg 0).full.1]
            exact ENNReal.coe_lt_top
          rw [e] at h1
          exact continuousOn_univ.1 h1
        rw [hpieceq, hpiece0, ← radialCut_seg (hu m) hcm, ← radialCut_seg (hu 0) hc00]
        exact hcut
  refine ⟨p1, p2, p3, p4, hgapc, hc0, hcn, fun q => ⟨(hg q).full.1, (hg q).full.2.1⟩,
    fun q => (key q).choose_spec.2.2, ?_⟩
  rw [hlt]
  refine ⟨fun q s hpre => ?_, fun q' => ?_⟩
  swap
  · obtain ⟨s, hF, hp, -⟩ := key q'
    exact ⟨_, s, hF, hp⟩
  -- a probe whose branch follows probe `0` up to the cut survives
  have haq : am q ∈ radialDomain r0.W c := by
    have hF0 := path_trace (hu 0) (hg 0).full.1 (hg 0).full.2.1
    have hFq := path_trace (hu q) (hg q).full.1 (hg q).full.2.1
    have hc0' : (0 : ℝ) < c := by exact_mod_cast hc0
    have hnt : (seg (path (z 0) r0) 0 c).Nontrivial := hF0.nontrivial le_rfl hc0'
    rw [hpiece0, hpieceq] at hpre
    have hs0 : (0 : ℝ) < s := by
      refine lt_of_le_of_ne s.coe_nonneg fun e => ?_
      rw [← e] at hpre
      have h1 : (seg (path (z q) (radialTarget K (cleWord K) (z q) h)) 0 0).trace
          ⊆ {path (z q) (radialTarget K (cleWord K) (z q) h) 0} := by
        rw [seg_trace hFq.cont le_rfl, Icc_self, image_singleton]
      refine hnt.not_subsingleton ((subsingleton_singleton
        (a := path (z q) (radialTarget K (cleWord K) (z q) h) 0)).anti fun x hx => ?_)
      obtain ⟨y, hy, e2⟩ := trace_nontrivial_prefix hpre x hx
      exact h1 ⟨y, hy, e2⟩
    obtain ⟨m', hm0', -, he⟩ := prefix_seg hFq.cont hs0 (hFq.noPause le_rfl) hpre hnt
    have hseg : seg (path (z 0) r0) 0 (c : ℝ)
        = seg (path (z q) (radialTarget K (cleWord K) (z q) h)) 0 (m'.toNNReal : ℝ) := by
      rw [Real.coe_toNNReal _ hm0'.le]
      exact he
    have hlt' : ∀ s' < c, am q ∈ radialDomain r0.W s' := fun s' hs' =>
      sep_mem_dom (K := K) (w := cleWord K) (h := h) hz
        (fun k => ⟨(hg k).full.1, (hg k).full.2.1⟩) q (τ := c) (σ := m'.toNNReal) hseg hs'
    exact hlv q c hgapc hlt'
  obtain ⟨q', hq'⟩ := hex q ((hdom q).2 haq)
  obtain ⟨s₀, hF, hp, -⟩ := key q'
  rw [hq'] at hF hp
  exact ⟨q', s₀, hF, hp⟩

end IGBlueprint.Lib.N36_3
