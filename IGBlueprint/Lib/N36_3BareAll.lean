import IGBlueprint.Lib.N36_3BareFollow
import IGBlueprint.Lib.N27_1DiskCongr
import IGBlueprint.Lib.N36_3StopMarkov
import IGBlueprint.Lib.N36_3Close
import IGBlueprint.Lib.N35_3FinStoTop

/-!
# Node 36.3: the restart of the bare tree

At a time `r` of probe `k` inside an excursion the bare tree restarts, in a chart which sends the
pole to the force point. The agreement of pairs of probes is a hypothesis.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N36_3

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_1Pair IGBlueprint.Lib.OneStrong
open IGBlueprint.Lib.N33_1Fin IGBlueprint.Lib.N35_3 IGBlueprint.Lib.N35_3.Reb

theorem bare_restart_of_pairs {K : ℝ} (hK : narrow K) {z : ℕ → ℂ} (hz : inHalf z) (k : ℕ)
    (r : ℝ≥0) (hPA : ∀ m, z m ≠ z k → ∀ᵐ h ∂Word.bare.field K,
      PairAgree K .bare 1 h (z k) (z m)) :
    ∃ (R : Type) (_ : MeasurableSpace R) (E : HField → R) (T : HField → HField)
      (Y : R → SeedList) (Φ : R → Sph → Sph),
      AEMeasurable E (Word.bare.field K) ∧ AEMeasurable T (Word.bare.field K) ∧ Measurable Y ∧
      (Word.bare.field K).map (fun h => (E h, T h)) =
        ((Word.bare.field K).map E).prod (Word.bare.field K) ∧
      (∀ᵐ e ∂(Word.bare.field K).map E, inHalf (Y e)) ∧
      ∀ᵐ h ∂Word.bare.field K,
        gapAt (radialTarget K .bare (z k) h) 1 r ∈ Ioo 0 fullTurn →
          BareCut K z h k r (T h) (Φ (E h)) (Y (E h)) ∧
            ∀ q, (radialTarget K .bare (Y (E h) q) (T h)).life = ⊤ ∧
              (radialTarget K .bare (Y (E h) q) (T h)).valid := by
  have hK4 : 4 < K := hK.1
  have hK0 : 0 < K := by linarith
  have hu (q : ℕ) : z q ∈ H := hz.1.1 (mem_range_self _)
  have hint (q : ℕ) := N35_3.interiorGraph_of_branching hK4 (bare_branching K hK4) (hu q)
  set μ := Word.bare.field K with hμ
  set a : ℕ → CircleWord := fun q => Word.bare.circular K (z q) with hadef
  set C : ℕ → ℝ := fun q => Word.bare.diskConstant K (z q) with hCdef
  set X : ℕ → HField → DiskPair := fun q h =>
    (radialTarget K .bare (z q) h, diskTargetField K (z q) h) with hXdef
  have ha (q : ℕ) : (a q).legal := (hint q).1
  have hXm (q : ℕ) : AEMeasurable (X q) μ := (hint q).2.2.2.2.1.1
  have hP (q : ℕ) : μ.map (X q) = diskK K 0 (C q) (a q) := (hint q).2.2.2.2.1.2
  have hcoup (q : ℕ) : (diskK K 0 (C q) (a q)).map Prod.fst = radial K 0 (a q) := by
    have h1 := diskK_fst K hK0 (a q) (ha q) (C q)
    rwa [zero_div] at h1
  have todk (q : ℕ) {p : DiskPair → Prop} (hp : ∀ᵐ x ∂diskK K 0 (C q) (a q), p x) :
      ∀ᵐ h ∂μ, p (X q h) := by
    rw [← hP q] at hp
    exact ae_of_ae_map (hXm q) hp
  have torad (q : ℕ) {p : Radial → Prop} (hp : ∀ᵐ r ∂radial K 0 (a q), p r) :
      ∀ᵐ h ∂μ, p (X q h).1 := by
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
  have hmarks (q : ℕ) := bare_marks K (z q)
  -- the stop: the time `r`, or a later fixed time if the gap at `r` is at an end
  have hjv : (jbare K (z k)).val = 1 := rfl
  obtain ⟨s0, hs0, hgs0⟩ := ae_gap_time hK0 (ha k) (jbare K (z k)) (hmarks k).1 (hlr k) r
  set τ := stopAt 1 r s0 with hτ
  have hRS : RecordStop (radial K 0 (a k)) Radial.past τ := recordStop_stopAt 1 hs0
  have hgapτ : ∀ᵐ x ∂radial K 0 (a k), gapAt x 1 (τ x) ∈ Ioo 0 (2 * π) := stopAt_gap hgs0
  obtain ⟨hm, hmk⟩ := stop_markov (C0 := C k) hK4 (ha k) (jbare K (z k)) (hmarks k).1
    (hmarks k).2 (hlife k) hRS hgapτ
  change AEMeasurable (stopRead K (C k) (a k) 1 τ) (diskK K 0 (C k) (a k)) at hm
  change (diskK K 0 (C k) (a k)).map (stopRead K (C k) (a k) 1 τ) =
    ((diskK K 0 (C k) (a k)).map fun x => x.1.record (a k) (τ x.1)).prod μ at hmk
  set E : HField → CutRec := fun h => (stopRead K (C k) (a k) 1 τ (X k h)).1 with hEdef
  set T : HField → HField := fun h => (stopRead K (C k) (a k) 1 τ (X k h)).2 with hTdef
  have hmX : AEMeasurable (stopRead K (C k) (a k) 1 τ) (μ.map (X k)) := (hP k).symm ▸ hm
  have hET : AEMeasurable (fun h => stopRead K (C k) (a k) 1 τ (X k h)) μ :=
    hmX.comp_aemeasurable (hXm k)
  have hEm : AEMeasurable E μ := measurable_fst.comp_aemeasurable hET
  have hTm : AEMeasurable T μ := measurable_snd.comp_aemeasurable hET
  have hrecm : AEMeasurable (fun x : DiskPair => x.1.record (a k) (τ x.1))
      (diskK K 0 (C k) (a k)) := measurable_fst.comp_aemeasurable hm
  have hEmap : μ.map E = (diskK K 0 (C k) (a k)).map fun x => x.1.record (a k) (τ x.1) := by
    have h1 : AEMeasurable (fun x : DiskPair => x.1.record (a k) (τ x.1)) (μ.map (X k)) :=
      (hP k).symm ▸ hrecm
    have h2 := AEMeasurable.map_map_of_aemeasurable h1 (hXm k)
    rw [hP k] at h2
    exact h2.symm
  have hmap : μ.map (fun h => (E h, T h)) = (μ.map E).prod μ := by
    have h2 := AEMeasurable.map_map_of_aemeasurable hmX (hXm k)
    rw [hP k] at h2
    rw [hEmap, ← hmk, h2]
    rfl
  -- the facts of each probe
  have hgood : ∀ᵐ h ∂μ, ∀ q,
      Good (radialTarget K .bare (z q) h) (Word.bare.circular K (z q)) :=
    ae_all_iff.2 fun q => good_ae hK4 (hint q)
  have hV1 : ∀ᵐ h ∂μ, Continuous (X k h).1.W ∧ Continuous ((X k h).1.V 1) := by
    refine torad k (p := fun r => Continuous r.W ∧ Continuous (r.V 1)) ?_
    filter_upwards [N24_1.ae_radial_solves_all (μ := 0) hK0 (ha k)] with x hx
    exact ⟨hx.2.1, hx.2.2.1 _⟩
  have hfacts (m : ℕ) (σ : Radial → ℝ≥0)
      (hσ : RecordStop (radial K 0 (a m)) Radial.past σ) : ∀ᵐ h ∂μ,
      let r2 := (X m h).1
      let t := σ r2
      r2.resume t ∧ (r2.rest t).valid ∧ (gapAt r2 1 t ∈ Ioo 0 (2 * π) →
        let β := gapAt r2 1 t
        let W2 := r2.W t
        let Cb := Word.bare.diskConstant K (cis (β / 2))
        let rb := jointDisk K 0 ((Cb, Word.bare.circular K (cis (β / 2))),
          rotField β (-(β * (K - 4) / (2 * Real.sqrt K)))
            (rotField (-W2) (Cb - Word.bare.diskConstant K (z m)
                + W2 * (K - 4) / (2 * Real.sqrt K))
              (r2.rechart ((Word.bare.circular K (z m)).strength K) (chi K) 0 t
                (diskTargetField K (z m) h))))
        rb.life = ⊤ ∧ (∀ s, rb.W s = r2.W (t + s) - W2 + β) ∧
          ∀ s, rb.V 1 s = r2.V 1 (t + s) - W2 + β) := by
    have h1 : ∀ᵐ h ∂μ, (X m h).1.resume (σ (X m h).1) := by
      have h2 := (radialMarkov_all (μ := 0) hK0 (ha m).1 σ hσ).1
      rw [Measure.restrict_eq_self_of_ae_mem (show ∀ᵐ r ∂radial K 0 (a m),
        r ∈ {r : Radial | (σ r : ℝ≥0∞) < r.life} from (hlr m).mono fun r hr => by
          show (σ r : ℝ≥0∞) < r.life
          rw [hr]
          exact ENNReal.coe_lt_top)] at h2
      exact torad m (p := fun r => r.resume (σ r)) h2
    have h3 := todk m (ae_rest_valid (C0 := C m) hK4 (ha m) hσ)
    have h4 := todk m (restart_bare (C0 := C m) hK4 (ha m) (jbare K (z m)) (hmarks m).1
      (hmarks m).2 (hlife m) hσ)
    filter_upwards [h1, h3, h4] with h e1 e3 e4
    exact ⟨e1, e3, e4⟩
  -- the clocks of the other probes
  have hS (m : ℕ) : ∃ σ : ℕ → Radial → ℝ≥0, z m ≠ z k →
      (∀ n, RecordStop (radial K 0 (a m)) Radial.past (σ n)) ∧ ∀ᵐ h ∂μ,
        let r1 := radialTarget K .bare (z k) h
        let r2 := radialTarget K .bare (z m) h
        (z m - z k)/(z m - star (z k)) ∈ r1.dom r →
          (∃ s ∈ unitInterval, (interiorTarget K .bare (z m) h).part 0 s = radialCut35 r1 (z k) r) →
          ∃ n, radialCut35 r2 (z m) (σ n r2) = radialCut35 r1 (z k) r := by
    by_cases hmk : z m = z k
    · exact ⟨fun _ _ => 0, fun h => absurd hmk h⟩
    · obtain ⟨σ, h1, h2⟩ := stop35 K .bare hK4 (bare_branching K hK4) (z k) (z m) (hu k) (hu m)
        hmk (hint k) (hint m) r
      refine ⟨σ, fun _ => ⟨fun n => ?_, h2⟩⟩
      have := h1 n
      rwa [zero_div] at this
  choose σ hσ using hS
  have hstop : ∀ᵐ h ∂μ, ∀ m n, z m ≠ z k →
      let r2 := (X m h).1
      let t := σ m n r2
      r2.resume t ∧ (r2.rest t).valid ∧ (gapAt r2 1 t ∈ Ioo 0 (2 * π) →
        let β := gapAt r2 1 t
        let W2 := r2.W t
        let Cb := Word.bare.diskConstant K (cis (β / 2))
        let rb := jointDisk K 0 ((Cb, Word.bare.circular K (cis (β / 2))),
          rotField β (-(β * (K - 4) / (2 * Real.sqrt K)))
            (rotField (-W2) (Cb - Word.bare.diskConstant K (z m)
                + W2 * (K - 4) / (2 * Real.sqrt K))
              (r2.rechart ((Word.bare.circular K (z m)).strength K) (chi K) 0 t
                (diskTargetField K (z m) h))))
        rb.life = ⊤ ∧ (∀ s, rb.W s = r2.W (t + s) - W2 + β) ∧
          ∀ s, rb.V 1 s = r2.V 1 (t + s) - W2 + β) := by
    refine ae_all_iff.2 fun m => ae_all_iff.2 fun n => ?_
    by_cases hmk : z m = z k
    · exact Eventually.of_forall fun h hne => absurd hmk hne
    · filter_upwards [hfacts m (σ m n) ((hσ m hmk).1 n)] with h hh using fun _ => hh
  have hclock : ∀ᵐ h ∂μ, ∀ m, z m ≠ z k →
      let r1 := radialTarget K .bare (z k) h
      let r2 := radialTarget K .bare (z m) h
      (z m - z k)/(z m - star (z k)) ∈ r1.dom r →
        (∃ s ∈ unitInterval, (interiorTarget K .bare (z m) h).part 0 s = radialCut35 r1 (z k) r) →
        ∃ n, radialCut35 r2 (z m) (σ m n r2) = radialCut35 r1 (z k) r := by
    refine ae_all_iff.2 fun m => ?_
    by_cases hmk : z m = z k
    · exact Eventually.of_forall fun h hne => absurd hmk hne
    · filter_upwards [(hσ m hmk).2] with h hh using fun _ => hh
  have hPA' : ∀ᵐ h ∂μ, ∀ m, z m ≠ z k → PairAgree K .bare 1 h (z k) (z m) := by
    refine ae_all_iff.2 fun m => ?_
    by_cases hmk : z m = z k
    · exact Eventually.of_forall fun h hne => absurd hmk hne
    · filter_upwards [hPA m hmk] with h hh using fun _ => hh
  have hreb : ∀ᵐ h ∂μ, ∀ m, z m ≠ z k →
      ∀ p s : ℝ≥0, (z m - z k)/(z m - star (z k)) ∈ (X k h).1.dom p →
      radialCut35 (X m h).1 (z m) s = radialCut35 (X k h).1 (z k) p →
      ∃ θ : ℝ, ∃ c' ∈ D,
        (X m h).1.atCut (a m) s = pull35 θ c' ((X k h).1.atCut (a k) p) ∧
        mob35 θ c' 0 = (X k h).1.g p ((z m - z k)/(z m - star (z k))) ∧
        (X m h).1.rechart ((a m).strength K) (chi K) 0 s (diskTargetField K (z m) h) =
          coordField dWin (mob35 θ c') (marg35 θ c') (chi K)
            ((X k h).1.rechart ((a k).strength K) (chi K) 0 p (diskTargetField K (z k) h)) ∧
        ∀ d ∈ closure D, diskToHalf (z m) (pt ((X m h).1.inv s d))
          = diskToHalf (z k) (pt ((X k h).1.inv p (mob35 θ c' d))) := by
    refine ae_all_iff.2 fun m => ?_
    by_cases hmk : z m = z k
    · exact Eventually.of_forall fun h hne => absurd hmk hne
    · filter_upwards [rebaseLift35 K .bare hK4 (bare_branching K hK4) (z k) (z m) (hu k)
        (hu m) hmk (hint k) (hint m)] with h hh using fun _ => hh
  have hrest := hfacts k τ hRS
  have hRSr : RecordStop (radial K 0 (a k)) Radial.past fun _ => r :=
    ⟨aemeasurable_const, fun s => ⟨{_x | r ≤ s}, MeasurableSet.const _,
      ae_of_all _ fun _ => Iff.rfl⟩⟩
  have hrv := todk k (ae_rest_valid (C0 := C k) hK4 (ha k) hRSr)
  have hresr : ∀ᵐ h ∂μ, (X k h).1.resume r := by
    have h2 := (radialMarkov_all (μ := 0) hK0 (ha k).1 (fun _ => r) hRSr).1
    rw [Measure.restrict_eq_self_of_ae_mem (show ∀ᵐ x ∂radial K 0 (a k),
      x ∈ {x : Radial | ((r : ℝ≥0) : ℝ≥0∞) < x.life} from (hlr k).mono fun x hx => by
        show ((r : ℝ≥0) : ℝ≥0∞) < x.life
        rw [hx]
        exact ENNReal.coe_lt_top)] at h2
    exact torad k (p := fun x => x.resume r) h2
  -- the seeds and the chart
  set am : ℕ → ℂ := fun m => hd (z k) (z m) with hamdef
  set B : CutRec → ℝ := recGap 1 with hBdef
  have hBm : Measurable B := measurable_recGap 1
  have hYm : Measurable fun e => newSeeds (B e) am e := measurable_newSeeds_var hBm am
  have hBE : ∀ᵐ h ∂μ, B (E h) = gapAt (X k h).1 1 (τ (X k h).1) ∧
      B (E h) ∈ Ioo 0 (2 * π) ∧ Continuous (E h).2.1.1 := by
    filter_upwards [hV1, torad k hgapτ] with h hv hg
    have e : B (E h) = gapAt (X k h).1 1 (τ (X k h).1) := recGap_record hv.1 hv.2
    refine ⟨e, e ▸ hg, ?_⟩
    exact hv.1.comp (continuous_const.min continuous_id)
  refine ⟨CutRec, inferInstance, E, T, fun e => newSeeds (B e) am e,
    fun e => cutMap (B e) (z k) e, hEm, hTm, hYm, hmap, ?_, ?_⟩
  · rw [ae_map_iff hEm (p := fun e => inHalf (newSeeds (B e) am e))
      (hYm measurableSet_inHalfSeeds)]
    filter_upwards [hBE] with h hb
    exact (newSeeds_spec hz (hu k) hb.2.1 (E h) hb.2.2).2.2.1
  filter_upwards [hBE, hV1, hgood, hrest, hrv, hresr, hstop, hclock, hPA', hreb]
    with h hb hv hg hrs hrval hres hst hcl hpa hrb
  intro hgr
  set r0 := radialTarget K .bare (z k) h with hr0
  have hτr : τ r0 = r := if_pos hgr
  set β := gapAt r0 1 r with hβdef
  have hβ : β ∈ Ioo 0 (2 * π) := hgr
  have hBβ : B (E h) = β := by
    refine hb.1.trans ?_
    show gapAt r0 1 (τ r0) = β
    rw [hτr]
  set u' := cis (β / 2) with hu'def
  have hu' : u' ∈ H := cis_half_mem hβ.1 hβ.2
  have hE1 : (E h).1 = r := hτr
  have hcW : Continuous r0.W := (hg k).cW
  have heq : EqOn (E h).2.1.1 r0.W (Iic r) := fun s hs => by
    show r0.W (min (τ r0) s) = r0.W s
    rw [hτr, min_eq_right (show s ≤ r from hs)]
  have hEW : (E h).2.1.1 r = r0.W r := heq (Set.mem_Iic.2 le_rfl)
  -- the new field
  have hTF : diskTargetField K u' (T h) = rotField β (-(β * (K - 4) / (2 * Real.sqrt K)))
      (rotField (-(r0.W r)) (Word.bare.diskConstant K u' - Word.bare.diskConstant K (z k)
          + r0.W r * (K - 4) / (2 * Real.sqrt K))
        (r0.rechart ((Word.bare.circular K (z k)).strength K) (chi K) 0 r
          (diskTargetField K (z k) h))) := by
    have hw : (E h).2.2.w = r0.W r := by
      show r0.W (τ r0) = r0.W r
      rw [hτr]
    have hrec : recGap 1 (E h) = β := hBβ
    have hg1 : (gapTarget β).1 = u' := gapTarget_of hβ
    have e : T h = fromDisk K u' (rotField β (-(β * (K - 4) / (2 * Real.sqrt K)))
        (rotField (-(r0.W r)) (Word.bare.diskConstant K u' - Word.bare.diskConstant K (z k)
            + r0.W r * (K - 4) / (2 * Real.sqrt K))
          (r0.rechart ((Word.bare.circular K (z k)).strength K) (chi K) 0 r
            (diskTargetField K (z k) h)))) := by
      have e0 : T h = newField K (C k) 1 (E h, (r0.rest (τ r0),
          r0.rechart ((a k).strength K) (chi K) 0 (τ r0) (diskTargetField K (z k) h))) := rfl
      rw [e0, hτr]
      unfold newField
      dsimp only
      rw [hrec, hg1, hw]
    rw [e, diskTargetField_fromDisk K hu']
  -- the restarted branch of probe `k`
  obtain ⟨-, -, hgo⟩ := hrs
  have hgo' : gapAt r0 1 (τ r0) ∈ Ioo 0 (2 * π) := by
    rw [hτr]
    exact hβ
  have hgo2 := hgo hgo'
  change (let β := gapAt r0 1 (τ r0)
    let W2 := r0.W (τ r0)
    let Cb := Word.bare.diskConstant K (cis (β / 2))
    let rb := jointDisk K 0 ((Cb, Word.bare.circular K (cis (β / 2))),
      rotField β (-(β * (K - 4) / (2 * Real.sqrt K)))
        (rotField (-W2) (Cb - Word.bare.diskConstant K (z k)
            + W2 * (K - 4) / (2 * Real.sqrt K))
          (r0.rechart ((Word.bare.circular K (z k)).strength K) (chi K) 0 (τ r0)
            (diskTargetField K (z k) h))))
    rb.life = ⊤ ∧ (∀ s, rb.W s = r0.W (τ r0 + s) - W2 + β) ∧
      ∀ s, rb.V 1 s = r0.V 1 (τ r0 + s) - W2 + β) at hgo2
  rw [hτr] at hgo2
  change (let rb := jointDisk K 0 ((Word.bare.diskConstant K u', Word.bare.circular K u'),
      rotField β (-(β * (K - 4) / (2 * Real.sqrt K)))
        (rotField (-(r0.W r)) (Word.bare.diskConstant K u' - Word.bare.diskConstant K (z k)
            + r0.W r * (K - 4) / (2 * Real.sqrt K))
          (r0.rechart ((Word.bare.circular K (z k)).strength K) (chi K) 0 r
            (diskTargetField K (z k) h))))
    rb.life = ⊤ ∧ (∀ s, rb.W s = r0.W (r + s) - r0.W r + β) ∧
      ∀ s, rb.V 1 s = r0.V 1 (r + s) - r0.W r + β) at hgo2
  rw [← hTF] at hgo2
  change (radialTarget K .bare u' (T h)).life = ⊤ ∧
    (∀ s, (radialTarget K .bare u' (T h)).W s = r0.W (r + s) - r0.W r + β) ∧
    ∀ s, (radialTarget K .bare u' (T h)).V 1 s = r0.V 1 (r + s) - r0.W r + β at hgo2
  obtain ⟨hbl, hbW, hbV⟩ := hgo2
  have hbv : (radialTarget K .bare u' (T h)).valid := by
    refine valid_add_const (r := r0.rest r) (rb := radialTarget K .bare u' (T h)) ?_ ?_ hrval
      (β - r0.W r) fun t => ?_
    · exact hcW.comp (continuous_const.add continuous_id)
    · show r0.life - (r : ℝ≥0∞) = ⊤
      rw [(hg k).full.1]
      exact ENNReal.top_sub_coe
    · rw [hbW t]
      show r0.W (r + t) - r0.W r + β = r0.W (r + t) + (β - r0.W r)
      ring
  have hΦ : cutMap (B (E h)) (z k) (E h) = chartAt r0.W r β (z k) u' := by
    funext y
    unfold cutMap chartAt
    rw [hBβ, hE1, hEW, radialInv_congr heq]
  have hch := chart_follow (u0 := z k) (u' := u') (r := r0) (rb := radialTarget K .bare u' (T h))
    (τ := r) (b := β) (hu k) hu' hres hcW ((hg k).full.gen r) (hg k).full.1 hbl hbv hbW
  have hfk : (∀ t, pos K .bare h (z k) (r + t) =
        chartAt r0.W r β (z k) u' (pos K .bare (T h) u' t)) ∧
      ∀ t, gapAt r0 1 (r + t) = gapAt (radialTarget K .bare u' (T h)) 1 t := by
    refine ⟨fun t => hch.2.2.2.2 t, fun t => ?_⟩
    unfold gapAt
    rw [hbW t, hbV t]
    ring
  -- the new probes
  have hc : Continuous (E h).2.1.1 := hb.2.2
  obtain ⟨hsur, hval, hin, hnth, hex⟩ := newSeeds_spec hz (hu k) hb.2.1 (E h) hc
  have hdom (m : ℕ) : survives am (E h) m ↔ am m ∈ radialDomain r0.W r := by
    rw [hsur m, hE1]
    change am m ∈ radialDomain (E h).2.1.1 r ↔ _
    rw [IGBlueprint.Lib.N27_1.DiskCongr.radialDomain_congr heq]
  have hval' (m : ℕ) (hm : am m ∈ radialDomain r0.W r) :
      newSeed (B (E h)) am (E h) m = dh u' (cis (β - r0.W r) * radialMap r0.W r (am m)) := by
    have h1 : am m ∈ radialDomain (E h).2.1.1 (E h).1 := by
      rw [hE1, IGBlueprint.Lib.N27_1.DiskCongr.radialDomain_congr heq]
      exact hm
    have h2 := hval m h1
    change newSeed (B (E h)) am (E h) m = dh (cis (B (E h) / 2))
      (cis (B (E h) - (E h).2.1.1 (E h).1) * radialMap (E h).2.1.1 (E h).1 (am m)) at h2
    rw [hE1, hEW, IGBlueprint.Lib.N27_1.DiskCongr.radialMap_congr heq, hBβ] at h2
    rw [hBβ]
    exact h2
  have h0m : am k = 0 := by
    show (z k - z k) / (z k - star (z k)) = 0
    rw [sub_self, zero_div]
  have hseedk (q' : ℕ) (hq : Nat.nth (survives am (E h)) q' = k) :
      newSeeds (B (E h)) am (E h) q' = u' := by
    have h1 : am k ∈ radialDomain r0.W r := by
      rw [h0m]
      exact zero_mem_radialDomain ((hg k).full.gen r)
    have h2 := hval' k h1
    rw [h0m, N21_3.radialMap_zero, mul_zero] at h2
    unfold newSeeds
    rw [hq, h2]
    simp [dh]
  have hall : ∀ q', ((radialTarget K .bare (newSeeds (B (E h)) am (E h) q') (T h)).life = ⊤ ∧
      (radialTarget K .bare (newSeeds (B (E h)) am (E h) q') (T h)).valid) ∧
      ∃ q s₀, Upto K z h k r q s₀ ∧ BareFollows K z h (T h) (cutMap (B (E h)) (z k) (E h))
        (newSeeds (B (E h)) am (E h)) q q' s₀ := by
    intro q'
    set m := Nat.nth (survives am (E h)) q' with hmdef
    have ham : am m ∈ radialDomain r0.W r := (hdom m).1 (hnth q')
    have hy : newSeeds (B (E h)) am (E h) q' ∈ H := hin.1.1 (mem_range_self q')
    have hyv : newSeeds (B (E h)) am (E h) q'
        = dh u' (cis (β - r0.W r) * radialMap r0.W r (am m)) := hval' m ham
    by_cases hmz : z m = z k
    · have hmk : m = k := hz.2 hmz
      have hs := hseedk q' (hmdef.symm.trans hmk)
      refine ⟨by rw [hs]; exact ⟨hbl, hbv⟩, k, r, ⟨id, continuousOn_id, monotoneOn_id, rfl, rfl,
        fun _ _ => ⟨rfl, Iff.rfl, Iff.rfl, Iff.rfl⟩⟩, ?_⟩
      unfold BareFollows
      rw [hΦ, hs]
      exact hfk
    · obtain ⟨ρ, hρc, hρm, hρ0, hρ, hρcut⟩ := pair_clock (K := K) (w := .bare) (i := 1) (h := h)
        (u0 := z k) (v := z m) (hu k) (hu m) (r0 := r0) (r2 := radialTarget K .bare (z m) h)
        rfl rfl (hg k).full (hg m).full (c := r) ham (hpa m hmz)
      have hsame : ∃ s ∈ unitInterval, (interiorTarget K .bare (z m) h).part 0 s
          = radialCut35 r0 (z k) r := by
        obtain ⟨s, hs, he⟩ := cut_part35 (hg m).full (hu m) (ρ r)
        exact ⟨s, hs, he.trans hρcut⟩
      have hex' := hcl m hmz ham hsame
      obtain ⟨n, hvrb, htip, hgp, hcut⟩ := follow_bare (K := K) (h := h) (T := T h)
        (u0 := z k) (v := z m) hK4 (hu k) (hu m) hβ (r0 := r0)
        (r2 := radialTarget K .bare (z m) h) (hg k) (hg m) rfl (c := r) rfl hTF ham (hrb m hmz)
        (σs := fun n => σ m n (radialTarget K .bare (z m) h)) hex'
        (fun n => hst m n hmz) hy hyv
      have hρs : ρ r = σ m n (radialTarget K .bare (z m) h) :=
        time_of_cut (hu m) (hg m).full (hρcut.trans hcut.symm)
      refine ⟨hvrb, m, σ m n (radialTarget K .bare (z m) h),
        ⟨ρ, hρc, hρm, hρ0, hρs, hρ⟩, fun t => ?_, hgp⟩
      rw [hΦ]
      exact htip t
  refine ⟨⟨?_, ?_, ?_, fun q' => (hall q').2⟩, fun q => (hall q).1⟩
  · rw [hΦ]
    exact hch.1
  · rw [hΦ, hβdef]
    exact chartAt_pole_mark r0 r 1 (z k) _
  · obtain ⟨q', hq'⟩ := hex k ((hdom k).2 (by
      rw [h0m]
      exact zero_mem_radialDomain ((hg k).full.gen r)))
    refine ⟨q', ?_⟩
    unfold BareFollows
    rw [hΦ, hseedk q' hq']
    exact hfk

end IGBlueprint.Lib.N36_3
