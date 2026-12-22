import IGBlueprint.Lib.N27_1_ReadLogStage
import IGBlueprint.Lib.N27_1_StageOrder
import IGBlueprint.Lib.N27_1History
import IGBlueprint.Lib.N27_1_RegularPairs
import IGBlueprint.Lib.N27_1_EligibilityGraph
import IGBlueprint.Lib.N27_1_Flattenings
import IGBlueprint.Lib.N27_1_Version
import IGBlueprint.Lib.N27_1_ProjectLocal

/-! Node 27.1, piece 9.12: an eligible trial is located on the old line of the restored ray. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1.Q025
open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N27_1 N25_6 N20_0 N21_2

namespace Items
open ReadFormulas Versions

variable {Ω : Type} [MeasurableSpace Ω]

/-- A trial formula on the sample places the meeting on the old line of any regular ray whose
curve is the read one. -/
theorem located_of_eligF {d : Exp Ω} {F : Flattening} (hF : PairLift univ F.F F.L) {r : Rc}
    {y : ℝ × PlaneRay} {U : Window} (hy : y.1 = r.1.1) (hreg : ExitReg U y.2 y.1)
    (hP : ∀ t ≤ r.1.1, recPos (d.z 0) r t = y.2.η t + d.z 0) (he : eligF d F r) :
    located d r y := by
  obtain ⟨hsT, hiso, hpz, -, -, htend, hstr, N, hN⟩ := he
  obtain ⟨-, -, -, hc, hi, hexp, -, hlift, -⟩ := hreg
  unfold located
  set a := oldLine y.2 y.1 with ha
  set s := r.2.2.1
  rw [← hy] at hsT hstr hiso hP
  have hpos : ∀ t ≤ y.1, a.pos t = y.2.η t := by
    intro t ht
    show Complex.exp (y.2.tipLog t) + 0 = y.2.η t
    rw [add_zero, hexp t ht]
  have hrec : ∀ t ≤ y.1, recPos (d.z 0) r t = a.pos t + d.z 0 := fun t ht => by
    rw [hP t ht, hpos t ht]
  have hcont : ContinuousOn a.pos (Iic y.1) :=
    (Complex.continuous_exp.comp_continuousOn hc).add continuousOn_const
  have hPc : ContinuousOn (recPos (d.z 0) r) (Iic y.1) :=
    (hcont.add continuousOn_const).congr hrec
  have hPs : recPos (d.z 0) r s = a.pos s + d.z 0 := hrec s hsT.le
  have harc : a.localArc s := by
    let a0 : Passage := ⟨Iio y.1, y.2.tipLog, logSecants (Iic y.1) y.2.tipLog, 0⟩
    have hsub : secantDomain (Iio y.1) ⊆ secantDomain (Iic y.1) := fun p hp =>
      ⟨Iio_subset_Iic_self hp.1, Iio_subset_Iic_self hp.2.1, hp.2.2⟩
    have h := N27_1.ProjectLocal (a := a0) isOpen_Iio (hc.mono Iio_subset_Iic_self)
      (hi.mono Iio_subset_Iic_self) ⟨hlift.1.mono hsub, fun p hp => hlift.2 p (hsub hp)⟩ 0 hsT
    obtain ⟨δ, hδ, hI, hc', hi', hl'⟩ := h
    exact ⟨δ, hδ, hI.trans Iio_subset_Iic_self, hc', hi', hl'⟩
  have hdist : ∀ x : ℝ, ContinuousOn
      (fun t => dist (recPos (d.z 0) r x) (recPos (d.z 0) r t)) (Iic y.1) :=
    fun x => contOn_dist continuousOn_const hPc
  have hiso' : a.isolatedIn (Iic y.1) s := by
    refine ⟨harc, hsT.le, fun M hM => ?_⟩
    obtain ⟨e, he, hsub'⟩ := Metric.mem_nhds_iff.1 hM
    obtain ⟨k, hk⟩ := exists_r he
    obtain ⟨K, hK⟩ := hiso k
    refine notMem_closure_image.2 ⟨K, fun x hx => ?_⟩
    obtain ⟨hxT, hxN⟩ := hx
    have hxT' : x ≤ y.1 := hxT
    have e1 : dist (a.pos s) (a.pos x) = dist (recPos (d.z 0) r s) (recPos (d.z 0) r x) := by
      rw [hPs, hrec x hxT', dist_add_right]
    rw [e1]
    have hfar : ReadFormulas.r k ≤ |x - s| := by
      by_contra h'
      exact hxN (hsub' (by
        rw [Metric.mem_ball, Real.dist_eq]
        exact (not_le.1 h').trans hk))
    rcases le_abs'.1 hfar with hl | hr
    · have h' : x ≤ min y.1 (s - ReadFormulas.r k) := le_min hxT' (by linarith)
      exact Iic_all (g := fun t => dist (recPos (d.z 0) r s) (recPos (d.z 0) r t))
        ((hdist s).mono (Iic_subset_Iic.2 (min_le_left _ _))) (fun q => (hK q).1) h'
    · have hkT : s + ReadFormulas.r k ≤ y.1 := by linarith
      exact Icc_all (g := fun t => dist (recPos (d.z 0) r s) (recPos (d.z 0) r t))
        ((hdist s).mono fun t ht => ht.2) (fun q => (hK q).2 hkT) ⟨by linarith, hxT'⟩
  have hp0 : a.pos s ≠ 0 := fun h => hpz (by rw [hPs, h, zero_add])
  have htz : Tendsto (fun i => d.z (r.2.2.2 i) - d.z 0) atTop (𝓝 (a.pos s)) := by
    have := htend.sub_const (d.z 0)
    change Tendsto _ atTop (𝓝 (recPos (d.z 0) r s - d.z 0)) at this
    rwa [hPs, add_sub_cancel_right] at this
  let F' : Flattening :=
    ⟨(Homeomorph.addRight (d.z 0)).trans F.F, fun z w => F.L (z + d.z 0) (w + d.z 0)⟩
  have hF' : ∀ z, F'.F z = F.F (z + d.z 0) := fun z => rfl
  have hlift' : PairLift univ F'.F F'.L := by
    refine ⟨hF.1.comp (Continuous.continuousOn (((continuous_fst.add continuous_const).prodMk
      (continuous_snd.add continuous_const)))) (fun p hp => ⟨trivial, trivial,
        fun h => hp.2.2 (add_right_cancel h)⟩), fun z _ w _ hzw => ?_⟩
    have h := hF.2 (z + d.z 0) trivial (w + d.z 0) trivial (fun h => hzw (add_right_cancel h))
    rw [add_sub_add_right_eq_sub] at h
    exact h
  have hstraight : F'.straight a s := by
    obtain ⟨h0, k, hkT, him, hmono⟩ := hstr
    have hr := r_pos k
    refine ⟨hlift', by rw [hF', ← hPs]; exact h0, Ioo (s - ReadFormulas.r k) (s + ReadFormulas.r k),
      Ioo_mem_nhds (by linarith) (by linarith), ?_⟩
    set W := Ioo (s - ReadFormulas.r k) (s + ReadFormulas.r k) with hW
    have habs : ∀ x ∈ W, |x - s| < ReadFormulas.r k := fun x hx => by
      rw [abs_lt]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hWT : W ⊆ Iic y.1 := fun x hx => show x ≤ y.1 by linarith [hx.2]
    have hco : ContinuousOn (fun x => F'.F (a.pos x)) W :=
      F'.F.continuous.comp_continuousOn (hcont.mono hWT)
    have hre : ContinuousOn (fun x => (F'.F (a.pos x)).re) W :=
      Complex.continuous_re.comp_continuousOn hco
    have him' : ContinuousOn (fun x => (F'.F (a.pos x)).im) W :=
      Complex.continuous_im.comp_continuousOn hco
    have hq : ∀ q : ℚ, (q : ℝ) ∈ W → F'.F (a.pos q) = F.F (recPos (d.z 0) r q) :=
      fun q hq => by rw [hF', hrec q (hWT hq)]
    have hz : ∀ x ∈ W, (F'.F (a.pos x)).im = 0 := by
      have heq : EqOn (fun x => (F'.F (a.pos x)).im) (fun _ => 0)
          (W ∩ range ((↑) : ℚ → ℝ)) := by
        rintro _ ⟨hx, q, rfl⟩
        show (F'.F (a.pos q)).im = 0
        rw [hq q hx]; exact him q (habs _ hx)
      intro x hx
      exact heq.of_subset_closure him' continuousOn_const inter_subset_left
        (Rat.denseRange_cast.open_subset_closure_inter isOpen_Ioo) hx
    have hrat : ∀ q q' : ℚ, (q : ℝ) ∈ W → (q' : ℝ) ∈ W → (q : ℝ) < q' →
        (F'.F (a.pos q)).re < (F'.F (a.pos q')).re := fun q q' h1 h2 hlt => by
      rw [hq q h1, hq q' h2]
      exact hmono q q' (habs _ h1) (habs _ h2) hlt
    refine ⟨fun x hx z hz' hxz => ?_, hz⟩
    obtain ⟨q, hxq, hqz⟩ := exists_rat_btwn hxz
    obtain ⟨q', hqq', hq'z⟩ := exists_rat_btwn hqz
    have hqN : (q : ℝ) ∈ W := ⟨hx.1.trans hxq, hqz.trans hz'.2⟩
    have hq'N : (q' : ℝ) ∈ W := ⟨hqN.1.trans hqq', hq'z.trans hz'.2⟩
    have h1 : (F'.F (a.pos x)).re ≤ (F'.F (a.pos q)).re := by
      have hV : Ioo (s - ReadFormulas.r k) (q : ℝ) ⊆ W := Ioo_subset_Ioo_right hqN.2.le
      haveI := mem_closure_iff_nhdsWithin_neBot.1
        (Rat.denseRange_cast.open_subset_closure_inter isOpen_Ioo
          (show x ∈ Ioo (s - ReadFormulas.r k) (q : ℝ) from ⟨hx.1, hxq⟩))
      refine le_of_tendsto ((hre.continuousAt (isOpen_Ioo.mem_nhds hx)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioo (s - ReadFormulas.r k) (q : ℝ) ∩ range ((↑) : ℚ → ℝ)))) ?_
      refine eventually_nhdsWithin_of_forall ?_
      rintro _ ⟨hp, p, rfl⟩
      exact (hrat p q (hV hp) hqN hp.2).le
    have h2 : (F'.F (a.pos q')).re ≤ (F'.F (a.pos z)).re := by
      have hV : Ioo (q' : ℝ) (s + ReadFormulas.r k) ⊆ W := Ioo_subset_Ioo_left hq'N.1.le
      haveI := mem_closure_iff_nhdsWithin_neBot.1
        (Rat.denseRange_cast.open_subset_closure_inter isOpen_Ioo
          (show z ∈ Ioo (q' : ℝ) (s + ReadFormulas.r k) from ⟨hq'z, hz'.2⟩))
      refine ge_of_tendsto ((hre.continuousAt (isOpen_Ioo.mem_nhds hz')).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioo (q' : ℝ) (s + ReadFormulas.r k) ∩ range ((↑) : ℚ → ℝ)))) ?_
      refine eventually_nhdsWithin_of_forall ?_
      rintro _ ⟨hp, p, rfl⟩
      exact (hrat q' p hq'N (hV hp) hp.1).le
    exact h1.trans_lt ((hrat q q' hqN hq'N hqq').trans_le h2)
  refine ⟨hsT, hiso', hp0, htz, F', hstraight,
    eventually_atTop.2 ⟨N, fun m hm => ?_⟩⟩
  rw [hF', sub_add_cancel]
  exact hN m hm

/-- On a regular sample an eligible trial satisfies the formula for one flattening. -/
theorem eligF_of_eligible {d : Exp Ω} {k : ℝ} (hv : d.valid k) {F : Noise → Flattening}
    (hf : flatFamily F) : ∀ᵐ x ∂d.P, d.eligible k x → ∃ w, eligF d (F w) (d.rc x) := by
  have hγ : AEMeasurable (fun x => d.γ x 0) d.P := (hv.1.2.2.2.2.1 0).2.1
  obtain ⟨hE, hgood⟩ := raySupport hv 0
  filter_upwards [ae_of_ae_map hγ hgood, hv.2.1.2] with x hg hl
  have hreg : Transfer.regular d.b.U (d.z 0) (d.γ x 0) := regular_of_goodRay hE hg
  have hpos : ∀ t ≤ d.T x,
      recPos (d.z 0) (d.rc x) t = (Passage.ray d.b.U (d.z 0) (d.γ x 0) k d.θ).pos t :=
    fun t ht => recPos_rc (k := k) hreg hl ht
  have hsees : Sees (Passage.ray d.b.U (d.z 0) (d.γ x 0) k d.θ) (d.z 0)
      (fun m => Ray.endTime (around d.b.U (d.z 0)) (d.γ x 0) m)
      (Passage.ray d.b.U (d.z 0) (d.γ x 0) k d.θ).pos
      (Passage.ray d.b.U (d.z 0) (d.γ x 0) k d.θ).arg :=
    ⟨fun _ => Iff.rfl, (ArcSample hreg.2.2.2.2 k d.θ).1, fun _ _ => rfl, fun _ _ _ _ => rfl⟩
  have hTI : d.T x ∈ (Passage.ray d.b.U (d.z 0) (d.γ x 0) k d.θ).I := hl
  rintro ⟨hsT, hiso, hpz, hinj, hnz, htend, f, hstr, hev⟩
  have hps := hpos _ hsT.le
  obtain ⟨w, hF, -⟩ := hf.2.2.2 f hstr.1
  have hstrw : (F w).straight (Passage.ray d.b.U (d.z 0) (d.γ x 0) k d.θ) (d.s x) :=
    ⟨hf.2.2.1 w, by rw [hF]; exact hstr.2⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  refine ⟨w, hsT, (IsoF_congr hpos hsT.le).2 ((iso_iff hsees hTI hsT).1 hiso), ?_, hinj, hnz,
    ?_, (StraightF_congr hpos hsT.le).2
      ((straight_iff hsees (hf.2.2.1 w) hTI hsT).1 hstrw), N, fun m hm => ?_⟩
  · exact fun he => hpz (hps.symm.trans he)
  · change Tendsto (fun m => d.z (d.i x m)) atTop (𝓝 (recPos (d.z 0) (d.rc x) (d.s x)))
    rw [hps]
    exact htend
  · rw [hF]
    exact hN m hm

theorem locateRecord {k : ℝ} {d : Exp Ω} {j : ℕ} {p : d.Plan}
    (hd : d.valid k) (hp : d.prepared k j p)
    {n : ℕ} {A : Set Rc} {Y : Rc → ℝ × PlaneRay}
    (ha : MeasurableSet A) (hy : Measurable Y)
    (hr : ∀ᵐ x ∂d.P, (d.rc x ∈ A ↔ strictAt d n x) ∧
        (d.rc x ∈ A → Y (d.rc x) = restored n (d.rc x)))
    (hc : ∀ᵐ r ∂d.P.map d.rc, r ∈ A → Y r = restored n r) :
    ∀ᵐ r ∂d.P.map d.rc, r ∈ A → r ∈ p.E →
      ExitReg (ctr d) (restored n r).2 r.1.1 → located d r (restored n r) := by
  have hm : AEMeasurable d.rc d.P := hp.2.2.2.2.2.2.2.2.1.1
  have hpE : MeasurableSet p.E := hp.2.2.2.2.2.2.2.2.2.1
  have hpEx : ∀ᵐ x ∂d.P, d.rc x ∈ p.E ↔ d.eligible k x := hp.2.2.2.2.2.2.2.2.2.2.1
  have : IsProbabilityMeasure d.P := hd.1.2.2.1
  obtain ⟨F, hf⟩ := flattenings
  have hex : exhibits fun r : Rc => ∃ w, eligF d (F w) r :=
    ⟨{x | eligF d (F x.2) x.1}, measurableSet_setOfPred.2 (measurable_eligF d hf),
      fun _ => Iff.rfl⟩
  obtain ⟨S, hS, hSv⟩ := version hex (d.P.map d.rc)
  have h1 : ∀ᵐ r ∂d.P.map d.rc, r ∈ p.E → r ∈ S := by
    refine (ae_map_iff hm (hpE.imp hS)).2 ?_
    filter_upwards [hpEx, eligF_of_eligible hd hf, ae_of_ae_map hm hSv] with x h1 h2 h3 hE
    exact h3.2 (h2 (h1.1 hE))
  set G : Set Rc := {r | (∀ m, r.1.2 m ∈ planeCont) ∧
    ∀ m, n ≤ m → ∀ q : ℚ, (q : ℝ) ≤ r.1.1 → (r.1.2 m).η q = (r.1.2 n).η q} with hGdef
  have hG : MeasurableSet G := by
    have hmm : ∀ m, Measurable fun r : Rc => r.1.2 m := fun m =>
      (measurable_pi_apply m).comp (measurable_snd.comp measurable_fst)
    refine measurableSet_setOfPred.2 (Measurable.and (Measurable.forall fun m => ?_)
      (Measurable.forall fun m => ?_))
    · exact measurableSet_setOfPred.1 (measurableSet_planeCont.preimage (hmm m))
    · refine (measurableSet_setOfPred.1 (MeasurableSet.const (n ≤ m))).imp
        (Measurable.forall fun q => ?_)
      refine (measurableSet_setOfPred.1 (measurableSet_le measurable_const
        (measurable_fst.comp measurable_fst))).imp ?_
      exact measurableSet_setOfPred.1 (measurableSet_eq_fun
        ((N24_5.measurable_rayη q).comp (hmm m)) ((N24_5.measurable_rayη q).comp (hmm n)))
  have h2 : ∀ᵐ r ∂d.P.map d.rc, r ∈ A → r ∈ G := by
    refine (ae_map_iff hm (ha.imp hG)).2 ?_
    have hγ : AEMeasurable (fun x => d.γ x 0) d.P := (hd.1.2.2.2.2.1 0).2.1
    obtain ⟨hE, hgood⟩ := raySupport hd 0
    filter_upwards [ae_of_ae_map hγ hgood, hr] with x hg hrx hA
    obtain ⟨hE', hcc, hreg, -, -⟩ := regular_of_goodRay hE hg
    have ho := fun m => StageOrder hE' hcc hreg m
    have hmono : StrictMono (Ray.endTime (around d.b.U (d.z 0)) (d.γ x 0)) :=
      strictMono_nat_of_lt_succ fun m => (ho m).1
    have hT : d.T x < Ray.endTime (around d.b.U (d.z 0)) (d.γ x 0) n := hrx.1.1 hA
    have hcont : ∀ m, (d.rc x).1.2 m ∈ planeCont := fun m =>
      history_mem_planeCont (around d.b.U (d.z 0)) (fun i => (hreg i).1) (d.T x) m
    refine ⟨hcont, fun m hmn q hq => ?_⟩
    change (q : ℝ) ≤ d.T x at hq
    have hst : ∀ i, n ≤ i → ((d.rc x).1.2 i).η q =
        (Ray.atClock (around d.b.U (d.z 0)) (d.γ x 0) q).η q := by
      intro i hi
      rw [(ReadLogStage ho (hq.trans (hT.le.trans (hmono.monotone hi)))).2]
      show (d.γ x 0 i).η (min (d.T x) q) = (d.γ x 0 i).η (min q q)
      rw [min_eq_right hq, min_self]
    rw [hst m hmn, hst n le_rfl]
  filter_upwards [h1, h2, hSv] with r h1 h2 h3 hA hE hreg
  obtain ⟨w, hw⟩ := h3.1 (h1 hE)
  obtain ⟨hcont, hst⟩ := h2 hA
  have hη : ∀ t ≤ r.1.1, (restored n r).2.η t = (r.1.2 n).η t := fun t _ => rfl
  refine located_of_eligF (hf.2.2.1 w) rfl hreg (fun t ht => ?_) hw
  rw [hη t ht]
  have hev : ∀ m, n ≤ m → (planeContinuous (r.1.2 m)).η t = (r.1.2 n).η t := by
    intro m hmn
    rw [planeContinuous_eq_of_mem (hcont m)]
    have hcm : Continuous (r.1.2 m).η := by
      have := (planeContinuous_cont (r.1.2 m)).1.2
      rwa [planeContinuous_eq_of_mem (hcont m)] at this
    have hcn : Continuous (r.1.2 n).η := by
      have := (planeContinuous_cont (r.1.2 n)).1.2
      rwa [planeContinuous_eq_of_mem (hcont n)] at this
    have heq : EqOn (r.1.2 m).η (r.1.2 n).η (Iio r.1.1 ∩ range ((↑) : ℚ → ℝ)) := by
      rintro _ ⟨hx, q, rfl⟩
      exact hst m hmn q (le_of_lt hx)
    have hcl : Iic r.1.1 ⊆ closure (Iio r.1.1 ∩ range ((↑) : ℚ → ℝ)) := by
      rw [← closure_Iio r.1.1]
      exact closure_minimal (Rat.denseRange_cast.open_subset_closure_inter isOpen_Iio)
        isClosed_closure
    exact heq.closure hcm hcn (hcl ht)
  show limUnder atTop (fun m => (planeContinuous (r.1.2 m)).η t) + d.z 0 = _
  rw [(tendsto_const_nhds.congr' ((eventually_ge_atTop n).mono fun m hmn =>
    (hev m hmn).symm)).limUnder_eq]

end Items

end IGBlueprint.Lib.N27_1.Q025
