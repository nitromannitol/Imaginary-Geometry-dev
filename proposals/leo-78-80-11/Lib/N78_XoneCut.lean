import IGBlueprint.Lib.N6_5InitialCouple
import IGBlueprint.Lib.N7_1
import IGBlueprint.Lib.N4_6Zip
import IGBlueprint.Lib.N77_5Tips
import IGBlueprint.Lib.LiftedFuture
import IGBlueprint.Lib.N15_3Up
import IGBlueprint.Lib.N78_XoneFinPts

/-!
# One chordal curve after it reached a ball (78.1, single tips): `CutStep`

* `zip_preimage`: a real point off the first part of the path has at most one real preimage under the chart of the rest (the value of the forward map).
* `rest_misses`: at the first hit of a closed set without `0`, given the first part, every real point off it is almost surely missed by the rest.
* `cutStep : CutStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real Classical ENNReal NNReal

namespace IGBlueprint.Lib.N78_XoneCut

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N78_XoneFin

/-- **A real point off the first part has at most one real preimage** under the chart of the rest. The proof is the one of
`N6_5.zipChart_pos_ne_neg_real`. -/
theorem zip_preimage {a : Stage} (ha : a ∈ StrongMarkov.GoodSt) {t : ℝ≥0} (ht : 0 < t) {u x : ℝ} (hx : x ≠ 0)
    (hmiss : realPt x ∉ (a.segment t).trace) (heq : a.zipChart t (realPt u) = realPt x) :
    (u : ℂ) = QuantumZipper.fwdMap a.toDrive.realDriver t (x : ℂ) := by
  have hW : Continuous a.toDrive.realDriver := ha.2.2.1.1.comp continuous_real_toNNReal
  have hW0 : a.toDrive.realDriver 0 = 0 := by
    show a.W (0 : ℝ).toNNReal = 0; rw [Real.toNNReal_zero, ha.2.2.2]
  have hZspec := Classical.epsilon_spec (N6_3.ext_unzip ha.2.2.1.1 ha.2.2.2 ha.1 ha.2.1 ht)
  obtain ⟨U, hUcomp, hUch⟩ := StrongMarkov.zipChart_chord ha.2.2.1 ha.2.2.2 ha.1 ha.2.1 ht
  -- `U = pt '' (H \ fwdHull W t)`.
  have hU_eq : U = pt '' (QuantumZipper.H \ QuantumZipper.fwdHull a.toDrive.realDriver t) := by
    rw [← QuantumZipper.RS.image_fwdMapInv_H hW hW0 (NNReal.coe_nonneg t)]
    have him := hUch.1.1.2.2.1.image_eq
    rw [← him]
    ext z; constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨ζ, hζ, rfl⟩ := hw
      exact ⟨a.unzip t ζ, ⟨ζ, hζ, rfl⟩, (hZspec.2 ζ hζ).symm⟩
    · rintro ⟨_, ⟨ζ, hζ, rfl⟩, rfl⟩
      exact ⟨pt ζ, ⟨ζ, hζ, rfl⟩, hZspec.2 ζ hζ⟩
  -- Since `realPt x = a.zipChart t (realPt u) ∈ closure U` and `realPt x ∉ (a.segment t).trace`,
  -- `(x : ℂ) ∉ closure (fwdHull W t)`.
  have hx_not_hull : (x : ℂ) ∉ closure (QuantumZipper.fwdHull a.toDrive.realDriver t) := by
    have hcl_tr : IsClosed (a.segment t).trace := (N4_1.isCompact_trace _).isClosed
    have hopen : IsOpen ((a.segment t).traceᶜ) := hcl_tr.isOpen_compl
    have hx_open : (x : ℂ) ∈ pt ⁻¹' (a.segment t).traceᶜ := hmiss
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (hopen.preimage OnePoint.continuous_coe) (x : ℂ) hx_open
    have hconn : IsConnected (Metric.ball (x : ℂ) δ ∩ QuantumZipper.H) := by
      have hconv : Convex ℝ (Metric.ball (x : ℂ) δ ∩ QuantumZipper.H) :=
        (convex_ball (x : ℂ) δ).inter (convex_halfSpace_im_gt 0)
      refine ⟨⟨(x : ℂ) + ((δ / 2 : ℝ) : ℂ) * Complex.I, ?_, ?_⟩, hconv.isPreconnected⟩
      · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
        linarith
      · show 0 < ((x : ℂ) + ((δ / 2 : ℝ) : ℂ) * Complex.I).im; simp; linarith
    have hsub_compl : pt '' (Metric.ball (x : ℂ) δ ∩ QuantumZipper.H) ⊆ half \ (a.segment t).trace := by
      rintro _ ⟨z, ⟨hzb, hzH⟩, rfl⟩
      exact ⟨⟨z, hzH, rfl⟩, hball hzb⟩
    have hx_clU : realPt x ∈ closure U := by
      rw [← heq]
      have hmaps : MapsTo (a.zipChart t) half U := hUch.1.1.2.2.1.mapsTo
      exact closure_mono hmaps.image_subset
        (hUch.1.2.image_closure ⟨realPt u, N9_8.realPt_mem_closure_half u, rfl⟩)
    have hne_inter : (pt '' (Metric.ball (x : ℂ) δ ∩ QuantumZipper.H) ∩ U).Nonempty := by
      have hnb : pt '' Metric.ball (x : ℂ) δ ∈ 𝓝 (realPt x) :=
        (OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball).mem_nhds ⟨(x : ℂ), Metric.mem_ball_self hδ, rfl⟩
      obtain ⟨y, ⟨z, hzb, rfl⟩, hyU⟩ := mem_closure_iff_nhds.1 hx_clU _ hnb
      have hzH : z ∈ QuantumZipper.H := by
        rw [hU_eq] at hyU; obtain ⟨w, hw, hwz⟩ := hyU
        exact OnePoint.coe_injective hwz ▸ hw.1
      exact ⟨pt z, ⟨z, ⟨hzb, hzH⟩, rfl⟩, hyU⟩
    have hball_sub_U : pt '' (Metric.ball (x : ℂ) δ ∩ QuantumZipper.H) ⊆ U := by
      have hconn_pt : IsPreconnected (pt '' (Metric.ball (x : ℂ) δ ∩ QuantumZipper.H)) :=
        hconn.isPreconnected.image pt OnePoint.continuous_coe.continuousOn
      obtain ⟨z0, hz0_sub, hz0_eq⟩ := hUcomp
      obtain ⟨w, hw1, hw2⟩ := hne_inter
      rw [hz0_eq] at hw2 ⊢
      exact (hconn_pt.subset_connectedComponentIn hw1 hsub_compl).trans
        (by rw [← connectedComponentIn_eq hw2])
    intro hmem_cl
    obtain ⟨w, hwb, hwh⟩ := mem_closure_iff_nhds.1 hmem_cl (Metric.ball (x : ℂ) δ)
      (isOpen_ball.mem_nhds (Metric.mem_ball_self hδ))
    have hwH : w ∈ QuantumZipper.H := hwh.1
    have hptU : pt w ∈ U := hball_sub_U ⟨w, ⟨hwb, hwH⟩, rfl⟩
    rw [hU_eq] at hptU
    obtain ⟨w', hw', hww⟩ := hptU
    exact hw'.2 (OnePoint.coe_injective hww ▸ hwh)
  obtain ⟨v, hv⟩ := InteractingSLE.Supp8.BHMean.exists_isForwardSol_of_notMem_closure
    hW hW0 (NNReal.coe_nonneg t) hx_not_hull hx
  have hlim_fwd := InteractingSLE.tendsto_fwdMap_of_isForwardSol_real hW hW0 (NNReal.coe_nonneg t) hv
  rw [← InteractingSLE.fwdMap_eq_of_isForwardSol hW hv ⟨NNReal.coe_nonneg t, le_rfl⟩] at hlim_fwd
  -- Take `z_n = u + i / (n + 1) ∈ H`, converging to `u` in `closure half`.
  let zn : ℕ → ℂ := fun n => (u : ℂ) + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I
  have hznH : ∀ n, zn n ∈ QuantumZipper.H := fun n => by
    show 0 < (zn n).im; simp only [zn, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add, add_zero]
    rw [Complex.ofReal_re]; positivity
  have hzn_lim : Tendsto zn atTop (𝓝 (u : ℂ)) := by
    have h0 : Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1) : ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa [zn] using tendsto_const_nhds.add ((Complex.continuous_ofReal.tendsto 0 |>.comp h0).mul tendsto_const_nhds)
  have hpt_lim : Tendsto (fun n => pt (zn n)) atTop (𝓝[closure half] (realPt u)) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨OnePoint.continuous_coe.continuousAt.tendsto.comp hzn_lim,
      Eventually.of_forall fun n => subset_closure ⟨zn n, hznH n, rfl⟩⟩
  have hwn_lim_pt : Tendsto (fun n => pt (a.unzip t (zn n))) atTop (𝓝 (realPt x)) := by
    let Zf : SphereMap := Classical.epsilon fun y => ContinuousOn y (closure half) ∧
      ∀ z ∈ QuantumZipper.H, y (pt z) = pt (a.unzip t z)
    have h1 : Tendsto (fun n => Zf (pt (zn n))) atTop (𝓝 (Zf (realPt u))) :=
      (hZspec.1 (realPt u) (N9_8.realPt_mem_closure_half u)).tendsto.comp hpt_lim
    have hzu : Zf (realPt u) = realPt x := heq
    rw [hzu] at h1
    exact h1.congr fun n => hZspec.2 (zn n) (hznH n)
  have hwn_lim : Tendsto (fun n => a.unzip t (zn n)) atTop (𝓝[QuantumZipper.H] (x : ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun n => QuantumZipper.RS.fwdMapInv_mem_H hW hW0 (NNReal.coe_nonneg t) (hznH n)⟩
    have hpt' : Tendsto (OnePoint.some ∘ fun n => a.unzip t (zn n)) atTop (𝓝 (OnePoint.some (x : ℂ))) := hwn_lim_pt
    exact (OnePoint.isOpenEmbedding_coe (X := ℂ)).isInducing.tendsto_nhds_iff.2 hpt'
  have hlim1 : Tendsto (fun n => QuantumZipper.fwdMap a.toDrive.realDriver t (a.unzip t (zn n)))
      atTop (𝓝 (QuantumZipper.fwdMap a.toDrive.realDriver t (x : ℂ))) := hlim_fwd.comp hwn_lim
  have hlim2 : Tendsto (fun n => QuantumZipper.fwdMap a.toDrive.realDriver t (a.unzip t (zn n)))
      atTop (𝓝 (u : ℂ)) :=
    hzn_lim.congr fun n => (QuantumZipper.RS.fwdMap_fwdMapInv hW hW0 (NNReal.coe_nonneg t) (hznH n)).symm
  exact tendsto_nhds_unique hlim2 hlim1

/-- After the first hit of a closed set, given the first part, the rest misses every real point off the first part. -/
theorem rest_misses {k : ℝ} (hk : ordinary k) {w : Word} (hw : w.legal) {S : PrefixStop} (hS : S.Valid)
    (hc0 : StrongMarkov.c0 ∉ S.hits) :
    Conditional ((chordal k w).restrict S.live) S.cut S.tail
      (fun c ν => ∀ x : ℝ, x ≠ 0 → realPt x ∉ c.trace → ∀ᵐ d ∂ν, realPt x ∉ d.trace) := by
  obtain ⟨K, hG, hR⟩ := N6_5.restart_word_legal hk.1 hw hS hc0
  refine ⟨K, hG, hR.mono ?_⟩
  rintro c ⟨U, f, ν', -, hf, ⟨a, t, ha, ht, hs, hz⟩, hl, rfl, hm, hmap⟩ x hx0 hx
  have hM : MeasurableSet {d : Curve | realPt x ∉ d.trace} := (N15_3.measurableSet_mem_trace' (realPt x)).compl
  rw [← hmap, ae_map_iff hm hM]
  have hfin : c.finish ∈ c.trace := ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  -- the only candidate
  set u : ℝ := (QuantumZipper.fwdMap a.toDrive.realDriver t (x : ℂ)).re with hu
  have hz' : ∀ z : ℂ, 0 < z.im → f (pt z) = pt (a.unzip t z) := fun z h => by
    rw [hz (subset_closure ⟨z, h, rfl⟩)]
    exact (LiftedFuture.zipChart_spec ha ht).2 z h
  have huniq : ∀ v : ℝ, f (realPt v) = realPt x → v = u := by
    intro v hv
    rw [hz (N9_8.realPt_mem_closure_half v)] at hv
    have h := congrArg Complex.re (zip_preimage ha ht hx0 (by rw [hs]; exact hx) hv)
    simpa using h
  have hpre : ∀ q ∈ closure half, f q = realPt x → u ≠ 0 ∧ q = realPt u := by
    intro q hq e
    have h1 : ∀ v : ℝ, q = realPt v → u ≠ 0 ∧ q = realPt u := by
      intro v hv
      have h2 : v = u := huniq v (hv ▸ e)
      refine ⟨fun h0 => hx ?_, h2 ▸ hv⟩
      have h3 : f (pt 0) = realPt x := by
        rw [← e, hv, h2, h0]; simp [realPt]
      rw [← h3, hf.2.1]; exact hfin
    rcases N1_1.mem_cl_cases hq with rfl | ⟨z, hz, rfl⟩
    · exact absurd (e.symm.trans hf.2.2) (OnePoint.coe_ne_infty _)
    · rcases (show (0 : ℝ) ≤ z.im from hz).lt_or_eq with h | h
      · exfalso
        have h2 := e
        rw [hz' z h] at h2
        have h3 := congrArg Complex.im (OnePoint.coe_injective h2)
        have h4 : 0 < (a.unzip t z).im := QuantumZipper.RS.fwdMapInv_mem_H
          (ha.2.2.1.1.comp continuous_real_toNNReal) (by
            show a.W (0 : ℝ).toNNReal = 0; rw [Real.toNNReal_zero, ha.2.2.2]) (NNReal.coe_nonneg t) h
        rw [Complex.ofReal_im] at h3
        exact h4.ne' h3
      · exact h1 z.re (congrArg pt (Complex.ext rfl (by simp [← h])))
  have hnull : ∀ᵐ d ∂chordal k (StrongMarkov.segWord w c), u ≠ 0 → realPt u ∉ d.trace := by
    by_cases h0 : u = 0
    · exact ae_of_all _ fun d h => absurd h0 h
    · rcases lt_or_gt_of_ne h0 with h | h
      · exact (N5_3.ae_ordinary_word_polar hk hl (side := .left) (x := u) (by show 0 < (-1 : ℝ) * u; linarith)).mono
          fun d hd _ => hd
      · exact (N5_3.ae_ordinary_word_polar hk hl (side := .right) (x := u) (by show 0 < (1 : ℝ) * u; linarith)).mono
          fun d hd _ => hd
  filter_upwards [hnull, N5_3.ae_legal_chord hk hl] with d hd hc
  intro hmem
  have hmem : realPt x ∈ (d.map f).trace := hmem
  rw [N19_2.trace_map_eq hc.2.2.2 hf.1.2] at hmem
  obtain ⟨q, hq, e⟩ := hmem
  obtain ⟨h0, rfl⟩ := hpre q (hc.2.2.2 hq) e
  exact hd h0 hq

/-- The part up to a valid stop, and the rest, make the whole path. -/
theorem trace_cut_tail {S : PrefixStop} (hS : S.Valid) {y : Curve} (hy : y ∈ S.hits) :
    y.trace ⊆ (S.cut y).trace ∪ (S.tail y).trace := by
  obtain ⟨t, ht, e⟩ := (hS.2.2 y hy).1
  obtain ⟨s, hs, e1, e2⟩ : ∃ s ∈ unitInterval, y.part 0 s = S.cut y ∧ y.part s 1 = S.tail y :=
    Classical.epsilon_spec (p := fun c => ∃ t ∈ unitInterval, y.part 0 t = S.cut y ∧ y.part t 1 = c)
      ⟨_, t, ht, e, rfl⟩
  rw [← e1, ← e2, N15_1.trace_part y le_rfl hs.1 hs.2, N15_1.trace_part y hs.1 hs.2 le_rfl]
  rintro _ ⟨r, hr, rfl⟩
  rcases le_total r s with h | h
  · exact Or.inl ⟨r, ⟨hr.1, h⟩, rfl⟩
  · exact Or.inr ⟨r, ⟨h, hr.2⟩, rfl⟩

theorem isClosed_bal (d : ℚ × ℚ × ℚ) : IsClosed (bal d) :=
  ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed

/-- A path which begins in the set is cut at its first point. -/
theorem through_start {y : Curve} {E : Set Sph} (h : y.start = pt 0) (h0 : pt 0 ∈ E) :
    y.through E = StrongMarkov.c0 := by
  have h1 : y.firstTime E = 0 := le_antisymm
    (N15_3G1Cut.firstTime_le ⟨le_rfl, zero_le_one⟩ (by rw [show y.run 0 = pt 0 from h]; exact h0)) (N15_3G1Cut.firstTime_mem y E).1
  unfold Curve.through Curve.part StrongMarkov.c0
  refine N6_3.ofFun_congr fun s _ => ?_
  rw [h1]
  simpa using (show y.run 0 = pt 0 from h)

theorem word_legal (p : PairParameters) (hp : p.good) : p.word.legal := by
  have hlam : 0 < lam p.q := by
    have h0 : 0 < p.q := hp.1.1
    unfold lam InteractingSLE.sleLambda
    positivity
  refine N7_1.legal_adj ?_ ?_
  · have : 0 < (p.r - p.d) / lam p.q := div_pos (by linarith [hp.2.2]) hlam
    unfold PairParameters.left; linarith
  · have : 0 < p.d / lam p.q := div_pos hp.2.1 hlam
    unfold PairParameters.right; linarith

/-- **One chordal curve after it reached a ball.** -/
theorem cutStep : CutStep := by
  intro p hp d Z hZ
  have hk : ordinary p.q := ⟨hp.1.1, hp.1.2.le⟩
  have hw := word_legal p hp
  have hE := isClosed_bal d
  have hch := N5_3.ae_legal_chord hk hw
  by_cases h0 : pt 0 ∈ bal d
  · by_cases hz : Z StrongMarkov.c0 = 0
    · filter_upwards [hch] with y hy _
      rw [through_start hy.2.1 h0, hz, StrongMarkov.trace_c0]
      simp [realPt]
    · filter_upwards [hch, N77_5Tips.word_null p hp hz] with y hy h hm
      rw [through_start hy.2.1 h0] at hm
      exact absurd hm h
  set S := N4_6ClosedHit.closedHit (bal d) with hSd
  have hS : S.Valid := N4_6ClosedHit.closedHit_valid hE
  have hc0 : StrongMarkov.c0 ∉ S.hits := by
    change ¬ ¬ Disjoint StrongMarkov.c0.trace (bal d)
    rw [not_not, StrongMarkov.trace_c0, Set.disjoint_singleton_left]
    exact h0
  have : IsProbabilityMeasure (chordal p.q p.word) := StageLaw.isProbabilityMeasure_chordal hk.1 hw.1
  have : Nonempty Curve := ⟨StrongMarkov.c0⟩
  obtain ⟨K, hG, hR⟩ := rest_misses hk hw hS hc0
  obtain ⟨κ, hκ, hκK, hpair⟩ := N1_1.map_pair_eq_compProd hG
  have : BorelSpace Sph := ⟨rfl⟩
  have hr : Measurable fun c : Curve => realPt (Z c) :=
    (OnePoint.continuous_coe.comp Complex.continuous_ofReal).measurable.comp hZ
  let N : Set (Curve × Curve) := {q | Z q.1 ≠ 0 ∧ realPt (Z q.1) ∉ q.1.trace ∧ realPt (Z q.1) ∈ q.2.trace}
  have hN : MeasurableSet N :=
    ((hZ.comp measurable_fst) (measurableSet_singleton 0)).compl.inter
      (((N15_3.measurableSet_mem_trace hr).preimage (measurable_fst.prodMk measurable_fst)).compl.inter
        (N15_3.measurableSet_mem_trace hr))
  have h1 : ∀ᵐ q ∂((chordal p.q p.word).restrict S.live).map S.cut ⊗ₘ κ, q ∉ N := by
    rw [Measure.ae_compProd_iff (p := fun q => q ∉ N) hN.compl]
    filter_upwards [hR, hκK] with c h2 h3
    rw [h3]
    by_cases hz : Z c ≠ 0 ∧ realPt (Z c) ∉ c.trace
    · exact (h2 _ hz.1 hz.2).mono fun e he h => he h.2.2
    · exact ae_of_all _ fun e h => hz ⟨h.1, h.2.1⟩
  rw [← hpair] at h1
  have h2 := ae_imp_of_ae_restrict (ae_of_ae_map (hG.1.prodMk hG.2.1) h1)
  filter_upwards [h2, hch] with y hy hc hm
  change realPt (Z (S.cut y)) ∈ (S.cut y).trace
  have hm : realPt (Z (S.cut y)) ∈ y.trace := hm
  by_cases hh : y ∈ S.hits
  · by_cases he : S.cut y = y
    · rwa [he] at hm ⊢
    · by_contra hn
      refine hy ⟨hh, he⟩ ⟨fun hz => hn ?_, hn, (trace_cut_tail hS hh hm).resolve_left hn⟩
      obtain ⟨t, ht, e⟩ := (hS.2.2 y hh).1
      rw [hz, ← e, N15_1.trace_part y le_rfl ht.1 ht.2]
      exact ⟨0, ⟨le_rfl, ht.1⟩, by rw [show y.run 0 = pt 0 from hc.2.1]; simp [realPt]⟩
  · have hd : Disjoint y.trace (bal d) := not_not.1 hh
    have e : S.cut y = y := by
      have h3 : y.firstTime (bal d) = 1 := by
        refine le_antisymm (N15_3G1Cut.firstTime_mem y _).2 (le_csInf ⟨1, mem_insert _ _⟩ ?_)
        rintro s (rfl | ⟨hs, hs'⟩)
        · exact le_rfl
        · exact absurd hs' (Set.disjoint_left.1 hd ⟨s, hs, rfl⟩)
      show y.part 0 (y.firstTime (bal d)) = y
      rw [h3, N1_1.part_zero_one]
    rwa [e] at hm ⊢

end IGBlueprint.Lib.N78_XoneCut

#print axioms IGBlueprint.Lib.N78_XoneCut.cutStep
