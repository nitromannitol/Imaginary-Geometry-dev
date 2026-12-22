import IGBlueprint.Lib.Stm28_2
import IGBlueprint.Lib.N28_4FinFld
import IGBlueprint.Lib.N28_2FinRay
import IGBlueprint.Lib.N28_2FinFam

/-!
# Node 28.4: every visit is a fresh visit of a ray from a nearby seed

`twin_of_helper`: a helper of node 28.2 which passes the test `hb` runs along the plane ray from the
helper seed, so the visit has the germ of a fresh visit of that ray. `ae_twin`: for each seed, almost
surely at every time.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N28_4Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N22_1Fin

theorem LocArc.shiftBy {α β : ℝ → ℂ} {s : ℝ} (h : LocArc α s) (w : ℂ)
    (he : ∀ᶠ r in 𝓝 s, β r = α r + w) : LocArc β s := by
  obtain ⟨d, hd, hc, hi⟩ := h
  obtain ⟨ε, hε, hN⟩ := Metric.nhds_basis_closedBall.mem_iff.1 he
  rw [Real.closedBall_eq_Icc] at hN
  have h1 : Icc (s - min d ε) (s + min d ε) ⊆ Icc (s - d) (s + d) :=
    Icc_subset_Icc (by linarith [min_le_left d ε]) (by linarith [min_le_left d ε])
  have h2 : Icc (s - min d ε) (s + min d ε) ⊆ Icc (s - ε) (s + ε) :=
    Icc_subset_Icc (by linarith [min_le_right d ε]) (by linarith [min_le_right d ε])
  refine ⟨min d ε, lt_min hd hε, ?_, fun a ha b hb hab => hi (h1 ha) (h1 hb) ?_⟩
  · exact ((hc.mono h1).add continuousOn_const).congr fun r hr => hN (h2 hr)
  · have e1 : β a = α a + w := hN (h2 ha)
    have e2 : β b = α b + w := hN (h2 hb)
    rw [e1, e2] at hab
    exact add_right_cancel hab

theorem connected_trace {e : PlaneRay} (h0 : Tendsto e.η atBot (𝓝 0)) (hc : Continuous e.η) (t : ℝ) :
    IsConnected (e.trace t) := by
  have h1 : IsConnected (e.η '' Iic t) := isConnected_Iic.image _ hc.continuousOn
  refine h1.subset_closure (subset_insert _ _) ?_
  rintro _ (rfl | h)
  · refine mem_closure_of_tendsto h0 ?_
    filter_upwards [eventually_le_atBot t] with s hs using mem_image_of_mem _ hs
  · exact subset_closure h

variable {k : ℝ} {F : WPField (sd k).r → PlaneRay}

theorem twin_of_helper (hk : flowing k) (hG : PlaneGraph (sd k)) {h : PlaneField} {θ : ℝ} {γ : Ray}
    {e : PlaneRay} {j : ℤ} (hn : Nice e) (hγ : γ = (e.addIndex j).sequence) {z : ℕ → ℂ}
    (hread : ∀ i a b, Pr (cw a) (cw b) →
      lg hk hG (cw a) (cw b) ((nf (sd k).r (z i) (θ * (sd k).σ) h).part (cw b)) =
        (ray F θ (z i) h).exitPath (cw a))
    (hni : ∀ i, Nice (ray F θ (z i) h)) {s : ℝ}
    (H : helperAt (U := ⊤) h γ (sd k) θ s 0 z (hb hk hG)) :
    ∃ i u, Fr (ln F θ (z i) h) u ∧ Germ (pos e 0) (ln F θ (z i) h) s u := by
  obtain ⟨V, O, l, i, hV, hVc, hVU, hOV, hOc, hlz, hl, hm, hzi, y, hy, hfield, r, t, u, v, hrs, hst,
    hI, hfr, hear, hag⟩ := H
  have hβ : θ + ((0 : ℤ) : ℝ) * (sd k).r / (sd k).σ = θ := by push_cast; ring
  rw [hβ] at hy hfield hfr hear hag
  obtain ⟨hrg, hfi, hloc⟩ := hy hVU.1
  set c := Passage.ray V (z i) y.1 (sd k).q θ with hc
  have hcI : c.I = N25_6Fin.Alive (around V (z i)) y.1 := rfl
  have hvI : v ∈ c.I := hfr.2.1 ⟨hfr.1.le, le_rfl⟩
  have hvA : v ∈ N25_6Fin.Alive (around V (z i)) y.1 := hvI
  have hcpos : ∀ q ∈ c.I, c.pos q = N25_6Fin.posAt (around V (z i)) y.1 q + z i := fun q hq =>
    hfi.pos_eq hq
  obtain ⟨n, hvn, -, hpos⟩ := hfi.at_live hvA
  have hOVle : O ≤ V := subset_closure.trans hOV.2
  -- the past of the helper up to `v` is a connected compact set near its seed
  have hKO : (y.1 n).trace v ⊆ {w | w + z i ∈ points O} := by
    rintro _ (rfl | ⟨q, hq, rfl⟩)
    · show 0 + z i ∈ points O
      rwa [zero_add]
    · have hqI : q ∈ c.I := low_alive hvA hq
      have : c.pos q ∈ points O := hear (subset_closure ⟨q, ⟨hqI, hq⟩, rfl⟩)
      rw [hcpos q hqI, hpos q hq] at this
      exact this
  have hOi : IsOpen {w | w + z i ∈ points O} :=
    O.isOpen.preimage (continuous_id.add continuous_const)
  obtain ⟨a, ha1, ha2, ha3⟩ := exists_cw ((hrg.adm n).compact_trace v)
    (connected_trace (hrg.adm n).tendsto (hrg.adm n).continuous_η v) hOi hKO
  obtain ⟨b, hb1, hb2, hb3⟩ := exists_cw (compact_cw a) ha2.closure hOi ha3
  have h0a : (0 : ℂ) ∈ points (cw a) := ha1 (mem_insert _ _)
  have hPr : Pr (cw a) (cw b) := ⟨h0a, ha2, hb2, ⟨compact_cw a, hb1⟩, compact_cw b⟩
  have hbV : closure (points (cw b)) ⊆ points (around V (z i)) := fun w hw =>
    mem_around.2 (hOVle (hb3 hw))
  have haV : insideCompactly (cw a) (around V (z i)) :=
    ⟨compact_cw a, hb1.trans (subset_closure.trans hbV)⟩
  -- the two stopped traces coincide
  have hr := N21_2.seed_r_pos (good hk)
  have hmatch : reduceField (sd k).r (restrictField (cw b) y.2) =
      (nf (sd k).r (z i) (θ * (sd k).σ) h).part (cw b) := by
    refine field_match hr hOVle ?_ fun w hw => hb3 (subset_closure hw)
    rw [flow_field hk.1] at hfield
    rw [← hfield, neg_mul]
    rfl
  have hpath : (Ray.stop (around V (z i)) (cw a) y.1).exitPath (cw a) =
      (ray F θ (z i) h).exitPath (cw a) := by
    rw [← hloc a b hPr ⟨compact_cw b, hbV⟩, hmatch, hread i a b hPr]
  obtain ⟨N, hN⟩ := exists_level hrg.ex haV
  have hadm := hrg.adm_stop h0a haV
  set e1 := Ray.stop (around V (z i)) (cw a) y.1 with he1
  have hstop : e1 = (y.1 N).exitRay (cw a) := hrg.stop_eq h0a haV (subset_closure.trans hN)
  have hNl := (hrg.adm N).leaves
  have hNout : (y.1 N).η ((y.1 N).exitTime (exhauster (around V (z i)) N)) ∉ points (cw a) :=
    fun h1 => hNl.1 (hN (subset_closure h1))
  have hNW : Leaves (cw a) (y.1 N) :=
    leaves_of h0a (hrg.adm N).tendsto (hrg.adm N).continuous_η ⟨_, hNout⟩
  set T := (y.1 N).exitTime (cw a) with hT
  have hTe : T ≤ Ray.endTime (around V (z i)) y.1 N :=
    exitTime_le h0a (hrg.adm N).tendsto hNout
  have hT1 : e1.exitTime (cw a) = T := by
    rw [hstop]; exact exitTime_congr (SamePast.absolute (y.1 N) _) hNW le_rfl
  have heη : ∀ q ≤ T, e1.η q = N25_6Fin.posAt (around V (z i)) y.1 q := fun q hq => by
    rw [(hfi.walks.read (hq.trans hTe)).2, hstop]
    show (y.1 N).η (min T q) = _
    rw [min_eq_right hq]
  have hTI : Iic T ⊆ c.I := fun q hq => ⟨N, (show q ≤ T from hq).trans hTe⟩
  have hvT : v < T := by
    by_contra hcon
    have h1 : N25_6Fin.posAt (around V (z i)) y.1 T ∈ points (cw a) := by
      rw [hpos T (not_lt.1 hcon)]
      exact ha1 (mem_insert_of_mem _ ⟨T, not_lt.1 hcon, rfl⟩)
    rw [(hfi.walks.read hTe).2] at h1
    exact hNW.1 h1
  have hcp : IsPath c := hfi.isPath
  have hcL : ∀ q ∈ c.I, LocArc c.pos q := fun q hq => locArc_of (hcp.arc q hq)
  have hni' := hni i
  have hgeo1 : e1.geometricTo T := by
    have := hadm.geometricTo_le le_rfl
    rwa [hT1] at this
  have hgeo2 : (ray F θ (z i) h).geometricTo ((ray F θ (z i) h).exitTime (cw a)) :=
    (hni'.full.can.2 _).1
  have hiso := iso_of_prefix hgeo1 hgeo2
    (fun q hq => LocArc.shiftBy (hcL q (hTI hq.le)) (-z i) (by
      filter_upwards [Iio_mem_nhds hq] with q' hq'
      have hq2 : q' ≤ T := le_of_lt hq'
      rw [hcpos q' (hTI hq2), heη q' hq2, add_neg_cancel_right]))
    (fun q _ => LocArc.shiftBy ((hni'.ridge 0).arc q) 0 (Eventually.of_forall fun q' => by
      simp [pos]))
    (by
      have h1 : e1.prefixTo (e1.exitTime (cw a)) = _ := hpath
      rwa [hT1] at h1)
  obtain ⟨g, hg⟩ := hiso
  have hgpos : ∀ q : Iic T, ln F θ (z i) h (g q) = c.pos q := fun q => by
    rw [hcpos q (hTI q.2), ← heη q q.2, ← hg q]; rfl
  -- the piece of the given ray follows the helper
  have hap : (Passage.fromRay ⊤ 0 γ (sd k) θ 0).pos = pos e 0 := by
    rw [hγ]; exact funext hn.pos_eq
  have hpiece : arc (pos e 0) r t = arc c.pos u v := by
    have := hag.1
    rw [piece_arc, piece_arc, hap] at this
    exact this
  obtain ⟨τ, h1, h2, hτ⟩ := fol_of_piece (hrs.trans hst) hfr.1 (fun q _ => (hn.ridge 0).arc q)
    (fun q hq => hcL q (hfr.2.1 hq)) hpiece
  have hsI : s ∈ Ioo r t := ⟨hrs, hst⟩
  have hw1 : u < τ s := by
    rw [← h1]; exact hτ.mono ⟨le_rfl, (hrs.trans hst).le⟩ ⟨hrs.le, hst.le⟩ hrs
  have hw2 : τ s < v := by
    rw [← h2]; exact hτ.mono ⟨hrs.le, hst.le⟩ ⟨(hrs.trans hst).le, le_rfl⟩ hst
  have hwT : τ s ≤ T := (hw2.trans hvT).le
  have hg1 := germ_of_iso g hgpos ⟨τ s, hwT⟩ (hw2.trans hvT)
  refine ⟨i, g ⟨τ s, hwT⟩, ?_, (germ_of_fol hτ hsI).trans hg1⟩
  refine Fr.iso g hgpos ⟨τ s, hwT⟩ fun M hM => ?_
  have h3 := (hfr.2.2 (τ s) ⟨hw1.le, hw2.le⟩).2.2 M hM
  have hsub : Iic (τ s) ⊆ c.I := fun q hq => hTI (mem_Iic.2 (le_trans (mem_Iic.1 hq) hwT))
  rwa [inter_eq_right.2 hsub] at h3

/-! ### The almost sure statement -/

theorem Nice.good_seq {e : PlaneRay} (h : Nice e) (j : ℤ) (n : ℕ) :
    (e.addIndex j).sequence n ∈ N22_1Fin.Good :=
  ((h.fine j 0).walks |> fun _ => ((rg_plane (p := default) h.full j).adm n).good)

/-- The graph of a measurable reading of a sequence of good rays carries the joint law. -/
theorem ae_graph {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {S : Ω → Ray} (hS : Measurable S)
    (hg : ∀ᵐ x ∂P, ∀ n, S x n ∈ N22_1Fin.Good) :
    ∀ᵐ y ∂P.map (fun x => (x, S x)), y.2 = S y.1 := by
  have hm : Measurable fun x => (x, S x) := measurable_id.prodMk hS
  have h1 : MeasurableSet {y : Ω × Ray | (∀ n, y.2 n ∈ N22_1Fin.Good) ∧
      (∀ n, S y.1 n ∈ N22_1Fin.Good) ∧ encR y.2 = encR (S y.1)} := by
    refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_)
    · exact measurableSet_setOf.2 (Measurable.forall fun n => measurableSet_setOf.1
        (((measurable_pi_apply n).comp measurable_snd) N22_1Fin.measurableSet_good))
    · exact measurableSet_setOf.2 (Measurable.forall fun n => measurableSet_setOf.1
        (((measurable_pi_apply n).comp (hS.comp measurable_fst)) N22_1Fin.measurableSet_good))
    · exact measurableSet_eq_fun (measurable_encR.comp measurable_snd)
        (measurable_encR.comp (hS.comp measurable_fst))
  have h2 : ∀ᵐ y ∂P.map (fun x => (x, S x)), (∀ n, y.2 n ∈ N22_1Fin.Good) ∧
      (∀ n, S y.1 n ∈ N22_1Fin.Good) ∧ encR y.2 = encR (S y.1) :=
    (ae_map_iff hm.aemeasurable h1).2 (hg.mono fun x hx => ⟨hx, hx, rfl⟩)
  filter_upwards [h2] with y ⟨y1, y2, y3⟩
  rw [← decR_encR y1, y3, decR_encR y2]

/-- The frozen statement of node 28.2. -/
def Frozen28_2 : Prop := IGBlueprint.Lib.Stm.n28_2

theorem ae_twin_zero (hk : flowing k) (hG : PlaneGraph (sd k)) (hF : PlaneVersion (sd k) F)
    (hrep : representsReturns (sd k)) (θ : ℝ) {z : ℕ → ℂ} (hz : DenseRange z) :
    ∀ᵐ h ∂plaw (sd k), ∀ s, ∃ i u, Fr (ln F θ (z i) h) u ∧
      Germ (ln F θ 0 h) (ln F θ (z i) h) s u := by
  have hprob := isProb_plaw (good hk)
  obtain ⟨S, hSm, hS, hS'⟩ := exists_ray_sample hk hF θ 0
  have hX : Measurable fun h : PlaneField => (h, S h) := measurable_id.prodMk hSm
  set P := (plaw (sd k)).map fun h : PlaneField => (h, S h) with hP
  have hPp : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).2 hprob
  have hfst : P.map Prod.fst = plaw (sd k) := by
    rw [hP, Measure.map_map measurable_fst hX]; exact Measure.map_id
  have hgr : ∀ᵐ y ∂P, y.2 = S y.1 := by
    refine ae_graph hSm ?_
    filter_upwards [hS', ae_ray hk hF θ 0] with h ⟨j, hj⟩ hn n
    rw [hj]; exact hn.good_seq j n
  have hs1 := raySample_comp (J := P) (X := Prod.fst) measurable_fst hfst hS
  have hs2 : RaySample (.plane (sd k).r) (sd k) P 0 θ Prod.fst Prod.snd := by
    obtain ⟨h1, -, h3⟩ := hs1
    refine ⟨h1, measurable_snd.aemeasurable, ?_⟩
    simp only [show (Background.plane (sd k).r).U = ⊤ from rfl, ite_true] at h3 ⊢
    obtain ⟨e, he, hal⟩ := h3
    refine ⟨e, he, ?_⟩
    filter_upwards [hal, hgr] with y ⟨i, y1, y2⟩ y3
    exact ⟨i, y1, y3.trans y2⟩
  have hd : denseList (⊤ : Window) z := ⟨subset_univ _, by
    rw [hz.closure_range]; exact subset_univ _⟩
  have h1 := hrep (.plane (sd k).r) (fits_plane hk) P θ hPp hfst hs2 z hd (hb hk hG)
    (typical_hb hk hG)
  have h2 := ae_of_ae_map hX.aemeasurable h1
  have h3 : ∀ᵐ h ∂plaw (sd k), ∀ i, Nice (ray F θ (z i) h) :=
    ae_all_iff.2 fun i => ae_ray hk hF θ (z i)
  have h4 : ∀ᵐ h ∂plaw (sd k), ∀ i a b, Pr (cw a) (cw b) →
      lg hk hG (cw a) (cw b) ((nf (sd k).r (z i) (θ * (sd k).σ) h).part (cw b)) =
        (ray F θ (z i) h).exitPath (cw a) :=
    ae_all_iff.2 fun i => ae_plane_local hk hG hF θ (z i)
  filter_upwards [h2, h3, h4, hS', ae_ray hk hF θ 0] with h x2 x3 x4 ⟨j, hj⟩ hn s
  have hlive : Ray.live (around ⊤ 0) (S h) s := by
    have : s ∈ N25_6Fin.Alive (around ⊤ 0) (S h) := by rw [hj, hn.alive]; trivial
    exact this
  exact twin_of_helper hk hG hn hj x4 x3 (x2 s hlive 0)

theorem ln_move (hk : flowing k) (θ : ℝ) (z q : ℂ) (h : PlaneField) (s : ℝ) :
    ln F θ q (nf (sd k).r z 0 h).rep s + z = ln F θ (q + z) h s := by
  unfold ln ray pos
  rw [nf_nf (N21_2.seed_r_pos (good hk))]; ring

/-- **Every visit has the germ of a fresh visit of a ray from a rational translate of the seed.** -/
theorem ae_twin (hk : flowing k) (hG : PlaneGraph (sd k)) (hF : PlaneVersion (sd k) F)
    (hrep : representsReturns (sd k)) (θ : ℝ) {q : ℕ → ℂ} (hq : DenseRange q) (z : ℂ) :
    ∀ᵐ h ∂plaw (sd k), ∀ s, ∃ i u, Fr (ln F θ (q i + z) h) u ∧
      Germ (ln F θ z h) (ln F θ (q i + z) h) s u := by
  have h1 := ae_twin_zero hk hG hF hrep θ hq
  have hm : Measurable fun h : PlaneField => (nf (sd k).r z 0 h).rep :=
    (N21_2.measurable_rep (N21_2.seed_r_pos (good hk))).comp (measurable_nf _ _ _)
  rw [← law_rep_nf (good hk) z 0] at h1
  filter_upwards [ae_of_ae_map hm.aemeasurable h1] with h h2 s
  obtain ⟨i, u, h3, h4⟩ := h2 s
  have e1 : (fun r => ln F θ (q i) (nf (sd k).r z 0 h).rep r + z) = ln F θ (q i + z) h :=
    funext fun r => ln_move hk θ z (q i) h r
  have e2 : (fun r => ln F θ 0 (nf (sd k).r z 0 h).rep r + z) = ln F θ z h :=
    funext fun r => (ln_move hk θ z 0 h r).trans (by rw [zero_add])
  refine ⟨i, u, ?_, ?_⟩
  · rw [← e1]
    intro N hN hcl
    refine h3 N hN ?_
    have h5 := mem_closure_image (f := fun w : ℂ => w - z) (by fun_prop) hcl
    rw [image_image] at h5
    simpa using h5
  · have := h4.add z
    rwa [e1, e2] at this

end IGBlueprint.Lib.N28_4Fin
