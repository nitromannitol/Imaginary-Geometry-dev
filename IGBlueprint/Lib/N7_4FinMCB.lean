import IGBlueprint.Lib.N7_4FinMCA
import IGBlueprint.Lib.N7_4FinYCI
import IGBlueprint.Lib.N7_4FinBI
import IGBlueprint.Lib.N7_4FinLMA

/-!
# Node 7.4: the restart of the first line of a pair

`m_cut`: a pair of lines (first line, second line in its pocket) is the following: run the first line to its first
visit of the closed set `F`, then take a fresh pair in the chart of the cut. `mcut`: the same as `MCut k`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N7_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N7_3Fin (Emb Side1 Facts WK WK_eq realPt_inj realPt_mem realPt_zero)
open IGBlueprint.Lib.N17_2Chart (aff)
open IGBlueprint.Lib.N8_2Fin (Pre Cuts)
open IGBlueprint.Lib.N4_6ClosedHit (closedHit)
open IGBlueprint.Lib.N10_6Fin (ES Tm)
open IGBlueprint.Lib.StrongMarkov (cutM rpathAt)

variable {k : ℝ} {s : Side} {w : Word} {e : ℝ} {F : Set Sph} {v : Word} {σ : Side} {a b d : Stage}

/-! ### A measurable form of the second line given the first one -/

/-- The root of the second line in the pocket of a good first line. -/
theorem low_root (he : 0 ≤ s.sign * e) {c : Curve} (hL : Line c) (hg : c ∈ Gd s) :
    ∃ x₀, 0 ≤ s.sign * x₀ ∧ (pk s c).chart (realPt x₀) = realPt e := by
  have hq := side1_pk hL hg
  rcases he.lt_or_eq with h | h
  · obtain ⟨x, hx, h1⟩ := Side1.free hq (v := e) (by rw [opp_opp]; exact h)
    rw [opp_opp] at hx
    exact ⟨x, hx.le, h1⟩
  · obtain rfl : e = 0 := (mul_eq_zero.1 h.symm).resolve_left (N7_3Fin.sign_ne s)
    exact ⟨0, he, by rw [realPt_zero]; exact hq.ends.1⟩

/-- **The law of the second line given the first one, as a measurable family.** -/
theorem exists_kin (hk : ordinary k) (he : 0 ≤ s.sign * e) (h : St k s w e) :
    ∃ K₁ : Curve → Measure Curve, Measurable K₁ ∧ (∀ c, K₁ c univ ≤ 1) ∧ ∀ c, Line c → Kin k s w e c (K₁ c) := by
  have hf : Measurable fun p : Curve × HField => (two k s w e p).2 := measurable_snd.comp measurable_two
  have hf' : ∀ c : Curve, Measurable fun h : HField => (two k s w e (c, h)).2 := fun c =>
    hf.comp measurable_prodMk_left
  have hm : Measurable fun c : Curve => (WK k (iw k s w e c)).map fun h => (two k s w e (c, h)).2 := by
    refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
    have h1 : ∀ c : Curve, ((WK k (iw k s w e c)).map fun h => (two k s w e (c, h)).2) B =
        ((WK k).comap (iw k s w e) (measurable_iw e)) c (Prod.mk c ⁻¹' ((fun p => (two k s w e p).2) ⁻¹' B)) :=
      fun c => Measure.map_apply (hf' c) hB
    simp only [h1]
    exact Kernel.measurable_kernel_prodMk_left (hf hB)
  refine ⟨fun c => if c ∈ Gd s then (WK k (iw k s w e c)).map fun h => (two k s w e (c, h)).2 else 0,
    Measurable.ite (measurableSet_gd s) hm measurable_const, fun c => ?_, fun c hL => ⟨fun hc => ite_eq_right hc,
      fun hc => ?_⟩⟩
  · beta_reduce
    split_ifs
    · rw [Measure.map_apply (hf' c) MeasurableSet.univ]
      exact prob_le_one
    · simp
  obtain ⟨x₀, h0, hx⟩ := low_root he hL hc
  have hr := (inner_ready hk h.low hL hc hx h0).2 (N8_1Fin.cum_of_ready h.out s)
  refine ⟨x₀, h0, hx, hr, (ite_eq_left hc).trans ?_⟩
  have hiw := iw_eq hk.1 hL hc hx (w := w)
  have hfb := fibre_facts hk hL hc hx hr (inner_gen hk h.low hL hc hx h0).1
  have hE := pkc_emb hL hc hx
  rw [← hiw] at hr ⊢
  set u := iw k s w e c
  have hLv := ae_line' hk hr
  have hgm := meas_graph hk.1 hr.1
  have h8 : AEMeasurable (fun A : Curve => A.map (pkc s e c)) (chordal k u) :=
    N17_2Chart.aemeasurable_map compactH hE.cont (by filter_upwards [hLv] with A hA using hA.sub)
  have h7 : (chordal k u).map (fun A => A.map ((pk s c).chart ∘ aff 1 x₀)) =
      (chordal k u).map fun A => A.map (pkc s e c) :=
    Measure.map_congr (by
      filter_upwards [hLv] with A hA using (N17_2Chart.map_congr hA.sub (pkc_eq hL hc hx)).symm)
  rw [h7, WK_eq hk hr.1]
  rw [← chordal_map hk.1 hr.1] at h8 ⊢
  rw [AEMeasurable.map_map_of_aemeasurable h8 hgm.aemeasurable]
  exact Measure.map_congr (hfb.mono fun g hg => congrArg Prod.snd hg.2.1)

/-- Means of a law of the form `FstLaw`, with the measurable family. -/
theorem fst_lint (hk : ordinary k) (hw : w.ready) {J : Measure (Curve × Curve)} (hJ : FstLaw k s w e J)
    {K₁ : Curve → Measure Curve} (hK : ∀ c, Line c → Kin k s w e c (K₁ c)) {Ψ : Curve × Curve → ℝ≥0∞}
    (hΨ : AEMeasurable Ψ J) : ∫⁻ z, Ψ z ∂J = ∫⁻ c, ∫⁻ Y, Ψ (c, Y) ∂K₁ c ∂chordal k w := by
  obtain ⟨J₁, h1, h2⟩ := hJ
  rw [h1 Ψ hΨ]
  refine lintegral_congr_ae ?_
  filter_upwards [h2, ae_line' hk hw] with c h3 hL
  have h4 : J₁ c = K₁ c := by
    by_cases hg : c ∈ Gd s
    · obtain ⟨x, -, hx, h5⟩ := h3.2 hg
      obtain ⟨x', -, hx', -, h6⟩ := (hK c hL).2 hg
      obtain rfl : x = x' := (lp0_eq hL hg hx).symm.trans (lp0_eq hL hg hx')
      rw [h5, h6]
    · rw [h3.1 hg, (hK c hL).1 hg]
  rw [h4]

/-! ### The first visit -/

/-- What is used of a stage at its first visit of `F`. -/
structure Vis (v : Word) (F : Set Sph) (σ : Side) (a : Stage) : Prop where
  facts : Facts v a
  reg : N42_1Fin.Reg v a
  line : Line a.path
  simple : a.path.Simple
  mem : a ∈ ES (closedHit F)
  off : Disjoint (a.segment (cT F a)).trace σ.physicalRay
  pos : 0 < cT F a
  lt : (cT F a : ℝ≥0∞) < a.life
  rew : a.reword v (cT F a) = N7_3Fin.pushed v a.toDrive.realDriver (cT F a)
  rdy : (a.reword v (cT F a)).ready

theorem vis_ae (hk : ordinary k) (hv : v.ready) (hF : IsClosed F) (h0 : pt 0 ∉ F)
    (hc : ∀ᵐ a ∂stageLaw k v, Cl F σ a) : ∀ᵐ a ∂stageLaw k v, Vis v F σ a := by
  have h1 := ae_of_ae_map (PathMeasurable.aemeasurable_path hk.1 hv.1) (ae_line' hk hv)
  filter_upwards [h1, hc, ae_visit hk hv hF h0, ae_regular hk hv] with a h2 h3 h4 h5
  obtain ⟨g1, g2, g3, g4⟩ := h4 h3.1
  exact ⟨h5.1, h5.2, h2, facts_simple h5.1 h5.2 (zero_le.trans_lt g2), h3.1, h3.2, g1, g2, g3, g4⟩

namespace Vis

theorem pre (ha : Vis v F σ a) : Pre a := Pre.of_facts ha.facts

theorem gst (ha : Vis v F σ a) : a ∈ N10_6Fin.GSt := N10_6Fin.Gd.gst ha.mem.1

/-- The rest after the visit. -/
theorem rest (ha : Vis v F σ a) : ∃ d, Cuts a (cT F a) d ∧ rpathAt v (Tm (closedHit F)) a = d.path := by
  obtain ⟨d, hd⟩ := ha.pre.exists_cuts ha.pos ha.lt
  refine ⟨d, hd, ?_⟩
  have h1 : a ∈ StrongMarkov.ContStage := ⟨ha.facts.frozen.1, ha.facts.frozen.2.1⟩
  have h2 := StrongMarkov.rpathAt_congr v (T := Tm (closedHit F)) (T' := fun _ => cT F a) (a := a) rfl
  rw [h2, StrongMarkov.rpathAt_eq_rpath _ _ h1]
  exact N8_2Fin.rpath_cuts ha.facts hd

theorem cut_eq (hF : IsClosed F) (ha : Vis v F σ a) : cutM (closedHit F) a = a.segment (cT F a) := by
  rw [N10_6Fin.cutM_eq ha.mem.1]
  exact (N10_6Fin.ES_spec (N4_6ClosedHit.closedHit_valid hF) ha.mem).2.2.1.symm

/-- The whole path from the cut and the rest. -/
theorem join (hF : IsClosed F) (ha : Vis v F σ a) (hd : Cuts a (cT F a) d) :
    (cutM (closedHit F) a).join (d.path.map (N10_7Fin.cz (cutM (closedHit F) a))) = a.path := by
  rw [ha.cut_eq hF, N17_2Chart.map_congr hd.tail.1 (N10_7Fin.cz_eq ha.gst ha.pos ha.lt), ← hd.path]

/-- **The data after the cut depend on the cut only.** -/
theorem same (hF : IsClosed F) (ha : Vis v F σ a) (hb : Vis v F σ b)
    (h : cutM (closedHit F) a = cutM (closedHit F) b) :
    a.segment (cT F a) = b.segment (cT F b) ∧ (∀ (s : Side) (e : ℝ), mE s e a (cT F a) = mE s e b (cT F b)) ∧
      a.reword v (cT F a) = b.reword v (cT F b) ∧ a.zipChart (cT F a) = b.zipChart (cT F b) := by
  have h1 : a.segment (cT F a) = b.segment (cT F b) := by rw [← ha.cut_eq hF, ← hb.cut_eq hF, h]
  obtain ⟨h2, h3⟩ := N10_6Fin.seg_det ha.gst hb.gst ha.lt hb.lt h1
  have hcb : Continuous b.toDrive.realDriver := hb.pre.cont.comp continuous_real_toNNReal
  have h0 := (cT F a).coe_nonneg
  refine ⟨h1, fun s e => ?_, ?_, ?_⟩
  · unfold mE
    rw [loc_past hcb h0 h3, h2]
  · rw [ha.rew, hb.rew, N8_2Fin.pushed_congr hcb h0 h3, h2]
  · rw [← h2]
    refine N8_2Fin.zip_congr' ha.pre.cont hb.pre.cont fun r hr => ?_
    have h4 := h3 (show (r : ℝ) ∈ Icc (0 : ℝ) (cT F a) from ⟨r.coe_nonneg, NNReal.coe_le_coe.2 hr⟩)
    have h5 : a.W (r : ℝ).toNNReal = b.W (r : ℝ).toNNReal := h4
    rwa [Real.toNNReal_coe] at h5

end Vis

/-- **The restart of the first line at its first visit of a closed set.** -/
theorem m_cut (hk : ordinary k) (h41 : N5_2Fin.Local41 k) (he : 0 ≤ s.sign * e) (h : St k s w e)
    (hF : IsClosed F) (h0 : pt 0 ∉ F) (hc : ∀ᵐ a ∂stageLaw k w, Cl F s a)
    {J : Measure (Curve × Curve)} [IsFiniteMeasure J] (hJ : FstLaw k s w e J)
    {Ψ : Curve × Curve → ℝ≥0∞} (hΨ : Measurable Ψ) :
    ∫⁻ z, Ψ z ∂J =
      ∫⁻ a, ∫⁻ z, Ψ ((a.segment (cT F a)).join (z.1.map (a.zipChart (cT F a))),
          z.2.map (a.zipChart (cT F a)))
        ∂Jw k s (mW k w a (cT F a)) (mE s e a (cT F a)) ∂stageLaw k w := by
  have hS := N4_6ClosedHit.closedHit_valid hF
  have hpos : ∀ a ∈ ES (closedHit F), 0 < Tm (closedHit F) a := fun a ha => (N10_8Fin.hit_spec hF h0 ha).1
  obtain ⟨K₁, hKm, hK1, hK⟩ := exists_kin hk he h
  -- the mean over the second line
  set G : Curve → ℝ≥0∞ := fun c => ∫⁻ Y, Ψ (c, Y) ∂K₁ c with hG
  have hGm : Measurable G := by
    let κ : Kernel Curve Curve := ⟨K₁, hKm⟩
    have : IsFiniteKernel κ := ⟨⟨1, ENNReal.one_lt_top, hK1⟩⟩
    exact hΨ.lintegral_kernel_prod_right' (κ := κ)
  have hpm := PathMeasurable.aemeasurable_path hk.1 h.rdy.1
  have hN := vis_ae hk h.rdy hF h0 hc
  have hres : (stageLaw k w).restrict (ES (closedHit F)) = stageLaw k w :=
    Measure.restrict_eq_self_of_ae_mem (hN.mono fun a ha => ha.mem)
  have hψ : ∀ᵐ a ∂stageLaw k w, a ∈ ES (closedHit F) → G a.path =
      (fun x : Curve × Curve => G (x.1.join (x.2.map (N10_7Fin.cz x.1)))) (cpr w (closedHit F) a) := by
    filter_upwards [hN] with a ha _
    obtain ⟨d, hd, h1⟩ := ha.rest
    show _ = G ((cutM (closedHit F) a).join
      ((rpathAt w (Tm (closedHit F)) a).map (N10_7Fin.cz (cutM (closedHit F) a))))
    rw [h1, ha.join hF hd]
  have hP := restart_ae hk.1 h.rdy.1 hS hpos (P := fun x => ∃ a, Vis w F s a ∧ cutM (closedHit F) a = x.1 ∧
    ∃ d, Cuts a (cT F a) d ∧ d.path = x.2) (by
      filter_upwards [hN] with a ha _
      obtain ⟨d, hd, h1⟩ := ha.rest
      exact ⟨a, ha, rfl, d, hd, h1.symm⟩)
  have h1 : ∫⁻ c, G c ∂chordal k w = ∫⁻ a, G a.path ∂stageLaw k w := lintegral_map' hGm.aemeasurable hpm
  have h2 := restart_lint hk.1 h.rdy.1 hS hpos (Φ := fun a => G a.path)
    (ψ := fun x : Curve × Curve => G (x.1.join (x.2.map (N10_7Fin.cz x.1)))) (hGm.comp_aemeasurable hpm) hψ
  rw [hres] at h2
  refine (fst_lint hk h.rdy hJ hK hΨ.aemeasurable).trans (h1.trans (h2.trans (lintegral_congr_ae ?_)))
  filter_upwards [hN, hP] with b hb hPb
  have hPb := hPb hb.mem
  -- the data after the cut
  obtain ⟨A, hA⟩ := op_iso hb.reg hb.pos hb.lt.le hb.off
  obtain ⟨hE, hSt⟩ := m_state_of hk he h hb.rew hb.rdy hA
  have hlaw : chordal k (b.reword w (Tm (closedHit F) b)) = chordal k (mW k w b (cT F b)) :=
    (can_facts hk.1 hb.rdy.1).1.symm
  rw [hlaw] at hPb ⊢
  obtain ⟨J', hJ'⟩ := ext_kernelF hk hE.le hSt
  obtain ⟨K₂, -, -, hK₂⟩ := exists_kin hk hE.le hSt
  -- a measurable form of the chart
  obtain ⟨d₁, hd₁, -⟩ := hb.rest
  obtain ⟨m, hm, hmc⟩ := exists_mmap hd₁.cont
  have hΨ' : Measurable fun z : Curve × Curve => Ψ ((b.segment (cT F b)).join (m z.1), m z.2) :=
    hΨ.comp ((CurveMeas.measurable_join.comp (measurable_const.prodMk (hm.comp measurable_fst))).prodMk
      (hm.comp measurable_snd))
  have h3 : ∫⁻ z, Ψ ((b.segment (cT F b)).join (z.1.map (b.zipChart (cT F b))), z.2.map (b.zipChart (cT F b)))
      ∂Jw k s (mW k w b (cT F b)) (mE s e b (cT F b)) =
      ∫⁻ z, Ψ ((b.segment (cT F b)).join (m z.1), m z.2) ∂Jw k s (mW k w b (cT F b)) (mE s e b (cT F b)) := by
    refine lintegral_congr_ae ?_
    filter_upwards [jw_sub hk h41 hE hSt hJ'] with z hz
    rw [hmc _ hz.1, hmc _ hz.2]
  have hJf : FstLaw k s (mW k w b (cT F b)) (mE s e b (cT F b)) (Jw k s (mW k w b (cT F b)) (mE s e b (cT F b))) :=
    (pair_law hk h41 hSt.rdy hSt.can hE hSt.out hSt.low).fst
  rw [h3, fst_lint hk hSt.rdy hJf hK₂ hΨ'.aemeasurable]
  refine lintegral_congr_ae ?_
  filter_upwards [hPb, ae_line' hk hSt.rdy] with y hy hL
  obtain ⟨a, ha, hab, d, hd, rfl⟩ := hy
  obtain ⟨g1, g2, g3, g4⟩ := ha.same hF hb hab
  have hKd := hK₂ _ hL
  have hW : mW k w b (cT F b) = mW k w a (cT F a) := by unfold mW; rw [g3]
  rw [hW, ← g2] at hKd
  have hcut := kin_cut hk he h.rdy ha.reg ha.pre ha.pos ha.lt hd ha.rew ha.rdy ha.simple ha.off ha.line hL
    (hK _ ha.line) hKd
  have hsub := kin_sub hk hL hKd
  show G ((cutM (closedHit F) b).join (d.path.map (N10_7Fin.cz (cutM (closedHit F) b)))) = _
  rw [← hab, ha.join hF hd]
  show ∫⁻ Y, Ψ (a.path, Y) ∂K₁ a.path = _
  rw [hcut]
  have hΨa : Measurable fun Y : Curve => Ψ (a.path, Y) := hΨ.comp measurable_prodMk_left
  refine (lintegral_map' hΨa.aemeasurable
    (N17_2Chart.aemeasurable_map compactH hd.cont hsub)).trans (lintegral_congr_ae ?_)
  filter_upwards [hsub] with c hcs
  rw [hmc _ hcs, hmc _ hL.sub, ← g4, ← g1, ← hd.path]

/-- **The restart of the first line**, in the form used by `zero_law`. -/
theorem mcut (k : ℝ) : MCut k := by
  unfold MCut
  intro hk h41 s w e F he h hF h0 hc J _ hJ Ψ hΨ
  exact m_cut hk h41 he h hF h0 hc hJ hΨ

end IGBlueprint.Lib.N7_4Fin
