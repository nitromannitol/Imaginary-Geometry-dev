import IGBlueprint.Lib.N7_4FinYCB
import IGBlueprint.Lib.N7_4FinYCH
import IGBlueprint.Lib.N7_4FinYCE

/-!
# Node 7.4: the almost sure facts for the restart of the second line

`Nic`: the properties of a stage of the second line used at the cut. `ker_ae`, `nic_ae`: they hold almost
surely. `cut_same`: the data after the cut depend on the cut only.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N7_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N7_3Fin (Emb Fit Facts realPt_inj realPt_mem)
open IGBlueprint.Lib.N17_2Chart (aff)
open IGBlueprint.Lib.N8_2Fin (Pre Cuts)
open IGBlueprint.Lib.N4_6ClosedHit (closedHit)
open IGBlueprint.Lib.N10_6Fin (ES Tm)
open IGBlueprint.Lib.StrongMarkov (cutM)

variable {k : ℝ} {s : Side} {w : Word} {e : ℝ} {v : Word} {a b d : Stage} {T : ℝ≥0} {F : Set Sph}

section

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

/-- A measurable form of the image under a chart. -/
theorem exists_mmap {ψ : SphereMap} (hψ : ContinuousOn ψ (closure half)) :
    ∃ m : Curve → Curve, Measurable m ∧ ∀ c : Curve, c.trace ⊆ closure half → m c = c.map ψ := by
  refine ⟨piecewise {c : Curve | c.trace ⊆ closure half} (fun c => c.map ψ) id,
    ContinuousOn.measurable_piecewise (N17_2Chart.continuousOn_map compactH hψ) continuousOn_id meas_sub,
    fun c hc => ?_⟩
  exact piecewise_eq_of_mem _ _ _ hc

end

/-- The law of the first line sits in the closed half-plane. -/
theorem ker_sub (hk : ordinary k) {K : Measure Curve} (hK : Ker k s w e a K) :
    ∀ᵐ c ∂K, c.trace ⊆ closure half := by
  by_cases hF : Fit s (oword k s w e) a
  swap
  · rw [hK.1 hF]; simp
  obtain ⟨o, -, ho, hrdy, rfl⟩ := hK.2 hF
  obtain ⟨y₁, J, hB⟩ := reg_all hk.1 hF
  have hE : Emb (aff 1 e ∘ rch s a ∘ aff 1 o) :=
    (Emb.aff one_pos _).comp (hB.data.emb.comp (Emb.aff one_pos _))
  exact (law_map (ae_restrict_of_ae ((ae_line' hk hrdy).mono fun c hc => hc.sub)) hE.cont hE.maps
    continuousOn_id).1

/-- The path of a stage of a word is simple. -/
theorem facts_simple (hF : Facts v a) (hr : N42_1Fin.Reg v a) (hl : 0 < a.life) : a.path.Simple := by
  refine N7_3Fin.path_simple hF.gen hF.simple hl fun h u hu he => ?_
  have h1 := ENNReal.coe_toNNReal h
  have h2 : (u : ℝ≥0∞) < a.life := by rw [← h1]; exact ENNReal.coe_lt_coe.2 hu
  exact hu.ne (hr.inj h2.le h1.le he)

/-- **The witness of the kernel**, almost surely. -/
theorem ker_ae (hk : ordinary k) (ho : (oword k s w e).ready) {J₂ : Curve → Measure Curve}
    (hJ : ExtF k s w e J₂) : ∀ᵐ c ∂chordal k (oword k s w e), ∃ d, d.path = c ∧ Facts (oword k s w e) d ∧
      d ∈ N8_1Fin.Reg ∧ N42_1Fin.Reg (oword k s w e) d ∧ Line c ∧
      (Disjoint d.path.trace s.opp.physicalRay → Fit s (oword k s w e) d) ∧ Ker k s w e d (J₂ c) := by
  obtain ⟨hGm, hGl, hGp, -⟩ := N8_1Fin.rdr_spec hk ho
  have h1 := (ae_regular hk ho).and (ae_fit_off hk s ho)
  rw [← hGl] at h1
  filter_upwards [hGp, ae_of_ae_map hGm.aemeasurable h1, ae_line' hk ho, hJ.2.2]
    with c h2 h3 h4 ⟨d, h5, h6, h7, h8, h9⟩
  obtain rfl : d = N8_1Fin.rdr k (oword k s w e) c := facts_eq h7 h2.2 h6 (h5.trans h2.1.symm)
  exact ⟨_, h2.1, h2.2, h6, h3.1.2, h4, h3.2 (facts_simple h2.2 h3.1.2 h6.2.2.2.1), h8, h9⟩

/-- What is used of a stage of the second line at its first visit of `F`. -/
structure Nic (k : ℝ) (s : Side) (w : Word) (e : ℝ) (F : Set Sph) (J₂ : Curve → Measure Curve) (a : Stage) : Prop where
  facts : Facts (oword k s w e) a
  reg : N42_1Fin.Reg (oword k s w e) a
  line : Line a.path
  fit : Disjoint a.path.trace s.opp.physicalRay → Fit s (oword k s w e) a
  ker : Ker k s w e a (J₂ a.path)
  mem : a ∈ ES (closedHit F)
  off : Disjoint (a.segment (cT F a)).trace s.opp.physicalRay
  pos : 0 < cT F a
  lt : (cT F a : ℝ≥0∞) < a.life
  rew : a.reword (oword k s w e) (cT F a) = N7_3Fin.pushed (oword k s w e) a.toDrive.realDriver (cT F a)
  rdy : (a.reword (oword k s w e) (cT F a)).ready

theorem nic_ae (hk : ordinary k) (ho : (oword k s w e).ready) (hF : IsClosed F) (h0 : pt 0 ∉ F)
    (hc : ∀ᵐ b ∂stageLaw k (oword k s w e), Cl F s.opp b) {J₂ : Curve → Measure Curve}
    (hJ : ExtF k s w e J₂) : ∀ᵐ a ∂stageLaw k (oword k s w e), Nic k s w e F J₂ a := by
  have h1 := ae_of_ae_map (PathMeasurable.aemeasurable_path hk.1 ho.1) (ker_ae hk ho hJ)
  filter_upwards [h1, hc, ae_visit hk ho hF h0, ae_regular hk ho] with a ⟨d, h2, h3, h4, h5, h6, h7, h8⟩ h9 h10 h11
  obtain rfl : d = a := facts_eq h3 h11.1 h4 h2
  obtain ⟨g1, g2, g3, g4⟩ := h10 h9.1
  exact ⟨h3, h5, h6, h7, h8, h9.1, h9.2, g1, g2, g3, g4⟩

/-- The position of a real point depends on the past only. -/
theorem loc_past {W W' : ℝ → ℝ} {t : ℝ} (hW' : Continuous W') (ht : 0 ≤ t)
    (h : ∀ r ∈ Icc (0 : ℝ) t, W r = W' r) (d : Side) (x : ℝ) : N7_3Fin.loc d W t x = N7_3Fin.loc d W' t x := by
  have h1 : N6_4Fin.posR W t x = N6_4Fin.posR W' t x := by
    unfold N6_4Fin.posR
    rw [InteractingSLE.Supp8.GB6.rightImg_congr hW' ht h, h t ⟨ht, le_rfl⟩]
  have h2 : N6_4Fin.posL W t x = N6_4Fin.posL W' t x := by
    unfold N6_4Fin.posL
    rw [InteractingSLE.Supp8.GB6.rightImg_congr (w' := fun s => -W' s) hW'.neg ht
      fun r hr => by rw [h r hr], h t ⟨ht, le_rfl⟩]
  unfold N7_3Fin.loc
  rw [h1, h2]

/-- **The data after the cut depend on the cut only.** -/
theorem cut_same {J₂ : Curve → Measure Curve} (hF : IsClosed F) (ha : Nic k s w e F J₂ a) (hb : Nic k s w e F J₂ b)
    (h : cutM (closedHit F) a = cutM (closedHit F) b) :
    a.segment (cT F a) = b.segment (cT F b) ∧ yE s e a (cT F a) = yE s e b (cT F b) ∧
      yW k s w e a (cT F a) = yW k s w e b (cT F b) ∧ yC s e a (cT F a) = yC s e b (cT F b) := by
  have hS := N4_6ClosedHit.closedHit_valid hF
  have hseg : ∀ {c : Stage}, c ∈ ES (closedHit F) → c.segment (cT F c) = cutM (closedHit F) c := fun hc => by
    rw [N10_6Fin.cutM_eq hc.1]; exact (N10_6Fin.ES_spec hS hc).2.2.1
  have h1 : a.segment (cT F a) = b.segment (cT F b) := by rw [hseg ha.mem, hseg hb.mem, h]
  obtain ⟨h2, h3⟩ := N10_6Fin.seg_det (N10_6Fin.Gd.gst ha.mem.1) (N10_6Fin.Gd.gst hb.mem.1) ha.lt hb.lt h1
  have hWa := (Pre.of_facts ha.facts).cont
  have hWb := (Pre.of_facts hb.facts).cont
  have hcb : Continuous b.toDrive.realDriver := hWb.comp continuous_real_toNNReal
  have h0 := (cT F a).coe_nonneg
  have e1 : yE s e a (cT F a) = yE s e b (cT F b) := by
    unfold yE
    rw [loc_past hcb h0 h3, h2]
  have e2 : a.reword (oword k s w e) (cT F a) = b.reword (oword k s w e) (cT F b) := by
    rw [ha.rew, hb.rew, N8_2Fin.pushed_congr hcb h0 h3, h2]
  have e3 : a.zipChart (cT F a) = b.zipChart (cT F b) := by
    rw [← h2]
    refine N8_2Fin.zip_congr' hWa hWb fun r hr => ?_
    have h4 := h3 (show (r : ℝ) ∈ Icc (0 : ℝ) (cT F a) from ⟨r.coe_nonneg, NNReal.coe_le_coe.2 hr⟩)
    have h5 : a.W (r : ℝ).toNNReal = b.W (r : ℝ).toNNReal := h4
    rwa [Real.toNNReal_coe] at h5
  refine ⟨h1, e1, ?_, ?_⟩
  · unfold yW; rw [e1, e2]
  · unfold yC; rw [e1, e3]

/-- A rest with the same path is a rest. -/
theorem cuts_of_same {d' : Stage} (hc : Cuts a T d) (hd : Pre d') (h : d.path = d'.path) : Cuts a T d' := by
  have h1 := hc.pre.same hd h
  exact ⟨hd, h1.1 ▸ hc.life, h1.2.2 ▸ hc.drv, hc.cont, hc.maps, hc.seg, hc.tip, h ▸ hc.tail, h ▸ hc.path,
    fun hl => by rw [← h1.1, ← N8_2Fin.zip_congr h1]; exact hc.zip hl⟩

/-- Both lines sit in the closed half-plane. -/
theorem jw_sub (hk : ordinary k) (h41 : N5_2Fin.Local41 k) (he : 0 < s.sign * e) (h : St k s w e)
    {J₂ : Curve → Measure Curve} (hJ : ExtF k s w e J₂) :
    ∀ᵐ z ∂Jw k s w e, z.1.trace ⊆ closure half ∧ z.2.trace ⊆ closure half := by
  have hm : MeasurableSet {z : Curve × Curve | z.1.trace ⊆ closure half ∧ z.2.trace ⊆ closure half} :=
    (measurable_fst meas_sub).inter (measurable_snd meas_sub)
  have h1 := jw_ext hk h41 he h hJ (Ψ := indicator {z | z.1.trace ⊆ closure half ∧ z.2.trace ⊆ closure half}ᶜ 1)
    (measurable_one.indicator hm.compl)
  rw [lintegral_indicator_one hm.compl] at h1
  rw [ae_iff]
  refine Eq.trans ?_ (h1.trans ?_)
  · rfl
  refine lintegral_eq_zero_of_ae_eq_zero ?_
  filter_upwards [ker_ae hk h.out hJ] with Y hY
  obtain ⟨d, -, -, -, -, hL, -, hK⟩ := hY
  refine lintegral_eq_zero_of_ae_eq_zero ?_
  filter_upwards [ker_sub hk hK] with c hc
  have hE := Emb.aff one_pos e
  have h2 : (Y.map (aff 1 e)).trace ⊆ closure half := by
    rw [(N7_3Fin.map_facts hL.sub hE.cont).2.2]
    exact (hE.maps.mono_left hL.sub).image_subset
  have h3 : (c, Y.map (aff 1 e)) ∈ {z : Curve × Curve | z.1.trace ⊆ closure half ∧ z.2.trace ⊆ closure half} :=
    ⟨hc, h2⟩
  exact indicator_of_notMem (notMem_compl_iff.2 h3) _

end IGBlueprint.Lib.N7_4Fin
