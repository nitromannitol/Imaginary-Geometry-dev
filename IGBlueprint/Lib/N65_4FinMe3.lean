import IGBlueprint.Lib.N65_4FinMe2
import IGBlueprint.Lib.N64_4FinMea
import IGBlueprint.Lib.N65_3FinRoo
import IGBlueprint.Lib.N51_1FinKrnSid

/-!
# Node 65.4, `MeasStep`: the new part

`map_aem`: the image of a random curve under a random map is measurable, if the map is continuous along the curve only. `fused_meas`: a measurable function of the
unsigned field for each side is a measurable function of the fusion. `new_meas`: the image of the new part of a bank is measurable.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N65_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N60_4Fin (map_comp map_congr)
open IGBlueprint.Lib.N65_3Fin (root_arm before_mem)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

local notation "I" => unitInterval

/-- **The image of a random curve under a random map**, continuous along the curve. -/
theorem map_aem {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {c : Ω → Curve} {F : Ω → SphereMap}
    (hev : ∀ t ∈ I, AEMeasurable (fun ω => F ω ((c ω).run t)) P) (hc : ∀ᵐ ω ∂P, ContinuousOn (fun t => F ω ((c ω).run t)) I) :
    AEMeasurable (fun ω => (c ω).map (F ω)) P := by
  let g : {q : ℚ // (q : ℝ) ∈ I} → Ω → Sph := fun q => (hev q.1 q.2).mk _
  have hg : ∀ q, Measurable (g q) := fun q => (hev q.1 q.2).measurable_mk
  have hae : ∀ᵐ ω ∂P, ContinuousOn (fun t => F ω ((c ω).run t)) I ∧ ∀ q : {q : ℚ // (q : ℝ) ∈ I}, F ω ((c ω).run q.1) = g q ω :=
    hc.and (ae_all_iff.2 fun q => (hev q.1 q.2).ae_eq_mk)
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hae)
  have hin : ∀ ω, ω ∉ N → ContinuousOn (fun t => F ω ((c ω).run t)) I ∧ ∀ q : {q : ℚ // (q : ℝ) ∈ I}, F ω ((c ω).run q.1) = g q ω :=
    fun ω h => by by_contra hn; exact h (hN hn)
  let Φ : Ω → RawCurve := fun ω => if h : ω ∉ N then ⟨fun u => F ω ((c ω).run u), continuousOn_iff_continuous_domRestrict.1 (hin ω h).1⟩
    else ContinuousMap.const _ pole
  have hΦ1 : ∀ ω, (h : ω ∉ N) → Φ ω = ⟨fun u => F ω ((c ω).run u), continuousOn_iff_continuous_domRestrict.1 (hin ω h).1⟩ := fun ω h => dite_eq_left h
  have hΦ2 : ∀ ω, ω ∈ N → Φ ω = ContinuousMap.const _ pole := fun ω h => dite_eq_right (not_not.2 h)
  have hΦm : Measurable Φ := by
    refine ContinuousMap.measurable_iff_eval.2 fun u => ?_
    have hd : ∃ q : ℕ → {q : ℚ // (q : ℝ) ∈ I}, Tendsto (fun n => (⟨(q n).1, (q n).2⟩ : unitInterval)) atTop (𝓝 u) := by
      have h1 : ∀ n : ℕ, ∃ q : {q : ℚ // (q : ℝ) ∈ I}, |((q.1 : ℚ) : ℝ) - u| < 1 / ((n : ℝ) + 1) := fun n => by
        have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        rcases u.2.2.eq_or_lt with h2 | h2
        · refine ⟨⟨1, by push_cast; exact ⟨zero_le_one, le_rfl⟩⟩, ?_⟩
          rw [h2]; push_cast; rwa [sub_self, abs_zero]
        · obtain ⟨q, q1, q2⟩ := exists_rat_btwn (lt_min h2 (show (u : ℝ) < u + 1 / ((n : ℝ) + 1) by linarith))
          refine ⟨⟨q, u.2.1.trans q1.le, (q2.trans_le (min_le_left _ _)).le⟩, ?_⟩
          rw [abs_lt]; constructor <;> linarith [q2.trans_le (min_le_right _ _)]
      choose q hq using h1
      refine ⟨q, tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) tendsto_one_div_add_atTop_nhds_zero_nat)⟩
      exact (hq n).le
    obtain ⟨q, hq⟩ := hd
    refine measurable_of_tendsto_metrizable (f := fun n ω => if ω ∈ N then pole else g (q n) ω) (fun n => Measurable.ite hNm measurable_const (hg _)) ?_
    refine tendsto_pi_nhds.2 fun ω => ?_
    by_cases h : ω ∈ N
    · simp only [ite_eq_left h, hΦ2 ω h]; exact tendsto_const_nhds
    · simp only [ite_eq_right h]
      have h1 := ((Φ ω).continuous.tendsto u).comp hq
      refine h1.congr fun n => ?_
      show Φ ω _ = _
      rw [hΦ1 ω h]; exact (hin ω h).2 (q n)
  refine ⟨_, N57_2Fin.meas_ofRaw.comp hΦm, ?_⟩
  filter_upwards [compl_mem_ae_iff.2 hN0] with ω hω
  show (c ω).map (F ω) = Curve.ofRaw (Φ ω)
  rw [hΦ1 ω hω]
  exact N17_2Chart.ofFun_eq fun _ => rfl

variable {K : ℝ} {w : Word} {u : ℂ}

/-- **Functions of the unsigned field for each side.** -/
theorem fused_meas (h35 : Open35_3) (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) {Y : Type} [MeasurableSpace Y] {f : Side → HField → Y}
    (hf : ∀ s : Side, AEMeasurable (f s) (s.rootLaw K)) :
    AEMeasurable (fun g => f (Fusion.side (fusedAt K w g u)) (Fusion.unsigned (fusedAt K w g u))) (w.field K) := by
  have hU : AEMeasurable (fun g => Fusion.unsigned (fusedAt K w g u)) (w.field K) := by
    obtain ⟨Z, _, _, ζ, σ, D, -, hG, -⟩ := N51_1Fin.lawStep h35 K w hK hw u hu
    exact hG.2.1
  have hS := N51_1Fin.side_meas h35 N51_1Fin.codeStep hK hw hu
  let M : Side × HField → Y := fun p => (hf p.1).mk _ p.2
  have hM : Measurable M := measurable_from_prod_countable_right fun s => (hf s).measurable_mk
  have h3 := N57_2Fin.avg_ae h35 hK hw hu (R := fun s h => f s h = (hf s).mk _ h) fun s => (hf s).ae_eq_mk
  exact (hM.comp_aemeasurable (hS.prodMk hU)).congr (h3.mono fun g hg => hg.symm)

/-- The piece of the bank before the foot, in the half-plane of the root. -/
def newArm (K : ℝ) (s : Side) (σ : Side) (h : HField) : Curve :=
  ((N57_2Fin.rootBanks K σ Complex.I h (σ.orient (σ.orient s))).map σ.toRight).part 0
    ((σ.orient s).select 1 (((N57_2Fin.rootBanks K σ Complex.I h (σ.orient .right)).map σ.toRight).firstTime (lapAt '' Icc (-1) 0)))

theorem newArm_meas (h57 : N57_2Fin.Statement) (hK : narrow K) (s σ : Side) : AEMeasurable (newArm K s σ) (σ.rootLaw K) := by
  have hK0 : 0 < K := by linarith [hK.1]
  have hB : AEMeasurable (N57_2Fin.geometricBanks K (σ.rootWord K) (-Complex.I⁻¹)) (N49_2Fin.JR K σ) := by
    rw [N64_4Fin.seedI]; exact (N64_4Fin.rootLift_of h57 K σ hK).1
  have hL : HasLawOn (σ.rootLaw K) (rootSigned K 0) ((σ.rootWord K).field K) := N49_2Fin.law_root hK0 0
  unfold N49_2Fin.JR at hB
  rw [← hL.2] at hB
  have hB' : AEMeasurable (fun h => N57_2Fin.rootBanks K σ Complex.I h) (σ.rootLaw K) := hB.comp_aemeasurable hL.1
  have hR : ∀ e : Side, AEMeasurable (fun h => (N57_2Fin.rootBanks K σ Complex.I h e).map σ.toRight) (σ.rootLaw K) := fun e =>
    (N61_1.measurable_cmap (N1_1.iso_toRight σ).continuous).comp_aemeasurable
      ((measurable_pi_apply e).comp_aemeasurable hB')
  have hT : AEMeasurable (fun h => (σ.orient s).select 1 (((N57_2Fin.rootBanks K σ Complex.I h (σ.orient .right)).map σ.toRight).firstTime (lapAt '' Icc (-1) 0)))
      (σ.rootLaw K) := by
    cases σ.orient s with
    | left => exact aemeasurable_const
    | right => exact (N2_9.measurable_firstTime N64_4Fin.lap_closed).comp_aemeasurable (hR _)
  exact CurveMeas.measurable_part.comp_aemeasurable ((hR _).prodMk (aemeasurable_const.prodMk hT))

/-- **The image of the new part**, from the arm in the half-plane of the root. -/
theorem new_out {d : Fusion} (hu : d.u ∈ H) (h : glue d) (hR : Rooted d) (s : Side) :
    (newPart d ((Fusion.side d).orient s)).map (coverOut d.u) =
      (newArm d.K s (Fusion.side d) (Fusion.unsigned d)).map (exchange ∘ Fusion.chart d ∘ coverOut Complex.I ∘ (Fusion.side d).toRight) ∧
    ContinuousOn (exchange ∘ Fusion.chart d ∘ coverOut Complex.I ∘ (Fusion.side d).toRight) (newArm d.K s (Fusion.side d) (Fusion.unsigned d)).trace ∧
    (newArm d.K s (Fusion.side d) (Fusion.unsigned d)).trace ⊆ closure half := by
  set e := (Fusion.side d).orient s with he
  have hN : newArm d.K s (Fusion.side d) (Fusion.unsigned d) = (rootedArm d e).part 0 (beforeFoot d e) := rfl
  have hb := before_mem h e
  have hcl : ((rootedArm d e).part 0 (beforeFoot d e)).trace ⊆ closure half := by
    rw [N60_4Fin.part_tr _ le_rfl hb.1.le hb.2]
    exact (image_mono (Icc_subset_Icc_right hb.2)).trans (root_arm hR e).2.2.2
  have hup : ContinuousOn (upp d) ((rootedArm d e).part 0 (beforeFoot d e)).trace := (N65_3Fin.upp_cont h).mono hcl
  have heq : ∀ x ∈ closure half, coverOut d.u (upp d x) = (exchange ∘ Fusion.chart d ∘ coverOut Complex.I ∘ (Fusion.side d).toRight) x := fun x hx =>
    congrArg exchange ((N65_3Fin.emb h).2.2.2.2.2.2.2.2 (N63_6Fin.toRight_cl _ hx))
  have himg : upp d '' ((rootedArm d e).part 0 (beforeFoot d e)).trace ⊆ (joined d s).trace := by
    have hf := N65_3Fin.fits hu h hR e
    have h1 : (newPart d e).trace = upp d '' ((rootedArm d e).part 0 (beforeFoot d e)).trace := (N7_4Fin.map_facts' hup).2.2
    rw [← h1, joined_eq, N7_3Fin.trace_join (hf.fin.trans hf.start.symm)]
    exact subset_union_left
  have hout := (out_joined hu h hR s).mono himg
  rw [hN]
  refine ⟨?_, ?_, hcl⟩
  · show (((rootedArm d e).part 0 (beforeFoot d e)).map (upp d)).map (coverOut d.u) = _
    rw [map_comp hup hout]
    exact map_congr fun x hx => heq x (hcl hx)
  · exact (hout.comp hup (mapsTo_image _ _)).congr fun x hx => (heq x (hcl hx)).symm

/-- **The image of the new part of a bank is measurable.** -/
theorem new_meas (h35 : Open35_3) (h57 : N57_2Fin.Statement) (h645 : Open64_5) (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) (s : Side) :
    AEMeasurable (fun g => (newPart (fusedAt K w g u) ((Fusion.side (fusedAt K w g u)).orient s)).map (coverOut u)) (w.field K) := by
  have hcode := N51_1Fin.code_meas h35 N51_1Fin.codeStep hK hw hu
  have hch : ∀ p ∈ closure half, AEMeasurable (fun g => Fusion.chart (fusedAt K w g u) p) (w.field K) := fun p hp => by
    have h1 : AEMeasurable (fun g => (Fusion.code (fusedAt K w g u)).2.2.2.2 p) (w.field K) :=
      (measurable_pi_apply p).comp_aemeasurable (measurable_snd.snd.snd.snd.comp_aemeasurable hcode)
    refine h1.congr (Eventually.of_forall fun g => ?_)
    exact ite_eq_left hp
  have hck : ∀ᵐ g ∂w.field K, N51_1Fin.Tre.Ck u (Fusion.r (fusedAt K w g u)).W (Fusion.time (fusedAt K w g u)) :=
    (N51_1Fin.Krn.tgt_ae h35 hK hw hu).mono fun g hg => hg.ck
  have hgl := (h645 K w u hK hw hu).and (N65_3Fin.rootStep h35 h57 K w u hK hw hu)
  have hc : AEMeasurable (fun g => newArm K s (Fusion.side (fusedAt K w g u)) (Fusion.unsigned (fusedAt K w g u))) (w.field K) :=
    fused_meas h35 hK hw hu fun σ => newArm_meas h57 hK s σ
  have hcl : ∀ x ∈ closure half, ∀ σ : Side, coverOut Complex.I (σ.toRight x) ∈ closure half := fun x hx σ =>
    N63_7Fin.cover_out N65_2Fin.I_mem (N63_6Fin.toRight_cl σ hx)
  have hS := N51_1Fin.side_meas h35 N51_1Fin.codeStep hK hw hu
  have key : AEMeasurable (fun g => (newArm K s (Fusion.side (fusedAt K w g u)) (Fusion.unsigned (fusedAt K w g u))).map
      (exchange ∘ Fusion.chart (fusedAt K w g u) ∘ coverOut Complex.I ∘ (Fusion.side (fusedAt K w g u)).toRight)) (w.field K) := by
    refine map_aem (fun t ht => ?_) ?_
    · refine N17_2Rev.continuous_exchange.measurable.comp_aemeasurable ?_
      refine N42_1Fin.aemeasurable_at (F := fun g => Fusion.chart (fusedAt K w g u)) isClosed_closure.measurableSet (hck.mono fun g hg => hg.K_cont) hch
        (X := fun g => coverOut Complex.I ((Fusion.side (fusedAt K w g u)).toRight ((newArm K s (Fusion.side (fusedAt K w g u)) (Fusion.unsigned (fusedAt K w g u))).run t))) ?_ ?_
      · refine (N64_4Fin.meas_cover N65_2Fin.I_mem).comp_aemeasurable ?_
        have hM : Measurable fun p : Side × Sph => p.1.toRight p.2 := measurable_from_prod_countable_right fun σ => (N1_1.iso_toRight σ).continuous.measurable
        exact hM.comp_aemeasurable (hS.prodMk ((N1_1.measurable_run t).comp_aemeasurable hc))
      · filter_upwards [hgl] with g ⟨h1, h2⟩
        exact hcl _ ((new_out (d := fusedAt K w g u) hu h1 h2 s).2.2 ⟨t, ht, rfl⟩) _
    · filter_upwards [hgl] with g ⟨h1, h2⟩
      exact (new_out (d := fusedAt K w g u) hu h1 h2 s).2.1.comp (N60_4Fin.run_cont _).continuousOn fun t ht => ⟨t, ht, rfl⟩
  exact key.congr (hgl.mono fun g ⟨h1, h2⟩ => ((new_out (d := fusedAt K w g u) hu h1 h2 s).1).symm)

end IGBlueprint.Lib.N65_4Fin
