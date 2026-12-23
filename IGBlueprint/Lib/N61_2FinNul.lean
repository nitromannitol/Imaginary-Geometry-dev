import IGBlueprint.Lib.N61_2FinHit
import IGBlueprint.Lib.N61_2FinAng
import IGBlueprint.Lib.N60_1FinAsm
import IGBlueprint.Lib.N51_1FinTreCha

/-!
# Node 61.2: visited boundary points at a fixed time

`point_seen`: a fixed boundary point which is visited before the time `t` is almost surely not on the boundary of the cell at the time `t`.
`seen_null`: so almost surely the visited boundary points on the boundary of this cell are null (Fubini, on the law of the cut curve).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N61_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N49_3Fin (Run toH)
open IGBlueprint.Lib.N47_2Fin (Whole)
open IGBlueprint.Lib.N51_1Fin.Tre (Rd Cut cut_ae split_ae atPoint_sub atPoint_anti pt_closure frontier_ne)
open IGBlueprint.Lib.N60_1Fin (Screened screenStep earlyStep)
open IGBlueprint (radialTarget)

variable {K : ℝ} {w : Word} {u : ℂ}

/-- A real point on the boundary of the component of `u`, visited before the end. -/
def Bad (u : ℂ) : Set (ℝ × Curve) := {q | realPt q.1 ∈ closure (q.2.atPoint u) ∧ realPt q.1 ∈ q.2.trace ∧ realPt q.1 ≠ q.2.finish}

theorem atPoint_open (B : Curve) (u : ℂ) : IsOpen (B.atPoint u) := (N60_1Fin.half_open.sdiff (N9_8.isClosed_trace B)).connectedComponentIn

theorem measurable_near (hu : u ∈ H) : MeasurableSet {q : ℝ × Curve | realPt q.1 ∈ closure (q.2.atPoint u)} := by
  let c : ℚ × ℚ → ℂ := fun q => ⟨q.1, q.2⟩
  have e : {q : ℝ × Curve | realPt q.1 ∈ closure (q.2.atPoint u)} =
      ⋂ n : ℕ, ⋃ q : ℚ × ℚ, {y | dist (c q) (y.1 : ℂ) < 1 / ((n : ℝ) + 1)} ∩ {y | pt (c q) ∈ y.2.atPoint u} := by
    ext ⟨x, B⟩
    simp only [mem_ofPred_eq, mem_iInter, mem_iUnion, mem_inter_iff]
    have hsub : B.atPoint u ⊆ half := (connectedComponentIn_subset _ _).trans sdiff_subset
    have e1 : realPt x ∈ closure (B.atPoint u) ↔ (x : ℂ) ∈ closure (pt ⁻¹' B.atPoint u) := by
      rw [← N47_2Fin.mem_closure_pt, image_preimage_eq_of_subset]
      · rfl
      · intro v hv; obtain ⟨z, -, e⟩ := hsub hv; exact ⟨z, e⟩
    rw [e1, Metric.mem_closure_iff]
    constructor
    · intro hp n
      obtain ⟨z, hz, hd'⟩ := hp (1/((n:ℝ)+1)) (by positivity)
      have hO : IsOpen (pt ⁻¹' B.atPoint u ∩ ball (x : ℂ) (1/((n:ℝ)+1))) := ((atPoint_open B u).preimage OnePoint.continuous_coe).inter isOpen_ball
      have hd : DenseRange c := by
        have h1 : DenseRange (fun q : ℚ × ℚ => ((q.1 : ℝ), (q.2 : ℝ))) := Rat.denseRange_cast.prodMap Rat.denseRange_cast
        exact (Complex.equivRealProdCLM.symm.surjective.denseRange).comp h1 Complex.equivRealProdCLM.symm.continuous
      obtain ⟨q, hq1, hq2⟩ := hd.exists_mem_open hO ⟨z, hz, by rw [mem_ball, dist_comm]; exact hd'⟩
      exact ⟨q, hq2, hq1⟩
    · intro hp ε hε
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      obtain ⟨q, h1, h2⟩ := hp n
      exact ⟨c q, h2, by rw [dist_comm]; exact h1.trans hn⟩
  rw [e]
  refine MeasurableSet.iInter fun n => MeasurableSet.iUnion fun q => MeasurableSet.inter ?_ ?_
  · exact measurableSet_lt (measurable_const.dist (Complex.measurable_ofReal.comp measurable_fst)) measurable_const
  · exact measurable_snd (N60_1Fin.measurableSet_comp hu)

theorem measurable_Bad (hu : u ∈ H) : MeasurableSet (Bad u) := by
  have hb : BorelSpace Sph := PathMeasurable.sph_borel
  have hs : SecondCountableTopology Sph := CurveBorel.sph_secondCountable
  have hr : Measurable realPt := (N8_1Fin.continuous_realPt).measurable
  refine (measurable_near hu).inter (((hr.comp measurable_fst).prodMk measurable_snd measurable_mem_trace).inter ?_)
  exact (measurableSet_eq_fun (hr.comp measurable_fst) (N1_1.measurable_finish.comp measurable_snd)).compl

/-- **A fixed point.** -/
theorem point_seen (h35 : Open35_3) (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) {t : ℝ≥0} (ht0 : 0 < t) :
    ∀ᵐ x : ℝ, ∀ᵐ g ∂w.field K, t < Fusion.time (fusedAt K w g u) → (x, ((radialTarget K w u g).arc t).map (diskToHalf u)) ∉ Bad u := by
  have hex : ∀ e : {e : ℚ // (e : ℝ) ≠ 0}, ∃ N : Set ℝ, N.Countable ∧ ∀ x ∉ N, ∀ᵐ g ∂w.field K,
      Screened (N36_2Fin.targetBranch K w (realPt (e.1 : ℝ)) g) x (realPt (e.1 : ℝ)) := fun e => screenStep h35 K w hK hw e.1 e.2
  choose N hN hN' using hex
  filter_upwards [((countable_iUnion hN).ae_notMem volume : ∀ᵐ x : ℝ, x ∉ ⋃ e, N e)] with x hx
  have hx' : ∀ e, x ∉ N e := fun e h => hx (mem_iUnion.2 ⟨e, h⟩)
  have hfr : ∀ e : {e : ℚ // (e : ℝ) ≠ 0}, realPt (e.1 : ℝ) ∈ frontier half := fun e => N17_2Far.pt_real_mem _
  filter_upwards [cut_ae h35 hK hw hu, ae_all_iff.2 fun e => hN' e x (hx' e), ae_all_iff.2 fun e : {e : ℚ // (e : ℝ) ≠ 0} =>
    split_ae h35 hK hw (frontier_subset_closure (hfr e)) (pt_closure hu) (frontier_ne (hfr e) hu)] with g ⟨hR, hV, hC⟩ hS hA htT ⟨h1, h2, h3⟩
  set r := radialTarget K w u g with hr
  set P := (r.arc t).map (diskToHalf u) with hPdef
  have hW : Whole r := hR.whole
  have hP : P.trace ⊆ closure half := (N49_3Fin.cut_side hR.whole hR.gen hu t).2
  have hpp : P.Prefix (Fusion.past (fusedAt K w g u)) := N51_1Fin.Tre.prefix_map (hW.arc_prefix htT.le) (N59_2Fin.continuous_diskToHalf u hu)
  have hmem : ∀ B : Curve, B.Prefix (Fusion.past (fusedAt K w g u)) → pt u ∈ B.atPoint u := fun B hB => atPoint_anti (N49_3Fin.trace_prefix hB) u hC.mem
  have hnt : P.Nontrivial := by
    obtain ⟨v, hv, hne⟩ := hW.moves ht0
    show P.trace.Nontrivial
    rw [half_trace hW hu]
    exact ⟨_, mem_image_of_mem _ ⟨v, ⟨zero_le, hv.2⟩, rfl⟩, _, mem_image_of_mem _ ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩, fun e => hne (by
      have := N51_1Fin.Tre.toH_inj hu e; simpa using this)⟩
  have hstr : ∀ B : Curve, B.StrictPrefix P → pt u ∈ B.atPoint u ∧ B.collarAt (B.atPoint u) := fun B hB => by
    have hB' : B.Prefix (Fusion.past (fusedAt K w g u)) := StrongMarkov.prefix_trans hB.1 hpp
    refine ⟨hmem B hB', hC.yes B ⟨hB', fun e => ?_⟩⟩
    obtain ⟨s, hs, he⟩ := N49_3Fin.cut_strict hW hu ht0 hB
    rw [e, show (Fusion.past (fusedAt K w g u)).trace = toH u '' (radialTip r.W '' Icc 0 (Fusion.time (fusedAt K w g u))) from N49_3Fin.cut_trace hW hu _] at he
    have := (N51_1Fin.Tre.dom_of_tips hR.gen hR.gen ((N51_1Fin.Tre.toH_inj hu).image_injective he)).1
    exact absurd (this ▸ hs) (not_lt.2 htT.le)
  have hear := earlyStep P (N36_2Fin.targetBranch K w (pt u) g) (fun e => N36_2Fin.targetBranch K w (realPt e) g) u x hu hnt hP (StrongMarkov.prefix_trans hpp hC.pre) hstr
    (hmem P hpp) fun e h0 _ => ⟨hA ⟨e, h0⟩, hS ⟨e, h0⟩⟩
  obtain ⟨s, hs, hsx⟩ := h2
  refine hear s ⟨hs.1, lt_of_le_of_ne hs.2 fun e => h3 ?_⟩ hsx h1
  rw [← hsx, e]; rfl

/-- **The visited points are null.** -/
theorem seen_null (h35 : Open35_3) (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) {t : ℝ≥0} (ht0 : 0 < t) :
    ∀ᵐ g ∂w.field K, t < Fusion.time (fusedAt K w g u) → volume {x : ℝ | (x, ((radialTarget K w u g).arc t).map (diskToHalf u)) ∈ Bad u} = 0 := by
  have hprob : IsProbabilityMeasure (w.field K) := N7_1F.isProb_word K w
  have hD := N51_1Fin.Tre.pth_of h35 hK hw hu
  have hd : Rd (w.field K) (radialTarget K w u) (fun _ => t) (w.circular K u) := ⟨hD.mR, aemeasurable_const, hD.run⟩
  have hB : AEMeasurable (fun g => ((radialTarget K w u g).arc t).map (diskToHalf u)) (w.field K) := hd.arc hu
  have hS : NullMeasurableSet {g | t < Fusion.time (fusedAt K w g u)} (w.field K) := nullMeasurableSet_lt aemeasurable_const hD.mT
  set Q := ((w.field K).restrict {g | t < Fusion.time (fusedAt K w g u)}).map fun g => ((radialTarget K w u g).arc t).map (diskToHalf u) with hQ
  have hM := measurable_Bad hu
  have h1 : ∀ᵐ x : ℝ, ∀ᵐ c ∂Q, (x, c) ∈ (Bad u)ᶜ := by
    filter_upwards [point_seen h35 hK hw hu ht0] with x hx
    refine (ae_map_iff hB.restrict (measurable_prodMk_left hM.compl)).2 ?_
    exact (ae_restrict_iff'₀ hS).2 hx
  have h2 := (Measure.ae_ae_comm hM.compl).1 h1
  have h3 := (ae_restrict_iff'₀ hS).1 (ae_of_ae_map hB.restrict h2)
  filter_upwards [h3] with g hg ht
  exact measure_eq_zero_iff_ae_notMem.2 (hg ht)

end IGBlueprint.Lib.N61_2Fin
