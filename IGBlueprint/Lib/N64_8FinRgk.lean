import IGBlueprint.Lib.N64_8FinRgh
import IGBlueprint.Lib.N61_3Fin
import IGBlueprint.Lib.N57_1Fin
import IGBlueprint.Lib.N47_2FinWalPth
import IGBlueprint.Lib.N51_1FinTreLim

/-!
# Node 64.8: pieces on simple arcs, the kernel

`TT`: the event read from the tips at rational times, which is universally measurable. `qt_iff`: it is `RW`. `giv_um`: a universally measurable
event which is almost sure in the fibres is almost sure. `rw_target`: the radial paths of the words with a boundary target begin without pieces on
simple arcs, since they begin as a chord. `kern_rw`: the same for the kernel.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N64_8Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (Whole)
open IGBlueprint.Lib.N47_2Fin.Wal (UM)
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N61_3Fin (Wd JD mg up Up spin)
open IGBlueprint.Lib.N49_2Fin (rK)

/-- The tips at rational times. -/
def qt (W : Angle) : ℚ → Sph := fun s => pt (N20_1T.tipM (s : ℝ).toNNReal W)

theorem meas_qt : Measurable qt := measurable_pi_iff.2 fun _ => PathMeasurable.measurable_pt.comp (N20_1T.measurable_tipM _)

/-- No early piece on a simple arc, read at rational times. -/
def TT : Set (ℚ → Sph) := {x | ∃ n : ℕ, ∀ z : ℚ × ℚ, 0 ≤ z.1 → z.1 < z.2 → (z.2 : ℝ) ≤ 1 / ((n:ℝ) + 1) → ∀ c : Curve, c.Simple →
  ¬ ∀ s : ℚ, z.1 ≤ s → s ≤ z.2 → x s ∈ c.trace}

theorem um_TT : UM TT := by
  have i1 : StandardBorelSpace Sph := N51_1Fin.Tre.sb_sph
  have e : TT = ⋃ n : ℕ, ⋂ z : ℚ × ℚ, {x | ∀ c : Curve, (x, c) ∈ {y : (ℚ → Sph) × Curve | 0 ≤ z.1 → z.1 < z.2 → (z.2 : ℝ) ≤ 1 / ((n:ℝ) + 1) →
      y.2.Simple → ¬ ∀ s : ℚ, z.1 ≤ s → s ≤ z.2 → y.1 s ∈ y.2.trace}} := by
    ext x
    rw [mem_iUnion]
    refine exists_congr fun n => ?_
    rw [mem_iInter]
    exact forall_congr' fun z => ⟨fun h c h1 h2 h3 hc => h h1 h2 h3 c hc, fun h h1 h2 h3 c hc => h c h1 h2 h3 hc⟩
  rw [e]
  refine UM.iUnion fun n => UM.iInter fun z => UM.all ?_
  refine measurableSet_setOfPred.2 (measurable_const.imp (measurable_const.imp (measurable_const.imp (Measurable.imp ?_ (Measurable.not ?_)))))
  · exact measurableSet_setOfPred.1 (N4_5I.measurableSet_simple.preimage measurable_snd)
  · refine Measurable.forall fun s => measurable_const.imp (measurable_const.imp ?_)
    have hm : Measurable fun y : (ℚ → Sph) × Curve => (y.1 s, y.2) := ((measurable_pi_apply s).comp measurable_fst).prodMk measurable_snd
    exact measurableSet_setOfPred.1 (hm N61_2Fin.measurable_mem_trace)

theorem qt_iff {W : Angle} (hW : Continuous W) (hg : ∀ t, diskGenerated W t) (hc : Continuous (radialTip W)) : qt W ∈ TT ↔ RW W := by
  have e : ∀ s : ℚ, qt W s = pt (radialTip W (s : ℝ).toNNReal) := fun s => congrArg pt (N20_1T.tipM_eq hW (hg _))
  refine exists_congr fun n => ⟨fun h p q hpq hq c hcs hsub => ?_, fun h z h0 hz hq c hcs hall => ?_⟩
  · obtain ⟨p', h1, h2⟩ := exists_rat_btwn (show (p:ℝ) < q from hpq)
    obtain ⟨q', h3, h4⟩ := exists_rat_btwn h2
    refine h (p', q') (by exact_mod_cast p.coe_nonneg.trans h1.le) (by exact_mod_cast h3) (h4.le.trans hq) c hcs fun s hs1 hs2 => ?_
    rw [e]
    have h5 : (p':ℝ) ≤ s := by exact_mod_cast hs1
    have h6 : (s:ℝ) ≤ q' := by exact_mod_cast hs2
    exact hsub ⟨_, ⟨NNReal.le_toNNReal_of_coe_le (h1.le.trans h5), Real.toNNReal_le_iff_le_coe.2 (h6.trans h4.le)⟩, rfl⟩
  · have hz' : (z.1:ℝ) < z.2 := by exact_mod_cast hz
    have h0' : (0:ℝ) ≤ z.1 := by exact_mod_cast h0
    refine h (z.1:ℝ).toNNReal (z.2:ℝ).toNNReal ((Real.toNNReal_lt_toNNReal_iff_of_nonneg h0').2 hz') (by rw [Real.coe_toNNReal _ (h0'.trans hz'.le)]; exact hq) c hcs ?_
    let f : ℝ → Sph := fun x => pt (radialTip W x.toNNReal)
    have hf : Continuous f := OnePoint.continuous_coe.comp (hc.comp continuous_real_toNNReal)
    have h1 : Icc (z.1:ℝ) z.2 ⊆ f ⁻¹' c.trace := by
      rw [← closure_Ioo hz'.ne]
      refine closure_minimal ((Rat.denseRange_cast (𝕜 := ℝ)).open_subset_closure_inter isOpen_Ioo |>.trans (closure_minimal ?_ ((N37_3.isCompact_trace c).isClosed.preimage hf)))
        ((N37_3.isCompact_trace c).isClosed.preimage hf)
      rintro _ ⟨hx, s, rfl⟩
      show f s ∈ c.trace
      have := hall s (by exact_mod_cast hx.1.le) (by exact_mod_cast hx.2.le)
      rwa [e] at this
    rintro _ ⟨s, hs, rfl⟩
    have h2 := @h1 (s:ℝ) ⟨Real.toNNReal_le_iff_le_coe.1 hs.1, by
      have := NNReal.coe_le_coe.2 hs.2; rwa [Real.coe_toNNReal _ (h0'.trans hz'.le)] at this⟩
    have h3 : f s ∈ c.trace := h2
    simpa only [f, Real.toNNReal_coe] using h3

/-- **A universally measurable event in the fibres.** -/
theorem giv_um {Ω X Y Z : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] [Nonempty Y]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Ω → X} {G : Ω → Y} {κ : X → Measure Y} (h : Given P F G κ) (hF : Measurable F) {S : Set X}
    (hS : MeasurableSet S) {f : Y → Z} (hf : Measurable f) {T : Set Z} (hT : UM T) (hae : ∀ᵐ ω ∂P, F ω ∈ S → ∀ᵐ y ∂κ (F ω), f y ∈ T) :
    ∀ᵐ ω ∂P, F ω ∈ S → f (G ω) ∈ T := by
  have hfG : AEMeasurable (fun ω => f (G ω)) P := hf.comp_aemeasurable h.2.1
  obtain ⟨T', h1, h2, h3⟩ := (hT (P.map fun ω => f (G ω)) inferInstance).exists_measurable_subset_ae_eq
  obtain ⟨N, h4, h5, h6⟩ := exists_measurable_superset_of_null (show (P.map fun ω => f (G ω)) (T \ T') = 0 from (ae_eq_set.1 h3).2)
  have h7 : ∀ᵐ ω ∂P, f (G ω) ∉ N := ae_of_ae_map hfG (measure_eq_zero_iff_ae_notMem.1 h6)
  have h8 : ∀ᵐ x ∂P.map F, ∀ᵐ y ∂κ x, (x, y) ∈ {p : X × Y | f p.2 ∉ N} :=
    N5_2Fin.ae_kernel_of_ae h ((hf.comp measurable_snd) h5).compl h7
  have h9 := ae_of_ae_map hF.aemeasurable h8
  have h10 := N49_1Fin.giv_ae h hF hS (Q := {p : X × Y | f p.2 ∈ T'}) ((hf.comp measurable_snd) h2) (by
    filter_upwards [hae, h9] with ω k1 k2 k3
    filter_upwards [k1 k3, k2] with y k4 k5
    by_contra k6
    exact k5 (h4 ⟨k4, k6⟩))
  filter_upwards [h10] with ω k1 k2
  exact h1 (k1 k2)

variable {K : ℝ} {w : Word} {u : ℂ} {b : CircleWord}

/-- **The path begins as a chord.** -/
theorem rw_target (h35 : Open35_3) (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) : ∀ᵐ g ∂w.field K,
    Whole (N33_1Rep.radialTarget K w u g) ∧ AllGen (N33_1Rep.radialTarget K w u g).W ∧ RW (N33_1Rep.radialTarget K w u g).W := by
  have hK0 : 0 < K := by linarith [hK.1]
  have hvh : pt u ∈ half := ⟨u, hu, rfl⟩
  obtain ⟨g1, -, -, g4⟩ := h35 K w hK.1 hw half (pt 0) pole id N17_2Close.stripChart_id
  have hpc : pole ∈ closure half := by
    rw [← show (alongRay .right).finish = pole from N17_1Fin.ray_good.2.2.1]
    exact N17_1Fin.ray_good.2.2.2 (N15_8Fin.finish_mem _)
  have hr := N5_2.ready_of_legal hw.1
  have h1 := N57_1Fin.of_graph hK0 hw.1.1 g1 ((n15_1 K hK.1).1 w hr)
  have h2 := N57_1Fin.of_graph hK0 hw.1.1 g1 (N15_1.ae_start_ready hK0 hr)
  have h4 := g4 pole hpc (pt u) (subset_closure hvh) (OnePoint.coe_ne_infty u)
  have hv0 : pt u ≠ pt 0 := fun h => N57_1Fin.ne_zero_of_H hu (OnePoint.coe_injective h)
  filter_upwards [h1, h2, h4, N49_5Fin.whole_ae h35 hK hw hu] with g a1 a2 a4 ⟨a5, a6, _⟩
  have e1 : N36_2Fin.targetBranch K w pole g = graphPath K w g := by
    unfold N36_2Fin.targetBranch
    rw [ite_eq_right (show pole ≠ pt 0 from (OnePoint.coe_ne_infty (0 : ℂ)).symm), ite_eq_left rfl]
  have e2 : N36_2Fin.targetBranch K w (pt u) g = (N33_1Rep.radialTarget K w u g).path.map (diskToHalf u) := by
    unfold N36_2Fin.targetBranch
    rw [ite_eq_right hv0, ite_eq_right (show pt u ≠ pole from OnePoint.coe_ne_infty u), ite_eq_left hvh]; rfl
  rw [N1_1.map_id, N1_1.map_id, e1, e2] at a4
  exact ⟨a5, a6, rw_chord a5 a6 hu a2 a1.1 a4⟩

/-- **The kernel.** -/
theorem kern_rw (h35 : Open35_3) (hK : narrow K) (hb : Wd K b) : ∀ᵐ x ∂diskK K 0 (rK K) b, qt x.1.W ∈ TT := by
  have hK0 : 0 < K := by linarith [hK.1]
  obtain ⟨g, hg, hne⟩ := ((Ioo_infinite (show (0:ℝ) < 2 * π by positivity)).sdiff (finite_range b.gap)).nonempty
  obtain ⟨w, hw⟩ := N61_3Fin.exists_wp hK hb hg fun i h => hne ⟨i, h⟩
  obtain ⟨h1, h2⟩ := N61_3Fin.up_law h35 hK hb hw hg
  have h3 := rw_target h35 hK hw.br (N61_3Fin.up_mem hg)
  rw [← h1] at h3
  have h4 := ae_of_ae_map (N61_3Fin.meas_up hg).aemeasurable h3
  have h5 : ∀ᵐ y ∂mg K b, RW (JD K b y).W := by
    filter_upwards [h2, h4] with y k1 ⟨k2, k3, k4⟩
    have k5 := rw_rot k3 k2.tip_cont (-spin b g) k4
    have e : (fun s => -spin b g + (N33_1Rep.radialTarget K w (up g) (Up K g b y)).W s) = (JD K b y).W := funext fun s => by rw [k1]; ring
    rwa [e] at k5
  have h6 := ae_of_ae_map measurable_snd.aemeasurable h5
  obtain ⟨ε, hε, hc⟩ := hb.cls
  have hfst : (diskK K 0 (rK K) b).map Prod.fst = radial K (0 / Real.sqrt K) b := ((N35_2Fin.diskK_spec K 0 (rK K) hK0).2 b hb.legal.1).1.1
  have h7 := N35_2Fin.ae_good (μ := 0) hK0 hε hc
  rw [show (0:ℝ) = 0 / Real.sqrt K by simp, ← hfst] at h7
  filter_upwards [h6, ae_of_ae_map measurable_fst.aemeasurable h7, N61_3Fin.path_ae hK0 hb.legal] with x k1 ⟨k2, _⟩ k3
  rw [k3] at k1
  refine (qt_iff k2.contW (fun t => k2.valid.2 t (by rw [k2.life]; exact ENNReal.coe_lt_top)) ?_).2 k1
  have k4 := k2.valid.1
  rw [k2.life] at k4
  exact continuousOn_univ.1 (k4.mono fun t _ => ENNReal.coe_lt_top)

end IGBlueprint.Lib.N64_8Fin
