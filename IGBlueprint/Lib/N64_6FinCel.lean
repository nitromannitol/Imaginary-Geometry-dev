import IGBlueprint.Lib.N64_6FinLaw
import IGBlueprint.Lib.N64_6FinOld
import IGBlueprint.Lib.N47_2FinLawDis
import IGBlueprint.Lib.N47_2FinPla
import IGBlueprint.Lib.N47_3FinThr
import IGBlueprint.Lib.N49_3FinStr

/-!
# Node 64.6, step `OldGraphStep`: the cells of a comparison, for almost every field

47.2 gives the cells of a stopped word under the conditional laws. `dsc_ae`, `aem_cut`: the band and the path of the comparison are as `evt_law` asks.
`cand_cells`: for almost every field each disk of the band has a valid cell which draws the piece of the path. `oldGraphStep`: the step.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real ENNReal

namespace IGBlueprint.Lib.N64_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2FinLaw
open IGBlueprint.Lib.N42_1Fin (prob_law)

variable {K : ℝ} {u : ℂ} {w : Word} {d : Candidate} {g : HField}

/-- The event that the comparison is available. -/
theorem avail_meas (hK : 4 < K) (hw : w.branching K) (hd : d.valid K w) : NullMeasurableSet {g | d.available K w g} (w.field K) := by
  have hSB : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have hP0 : IsProbabilityMeasure (law0 d K w) := prob_law (N47_2Fin.dual_flowing hK) (N47_2Fin.moved_valid (N47_2Fin.profile_valid d K w) d.x)
  obtain ⟨C, m1, m2, m3, e, Φ, γ, y, W, p, hD⟩ := tip_data (w := w) hK hw hd
  obtain ⟨hs, hsm⟩ := N47_2Fin.slit_law (K := K) (by linarith) hw.1.1 d hd.1 hd.2.1
  have hsm' : (w.field K).map (N47_2Fin.slitField d K) = law0 d K w := hsm
  exact hD.mt.preimage (f := N47_2Fin.slitField d K) ⟨hs, by rw [hsm']⟩

/-- The facts on one comparison. -/
structure Cmp (K : ℝ) (w : Word) (u : ℂ) (d : Candidate) (g : HField) : Prop where
  comp : N47_2Fin.comparison d K w u g
  slit : N47_2Fin.Slit (d.slit K w g) (d.walks K w g)
  sub : (N47_2Fin.targetBranch K w d.e g).trace ⊆ closure half

/-- **The band of a comparison.** -/
theorem Cmp.dsc (h : Cmp K w u d g) (hu : u ∈ H) (hd : d.valid K w) : Dsc u (d.banks K w u g) (cut d K w u g) := by
  have hb := h.comp.2.2.1
  refine ⟨hb.1, fun C hC => ?_, ?_⟩
  · exact N60_4Fin.open_disc (N60_4Fin.disk_open hC) ((subset_closure.trans (N47_2Fin.disk_closed hC)).trans hb.2.2.1)
  · have h1 := (hb.1.1 .left).2.2
    rw [← h1]
    have hf := h.comp.2.1
    obtain ⟨p1, -, -, p4⟩ := N47_2Fin.placeStep d u hu hd.1 hd.2.1
    have hc : ContinuousOn (d.chart K w u g) (closure half) :=
      by
      have h3 : MapsTo (d.slit K w g).state.chart half half := fun x hx => (h.slit.geo.up hx).1
      exact p1.comp h.slit.geo.cont (h3.closure_of_continuousOn h.slit.geo.cont)
    have h2 := (N59_2Fin.map_facts' isClosed_closure.isCompact hf.2.2.1.2.2 hc).2.1
    show ((d.walks K w g .left).map (d.chart K w u g)).finish = _
    rw [h2, hf.2.2.1.2.1]
    show d.place u ((d.slit K w g).state.chart pole) = _
    rw [h.slit.geo.inf, p4]

/-- The path in the half-plane, from the branch and the band. -/
def cutOut (A : Curve) (q : Sph) : Curve := (A.map exchange).through {q}

theorem meas_cutOut : Measurable fun z : Curve × Sph => cutOut z.1 z.2 := by
  have h1 : Measurable fun z : Curve × Sph => z.1.map exchange := (N61_1.measurable_cmap N17_2Rev.continuous_exchange).comp measurable_fst
  exact CurveMeas.measurable_part.comp (h1.prodMk (measurable_const.prodMk (N14_1.measurable_firstTime_point.comp (h1.prodMk measurable_snd))))

theorem Cmp.cut_eq (h : Cmp K w u d g) (hu : u ∈ H) (hd : d.valid K w) :
    (cut d K w u g).map (toOut u) = cutOut (N47_2Fin.targetBranch K w d.e g) (outB u (d.banks K w u g) .left).start := by
  have htip : d.tip K w u g ∈ (N47_2Fin.boundary d K w u g).trace := by
    have h1 := h.comp.1.2.2.1
    have h2 : ((d.slit K w g).state.past.map (d.place u)).finish = d.tip K w u g :=
      (N59_2Fin.map_facts' isClosed_closure.isCompact h.slit.geo.sub (N47_2Fin.placeStep d u hu hd.1 hd.2.1).1).2.1
    rwa [h2] at h1
  have hfin : (cut d K w u g).finish = d.tip K w u g := by
    show ((N47_2Fin.boundary d K w u g).part 0 _).finish = _
    rw [N60_4Fin.part_finish]; exact N47_2Fin.first_run htip
  have hst : (outB u (d.banks K w u g) .left).start = toOut u (d.tip K w u g) := by
    have h1 : (outB u (d.banks K w u g) .left).start = toOut u (d.banks K w u g .left).start := (N7_4Fin.map_facts' (out_cont hu).continuousOn).1
    rw [h1, ← hfin]; exact congrArg _ (h.comp.2.2.1.1.1 .left).2.1
  obtain ⟨-, -, -, -, -, h3⟩ := N47_3Fin.through_map (c := N47_2Fin.boundary d K w u g) (Φ := toOut u) (out_cont hu).continuousOn htip
    fun y _ e => out_injective hu e
  have h4 : (N47_2Fin.boundary d K w u g).map (toOut u) = (N47_2Fin.targetBranch K w d.e g).map exchange := by
    show ((N47_2Fin.targetBranch K w d.e g).map (roundIn u)).map (toOut u) = _
    rw [N60_4Fin.map_comp ((N47_2Fin.continuousOn_roundIn hu).mono h.sub) (out_cont hu).continuousOn]
    exact N60_4Fin.map_congr fun x hx => congrArg exchange (N47_2Fin.dth_roundIn hu (h.sub hx)).2
  unfold cutOut
  rw [hst, ← h4]
  exact h3.symm

theorem cmp_ae (h35 : Open35_3) (h47 : N47_2Fin.Statement) (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) (hd : d.valid K w) :
    ∀ᵐ g ∂w.field K, d.available K w g → Cmp K w u d g := by
  obtain ⟨z, hz⟩ := N60_1Fin.exists_dense
  obtain ⟨-, B', -, h2⟩ := h47 K w u z {d} hK.1 hw hu hz (countable_singleton d) (fun c hc => by rw [show c = d from hc]; exact hd)
  filter_upwards [h2.2, N47_2Fin.slitStep K w d hK.1 hw hd,
    N49_3Fin.startStep (N51_1Fin.diskLaw h35) K w hK hw d.e (frontier_subset_closure hd.1)] with g a1 a2 a3 ha
  exact ⟨(a1 d (Or.inl rfl) ha).1, a2 ha, a3.2⟩

/-- Two kernels agree on a measurable set. -/
theorem meas_ker {A : Type} [MeasurableSpace A] (L : Kernel A HField) [IsMarkovKernel L] {F : HField → A} (hF : Measurable F) :
    MeasurableSet {q : A × HField | L (F q.2) = L q.1} := by
  have hSB : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have h1 := meas_law (L.comap (Prod.fst : A × HField → A) measurable_fst) (A := fun _ (g : HField) => g) measurable_snd
    (ν := fun q => L (F q.2)) (L.measurable.comp (hF.comp measurable_snd))
  convert h1 using 1
  ext q
  show L (F q.2) = L q.1 ↔ (L q.1).map id = L (F q.2)
  rw [Measure.map_id]; exact eq_comm

/-- **The cells of a comparison, for almost every field.** -/
theorem cand_cells (h35 : Open35_3) (h47 : N47_2Fin.Statement) (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) (hd : d.valid K w) :
    ∀ᵐ g ∂w.field K, d.available K w g → ∀ B ∈ (d.banks K w u g).disks,
      ∃ R : RoundCell, R.valid K w u (d.banks K w u g) B ∧ drawn R K u B (cut d K w u g) g := by
  have hK0 : 0 < K := by linarith [hK.1]
  have hSB : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have hprob : IsProbabilityMeasure (w.field K) := N15_8Fin.isProb_field K w
  have hne : Nonempty HField := (w.field K).nonempty_of_neZero
  have hav := avail_meas hK.1 hw hd
  set P := (w.field K).restrict {g | d.available K w g} with hP
  obtain ⟨z, hz⟩ := N60_1Fin.exists_dense
  obtain ⟨-, B', -, h2⟩ := h47 K w u z {d} hK.1 hw hu hz (countable_singleton d) (fun c hc => by rw [show c = d from hc]; exact hd)
  obtain ⟨κ, hG, hκ⟩ := h2.1 d (Or.inl rfl)
  obtain ⟨L, hL, hKL, -⟩ := N1_1.map_pair_eq_compProd hG
  have hcmp : ∀ᵐ g ∂P, Cmp K w u d g := (ae_restrict_iff'₀ hav).2 (cmp_ae h35 h47 hK hw hu hd)
  -- the measurable versions
  have hB : AEMeasurable (fun g => (outB u (d.banks K w u g) .left).start) P :=
    (N1_1.measurable_start.comp (N61_1.measurable_cmap (out_cont hu))).comp_aemeasurable ((measurable_pi_apply Side.left).comp_aemeasurable (measurable_snd.comp_aemeasurable hG.1))
  have hT : AEMeasurable (N47_2Fin.targetBranch K w d.e) P := (N51_1Fin.treeMeas h35 K w hK hw d.e hd.1).mono_measure Measure.restrict_le_self
  have hX : AEMeasurable (fun g => (cut d K w u g).map (toOut u)) P :=
    (meas_cutOut.comp_aemeasurable (hT.prodMk hB)).congr (hcmp.mono fun g h => (h.cut_eq hu hd).symm)
  set F0 := hG.1.mk _
  set X0 := hX.mk _
  have hF0 : Measurable F0 := hG.1.measurable_mk
  have hX0 : Measurable X0 := hX.measurable_mk
  have hSBb : StandardBorelSpace BankPair := inferInstance
  have f1 : ∀ᵐ x ∂P.map (fun g => ((d.slit K w g).info, d.banks K w u g)), ∀ᵐ g ∂κ x, (F0 g).2 = x.2 ∧ L (F0 g) = L x := by
    refine fib_pair hG (S := {q | (F0 q.2).2 = q.1.2 ∧ L (F0 q.2) = L q.1}) ?_ (hG.1.ae_eq_mk.mono fun g hg => ?_)
    · exact (measurableSet_eq_fun (measurable_snd.comp (hF0.comp measurable_snd)) (measurable_snd.comp measurable_fst)).inter (meas_ker L hF0)
    · exact ⟨congrArg Prod.snd hg.symm, congrArg L hg.symm⟩
  have f2 := N61_2Fin.ae_fib hG hcmp
  have f3 := N61_2Fin.ae_fib hG hX.ae_eq_mk
  have f4 := N61_2Fin.ae_fib hG hG.1.ae_eq_mk
  -- the events under the conditional laws
  have hlaw : ∀ᵐ x ∂P.map (fun g => ((d.slit K w g).info, d.banks K w u g)), ∃ e : Chamber → RoundCell, ∀ B ∈ x.2.disks,
      (e B).valid K w u x.2 B ∧ HasLawOn (κ x) ((e B).field K u) (((e B).b.innerWord K).field K) ∧
        ∀ᵐ g ∂κ x, g ∈ Evt K u L F0 X0 (lab (B.image (toOut u)), lab B, cls (e B)) := by
    filter_upwards [hκ, hKL, f1, f2, f3, f4] with x ⟨e, he1, he2, _⟩ a1 b1 b2 b3 b4
    refine ⟨e, fun B hB => ⟨(he1 B hB).1, field_law hK0 _ (he1 B hB).2, ?_⟩⟩
    refine evt_law hK0 hu (X := cut d K w u) ?_ (b1.mono fun g h => ⟨h.1, h.2.trans a1⟩) (b3.mono fun g h => h.symm) hB (he1 B hB).1 (he1 B hB).2
      (he2.mono fun g h => h B hB)
    filter_upwards [b1, b2, b4] with g c1 c2 c3
    have h1 := c2.dsc hu hd
    rwa [show d.banks K w u g = x.2 from (congrArg Prod.snd c3).trans c1.1] at h1
  have hev := fam_fib hG (T := Evt K u L F0 X0) fun q => um_evt hu hF0 hX0 L q P inferInstance
  have hfin : ∀ᵐ g ∂P, ∀ B ∈ (d.banks K w u g).disks,
      ∃ R : RoundCell, R.valid K w u (d.banks K w u g) B ∧ drawn R K u B (cut d K w u g) g := by
    filter_upwards [hev, ae_of_ae_map hG.1 (hlaw.and hKL), hcmp, hX.ae_eq_mk, hG.1.ae_eq_mk] with g a1 ⟨⟨e, he⟩, a2⟩ a3 a4 a5 B hB
    obtain ⟨h1, h2, h3⟩ := he B hB
    refine ⟨e B, h1, cell_draw hK0 hK.2 hu (F := F0) (X0 := X0) (a3.dsc hu hd) (congrArg Prod.snd a5.symm) ((congrArg L a5.symm).trans a2) a4.symm hB h1 h2
      (a1 _ h3)⟩
  exact (ae_restrict_iff'₀ hav).1 hfin

/-- **The step `OldGraphStep`.** -/
theorem oldGraphStep : OldGraphStep := fun h35 h47 _ _ _ _ hK hw hu =>
  old_of_cells h35 h47 hK hw hu fun _ hc => cand_cells h35 h47 hK hw hu hc

end IGBlueprint.Lib.N64_6Fin
