import IGBlueprint.Lib.N47_4FinFld
import IGBlueprint.Lib.N64_6FinCel
import IGBlueprint.Lib.N47_2FinTipAsm
import IGBlueprint.Lib.N56_9FinTarget

/-!
# Node 47.4: the cells of a candidate draw the pieces of its path

`cells_ae`: for `8 ≤ K` and almost every field, each disk of the band of a candidate has a valid cell which draws the piece of the path. This is `cand_cells` of
64.6 for `8 ≤ K`; the branch to a boundary mark is measurable (`meas_tb`), and the pieces fill the closed cells (`piece_full`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace IGBlueprint.Lib.N47_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2FinLaw IGBlueprint.Lib.N64_6Fin
open IGBlueprint.Lib.N27_5FinLR (mapOn mapOn_eq)

variable {K : ℝ} {w : Word} {u : ℂ} {d : Candidate} {g : HField}

section Meas

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

/-- The branch to a boundary mark is measurable. -/
theorem meas_tb (hK : 0 < K) (hw : w.ordered) {v : Sph} (hf : v ∈ frontier half) : AEMeasurable (N47_2Fin.targetBranch K w v) (w.field K) := by
  classical
  have h2 : v ∉ half := N47_2Fin.not_half hf
  by_cases h0 : v = pt 0
  · have e : N47_2Fin.targetBranch K w v = fun _ => Curve.const (pt 0) := funext fun h => ite_eq_left h0
    rw [e]; exact aemeasurable_const
  by_cases h1 : v = pole
  · have e : N47_2Fin.targetBranch K w v = graphPath K w := funext fun h => (ite_eq_right h0).trans (ite_eq_left h1)
    rw [e]; exact (N7_4Fin.meas_graph hK hw).aemeasurable
  rcases N17_2Far.frontier_half_cases hf with h | ⟨r, rfl⟩
  · exact absurd h h1
  · have hr : r ≠ 0 := fun h => h0 (by rw [h, Complex.ofReal_zero])
    have e : N47_2Fin.targetBranch K w (pt (r : ℂ)) = fun h => (graphPath K (w.retarget K r) (targetField K r h)).map (targetMap r) :=
      funext fun h => (ite_eq_right h0).trans ((ite_eq_right h1).trans (ite_eq_right h2))
    have hc := N33_1Fin.continuous_targetMap hr
    rw [e]
    exact N56_9Fin.aem_map hc.measurable ((N7_4Fin.meas_graph hK (N56_9Fin.retarget_ordered hw K hr)).comp
      (N33_1FinBd.measurable_targetField hr)).aemeasurable (ae_of_all _ fun _ => hc.continuousOn)

end Meas

/-- **For `8 ≤ K` the pieces fill the closed cells.** -/
theorem piece_full {Z : BankPair} {X : Curve} {t : Sph} (h : Rnd K u Z X t) (hK : 8 ≤ K) {C : Chamber} (hC : C ∈ Z.disks) : (C.piece X).trace = closure C.U := by
  have hO := h.band.1
  have hcov := (hO.2.2.2.2.2.1.1 C hC).2
  have hUo : IsOpen C.U := N60_4Fin.disk_open hC
  refine hcov.2.2.2.1.antisymm (closure_minimal (fun z hz => ?_) (N9_8.isClosed_trace _))
  have hzY : z ∈ X.trace := by rw [h.band.2.2.2 hK]; exact Or.inl (mem_biUnion hC hz)
  have hzc : z ∉ Z.contacts := fun h1 => by
    have h2 : z ∈ frontier Z.closed := by rw [hO.2.2.2.2.2.2.2.2.2.2.2.2]; exact Or.inl h1.1
    exact h2.2 (interior_maximal (fun y hy => Or.inl (mem_biUnion hC hy)) hUo hz)
  obtain ⟨C', ⟨hC', h1, h2⟩, -⟩ := hO.2.2.2.2.2.2.2.2.2.1 z ⟨hzY, hzc⟩
  have h3 : C' = C := by
    by_contra hne
    obtain ⟨y, hy, hy'⟩ := _root_.mem_closure_iff.1 h1 _ hUo hz
    exact disjoint_left.1 (hO.2.2.2.2.1 _ hC' _ hC hne) hy' hy
  subst h3
  obtain ⟨t, ht, rfl⟩ := hzY
  have h4 := h2 ⟨ht, rfl⟩
  have h5 : X.firstTime {C'.enter} ≤ X.firstTime {C'.leave} := hcov.2.2.1.le
  show _ ∈ (X.between _ _).trace
  unfold Curve.between
  rw [N15_1.trace_part X (N4_1.firstTime_mem _ _).1 h5 (N4_1.firstTime_mem _ _).2]
  exact mem_image_of_mem _ h4

/-- **A valid cell draws the piece if the event of its class occurs** (`8 ≤ K`). -/
theorem cell_draw' {I : Type} {Z : BankPair} {X : HField → Curve} {B : Chamber} {e : RoundCell} {μ : Measure HField} {L : I × BankPair → Measure HField}
    {F : HField → I × BankPair} {X0 : HField → Curve} (hK : 0 < K) (hu : u ∈ H) (hd : Dsc u Z (X g)) (hF : (F g).2 = Z) (hL : L (F g) = μ)
    (hX : X0 g = (X g).map (toOut u)) (hB : B ∈ Z.disks) (hv : e.valid K w u Z B) (hl : HasLawOn μ (e.field K u) ((e.b.innerWord K).field K))
    (hg : g ∈ Evt K u L F X0 (N64_6Fin.lab (B.image (toOut u)), N64_6Fin.lab B, cls e)) (hfull : (B.piece (X g)).trace = closure B.U) : N47_2Fin.drawn e K u B (X g) g := by
  obtain ⟨f1, f2, f3⟩ := hd.cell hu hB hv
  have hC' : B.image (toOut u) ∈ (outB u Z).disks := by rw [hd.disks hu]; exact mem_image_of_mem _ hB
  obtain ⟨c, h1, h2, h3, h4, h5⟩ := code_ex_gen (d := outC u e) (hd.simple hu) (hd.run_one hu) (hd.off_rim hu hB) (hd.half hu hC') hC' f1 f2 f3 (e.b.innerWord K)
  have hc : Cls K u (outB u Z) (N64_6Fin.lab (B.image (toOut u))) (N64_6Fin.lab B) (cls e) c :=
    ⟨h1, h2, by rw [h5]; exact inner_norm hK _ hv.2.2.2.1, by rw [h4 _ I_mem]; exact cls_mem e⟩
  obtain ⟨k1, k2, k3⟩ := code_cell hu hd hB hv hc
  obtain ⟨p1, p2⟩ := hg c (by rw [hF]; exact hc) (by rw [hL, show Afl K c = e.field K u from funext k3, h5, hl.2])
  rw [h5, k3 g] at p2
  rw [h5, k3 g, mapOn_eq p2, k1, hX] at p1
  refine ⟨(draw_iff hu hd hB hv.1.1.1.1.2 p2).2 (p1.trans ?_), fun _ => hfull⟩
  exact N60_4Fin.map_congr fun x hx => k2 (N17_2Raw.mapsTo_exchange (p2 hx))

/-- The facts of 64.6 on one comparison. -/
theorem cmp_ae' (hM : MeetStep) (h35 : Open35_3) (h42 : Open42_2) (hK : 8 ≤ K) (hw : w.branching K) (hu : u ∈ H) (hd : d.valid K w) :
    ∀ᵐ g ∂w.field K, d.available K w g → Cmp K w u d g ∧ Rnd K u (d.banks K w u g) (cut d K w u g) (d.tip K w u g) := by
  have hK4 : 4 < K := by linarith
  obtain ⟨-, -, -, hT, hq⟩ := N47_2FinTip.branch_facts h35 hK4 hw hd.1 hd.2.1
  filter_upwards [cnd_ae hM h42 hK hw hu hd, N47_2Fin.slitStep K w d hK4 hw hd, N47_2FinTip.branch_sv h35 hK4 hw hd.1 hd.2.1] with g a1 a2 a3 ha
  refine ⟨⟨(a1 ha).comp, a2 ha, ?_⟩, (a1 ha).rnd⟩
  rw [hq g, (N7_3Fin.map_facts a3.1 (hT.cont.continuousOn (s := closure half))).2.2]
  exact (image_mono a3.1).trans (image_subset_iff.2 hT.maps')

/-- **The cells of a comparison, for almost every field** (`8 ≤ K`). -/
theorem cells_ae (hM : MeetStep) (h35 : Open35_3) (h42 : Open42_2) (hK : 8 ≤ K) (hw : w.branching K) (hu : u ∈ H) (hd : d.valid K w)
    (hdis : disintegrates d K w u) (hav : NullMeasurableSet {g | d.available K w g} (w.field K)) :
    ∀ᵐ g ∂w.field K, d.available K w g → ∀ B ∈ (d.banks K w u g).disks,
      ∃ R : RoundCell, R.valid K w u (d.banks K w u g) B ∧ N47_2Fin.drawn R K u B (cut d K w u g) g := by
  have hK0 : 0 < K := by linarith
  have hSB : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have hprob : IsProbabilityMeasure (w.field K) := N7_1F.isProb_word K w
  have hne : Nonempty HField := ⟨0⟩
  set P := (w.field K).restrict {g | d.available K w g} with hP
  obtain ⟨κ, hG, hκ⟩ := hdis
  obtain ⟨L, hL, hKL, -⟩ := N1_1.map_pair_eq_compProd hG
  have hcmp' : ∀ᵐ g ∂P, Cmp K w u d g ∧ Rnd K u (d.banks K w u g) (cut d K w u g) (d.tip K w u g) :=
    (ae_restrict_iff'₀ hav).2 (cmp_ae' hM h35 h42 hK hw hu hd)
  have hcmp : ∀ᵐ g ∂P, Cmp K w u d g := hcmp'.mono fun g h => h.1
  -- the measurable versions
  have hB : AEMeasurable (fun g => (outB u (d.banks K w u g) .left).start) P :=
    (N1_1.measurable_start.comp (N61_1.measurable_cmap (out_cont hu))).comp_aemeasurable ((measurable_pi_apply Side.left).comp_aemeasurable (measurable_snd.comp_aemeasurable hG.1))
  have hT : AEMeasurable (N47_2Fin.targetBranch K w d.e) P := (meas_tb hK0 hw.1.1 hd.1).mono_measure Measure.restrict_le_self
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
        ∀ᵐ g ∂κ x, g ∈ Evt K u L F0 X0 (N64_6Fin.lab (B.image (toOut u)), N64_6Fin.lab B, cls (e B)) := by
    filter_upwards [hκ, hKL, f1, f2, f3, f4] with x ⟨e, he1, he2, _⟩ a1 b1 b2 b3 b4
    refine ⟨e, fun B hB => ⟨(he1 B hB).1, field_law hK0 _ (he1 B hB).2, ?_⟩⟩
    refine evt_law hK0 hu (X := cut d K w u) ?_ (b1.mono fun g h => ⟨h.1, h.2.trans a1⟩) (b3.mono fun g h => h.symm) hB (he1 B hB).1 (he1 B hB).2
      (he2.mono fun g h => h B hB)
    filter_upwards [b1, b2, b4] with g c1 c2 c3
    have h1 := c2.dsc hu hd
    rwa [show d.banks K w u g = x.2 from (congrArg Prod.snd c3).trans c1.1] at h1
  have hev := fam_fib hG (T := Evt K u L F0 X0) fun q => um_evt hu hF0 hX0 L q P inferInstance
  have hfin : ∀ᵐ g ∂P, ∀ B ∈ (d.banks K w u g).disks,
      ∃ R : RoundCell, R.valid K w u (d.banks K w u g) B ∧ N47_2Fin.drawn R K u B (cut d K w u g) g := by
    filter_upwards [hev, ae_of_ae_map hG.1 (hlaw.and hKL), hcmp', hX.ae_eq_mk, hG.1.ae_eq_mk] with g a1 ⟨⟨e, he⟩, a2⟩ a3 a4 a5 B hB
    obtain ⟨h1, h2, h3⟩ := he B hB
    exact ⟨e B, h1, cell_draw' hK0 hu (F := F0) (X0 := X0) (a3.1.dsc hu hd) (congrArg Prod.snd a5.symm) ((congrArg L a5.symm).trans a2) a4.symm hB h1 h2
      (a1 _ h3) (piece_full a3.2 hK hB)⟩
  exact (ae_restrict_iff'₀ hav).1 hfin

end IGBlueprint.Lib.N47_4Fin
