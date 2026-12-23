import IGBlueprint.Lib.N72_2FinChD
import IGBlueprint.Lib.N64_6FinCel
import IGBlueprint.Lib.N47_4FinCel

/-!
# Node 72.2, `ChordStep`: the cells of a stopped word, for almost every field

`word_facts`: the comparison of a stopped word. `cand_cells`: for almost every field each disk of the band has a valid cell which draws the piece of
the path. The passage from the conditional laws to the field itself is the one of node 64.6 (`N64_6FinCel`), here for legal words at the target `∞` and
for all `K > 4`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real ENNReal

namespace IGBlueprint.Lib.N72_2Fin.Ch

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N47_2Fin IGBlueprint.Lib.N47_2FinLaw IGBlueprint.Lib.N64_6Fin
open IGBlueprint.Lib.N42_1Fin (prob_law)
open IGBlueprint.Lib.N27_5FinLR (mapOn mapOn_eq)

variable {K : ℝ} {u : ℂ} {w : Word} {d : Candidate}

/-- The slit read in the disc. -/
theorem word_facts (h42 : Open42_2L)
    (hK : 4 < K) (hw : Leg d w) (hu : u ∈ H) (hd : d.valid K w) :
    ∀ᵐ g ∂w.field K, d.available K w g → comparison d K w u g ∧ (cut d K w u g).start = pt (cis (2*u.arg)) := by
  have h1 := ae_imp_of_ae_restrict (use42 h42 K w disc _ _ d.e (roundIn u) d.x d.plan hK hw.1 (strip_roundIn hu) hd.1 hd.2.1
    hw.2 hd.2.2.1 hd.2.2.2).2.1
  have h4 : ∀ᵐ g ∂w.field K, 8 ≤ K → d.available K w g → ∀ C : Chamber,
      C.gap (d.walks K w g .left) (d.walks K w g .right) → closure C.U ⊆ ((tipChord (d.slit K w g) K).map exchange).trace := by
    by_cases h8 : 8 ≤ K
    · filter_upwards [fillStep h42 K w d h8 hw hd] with g hg _ using hg
    · exact ae_of_all _ fun g h => absurd h h8
  filter_upwards [h1, slitStep K w d hK hw hd, walkStep h42 K w d hK hw hd, h4] with g h1 h2 h3 h4 ha
  have h1 : firstAt (d.slit K w g) K (d.place u) (boundary d K w u g) := h1 ha
  have h2 := h2 ha
  obtain ⟨c1, c2, c3⟩ := h3 ha
  have htip : ((d.slit K w g).state.past.map (d.place u)).finish = d.tip K w u g :=
    (N59_2Fin.map_facts' compact_chalf h2.geo.sub (placeStep d u hu hd.1 hd.2.1).1).2.1
  have hcut : cut d K w u g = (tipChord (d.slit K w g) K).map (d.place u ∘ (d.slit K w g).state.chart ∘ exchange) := by
    rw [← h1.2.2.2.1, htip]; rfl
  have h5 := bandStep K u d (d.slit K w g) (d.walks K w g) (tipChord (d.slit K w g) K) hu hd.1 hd.2.1 h2
    ⟨c1, c2, c3, fun h8 => h4 h8 ha⟩
  rw [← hcut] at h5
  exact ⟨⟨h1, c3, h5.2⟩, h5.1⟩

/-- The event that the comparison is available. -/
theorem avail_meas (hK : 4 < K) (hw : Leg d w) (hd : d.valid K w) : NullMeasurableSet {g | d.available K w g} (w.field K) := by
  have hSB : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have hP0 : IsProbabilityMeasure (law0 d K w) := prob_law (N47_2Fin.dual_flowing hK) (N47_2Fin.moved_valid (N47_2Fin.profile_valid d K w) d.x)
  obtain ⟨C, m1, m2, m3, e, Φ, γ, y, W, p, hD⟩ := tip_data (w := w) hK hw hd
  obtain ⟨hs, hsm⟩ := N47_2Fin.slit_law (K := K) (by linarith) hw.1.1 d hd.1 hd.2.1
  have hsm' : (w.field K).map (N47_2Fin.slitField d K) = law0 d K w := hsm
  exact hD.mt.preimage (f := N47_2Fin.slitField d K) ⟨hs, by rw [hsm']⟩

/-- The branch is the graph of the field. -/
theorem branch_eq {e : Sph} (he : e = pole) (g : HField) : N47_2Fin.targetBranch K w e g = graphPath K w g := by
  subst he
  unfold N47_2Fin.targetBranch
  rw [ite_eq_right (show pole ≠ pt 0 from OnePoint.infty_ne_coe _), ite_eq_left rfl]

theorem branch_meas (hK : 0 < K) (hw : w.legal) {e : Sph} (he : e = pole) : AEMeasurable (N47_2Fin.targetBranch K w e) (w.field K) := by
  rw [show N47_2Fin.targetBranch K w e = graphPath K w from funext (branch_eq he)]
  exact (N47_3Fin.graph_spec hK hw.1).1.aemeasurable

theorem cmp_ae (h42 : Open42_2L) (hK : 4 < K) (hw : Leg d w) (hu : u ∈ H) (hd : d.valid K w) :
    ∀ᵐ g ∂w.field K, d.available K w g → Cmp K w u d g := by
  have hK0 : 0 < K := by linarith
  filter_upwards [word_facts h42 hK hw hu hd, slitStep K w d hK hw hd, N9_4Fin.ae_field hK0 hw.1.1 (N3_2.ae_trace hK0 hw.1.1)] with g a1 a2 a3 ha
  exact ⟨(a1 ha).1, a2 ha, by rw [branch_eq hw.2]; exact a3⟩

/-! ### The cells -/

/-- **For `8 ≤ K` the pieces fill the closed cells.** -/
theorem piece_full {Z : BankPair} {X : Curve} (h : Z.bandLaw K X) (hK : 8 ≤ K) {C : Chamber} (hC : C ∈ Z.disks) : (C.piece X).trace = closure C.U := by
  have hO := h.1
  have hcov := (hO.2.2.2.2.2.1.1 C hC).2
  have hUo : IsOpen C.U := N60_4Fin.disk_open hC
  refine hcov.2.2.2.1.antisymm (closure_minimal (fun z hz => ?_) (N9_8.isClosed_trace _))
  have hzY : z ∈ X.trace := by rw [h.2.2.2 hK]; exact Or.inl (mem_biUnion hC hz)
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

section

variable {Z : BankPair} {X : HField → Curve} {B : Chamber} {e : RoundCell} {μ : Measure HField}
  {I : Type} {L : I × BankPair → Measure HField} {F : HField → I × BankPair} {X0 : HField → Curve}

/-- **The cell draws the piece if the event of its class occurs.** -/
theorem cell_draw' {g : HField} (hK : 0 < K) (hb : Z.bandLaw K (X g)) (hu : u ∈ H) (hd : Dsc u Z (X g)) (hF : (F g).2 = Z) (hL : L (F g) = μ)
    (hX : X0 g = (X g).map (toOut u)) (hB : B ∈ Z.disks) (hv : e.valid K w u Z B) (hl : HasLawOn μ (e.field K u) ((e.b.innerWord K).field K))
    (hg : g ∈ Evt K u L F X0 (lab (B.image (toOut u)), lab B, cls e)) : N47_2Fin.drawn e K u B (X g) g := by
  obtain ⟨f1, f2, f3⟩ := hd.cell hu hB hv
  have hC' : B.image (toOut u) ∈ (outB u Z).disks := by rw [hd.disks hu]; exact mem_image_of_mem _ hB
  obtain ⟨c, h1, h2, h3, h4, h5⟩ := code_ex_gen (d := outC u e) (hd.simple hu) (hd.run_one hu) (hd.off_rim hu hB) (hd.half hu hC') hC' f1 f2 f3 (e.b.innerWord K)
  have hc : Cls K u (outB u Z) (lab (B.image (toOut u))) (lab B) (cls e) c :=
    ⟨h1, h2, by rw [h5]; exact inner_norm hK _ hv.2.2.2.1, by rw [h4 _ I_mem]; exact cls_mem e⟩
  obtain ⟨k1, k2, k3⟩ := code_cell hu hd hB hv hc
  obtain ⟨p1, p2⟩ := hg c (by rw [hF]; exact hc) (by rw [hL, show Afl K c = e.field K u from funext k3, h5, hl.2])
  rw [h5, k3 g] at p2
  rw [h5, k3 g, mapOn_eq p2, k1, hX] at p1
  refine ⟨(draw_iff hu hd hB hv.1.1.1.1.2 p2).2 (p1.trans ?_), fun h => piece_full hb h hB⟩
  exact N60_4Fin.map_congr fun x hx => k2 (N17_2Raw.mapsTo_exchange (p2 hx))

end

/-- **The cells of a comparison, for almost every field.** -/
theorem cand_cells (h42 : Open42_2L) (hK : 4 < K) (hw : Leg d w) (hu : u ∈ H) (hd : d.valid K w) :
    ∀ᵐ g ∂w.field K, d.available K w g → ∀ B ∈ (d.banks K w u g).disks,
      ∃ R : RoundCell, R.valid K w u (d.banks K w u g) B ∧ drawn R K u B (cut d K w u g) g := by
  have hK0 : 0 < K := by linarith [hK]
  have hSB : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have hprob : IsProbabilityMeasure (w.field K) := N15_8Fin.isProb_field K w
  have hne : Nonempty HField := (w.field K).nonempty_of_neZero
  have hav := avail_meas hK hw hd
  set P := (w.field K).restrict {g | d.available K w g} with hP
  obtain ⟨κ, hG, hκ⟩ := lawStep h42 K w u d hK hw hu hd
  obtain ⟨L, hL, hKL, -⟩ := N1_1.map_pair_eq_compProd hG
  have hcmp : ∀ᵐ g ∂P, Cmp K w u d g := (ae_restrict_iff'₀ hav).2 (cmp_ae h42 hK hw hu hd)
  -- the measurable versions
  have hB : AEMeasurable (fun g => (outB u (d.banks K w u g) .left).start) P :=
    (N1_1.measurable_start.comp (N61_1.measurable_cmap (out_cont hu))).comp_aemeasurable ((measurable_pi_apply Side.left).comp_aemeasurable (measurable_snd.comp_aemeasurable hG.1))
  have hT : AEMeasurable (N47_2Fin.targetBranch K w d.e) P := (branch_meas hK0 hw.1 hw.2).mono_measure Measure.restrict_le_self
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
    refine ⟨e B, h1, cell_draw' hK0 a3.comp.2.2.1 hu (F := F0) (X0 := X0) (a3.dsc hu hd) (congrArg Prod.snd a5.symm) ((congrArg L a5.symm).trans a2) a4.symm hB h1 h2
      (a1 _ h3)⟩
  exact (ae_restrict_iff'₀ hav).1 hfin

end IGBlueprint.Lib.N72_2Fin.Ch
