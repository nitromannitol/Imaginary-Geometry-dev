import IGBlueprint.Lib.N72_2FinDefs
import IGBlueprint.Lib.N47_2FinWal
import IGBlueprint.Lib.N47_2FinPie

/-!
# Node 72.2, `ChordStep`: the slit and the walks of a stopped word, for legal words at the target `∞`

The steps of node 47.2 (`N47_2FinSliPer`, `Sli`, `Wal`, `Fil`) with `Leg d w` (the word is legal, the target of the candidate is `∞`) in the
place of `Word.branching`. The arguments are those of 47.2: `branching` is used there only for the legality of the word of the branch,
and in 42.2 (here `Open42_2L`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_2Fin.Ch

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N47_2Fin IGBlueprint.Lib.N42_1Fin

attribute [-instance] curveTopology

/-- The word is legal and the target of the candidate is `∞`. -/
def Leg (d : Candidate) (w : Word) : Prop := w.legal ∧ d.e = pole

/-- `Open42_2L` in the form of the text of 42.2. -/
theorem use42 (h : Open42_2L) (K : ℝ) (w : Word) (U : Region) (a y e : Sph) (f : SphereMap) (x : ℝ) (u : BoundaryPlan) (hK : 4 < K)
    (hw : w.legal) (hf : StripChart f U a y) (_ : e ∈ frontier half) (_ : e ≠ pt 0) (he : e = pole) (hu : u.strict) :
    N47_2Fin.tipComparison K w e x u f := by
  subst he; exact h K w U a y f x u hK hw hf hu

/-! ### The steps -/

/-- **The slit of an available word** (from 42.1). -/
def SlitStep : Prop := ∀ (K : ℝ) (w : Word) (d : Candidate), 4 < K → Leg d w → d.valid K w →
  ∀ᵐ g ∂w.field K, d.available K w g → Slit (d.slit K w g) (d.walks K w g)

/-- **The chord in the slit runs between the two walks** (from 15.1). -/
def WalkStep : Prop := Open42_2L → ∀ (K : ℝ) (w : Word) (d : Candidate), 4 < K → Leg d w → d.valid K w →
  ∀ᵐ g ∂w.field K, d.available K w g → let Z := d.walks K w g
    let T := tipChord (d.slit K w g) K
    T.start = pt 0 ∧ T.finish = pole ∧ frontierOrder (Z .left) (Z .right) (T.map exchange)

/-- **The chord in the slit fills its disks for `8 ≤ K`** (from 19.2). -/
def FillStep : Prop := Open42_2L → ∀ (K : ℝ) (w : Word) (d : Candidate), 8 ≤ K → Leg d w → d.valid K w →
  ∀ᵐ g ∂w.field K, d.available K w g → let Z := d.walks K w g
    ∀ C : Chamber, C.gap (Z .left) (Z .right) → closure C.U ⊆ ((tipChord (d.slit K w g) K).map exchange).trace

/-- **The interior pieces of the two walks are pieces of the rays of the original field** (from 43.1). -/
def PieceStep : Prop := ∀ (K : ℝ) (w : Word) (u : ℂ) (z : ℕ → ℂ) (d : Candidate), 4 < K → Leg d w → u ∈ H →
  denseList hWin z → d.valid K w → ∀ᵐ g ∂w.field K, d.available K w g →
    ∀ s : Side, ∀ p ∈ Ioo (0 : ℝ) 1, ∀ q ∈ Ioo p 1, ((d.banks K w u g s).part p q).trace ⊆ disc →
      ∃ i n, ∃ r ∈ Ico (0 : ℝ) 1, ∃ t ∈ Ioc r 1,
        ((Ray.geometry hWin (z i) (halfRay (dual K) s.θ (w.outerSteps K) (z i) (centeredOut (dual K) g)) n).map
          (roundOut u)).part r t = (d.banks K w u g s).part p q

/-- **The law of the pieces in the disks, given the slit and the two walks** (the first paper, Theorem 1.4). -/
def LawStep : Prop := Open42_2L → ∀ (K : ℝ) (w : Word) (u : ℂ) (d : Candidate), 4 < K → Leg d w → u ∈ H →
  d.valid K w → disintegrates d K w u

/-! ### The slit -/

variable {K : ℝ} {w : Word} {d : Candidate} {u : BoundaryPlan}

theorem word_legal (hw : Leg d w) : (if d.e = pole then w else w.retarget K (value d.e).re).legal := by
  rw [ite_eq_left hw.2]; exact hw.1

theorem profile_permits (hK : 4 < K) (hw : Leg d w) (hd : d.valid K w)
    {u : BoundaryPlan} (hu : ∀ i ∈ u, |i.θ| ≤ π / 2) : ((d.profile K w).moved d.x).permits (dual K) u :=
  outer_permits hK (word_legal hw) hd.2.2.2 hu

/-- The outward state at the tip, for the longer plan. -/
theorem slit_state (hK : 4 < K) (hw : Leg d w) (hd : d.valid K w) :
    ∀ᵐ h ∂((d.profile K w).moved d.x).law, St (dual K) ((d.profile K w).moved d.x) (d.plan ++ tipPlan)
      (Outward.result (dual K) ((d.profile K w).moved d.x) d.plan h) := by
  filter_upwards [ae_path (dual_flowing hK) (moved_valid (profile_valid d K w) _) (long_valid hd)
    (profile_permits hK hw hd (long_angles hd))] with h hh
  obtain ⟨n, hn⟩ := result_append (k := dual K) (b := (d.profile K w).moved d.x) (u := d.plan) (v := tipPlan) h
  rw [← hn]
  exact hh.st n

/-- The invariant of node 42.1 at the end of the program. -/
theorem slit_inv (hK : 4 < K) (hw : Leg d w) (hd : d.valid K w) :
    ∃ (C : Type) (_ : MeasurableSpace C) (_ : StandardBorelSpace C) (e : HField → C) (Φ : C → Skel) (γ : WordLog → C) (n : ℕ),
      Inv ((d.profile K w).moved d.x).law (dual K) ((d.profile K w).moved d.x) d.plan
        (Outward.result (dual K) ((d.profile K w).moved d.x) d.plan) n e Φ γ := by
  have hk := dual_flowing hK
  have hb := moved_valid (profile_valid d K w) d.x
  have hu := hd.2.2.1.1
  have ha := profile_permits hK hw hd (plan_angles hd)
  obtain ⟨C, m1, m2, e, Φ, γ, h⟩ := inv_all hk hb hu ha (bound ((d.profile K w).moved d.x) d.plan)
  exact ⟨C, m1, m2, e, Φ, γ, _, h.congr ((ae_path hk hb hu ha).mono fun h e => (result_eq hk hu.2.2 e).symm)⟩

/-- Statements about the field of the slit, back in the field of the word. -/
theorem slit_ae (hK : 4 < K) (hw : Leg d w) (hd : d.valid K w) {p : HField → Prop}
    (h : ∀ᵐ h ∂((d.profile K w).moved d.x).law, p h) : ∀ᵐ g ∂w.field K, p (slitField d K g) := by
  obtain ⟨h1, h2⟩ := slit_law (K := K) (by linarith) hw.1.1 d hd.1 hd.2.1
  rw [← h2] at h
  exact ae_of_ae_map h1.aemeasurable h

theorem slit_permits (hK : 4 < K) (hw : Leg d w) (hd : d.valid K w) :
    ∀ᵐ h ∂((d.profile K w).moved d.x).law, let c := Outward.result (dual K) ((d.profile K w).moved d.x) d.plan h
      c.state.done = false → (c.stepMean (dual K)).permits (dual K) tipPlan := by
  filter_upwards [slit_state hK hw hd] with h hs c hl i hi
  exact tip_permits (dual_flowing hK).1 (hs.live hl).1 (profile_permits hK hw hd (long_angles hd)) i
    (List.mem_append_right _ hi)

/-- **Transfer to the tip** of a property of the fields of fixed step data. -/
theorem slit_transfer (hK : 4 < K) (hw : Leg d w) (hd : d.valid K w) {q : Steps → HField → Prop}
    (hq : ∀ b', b'.valid → b'.permits (dual K) tipPlan → ∀ᵐ g ∂b'.law, q b' g)
    (hN : NullMeasurableSet {h | (Outward.result (dual K) ((d.profile K w).moved d.x) d.plan h).state.done = false →
      q ((Outward.result (dual K) ((d.profile K w).moved d.x) d.plan h).stepMean (dual K))
        (Outward.result (dual K) ((d.profile K w).moved d.x) d.plan h).state.h} ((d.profile K w).moved d.x).law) :
    ∀ᵐ g ∂w.field K, d.available K w g → q ((d.slit K w g).stepMean (dual K)) (d.slit K w g).state.h := by
  have hk := dual_flowing hK
  have hb := moved_valid (profile_valid d K w) d.x
  have := prob_law hk hb
  obtain ⟨C, m1, m2, e, Φ, γ, n, hI⟩ := slit_inv hK hw hd
  have h1 := inv_transfer hk.1 hI (slit_permits hK hw hd) (fun b' hb' hp => hq b' hb' hp) hN
  filter_upwards [slit_ae hK hw hd h1, slit_ae hK hw hd (slit_state hK hw hd)] with g a1 a2 ha
  exact a1 (live_of_available (K := K) (w := w) a2 ha)

/-- The runs of the two walks at the tip are good. -/
theorem slit_path (hK : 4 < K) (hw : Leg d w) (hd : d.valid K w) (s : Side) :
    ∀ᵐ h ∂((d.profile K w).moved d.x).law, let c := Outward.result (dual K) ((d.profile K w).moved d.x) d.plan h
      c.state.done = false → N42_1Fin.Path (dual K) (c.stepMean (dual K)) [foreverTurn s.θ s] c.state.h := by
  have hk := dual_flowing hK
  have := prob_law hk (moved_valid (profile_valid d K w) d.x)
  obtain ⟨C, m1, m2, e, Φ, γ, n, hI⟩ := slit_inv hK hw hd
  exact inv_path hk (side_valid s) hI ((slit_permits hK hw hd).mono fun h a hl => permits_mono (a hl) (side_sub s))

/-- **SlitStep** of node 47.2. -/
theorem slitStep : SlitStep := by
  intro K w d hK hw hd
  have hk := dual_flowing hK
  filter_upwards [slit_ae hK hw hd (slit_state hK hw hd), slit_ae hK hw hd (slit_path hK hw hd .left),
    slit_ae hK hw hd (slit_path hK hw hd .right)] with g h1 h2 h3 ha
  have hl := live_of_available (K := K) (w := w) h1 ha
  obtain ⟨hF, hH⟩ := h1.live hl
  refine ⟨hF.geo, hH, ha.1, fun s x hx hm => ?_⟩
  have hP : N42_1Fin.Path (dual K) ((d.slit K w g).stepMean (dual K)) [foreverTurn s.θ s] (d.slit K w g).state.h := by
    cases s
    · exact h2 hl
    · exact h3 hl
  exact (run_off hk (fit_mono hF fun i hi => List.mem_append_right _ (side_sub s i hi)) hP _).1 x hx hm

/-! ### The walks -/

/-- **WalkStep.** -/
theorem walkStep : WalkStep := by
  intro _ K w d hK hw hd
  have hk := dual_flowing hK
  have hb := moved_valid (profile_valid d K w) d.x
  have := prob_law hk hb
  obtain ⟨C, m1, m2, e, Φ, γ, n, hI⟩ := slit_inv hK hw hd
  have hG := slit_permits hK hw hd
  have hside : ∀ s : Side, ∀ᵐ h ∂((d.profile K w).moved d.x).law,
      (Outward.result (dual K) ((d.profile K w).moved d.x) d.plan h).state.done = false →
        ((Outward.result (dual K) ((d.profile K w).moved d.x) d.plan h).stepMean (dual K)).permits (dual K) [foreverTurn s.θ s] :=
    fun s => hG.mono fun h h1 h2 => permits_mono (h1 h2) (side_sub s)
  have hT := (aem_walk hk (side_valid .left) hI (hside .left)).prodMk
    ((aem_walk hk (side_valid .right) hI (hside .right)).prodMk (aem_chord hK hI))
  have hN := Wal.um_tri.pre hT
  have hE := inv_live hI
  have key : ∀ᵐ g ∂w.field K, d.available K w g → TriAt K ((d.slit K w g).stepMean (dual K)) (d.slit K w g).state.h := by
    refine slit_transfer hK hw hd (q := TriAt K) (fun b' hb' ha' => Wal.tri_fixed hK hb' ha') ?_
    obtain ⟨t, -, ht, hte⟩ := hN.exists_measurable_superset_ae_eq
    have h2 := (ae_restrict_iff'₀ hE).1 hte.mem_iff
    refine (hE.compl.union ht.nullMeasurableSet).congr ?_
    filter_upwards [h2] with ω e1
    refine propext ?_
    show (ω ∈ {ω | (Outward.result (dual K) ((d.profile K w).moved d.x) d.plan ω).state.done = false}ᶜ ∨ ω ∈ t) ↔
      ((Outward.result (dual K) ((d.profile K w).moved d.x) d.plan ω).state.done = false → _)
    by_cases h3 : (Outward.result (dual K) ((d.profile K w).moved d.x) d.plan ω).state.done = false
    · exact ⟨fun e2 _ => (e1 h3).1 (e2.resolve_left fun e3 => e3 h3), fun e2 => Or.inr ((e1 h3).2 (e2 h3))⟩
    · exact ⟨fun _ e2 => absurd e2 h3, fun _ => Or.inl h3⟩
  filter_upwards [key] with g h1 ha
  have h2 : Wal.Tri (d.walks K w g .left) (d.walks K w g .right) (tipChord (d.slit K w g) K) := h1 ha
  obtain ⟨a, h3, h4⟩ := h2.nice
  have h5 := h3.halfChord
  rw [h4] at h5
  exact ⟨h5.1, h5.2.1, h2.order⟩

/-- **The holes of the chord from the tip are open to the real line.** -/
theorem tip_unholed (h42 : Open42_2L) (hK : 8 ≤ K) (hw : Leg d w) (hd : d.valid K w) :
    ∀ᵐ g ∂w.field K, d.available K w g → Fil.Unholed ((tipChord (d.slit K w g) K).map exchange) := by
  have hK0 : 0 < K := by linarith
  have hP : IsProbabilityMeasure (w.field K) := N7_1F.isProb_word K w
  have hu : Complex.I ∈ H := by show (0 : ℝ) < Complex.I.im; simp
  obtain ⟨-, h1, h2⟩ := use42 h42 K w disc _ _ d.e (roundIn Complex.I) d.x d.plan (by linarith) hw.1 (strip_roundIn hu) hd.1 hd.2.1
    hw.2 hd.2.2.1 hd.2.2.2
  refine ae_imp_of_ae_restrict ?_
  have hS : MeasurableSet {c : Curve | Fil.Unholed (c.map exchange)} :=
    (N61_1.measurable_cmap N17_2Rev.continuous_exchange) Fil.measurable_unholed
  refine N8_1Fin.ae_of_given h2 (E := {z | Fil.Unholed (z.2.1.map exchange)}) (hS.preimage (measurable_fst.comp measurable_snd)) ?_
  filter_upwards [h1] with g h3
  have h4 := Fil.chord_unholed hK h3.1
  rw [← N15_6.paired_fst hK0 h3.1.1] at h4
  exact ae_of_ae_map measurable_fst.aemeasurable h4

/-- **FillStep from WalkStep.** -/
theorem fillStep_of_walk (hW : WalkStep) : FillStep := by
  intro h42 K w d hK hw hd
  filter_upwards [tip_unholed h42 hK hw hd, hW h42 K w d (by linarith) hw hd] with g h1 h2 ha
  obtain ⟨-, -, h3⟩ := h2 ha
  intro Z C hC
  obtain ⟨V, hV, hU⟩ := hC.2.1
  have hVo : IsOpen V := InteractingSLE.Theorem14.GW4Reg.isOpen_of_mem_betweenComponents
    (N9_8.isClosed_finiteTrace _) (N9_8.isClosed_finiteTrace _) hV
  have hVH : V ⊆ H := by
    obtain ⟨z, -, -, -, rfl⟩ := hV
    exact (connectedComponentIn_subset _ _).trans sdiff_subset
  refine Fil.fill_of_unholed (h1 ha) h3.2.2.2.2.2.2.2.2.1.1 h3.2.2.2.2.2.2.2.2.2.1.1 hC (hU ▸ image_mono hVH) ?_
  rw [hU]
  exact OnePoint.isOpenEmbedding_coe.isOpenMap _ hVo

/-- **FillStep.** -/
theorem fillStep : FillStep := fillStep_of_walk walkStep

end IGBlueprint.Lib.N72_2Fin.Ch
