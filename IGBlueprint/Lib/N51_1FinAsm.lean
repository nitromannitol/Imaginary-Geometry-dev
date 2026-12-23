import IGBlueprint.Lib.N51_1FinDefs
import IGBlueprint.Lib.N49_2FinAsm
import IGBlueprint.Lib.N49_3Fin
import IGBlueprint.Lib.N32_3FinBase

/-!
# Node 51.1: the assembly

`statement_of`: 51.1 from the steps of `N51_1FinDefs`. The fact on the common past of two targets comes from 49.3.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N51_1Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N30_4Fin (Recovers.trans Recovers.pair)
open IGBlueprint.Lib.N32_3Fin (recovers_std)
open IGBlueprint.Lib.N49_2Fin (exists_inHalf)
open IGBlueprint.Lib.N22_1Fin (StdAe)

instance sbHField : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin

/-- The law of the disk field, from 35.3. -/
theorem diskLaw (h35 : Open35_3) : N49_3Fin.DiskLaw := fun K w hK hw u hu ha => by
  have h := ((h35 K w hK hw half (pt 0) pole id N17_2Close.stripChart_id).2.1 u hu).1.2.2.2.2.1
  have h1 := ((N35_2Fin.diskK_spec K 0 (w.diskConstant K u) (by linarith)).2 _ ha.1.1).1.2
  refine ⟨measurable_snd.comp_aemeasurable h.1, ?_⟩
  rw [← h1, ← h.2, AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable h.1]
  rfl

variable {K : ℝ} {w : Word} {e : BoundaryList}

theorem mem_dense {z : ℕ → ℂ} (hz : denseList hWin z) (i : ℕ) : z i ∈ H := hz.1 (mem_range_self i)

/-- The branches stay in the closed half-plane. -/
theorem trace_sub (h35 : Open35_3) (hK : narrow K) (hw : w.branching K) (he : e.good) :
    ∀ᵐ g ∂w.field K, ∀ i, (boundaryTree K w e g i).trace ⊆ closure half :=
  ae_all_iff.2 fun i => (N49_3Fin.startStep (diskLaw h35) K w hK hw (e i) (frontier_subset_closure (he.1 (mem_range_self i)))).mono
    fun _ h => h.2

/-- Two targets with the same cut have the same cell. -/
theorem cell_of_past (h35 : Open35_3) (hK : narrow K) (hw : w.branching K) {u v : ℂ} (hu : u ∈ H) (hv : v ∈ H) :
    ∀ᵐ g ∂w.field K, Fusion.past (fusedAt K w g u) = Fusion.past (fusedAt K w g v) → Fusion.cell (fusedAt K w g u) = Fusion.cell (fusedAt K w g v) :=
  ((N49_3Fin.n49_3 K w hK hw).2 u hu v hv).mono fun _ h => h.2.2

theorem stdAe_word : StdAe (w.field K) :=
  ⟨HField, inferInstance, inferInstance, id, id, measurable_id, measurable_id, ae_of_all _ fun _ => rfl⟩

instance prob_root (K : ℝ) (s : Side) : IsProbabilityMeasure (s.rootLaw K) := by
  exact (N25_2.gff_gffLaw N7_1F.hWin_adm (m := fun _ => s.rootHeight K) ((locallyIntegrable_const _).locallyIntegrableOn _)).1

/-- What the steps give for one target. -/
theorem decodes_ae (h35 : Open35_3) (sT : TreeStep) (sM : MarkStep) (hK : narrow K) (hw : w.branching K) (he : e.good) {q : ℂ} (hq : q ∈ H) :
    ∀ᵐ g ∂w.field K, decodes (boundaryTree K w e g) (fusedAt K w g q) := by
  filter_upwards [sT h35 K w e hK hw he q hq, sM h35 K w hK hw q hq] with g h1 h2
  exact ⟨h2, h1.2.1, h1.2.2.1, h1.2.2.2⟩

theorem face_sub (T : BoundaryTree) (z : ℂ) : T.face z ⊆ T.skeletonᶜ := fun _ h => connectedComponentIn_subset _ _ h.1

theorem tree_meas (h35 : Open35_3) (sB : TreeMeas) (hK : narrow K) (hw : w.branching K) (he : e.good) :
    AEMeasurable (boundaryTree K w e) (w.field K) :=
  aemeasurable_pi_iff.2 fun i => sB h35 K w hK hw (e i) (he.1 (mem_range_self i))

/-- The boundary branches read the cut to `q`. -/
theorem past_read (h35 : Open35_3) (sP : PastStep) (sC : CodeStep) (sB : TreeMeas) (hK : narrow K) (hw : w.branching K) (he : e.good)
    {q : ℂ} (hq : q ∈ H) : Recovers (w.field K) (boundaryTree K w e) (fun g => Fusion.past (fusedAt K w g q)) := by
  have hP := N7_1F.isProb_word K w
  obtain ⟨D, hD, h⟩ := sP h35 K w e hK hw he q hq
  exact recovers_std stdAe_word (tree_meas h35 sB hK hw he) (sC h35 K w hK hw q hq).1 hD h

/-- The skeleton stays in the closed half-plane. -/
theorem skel_sub {T : BoundaryTree} (h : ∀ i, (T i).trace ⊆ closure half) : T.skeleton ⊆ closure half :=
  closure_minimal (union_subset frontier_subset_closure (iUnion_subset h)) isClosed_closure

theorem skel_ae (h35 : Open35_3) (sT : TreeStep) (sS : SkelStep) (hK : narrow K) (hw : w.branching K) (he : e.good) {e' : BoundaryList}
    (he' : e'.good) : ∀ᵐ g ∂w.field K, (boundaryTree K w e g).skeleton = (boundaryTree K w e' g).skeleton := by
  obtain ⟨z, hz⟩ := exists_inHalf
  filter_upwards [trace_sub h35 hK hw he, trace_sub h35 hK hw he', ae_all_iff.2 fun i => sT h35 K w e hK hw he (z i) (mem_dense hz.1 i),
    ae_all_iff.2 fun i => sT h35 K w e' hK hw he' (z i) (mem_dense hz.1 i)] with g h1 h2 h3 h4
  refine sS _ _ z hz.1 h1 h2 fun i => ⟨?_, ?_, (h3 i).2.1.symm.trans (h4 i).2.1⟩
  · exact face_sub _ _ ((h3 i).2.1 ▸ (h3 i).1)
  · exact face_sub _ _ ((h4 i).2.1 ▸ (h4 i).1)

theorem area_ae (h35 : Open35_3) (sT : TreeStep) (sA : AreaStep) (sB : TreeMeas) (hK : narrow K) (hw : w.branching K) (he : e.good) :
    ∀ᵐ g ∂w.field K, volume (H ∩ pt ⁻¹' (boundaryTree K w e g).skeleton) = 0 := by
  have hP := N7_1F.isProb_word K w
  exact sA (w.field K) _ (tree_meas h35 sB hK hw he) fun q hq => (sT h35 K w e hK hw he q hq).mono fun g h =>
    face_sub _ _ (h.2.1 ▸ h.1)

/-- **The conditional product.** -/
theorem product_ae (h35 : Open35_3) (sT : TreeStep) (sM : MarkStep) (sS : SameStep) (sP : PastStep) (sR : BranchStep) (sC : CodeStep)
    (sB : TreeMeas) (sL : LawStep) (sF : FarStep) (sK : KernStep) (hK : narrow K) (hw : w.branching K) (he : e.good) {z : SeedList}
    (hz : inHalf z) : Conditional (w.field K) (boundaryTree K w e) id (fun T => product T K w z) := by
  have hP := N7_1F.isProb_word K w
  have hB := tree_meas h35 sB hK hw he
  have hr := fun i => past_read h35 sP sC sB hK hw he (mem_dense hz.1 i)
  have hside : ∀ i, Recovers (w.field K) (boundaryTree K w e) (fun g => Fusion.side (fusedAt K w g (z i))) := fun i => by
    obtain ⟨h1, f, hf, h2⟩ := Recovers.trans (hr i) (sC h35 K w hK hw (z i) (mem_dense hz.1 i))
    exact ⟨h1, fun T => (f T).2.2.1, (measurable_fst.comp (measurable_snd.comp measurable_snd)).comp hf, h2.mono fun g h => by
      simp only [h]; rfl⟩
  choose _ s hs hse using hside
  choose _ f hf hfe using hr
  have hsame := ae_all_iff.2 fun i => ae_all_iff.2 fun j => sS h35 K w hK hw (z i) (mem_dense hz.1 i) (z j) (mem_dense hz.1 j)
  have hcell := ae_all_iff.2 fun i => ae_all_iff.2 fun j => cell_of_past h35 hK hw (mem_dense hz.1 i) (mem_dense hz.1 j)
  have htree := ae_all_iff.2 fun i => sT h35 K w e hK hw he (z i) (mem_dense hz.1 i)
  -- the same face
  have hface : ∀ᵐ g ∂w.field K, ∀ i j, (boundaryTree K w e g).face (z i) = (boundaryTree K w e g).face (z j) ↔
      pt (z j) ∈ Fusion.cell (fusedAt K w g (z i)) := by
    filter_upwards [hsame, htree] with g h1 h2 i j
    constructor
    · intro h
      rw [(h2 i).2.1, h, ← (h2 j).2.1]
      exact (h2 j).1
    · intro h
      have := (h1 i j h).1
      rwa [(h2 i).2.1, (h2 j).2.1] at this
  have hX : ∀ i, AEMeasurable (fun g => Fusion.unsigned (fusedAt K w g (z i))) (w.field K) := fun i => by
    obtain ⟨Z, _, _, ζ, σ, D, -, hG, -⟩ := sL h35 K w hK hw (z i) (mem_dense hz.1 i)
    exact hG.2.1
  suffices h : Conditional (w.field K) (boundaryTree K w e) id fun T M =>
      (∀ᵐ g ∂M, ∀ i, decodes T (fusedAt K w g (z i)) ∧ Fusion.side (fusedAt K w g (z i)) = s i T) ∧
      (∀ i, HasLawOn M (fun g => Fusion.unsigned (fusedAt K w g (z i))) ((s i T).rootLaw K)) ∧
      ∀ (n : ℕ) (l : Fin n → ℕ), (∀ i j, i ≠ j → ¬ T.face (z (l i)) = T.face (z (l j))) →
        iIndepFun ((fun i g => Fusion.unsigned (fusedAt K w g (z i))) ∘ l) M by
    obtain ⟨κ, h1, h2⟩ := h
    refine ⟨κ, h1, h2.mono fun T h => ⟨fun i => s i T, h.1, h.2.1, fun n l hl => h.2.2 n l fun i j hij h3 => hij (hl h3)⟩⟩
  refine sK (w.field K) (boundaryTree K w e) (fun i g => Fusion.unsigned (fusedAt K w g (z i))) s (fun a => a.rootLaw K)
    (fun T i j => T.face (z i) = T.face (z j)) hB hX hs (fun a => prob_root K a) (fun i j => ?_) (fun i => ?_)
    (fun T g => ∀ i, decodes T (fusedAt K w g (z i)) ∧ Fusion.side (fusedAt K w g (z i)) = s i T) ?_
  · refine ⟨{T | f i T = f j T}, measurableSet_eq_fun (hf i) (hf j), ?_⟩
    filter_upwards [hfe i, hfe j, hface, hsame, hcell, htree] with g a1 a2 a3 a4 a5 a6
    show f i _ = f j _ ↔ _
    rw [a1, a2, a3 i j]
    constructor
    · intro h; rw [a5 i j h]; exact (a6 j).1
    · intro h; exact (a4 i j h).2.1
  · obtain ⟨Z, i1, i2, ζ, σ, D, hσ, hG, hD, h⟩ := sL h35 K w hK hw (z i) (mem_dense hz.1 i)
    have hF := fun j => sF h35 K w hK hw (z i) (mem_dense hz.1 i) (z j) (mem_dense hz.1 j)
    choose E hE hE' using hF
    have hR := fun k => sR h35 K w hK hw (e k) (he.1 (mem_range_self k)) z hz.1
    choose G hG1 hG2 using hR
    refine ⟨Z, i1, i2, ζ, σ, D ∩ {g | (∀ j, g ∈ E j) ∧ (∀ k, g ∈ G k) ∧ (∀ j, pt (z j) ∈ Fusion.cell (fusedAt K w g (z i)) →
      Fusion.sameAccess (fusedAt K w g (z i)) (fusedAt K w g (z j))) ∧ (∀ j, (boundaryTree K w e g).face (z i) = (boundaryTree K w e g).face (z j) ↔
      pt (z j) ∈ Fusion.cell (fusedAt K w g (z i))) ∧ s i (boundaryTree K w e g) = Fusion.side (fusedAt K w g (z i))}, hσ, hG, ?_, ?_⟩
    · filter_upwards [hD, ae_all_iff.2 hE, ae_all_iff.2 hG1, hsame, hface, hse i] with g b1 b2 b3 b4 b5 b6
      exact ⟨b1, b2, b3, b4 i, b5 i, b6⟩
    · rintro g ⟨b1, b2, b3, b4, b5, b6⟩
      refine ⟨(h g b1).1.trans b6.symm, ?_⟩
      rintro g' ⟨c1, c2, c3, c4, c5, c6⟩ hζ
      obtain ⟨d1, d2⟩ := (h g b1).2 g' c1 hζ
      have hc : Fusion.cell (fusedAt K w g (z i)) = Fusion.cell (fusedAt K w g' (z i)) := by
        show (Fusion.past _).atPoint _ = (Fusion.past _).atPoint _
        rw [d1]; rfl
      have hp : ∀ j, Fusion.past (fusedAt K w g (z j)) = Fusion.past (fusedAt K w g' (z j)) := fun j => by
        by_cases hj : pt (z j) ∈ Fusion.cell (fusedAt K w g (z i))
        · exact ((b4 j hj).2.1.symm.trans d1).trans (c4 j (hc ▸ hj)).2.1
        · exact (hE' j g (b2 j) g' (c2 j) d1 d2 hj).1
      exact ⟨funext fun k => hG2 k g (b3 k) g' (c3 k) hp, fun j hj => (hE' j g (b2 j) g' (c2 j) d1 d2 fun h' => hj ((b5 j).2 h')).2⟩
  · filter_upwards [ae_all_iff.2 fun i => decodes_ae h35 sT sM hK hw he (mem_dense hz.1 i), ae_all_iff.2 hse] with g a1 a2 i
    exact ⟨a1 i, (a2 i).symm⟩

/-- **The boundary branches and the rooted fillings determine the field.** -/
theorem field_ae (h35 : Open35_3) (h49 : Stm49_2) (sP : PastStep) (sC : CodeStep) (sB : TreeMeas) (sG : FieldStep) (sR : RootStep)
    (hK : narrow K) (hw : w.branching K) (he : e.good) {z : SeedList} (hz : inHalf z) :
    Recovers (w.field K) (fun g => (boundaryTree K w e g, fun i => Fusion.block (fusedAt K w g (z i)))) id := by
  have hP := N7_1F.isProb_word K w
  have hc := fun i => sC h35 K w hK hw (z i) (mem_dense hz.1 i)
  have hp := fun i => sP h35 K w e hK hw he (z i) (mem_dense hz.1 i)
  have hb := fun i => sR h35 h49 K w hK hw (z i) (mem_dense hz.1 i)
  choose _ f hf hfe using hc
  choose D hD hD' using hp
  choose hm E hE hE' using hb
  obtain ⟨G, hG, hG'⟩ := sG h35 K w hK hw z hz
  refine recovers_std stdAe_word ((tree_meas h35 sB hK hw he).prodMk (aemeasurable_pi_iff.2 hm)) aemeasurable_id
    (D := {g | (∀ i, g ∈ D i) ∧ (∀ i, g ∈ E i) ∧ g ∈ G ∧ ∀ i, f i (Fusion.past (fusedAt K w g (z i))) = Fusion.code (fusedAt K w g (z i))}) ?_ ?_
  · filter_upwards [ae_all_iff.2 hD, ae_all_iff.2 hE, hG, ae_all_iff.2 hfe] with g a1 a2 a3 a4
    exact ⟨a1, a2, a3, a4⟩
  · rintro g ⟨a1, a2, a3, a4⟩ g' ⟨b1, b2, b3, b4⟩ h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    refine hG' g a3 g' b3 fun i => ?_
    have h3 := hD' i g (a1 i) g' (b1 i) h1
    exact ⟨h3, hE' i g (a2 i) g' (b2 i) (by rw [← a4 i, ← b4 i, h3]) (congrFun h2 i)⟩

/-- **The assembly.** -/
theorem statement_of (sT : TreeStep) (sM : MarkStep) (sS : SameStep) (sP : PastStep) (sR : BranchStep) (sC : CodeStep) (sB : TreeMeas)
    (sL : LawStep) (sF : FarStep) (sG : FieldStep) (sV : BlockStep) (sW : RootStep) (sK : KernStep) (sA : AreaStep) (sU : ChartArea)
    (sX : SkelStep) (h35 : Open35_3) (h49 : Stm49_2) : Statement := by
  intro K w e hK hw he
  have harea := area_ae h35 sT sA sB hK hw he
  refine ⟨⟨harea, fun q hq => ⟨?_, decodes_ae h35 sT sM hK hw he hq, fun v hv => ?_⟩, fun z hz => ⟨?_, ?_⟩, fun e' he' => ?_⟩,
    fun U a b f hf => ?_⟩
  · exact Recovers.trans (past_read h35 sP sC sB hK hw he hq) (sC h35 K w hK hw q hq)
  · filter_upwards [sS h35 K w hK hw q hq v hv, sV h35 h49 K w hK hw q hq v hv] with g h1 h2
    intro c h3
    exact ⟨h1 h3, h2 h3⟩
  · exact product_ae h35 sT sM sS sP sR sC sB sL sF sK hK hw he hz
  · exact field_ae h35 h49 sP sC sB sG sW hK hw he hz
  · exact skel_ae h35 sT sX hK hw he he'
  · filter_upwards [harea, trace_sub h35 hK hw he] with g h1 h2
    exact sU _ U a b f (skel_sub h2) hf h1

end IGBlueprint.Lib.N51_1Fin
