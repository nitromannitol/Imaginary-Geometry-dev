import IGBlueprint.Lib.N51_3FinPrs
import IGBlueprint.Lib.N51_3FinInd
import IGBlueprint.Lib.N57_2FinInD
import IGBlueprint.Lib.N49_2FinTgrTar

/-!
# Node 51.3: the projections

`Sd`: what is used at one field for the seed `z i`. `seedProj`: the insertion projects to the branches of the seeds. `projStep`: to all branches.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N51_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (Whole)
open IGBlueprint.Lib.N1_1 (Lc Lc_part part_zero_one)
open IGBlueprint.Lib.N36_2Fin (Prj Link Setup exists_link projects_iff Past)
open IGBlueprint.Lib.N49_2Fin (branch_clock tipH branchR_end)

local notation "I" => unitInterval

/-- A radial branch stays in the closed half-plane. -/
theorem whole_trace {r : Radial} (h : Whole r) {u : ℂ} (hu : u ∈ H) : (r.path.map (diskToHalf u)).trace ⊆ closure half := by
  obtain ⟨Φ, -, -, Φr, -, Φs, h1⟩ := branch_clock h hu
  rintro _ ⟨ρ, hρ, rfl⟩
  rcases hρ.2.lt_or_eq with h2 | rfl
  · obtain ⟨t, rfl⟩ := Φs ρ ⟨hρ.1, h2⟩
    rw [Φr]
    exact N47_2Fin.dth_mem hu (h.tip_mem t)
  · rw [h1]; exact subset_closure ⟨u, hu, rfl⟩

theorem whole_ae (hI : Inputs) {K : ℝ} {w : Word} (hK : narrow K) (hw : w.branching K) {u : ℂ} (hu : u ∈ H) :
    ∀ᵐ g ∂w.field K, Whole (radialTarget K w u g) :=
  (N49_3Fin.runStep (N51_1Fin.diskLaw hI.1) K w hK hw u hu).mono fun _ h => h.whole

/-- What is used of the rooted filling and of its branch to `i`. -/
structure Rbr (K : ℝ) (s : Side) (h : HField) : Prop where
  prj : (rootFill K s h).projectsTo half (pt Complex.I) (N49_2Fin.rootBranch K s 0 (pt Complex.I) h)
  tr : (N49_2Fin.rootBranch K s 0 (pt Complex.I) h).trace ⊆ closure half

theorem rbr_ae (hI : Inputs) {K : ℝ} (hK : narrow K) (s : Side) : ∀ᵐ h ∂s.rootLaw K, Rbr K s h := by
  obtain ⟨-, -, -, -, -, -, h1, -⟩ := (hI.2.1 K s hK).2.1
  obtain ⟨h2, h3⟩ := h1 0
  have hw := (N49_2Fin.word_ok (s := s) hK).1
  have hb : N49_2Fin.bk 0 Complex.I ∈ H := N49_2Fin.bk_mem I_mem 0
  have h4 := whole_ae hI hK hw hb
  rw [← h2.2] at h4
  filter_upwards [h3 _ (subset_closure I_half), ae_of_ae_map h2.1 h4] with h a1 a2
  refine ⟨a1, ?_⟩
  unfold N49_2Fin.rootBranch
  rw [N49_2Fin.rootBack_pt 0 I_mem, N49_2Fin.branch_int hb, trace_map (N49_2Fin.mov_map 0).cont, ← (N49_2Fin.mov_map 0).clos]
  exact image_mono (whole_trace a2 hb)

/-- What is used at one field for each seed. -/
structure Sd (K : ℝ) (w : Word) (g : HField) (z : SeedList) (i : ℕ) : Prop where
  whole : Whole (radialTarget K w (z i) g)
  root : N57_2Fin.inRoot (fusedAt K w g (z i))
  rbr : Rbr K (Fusion.side (fusedAt K w g (z i))) (Fusion.unsigned (fusedAt K w g (z i)))

theorem sd_ae (hI : Inputs) {K : ℝ} {w : Word} {z : SeedList} (hK : narrow K) (hw : w.twoEnded K) (hz : inHalf z) :
    ∀ᵐ g ∂w.field K, ∀ i, Sd K w g z i := by
  have hb := two_branching hK.1 hw
  refine ae_all_iff.2 fun i => ?_
  have hi := mem_dense hz.1 i
  filter_upwards [whole_ae hI hK hb hi, N57_2Fin.inRootStep hI.1 K w hK hb _ hi, N51_1Fin.cell_law hI.1 N51_1Fin.lawStep hK hb hi (rbr_ae hI hK)]
    with g a1 a2 a3 using ⟨a1, a2, a3⟩

/-- The rest of a curve after a proper beginning. -/
theorem after_eq {c : Curve} (hc : 0 < Lc c) {a : ℝ} (ha : a ∈ I) : c.after (c.part 0 a) = c.part a 1 := by
  have h1 : ∃ d, ∃ t ∈ I, c.part 0 t = c.part 0 a ∧ c.part t 1 = d := ⟨_, a, ha, rfl, rfl⟩
  obtain ⟨t, ht, e, h2⟩ := Classical.epsilon_spec h1
  have h3 := congrArg Lc e
  rw [Lc_part c ht, Lc_part c ha] at h3
  have h4 : t = a := mul_right_cancel₀ hc.ne' h3
  rw [h4] at h2
  exact h2.symm

theorem visits_dn {X : Curve} {z : SeedList} (hz : inHalf z) (h : X.denseVisits z) : I ⊆ closure {t | t ∈ I ∧ X.run t ∈ half} := by
  refine h.2.trans (closure_mono ?_)
  rintro _ ⟨i, rfl⟩
  exact ⟨N44_1Fin.Cod.visit_mem X (z i), by rw [N44_1Fin.Cod.visit_run h i]; exact ⟨z i, mem_dense hz.1 i, rfl⟩⟩

/-- The insertion fills the half-plane. -/
theorem fills {K : ℝ} {w : Word} {g : HField} {e : BoundaryList} {z : SeedList} {X : Curve} (hz : inHalf z) (hL : Lps K w g e z)
    (hT : tourInsertions K w g e z X) (hX : X.denseVisits z) : X.start = pt 0 ∧ X.trace = closure half := by
  obtain ⟨Z, v, T, h1, h2⟩ := flt_of hT
  refine ⟨?_, Subset.antisymm ?_ ?_⟩
  · obtain ⟨y, hy, e'⟩ := h2.sup (s := 0) ⟨le_rfl, zero_le_one⟩ ⟨0, ⟨le_rfl, h2.T01.1.ge⟩, rfl⟩
    rw [le_antisymm hy.2 hy.1] at e'
    exact e'.trans h1.1.1
  · rintro _ ⟨s, hs, rfl⟩
    rcases h2.sub (s := 1) ⟨zero_le_one, le_rfl⟩ _ ⟨s, hs, rfl⟩ with ⟨u, hu, e'⟩ | ⟨i, -, h3⟩
    · rw [← e']
      exact h1.1.2.2 ⟨u, ⟨hu.1, hu.2.trans h2.T01.2.le⟩, rfl⟩
    · exact closure_mono (hL.sub i) h3
  · refine closure_minimal ?_ (N51_1Fin.Tre.closed_trace X)
    rintro _ ⟨x, hx, rfl⟩
    have h3 : range z ⊆ pt ⁻¹' X.trace := by
      rintro _ ⟨i, rfl⟩
      exact ⟨_, N44_1Fin.Cod.visit_mem X (z i), N44_1Fin.Cod.visit_run hX i⟩
    exact closure_minimal h3 ((N51_1Fin.Tre.closed_trace X).preimage OnePoint.continuous_coe) (hz.1.2 hx)

section
variable {K : ℝ} {w : Word} {g : HField} {e : BoundaryList} {z : SeedList} {X : Curve}

/-- The branches, their cuts and a tour. -/
theorem sits (he : e.good) (hC : Cel K w g e z) {Z : Curve} {v : Curve → ℝ} (hT : (boundaryTree K w e g).tours e Z v) :
    ∃ a : ℕ → ℝ, (∀ i, Sit (range e) (fun v => targetBranch K w v g) e Z v (targetBranch K w (pt (z i)) g) (a i) (z i)) ∧
      ∀ i, (targetBranch K w (pt (z i)) g).part 0 (a i) = Fusion.past (fusedAt K w g (z i)) := by
  have h1 : ∀ i, ∃ a ∈ I, (targetBranch K w (pt (z i)) g).part 0 a = Fusion.past (fusedAt K w g (z i)) := fun i => (hC.cut i).pre
  choose a ha hP using h1
  have hR := hC.rd he hT
  refine ⟨a, fun i => ?_, hP⟩
  have hG := hC.grown he hT i
  refine ⟨hR, ha i, ?_, hP i ▸ hC.cut i, fun j => ?_, hP i ▸ hG⟩
  · -- the branch starts at zero
    obtain ⟨j, hj⟩ := hG.2 0 ⟨le_rfl, zero_lt_one⟩
    obtain ⟨t, ht, e'⟩ := hj
    have h2 := congrArg Curve.start e'
    rw [(part_ends _ _ _).1, (part_ends _ _ _).1, ← hP i] at h2
    have h3 := N1_1.part_run (targetBranch K w (pt (z i)) g) (ha i) (s := 0) ⟨le_rfl, zero_le_one⟩
    rw [mul_zero] at h3
    exact (h3.symm.trans h2.symm).trans (hC.tree.start j j.2.1 j.2.2)
  · obtain ⟨m, hm⟩ := j.2.1
    have := hC.split i m
    simp only [hm] at this
    exact this

/-- **The projections to the seeds.** -/
theorem seedProj (he : e.good) (hz : inHalf z) (hC : Cel K w g e z) (hL : Lps K w g e z) (hS : ∀ i, Sd K w g z i)
    (hT : tourInsertions K w g e z X) (hX : X.denseVisits z) (i : ℕ) : X.projectsTo half (pt (z i)) (targetBranch K w (pt (z i)) g) := by
  obtain ⟨-, hXt⟩ := fills hz hL hT hX
  obtain ⟨Z, v, T, h1, h2⟩ := flt_of hT
  obtain ⟨a, hSit, hP⟩ := sits he hC h1
  have hd := (hL.dec i).1
  have hr := hL.rfl' i
  have hs := hS i
  have hi := mem_dense hz.1 i
  obtain ⟨φ, hφ, hφ'⟩ := loop_clock hr hd.2.1 (hL.sub i) hz
  obtain ⟨ψ, hψ⟩ := N36_2Fin.Phy.clock_of hd.2.1.2 hs.rbr.tr
  have h0 : pt Complex.I ≠ (rootFill K (Fusion.side (fusedAt K w g (z i))) (Fusion.unsigned (fusedAt K w g (z i)))).start := by
    rw [hr.chord.1]; exact OnePoint.coe_ne_infty _
  obtain ⟨Q, hQ⟩ := (projects_iff (by rw [hr.tr]; exact subset_closure I_half) h0).1 hs.rbr.prj
  have hcell : ∀ j, Fusion.cell (fusedAt K w g (z j)) = ((targetBranch K w (pt (z j)) g).part 0 (a j)).atPoint (z j) := fun j => by rw [hP j]; rfl
  refine One.projects (Z := Z) (T := T) (C := fun i => Fusion.cell (fusedAt K w g (z i))) (c := fun i => targetBranch K w (pt (z i)) g) (i := i)
    (φ := φ) (ψ := ψ) (Q := Q)
    { flt := h2, sit := hSit, pos := fun j => ?_, cell := hcell, same := fun j k hjk => ?_, whole := hs.whole, rad := N49_2Fin.branch_int hi g,
      tr := hXt, chart := hd.2.1, mid := hd.2.2.2.1, blk := rfl, trF := hr.tr, clk := hφ, strict := hφ', rest := ?_, trβ := hs.rbr.tr, clk' := hψ,
      prj := hQ }
  · show _ = ps _ _ _ _
    rw [hP j]; exact hC.pos he h1 j
  · -- a cell which contains the seed is its cell
    obtain ⟨Z', v', T', b1, b2, b3, b4, b5, -⟩ := hT
    have h3 : Fusion.cell (fusedAt K w g (z j)) = Fusion.cell (fusedAt K w g (z k)) := by
      have g1 := (hL.dec k).2.1
      have g2 := (hL.dec j).2.1
      rw [g1] at hjk ⊢; rw [g2]
      rw [show (fusedAt K w g (z k)).u = z k from rfl, face_eq (mem_dense hz.1 k) (hL.off k)] at hjk ⊢
      rw [show (fusedAt K w g (z j)).u = z j from rfl, face_eq (mem_dense hz.1 j) (hL.off j)]
      exact (connectedComponentIn_eq hjk).symm
    simp only [Function.comp_apply, hC.pos he h1 j, hC.pos he h1 k]
    rw [(hC.same j k).2 h3]
  · have h3 := hs.root.2.2
    have h4 : 0 < Lc (targetBranch K w (pt (z i)) g) := (hSit i).len
    have h5 : N33_1Rep.interiorTarget (fusedAt K w g (z i)).K (fusedAt K w g (z i)).w (fusedAt K w g (z i)).u (fusedAt K w g (z i)).g =
      targetBranch K w (pt (z i)) g := (N49_2Fin.branch_int hi g).symm
    have h6 : (targetBranch K w (pt (z i)) g).after (Fusion.past (fusedAt K w g (z i))) = _ := h5 ▸ h3
    rw [← hP i, after_eq h4 (hSit i).mem] at h6
    exact h6

end

/-- **From the seeds to each target**, for a branching word (as `N49_2Fin.targetR`). -/
theorem targets (h35 : Open35_3) {K : ℝ} {w : Word} (hK : narrow K) (hw : w.branching K) {G : HGraph} {S : Set ℂ} (hSH : S ⊆ H) (hSc : S.Countable)
    (hS : H ⊆ closure S) (hG : ∀ᵐ g ∂w.field K, (G g).start = pt 0 ∧ (G g).trace = closure half ∧ I ⊆ closure {t | t ∈ I ∧ (G g).run t ∈ half})
    (hp : ∀ᵐ g ∂w.field K, ∀ y ∈ S, (G g).projectsTo half (pt y) (targetBranch K w (pt y) g)) {v : Sph} (hv : v ∈ closure half) :
    ∀ᵐ g ∂w.field K, (G g).projectsTo half v (targetBranch K w v g) := by
  by_cases hv0 : v = pt 0
  · filter_upwards [hG] with g hg
    have e : targetBranch K w v g = Curve.const (pt 0) := by unfold N36_2Fin.targetBranch; rw [ite_eq_left hv0]
    rw [e, hv0]
    have h1 : pt 0 ∈ (G g).trace := by rw [hg.2.1, ← hv0]; exact hv
    refine ⟨h1, ?_⟩
    rw [ite_eq_left hg.1.symm]
  obtain ⟨-, -, -, a4⟩ := h35 K w hK.1 hw half (pt 0) pole id N17_2Close.stripChart_id
  have hy0 : ∀ y ∈ S, pt y ≠ pt 0 := fun y hy e => by
    have h1 : (0 : ℝ) < y.im := hSH hy
    rw [OnePoint.coe_injective e] at h1; simp at h1
  have hyc : ∀ y ∈ S, pt y ∈ closure half := fun y hy => subset_closure ⟨y, hSH hy, rfl⟩
  by_cases hvS : ∃ y ∈ S, v = pt y
  · obtain ⟨y, hy, rfl⟩ := hvS
    filter_upwards [hp] with g hg using hg y hy
  have hag : ∀ᵐ g ∂w.field K, ∀ y ∈ S, (targetBranch K w v g).toSplit half v (pt y) = (targetBranch K w (pt y) g).toSplit half v (pt y) := by
    refine (ae_ball_iff hSc).2 fun y hy => ?_
    filter_upwards [a4 v hv (pt y) (hyc y hy) fun e => hvS ⟨y, hy, e.symm⟩] with g hg
    have h1 : (targetBranch K w v g).map id = _ := N1_1.map_id _
    have h2 : (targetBranch K w (pt y) g).map id = _ := N1_1.map_id _
    rw [h1, h2] at hg
    exact hg
  filter_upwards [hG, hp, hag, branchR_end h35 hK.1 hw hv hv0] with g ⟨hst, htr, hdn⟩ h3 h4 h5
  have hq : ∀ y, ∃ Q, y ∈ S → Prj (G g) (targetBranch K w (pt y) g) (pt y) ((G g).firstTime {pt y}) Q := fun y => by
    by_cases hy : y ∈ S
    · obtain ⟨Q, hQ⟩ := (projects_iff (by rw [htr]; exact hyc y hy) (by rw [hst]; exact hy0 y hy)).1 (h3 y hy)
      exact ⟨Q, fun _ => hQ⟩
    · exact ⟨fun _ => 0, fun h => absurd h hy⟩
  choose Qy hQy using hq
  have hl : ∀ y, ∃ σ σ', y ∈ S → Link (targetBranch K w v g) (targetBranch K w (pt y) g) v (pt y) σ σ' := fun y => by
    by_cases hy : y ∈ S
    · obtain ⟨σ, σ', hσ⟩ := exists_link (h4 y hy)
      exact ⟨σ, σ', fun _ => hσ⟩
    · exact ⟨0, 0, fun h => absurd h hy⟩
  choose σ σ' hσ using hl
  have hS' : Setup (G g) (targetBranch K w v g) (fun y => targetBranch K w (pt y) g) S v Qy σ σ' :=
    ⟨hst, htr, hdn, hSH, hS, hv, hv0, hQy, hσ, h5.1, h5.2⟩
  exact (projects_iff (by rw [htr]; exact hv) (by rw [hst]; exact hv0)).2 hS'.det

/-- **The step `ProjStep`.** -/
theorem projStep : ProjStep := by
  intro hI K w G hK hw hG v hv
  obtain ⟨e, he⟩ := exists_good
  obtain ⟨z, hz⟩ := exists_inHalf
  have hL := lps_ae hI hK hw he hz
  refine targets hI.1 hK (two_branching hK.1 hw) (S := range z) hz.1.1 (countable_range z) hz.1.2 ?_ ?_ hv
  · filter_upwards [hL, hG.2 e he z hz] with g h1 h2
    obtain ⟨h3, h4⟩ := fills hz h1 h2.1 h2.2
    exact ⟨h3, h4, visits_dn hz h2.2⟩
  · filter_upwards [hL, cel_ae hI hK hw he hz, sd_ae hI hK hw hz, hG.2 e he z hz] with g h1 h2 h3 h4
    rintro _ ⟨i, rfl⟩
    exact seedProj he hz h2 h1 h3 h4.1 h4.2 i

end IGBlueprint.Lib.N51_3Fin
