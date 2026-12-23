import IGBlueprint.Lib.N51_3FinPrg
import IGBlueprint.Lib.N51_1Fin
import IGBlueprint.Lib.N49_2FinUnq

/-!
# Node 51.3: the curve determines the field

The curve determines its projections to the seeds, these the cuts, the cells and the blocks, and these the field (51.1).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N51_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N51_1Fin.Tre (Cut)

/-- The projection of a curve to an interior point is unique. -/
theorem proj_unique {X b b' : Curve} {q : ℂ} (hq : q ∈ H) (h0 : X.start = pt 0) (ht : X.trace = closure half)
    (h : X.projectsTo half (pt q) b) (h' : X.projectsTo half (pt q) b') : b = b' := by
  have hx : pt q ∈ X.trace := ht ▸ subset_closure ⟨q, hq, rfl⟩
  have hne : pt q ≠ X.start := fun e => zero_not_half (h0 ▸ e ▸ ⟨q, hq, rfl⟩)
  obtain ⟨Q, hQ⟩ := (N36_2Fin.projects_iff hx hne).1 h
  obtain ⟨Q', hQ'⟩ := (N36_2Fin.projects_iff hx hne).1 h'
  exact N49_2Fin.prj_unique hQ hQ'

/-- The cut is unique. -/
theorem cut_unique {c A A' : Curve} {q : ℂ} (h : Cut c A q) (h' : Cut c A' q) : A = A' := by
  have hc : 0 < N1_1.Lc c := h.len.trans_le (len_le h.pre)
  rcases lt_trichotomy (N1_1.Lc A) (N1_1.Lc A') with h1 | h1 | h1
  · exact absurd (h'.yes A ((strict_len hc h.pre h'.pre).2 h1)) h.no
  · rw [eq_bg hc h.pre, eq_bg hc h'.pre, h1]
  · exact absurd (h.yes A' ((strict_len hc h'.pre h.pre).2 h1)) h'.no

/-- What is used of one field. -/
structure Rdf (K : ℝ) (w : Word) (G : HGraph) (z : SeedList) (g : HField) : Prop where
  start : (G g).start = pt 0
  trace : (G g).trace = closure half
  proj : ∀ i, (G g).projectsTo half (pt (z i)) (targetBranch K w (pt (z i)) g)
  cut : ∀ i, Cut (targetBranch K w (pt (z i)) g) (Fusion.past (fusedAt K w g (z i))) (z i)
  block : ∀ i, (G g).inBlock (Fusion.cell (fusedAt K w g (z i))) = Fusion.block (fusedAt K w g (z i))

/-- The curve determines the cuts and the blocks. -/
theorem Rdf.eq {K : ℝ} {w : Word} {G : HGraph} {z : SeedList} {g g' : HField} (h : Rdf K w G z g) (h' : Rdf K w G z g') (he : G g = G g') (i : ℕ) :
    Fusion.past (fusedAt K w g (z i)) = Fusion.past (fusedAt K w g' (z i)) ∧ Fusion.block (fusedAt K w g (z i)) = Fusion.block (fusedAt K w g' (z i)) := by
  have hi := (h.cut i).hq
  have h1 : targetBranch K w (pt (z i)) g = targetBranch K w (pt (z i)) g' :=
    proj_unique hi h.start h.trace (h.proj i) (he ▸ h'.proj i)
  have h2 : Fusion.past (fusedAt K w g (z i)) = Fusion.past (fusedAt K w g' (z i)) := cut_unique (h.cut i) (h1 ▸ h'.cut i)
  refine ⟨h2, ?_⟩
  have h3 : Fusion.cell (fusedAt K w g (z i)) = Fusion.cell (fusedAt K w g' (z i)) := by
    show (Fusion.past _).atPoint _ = (Fusion.past _).atPoint _
    rw [h2]; rfl
  rw [← h.block i, ← h'.block i, h3, he]

theorem rdf_ae (hI : Inputs) {K : ℝ} {w : Word} {G : HGraph} (hK : narrow K) (hw : w.twoEnded K) (hG : Tours K w G) {z : SeedList} (hz : inHalf z) :
    ∀ᵐ g ∂w.field K, Rdf K w G z g := by
  obtain ⟨e, he⟩ := exists_good
  filter_upwards [lps_ae hI hK hw he hz, cel_ae hI hK hw he hz, sd_ae hI hK hw hz, hG.2 e he z hz] with g h1 h2 h3 h4
  obtain ⟨a1, a2⟩ := fills hz h1 h4.1 h4.2
  obtain ⟨Z, v, T, -, h5⟩ := flt_of h4.1
  exact ⟨a1, a2, fun i => seedProj he hz h2 h1 h3 h4.1 h4.2 i, h2.cut, fun i => (h5.block i).2.1⟩

/-- **The step `RecStep`.** -/
theorem recStep : RecStep := by
  intro hI K w G hK hw hG
  have hP := N7_1F.isProb_word K w
  have hb := two_branching hK.1 hw
  obtain ⟨z, hz⟩ := exists_inHalf
  have hc := fun i => N51_1Fin.codeStep hI.1 K w hK hb (z i) (mem_dense hz.1 i)
  have hr := fun i => N51_1Fin.rootStep N51_1Fin.lawStep N51_1Fin.markStep N51_1Fin.codeStep hI.1 hI.2.1 K w hK hb (z i) (mem_dense hz.1 i)
  choose _ f hf hfe using hc
  choose hm E hE hE' using hr
  obtain ⟨S, hS, hS'⟩ := N51_1Fin.fieldStep hI.1 K w hK hb z hz
  refine N32_3Fin.recovers_std N51_1Fin.stdAe_word hG.1.aemeasurable aemeasurable_id
    (D := {g | Rdf K w G z g ∧ (∀ i, g ∈ E i) ∧ g ∈ S ∧ ∀ i, f i (Fusion.past (fusedAt K w g (z i))) = Fusion.code (fusedAt K w g (z i))}) ?_ ?_
  · filter_upwards [rdf_ae hI hK hw hG hz, ae_all_iff.2 hE, hS, ae_all_iff.2 hfe] with g a1 a2 a3 a4 using ⟨a1, a2, a3, a4⟩
  · rintro g ⟨a1, a2, a3, a4⟩ g' ⟨b1, b2, b3, b4⟩ h
    refine hS' g a3 g' b3 fun i => ?_
    obtain ⟨h1, h2⟩ := a1.eq b1 h i
    exact ⟨h1, hE' i g (a2 i) g' (b2 i) (by rw [← a4 i, ← b4 i, h1]) h2⟩

end IGBlueprint.Lib.N51_3Fin
