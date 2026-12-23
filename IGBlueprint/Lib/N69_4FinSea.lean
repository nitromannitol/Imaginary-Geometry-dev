import IGBlueprint.Lib.N69_4FinCon
import IGBlueprint.Lib.N64_8FinDen
import IGBlueprint.Lib.N64_8FinRgs
import IGBlueprint.Lib.N49_5Fin

/-!
# Node 69.4: almost surely the seam is a common contact

`contact_ae`: for almost every field, for every journey with the clauses of 69.2, the source of the first copy is a common contact of the two banks, and it is the
target or the lower bank is inside the half-plane before it. From a part of 66.3 (`N56_9Fin.Used66_3`) and 35.3.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N69_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N60_4Fin (Bk ft ft_mem ft_inj run_cont)
open IGBlueprint.Lib.N47_2Fin (run_mem first_run disk_ne contact_on)
open IGBlueprint.Lib.N69_1Fin (ord_bk ord_once ord_gap)

/-- The first copy. -/
abbrev _root_.IGBlueprint.SlitJourney.fst (J : SlitJourney) : SlitCopy := J.copies ⟨0, Nat.zero_lt_succ _⟩

/-- **The lift visits every disk of the band in every interval of times of this disk.** -/
theorem dense_ae (h66 : N56_9Fin.Used66_3) (h35 : N36_2Fin.Open35_3) {K : ℝ} {w : Word} {u : ℂ} (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) :
    ∀ᵐ g ∂w.field K, properShape K w u g (geometricBanks K w u g) ∧ ∀ C ∈ (geometricBanks K w u g).disks, ∀ s t,
      ft (fullLift K w u g) C.enter ≤ s → s < t → t ≤ ft (fullLift K w u g) C.leave → ∃ x ∈ Ioo s t, (fullLift K w u g).run x ∈ C.U := by
  filter_upwards [(h66 K w u hK hw hu).1.2.2, N49_5Fin.whole_ae h35 hK hw hu, N64_8Fin.roughStep h35 K w u hK hw hu] with g g1 g2 g3
  refine ⟨g1.1, fun C hC s t hs hst ht => ?_⟩
  obtain ⟨κ, k⟩ := N57_2Fin.exists_kap g2.1 g2.2.1
  have hX : fullLift K w u g = N57_2Fin.liftC (N33_1Rep.radialTarget K w u g) := N57_2Fin.trace_eq g2.1 g2.2.1 u g2.2.2
  have hord := g1.1.2.2.2.2.1.1
  have hcov := hord.2.2.2.2.2.1.1 C hC
  obtain ⟨F, hF⟩ := hcov.1
  have hb := ord_bk hord
  have hE := hb.sub hC.2.1.1
  have hpt : (C.piece (fullLift K w u g)).trace = (fullLift K w u g).run '' Icc (ft (fullLift K w u g) C.enter) (ft (fullLift K w u g) C.leave) :=
    N15_1.trace_part _ (ft_mem _ _).1 (hb.lt hC).le (ft_mem _ _).2
  have h := N64_8Fin.dense_of g2.1 g2.2.1 g2.2.2 k g3 (ft_mem (fullLift K w u g) C.enter).1 (ft_mem (fullLift K w u g) C.leave).2 hF
    (by rw [← hX]; exact first_run hE)
    (fun t ht e => by rw [← hX] at e; exact ord_once hord hC.2.1 ht e)
    (fun t ht => by rw [← hX]; exact hcov.2.2.2.2.1 (by rw [hpt]; exact ⟨t, ht, rfl⟩)) s t hs hst ht
  rwa [← hX] at h

/-- **Almost surely the seam is a common contact of the banks.** -/
theorem contact_ae (h66 : N56_9Fin.Used66_3) (h35 : N36_2Fin.Open35_3) {K : ℝ} {w : Word} {u : ℂ} (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) :
    ∀ᵐ g ∂w.field K, ∀ J : SlitJourney, J.ofAccess K w u g → J.fst.source ∈ (geometricBanks K w u g).contacts ∧
      (J.fst.source = pt 0 ∨ J.fst.source ∈ half ∧ beforeGenuine (geometricBanks K w u g .right) J.fst.source) := by
  filter_upwards [dense_ae h66 h35 hK hw hu] with g ⟨g1, g2⟩ J hJ
  obtain ⟨-, -, j3, -, -, -, -, ⟨f1, f2, f3, f4, -, f6, f7, -, -, -, f11⟩, -, jc, -⟩ := hJ
  obtain ⟨c1, -, -, -, c5, c6, c7, -, -⟩ := jc ⟨0, Nat.zero_lt_succ _⟩
  have e0 : J.base + J.orient.sign * ((⟨0, Nat.zero_lt_succ _⟩ : Fin (J.letter.natAbs+1)).val : ℝ) = J.base := by simp
  simp only [] at c1 c5 c6 c7 f3 f4 f7 f11
  rw [c5] at f3
  have e1 : (J.copies ⟨0, Nat.zero_lt_succ _⟩).east = lapAt J.base := by rw [c5, e0]
  have e2 : (J.copies ⟨0, Nat.zero_lt_succ _⟩).west = lapAt (J.base+1) := by have := jc ⟨0, Nat.zero_lt_succ _⟩; rw [this.2.2.2.1, e0]
  rw [e1, e2] at f11
  refine contact_det (S := J.stem) (b := J.base) (c := J.fst.closing) (U₀ := J.fst.region) g1.2.2.2.2 g1.2.1 g2 j3 f1 c1.1.1.1.1.2.1.1 c1.2.1 f11
    (by rw [← f3, e0]) f6 f7 ?_ c6 ?_
  · obtain ⟨⟨⟨-, h1, h2⟩, h3⟩, -⟩ := c1
    intro e
    have h0 : realPt 0 = pt 0 := by unfold realPt; simp
    have hz : pt 0 ∈ closure half := h0 ▸ frontier_subset_closure (N47_2Fin.realPt_front 0)
    exact OnePoint.infty_ne_coe (0:ℂ) (h3 (frontier_subset_closure N17_2Far.pole_mem_frontier) hz (h2.trans (e.symm.trans h1.symm)))
  · change ((IGBlueprint.fullLift K w u g).between J.fst.closing J.fst.source).trace ⊆ _
    rw [← c7]; exact c1.2.2.2.2.2.2.2.2

end IGBlueprint.Lib.N69_4Fin
