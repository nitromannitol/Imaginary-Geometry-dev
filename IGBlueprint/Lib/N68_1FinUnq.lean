import IGBlueprint.Lib.N68_1FinStr
import IGBlueprint.Lib.N68_1FinDefs
import IGBlueprint.Lib.N68_1FinDes
import IGBlueprint.Lib.N47_4FinMov

/-!
# Node 68.1: the chart, the word and the field of the cell do not depend on the choice

`exists_pick`: a measurable choice of the chart of the cell around `u` whose pins are right at both sides. `same_data`: so every other admissible chart of the
cell has the same values on the closed half-plane, the same word and the same field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N68_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_4Fin (OneLift Strong SameCell valid_uniq one_fix)
open IGBlueprint.Lib.N47_2FinLaw (tipB wks)
open IGBlueprint.Lib.N64_2Fin (Picks wordAt two base Sel dz exists_sel)

variable {K : ℝ} {w : Word} {e : Sph} {u : ℂ}

/-- **The walks of the frame have one lift in each cell.** -/
theorem one_frame (hK : narrow K) (hw : w.branching K) (he : e ∈ frontier half) (h0 : e ≠ pt 0) :
    ∀ᵐ g ∂w.field K, OneLift K (base K (wordAt K w e)) (two K w e g).1 (two K w e g).2 := by
  have hK0 : 0 < K := by linarith [hK.1]
  obtain ⟨m1, m2⟩ := N64_2Fin.out_law (e := e) hK0 hw.1.1 he h0
  have h1 := one_fix (p := base K (wordAt K w e)) hK.1 (N64_2Fin.base_permits hK.1 (N64_2Fin.word_legal' hK.1 hw he h0))
  rw [N64_2Fin.base_law hK.1, N64_2Fin.base_wks hK.1, ← m2] at h1
  exact ae_of_ae_map m1.aemeasurable h1

/-- **A choice of the chart with right pins.** -/
theorem exists_pick (hK : narrow K) (hw : w.branching K) (he : e ∈ frontier half) (h0 : e ≠ pt 0) (hu : u ∈ H) (hf : ¬ (wordAt K w e).filling K) :
    ∃ D₀, Picks K w e u D₀ ∧ ∀ᵐ g ∂w.field K, ∀ C, (TargetFrame.mk K w e g).surrounds C u → Strong (D₀ g) Complex.I (TargetFrame.mk K w e g).Z := by
  have hSB : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have hP : IsProbabilityMeasure (w.field K) := N7_1F.isProb_word K w
  obtain ⟨τ, V, G, A, S⟩ := exists_sel (e := e) hK hw he h0 hu hf
  refine ⟨_, S.picks, ?_⟩
  filter_upwards [S.ae, S.cel_ae, one_frame hK hw he h0] with g ⟨_, a2, _, a4, a5, _⟩ a7 a8 C hC
  have hA := a4.2 ⟨C, hC⟩
  have h := a7 hA
  have hB := a5 hA
  rw [← a2] at hB
  rw [Sel.dz_in hA, N64_2Fin.Cel.proj]
  exact stq_strong h.stq h.rel' (by rw [← a2]; exact hB) a8 N64_2Fin.wide_d₀ (N64_2Fin.rho_pos _)

/-- Two step functions with the data of one cell have the same word. -/
theorem same_word {v : Word} {D D' : RoundCell} {z : ℂ} (h : D.inherits K v z) (h' : D'.inherits K v z) (hs : SameCell D D')
    (hi : InjOn (D.chart z) (closure half)) : D.b.innerWord K = D'.b.innerWord K := by
  have hch := hs.chart (u := z)
  have hj : D.genuine z = D'.genuine z := by
    have h1 : {x : ℝ | D.chart z (realPt x) ∈ frontier half} = {x : ℝ | D'.chart z (realPt x) ∈ frontier half} := by
      ext x
      rw [mem_ofPred_eq, mem_ofPred_eq, hch (N47_2Fin.real_cl x)]
    exact congrArg interior h1
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : ℝ, ∀ x : ℝ, D.chart z (realPt x) = pole → x = x₀ := by
    by_cases hp : ∃ x : ℝ, D.chart z (realPt x) = pole
    · obtain ⟨x₀, h1⟩ := hp
      exact ⟨x₀, fun x h2 => N7_3Fin.realPt_inj (hi (N47_2Fin.real_cl x) (N47_2Fin.real_cl x₀) (h2.trans h1.symm))⟩
    · exact ⟨0, fun x hx => absurd ⟨x, hx⟩ hp⟩
  set S : Finset ℝ := insert 0 (insert x₀ (D.b.changes ∪ D'.b.changes)) with hS
  have key : ∀ x ∉ S, D.b.value x = D'.b.value x := fun x hx => by
    simp only [hS, Finset.mem_insert, Finset.mem_union, not_or] at hx
    obtain ⟨n0, n1, n2, n3⟩ := hx
    by_cases hxj : x ∈ D.genuine z
    · have h1 : D.chart z (realPt x) ∈ frontier half := (interior_subset hxj : x ∈ {x : ℝ | D.chart z (realPt x) ∈ frontier half})
      obtain ⟨y, hy⟩ := front_real h1 fun h2 => n1 (hx₀ x h2)
      rw [(h.2.2.2.2.1 x hxj y hy).2 n2, (h'.2.2.2.2.1 x (hj ▸ hxj) y (by rw [← hch (N47_2Fin.real_cl x)]; exact hy)).2 n3]
    · obtain ⟨s, hs'⟩ : ∃ s : Side, x ∈ s.ray := by
        rcases lt_or_gt_of_ne n0 with h1 | h1
        · exact ⟨.left, by show 0 < Side.left.sign * x; simp [Side.sign, h1]⟩
        · exact ⟨.right, by show 0 < Side.right.sign * x; simp [Side.sign, h1]⟩
      rw [(h.2.2.2.2.2.1 s x hs' n2 hxj).1, (h'.2.2.2.2.2.1 s x hs' n3 (hj ▸ hxj)).1]
  unfold Steps.innerWord
  refine N63_6Fin.word_congr_ae (S := insert 0 ((fun x : ℝ => -x⁻¹) '' (S : Set ℝ))) (by rw [N47_2Fin.Wal.ret_eq]; exact N19_1Cor.retS_valid h.1) (by rw [N47_2Fin.Wal.ret_eq]; exact N19_1Cor.retS_valid h'.1)
    ((S.finite_toSet.image _).insert 0) (fun y hy => ?_) K
  have h1 : -y⁻¹ ∉ S := fun h2 => hy (Or.inr ⟨_, h2, by show -(-y⁻¹)⁻¹ = y; rw [inv_neg, neg_neg, inv_inv]⟩)
  show -D.b.value (-y⁻¹) + _ = -D'.b.value (-y⁻¹) + _
  rw [key _ h1]

/-- **The data of the cell are unique.** -/
theorem same_data {d : TargetFrame} {C : Chamber} {D D' : RoundCell} (hF : N64_2Fin.Frm d C D) (h : d.data C D) (h' : d.data C D')
    (hS : Strong D' Complex.I d.Z) : EqOn (d.toCell D) (d.toCell D') (closure half) ∧ D.b.innerWord d.K = D'.b.innerWord d.K ∧ d.gapField D = d.gapField D' := by
  have hp : pole ∉ C.U := fun hp => N47_2Fin.pole_cdisc (subset_closure (hF.sub_disc hp))
  have hs := valid_uniq hp h h' hS
  refine ⟨fun x hx => congrArg d.toParent (hs.map (N17_2Raw.mapsTo_exchange hx)), ?_, hs.field _⟩
  have hst : StripChart D.f C.U C.leave C.enter := h.1.1
  have hcl : MapsTo D.f (closure half) (closure disc) := fun x hx => by
    refine closure_mono hF.sub_disc ?_
    rw [(N38_1Fin.frontier_strip hst).2.1]; exact ⟨x, hx, rfl⟩
  refine same_word h.2.2.2 h'.2.2.2 hs fun x hx y hy e => ?_
  exact hst.2 hx hy (N47_4Fin.out_inj' N65_2Fin.I_mem (hcl hx) (hcl hy) e)

/-- The record of the cell depends only on the chart, the word and the field. -/
theorem cel_congr {d : TargetFrame} {D D' : RoundCell} (h1 : EqOn (d.toCell D) (d.toCell D') (closure half)) (h2 : D.b.innerWord d.K = D'.b.innerWord d.K)
    (h3 : d.gapField D = d.gapField D') (h : Cel d D' u) : Cel d D u := by
  have hr : d.relative D u = d.relative D' u := by
    show value (Classical.epsilon _) = value (Classical.epsilon _)
    congr 2; ext x
    constructor
    · rintro ⟨hx, e⟩; exact ⟨hx, by rw [← h1 (subset_closure hx)]; exact e⟩
    · rintro ⟨hx, e⟩; exact ⟨hx, by rw [h1 (subset_closure hx)]; exact e⟩
  have e0 : d.toCell D (pt 0) = d.toCell D' (pt 0) := h1 N6_6.pt_zero_mem_closure_half
  obtain ⟨c1, c2, c3, c4⟩ := h
  refine ⟨?_, fun s => ?_, ?_, ?_⟩
  · simp only [] at c1 ⊢; rw [e0]; exact c1
  · have c := c2 s
    simp only [] at c ⊢
    rw [e0, h2, h3, hr]
    obtain ⟨v, v1, v2, v3, t, ht, v4, v5⟩ := c
    refine ⟨v, v1, v2, v3, t, ht, by rw [h1 (N47_2Fin.real_cl v)]; exact v4, fun r hr' => ?_⟩
    have h4 : closure s.opp.physicalRay ⊆ closure half := closure_minimal (by rintro _ ⟨y, -, rfl⟩; exact N47_2Fin.real_cl y) isClosed_closure
    rw [(h1.mono h4).image_eq]; exact v5 r hr'
  · rw [h1 N17_2Chart.pole_mem]; exact c3
  · simp only [] at c4 ⊢; rw [h2, h3, hr]; exact c4

end IGBlueprint.Lib.N68_1Fin
