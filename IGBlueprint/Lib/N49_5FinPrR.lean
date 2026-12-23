import IGBlueprint.Lib.N49_5FinPrH

/-!
# Node 49.5, `ProdStep`: the clauses of `coverGraphs`

`gap_eq`: the reading of a piece in the chart of the cell. `graphs_gen`: the clauses of `coverGraphs` from the laws of the cells and their independence.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N49_5Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin
open IGBlueprint.Lib.N56_9Fin (fullLift properShape geometricBanks)

attribute [-instance] curveTopology

variable {K : ℝ} {w : Word} {u : ℂ} {Z : BankPair} {C : Chamber} {μ : Measure HField}

/-- The reading of a piece in the chart of the cell. -/
theorem gap_eq (hK : 4 < K) {D : RoundCell} (hD : D.coverValid K w u Z C) {X : HField → Curve} (h : Gk K μ D u fun x => C.piece (X x)) :
    ∀ᵐ g ∂μ, D.inGap K u C (X g) g = (Gr K D (D.coverField K u g), D.coverField K u g) := by
  have h1 : ∀ᵐ x ∂Jd K D, (Gr K D x).trace ⊆ closure half := N47_2FinLaw.graph_half (by linarith) hD.2.2.2.1.2.1
  rw [← h.law.2] at h1
  filter_upwards [ae_of_ae_map h.law.1 h1, h.chord] with g a1 a2
  refine Prod.ext ?_ rfl
  show (C.piece (X g)).map _ = _
  rw [a2]
  exact N57_2Fin.undo hD.1.1.1.1.2 hD.1.1.2 a1

/-- **The clauses of `coverGraphs`.** -/
theorem graphs_gen (hK : 4 < K) {D : Chamber → RoundCell} (hc : Z.disks.Countable) (hD : ∀ C ∈ Z.disks, (D C).coverValid K w u Z C)
    (h : ∀ C ∈ Z.disks, Gk K μ (D C) u fun x => C.piece (fullLift K w u x)) (hi : iIndepFun (fun C : Z.disks => (D C.1).coverField K u) μ) :
    N57_2Fin.coverGraphs K w u Z D μ := by
  have hK0 : 0 < K := by linarith
  have hm : ∀ C : Chamber, Measurable fun f : HField => (Gr K (D C) f, f) := fun C => (N47_2FinLaw.meas_joint _).prodMk measurable_id
  refine ⟨⟨fun C hC => ⟨hD C hC, (h C hC).law⟩, hi⟩, fun C hC => ?_, (ae_ball_iff hc).2 fun C hC => (h C hC).chord, ?_⟩
  · exact N57_2Fin.law_comp (h C hC).law (hm C) (N57_2Fin.paired_graph hK0 (hD C hC).2.2.2.1.2.1.1) (gap_eq hK (hD C hC) (h C hC))
  · exact (hi.comp (fun C => fun f : HField => (Gr K (D C.1) f, f)) fun C => hm C.1).congr fun C =>
      (gap_eq hK (hD C.1 C.2) (h C.1 C.2)).mono fun g hg => hg.symm

/-- The first label of a disk. -/
def lbl (C : Chamber) : ℕ := sInf {i | pt (planeList i) ∈ C.U}

theorem Bg.lbl_mem {X : Curve} (h : Bg u Z X) (hC : C ∈ Z.disks) : pt (planeList (lbl C)) ∈ C.U := by
  have hne := (N57_2Fin.disk_conn hC).nonempty
  exact N47_2FinLaw.first_mem (N57_2Fin.disk_open hC) hne fun hp => N17_2Comp.pole_not_mem_half (h.half C hC hp)

theorem Bg.cof_eq {X : Curve} (h : Bg u Z X) (hC : C ∈ Z.disks) {i : ℕ} (hi : pt (planeList i) ∈ C.U) : cof Z i = C := by
  have h1 : cof Z i ∈ Z.disks ∧ pt (planeList i) ∈ (cof Z i).U :=
    Classical.epsilon_spec (p := fun C => C ∈ Z.disks ∧ pt (planeList i) ∈ C.U) ⟨C, hC, hi⟩
  by_contra hne
  exact disjoint_left.1 (h.ord.2.2.2.2.1 _ h1.1 _ hC hne) h1.2 hi

theorem Bg.count {X : Curve} (h : Bg u Z X) : Z.disks.Countable :=
  (countable_range (cof Z)).mono fun C hC => mem_range.2 ⟨lbl C, h.cof_eq hC (h.lbl_mem hC)⟩

/-- **From finitely many labels to all disks.** -/
theorem graphs_lab (hK : 4 < K) {X : Curve} (b : Bg u Z X) {D : Chamber → RoundCell} (hD : ∀ C ∈ Z.disks, (D C).coverValid K w u Z C)
    (h : ∀ s : Finset ℕ, (∀ i ∈ s, cof Z i ∈ Z.disks) → (∀ i ∈ s, pt (planeList i) ∈ (cof Z i).U) → (InjOn (cof Z) s) →
      (∀ i : s, HasLawOn μ ((D (cof Z i)).coverField K u) (Jd K (D (cof Z i)))) ∧
      (∀ i : s, ∀ᵐ x ∂μ, (cof Z i).piece (fullLift K w u x) = Psi K (D (cof Z i)) ((D (cof Z i)).coverField K u x)) ∧
      iIndepFun (fun i : s => (D (cof Z i)).coverField K u) μ) : N57_2Fin.coverGraphs K w u Z D μ := by
  have hl : ∀ C ∈ Z.disks, cof Z (lbl C) = C := fun C hC => b.cof_eq hC (b.lbl_mem hC)
  refine graphs_gen hK b.count hD (fun C hC => ?_) ?_
  · obtain ⟨h1, h2, -⟩ := h {lbl C} (fun i hi => by rw [Finset.mem_singleton.1 hi, hl C hC]; exact hC)
      (fun i hi => by rw [Finset.mem_singleton.1 hi, hl C hC]; exact b.lbl_mem hC) (by simp)
    have k1 := h1 ⟨lbl C, Finset.mem_singleton_self _⟩
    have k2 := h2 ⟨lbl C, Finset.mem_singleton_self _⟩
    simp only [hl C hC] at k1 k2
    exact ⟨k1, k2⟩
  · classical
    refine iIndepFun_iff_measure_inter_preimage_eq_mul.2 fun T sets hT => ?_
    let s : Finset ℕ := T.image fun C => lbl C.1
    have hs : ∀ i ∈ s, ∃ C : Z.disks, C ∈ T ∧ lbl C.1 = i := fun i hi => by
      obtain ⟨C, h1, h2⟩ := Finset.mem_image.1 hi; exact ⟨C, h1, h2⟩
    obtain ⟨-, -, h3⟩ := h s (fun i hi => by obtain ⟨C, -, rfl⟩ := hs i hi; rw [hl C.1 C.2]; exact C.2)
      (fun i hi => by obtain ⟨C, -, rfl⟩ := hs i hi; rw [hl C.1 C.2]; exact b.lbl_mem C.2) (fun i hi j hj e => by
        obtain ⟨C, -, rfl⟩ := hs i hi; obtain ⟨C', -, rfl⟩ := hs j hj; rw [hl C.1 C.2, hl C'.1 C'.2] at e; rw [e])
    let e : T → s := fun C => ⟨lbl C.1.1, Finset.mem_image_of_mem (fun C : Z.disks => lbl C.1) C.2⟩
    have he : Function.Injective e := fun C C' h => by
      have h4 : lbl C.1.1 = lbl C'.1.1 := congrArg Subtype.val h
      exact Subtype.ext (Subtype.ext (by rw [← hl C.1.1 C.1.2, h4, hl C'.1.1 C'.1.2]))
    have h5 := iIndepFun_iff_measure_inter_preimage_eq_mul.1 (h3.precomp he) Finset.univ (sets := fun C => sets C.1) fun C _ => by
      have := hT C.1 C.2; exact this
    have e1 : (⋂ i ∈ T, (D i.1).coverField K u ⁻¹' sets i) = ⋂ i ∈ (Finset.univ : Finset T), (D (cof Z (e i))).coverField K u ⁻¹' sets i.1 := by
      ext x
      simp only [mem_iInter, Finset.mem_univ, true_imp_iff, Subtype.forall]
      refine forall_congr' fun C => forall_congr' fun hC => forall_congr' fun hT => ?_
      show _ ↔ x ∈ (D (cof Z (lbl C))).coverField K u ⁻¹' _
      rw [hl C hC]
    rw [e1]
    refine h5.trans ?_
    rw [← Finset.prod_coe_sort T]
    refine Finset.prod_congr rfl fun C _ => ?_
    show μ ((D (cof Z (lbl C.1.1))).coverField K u ⁻¹' _) = _
    rw [hl C.1.1 C.1.2]

end IGBlueprint.Lib.N49_5Fin
