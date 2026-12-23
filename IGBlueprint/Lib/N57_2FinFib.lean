import IGBlueprint.Lib.N57_2FinPth

/-!
# Node 57.2: the late cells on a fibre

`fib_cells`: under a law which is carried by the fields with the same past and the same later banks as `g₀`, and under which the later field has the law of
the plain cells, the late disks have good cells with independent fields.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N57_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin
open IGBlueprint.Lib.N49_2Fin (RR JR FineR cr tl ix lvl ul gq)
open IGBlueprint.Lib.N49_1Fin (RT Cu)
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N59_2Fin (wc)

variable {K : ℝ} {s : Side} {v : ℂ} {n : ℕ} {g g₂ g₀ : HField} {t : ℝ≥0} {κ κ' : ℝ≥0 → ℝ}

theorem Str_congr {W W' : Angle} {T : ℝ≥0} (h : ∀ u ≤ T, W u = W' u) : Str W T = Str W' T := by
  ext z
  refine exists_congr fun t => and_congr_right fun ht => exists_congr fun j => ?_
  rw [N40_2Cor.coverTip_congr fun u (hu : u ≤ t) => h u (hu.trans ht), h 0 bot_le]

theorem ends_cl {Z : BankPair} {C : Chamber} (hC : C ∈ Z.disks) : C.enter ∈ closure C.U ∧ C.leave ∈ closure C.U := by
  obtain ⟨-, -, -, f, hf, -⟩ := hC
  have e := (N38_1Fin.frontier_strip hf).2.1
  rw [e]
  exact ⟨⟨pole, N17_2Chart.pole_mem, hf.1.2.2⟩, ⟨pt 0, N9_4Fin.mem_shut.2 (by simp), hf.1.2.1⟩⟩

theorem Cl.loc (h : Pth K s v g) (hv : v ∈ H) (c : Cl K s v n g t κ κ') :
    Loc (cr K s v g (tl K s v n g)) (geometricBanks K (s.rootWord K) v g) (Zb K s n (gN K s v n g)) (Bl K s v n g t κ') := by
  obtain ⟨hs, ev⟩ := Sn_v c.mem
  have L := c.L
  have hc : Cu (cr K s v g (tl K s v n g)) := h.fine.cu hv hs
  have L' : Lo (cr K s v g (tl K s v n g)).r (cr K s v g (tl K s v n g)).t t (RT K (ul s n) (gN K s v n g)) (cr K s v g (tl K s v n g)).v
      (Zb K s n (gN K s v n g)) κ' := by rw [ev]; exact L
  exact loc_of hc h.gen h.fine.start h.fine.whole' h.isb c.k L'

theorem Cl.sub (h : Pth K s v g) (c : Cl K s v n g t κ κ') : (Bl K s v n g t κ').disks ⊆ (Zb K s n (gN K s v n g)).disks :=
  (img h.fine.whole' h.gen h.isb c.k c.L).subD

/-- The ends of a late disk are not on the past. -/
theorem Cl.off (h : Pth K s v g) (hv : v ∈ H) (c : Cl K s v n g t κ κ') {C : Chamber} (hC : C ∈ (Bl K s v n g t κ').disks) :
    (C.enter ≠ pt 0 ∧ ph (RR K s v g).W (tl K s v n g) (wc C.enter) ∉ Str (RR K s v g).W (tl K s v n g)) ∧
      C.leave ≠ pt 0 ∧ ph (RR K s v g).W (tl K s v n g) (wc C.leave) ∉ Str (RR K s v g).W (tl K s v n g) := by
  have h0 := ((c.loc h hv).disk C hC).2
  obtain ⟨m1, m2⟩ := ends_cl hC
  have L := c.L
  have hcut := L.k'.cut_later h.gen L.S.gen L.S.later L.S.whole L.pos L.cut
  have hP := pre_of_ordered (L.S.is.tb hcut).1.ord
  obtain ⟨q1, q2, -⟩ := (hP.tiled.1 C hC).2
  have a1 : C.enter ≠ pt 0 := fun e => h0 (e ▸ m1)
  have a2 : C.leave ≠ pt 0 := fun e => h0 (e ▸ m2)
  exact ⟨⟨a1, L.k'.free h.gen L.S.gen L.S.later L.S.whole L.pos L.cut q1 a1⟩, a2, L.k'.free h.gen L.S.gen L.S.later L.S.whole L.pos L.cut q2 a2⟩

/-- The piece of the path at another field of the fibre. -/
theorem piece_fib (h : Pth K s v g₀) (a1 : Pth K s v g) (a2 : g ∈ Sn K s v n) (a3 : Fp K s v n g = Fp K s v n g₀) {C : Chamber}
    (hC : C ∈ (Zb K s n (gN K s v n g)).disks)
    (ho : (C.enter ≠ pt 0 ∧ ph (RR K s v g₀).W (tl K s v n g₀) (wc C.enter) ∉ Str (RR K s v g₀).W (tl K s v n g₀)) ∧
      C.leave ≠ pt 0 ∧ ph (RR K s v g₀).W (tl K s v n g₀) (wc C.leave) ∉ Str (RR K s v g₀).W (tl K s v n g₀)) :
    (C.image (Ph (RR K s v g₀).W (tl K s v n g₀))).piece (fullLift K (s.rootWord K) v g) =
      (C.piece (fullLift K .bare (ul s n) (gN K s v n g))).map (Ph (RR K s v g₀).W (tl K s v n g₀)) := by
  obtain ⟨eT, eW, -⟩ := past_eq a1 h a3
  obtain ⟨S, hl⟩ := a1.step n a2
  have e1 : Ph (RR K s v g₀).W (tl K s v n g₀) = Ph (RR K s v g).W (tl K s v n g) := by rw [← eT]; exact (Ph_congr eW).symm
  have e2 : ph (RR K s v g₀).W (tl K s v n g₀) = ph (RR K s v g).W (tl K s v n g) := by rw [← eT]; exact (ph_congr eW).symm
  have e3 : Str (RR K s v g₀).W (tl K s v n g₀) = Str (RR K s v g).W (tl K s v n g) := by rw [← eT]; exact (Str_congr eW).symm
  rw [e2, e3] at ho
  rw [e1, a1.lift, hl]
  exact piece_tr a1.fine.start a1.fine.whole' a1.gen S hC ho.1 ho.2

/-- **The late cells on a fibre.** -/
theorem fib_cells (hK : narrow K) (hv : v ∈ H) (h : Pth K s v g₀) (c : Cl K s v n g₀ t κ κ') {μ : Measure HField}
    (hG : AEMeasurable (gN K s v n) μ) {d' : Chamber → RoundCell} (hd' : coverGraphs K .bare (ul s n) (Zb K s n (gN K s v n g₀)) d' (μ.map (gN K s v n)))
    (hμ : ∀ᵐ g ∂μ, Pth K s v g ∧ g ∈ Sn K s v n ∧ Fp K s v n g = Fp K s v n g₀ ∧ Zb K s n (gN K s v n g) = Zb K s n (gN K s v n g₀)) :
    ∃ d : Chamber → RoundCell, (∀ C ∈ Ld K s v n g₀ t κ', (d C).coverValid K (s.rootWord K) v (geometricBanks K (s.rootWord K) v g₀) C ∧
        ((d C).projected v).genuine v = ∅ ∧ Gd K μ (d C) v C (fullLift K (s.rootWord K) v)) ∧
      iIndepFun (fun C : Ld K s v n g₀ t κ' => (d C.1).coverField K v) μ := by
  obtain ⟨hs, ev⟩ := Sn_v c.mem
  have hd2 : coverGraphs K .bare (cr K s v g₀ (tl K s v n g₀)).v (Zb K s n (gN K s v n g₀)) d' (μ.map (gN K s v n)) := by rw [ev]; exact hd'
  have hF : ∀ᵐ g ∂μ, gN K s v n g = (cr K s v g₀ (tl K s v n g₀)).field K g := by
    filter_upwards [hμ] with g hg
    show (cr K s v g (tl K s v n g)).field K g = _
    exact field_past hg.1 h hg.2.2.1 g
  have hX : ∀ C ∈ (Bl K s v n g₀ t κ').disks, ∀ᵐ g ∂μ, (C.image (Ph (cr K s v g₀ (tl K s v n g₀)).r.W (cr K s v g₀ (tl K s v n g₀)).t)).piece
      (fullLift K (s.rootWord K) v g) = (C.piece (fullLift K .bare (cr K s v g₀ (tl K s v n g₀)).v (gN K s v n g))).map
        (Ph (cr K s v g₀ (tl K s v n g₀)).r.W (cr K s v g₀ (tl K s v n g₀)).t) := by
    intro C hC
    have ho := c.off h hv hC
    have hC1 := c.sub h hC
    filter_upwards [hμ] with g hg
    obtain ⟨a1, a2, a3, a4⟩ := hg
    rw [ev]
    have hC2 : C ∈ (Zb K s n (gN K s v n g)).disks := by rw [a4]; exact hC1
    exact piece_fib h a1 a2 a3 hC2 ho
  exact cells hK (c.loc h hv) (c.sub h) (s.rootWord K) hG hd2 hF hX

end IGBlueprint.Lib.N57_2Fin
