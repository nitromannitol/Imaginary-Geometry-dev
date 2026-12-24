import IGBlueprint.Lib.N69_3FinTai
import IGBlueprint.Lib.N67_1FinBeg

/-!
# Node 69.3: the banks after the seam, and the assembly of `TailC`

`strong_of`: the strong form of 69.2 from the steps of 69.2. `tailC_of`: 69.3 after the seam from the steps of 69.3, for an alphabet.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical Real

namespace IGBlueprint.Lib.N69_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N60_4Fin (run_cont ft ft_mem)
open IGBlueprint.Lib.N47_2Fin (run_mem first_run)
open IGBlueprint.Lib.N69_4Fin (src out run map_prefix agree_between first_extreme)
open IGBlueprint.Lib.N69_2Fin (cht_pole cht_zero shift_nil shfV clsV)

local notation "I" => unitInterval

/-- **The strong form of 69.2 from the steps of 69.2.** -/
theorem strong_of (h1 : N69_2Fin.StemStep) (h2 : N69_2Fin.UnfoldStep) (h3 : N69_2Fin.SheetStep) (h4 : N69_2Fin.ChordStep) (h5 : N69_2Fin.ResumeStep)
    (h6 : N69_2Fin.PieceStep) : Strong69_2 := by
  intro K w u hK hw hu
  filter_upwards [h1 K w u hK hw hu, h4 K w u hK hw hu, h5 K w u hK hw hu, h6 K w u hK hw hu] with g g1 g4 g5 g6 hl
  obtain ⟨l, hS⟩ := g1 hl
  obtain ⟨Ψ, hU⟩ := h2 u _ _ l hu hS
  have h := h3 K w u g _ l Ψ hK hw hu hS hU
  choose! α hα using h
  exact ⟨l, Ψ, α, hS, hU, hα, fun i hi => (g4 _ l hS i hi).2.2, N69_2Fin.jny_ok hS hU hα (g4 _ l hS) (g5 hl) (g6 hl l Ψ hS hU)⟩

/-- Agreement passes through the cover, away from the center. -/
theorem agree_cover {u : ℂ} (hu : u ∈ H) {Y E : Curve} (hY : Y.Simple) (h0 : Y.start ≠ pt 0) (hc : ContinuousOn (coverOut u) Y.trace)
    (hE : E.trace ⊆ Y.trace) (h : Y.initialAgreement E) : (E.map (coverOut u)).initialAgreement (Y.map (coverOut u)) := by
  obtain ⟨b, h1, ⟨a, ha, h2⟩, c, hc', h3⟩ := h
  have ha0 : 0 < a := ha.1.lt_of_ne fun e => by
    subst e
    have h4 : b.trace = {Y.run 0} := by rw [← h2, N15_1.trace_part Y le_rfl le_rfl zero_le_one, Icc_self, image_singleton]
    exact not_nontrivial_singleton (h4 ▸ (show b.trace.Nontrivial from h1))
  refine ⟨b.map (coverOut u), ?_, ?_, ?_⟩
  · have hb : b.trace = Y.run '' Icc 0 a := by rw [← h2, N15_1.trace_part Y le_rfl ha.1 ha.2]
    have hbY : b.trace ⊆ Y.trace := by rw [hb]; exact image_mono (Icc_subset_Icc_right ha.2)
    show (b.map (coverOut u)).trace.Nontrivial
    rw [N67_1Fin.trace_map' (hc.mono hbY), hb]
    obtain ⟨O, hO, hi⟩ := N59_2Fin.loc_inj hu h0
    have hO' : Y.run ⁻¹' O ∈ 𝓝 (0 : ℝ) := (run_cont Y).continuousAt.preimage_mem_nhds hO
    obtain ⟨ε, he, hε⟩ := Metric.mem_nhds_iff.1 hO'
    have m0 : min a (ε/2) ∈ Icc 0 a := ⟨le_min ha.1 (half_pos he).le, min_le_left _ _⟩
    have mp : 0 < min a (ε/2) := lt_min ha0 (half_pos he)
    have mO : Y.run (min a (ε/2)) ∈ O := hε (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos mp]; exact (min_le_right _ _).trans_lt (half_lt_self he))
    refine ⟨_, ⟨_, ⟨0, ⟨le_rfl, ha.1⟩, rfl⟩, rfl⟩, _, ⟨_, ⟨_, m0, rfl⟩, rfl⟩, fun e => ?_⟩
    exact mp.ne (hY ⟨le_rfl, zero_le_one⟩ ⟨m0.1, m0.2.trans ha.2⟩ (hi (mem_of_mem_nhds hO) mO e))
  · rw [← h3]; exact map_prefix (hc.mono hE) hc'
  · rw [← h2]; exact map_prefix hc ha

variable {J : SlitJourney} {D : HitBook} {K : ℝ} {w : Word} {u : ℂ} {g : HField} {l : ℝ} {Ψ : SphereMap} {α : ℕ → ℂ → ℝ} {A : Set ℝ}

theorem nxt_extreme {C : SlitCopy} (s : Side) : N69_4Fin.nxt D K u g C (.extreme s) = .extreme s := rfl

theorem index_le (hJ : J.ofAccess K w u g) (i : Fin (J.letter.natAbs+1)) : i.val ≤ (low K w u g).index.natAbs := by
  have h1 : J.letter = (low K w u g).index := hJ.2.1
  rw [← h1]; exact Nat.lt_succ_iff.1 i.isLt

/-- The first copy which goes to the west closes at the end of the stem. -/
theorem first_closing (h : Can K w u g l Ψ α) (hpos : 0 < (low K w u g).index) : chtV (low K w u g) 0 Ψ (pt 0) = lapAt l := by
  have h0 : 0 ≠ (low K w u g).index.natAbs := fun e => hpos.ne' (Int.natAbs_eq_zero.1 e.symm)
  rw [cht_zero h0]
  have h1 : shfV (low K w u g) 0 = 0 := by unfold shfV; simp
  have h2 : clsV (low K w u g) = (low K w u g).port .right := by unfold clsV; rw [ite_eq_right (not_lt.2 hpos.le)]
  rw [h1, shift_nil, h2]; exact h.unf.east

/-- **The banks after the seam.** -/
theorem bank_ok (eJ : J = jny K (low K w u g) (stm K w u g) l Ψ α) (hu : u ∈ H) (h : Can K w u g l Ψ α)
    (hs : N56_9Fin.properShape K w u g (geometricBanks K w u g))
    (hX : ContinuousOn (coverDisk u) (fullLift K w u g).trace) (s : Side)
    (hG : ∀ i ≤ (low K w u g).index.natAbs, CopyGood D K u (low K w u g) i (.extreme s))
    (hR : ∀ i < (low K w u g).index.natAbs, (rn D K u (low K w u g) i (.extreme s)).state.last = (HitProgram.extreme s).first - π →
      ¬ ((HitProgram.extreme s).first = Side.right.θ + π ∧ 0 < (low K w u g).index ∧ i = 0) → Junct D K u (low K w u g) i (.extreme s) (.extreme s))
    (hB : ∀ i ≤ (low K w u g).index.natAbs, let F := chtV (low K w u g) i Ψ
      let Z := geometricBanks K w u g s
      Z.precedes (F pole) (F (pt 0)) ∧ (way D K u (low K w u g) i (.extreme s)).map (F ∘ exchange) = Z.between (F pole) (F (pt 0))) :
    BankOk J D K w u g s := by
  have hJ : J.ofAccess K w u g := eJ ▸ h.acc
  have hn := index_le hJ
  have hk := N69_1Fin.ord_bk hs.2.2.2.2.1.1
  have hO : ∀ i, N69_4Fin.CopyOk D K w u g (J.copies i) (.extreme s) := fun i => by
    have := copyOk (α := α) hu h (hn i) (hG i.val (hn i)) hX
    rw [copy_eq eJ]; exact this
  have es : ∀ i, (J.copies i).source = chtV (low K w u g) i.val Ψ pole := fun i => by rw [copy_eq eJ]; rfl
  have ec : ∀ i, (J.copies i).closing = chtV (low K w u g) i.val Ψ (pt 0) := fun i => by rw [copy_eq eJ]; rfl
  have hP : ∀ i, N69_4Fin.Pass J D K u g (geometricBanks K w u g s) i (.extreme s) := fun i => by
    have h1 := hB i.val (hn i)
    dsimp only at h1
    refine ⟨?_, (hO i).done, (hO i).start, (hO i).finish, ?_⟩
    · show (geometricBanks K w u g s).precedes (J.copies i).source _
      rw [es, ec]; exact h1.1
    · show _ = (geometricBanks K w u g s).between (J.copies i).source _
      rw [es, ec, copy_eq eJ, out_eq hu h (hn i) (hG i.val (hn i)).path]; exact h1.2
  have hJS : J.stem = stm K w u g := by rw [eJ]; rfl
  have hfin : J.stem.finish = lapAt l := by rw [hJS]; exact h.stem.finish
  refine ⟨hP, fun i j _ => ?_, fun i j hij hne => ?_, fun i j hij hsr hcl => ?_⟩
  · have h1 := (hO i).last
    rw [nxt_extreme] at h1
    exact h1.trans (first_extreme s)
  · have hi : i.val < (low K w u g).index.natAbs := lt_of_lt_of_le (hij ▸ Nat.lt_succ_self _) (hn j)
    refine cross eJ hu h hij (hn j) (hG i.val (hn i)) (hG j.val (hn j)) (hR i.val hi (hG i.val (hn i)).hold ?_)
    rintro ⟨e1, e2, e3⟩
    have hsr : s = .right := by
      cases s
      · exfalso
        have e4 : Side.left.θ + π = Side.right.θ + π := e1
        simp only [Side.θ, Side.sign] at e4
        linarith [Real.pi_pos]
      · rfl
    refine hne ⟨hsr, ?_⟩
    rw [ec, e3, hfin]; exact first_closing h e2
  · subst hsr
    set Z := geometricBanks K w u g .right with hZ
    have hsim : Z.Simple := hk.simple .right
    set t := Z.firstTime (frontier half \ {pt 0}) with et
    have ht : t ∈ I := N4_1.firstTime_mem _ _
    have hstem : J.stem = Z.part 0 t := hJ.2.2.1
    have hx : J.stem.finish = Z.run t := by rw [hstem]; exact N47_3Fin.run_part_one Z 0 t
    have hsj : src J j = Z.run t := by rw [← hx, ← hcl]; exact ((hJ.2.2.2.2.2.2.2.2.2.2 i j hij).2).symm
    have hthr : Z.through {src J j} = J.stem := by
      rw [hsj, hstem]; unfold Curve.through; rw [N15_1.firstTime_run hsim ht]
    have hzn : ∀ v : ℝ, lapAt v ≠ pt 0 := N69_4Fin.lap_nz
    have hpole : Z.finish = pole := (hs.2.2.2.2.1.1.1 .right).2.2.trans hs.1.2.1
    have ht1 : t < 1 := ht.2.lt_of_ne fun e => hJ.2.2.2.1 (by rw [hx, e]; exact hpole)
    have hpj := hP j
    have hne : src J j ≠ (J.copies j).closing := fun e => by
      have e1 : chtV (low K w u g) j.val Ψ pole = chtV (low K w u g) j.val Ψ (pt 0) := by rw [← es, ← ec]; exact e
      have h0 : pt 0 ∈ closure half := N1_1.pt_mem_cl (by simp)
      exact OnePoint.infty_ne_coe (0:ℂ) (cht_inj h (frontier_subset_closure N17_2Far.pole_mem_frontier) h0 e1)
    have hag := agree_between hsim hpj.1 hne
    have haf : Z.after (Z.through {src J j}) = Z.part t 1 := by
      rw [N14_1.after_through_simple hsim, hsj, N15_1.firstTime_run hsim ht]
    have htr : (Z.part t 1).trace = Z.run '' Icc t 1 := N15_1.trace_part Z ht.1 ht.2 le_rfl
    have hsubZ : (Z.part t 1).trace ⊆ Z.trace := by rw [htr]; exact image_mono (Icc_subset_Icc_left ht.1)
    have hbt : (Z.between (src J j) (J.copies j).closing).trace ⊆ (Z.part t 1).trace := by
      have e1 : Z.firstTime {src J j} = t := by rw [hsj, N15_1.firstTime_run hsim ht]
      have h1 := hpj.1.2.2
      have h2 : Z.firstTime {(J.copies j).closing} ∈ I := N4_1.firstTime_mem _ _
      rw [e1] at h1
      unfold Curve.between
      rw [e1, N15_1.trace_part Z ht.1 h1 h2.2, htr]; exact image_mono (Icc_subset_Icc_right h2.2)
    have hco : ContinuousOn (coverOut u) Z.trace :=
      (N17_2Rev.continuous_exchange.comp (N59_2Fin.continuous_diskToHalf u hu)).comp_continuousOn (hX.mono fun z hz => hk.sub hz)
    rw [hpj.2.2.2.2, ← hthr]
    rw [haf] at hag ⊢
    refine agree_cover hu ?_ ?_ (hco.mono hsubZ) hbt hag
    · exact (N47_2Fin.part_arc hsim ht ⟨zero_le_one, le_rfl⟩ ht1).simple
    · rw [N47_3Fin.run_part_zero Z t 1, ← hx, hfin]; exact hzn l

/-- **69.3 after the seam from the steps of 69.3**, for an alphabet. -/
theorem tailC_of (hA : Alphabet A) (h66 : N56_9Fin.Used66_3) (h1 : CopyStep A) (h2 : JunctStep A) (h3 : BankStep) (h4 : SeedStep A) (h5 : SepStep) :
    TailC A := by
  intro D K w u hK hw hu hD
  filter_upwards [(h66 K w u hK hw hu).1.2.2, h1 D K w u hK hw hu hD, h2 D K w u hK hw hu hD, h3 D K w u hK hw hu hD, h4 D K w u hK hw hu hD]
    with g g0 g1 g2 g3 g4 l Ψ α h
  have hs := g0.1
  have hX : ContinuousOn (coverDisk u) (fullLift K w u g).trace := hs.1.2.2.2.2.1
  have g1' := g1 l h.stem
  have g2' := g2 l h.stem
  have g3' := g3 l Ψ h.stem h.unf
  have g4' := g4 l h.stem
  intro J
  have eJ : J = jny K (low K w u g) (stm K w u g) l Ψ α := rfl
  clear_value J
  have hJ : J.ofAccess K w u g := eJ ▸ h.acc
  have hn := index_le hJ
  have hin : ∀ q ∈ PoolA A, q ∈ Progs A := fun q hq => Or.inl hq
  have hex : ∀ s, HitProgram.extreme s ∈ Progs A := fun s => Or.inr ⟨s, rfl⟩
  refine ⟨fun s => bank_ok eJ hu h hs hX s (fun i hi => g1' i hi _ (hex s)) (fun i hi => g2' i hi _ (hex s) _ (hex s)) (g3' s), fun q hq hclr => ?_⟩
  refine tail_one hX hJ (fun i q hq => ?_) (fun i j hij q hq q' hq' z z1 z2 => ?_) (fun i j hij q hq q' hq' hl => ?_) (fun h0 q hq ha => ?_) hq hclr
  · rw [copy_eq eJ]; exact copyOk hu h (hn i) (g1' i.val (hn i) q (hin q hq)) hX
  · rw [copy_eq eJ] at z1 z2 ⊢
    exact apart h5 hu h hij (hn j) (g1' i.val (hn i) q (hin q hq)) (g1' j.val (hn j) q' (hin q' hq')) z1 z2
  · have G := g1' i.val (hn i) q (hin q hq)
    have hi : i.val < (low K w u g).index.natAbs := lt_of_lt_of_le (hij ▸ Nat.lt_succ_self _) (hn j)
    refine cross eJ hu h hij (hn j) G (g1' j.val (hn j) q' (hin q' hq')) (g2' i.val hi q (hin q hq) q' (hin q' hq') ?_ fun e => first_ne hA hq' e.1)
    rw [copy_eq eJ, run_eq hu h (hn i) G.path] at hl
    exact hl
  · have G := g1' 0 (Nat.zero_le _) q (hin q hq)
    have e1 : (out J.fst D K u q g).map (coverDisk u) = (way D K u (low K w u g) 0 q).map (toD u (low K w u g) 0) := by
      have e2 : J.fst = cpy K (low K w u g) l Ψ (α 0) 0 := copy_eq eJ ⟨0, Nat.zero_lt_succ _⟩
      rw [e2]; exact out_disk hu h (Nat.zero_le _) G hX
    rw [e1]
    refine g4' ?_ q hq ha
    have h00 : pt 0 ∈ closure half := N1_1.pt_mem_cl (by simp)
    have e3 : (J.copies ⟨0, Nat.zero_lt_succ _⟩).source = chtV (low K w u g) 0 Ψ pole := by rw [copy_eq eJ]; rfl
    have e4 : chtV (low K w u g) 0 Ψ (exchange (pt 0)) = pt 0 := by rw [N17_2Ends.exchange_pt_zero, ← e3]; exact h0
    have e5 := N69_2Fin.cht_out (h.gap 0) h.unf h00
    rw [e4, N67_1Fin.out_zero hu, ← h.stem.seed] at e5
    exact e5.symm

end IGBlueprint.Lib.N69_3Fin
