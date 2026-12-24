import IGBlueprint.Lib.N78_MykPok
import IGBlueprint.Lib.N78_MhgGeo
import IGBlueprint.Lib.N78_MueFrm

/-!
# Node 78.1: `CoverStep`

`coverStep`: the chambers and the pockets of the held path fill the strip off both paths, up to turns. `right_bay`, `left_bay`: what lies between the
held line and its copy pressed onto the bank is in a pocket. `gap_second`, `gap_first`: a point of the gap of the held path.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology
open InteractingSLE.WangWu (jordanIn jordanOut)

namespace IGBlueprint.Lib.N78_Myk

open IGBlueprint IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin
open IGBlueprint.Lib.N79_1RulHld (Arm Tame pt_emb eq_im)
open IGBlueprint.Lib.N79_1Cross (ext)
open IGBlueprint.Lib.N78_Mua (Hold lift)
open IGBlueprint.Lib.N79_1RulWal (stay_up stay_down)

variable {I : AnnularCut} {A B : Curve} {Y : ℝ} {z : ℂ}

theorem range_down {f g : ℝ → ℂ} (hf : ProperLine f) (hg : ProperLine g) (h : Below f g) (t : ℝ) : f t ∈ closure (downSet g) :=
  (mem_closure_downSet hg).2 (h.down hf t)

theorem range_up {f g : ℝ → ℂ} (hf : ProperLine f) (hg : ProperLine g) (h : Below f g) (t : ℝ) : g t ∈ closure (upSet f) :=
  (mem_closure_upSet hf).2 (h.up hg t)

theorem inside_of {F G : ℝ → ℂ} {a b c d : ℝ} (hF : ProperLine F) (hG : ProperLine G) (hB : Below F G) (T : Ends F G a b c d) :
    jordanIn (rim F G a b c d) ⊆ Gap F G := fun w hw => by
  rw [(T.plane hF hG hB).2] at hw; exact pk_image_iff.1 (T.C.inside_gap hF hG hB hw)

/-- The arm one turn down. -/
theorem arm_down (P : Arm A I.force I.modulus Y) : Arm (AnnularCut.liftShift A (-1)) (I.force - fullTurn) I.modulus (Y - fullTurn) := by
  have h := P.shift (-1)
  have e : ∀ x : ℝ, x + fullTurn * ((-1 : ℤ) : ℝ) = x - fullTurn := fun x => by push_cast; ring
  rwa [e, e] at h

theorem below_down (h : Hold I A) (P : Arm A I.force I.modulus Y) : Below (ext (AnnularCut.liftShift A (-1))) (ext A) := by
  have hb0 : Below (ext A) (deck 1 ∘ ext A) := ⟨h.tame.1.1, h.tame.1.2.1⟩
  have h3 := below_deck_succ P.proper hb0 (-1)
  rw [show (-1 + 1 : ℤ) = 0 by norm_num, deck_zero_comp] at h3
  have hr := P.range_shift (-1)
  unfold Below; rw [N79_1RulHld.up_congr hr, N79_1RulHld.down_congr hr]; exact h3

/-- **Pockets at the upper lift.** -/
theorem right_bay (h : Hold I A) (P : Arm A I.force I.modulus Y) : ∃ s₁ L, Press A I.force (Icc I.driver I.force) s₁ L ∧
    Below (ext (AnnularCut.liftShift A (-1))) L ∧ Below L (ext A) ∧ ∀ z ∈ Gap L (ext A), ∃ D, E3.Pocket I A true D ∧ pt z ∈ D.U := by
  have hs := h.sep
  have P' := arm_down P
  have hb := below_down h P
  obtain ⟨s₁, L, Q⟩ := exists_press P (K := Icc I.driver I.force) isCompact_Icc ordConnected_Icc ⟨by linarith [hs.1], le_rfl⟩
  have off' : ∀ y ∈ Icc I.driver I.force, pt ((y : ℂ) * Complex.I) ∉ (AnnularCut.liftShift A (-1)).trace := fun y hy h1 =>
    absurd hy.1 (not_le.2 (h.lift_false ⟨by linarith [hy.1, hs.2], hy.2⟩ h1))
  have b1 : Below (ext (AnnularCut.liftShift A (-1))) L := below_of_up P'.proper Q.proper fun w hw => by
    rcases Q.ran w hw with ⟨y, hy, rfl⟩ | ⟨s, -, rfl⟩
    · exact subset_closure (N78_Mhd.base_up P' (by linarith [hy.1, hs.2]) (off' y hy))
    · exact range_up P'.proper P.proper hb s
  have b2 : Below L (ext A) := below_of_down Q.proper P.proper fun w hw => by
    rcases Q.ran w hw with ⟨y, hy, rfl⟩ | ⟨s, -, rfl⟩
    · by_cases hA : pt ((y : ℂ) * Complex.I) ∈ A.trace
      · obtain ⟨t, ht⟩ := trace_range P hA
        rw [← ht]; exact range_down P.proper P.proper (Below.refl _) t
      · rcases hy.2.lt_or_eq with h1 | h1
        · exact subset_closure (N78_Mhd.base_down P h1 hA)
        · exact absurd (h1 ▸ P.start ▸ ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩) hA
    · exact range_down P.proper P.proper (Below.refl _) s
  refine ⟨s₁, L, Q, b1, b2, fun z hz => ?_⟩
  obtain ⟨a, b, c, d, hzJ, V⟩ := Q.bay_low P b2 hz
  obtain ⟨D, hU, hm, h1, h2, h3, h4⟩ := cell_chamber Q.proper P.proper b2 V.ends
  have hin := inside_of Q.proper P.proper b2 V.ends
  refine ⟨D, ?_, hU ▸ ⟨z, hzJ, rfl⟩⟩
  refine pocket_of (r := true) (L := L) P (V.ends.plane Q.proper P.proper b2).1 rfl hU hm h1 h2 V.ends.ab h3 h4 V.bank ?_ V.fst V.snd V.lt ?_ ?_
  · rintro t ht (h5 | h5)
    · exact V.free t ht (trace_range P h5)
    · obtain ⟨y, hy, e⟩ := V.bank t ⟨ht.1.le, ht.2.le⟩
      rw [e] at h5; exact off' y hy h5
  · rw [h.gap_eq]; exact fun w hw => ⟨b1.2 (hin hw).1, (hin hw).2⟩
  · rintro w hw ⟨t, rfl⟩
    exact (range_notMem_sides P.proper t).2 (hin hw).2

/-- **Pockets at the lower lift.** -/
theorem left_bay (h : Hold I A) (P : Arm A I.force I.modulus Y) :
    ∃ s₁ L, Press (AnnularCut.liftShift A (-1)) (I.force - fullTurn) (Icc (I.force - fullTurn) I.driver) s₁ L ∧
      Below (ext (AnnularCut.liftShift A (-1))) L ∧ Below L (ext A) ∧
      ∀ z ∈ Gap (ext (AnnularCut.liftShift A (-1))) L, ∃ D, E3.Pocket I A false D ∧ pt z ∈ D.U := by
  have hs := h.sep
  have P' := arm_down P
  have hb := below_down h P
  obtain ⟨s₁, L, Q⟩ := exists_press P' (K := Icc (I.force - fullTurn) I.driver) isCompact_Icc ordConnected_Icc ⟨le_rfl, by linarith [hs.2]⟩
  have off' : ∀ y ∈ Icc (I.force - fullTurn) I.driver, pt ((y : ℂ) * Complex.I) ∉ A.trace := fun y hy h1 =>
    absurd hy.2 (not_le.2 (h.lift_true ⟨hy.1, by linarith [hy.2, hs.1]⟩ h1))
  have b2 : Below L (ext A) := below_of_down Q.proper P.proper fun w hw => by
    rcases Q.ran w hw with ⟨y, hy, rfl⟩ | ⟨s, -, rfl⟩
    · exact subset_closure (N78_Mhd.base_down P (by linarith [hy.2, hs.1]) (off' y hy))
    · exact range_down P'.proper P.proper hb s
  have b1 : Below (ext (AnnularCut.liftShift A (-1))) L := below_of_up P'.proper Q.proper fun w hw => by
    rcases Q.ran w hw with ⟨y, hy, rfl⟩ | ⟨s, -, rfl⟩
    · by_cases hA : pt ((y : ℂ) * Complex.I) ∈ (AnnularCut.liftShift A (-1)).trace
      · obtain ⟨t, ht⟩ := trace_range P' hA
        rw [← ht]; exact range_up P'.proper P'.proper (Below.refl _) t
      · rcases hy.1.lt_or_eq with h1 | h1
        · exact subset_closure (N78_Mhd.base_up P' h1 hA)
        · exact absurd (h1 ▸ P'.start ▸ ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩) hA
    · exact range_up P'.proper P'.proper (Below.refl _) s
  refine ⟨s₁, L, Q, b1, b2, fun z hz => ?_⟩
  obtain ⟨a, b, c, d, hzJ, V⟩ := Q.bay_high P' b1 hz
  obtain ⟨D, hU, hm, h1, h2, h3, h4⟩ := cell_chamber P'.proper Q.proper b1 V.ends
  have hin := inside_of P'.proper Q.proper b1 V.ends
  refine ⟨D, ?_, hU ▸ ⟨z, hzJ, rfl⟩⟩
  refine pocket_of (r := false) (L := L) P' (V.ends.plane P'.proper Q.proper b1).1 (union_comm _ _) hU hm (V.fst ▸ h1) (V.snd ▸ h2) V.ends.cd h4 h3
    V.bank ?_ V.fst V.snd V.lt ?_ ?_
  · rintro t ht (h5 | h5)
    · obtain ⟨y, hy, e⟩ := V.bank t ⟨ht.1.le, ht.2.le⟩
      rw [e] at h5; exact off' y hy h5
    · exact V.free t ht (trace_range P' h5)
  · rw [h.gap_eq]; exact fun w hw => ⟨(hin hw).1, b2.1 (hin hw).2⟩
  · rintro w hw ⟨t, rfl⟩
    exact (range_notMem_sides P'.proper t).1 (hin hw).1

/-- There is a last chamber. -/
theorem exists_last {second : Bool} (hI : I.marked) (o : I.ordered (if second then (A, B) else (B, A))) :
    ∃ D, N79_1Rul.IsLast I A second D := by
  obtain ⟨-, -, -, f, g, e, e', s₀, s₀', H, Y, Y', ρ, σ, S⟩ := N78_Mhd.exists_seat hI o
  have S := S.stage
  obtain ⟨D, hD, h1, -⟩ := S.frame.last
  exact ⟨D, by rw [S.disks]; exact hD, h1⟩

/-- In the open strip the pressed line is a late part of the line. -/
theorem Press.off {E : Curve} {e s₁ : ℝ} {K : Set ℝ} {L : ℝ → ℂ} (Q : Press E e K s₁ L) (P : Arm E e I.modulus Y) (hz : z.re ∈ Ioo 0 I.modulus)
    (h : ∀ s, s₁ ≤ s → ext E s ≠ z) : z ∉ range L := fun hL => by
  rcases Q.ran z hL with ⟨y, -, rfl⟩ | ⟨s, hs | hs, e1⟩
  · simp at hz
  · rw [P.ext_left hs] at e1
    rw [← e1] at hz; simp at hz; linarith [hz.1]
  · exact h s hs e1

/-- **The gap of the held second path.** -/
theorem gap_second (hI : I.marked) (o : I.ordered (B, A)) (hz : z.re ∈ Ioo 0 I.modulus) (hG : z ∈ I.gap A false) :
    (∃ D ∈ I.disks A false, pt z ∈ D.U) ∨ ∃ r D, E3.Pocket I A r D ∧ pt z ∈ D.U := by
  have h : Hold I A := N78_Mua.hold_of hI ⟨B, o⟩
  obtain ⟨Y, P⟩ := h.arm
  have P' := arm_down P
  obtain ⟨s₁, L, Q, b1, b2, hp⟩ := right_bay h P
  obtain ⟨s₂, L', Q', b1', b2', hp'⟩ := left_bay h P
  rw [h.gap_eq] at hG
  by_cases h1 : z ∈ upSet L
  · obtain ⟨D, hD⟩ := hp z ⟨h1, hG.2⟩; exact Or.inr ⟨_, D, hD⟩
  by_cases h2 : z ∈ downSet L'
  · obtain ⟨D, hD⟩ := hp' z ⟨hG.1, h2⟩; exact Or.inr ⟨_, D, hD⟩
  left
  obtain ⟨s₀, s₀', F⟩ := N79_1RulHld.frame_second h.sep P h.tame
  have X := F.X
  have t1 : s₀' ≤ s₁ := Q.top s₀' X.D'.re0 ⟨X.lt'.le, X.high⟩
  have t2 : s₀ ≤ s₂ := Q'.top s₀ X.D.re0 ⟨by have := X.low; push_cast at this; linarith, X.lt.le⟩
  have off : ∀ w : ℂ, w.re ∈ Ioo 0 I.modulus → pt w ∉ (I.pieces A false).1.trace ∪ (I.pieces A false).2.trace → w ∉ range L ∧ w ∉ range L' :=
    fun w hw hn => ⟨Q.off P hw fun s hs e => hn (Or.inr ((F.C.mem w).2 ⟨X.D'.range_iff.2 (Or.inr (Or.inr ⟨s, t1.trans hs, e⟩)), hw.1.le, hw.2.le⟩)),
      Q'.off P' hw fun s hs e => hn (Or.inl ((F.B.mem w).2 ⟨X.D.range_iff.2 (Or.inr (Or.inr ⟨s, t2.trans hs, e⟩)), hw.1.le, hw.2.le⟩))⟩
  have hpc : pt z ∉ (I.pieces A false).1.trace ∪ (I.pieces A false).2.trace := by
    have key : ∀ {E : Curve} {e s₀ H : ℝ}, N79_1RulHld.Dev (ext E) e s₀ H → z ∈ range (N79_1RulHld.dev (ext E) s₀ H) → z ∈ range (ext E) := by
      intro E e s₀ H D hd
      rcases D.range_iff.1 hd with q | q | ⟨s, -, q⟩
      · linarith [q.1, hz.1]
      · linarith [q.1, hz.1]
      · exact ⟨s, q⟩
    rintro (h3 | h3)
    · obtain ⟨t, rfl⟩ := key X.D ((F.B.mem z).1 h3).1
      exact (range_notMem_sides P'.proper t).1 hG.1
    · obtain ⟨t, rfl⟩ := key X.D' ((F.C.mem z).1 h3).1
      exact (range_notMem_sides P.proper t).2 hG.2
  obtain ⟨o1, o2⟩ := off z hz hpc
  have d1 : z ∈ downSet L := by by_contra hd; exact o1 (mem_range_of_notMem Q.proper h1 hd)
  have u1 : z ∈ upSet L' := by by_contra hd; exact o2 (mem_range_of_notMem Q'.proper hd h2)
  obtain ⟨D₀, hD₀⟩ := exists_last (second := false) hI o
  rcases N78_Mhg.in_listed (second := false) hI o hD₀ hz hpc with h3 | ⟨D, hD, h3⟩ | ⟨γ, g0, g1, g2⟩
  · exact ⟨D₀, hD₀.1, h3⟩
  · exact ⟨D, hD.1, h3⟩
  · exfalso
    have hγ : ∀ w ∈ range γ, w ∉ range L ∧ w ∉ range L' := by
      rintro _ ⟨t, rfl⟩
      obtain ⟨⟨w, hw, e⟩, h4⟩ := g2 t
      exact off _ (pt_emb.injective e ▸ hw) h4
    have hc : IsPreconnected (range γ) := isPreconnected_range γ.continuous
    have q1 := stay_down Q.proper hc (fun w hw => (hγ w hw).1) ⟨0, g0⟩ d1 ⟨1, rfl⟩
    have q2 := stay_up Q'.proper hc (fun w hw => (hγ w hw).2) ⟨0, g0⟩ u1 ⟨1, rfl⟩
    exact g1 (by rw [h.gap_eq]; exact ⟨b1'.2 q2, b2.1 q1⟩)

/-- **The gap of the held first path.** -/
theorem gap_first (hI : I.marked) (o : I.ordered (A, B)) (hz : z.re ∈ Ioo 0 I.modulus) (hG : z ∈ Gap (ext A) (deck 1 ∘ ext A)) :
    ∃ D ∈ I.disks A true, pt z ∈ D.U := by
  obtain ⟨P, -⟩ := N78_Mhd.arms_of hI.2.2.2.1 o
  have L1 := N29_2.properLine_deck P.proper 1
  have off : ∀ w : ℂ, w.re ∈ Ioo 0 I.modulus → (pt w ∈ (I.pieces A true).1.trace ∪ (I.pieces A true).2.trace ↔
      w ∈ range (ext A) ∨ w ∈ range (deck 1 ∘ ext A)) := by
    intro w hw
    have F := N79_1RulHld.frame_first (N78_Mhd.separated_of hI o) P (N78_Mhd.tame_first o)
    have key : ∀ {E : Curve} {e H : ℝ}, N79_1RulHld.Dev (ext E) e 0 H → (w ∈ range (N79_1RulHld.dev (ext E) 0 H) ↔ w ∈ range (ext E)) := by
      intro E e H D
      rw [D.range_iff]
      constructor
      · rintro (q | q | ⟨s, -, q⟩)
        · linarith [q.1, hw.1]
        · linarith [q.1, hw.1]
        · exact ⟨s, q⟩
      · rintro ⟨s, rfl⟩
        refine Or.inr (Or.inr ⟨s, not_lt.1 fun hs => ?_, rfl⟩)
        linarith [D.neg hs, hw.1]
    have hr := P.range_shift 1
    rw [mem_union, F.B.mem, F.C.mem, key F.X.D, key F.X.D', hr]
    have : w.re ∈ Icc 0 I.modulus := ⟨hw.1.le, hw.2.le⟩
    tauto
  have hpc : pt z ∉ (I.pieces A true).1.trace ∪ (I.pieces A true).2.trace := fun h => by
    rcases (off z hz).1 h with ⟨t, rfl⟩ | ⟨t, ht⟩
    · exact (range_notMem_sides P.proper t).1 hG.1
    · rw [← ht] at hG; exact (range_notMem_sides L1 t).2 hG.2
  obtain ⟨D₀, hD₀⟩ := exists_last (second := true) hI o
  rcases N78_Mhg.in_listed (second := true) hI o hD₀ hz hpc with h3 | ⟨D, hD, h3⟩ | ⟨γ, g0, g1, g2⟩
  · exact ⟨D₀, hD₀.1, h3⟩
  · exact ⟨D, hD.1, h3⟩
  · exfalso
    have hγ : ∀ w ∈ range γ, w ∉ range (ext A) ∧ w ∉ range (deck 1 ∘ ext A) := by
      rintro _ ⟨t, rfl⟩
      obtain ⟨⟨w, hw, e⟩, h4⟩ := g2 t
      rw [off _ (pt_emb.injective e ▸ hw), not_or] at h4; exact h4
    have hc : IsPreconnected (range γ) := isPreconnected_range γ.continuous
    exact g1 ⟨stay_up P.proper hc (fun w hw => (hγ w hw).1) ⟨0, g0⟩ hG.1 ⟨1, rfl⟩, stay_down L1 hc (fun w hw => (hγ w hw).2) ⟨0, g0⟩ hG.2 ⟨1, rfl⟩⟩

/-- A point off all lifts lies in the gap up to a turn. -/
theorem to_gap {h : ℝ → ℂ} (hp : ProperLine h) (hb : Below h (deck 1 ∘ h)) {w : ℂ} (hw : ∀ n : ℤ, w ∉ range (deck n ∘ h)) :
    ∃ k : ℤ, deck k w ∈ Gap h (deck 1 ∘ h) := by
  obtain ⟨w', hG, he⟩ := (bijOn_gap hp hb).surjOn (show Complex.exp w ∈ Slit h from by
    rintro (h1 | ⟨_, ⟨t, rfl⟩, h1⟩)
    · exact Complex.exp_ne_zero _ h1
    · obtain ⟨n, hn⟩ := exp_eq_deck h1.symm
      exact hw n ⟨t, hn.symm⟩)
  obtain ⟨k, rfl⟩ := exp_eq_deck he
  exact ⟨k, hG⟩

/-- **The chambers and the pockets of the held path fill the strip off both paths, up to turns.** -/
theorem coverStep : N78_Mue.CoverStep := by
  intro I hI X o _ j w hw
  obtain ⟨Y₁, Y₂, R⟩ := N78_Mue.rank_of hI o
  obtain ⟨hs, h1, h2⟩ := R.mem_room.1 hw
  cases j
  · obtain ⟨k, hk⟩ := to_gap R.one.proper (R.low.trans R.high) h1
    exact ⟨k, Or.inl (gap_first hI (A := X.1) (B := X.2) o (I.deck_mem_openStrip k hs) hk)⟩
  · have h : Hold I X.2 := N78_Mua.hold_of hI ⟨X.1, o⟩
    have hb0 : Below (ext X.2) (deck 1 ∘ ext X.2) := ⟨h.tame.1.1, h.tame.1.2.1⟩
    have hb := below_deck_succ R.two.proper hb0 (-1)
    have e : deck 1 ∘ (deck (-1) ∘ ext X.2) = deck (-1 + 1) ∘ ext X.2 := by rw [N78_Mue.deck_comp, add_comm]
    obtain ⟨k, hk⟩ := to_gap (N29_2.properLine_deck R.two.proper (-1)) (by rw [e]; exact hb) (w := w) fun n => by
      rw [N78_Mue.deck_comp]; exact h2 _
    refine ⟨k, (gap_second hI (A := X.2) (B := X.1) o (I.deck_mem_openStrip k hs) ?_).imp id fun h => ⟨rfl, h⟩⟩
    rw [e, show (-1 + 1 : ℤ) = 0 by norm_num, deck_zero_comp] at hk
    rw [h.gap_eq, N79_1RulHld.up_congr (R.two.range_shift (-1))]; exact hk

end IGBlueprint.Lib.N78_Myk
