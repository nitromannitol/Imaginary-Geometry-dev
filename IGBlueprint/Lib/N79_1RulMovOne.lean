import IGBlueprint.Lib.N79_1RulMovDsk

/-!
# Step 1b of 79.1, `MoveStep`: one field

`one`: for one field, the lines up to all high levels stay in the closed gap, visit the disks in order and agree with the chords in them. Then the
moving line lands and has all the properties of `MoveStep`, and its past before the last disk is a walk with the right pieces.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1RulMov

open IGBlueprint N79_1Rul
open IGBlueprint.Lib.N79_1Pos (Common Further)
open IGBlueprint.Lib.N60_4Fin (part_all part_start part_finish part_tr)

variable {p : PairParameters} {I : AnnularCut} {A : Curve} {second : Bool} {h : Fld I.window}

/-- The line and the chord of one disk are initial pieces of each other. -/
def Agree (L G : Curve) : Prop := (∃ c ∈ Ioc (0 : ℝ) 1, L = G.part 0 c) ∨ ∃ c ∈ Ioc (0 : ℝ) 1, G = L.part 0 c

/-- The four statements at one common point, together. -/
theorem agree_of {D : Chamber} {L G : Curve} (hG : G.Simple) (hs : L.trace ⊆ I.strip ∪ I.base) (h0 : Further L G 0 0)
    (h1 : ∀ t u, 0 < t → 0 < u → Common L G t u → L.run t ∈ D.U → Further L G t u)
    (h2 : ∀ t u, 0 < t → 0 < u → Common L G t u → L.run t ∈ I.strip → L.run t ∉ D.U → Further L G t u)
    (h3 : ∀ t u, 0 < t → 0 < u → Common L G t u → L.run t ∈ I.base → Further L G t u) : Agree L G := by
  refine agree_or hG h0 fun t u ht hu hc => ?_
  rcases hs ⟨t, ⟨hc.1.1, hc.1.2.le⟩, rfl⟩ with h4 | h4
  · by_cases h5 : L.run t ∈ D.U
    · exact h1 t u ht hu hc h5
    · exact h2 t u ht hu hc h4 h5
  · exact h3 t u ht hu hc h4

/-- What is known for one field `h` with held line `A`. `G D` is the chord in `D`. -/
structure Good (p : PairParameters) (I : AnnularCut) (A : Curve) (second : Bool) (h : Fld I.window) (D₀ : Chamber) (G : Chamber → Curve) : Prop where
  lines : ∀ n : ℕ, 1 / ((n : ℝ) + 1) < I.modulus → ∃ L, I.lineBefore p h second L ∧ ∃ w, L.finish = pt w ∧ w.re = I.modulus - 1 / ((n : ℝ) + 1)
  nested : ∀ L M, I.lineBefore p h second L → I.lineBefore p h second M → L.Prefix M ∨ M.Prefix L
  stay : ∀ L, I.lineBefore p h second L → L.trace ⊆ lane I A second
  agree : ∀ D, D ∈ complete I A second ∨ D = D₀ → ∀ L, I.lineBefore p h second L → D.enter ∈ L.trace → L.finish ≠ D.enter →
    Agree (onward D L) (G D)
  simple : ∀ D, D ∈ complete I A second ∨ D = D₀ → (G D).Simple
  exit : ∀ D ∈ complete I A second, (G D).finish = D.leave
  start : (G D₀).start = D₀.enter
  trace : (G D₀).trace ⊆ closure D₀.U
  finish : (G D₀).finish ∈ I.oneEdge

/-- **One field.** -/
theorem one (hI : 0 < I.modulus) {D₀ : Chamber} (hD₀ : IsLast I A second D₀) (hpole : pole ∉ closure D₀.U) (hent : D₀.enter ∉ I.oneEdge)
    {ρ : ℝ} (hρ : ρ < I.modulus)
    (hpass : ∀ L, Walk I A second L → (∃ z : ℂ, L.finish = pt z ∧ ρ < z.re) → D₀.enter ∈ L.trace ∧
      (∀ D ∈ complete I A second, D.enter ∈ L.trace ∧ D.leave ∈ L.trace ∧ D.first L < D.last L ∧ D.last L ≤ D₀.first L) ∧
      ∀ D ∈ complete I A second, ∀ C ∈ complete I A second, D ≠ C → D.prior C L ∨ C.prior D L)
    {G : Chamber → Curve} (g : Good p I A second h D₀ G) :
    ∃ B, I.graphAt p h second B ∧
      (∀ D ∈ complete I A second, ∀ C ∈ complete I A second, D ≠ C → D.prior C B ∨ C.prior D B) ∧
      (∀ D ∈ complete I A second, D.piece B = G D) ∧
      B.after (B.through {D₀.enter}) = (G D₀).through I.oneEdge ∧
      (D₀.enter ≠ I.start second → Walk I A second (B.through {D₀.enter}) ∧ (B.through {D₀.enter}).finish = D₀.enter ∧
        ∀ D ∈ complete I A second, D.piece (B.through {D₀.enter}) = G D) := by
  have hGr : ∀ x ∈ closure D₀.U, ∃ w : ℂ, x = pt w ∧ 0 ≤ w.re ∧ w.re ≤ I.modulus := fun x hx =>
    disk_re hD₀.1 hx fun e => hpole (e ▸ hx)
  obtain ⟨e₀, he₀, -, he₂⟩ := hGr D₀.enter (g.trace ⟨0, i0, g.start⟩)
  have he₁ : e₀.re < I.modulus := lt_of_le_of_ne he₂ fun h1 => hent ⟨e₀, h1, he₀.symm⟩
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (lt_min hI (lt_min (sub_pos.2 hρ) (sub_pos.2 he₁)))
  have hNn : ∀ n, N ≤ n → 1 / ((n : ℝ) + 1) < I.modulus ∧ 1 / ((n : ℝ) + 1) < I.modulus - ρ ∧ 1 / ((n : ℝ) + 1) < I.modulus - e₀.re := fun n hn => by
    have h1 := (Nat.one_div_le_one_div hn : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1)).trans_lt hN
    exact ⟨h1.trans_le (min_le_left _ _), h1.trans_le ((min_le_right _ _).trans (min_le_left _ _)),
      h1.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
  have hex : ∀ n, ∃ L, N ≤ n → I.lineBefore p h second L ∧ ∃ w, L.finish = pt w ∧ w.re = I.modulus - 1 / ((n : ℝ) + 1) := fun n => by
    by_cases hn : N ≤ n
    · obtain ⟨L, hL⟩ := g.lines n (hNn n hn).1
      exact ⟨L, fun _ => hL⟩
    · exact ⟨default, fun h1 => absurd h1 hn⟩
  choose L hL using hex
  have hwalk : ∀ n, N ≤ n → Walk I A second (L n) := fun n hn => ⟨(hL n hn).1.1, (hL n hn).1.2.1, g.stay _ (hL n hn).1⟩
  have hp : ∀ n, N ≤ n → _ := fun n hn => hpass (L n) (hwalk n hn) (by
    obtain ⟨w, hw, hw'⟩ := (hL n hn).2
    exact ⟨w, hw, by have := (hNn n hn).2.1; rw [hw']; linarith⟩)
  -- the pieces in the complete disks
  have hpc : ∀ n, N ≤ n → ∀ D ∈ complete I A second, D.piece (L n) = G D := by
    intro n hn D hD
    obtain ⟨q1, q2, q3, q4⟩ := (hp n hn).2.1 D hD
    have hf := N17_2Step.firstTime_spec q1
    refine piece_of_agree (hL n hn).1.1 (g.simple D (Or.inl hD)) (g.exit D hD) q2 q3 (g.agree D (Or.inl hD) _ (hL n hn).1 q1 fun e => ?_)
    have h1 : (L n).firstTime {D.enter} = 1 := (hL n hn).1.1 hf.1 i1 (hf.2.trans e.symm)
    exact absurd (N15_3G1Cut.firstTime_mem (L n) {D.leave}).2 (not_le.2 (h1 ▸ q3))
  set P := (L N).through {D₀.enter} with hPd
  have hoff : ∀ n, N ≤ n → ∀ z ∈ (L n).trace, z ∉ I.oneEdge := by
    rintro n hn z hz ⟨w, hw, rfl⟩
    have hw' : w.re = I.modulus := hw
    rcases (hL n hn).1.2.2.2.1 hz with ⟨v, hv, e⟩ | ⟨v, hv, e⟩
    · rw [OnePoint.coe_injective e] at hv; exact absurd hw' hv.2.ne
    · rw [OnePoint.coe_injective e] at hv
      have hv' : w.re = 0 := hv
      exact hI.ne (hv'.symm.trans hw')
  obtain ⟨B, b1, b2, b3, b4⟩ := land (x := D₀.enter) (P := P) (G := G D₀) (L := L) (N := N) (j := second) (h := h) (p := p) hI (fun n hn => by
      refine ⟨(hL n hn).1, (hL n hn).2, (hp n hn).1, through_nested (hL n hn).1.1 (hL N le_rfl).1.1 (g.nested _ _ (hL n hn).1 (hL N le_rfl).1)
        (hp n hn).1 (hp N le_rfl).1, ?_⟩
      have h1 := g.agree D₀ (Or.inr rfl) _ (hL n hn).1 (hp n hn).1 fun e => by
        obtain ⟨w, hw, hw'⟩ := (hL n hn).2
        have h2 : w = e₀ := OnePoint.coe_injective (hw.symm.trans (e.trans he₀))
        have h3 := (hNn n hn).2.2
        rw [h2] at hw'
        linarith
      refine h1.elim id fun ⟨c, hc, e⟩ => ?_
      exfalso
      have hf := N15_3G1Cut.firstTime_mem (L n) {D₀.enter}
      obtain ⟨b, hb, e'⟩ := tail_part (L n) hf ⟨hc.1.le, hc.2⟩
      have h2 : G D₀ = (L n).part ((L n).firstTime {D₀.enter}) b := e.trans e'
      refine hoff n hn _ ?_ g.finish
      rw [h2, part_finish]; exact ⟨b, ⟨hf.1.trans hb.1, hb.2⟩, rfl⟩)
    g.start g.finish (fun t ht => hGr _ (g.trace ⟨t, ht, rfl⟩)) hent
  obtain ⟨c, hc, hcB⟩ := b4 N le_rfl
  have hc' : c ∈ Ioc (0 : ℝ) 1 := ⟨hc.1, hc.2.le⟩
  refine ⟨B, b1, fun D hD C hC hne => ?_, fun D hD => ?_, b3, fun hne => ?_⟩
  · obtain ⟨d1, d2, -⟩ := (hp N le_rfl).2.1 D hD
    obtain ⟨c1, c2, -⟩ := (hp N le_rfl).2.1 C hC
    have f1 := first_part b1.1 hc' hcB d1
    have f2 := first_part b1.1 hc' hcB d2
    have f3 := first_part b1.1 hc' hcB c1
    have f4 := first_part b1.1 hc' hcB c2
    refine ((hp N le_rfl).2.2 D hD C hC hne).imp (fun h1 => ?_) fun h1 => ?_
    · show B.firstTime _ ≤ B.firstTime _
      rw [f2, f3]; exact mul_le_mul_of_nonneg_left h1 hc.1.le
    · show B.firstTime _ ≤ B.firstTime _
      rw [f4, f1]; exact mul_le_mul_of_nonneg_left h1 hc.1.le
  · obtain ⟨d1, d2, -⟩ := (hp N le_rfl).2.1 D hD
    rw [← piece_part b1.1 hc' hcB d1 d2, hpc N le_rfl D hD]
  · obtain ⟨f1, f2⟩ := N17_2Step.firstTime_spec (hp N le_rfl).1
    set f := (L N).firstTime {D₀.enter} with hfd
    have hPe : P = (L N).part 0 f := rfl
    have hf0 : 0 < f := lt_of_le_of_ne f1.1 fun h0 => hne (by
      rw [← f2, ← h0]; exact (hL N le_rfl).1.2.1)
    have hPt : P.trace = (L N).run '' Icc 0 f := by rw [hPe, part_tr _ le_rfl f1.1 f1.2]
    rw [b2]
    refine ⟨⟨N4_5B.simple_part (hL N le_rfl).1.1 le_rfl hf0 f1.2, ?_, ?_⟩, ?_, fun D hD => ?_⟩
    · rw [hPe, part_start]; exact (hL N le_rfl).1.2.1
    · rw [hPt]; exact (image_mono (Icc_subset_Icc_right f1.2)).trans (hwalk N le_rfl).2.2
    · rw [hPe, part_finish]; exact f2
    · obtain ⟨d1, d2, d3, d4⟩ := (hp N le_rfl).2.1 D hD
      obtain ⟨u1, u2⟩ := N17_2Step.firstTime_spec d1
      obtain ⟨v1, v2⟩ := N17_2Step.firstTime_spec d2
      rw [piece_part (hL N le_rfl).1.1 ⟨hf0, f1.2⟩ hPe (by rw [hPt]; exact ⟨_, ⟨u1.1, d3.le.trans d4⟩, u2⟩)
        (by rw [hPt]; exact ⟨_, ⟨v1.1, d4⟩, v2⟩), hpc N le_rfl D hD]

end IGBlueprint.Lib.N79_1RulMov
