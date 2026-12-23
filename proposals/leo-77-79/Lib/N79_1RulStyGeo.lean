import IGBlueprint.Lib.N79_1RulMrk
import IGBlueprint.Lib.N79_1RulLocTop

/-!
# Step 1b of 79.1, `StayStep`: geometry of a stopped line

`strand_of`: a line which stops at its first visit of the level `m` has the geometry of a graph of the strip of width `m`. `lines_long`: almost surely each
stopped line is an initial piece of such a line. `line_off`: a stopped line does not visit countably many given heights of the inner edge.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N79_1RulSty

open IGBlueprint IGBlueprint.Lib IGBlueprint.AnnularCut
open IGBlueprint.Lib.N79_1RulOrd (Graph)
open IGBlueprint.Lib.N79_1Pos (turn)
open IGBlueprint.Lib.N79_1Cross (ext value_pt pt_ne)

variable {p : PairParameters} {I : AnnularCut} {h : Fld I.window} {s : Bool} {A : Curve}

/-- The level `modulus - 1/(n+1)`. -/
def lev (I : AnnularCut) (n : ℕ) : ℝ := I.modulus - 1 / ((n : ℝ) + 1)

theorem line_trace (hI : 0 < I.modulus) (g : I.lineBefore p h s A) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    ∃ z : ℂ, A.run t = pt z ∧ z.re ∈ Ico 0 I.modulus := by
  rcases g.2.2.2.1 ⟨t, ht, rfl⟩ with ⟨z, hz, e⟩ | ⟨z, hz, e⟩
  · have hz : z.re ∈ Ioo 0 I.modulus := hz
    exact ⟨z, e.symm, hz.1.le, hz.2⟩
  · have hz : z.re = 0 := hz
    exact ⟨z, e.symm, hz.ge, by rw [hz]; exact hI⟩

/-- **A line stopped at its first visit of a level is a graph of a narrower strip.** -/
theorem strand_of (hI : 0 < I.modulus) (g : I.lineBefore p h s A) {m : ℝ} (hm : 0 < m) (hf : ∃ w, A.finish = pt w ∧ w.re = m)
    (h1 : A.firstTime (pt '' {z : ℂ | z.re = m}) = 1) : Graph m A (value (I.start s)) := by
  obtain ⟨w, hw, hwr⟩ := hf
  have hlast : ∀ t ∈ Icc (0:ℝ) 1, (value (A.run t)).re = m → t = 1 := fun t ht e => by
    obtain ⟨z, e', -⟩ := line_trace hI g ht
    refine (N79_1Cross.firstTime_eq_one A _).1 h1 t ht ?_
    rw [e'] at e ⊢
    exact ⟨z, e, rfl⟩
  have hc : ContinuousOn (fun t => (value (A.run t)).re) (Icc 0 1) :=
    Complex.continuous_re.comp_continuousOn (N79_1Gwg.run_contOn hI g.2.2.2.1)
  have h0 : (value (A.run 0)).re = 0 := by
    show (value A.start).re = 0
    rw [g.2.1, N79_1RulOrd.start_value]; simp
  have hle : ∀ t ∈ Icc (0:ℝ) 1, (value (A.run t)).re ≤ m := fun t ht => by
    by_contra hn
    obtain ⟨r, hr, er⟩ := intermediate_value_Icc ht.1 (hc.mono (Icc_subset_Icc_right ht.2)) (show m ∈ Icc _ _ from ⟨by simp only [h0]; exact hm.le, (not_le.1 hn).le⟩)
    have h2 := hlast r ⟨hr.1, hr.2.trans ht.2⟩ er
    have h3 : t = 1 := le_antisymm ht.2 (h2 ▸ hr.2)
    have h4 : A.run 1 = pt w := hw
    exact hn (by rw [h3, h4, value_pt, hwr])
  refine ⟨⟨g.1, by rw [g.2.1]; exact pt_ne _, by rw [hw]; exact pt_ne _, h0, by rw [hw, value_pt, hwr], hm.le, fun t ht _ => ?_⟩, ?_, by rw [g.2.1], hlast⟩
  · obtain ⟨z, e, hz⟩ := line_trace hI g ht
    refine ⟨?_, hle t ht⟩
    rw [e]; exact hz.1
  · rintro ⟨t, ht, e⟩
    obtain ⟨z, e', -⟩ := line_trace hI g ht
    exact pt_ne z (e'.symm.trans e)

/-- Almost surely each stopped line is an initial piece of a line stopped at its first visit of a level. -/
theorem lines_long (hI : I.marked) (hL : I.linesGiven p) : ∀ᵐ h ∂I.gaussian p, ∀ s A, I.lineBefore p h s A →
    ∃ (n : ℕ) (B : Curve), 0 < lev I n ∧ I.lineBefore p h s B ∧ (∃ w, B.finish = pt w ∧ w.re = lev I n) ∧
      B.firstTime (pt '' {z : ℂ | z.re = lev I n}) = 1 ∧ A.Prefix B := by
  have hM : 0 < I.modulus := hI.2.2.2.1
  have l2 : ∀ᵐ h ∂I.gaussian p, ∀ (s : Bool) (n : ℕ), 1/((n:ℝ)+1) < I.modulus → ∃ A, I.lineBefore p h s A ∧
      (∃ w, A.finish = pt w ∧ w.re = lev I n) ∧ A.firstTime (pt '' {z : ℂ | z.re = lev I n}) = 1 :=
    ae_all_iff.2 fun s => ae_all_iff.2 fun n => by
      by_cases hn : 1/((n:ℝ)+1) < I.modulus
      · exact (hL.2.1 s n hn).mono fun h hh _ => hh
      · exact Eventually.of_forall fun h h' => absurd h' hn
  filter_upwards [l2, hL.2.2.2.1] with h h2 h3 s A hA
  have hc : ContinuousOn (fun t => (value (A.run t)).re) (Icc 0 1) :=
    Complex.continuous_re.comp_continuousOn (N79_1Gwg.run_contOn hM hA.2.2.2.1)
  obtain ⟨v, hv, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, by simp⟩ hc
  obtain ⟨z, ez, hz⟩ := line_trace hM hA hv
  have hvM : (value (A.run v)).re < I.modulus := by rw [ez]; exact hz.2
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min hM (sub_pos.2 hvM))
  obtain ⟨B, b1, b2, b3⟩ := h2 s n (hn.trans_le (min_le_left _ _))
  have hlt : (value (A.run v)).re < lev I n := by
    have := hn.trans_le (min_le_right _ _); unfold lev; linarith
  refine ⟨n, B, ?_, b1, b2, b3, ?_⟩
  · unfold lev; exact sub_pos.2 (hn.trans_le (min_le_left _ _))
  rcases h3 s A B hA b1 with h4 | h4
  · exact h4
  · exfalso
    obtain ⟨T, hT, e⟩ := h4
    obtain ⟨w, hw, hwr⟩ := b2
    have h5 : A.run T = pt w := by rw [← hw, ← e, N31_6.finish_part]
    have h6 : (value (A.run T)).re ≤ (value (A.run v)).re := hmax hT
    rw [h5, value_pt, hwr] at h6
    exact absurd h6 (not_le.2 hlt)

/-- **Heights which a stopped line does not visit**: countably many. The proof is the one of `graph_off`. -/
theorem line_off (hp : p.good) (hI : I.marked) (s : Bool) {Q : Set ℝ} (hQ : Q.Countable) :
    ∀ᵐ h ∂I.gaussian p, ∀ A : Curve, A.Simple → I.follows p h s A → ∀ t ∈ Ioo (0:ℝ) 1, ∀ z ∈ Q, A.run t ≠ pt ((z : ℂ) * Complex.I) := by
  have hord : ordinary p.q := ⟨hp.1.1, hp.1.2.le⟩
  have hQ' : ((fun y : ℝ => -y) '' Q).Countable := hQ.image _
  have key : ∀ᵐ h ∂I.gaussian p, ∀ c ε x : ℚ, 0 < ε → 2 * (ε : ℝ) < min π I.modulus → |(x : ℝ) - c| < ε →
      (N79_1PosSta.edgeWord p I s c ε x).ready → (I.edgeLine p s c ε x h).Simple ∧ ∀ τ ∈ Ioo (0:ℝ) 1,
        (∃ z : ℂ, (I.edgeLine p s c ε x h).run τ = pt (-Complex.I * z) ∧ ‖z + (c : ℝ)‖ ≤ ε) ∧
          ∀ z ∈ Ioo (0:ℝ) 0 ∪ (fun y => -y) '' Q, (I.edgeLine p s c ε x h).run τ ≠ pt (-Complex.I * (z : ℝ)) := by
    simp only [ae_all_iff]
    intro c ε x h0 h2 h3 hW
    have a2 : ∀ᵐ L ∂chordal p.q (N79_1PosSta.edgeWord p I s c ε x), ∀ z ∈ (fun y : ℝ => -y) '' Q, z ≠ -(x : ℝ) → realPt (z - -(x : ℝ)) ∈ L.trace →
        L.finish = realPt (z - -(x : ℝ)) := by
      refine (ae_ball_iff hQ').2 fun z _ => ?_
      by_cases hz : z = -(x : ℝ)
      · exact Eventually.of_forall fun L h => absurd hz h
      · exact (N79_1RulMrk.ae_point hord hW (sub_ne_zero.2 hz)).mono fun L h _ => h
    refine N79_1RulMrk.edge_only hp hI (by exact_mod_cast h0) h2 h3 hW isOpen_Ioo hQ' ?_
    filter_upwards [a2] with L b2 z hz hne
    rcases hz with hz | hz
    · exact absurd (hz.1.trans hz.2) (lt_irrefl _)
    · exact b2 z hz hne
  filter_upwards [key] with h hh A hS hF t ht z hz e
  have hb : A.run t ∈ I.base := by rw [e]; exact ⟨_, by simp, rfl⟩
  obtain ⟨c, ε, y, a, b, h0, h2, h3, h4, hW, htb, hb1, hsub⟩ := hF.2 t ⟨ht.1.le, ht.2⟩ hb
  rcases h4 with ⟨h4, -⟩ | ⟨ha, hat, x, rfl⟩
  · exact ht.1.ne' h4
  obtain ⟨hS', hE⟩ := hh c ε x h0 h2 h3 hW
  obtain ⟨τ, hτ, eτ, -⟩ := N79_1Pos.time_in hS hS' ha.le hat htb hb1.le hsub
  obtain ⟨-, hoff⟩ := hE τ hτ
  refine hoff (-z) (.inr ⟨z, hz, rfl⟩) ?_
  rw [eτ, e]
  congr 1; push_cast; ring

end IGBlueprint.Lib.N79_1RulSty
