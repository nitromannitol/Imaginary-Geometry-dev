import IGBlueprint.Lib.N78_RcvArc
import IGBlueprint.Lib.N78_RcvGood

/-!
# Node 78.1, `JoinBackStep`, 4: the receiver runs along its arc

`recv_times`: over an interval of angles of `receiverSet` the boundary of the region runs along the arc of the line, with one strictly monotone time. `recv_between`: the angles between two angles
have times between the two times.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N78_Mzr
open IGBlueprint IGBlueprint.Lib IGBlueprint.E3

attribute [-instance] IGBlueprint.curveTopology

theorem recv_times (e : Exp) (x : DirectedPair) (γ : Ray × Ray) (hB : Base e x γ) (i : Bool) {A B : ℝ}
    (hs : Ioo A B ⊆ Datum.receiverSet e (line e x γ false, line e x γ true) i) : ∃ T : ℝ → ℝ,
      (∀ y ∈ Ioo A B, T y ∈ e.arc i ∧ (Datum.lineOf (line e x γ false, line e x γ true) i).run (T y) = Datum.edge e (line e x γ false, line e x γ true) y) ∧
        (StrictMonoOn T (Ioo A B) ∨ StrictAntiOn T (Ioo A B)) := by
  have hS := side_setting e x γ hB i
  set m := (line e x γ false, line e x γ true) with hm
  have hS : E4Side.Setting (Datum.bare e m).diskChart (Datum.bare e m).region (Datum.lineOf m i) (Datum.lineOf m (!i)).trace ((e.2.2.2.2 i).1 : ℝ) ((e.2.2.2.2 i).2 : ℝ) := hS
  have h1 : ∀ y ∈ Ioo A B, ∃ t ∈ e.arc i, (Datum.lineOf m i).run t = Datum.edge e m y := fun y hy => (hs hy).1
  choose! T hT hT' using h1
  have huni : ∀ {y τ : ℝ}, y ∈ Ioo A B → τ ∈ Icc (0:ℝ) 1 → (Datum.lineOf m i).run τ = Datum.edge e m y → τ = T y := fun {y τ} hy hτ e1 =>
    hS.free _ (hT y hy) τ hτ (e1.trans (hT' y hy).symm)
  have hcont : ContinuousOn T (Ioo A B) := fun y hy => by
    obtain ⟨δ, hδ, τ, hc, hτ⟩ := E4Side.param hS (y0 := y) (hT y hy) (hT' y hy).symm
    have hn : Ioo (y - δ) (y + δ) ∈ 𝓝 y := Ioo_mem_nhds (by linarith) (by linarith)
    refine ((hc.continuousAt hn).congr ?_).continuousWithinAt
    filter_upwards [hn, Ioo_mem_nhds hy.1 hy.2] with w h1 h2
    exact huni h2 ⟨hS.α0.le.trans (hτ w h1).1.1.le, (hτ w h1).1.2.le.trans hS.β1.le⟩ (hτ w h1).2
  have shrink : ∀ y ∈ Ioo A B, ∀ ε > 0, ∃ ε' > 0, Ioo (y - ε') (y + ε') ⊆ Ioo (y - ε) (y + ε) ∩ Ioo A B := fun y hy ε hε => by
    refine ⟨min ε (min (y - A) (B - y)), lt_min hε (lt_min (by linarith [hy.1]) (by linarith [hy.2])), fun w hw => ?_⟩
    have a1 := min_le_left ε (min (y - A) (B - y))
    have a2 := (min_le_right ε (min (y - A) (B - y))).trans (min_le_left _ _)
    have a3 := (min_le_right ε (min (y - A) (B - y))).trans (min_le_right _ _)
    exact ⟨⟨by linarith [hw.1], by linarith [hw.2]⟩, by linarith [hw.1], by linarith [hw.2]⟩
  refine ⟨T, fun y hy => ⟨hT y hy, hT' y hy⟩, ?_⟩
  by_cases hσ : e.side false = true
  · right
    have key : StrictMonoOn (fun y => -T y) (Ioo A B) := by
      refine E4Side.strictMonoOn_of_local ordConnected_Ioo hcont.neg fun y hy => ?_
      have h2 := (hs hy).2
      rw [hσ] at h2
      obtain ⟨ε, hε, τ, hd, hτ⟩ : Datum.RunsDown e m i y := by simpa using h2
      obtain ⟨ε', h0, hsub⟩ := shrink y hy ε hε
      refine ⟨ε', h0, fun w hw w' hw' h => ?_⟩
      obtain ⟨a1, a2⟩ := hsub hw
      obtain ⟨b1, b2⟩ := hsub hw'
      have h3 := hd a1 b1 h
      rw [huni a2 (Ico_subset_Icc_self (hτ w a1).1) (hτ w a1).2, huni b2 (Ico_subset_Icc_self (hτ w' b1).1) (hτ w' b1).2] at h3
      show -T w < -T w'
      linarith
    intro w hw w' hw' h
    have := key hw hw' h
    simp only at this
    linarith
  · left
    refine E4Side.strictMonoOn_of_local ordConnected_Ioo hcont fun y hy => ?_
    have h2 := (hs hy).2
    obtain ⟨ε, hε, τ, hd, hτ⟩ : Datum.RunsUp e m i y := by simpa [hσ] using h2
    obtain ⟨ε', h0, hsub⟩ := shrink y hy ε hε
    refine ⟨ε', h0, fun w hw w' hw' h => ?_⟩
    obtain ⟨a1, a2⟩ := hsub hw
    obtain ⟨b1, b2⟩ := hsub hw'
    have h3 := hd a1 b1 h
    rwa [huni a2 (Ico_subset_Icc_self (hτ w a1).1) (hτ w a1).2, huni b2 (Ico_subset_Icc_self (hτ w' b1).1) (hτ w' b1).2] at h3

theorem mono_between {T : ℝ → ℝ} {S : Set ℝ} (hS : OrdConnected S) (h : StrictMonoOn T S ∨ StrictAntiOn T S) {a b c : ℝ} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ uIcc a b) :
    T c ∈ uIcc (T a) (T b) := by
  have hcS : c ∈ S := hS.uIcc_subset ha hb hc
  rcases mem_uIcc.1 hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases h with h | h
  · exact mem_uIcc.2 (Or.inl ⟨h.monotoneOn ha hcS h1, h.monotoneOn hcS hb h2⟩)
  · exact mem_uIcc.2 (Or.inr ⟨h.antitoneOn hcS hb h2, h.antitoneOn ha hcS h1⟩)
  · exact mem_uIcc.2 (Or.inr ⟨h.monotoneOn hb hcS h1, h.monotoneOn hcS ha h2⟩)
  · exact mem_uIcc.2 (Or.inl ⟨h.antitoneOn hcS ha h2, h.antitoneOn hb hcS h1⟩)

/-- The receivers of an outcome with the true marks. -/
theorem receivers_eq {p : PairParameters} {e : Exp} {δ : Decor} {x : DirectedPair} {γ : Ray × Ray}
    (hδ : δ e (line e x γ false, line e x γ true) = Datum.trueDec p e (line e x γ false, line e x γ true)) (i : Bool) :
    (obs e δ x γ).receivers i = Ioo (Datum.receiverEnds e (line e x γ false, line e x γ true) i).1 (Datum.receiverEnds e (line e x γ false, line e x γ true) i).2 := by
  have hE : (obs e δ x γ).receiverEnds = Datum.receiverEnds e (line e x γ false, line e x γ true) :=
    show (δ e (line e x γ false, line e x γ true)).1 = _ by rw [hδ]; rfl
  unfold OuterObservation.receivers
  rw [hE]

end IGBlueprint.Lib.N78_Mzr
