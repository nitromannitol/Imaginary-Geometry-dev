import IGBlueprint.Lib.N78_MwdEnd
import IGBlueprint.Lib.N78_MhdLoc
import IGBlueprint.Lib.N78_LshFinCut
import IGBlueprint.Lib.N78_2Passes
import IGBlueprint.Lib.N62_7FinCrv
import IGBlueprint.Lib.N17_2Window
import IGBlueprint.Lib.N61_3FinPln
import IGBlueprint.Lib.N9_3_CapBank

/-!
# Node 78.1, `PastStep`: the gate is in the region

`base_stub`: the left edge of the strip is read on the stub. `read_outer`: a point of the closed strip off the outer edge is read in the outer region.
**`gate_mem`**: on a hit the gate is a point of the moving path in the region of the observation.
`arr`, `after_off`: the arrival of a path, and the rest of the path is off the region.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N78_Mxi
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.E3
open IGBlueprint.Lib.N78_Muf (Hit lensGate wOf deep_cut)
open IGBlueprint.Lib.N78_Mwd (firstTime_spec wOf_suc)

attribute [-instance] IGBlueprint.curveTopology

local notation "I" => unitInterval

theorem part_sub (c : Curve) {a b : ℝ} (ha : a ∈ unitInterval) (hb : b ∈ unitInterval) : (c.part a b).trace ⊆ c.trace := by
  have hc : ContinuousOn (fun s => c.run (a + (b - a) * s)) (Icc 0 1) := ((N17_2Window.continuous_run c).comp (by fun_prop)).continuousOn
  obtain ⟨φ, h⟩ := N62_7Fin.exists_clocked hc
  rw [show (c.part a b).trace = _ from h.trace]
  rintro _ ⟨s, hs, rfl⟩
  refine ⟨a + (b - a) * s, ⟨?_, ?_⟩, rfl⟩
  · nlinarith [mul_nonneg ha.1 (sub_nonneg.2 hs.2), mul_nonneg hb.1 hs.1]
  · nlinarith [mul_nonneg (sub_nonneg.2 ha.2) (sub_nonneg.2 hs.2), mul_nonneg (sub_nonneg.2 hb.2) hs.1]

theorem base_stub {J : AnnularCut} (hm : J.stubMark) (y : ℝ) : J.logPoint (y * Complex.I) ∈ J.stub.trace := by
  obtain ⟨m₁, m₂, ⟨-, -, -, h1⟩, ⟨-, -, -, h2⟩, -⟩ := hm
  have hpos := N78_LshFin.turn_pos
  set n : ℤ := ⌊(y - J.driver) / fullTurn⌋ with hn
  have a1 : (n : ℝ) * fullTurn ≤ y - J.driver := (le_div_iff₀ hpos).1 (Int.floor_le _)
  have a2 : y - J.driver < ((n : ℝ) + 1) * fullTurn := (div_lt_iff₀ hpos).1 (Int.lt_floor_add_one _)
  have e : J.logPoint (y * Complex.I) = J.logPoint (((y - n * fullTurn : ℝ) : ℂ) * Complex.I) := by
    rw [← N78_LshFin.logPoint_per J n (((y - n * fullTurn : ℝ) : ℂ) * Complex.I)]
    congr 1; push_cast; ring
  rw [e]
  rcases le_total (y - n * fullTurn) J.force with h | h
  · obtain ⟨b1, b2⟩ := h1 (y - n * fullTurn) ⟨by linarith, h⟩
    rw [b2]; exact ⟨_, b1, rfl⟩
  · obtain ⟨b1, b2⟩ := h2 (y - n * fullTurn) ⟨h, by linarith⟩
    rw [b2]; exact ⟨_, b1, rfl⟩

theorem read_outer {J : AnnularCut} (hJ : J.marked) (hm : J.stubMark) {z : ℂ} (h0 : 0 ≤ z.re) (h1 : z.re < J.modulus) :
    J.logPoint z ∈ J.outer.region := by
  rcases h0.eq_or_lt with h | h
  · have e : z = (z.im : ℂ) * Complex.I := Complex.ext (by simp [← h]) (by simp)
    rw [e]
    exact hJ.2.1 fun hc => connectedComponentIn_subset _ _ hc (base_stub hm _)
  · exact (N78_LshFin.logPoint_region hJ h h1).1

/-- The entrance of a last chamber is read on the moving path, in the outer region. -/
theorem enter_mem {J : AnnularCut} (hJ : J.marked) (hs : J.separated) (hm : J.stubMark) {A B M : Curve} {s : Bool}
    (o : J.ordered (if s then (A, B) else (B, A))) (hl : logCrossing J s M B) {D : Chamber} (hD : D ∈ J.disks A s)
    (hne : (closure D.U ∩ J.oneEdge).Nonempty) : J.logPoint (value D.enter) ∈ M.trace ∧ J.logPoint (value D.enter) ∈ J.outer.region := by
  obtain ⟨hB, hE⟩ := IGBlueprint.PassesProof.passes J hJ hs A B s o D hD hne
  have o' : J.ordered (if !s then (B, A) else (A, B)) := by cases s <;> exact o
  obtain ⟨-, -, ⟨y, P⟩, -⟩ := N78_Mhd.exists_seat hJ o'
  have hc : ContinuousOn (J.logPoint ∘ value) B.trace := by
    refine (N78_LshFin.logPoint_cont J hJ).comp (N9_3.continuousOn_value.mono fun s hs h => P.pole (h ▸ hs)) ?_
    rintro _ ⟨t, ht, rfl⟩
    exact P.re t ht
  constructor
  · have h1 : J.logPoint (value D.enter) ∈ (B.map (J.logPoint ∘ value)).trace := by
      rw [N61_3Fin.map_trace hc]; exact ⟨_, hB, rfl⟩
    rw [hl.1] at h1
    exact part_sub M (N77_4StubsSplit.firstTime_mem _ _) (N77_4StubsSplit.firstTime_mem _ _) h1
  · obtain ⟨t, ht, e⟩ := id hB
    have h1 := P.re t ht
    rw [e] at h1
    refine read_outer hJ hm h1.1 (h1.2.lt_of_ne fun h2 => hE ⟨value D.enter, h2, ?_⟩)
    obtain ⟨v, hv⟩ := OnePoint.ne_infty_iff_exists.1 (fun h3 : D.enter = pole => P.pole (h3 ▸ hB))
    rw [← hv]; rfl

variable {e : Exp} {δ : Decor} {u D : ℝ} {j : Bool} {k m : ℕ} {x : DirectedPair} {γ : Ray × Ray}

/-- **The gate is on the moving path and in the region.** -/
theorem gate_mem (h : Hit e δ u D j k m x γ) : lensGate (pr x j) m ∈ (pr x (!j)).trace ∧ lensGate (pr x j) m ∈ (obs e δ x γ).region := by
  have hs := h.1
  have hl := h.2.1
  obtain ⟨D₀, hD, hne, hg⟩ : ∃ D₀ ∈ (wOf e δ u D j x γ).1.disks (wOf e δ u D j x γ).2 (!j), (closure D₀.U ∩ (wOf e δ u D j x γ).1.oneEdge).Nonempty ∧
      (wOf e δ u D j x γ).1.logPoint (value D₀.enter) = lensGate (pr x j) m := h.2.2.2
  rw [wOf_suc hs _ rfl k hl.symm] at hD hne hg
  have hd : DeepCut u D (obs e δ x γ) x k := by have h := hs.2; rw [hl] at h; exact h
  obtain ⟨g0, -, -, g3, g4, g5, hB⟩ := deep_cut hd
  have hB := Classical.epsilon_spec hB
  set J := cut (obs e δ x γ) x (u - (k : ℝ))
  set B := Classical.epsilon (crossProp J x)
  obtain ⟨c1, -, -, c4, c5, -⟩ := hB
  have key := enter_mem (s := !j) (B := pr B (!j)) (M := pr x (!j)) g3 g4 g5 (by cases j <;> exact c1.1) (by cases j; exacts [c5, c4]) hD hne
  rw [← hg, ← g0]
  exact key

section Base

variable (hB : Base e x γ)
include hB

/-- Arrival of a path (as `N78_Mwd.Twin.arr`). -/
theorem arr (i : Bool) : arrive e x γ i ∈ I ∧ (pr x i).run (arrive e x γ i) = (E3.aux e x γ i).finish ∧
    (line e x γ i).trace = (E3.aux e x γ i).trace ∪ (pr x i).run '' Icc (arrive e x γ i) 1 := by
  obtain ⟨-, -, -, -, -, -, h7, -⟩ := hB
  obtain ⟨-, -, -, -, -, -, -, b8, -⟩ := h7 i
  obtain ⟨h1, h2, -⟩ := firstTime_spec b8
  refine ⟨h1, h2, ?_⟩
  have h1' : arrive e x γ i ∈ I := h1
  unfold line
  rw [N42_1JoinGeometry.trace_join, N47_3Fin.trace_part _ h1'.1 h1'.2 le_rfl]
  rw [N1_1J.part_start]; exact h2.symm

theorem inside (i : Bool) : ∀ t ∈ Ico 0 (arrive e x γ i), (pr x i).run t ∈ (obs e δ x γ).region := by
  obtain ⟨-, -, -, -, -, -, h7, -⟩ := hB
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, b12, -⟩ := h7 i
  exact fun t ht => b12 ⟨t, ht, rfl⟩

theorem after_off (i : Bool) : ∀ t ∈ Icc (arrive e x γ i) 1, (pr x i).run t ∉ (obs e δ x γ).region := fun t ht h =>
  N78_Mwd.Twin.off h i (by rw [(arr hB i).2.2]; exact Or.inr ⟨t, ht, rfl⟩)

theorem finish_off (i : Bool) : (E3.aux e x γ i).finish ∉ (obs e δ x γ).region := fun h =>
  N78_Mwd.Twin.off h i (by rw [(arr hB i).2.2]; exact Or.inl ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩)

/-- An auxiliary without its end is connected, off both paths, and its end is in its closure. -/
theorem aux_open (i : Bool) : IsPreconnected ((E3.aux e x γ i).run '' Ico 0 1) ∧
    Disjoint ((E3.aux e x γ i).run '' Ico 0 1) (x.1.trace ∪ x.2.trace) ∧ (E3.aux e x γ i).finish ∈ closure ((E3.aux e x γ i).run '' Ico 0 1) := by
  obtain ⟨-, -, -, -, -, -, h7, -⟩ := hB
  obtain ⟨-, -, -, ⟨σ, hσ, h1, h2⟩, -, -, -, -, b9, -⟩ := h7 i
  have hc := N17_2Window.continuous_run (E3.aux e x γ i)
  refine ⟨isPreconnected_Ico.image _ hc.continuousOn, b9.mono_left ?_, ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    refine ⟨⟨t, Ico_subset_Icc_self ht, rfl⟩, fun h => ?_⟩
    have h : (E3.aux e x γ i).run t = (E3.aux e x γ i).run 1 := h
    have hσ1 : (1 : ℝ) ∈ Icc σ 1 := ⟨hσ.2.le, le_rfl⟩
    rcases lt_or_ge t σ with h' | h'
    · exact disjoint_left.1 h2 ⟨t, ⟨ht.1, h'⟩, rfl⟩ (by rw [h]; exact ⟨1, hσ1, rfl⟩)
    · exact ht.2.ne (h1 ⟨h', ht.2.le⟩ hσ1 h)
  · have h3 : (1 : ℝ) ∈ closure (Ico (0 : ℝ) 1) := by rw [closure_Ico zero_ne_one]; exact ⟨zero_le_one, le_rfl⟩
    exact hc.continuousAt.continuousWithinAt.mem_closure_image h3

end Base

end IGBlueprint.Lib.N78_Mxi
