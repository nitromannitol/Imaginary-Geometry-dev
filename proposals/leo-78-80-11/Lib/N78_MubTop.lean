import IGBlueprint.Lib.N78_MubLoc
import IGBlueprint.Lib.N78_MuaTxt
import IGBlueprint.Lib.N78_MhdWrd
import IGBlueprint.Lib.N80_3FinClkInn

/-!
# Node 78.1, `means_exist`: `pair_harmonic` and `pair_harmonic_second`

The mean off both paths is harmonic (`IGBlueprint/QScratch/MeansFlowRoot.lean`, commit 43f34445, l. 144 and l. 149), from `HeldHarm p`. A held path
is the strip crossing of its own image in the region (`cross_self`), so `HeldHarm p` speaks about the domain off this image.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N78_Mub

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N78_Mhd
open IGBlueprint.E3 (HeldPath HeldCross heldValue inRegion heldDomain cellCorr)

variable {p : PairParameters} {I : AnnularCut} {A B : Curve} {second : Bool}

/-- What is needed of a held path. -/
theorem held_run (hI : I.marked) (hA : HeldPath I A second) : pole ∉ A.trace ∧ A.start = I.start (!second) ∧
    ContinuousOn (I.logPoint ∘ value) A.trace ∧ ∀ t ∈ Icc (0 : ℝ) 1, t < 1 → I.logPoint (value (A.run t)) ∈ I.outer.region := by
  obtain ⟨B, o⟩ := hA
  obtain ⟨-, -, ⟨y, P⟩, -⟩ := exists_seat hI o
  have hm : 0 < I.modulus := hI.2.2.2.1
  have q : A.start = I.start (!second) ∧ A.firstTime I.oneEdge = 1 := by
    cases second
    · exact ⟨(o.1 true).2.1, (o.1 true).2.2.2.2.1⟩
    · exact ⟨(o.1 false).2.1, (o.1 false).2.2.2.2.1⟩
  refine ⟨P.pole, q.1, ?_, fun t ht h1 => ?_⟩
  · refine (GrownStub.logPoint_cont I hm hI.2.2.2.2.1).comp (GrownStub.continuousOn_value.mono fun x hx h => P.pole (h ▸ hx)) ?_
    rintro _ ⟨t, ht, rfl⟩
    exact P.re t ht
  · obtain ⟨h2, h3⟩ := P.re t ht
    have h4 : (value (A.run t)).re ≠ I.modulus := fun h => by
      have h5 : A.firstTime I.oneEdge ≤ t :=
        csInf_le ⟨0, by rintro y (rfl | hy); exacts [zero_le_one, hy.1.1]⟩ (Or.inr ⟨ht, _, h, (P.run_pt ht).symm⟩)
      rw [q.2] at h5; linarith
    rcases h2.eq_or_lt with h5 | h5
    · have h6 : value (A.run t) = (((value (A.run t)).im : ℝ) : ℂ) * Complex.I := Complex.ext (by simp [← h5]) (by simp)
      rw [h6]; exact hI.2.1 (N80_3Fin.Clk.edge_fill hI _)
    · have h6 : value (A.run t) ∈ I.openStrip := ⟨h5, lt_of_le_of_ne h3 h4⟩
      rw [read_E hI h6]
      have h7 : N79_1PosSta.E I (value (A.run t)) ∈ pt ⁻¹' I.region := (N79_1PosSta.map_facts hI).2.2 ▸ mem_image_of_mem _ h6
      exact h7.1

/-- **A held path is the strip crossing of its image.** -/
theorem cross_self (hI : I.marked) (j : Bool) (hA : HeldPath I A (!j)) : HeldCross I j (A.map (I.logPoint ∘ value)) A := by
  obtain ⟨hp, hst, hc, hin⟩ := held_run hI hA
  rw [Bool.not_not] at hst
  set F := A.map (I.logPoint ∘ value) with hF
  have h0 : F.start = if j then I.logPoint (I.force * Complex.I) else I.stub.finish := by
    rw [hF, N53_2Fin.start_map_on hc, hst]
    cases j
    · exact hI.2.2.2.2.2.1
    · rfl
  have bdd : ∀ S : Set Sph, BddBelow (insert (1 : ℝ) {t ∈ unitInterval | F.run t ∈ S}) := fun S =>
    ⟨0, by rintro y (rfl | hy); exacts [zero_le_one, hy.1.1]⟩
  have t0 : F.firstTime {if j then I.logPoint (I.force * Complex.I) else I.stub.finish} = 0 :=
    le_antisymm (csInf_le (bdd _) (Or.inr ⟨left_mem_Icc.2 zero_le_one, h0⟩)) (N15_3G1Cut.firstTime_mem F _).1
  have ho : IsOpen I.outer.region := (N80_3Fin.Edg.ext_disk hI.1).1.2.1.1
  have cc : ContinuousOn ((I.logPoint ∘ value) ∘ A.run) (Icc 0 1) :=
    hc.comp (N17_2Window.continuous_run A).continuousOn fun u hu => ⟨u, hu, rfl⟩
  have t1 : F.firstTime (frontier I.outer.region) = 1 := by
    refine le_antisymm (N15_3G1Cut.firstTime_mem F _).2 (le_csInf ⟨1, Or.inl rfl⟩ ?_)
    rintro t (rfl | ⟨ht, h⟩)
    · exact le_rfl
    by_contra hlt
    obtain ⟨φ, k⟩ := N62_7Fin.exists_clocked cc
    obtain ⟨u, hu, rfl⟩ := k.surj ht
    have h2 : F.run (φ u) = I.logPoint (value (A.run u)) := k.run u hu
    have h3 : u < 1 := lt_of_le_of_ne hu.2 fun h => hlt (by rw [h, k.one])
    rw [h2, frontier, ho.interior_eq] at h
    exact h.2 (hin u hu h3)
  refine ⟨hA, ?_, hst⟩
  show F = F.part _ _
  rw [t0, t1, N1_1.part_zero_one]

/-- The domain off both paths is off the image of the held path. -/
theorem image_trace (hI : I.marked) (hA : HeldPath I A second) : (A.map (I.logPoint ∘ value)).trace = inRegion I A :=
  N53_2Fin.trace_map_on (held_run hI hA).2.2.1

/-- **The mean off both paths is harmonic**, from the harmonicity of the held value. -/
theorem pair_harm (hH : N78_Mua.HeldHarm p) (hI : I.marked) (j : Bool) (o : I.ordered (if !j then (A, B) else (B, A))) :
    Harmonic (pt ⁻¹' (I.region \ (inRegion I A ∪ inRegion I B)))
      (fun x => heldValue p I A (!j) x + cellCorr p I A (!j) B x) := fun x hx => by
  have hA : HeldPath I A (!j) := ⟨B, o⟩
  have h1 := hH I hI j _ A (cross_self hI j hA) I.outer x
    ⟨hx.1, fun h => hx.2 (Or.inl (by rw [← image_trace hI hA]; exact h))⟩
  exact h1.add (corr_harm (second := !j) hI o x hx)

/-- The same for one held path which has one value at each point (`N78_Mhd.ValueUnique`, only for this path). -/
theorem pair_harm_of (hI : I.marked) (o : I.ordered (if second then (A, B) else (B, A))) (hU : ValueUnique p I A second) :
    Harmonic (pt ⁻¹' (I.region \ (inRegion I A ∪ inRegion I B)))
      (fun x => heldValue p I A second x + cellCorr p I A second B x) := fun x hx =>
  (N78_Mua.held_harm hU hI ⟨B, o⟩ x ⟨hx.1, fun h => hx.2 (Or.inl h)⟩).add (corr_harm hI o x hx)

end IGBlueprint.Lib.N78_Mub

namespace IGBlueprint.E3

open IGBlueprint.Lib

variable (p : PairParameters)

/-- **`pair_harmonic`** (`MeansFlowRoot.lean`, l. 144): the mean read from the first path is harmonic off both paths. -/
theorem pair_harmonic (hH : N78_Mua.HeldHarm p) (hp : p.good) (I : AnnularCut) (hI : I.marked) (X : DirectedPair) (hX : I.ordered X)
    (h1 : pole ∉ X.1.trace) (h2 : pole ∉ X.2.trace) : Harmonic (pairDomain (I, X)) (pairValue p I false X) :=
  N78_Mub.pair_harm (A := X.1) (B := X.2) hH hI false hX

/-- **`pair_harmonic_second`** (`MeansFlowRoot.lean`, l. 149): the same, read from the second path. -/
theorem pair_harmonic_second (hH : N78_Mua.HeldHarm p) (hp : p.good) (I : AnnularCut) (hI : I.marked) (X : DirectedPair) (hX : I.ordered X)
    (h1 : pole ∉ X.1.trace) (h2 : pole ∉ X.2.trace) : Harmonic (pairDomain (I, X)) (pairValue p I true X) := by
  have h := N78_Mub.pair_harm (A := X.2) (B := X.1) hH hI true hX
  rw [union_comm] at h
  exact h

end IGBlueprint.E3
