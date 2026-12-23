import IGBlueprint.Lib.N78_SlnFinTai
import IGBlueprint.Lib.N77_5RayMeas

/-!
# Node 78.1, `OuterSuffix`: the assembly, free of the names of the open piece

`cfg_of`: the stub of capacity `s` of a curve with the stub geometry is a `Cfg`. `suffix`: the tail of the second path after the access.
-/

set_option autoImplicit false
noncomputable section

attribute [-instance] IGBlueprint.curveTopology

open Set Filter Topology

namespace IGBlueprint.Lib.N78_SlnFin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_5Fin (lineArc lt pk)
open IGBlueprint.Lib.N77_5Second (Triple Span pl gap)
open IGBlueprint.Lib.N77_5FinFst.Len (ex ex_mid ex_zero ex_one inner Clk exists_clk)

local notation "I" => unitInterval

theorem cfg_of {A B : Curve} {a b : Passage} (hg : stubGeometry A) (ho : orderedLifts a b (A, B)) (s : ℝ) :
    ∃ τ, Cfg A a b (orderedPrefix A s) τ ∧ orderedPrefix A s = N11_1FinFin.upTo (ex a) τ := by
  obtain ⟨T, hT⟩ := N77_5RayMeas.prefix_nonempty hg s
  obtain ⟨t1, t2, t3⟩ := N77_5Second.triple_of ho
  obtain ⟨φ, ψ, hc⟩ := exists_clk ho.1
  have hc : Clk A a φ ψ := hc
  have e : orderedPrefix A s = A.part 0 T := hT.2.symm
  have htr : (orderedPrefix A s).trace = A.run '' Icc 0 T := by
    rw [e]; exact N15_1.trace_part A le_rfl hT.1.1 hT.1.2
  have hτ := hc.mψ hT.1
  have h0 : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
  have hst : (orderedPrefix A s).trace = ex a '' Icc 0 (ψ T) := by
    rw [htr]
    ext w
    constructor
    · rintro ⟨u, hu, rfl⟩
      have huI : u ∈ I := ⟨hu.1, hu.2.trans hT.1.2⟩
      refine ⟨ψ u, ⟨(hc.mψ huI).1, ?_⟩, by rw [← hc.run _ (hc.mψ huI), hc.φψ u huI]⟩
      rw [← hc.mono.le_iff_le (hc.mψ huI) hτ, hc.φψ u huI, hc.φψ T hT.1]; exact hu.2
    · rintro ⟨x, hx, rfl⟩
      have hxI : x ∈ I := ⟨hx.1, hx.2.trans hτ.2⟩
      refine ⟨φ x, ⟨(hc.mφ hxI).1, ?_⟩, hc.run x hxI⟩
      rw [← hc.φψ T hT.1]; exact hc.mono.monotoneOn hxI hτ hx.2
  have hcT : (coordinateRay A).capTime A s ≤ T := csInf_le ⟨0, fun v hv => hv.1.1⟩ hT
  have hsub := hg.2.2.1 s
  refine ⟨ψ T, ⟨t1, t2, t3, (N77_2Fin.cuts_of_ordered ho).1, ?_, hτ, hst, ?_, fun hp => ?_⟩, ?_⟩
  · ext w
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨ψ u, hc.mψ hu, by rw [← hc.run _ (hc.mψ hu), hc.φψ u hu]⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨φ x, hc.mφ hx, hc.run x hx⟩
  · rintro _ ⟨u, hu, rfl⟩
    by_cases h : u ≤ (coordinateRay A).capTime A s
    · left
      rw [htr]; exact ⟨u, ⟨hu.1, h.trans hcT⟩, rfl⟩
    · right
      exact hsub ⟨u, ⟨(not_le.1 h).le, hu.2⟩, rfl⟩
  · have h1 := hsub ⟨1, ⟨hcT.trans hT.1.2, le_rfl⟩, rfl⟩
    have h2 : connectedComponentIn ((coordinateRay A).prefixTo s).traceᶜ pole = ∅ :=
      connectedComponentIn_eq_empty fun hn => hn hp
    rw [closedExterior, h2, closure_empty] at h1
    exact h1
  · have hsubI : Icc 0 (ψ T) ⊆ I := Icc_subset_Icc_right hτ.2
    rw [e, N11_1FinFin.upTo_clock (F := ex a) (G := A.run) (φ := φ) hτ.1 hc.zero (hc.φψ T hT.1) (hc.mono.monotoneOn.mono hsubI)
      (hc.cφ.mono hsubI) (N17_2Window.continuous_run A).continuousOn fun x hx => (hc.run x (hsubI hx)).symm]
    exact N1_2.ofFun_congr fun x _ => by simp

theorem suffix {A B S : Curve} {a b : Passage} {τ : ℝ} {K : Set ℕ} {L : ℕ → Lens} (F : Fam a b K L) (h : Cfg A a b S τ)
    (hB : b.lifts B) : ∃ σ : ℝ, 0 ≤ σ ∧ σ < 1 ∧
      B.part (sSup {t | t ∈ I ∧ B.run t ∈ interior (connectedComponentIn S.traceᶜ pole)ᶜ}) 1 =
        (b.packedLine.part σ 1).map expPacked ∧
      (b.packedLine.part σ 1).finish = pt 1 ∧
      (b.packedLine.part σ 1).trace =
        closure (⋃ m ∈ K \ {m | Fc S m}, (b.packedLine.between (L m).entry (L m).exit).trace) := by
  obtain ⟨σ, s0, s1, s2, s3, s4⟩ := F.exists_sigma h
  have G : Sig S b K L σ := ⟨s0, s1, s2, s3, s4⟩
  obtain ⟨φ, ψ, hc⟩ := exists_clk hB
  obtain ⟨ω, P⟩ := N29_5Fin.packed_par (pl h.tri.hb)
  have hσ : σ ∈ I := ⟨s0, s1.le⟩
  have h1 : (1 : ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
  have hω : ω σ < 1 := by rw [← P.one]; exact P.mono hσ h1 s1
  have hrun : ContinuousOn b.packedLine.run I := (N17_2Window.continuous_run _).continuousOn
  refine ⟨ω σ, (P.mem σ hσ).1, hω, ?_, ?_, ?_⟩
  · rw [G.access F h hc]
    exact tail_curve hc P hσ
  · rw [N1_1J.part_finish, ← P.one, P.run 1 h1, N29_5Fin.lineArc_one]
  · rw [N15_1.trace_part _ (P.mem σ hσ).1 hω.le le_rfl, ← G.trace F h]
    have := P.image hσ h1
    rwa [P.one] at this

end IGBlueprint.Lib.N78_SlnFin
