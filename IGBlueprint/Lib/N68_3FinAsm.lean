import IGBlueprint.Lib.N68_3FinCel
import IGBlueprint.Lib.N68_3FinInn
import IGBlueprint.Lib.N68_3FinIdx
import IGBlueprint.Lib.N68_3FinFst
import IGBlueprint.Lib.N68_3FinMis
import IGBlueprint.Lib.N68_3FinEas
import IGBlueprint.Lib.N68_3FinLow
import IGBlueprint.Lib.N68_3FinFlp
import IGBlueprint.Lib.N67_2Fin
import IGBlueprint.Lib.N67_1FinAsm
import IGBlueprint.Lib.N51_1Fin

/-!
# Node 68.3: the almost sure assembly

`Inp R`: the inputs. `pnt_ae`: the facts on one target. `sit_ae`: almost surely the record `Sit` holds for all seeds of a list. `both_ae`: the order at almost every field, for the
word and for its complement (`order_of` with the proved steps). `statement_of`: the statement from the inputs.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N68_3Fin

open IGBlueprint IGBlueprint.Lib

/-- **The inputs**, for the filling `R` of the rooted words. -/
structure Inp (R : Rooting) : Prop where
  h35 : N36_2Fin.Open35_3
  h51 : Open51_3 R
  h64 : N64_5Fin.Statement
  h47 : N67_2Fin.Open64_7 R
  h66 : N56_9Fin.Used66_3
  hB : N67_1Fin.BankMatch
  hR : N65_4Fin.RideStep
  h67 : N56_9Fin.Open67_1
  h25 : N43_2Fin.R25.Repaired25_6

variable {R : Rooting} {K : ℝ} {w : Word} {u : ℂ} {g : HField} {e : BoundaryList} {z : SeedList}

/-- The facts on one target. -/
structure Pnt (R : Rooting) (K : ℝ) (w : Word) (g : HField) (u : ℂ) : Prop where
  shape : properShape K w u g (geometricBanks K w u g)
  stop : stoppingLaw K w u g
  swap : stopsExchange K w u g
  away : pole ∉ coverIn u '' (geometricBanks K w u g).rim
  base : N64_5Fin.Base (fusedAt K w g u)
  glue : N64_5Fin.glue (fusedAt K w g u)
  past : N67_2Fin.rootedPast R (fusedAt K w g u)

theorem Pnt.pole_arm (h : Pnt R K w g u) (s : Side) : pole ∉ (stoppedArm K w u g s).trace := fun hm => h.away <| by
  have hu := h.base.good.pos
  obtain ⟨t, ht, -, e⟩ := (h.stop s).2.2
  have hB := N56_9Fin.ban_of h.shape hu s
  rw [← e, N67_1Fin.trace_map' (hB.cont.mono (N67_1Fin.part_sub le_rfl ht.1.le ht.2.le))] at hm
  obtain ⟨x, hx, e'⟩ := hm
  refine ⟨x, ?_, e'⟩
  have hx' := N67_1Fin.part_sub le_rfl ht.1.le ht.2.le hx
  cases s; exacts [Or.inl hx', Or.inr hx']

theorem pnt_ae (h : Inp R) (hK : narrow K) (hw : w.stoppedProfile K) (hu : u ∈ H) : ∀ᵐ g ∂w.field K, Pnt R K w g u := by
  have hb := N56_9Fin.branching_of hK.1 hw
  filter_upwards [(h.h66 K w u hK hb hu).1.2.2, (h.h67 K w u hK hw hu).2.2, N68_2Fin.poleStep h.h35 K w u hK hw hu,
    N67_2Fin.base_ae h.h35 h.h64 h.h66 hK hb hu, h.h64 K w u hK hb hu, h.h47 K w u hK hb hu] with g g1 g2 g3 g4 g5 g6
  exact ⟨g1.1, g2.1, g2.2, g3 g1.1, g4, g5, g6⟩

theorem exch_point (hu : u ∈ H) : localCoord exchange u = -u⁻¹ := by
  show value (exchange (pt u)) = _
  rw [N33_1Fin.exchange_pt (N67_1Fin.h_ne hu)]; rfl

theorem first_ae (h : Inp R) (hK : narrow K) (hw : w.stoppedProfile K) (hu : u ∈ H) : ∀ᵐ g ∂w.field K, Pnt R K w g u →
    (∀ s, pt 0 ∉ (stoppedArm K w u g s).trace) → First K w u g := by
  have hb := N56_9Fin.branching_of hK.1 hw
  obtain ⟨z, hz⟩ := N60_1Fin.exists_dense
  filter_upwards [h.hB K w u hK hb hu, h.hR K w u hK hb hu z hz, N67_1Fin.rays_ae h.h25 hK (N56_9Fin.twoEnded_of hw) hz] with g g1 g2 g3 g4 g5
  exact first_of hu g4.shape g4.stop g3 g1 g2 g5 g4.away

/-- **The places of the fusions in the tree**, from 35.3. This is `N51_3Fin.cel_ae`, whose proof also takes 49.2 through the full 51.1, without this input. -/
theorem cel_ae (h35 : N36_2Fin.Open35_3) (hK : narrow K) (hw : w.twoEnded K) (he : e.good) (hz : inHalf z) :
    ∀ᵐ g ∂w.field K, N51_3Fin.Cel K w g e z := by
  have hb := N51_3Fin.two_branching hK.1 hw
  have h1 := N51_1Fin.area_ae h35 N51_1Fin.treeStep N51_1Fin.areaStep N51_1Fin.treeMeas hK hb he
  have h3 : ∀ᵐ g ∂w.field K, ∀ v ∈ range e, v ≠ pt 0 → N51_3Fin.Pops (targetBranch K w v g) v :=
    (ae_ball_iff (countable_range e)).2 fun v hv => by
      by_cases h : v = pt 0
      · exact ae_of_all _ fun _ h' => absurd h h'
      · filter_upwards [N51_3Fin.branch_pops hK hw (he.1 hv) h] with g hg _ using hg
  have h4 := ae_all_iff.2 fun i => N51_1Fin.Tre.list_ae h35 hK hb he (N51_3Fin.mem_dense hz.1 i)
  have h5 := ae_all_iff.2 fun i => ae_all_iff.2 fun j => N51_1Fin.sameStep h35 K w hK hb (z i) (N51_3Fin.mem_dense hz.1 i) (z j) (N51_3Fin.mem_dense hz.1 j)
  have h6 := ae_all_iff.2 fun i => ae_all_iff.2 fun j => N51_1Fin.cell_of_past h35 hK hb (N51_3Fin.mem_dense hz.1 i) (N51_3Fin.mem_dense hz.1 j)
  filter_upwards [h1, h3, h4, h5, h6, N67_1Fin.tree_ae h35 hK hw he] with g a1 a3 a4 a5 a6 a7
  refine ⟨fun i => (a4 i).1, fun i m => (a4 i).2 m, fun i j => ⟨fun h => ?_, fun h => ?_⟩, a3, a7, a1⟩
  · exact a6 i j h
  · refine (a5 i j ?_).2.1
    have := (a4 j).1.mem
    show pt (z j) ∈ Fusion.cell (fusedAt K w g (z i))
    rw [h]; exact this

/-- **The situation at almost every field.** -/
theorem sit_ae (h : Inp R) (hK : narrow K) (hw : w.stoppedProfile K) (he : e.good) (hz : inHalf z) : ∀ᵐ g ∂w.field K,
    (∀ i, Pnt R K w g (z i)) → (∀ i s, pt 0 ∉ (stoppedArm K w (z i) g s).trace) → Sit R K w g e z (treeFill R K w g) := by
  have hb := N56_9Fin.branching_of hK.1 hw
  have h2 := N56_9Fin.twoEnded_of hw
  have hzH : ∀ i, z i ∈ H := fun i => hz.1.1 (mem_range_self i)
  obtain ⟨⟨⟨-, -, -, -, hdense⟩, -⟩, hins⟩ := h.h51 K w hK h2
  have hmiss : ∀ᵐ g ∂w.field K, ∀ i j, i ≠ j → pt (z i) ∉ (targetBranch K w (pt (z j)) g).trace := by
    refine ae_all_iff.2 fun i => ae_all_iff.2 fun j => ?_
    by_cases hij : i = j
    · exact ae_of_all _ fun g h' => absurd hij h'
    · exact (miss_seed h.h35 hK hb (hzH j) (hzH i) fun e' => hij (hz.2 e')).mono fun g hg _ => hg
  filter_upwards [hins e he z hz, cel_ae h.h35 hK h2 he hz, hdense z hz, hmiss,
    ae_all_iff.2 fun i => first_ae h hK hw (hzH i)] with g g1 g2 g3 g4 g5 p p'
  exact ⟨hz, he, g1, g2, g3, fun i => (p i).base.good, fun i => (p i).shape, fun i => (p i).stop, fun i => (p i).away, fun i => g5 i (p i) (p' i),
    fun i => (p i).base, fun i => (p i).glue, fun i => (p i).past,
    fun i j hij => ⟨fun hm => g4 i j hij (rim_branch (hzH j) (p j).shape hm), g4 i j hij⟩⟩

/-- The two situations at almost every field, for the word and for its complement. -/
theorem pair_ae (h : Inp R) (hK : narrow K) (hw : w.stoppedProfile K) (hz : inHalf z) : ∀ᵐ g ∂w.field K, ∃ e e', Sit R K w g e z (treeFill R K w g) ∧
    Sit R K (w.complement K) (exchangeSigned K g) e' (fun i => localCoord exchange (z i)) (treeFill R K (w.complement K) (exchangeSigned K g)) ∧
    (∀ i, stopsExchange K w (z i) g) ∧
    ∀ i s, pole ∉ (stoppedArm K (w.complement K) (localCoord exchange (z i)) (exchangeSigned K g) s).trace := by
  have hzH : ∀ i, z i ∈ H := fun i => hz.1.1 (mem_range_self i)
  obtain ⟨hw', ⟨hm, hl⟩, -⟩ := h.h67 K w (z 0) hK hw (hzH 0)
  have ez : (fun i => localCoord exchange (z i)) = fun i => -(z i)⁻¹ := funext fun i => exch_point (hzH i)
  have hz' : inHalf fun i => localCoord exchange (z i) := by rw [ez]; exact N48_2Fin.inHalf_inv hz
  obtain ⟨e, he⟩ := N51_3Fin.exists_good
  have hcc : ∀ᵐ g ∂w.field K, ∀ i, Pnt R K (w.complement K) (exchangeSigned K g) (localCoord exchange (z i)) := by
    have := ae_all_iff.2 fun i => pnt_ae (R := R) h hK hw' (hz'.1.1 (mem_range_self i))
    rw [← hl] at this
    exact ae_of_ae_map hm this
  have hss := sit_ae (R := R) h hK hw' he hz'
  rw [← hl] at hss
  filter_upwards [ae_all_iff.2 fun i => pnt_ae (R := R) h hK hw (hzH i), hcc, sit_ae h hK hw he hz, ae_of_ae_map hm hss] with g g1 g2 g3 g4
  refine ⟨e, e, g3 g1 fun i s hm => (g2 i).pole_arm s.opp ?_, g4 g2 fun i s hm => ?_, fun i => (g1 i).swap, fun i s => (g2 i).pole_arm s⟩
  · rw [(g1 i).swap s, N67_1Fin.trace_map' N67_1Fin.ex_cont.continuousOn]
    exact ⟨_, hm, N17_2Ends.exchange_pt_zero⟩
  · have h1 := (g1 i).swap s.opp
    rw [N9_4Fin.opp_opp'] at h1
    rw [h1, N67_1Fin.trace_map' N67_1Fin.ex_cont.continuousOn] at hm
    obtain ⟨x, hx, e'⟩ := hm
    refine (g1 i).pole_arm s.opp ?_
    rwa [← N10_8Fin.exch_eq_zero.1 e']

/-- **68.3 from the inputs**, for a choice `R` of the rooted fillings. -/
theorem statement_of (h : Inp R) : Statement R := by
  intro K w hK hw
  have h2 := N56_9Fin.twoEnded_of hw
  obtain ⟨hw', hlaw, -⟩ := h.h67 K w Complex.I hK hw N65_2Fin.I_mem
  have hj := (h.h51 K w hK h2).1
  have hj' := (h.h51 K (w.complement K) hK (N56_9Fin.twoEnded_of hw')).1
  have horder : ∀ z, inHalf z → ∀ᵐ g ∂w.field K, ∀ i j, i ≠ j → ((treeFill R K w g).visitOrder z i j ↔ stoppedPrecedes K w g (z i) (z j)) ∧
      ((treeFill R K (w.complement K) (exchangeSigned K g)).visitOrder (fun i => localCoord exchange (z i)) i j ↔ (treeFill R K w g).visitOrder z j i) := fun z hz => by
    filter_upwards [pair_ae h hK hw hz] with g ⟨e, e', s1, s2, s3, s4⟩ i j hij
    exact order_of closeStep lowerStep flipStep cellStep innerStep collarStep hK s1 s2 s3 s4 hij
  have hfill : stoppedFilling K w (treeFill R K w) := ⟨hj, fun z hz => (horder z hz).mono fun g hg i j hij => (hg i j hij).1⟩
  refine ⟨hfill, fun G hG => ?_, hlaw, ?_⟩
  · refine sameStep K w G _ hK hw hG.1 hj fun z hz => ?_
    filter_upwards [hG.2 z hz, hfill.2 z hz] with g g1 g2 i j hij using (g1 i j hij).trans (g2 i j hij).symm
  · obtain ⟨z, hz⟩ := N49_2Fin.exists_inHalf
    have hzH : ∀ i, z i ∈ H := fun i => hz.1.1 (mem_range_self i)
    have ez : (fun i => localCoord exchange (z i)) = fun i => -(z i)⁻¹ := funext fun i => exch_point (hzH i)
    have hz' : inHalf fun i => localCoord exchange (z i) := by rw [ez]; exact N48_2Fin.inHalf_inv hz
    have hd' := hj'.1.2.2.2.2 _ hz'
    rw [← hlaw.2] at hd'
    filter_upwards [horder z hz, hj.1.2.2.1, hj.1.2.2.2.2 z hz, ae_of_ae_map hlaw.1 hd'] with g g1 g2 g3 g4
    exact rev_eq g2 hz g3 g4 fun i j hij => (g1 i j hij).2

end IGBlueprint.Lib.N68_3Fin
