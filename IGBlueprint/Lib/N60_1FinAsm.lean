import IGBlueprint.Lib.N60_1FinScrMap
import IGBlueprint.Lib.N60_1FinClp
import IGBlueprint.Lib.N60_1FinEnd
import IGBlueprint.Lib.N60_1FinEar
import IGBlueprint.Lib.N60_1FinNst
import IGBlueprint.Lib.N60_1FinCel
import IGBlueprint.Lib.N51_1FinTreGeo
import IGBlueprint.Lib.N51_1FinTreCha
import IGBlueprint.Lib.N47_2FinOff
import IGBlueprint.Lib.N47_2FinSli
import IGBlueprint.Lib.N28_2FinTwoB

/-!
# Node 60.1: the assembly

`statement_of`: 60.1 from 35.3 and 47.2. The six steps are proved in the files imported here.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N60_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N51_1Fin.Tre (Cut cut_ae split_ae atPoint_sub atPoint_anti pt_closure frontier_ne)

variable {K : ℝ} {w : Word} {u : ℂ}

theorem half_open : IsOpen (half : Set Sph) := OnePoint.isOpenMap_coe _ QuantumZipper.isOpen_H

theorem cell_open (d : Fusion) : IsOpen (Fusion.cell d) := (half_open.sdiff (N9_8.isClosed_trace (Fusion.past d))).connectedComponentIn

theorem cell_sub (d : Fusion) : Fusion.cell d ⊆ half \ (Fusion.past d).trace := connectedComponentIn_subset _ _

/-- A fixed boundary point outside a countable set is almost surely not on the boundary of the cell. -/
theorem point_off (h35 : Open35_3) (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) :
    ∀ᵐ x : ℝ, ∀ᵐ g ∂w.field K, realPt x ∉ closure (Fusion.cell (fusedAt K w g u)) := by
  have hex : ∀ e : {e : ℚ // (e : ℝ) ≠ 0}, ∃ N : Set ℝ, N.Countable ∧ ∀ x ∉ N, ∀ᵐ g ∂w.field K,
      Screened (targetBranch K w (realPt (e.1 : ℝ)) g) x (realPt (e.1 : ℝ)) := fun e => screenStep h35 K w hK hw e.1 e.2
  choose N hN hN' using hex
  have hNc : (⋃ e, N e).Countable := countable_iUnion hN
  filter_upwards [(hNc.ae_notMem volume : ∀ᵐ x : ℝ, x ∉ ⋃ e, N e)] with x hx
  have hx' : ∀ e, x ∉ N e := fun e h => hx (mem_iUnion.2 ⟨e, h⟩)
  have hfr : ∀ e : {e : ℚ // (e : ℝ) ≠ 0}, realPt (e.1 : ℝ) ∈ frontier half := fun e => N17_2Far.pt_real_mem _
  filter_upwards [cut_ae h35 hK hw hu, ae_all_iff.2 fun e => hN' e x (hx' e), ae_all_iff.2 fun e : {e : ℚ // (e : ℝ) ≠ 0} =>
    split_ae h35 hK hw (frontier_subset_closure (hfr e)) (pt_closure hu) (frontier_ne (hfr e) hu)] with g ⟨hR, hV, hC⟩ hS hA hcl
  have hP : (Fusion.past (fusedAt K w g u)).trace ⊆ closure half :=
    (N49_3Fin.cut_side hR.whole hR.gen hu (Fusion.time (fusedAt K w g u))).2
  set P := Fusion.past (fusedAt K w g u) with hPdef
  have hfx : realPt x ∈ frontier half := N17_2Far.pt_real_mem x
  have hmem : realPt x ∈ P.trace := by
    by_contra hn
    exact hC.no ⟨realPt x, ⟨hfx, hn⟩, hcl⟩
  have hnt : P.Nontrivial := by
    by_contra hn
    rw [Curve.Nontrivial, not_nontrivial_iff] at hn
    refine hC.len.ne' ?_
    refine N6_2.clock_eq_zero_of_const fun v _ => ?_
    exact hn (N17_2Chart.rep_mem_trace P v) (N17_2Chart.rep_mem_trace P 0)
  have hstr : ∀ B : Curve, B.StrictPrefix P → pt u ∈ B.atPoint u ∧ B.collarAt (B.atPoint u) := fun B hB =>
    ⟨atPoint_anti (N49_3Fin.trace_prefix hB.1) u hC.mem, hC.yes B hB⟩
  have hear := earlyStep P (targetBranch K w (pt u) g) (fun e => targetBranch K w (realPt e) g) u x hu hnt hP hC.pre hstr hC.mem
    fun e h0 _ => ⟨hA ⟨e, h0⟩, hS ⟨e, h0⟩⟩
  obtain ⟨s, hs, hsx⟩ := hmem
  by_cases hfirst : ∀ t ∈ Ico (0 : ℝ) 1, P.run t ≠ realPt x
  · have hs1 : s = 1 := by
      by_contra h
      exact hfirst s ⟨hs.1, lt_of_le_of_ne hs.2 h⟩ hsx
    refine hC.no (endStep P x (P.atPoint u) hC.side hP ⟨pt u, atPoint_sub hC.mem, rfl⟩ hcl ?_ hfirst)
    show P.run 1 = _
    rw [← hs1]; exact hsx
  · push Not at hfirst
    obtain ⟨t, ht, htx⟩ := hfirst
    exact hear t ht htx hcl

theorem exists_dense : ∃ z : ℕ → ℂ, denseList hWin z :=
  N28_2Fin.exists_dense_seeds hWin ⟨Complex.I, by show 0 < Complex.I.im; simp⟩

/-- What 47.2 gives for the chosen family. -/
theorem family_ae (h47 : N47_2Fin.Statement) (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) :
    comparisons K w u (radialComparisons K w u) ∧
      ∀ᵐ g ∂w.field K, (∀ t, (radialTarget K w u g).beforeFusion (w.circular K u) t → (radialTarget K w u g).untouched (w.circular K u) t) ∧
        ∀ c ∈ radialComparisons K w u, c.available K w g → comparison c K w u g := by
  obtain ⟨z, hz⟩ := exists_dense
  obtain ⟨-, B, hB, -⟩ := h47 K w u z ∅ hK.1 hw hu hz countable_empty (fun _ h => absurd h (notMem_empty _))
  have hE : comparisons K w u (radialComparisons K w u) := Classical.epsilon_spec (p := comparisons K w u) ⟨B, hB⟩
  obtain ⟨h1, B', -, h2⟩ := h47 K w u z _ hK.1 hw hu hz hE.1 hE.2.1
  refine ⟨hE, ?_⟩
  filter_upwards [h1, h2.2] with g h3 h4
  exact ⟨fun t ht => (h3.2 t ht).1, fun c hc ha => (h4 c (Or.inl hc) ha).1⟩

theorem shore_ae (h35 : Open35_3) (h47 : N47_2Fin.Statement) (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) :
    ∀ᵐ g ∂w.field K, exposedShore (fusedAt K w g u) (radialComparisons K w u) := by
  obtain ⟨hfam, hae⟩ := family_ae h47 hK hw hu
  have hprob : IsProbabilityMeasure (w.field K) := N7_1F.isProb_word K w
  have hnull := closure_null (P := w.field K) (C := fun g => Fusion.cell (fusedAt K w g u)) (fun g => cell_open _)
    (fun g => (cell_sub _).trans sdiff_subset) (fun q hq => cellMeas h35 K w hK hw u hu q hq) (point_off h35 hK hw hu)
  have hsl : ∀ᵐ g ∂w.field K, ∀ c ∈ radialComparisons K w u, c.available K w g → Slit (c.slit K w g) (c.walks K w g) :=
    (ae_ball_iff hfam.1).2 fun c hc => N47_2Fin.slitStep K w c hK.1 hw (hfam.2.1 c hc)
  filter_upwards [N51_1Fin.markStep h35 K w hK hw u hu, cut_ae h35 hK hw hu, hae, hnull, hsl, hfam.2.2] with g hM ⟨hR, hV, hC⟩ ⟨hun, hcmp⟩ hz hslg hcm
  set d := fusedAt K w g u with hd
  have hW : Whole (Fusion.r d) := hR.whole
  have hUc : IsComp (half \ (Fusion.past d).trace) (Fusion.cell d) := ⟨pt u, atPoint_sub hC.mem, rfl⟩
  have hE0 : volume {x : ℝ | realPt x ∈ frontier (Fusion.cell d) ∩ frontier half} = 0 :=
    measure_mono_null (t := {x : ℝ | realPt x ∈ closure (Fusion.cell d)}) (fun x hx => frontier_subset_closure hx.1) hz
  refine ⟨hM, fun p hp => ?_, hE0, ?_, fun x hx => ?_⟩
  · by_contra hn
    have hpc : p ∈ closure (Fusion.cell d) := frontier_subset_closure hp
    have hph : p ∈ closure half := closure_mono ((cell_sub d).trans sdiff_subset) hpc
    rw [(cell_open d).frontier_eq] at hp
    by_cases h1 : p ∈ half
    · exact hp.2 (comp_rel (half_open.sdiff (N9_8.isClosed_trace _)) hUc ⟨hpc, h1, hn⟩)
    · exact hC.no ⟨p, ⟨half_open.frontier_eq ▸ ⟨hph, h1⟩, hn⟩, hpc⟩
  · exact nestStep (Fusion.chart d) (Fusion.cell d) _ hM.2.1 ((cell_sub d).trans sdiff_subset)
      (isClosed_frontier.inter isClosed_frontier).isCompact inter_subset_right hE0
  -- the exposed accesses
  obtain ⟨hxh, hxf⟩ := hx
  set T := Fusion.time d with hT
  have hT0 : 0 < T := hV.1
  set f : ℝ≥0 → Sph := fun s => diskToHalf u (pt ((Fusion.r d).tip s)) with hf
  have hfc : Continuous f := (N59_2Fin.continuous_diskToHalf u hu).comp (OnePoint.continuous_coe.comp hW.tip_cont)
  have hfin : (Fusion.past d).finish = f T := by
    show (((Fusion.r d).arc T).map (diskToHalf u)).finish = _
    rw [show (((Fusion.r d).arc T).map (diskToHalf u)).finish = diskToHalf u ((Fusion.r d).arc T).finish from
      N6_3Fin.map_finish_of (N59_2Fin.continuous_diskToHalf u hu) _, hW.arc_finish]
  have hne : ∀ᶠ s in 𝓝 T, f s ≠ Fusion.chart d (realPt x) :=
    hfc.continuousAt.eventually_ne fun e => hxf (by rw [mem_singleton_iff, hfin, e])
  obtain ⟨t₀, ht₀, hlate⟩ : ∃ t₀ < T, ∀ s ∈ Icc t₀ T, f s ≠ Fusion.chart d (realPt x) := by
    obtain ⟨a, ha, hsub⟩ := (mem_nhdsLE_iff_exists_Ioc_subset' hT0).1 (nhdsWithin_le_nhds hne)
    obtain ⟨b, hb1, hb2⟩ := exists_between (mem_Iio.1 ha)
    exact ⟨b, hb2, fun s hs => hsub ⟨hb1.trans_le hs.1, hs.2⟩⟩
  obtain ⟨t₁, h01, h1T⟩ := exists_between ht₀
  have hbf : ∀ t < T, (radialTarget K w u g).beforeFusion (w.circular K u) t := fun t ht s hs h =>
    absurd (hV.2.1.2 h) (not_le.2 (hs.trans_lt ht))
  obtain ⟨v, hv, c, hc, hrep⟩ := hcm t₀ t₁ h01 (hbf t₁ h1T)
  have hvT : v < T := hv.2.trans h1T
  refine ⟨c, hc, ⟨v, hvT, hrep⟩, ?_⟩
  exact collarStep d c v x hu hM hW (hfam.2.1 c hc) hvT hrep (hcmp c hc hrep.1) (hslg c hc hrep.1)
    (N47_2Fin.offStep _ _ v hW (hun v (hbf v hvT))) hxh fun s hs e => hlate s ⟨hv.1.le.trans hs.1, hs.2⟩ e.symm

/-- **60.1 from 35.3 and 47.2.** -/
theorem statement_of (h35 : Open35_3) (h47 : N47_2Fin.Statement) : Statement := fun _ _ _ hK hw hz =>
  ae_all_iff.2 fun i => shore_ae h35 h47 hK hw (hz (mem_range_self i))

end IGBlueprint.Lib.N60_1Fin
