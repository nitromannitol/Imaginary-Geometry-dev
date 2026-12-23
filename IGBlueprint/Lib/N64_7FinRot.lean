import IGBlueprint.Lib.N64_7FinSee
import IGBlueprint.Lib.N49_5FinCut

/-!
# Node 64.7: the past of `i` in the rooted filling (the step `RootStep`)

The seeds of `good_seeds` are the dense set. A seed which is visited before `i` is separated by the branch to `i` with the mark apart from the tip, so
`up_of` applies. A seed which is visited after `i`: its branch separates `i` with the mark apart from the tip, and `MoveR` of 49.2 at a countable dense
set of times gives the common cuts of the two branches, so `dn_of` applies.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N64_7Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N49_2Fin
open IGBlueprint.Lib.N36_2Fin (HA Prior)
open IGBlueprint.Lib.N57_2Fin (rI)

variable {K : ℝ} {s : Side} {G : HGraph}

/-- **From the seeds to the past** (deterministic). -/
theorem past_of {A : Curve} {r : Radial} {z : SeedList} (hA : Chordy A) (hz : inHalf z) (hd : A.denseVisits z) (hI : ∀ i, z i ≠ Complex.I)
    (h1 : ∀ i, Prior A (z i) Complex.I → Up s r (z i)) (h2 : ∀ i, Prior A Complex.I (z i) → Dn s r (z i)) :
    RootPast s r (A.byLabel Complex.I).trace := by
  obtain ⟨hs, -, ht, -⟩ := hA
  have htr : ∀ v ∈ H, pt v ∈ A.trace := fun v hv => by rw [ht]; exact subset_closure ⟨v, hv, rfl⟩
  have hfs := fun v (hv : v ∈ H) => N17_2Step.firstTime_spec (htr v hv)
  have hzH : ∀ i, z i ∈ H := fun i => hz.1.1 ⟨i, rfl⟩
  set T := A.firstTime {pt Complex.I} with hTd
  have hTI := hfs _ I_mem
  have hT0 : T ≠ 0 := fun h0 => by
    have h3 := hTI.2
    rw [← hTd, h0] at h3
    have h4 : A.run 0 = pole := hs
    rw [h4] at h3
    exact OnePoint.infty_ne_coe _ h3
  have hT : T ∈ Ioc (0 : ℝ) 1 := ⟨lt_of_le_of_ne hTI.1.1 (Ne.symm hT0), hTI.1.2⟩
  have hP : ∀ x, x ∈ (A.byLabel Complex.I).trace ↔ x ∈ A.trace ∧ A.firstTime {x} ≤ T := fun x => N49_5Fin.head_trace hT
  have hc : Continuous A.run := N17_2Window.continuous_run A
  refine ⟨N9_8.isClosed_trace _, fun x hx => by rw [← ht]; exact ((hP x).1 hx).1, range z, hz.1.1, hz.1.2, fun p hp => ?_, ?_⟩
  · obtain ⟨k1, k2⟩ := (hP p).1 hp
    have k3 := N17_2Step.firstTime_spec k1
    have k4 : Icc 0 T ⊆ closure (Ioo 0 T ∩ range fun i => A.firstTime {pt (z i)}) := by
      rw [← closure_Ioo hT.1.ne]
      refine closure_minimal (fun t h => ?_) isClosed_closure
      exact isOpen_Ioo.inter_closure ⟨h, hd.2 ⟨h.1.le, h.2.le.trans hT.2⟩⟩
    have k5 := hc.continuousAt.continuousWithinAt.mem_closure_image (k4 ⟨k3.1.1, k2⟩)
    rw [k3.2] at k5
    refine closure_mono ?_ k5
    rintro _ ⟨_, ⟨h3, i, rfl⟩, rfl⟩
    have h4 := (hfs _ (hzH i)).2
    dsimp only at h3 ⊢
    rw [h4]
    exact ⟨(hP _).2 ⟨htr _ (hzH i), h3.2.le⟩, _, ⟨i, rfl⟩, rfl⟩
  · rintro _ ⟨i, rfl⟩
    rcases lt_trichotomy (A.firstTime {pt (z i)}) T with h | h | h
    · exact Or.inl ⟨(hP _).2 ⟨htr _ (hzH i), h.le⟩, h1 i h⟩
    · have h3 := (hfs _ (hzH i)).2
      rw [h, hTI.2] at h3
      exact absurd (OnePoint.coe_injective h3).symm (hI i)
    · exact Or.inr ⟨fun h3 => ((hP _).1 h3).2.not_gt h, h2 i h⟩

/-- **Common cuts** of two branches, at a fixed time. -/
theorem shared_ae (S : N49_2Fin.Steps) (h35 : Open35_3) (hK : narrow K) {w : ℂ} (hw : w ∈ H) (q : ℝ≥0) : ∀ᵐ g ∂JR K s,
    (ct s w (RR K s w g) q).separated → pt Complex.I ∈ (ct s w (RR K s w g) q).U →
      ∃ t : ℝ≥0, Eqv (ct s w (RR K s w g) q) (ct s Complex.I (RR K s Complex.I g) t) := by
  have hst : radialStop (JR K s) (RR K s w) (ix s) (fun _ => q) :=
    ⟨aemeasurable_const, fun t _ _ => N29_8Fin.known_const (q := q ≤ t) (ae_of_all _ fun _ => Iff.rfl)⟩
  obtain ⟨T, -, h⟩ := S.move h35 K s hK w hw Complex.I I_mem _ hst
  filter_upwards [h] with g hg h1 h2
  obtain ⟨n, k1, k2, c, hc, k3, -⟩ := hg h1 h2
  exact ⟨T n g, k1, k2, c, hc, k3⟩

/-- **The past of `i` in the rooted filling.** -/
theorem rootStep : RootStep := by
  intro S h35 K s G hK hG hN
  obtain ⟨z, hz, hgood⟩ := good_seeds S hK hG hN
  obtain ⟨Q, hQc, hQd⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  have hzH : ∀ i, z i ∈ H := fun i => hz.1.1 ⟨i, rfl⟩
  have e0 : bk 0 Complex.I = Complex.I := by unfold bk; simp
  have hf : ∀ v ∈ H, ∀ᵐ h ∂s.rootLaw K, FineR s v (RR K s v (rootSigned K 0 h)) ∧ N23_1Fin.AllGen (RR K s v (rootSigned K 0 h)).W :=
    fun v hv => pull0 S hK (N57_2Fin.good_ae h35 hK s hv)
  have hsh : ∀ i, ∀ᵐ h ∂s.rootLaw K, Shared s (bk 0 (z i)) (RR K s (bk 0 (z i)) (rootSigned K 0 h)) (RR K s Complex.I (rootSigned K 0 h)) Q := fun i =>
    pull0 S hK (p := fun g => Shared s (bk 0 (z i)) (RR K s (bk 0 (z i)) g) (RR K s Complex.I g) Q)
      ((ae_ball_iff hQc).2 fun q _ => shared_ae S h35 hK (bk_mem (hzH i) 0) q)
  filter_upwards [chordy_of S hK hG, hG.2.2.2.2.2.1 z hz, ae_all_iff.2 fun i => (hgood i).2, hf _ I_mem, ae_all_iff.2 fun i => hf _ (bk_mem (hzH i) 0),
    ae_all_iff.2 hsh] with h a1 a2 a3 a4 a5 a6
  have hex : ∀ i, exchange (pt (z i)) = pt (bk 0 (z i)) := fun i => by rw [← rootBack_zero]; exact rootBack_pt 0 (hzH i)
  refine past_of a1 hz a2 (fun i => (hgood i).1) (fun i hi => ?_) fun i hi => ?_
  · have k := (a3 i).1.1 hi
    rw [e0] at k
    obtain ⟨ζ, hζ, e, hd, hg⟩ := k
    exact up_of a4.1 a4.2 hζ e hd hg (hex i)
  · have k := (a3 i).2.1 hi
    rw [e0] at k
    obtain ⟨ζ, hζ, e, hd, hg⟩ := k
    exact dn_of (bk_mem (hzH i) 0) (a5 i).1 (a5 i).2 a4.1 a4.2 hQd (a6 i) e hd hg (hex i)

end IGBlueprint.Lib.N64_7Fin
