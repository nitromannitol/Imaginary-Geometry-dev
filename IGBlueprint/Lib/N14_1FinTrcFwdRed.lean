import IGBlueprint.Lib.N14_1FinTrcFwdPar
import IGBlueprint.Lib.N11_3FinMkv
import IGBlueprint.Lib.N15_4FinStop
import IGBlueprint.Lib.N7_4FinLMA
import IGBlueprint.Lib.N60_4FinCvr
import IGBlueprint.Lib.N60_4FinLap
import IGBlueprint.Lib.N37_4FinBnkB
import IGBlueprint.Lib.N77_3FinThr
import IGBlueprint.Lib.N17_2Comp

/-!
# The gate lemma: the paths as they are read in the partition

* `red_in`: a path which up to its first visit of `V` stays in the common part, off the gate, is confined, and its reading is this piece.
* `red_out`: if a confined path is read as such a piece, the piece is the path up to the first visit of `V`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology
open scoped Real

namespace IGBlueprint.Lib.N14_1FinTrcFwd
open IGBlueprint
open IGBlueprint.Lib.N9_3Fin (Cht)
open IGBlueprint.Lib.N15_4Fin (setStop setStop_valid)
open IGBlueprint.Lib.N60_4Fin (map_congr map_comp)

theorem pre_refl (c : Curve) : c.Prefix c := ⟨1, ⟨zero_le_one, le_rfl⟩, N1_1.part_zero_one c⟩

theorem hits_iff {W : Set Sph} {c : Curve} : c ∈ (setStop W).hits ↔ ∃ p ∈ c.trace, p ∈ W := by
  rw [N19_2.trace_eq_range]
  exact ⟨fun ⟨t, ht⟩ => ⟨_, ⟨t, rfl⟩, ht⟩, fun ⟨_, ⟨t, e⟩, hp⟩ => ⟨t, e ▸ hp⟩⟩

theorem fin_mem (c : Curve) : c.finish ∈ c.trace := ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
theorem sta_mem (c : Curve) : c.start ∈ c.trace := ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩

theorem thr_sub (c : Curve) (A : Set Sph) : (c.through A).trace ⊆ c.trace :=
  (N4_1.trace_through_subset c A).trans (image_mono (Icc_subset_Icc_right (N15_3G1Cut.firstTime_mem c A).2))

/-- The first visit in a longer piece is the same. -/
theorem through_pre {W : Set Sph} (hW : IsClosed W) {c b : Curve} (h : (c.through W).finish ∈ W) (hb : (c.through W).Prefix b) :
    b.through W = c.through W := by
  have h1 : c ∈ (setStop W).hits := hits_iff.2 ⟨_, thr_sub c W (fin_mem _), h⟩
  exact ((setStop_valid hW).2.2 c h1).2 b hb |>.2

section
variable {s : SphereMap}

theorem Inv_spec (hs : Cht s) : ContinuousOn (InverseOn s (closure half)) (s '' closure half) ∧
    (∀ q ∈ s '' closure half, InverseOn s (closure half) q ∈ closure half ∧ s (InverseOn s (closure half) q) = q) := by
  have hq : ∀ q ∈ s '' closure half, InverseOn s (closure half) q ∈ closure half ∧ s (InverseOn s (closure half) q) = q := by
    rintro _ ⟨p, hp, rfl⟩
    exact Classical.epsilon_spec (p := fun x => x ∈ closure half ∧ s x = s p) ⟨p, hp, rfl⟩
  refine ⟨?_, hq⟩
  refine (LiftedFuture.continuousOn_invFunOn (K := closure half) isClosed_closure.isCompact hs.cont hs.inj).congr fun q hq' => ?_
  have h1 := hq q hq'
  have h2 : Function.invFunOn s (closure half) q ∈ closure half ∧ s (Function.invFunOn s (closure half) q) = q :=
    ⟨Function.invFunOn_mem hq', Function.invFunOn_eq hq'⟩
  exact hs.inj h1.1 h2.1 (h1.2.trans h2.2.symm)

/-- **The path up to the wall stays in the image.** -/
theorem Cap.upto (hs : Cap s) {c : Curve} (hc : c.trace ⊆ closure half) (h0 : c.start ∈ s '' closure half) :
    (c.through (s '' Ct)).trace ⊆ s '' closure half := by
  have hT := N15_3G1Cut.firstTime_mem c (s '' Ct)
  have hrc := N60_4Fin.run_cont c
  rw [N6_3Fin.trace_through]
  set T := c.firstTime (s '' Ct) with hTd
  have h1 : ∀ t ∈ Ico 0 T, c.run t ∈ s '' closure half := by
    have h2 := hs.stay (K := c.run '' Ico 0 T) (isPreconnected_Ico.image _ hrc.continuousOn) ?_ ?_ (q₀ := c.start)
    · intro t ht
      exact h2 ⟨0, ⟨le_rfl, ht.1.trans_lt ht.2⟩, rfl⟩ h0 ⟨t, ht, rfl⟩
    · rintro _ ⟨t, ht, rfl⟩; exact hc ⟨t, ⟨ht.1, ht.2.le.trans hT.2⟩, rfl⟩
    · rintro _ ⟨t, ht, rfl⟩
      exact N77_3Fin.Sup.not_before ⟨ht.1, ht.2.le.trans hT.2⟩ ht.2
  rintro _ ⟨t, ht, rfl⟩
  rcases hT.1.eq_or_lt with h3 | h3
  · have : t = 0 := le_antisymm (h3 ▸ ht.2) ht.1
    rw [this]; exact h0
  · have h4 : closure (Ico 0 T) = Icc 0 T := closure_Ico h3.ne
    have h5 : c.run t ∈ closure (c.run '' Ico 0 T) := hrc.continuousOn.image_closure ⟨t, h4 ▸ ht, rfl⟩
    exact closure_minimal (show c.run '' Ico 0 T ⊆ s '' closure half from image_subset_iff.2 h1) hs.closed h5

/-- **The reading of a path which stays in the common part.** -/
theorem red_in {P : Partition 1} (hs : Cht P.core) (hS : Cap s) (hw : P.wall = s '' Ct) (hi : P.core '' closure half = s '' closure half)
    (hwe : P.wall ⊆ P.excluded) {c : Curve} (hc : c.trace ⊆ closure half) (h0 : c.start ∈ s '' closure half)
    {W : Set Sph} (hW : IsClosed W) (hf : (c.through W).finish ∈ W) (hx : Disjoint (c.through W).trace P.excluded) :
    ∃ x : Curve, P.read (setStop (closure half ∩ P.core ⁻¹' W)) c = x ∧ P.confined (setStop (closure half ∩ P.core ⁻¹' W)) c ∧
      x.trace ⊆ closure half ∧ x.map P.core = c.through W ∧ x ∈ (setStop (closure half ∩ P.core ⁻¹' W)).hits ∧
      x.through (closure half ∩ P.core ⁻¹' W) = x := by
  set Vc := closure half ∩ P.core ⁻¹' W with hVc
  have hVcc : IsClosed Vc := hs.cont.preimage_isClosed_of_isClosed isClosed_closure hW
  obtain ⟨hI, hI'⟩ := Inv_spec hs
  have h2 : (c.through P.wall).trace ⊆ P.core '' closure half := by rw [hw, hi]; exact hS.upto hc h0
  have hwc : IsClosed P.wall := by rw [hw]; exact hS.cclosed
  have h3 : (c.through W).Prefix (c.through P.wall) := N37_4Fin.prefix_through hwc (hx.mono_right hwe)
  set y := (c.through P.wall).map P.into with hy
  have hty : y.trace ⊆ closure half := by
    exact N17_2Comp.trace_map_subset (isClosed_closure.isCompact.image_of_continuousOn hs.cont) h2 hI (fun q hq => (hI' q hq).1) isClosed_closure
  have hyc : y.map P.core = c.through P.wall := by
    rw [hy, show P.into = InverseOn P.core (closure half) from rfl, map_comp (hI.mono h2) (hs.cont.mono ?_)]
    · exact (map_congr (g := id) fun q hq => (hI' q (h2 hq)).2).trans (N1_1.map_id _)
    · rintro _ ⟨q, hq, rfl⟩; exact (hI' q (h2 hq)).1
  have h4 : (c.through P.wall).through W = c.through W := through_pre hW hf h3
  obtain ⟨t1, -, t3⟩ := N11_3Fin.through_map (Z := W) hty hs.cont hW
  rw [hyc, h4] at t1 t3
  have h5 : y ∈ (setStop Vc).hits := t3 hf
  have h6 : P.read (setStop Vc) c = y.through Vc := by
    unfold Partition.read
    exact ite_eq_left h5
  have h7 : (y.through Vc).trace ⊆ closure half := (thr_sub y Vc).trans hty
  refine ⟨y.through Vc, h6, ⟨?_, ?_⟩, h7, t1.symm, ?_, N7_4Fin.through_idem hty hVcc⟩
  · rw [h6]; show ((y.through Vc).map P.core).Prefix c
    rw [← t1]; exact ⟨_, N15_3G1Cut.firstTime_mem c W, rfl⟩
  · rw [h6]; show Disjoint ((y.through Vc).map P.core).trace _
    rw [← t1]; exact hx
  · exact ((setStop_valid hVcc).2.2 y h5).2 _ (pre_refl _) |>.1

/-- **A path which is read as such a piece.** -/
theorem red_out {f m : SphereMap} (hm : Cht m) (hf : ContinuousOn f (closure half)) {V : Set Sph} (hV : IsClosed V) {c x : Curve}
    (hc : c.trace ⊆ closure half) (hx : x.trace ⊆ closure half) (hp : (x.map m).Prefix c)
    (h1 : x ∈ (setStop (closure half ∩ (f ∘ m) ⁻¹' V)).hits) (h2 : x.through (closure half ∩ (f ∘ m) ⁻¹' V) = x) :
    (c.map f).through V = x.map (f ∘ m) := by
  have hfm : ContinuousOn (f ∘ m) (closure half) := hf.comp hm.cont hm.maps
  have h3 : (x.map (f ∘ m)).Prefix (c.map f) := by
    rw [← map_comp (hm.cont.mono hx) (hf.mono ?_)]
    · exact N60_4Fin.prefix_map hp (hf.mono hc)
    · exact (image_mono hx).trans hm.maps.image_subset
  have h4 := (N11_3Fin.through_map (Z := V) hx hfm hV).1
  rw [h2] at h4
  have h5 : x.map (f ∘ m) ∈ (setStop V).hits := by
    obtain ⟨p, hp, hp'⟩ := hits_iff.1 h1
    exact hits_iff.2 ⟨_, by rw [N19_2.trace_map_eq hx hfm]; exact ⟨p, hp, rfl⟩, hp'.2⟩
  have h6 := ((setStop_valid hV).2.2 _ h5).2 (c.map f) (by show ((x.map (f ∘ m)).through V).Prefix _; rw [h4]; exact h3)
  exact h6.2.trans h4

end
end IGBlueprint.Lib.N14_1FinTrcFwd
