import IGBlueprint.Lib.N11_4LabelBox
import IGBlueprint.Lib.N11_4Models
import IGBlueprint.Lib.N11_4FirstChord
import IGBlueprint.Lib.N5_2P

/-!
# Node 11.4: the stopping stage of a walk at its box

A walk that fits its label is stopped where the path, drawn from the far end, first hits `v`. In
the coordinates of the box the path drawn so far, read from the tip backwards, is then the part of
the walk after the box, so what the label and the central set say of that part is said of it.
-/

open Set Filter Topology
open scoped unitInterval

namespace IGBlueprint.Lib.N11_4

/-- The box of a passing walk `a`: the part after the box starts in `v`, meets `v` only there, and
it is what is left of the reversed walk when it is stopped at its first hit of `v`. -/
theorem stop_tip {B : EndBox} (hB : B.valid) {a : Curve} (h : B.passes a) :
    (B.fromV a).start ∈ B.v ∧ (B.fromV a).trace ∩ B.v ⊆ {(B.fromV a).start} ∧
      (a.rev.through B.v).rev = B.fromV a := by
  have hz := N11_3Fin.run_cont a
  obtain ⟨T, τ, c, -, -⟩ := N11_3Fin.exists_cut hB a
  have hτ : τ ∈ unitInterval := ⟨c.σ_mem.1, c.σ_mem.2.trans c.T_mem.2⟩
  have hf : B.fromV a = N11_3Fin.seg a.run τ 1 := by
    unfold EndBox.fromV
    rw [c.toV]
    have h := N11_3Fin.seg_after (F := a.run) hz N11_3Fin.I0 N11_3Fin.I1 hτ
    rw [← N11_3Fin.seg_run a, show (0 : ℝ) + (1 - 0) * τ = τ by ring] at h
    exact h
  have hv : a.run τ ∈ B.v := by
    have h1 := h.1.1
    rw [c.toV, (N11_3Fin.seg_ends hz N11_3Fin.I0 hτ).2] at h1
    exact h1
  have hoff : ∀ s ∈ unitInterval, τ < s → a.run s ∉ B.v := by
    intro s hs h1
    rcases le_or_gt s T with h2 | h2
    · exact c.v_off s hs h1 h2
    · refine disjoint_left.1 h.2.2.2 ?_
      rw [c.fromW, N11_3Fin.seg_trace hz c.T_mem N11_3Fin.I1]
      exact ⟨s, mem_uIcc_of_le h2.le hs.2, rfl⟩
  have hstart : (B.fromV a).start = a.run τ := by rw [hf, (N11_3Fin.seg_ends hz hτ N11_3Fin.I1).1]
  refine ⟨hstart ▸ hv, ?_, ?_⟩
  · rintro p ⟨hp, hpv⟩
    rw [hf, N11_3Fin.seg_trace hz hτ N11_3Fin.I1, uIcc_of_le hτ.2] at hp
    obtain ⟨s, hs, rfl⟩ := hp
    rcases hs.1.eq_or_lt with h1 | h1
    · rw [hstart, ← h1]; rfl
    · exact absurd hpv (hoff s ⟨hτ.1.trans hs.1, hs.2⟩ h1)
  · have hrev : a.rev = N11_3Fin.seg a.run 1 0 := by
      conv_lhs => rw [N11_3Fin.seg_run a]
      rw [N11_3Fin.seg_rev hz N11_3Fin.I0 N11_3Fin.I1]
    have hx : 1 - τ ∈ unitInterval := ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
    have e : (1 : ℝ) + (0 - 1) * (1 - τ) = τ := by ring
    rw [hrev, N11_3Fin.seg_through_eq hz N11_3Fin.I1 N11_3Fin.I0 (N11_3Fin.v_closed hB) hx
      (fun y hy hlt => hoff _ (N11_3Fin.mid_mem N11_3Fin.I1 N11_3Fin.I0 hy) (by linarith))
      (by rw [e]; exact hv), e, N11_3Fin.seg_rev hz N11_3Fin.I1 hτ, hf]

/-- What a walk that uses its label and passes through the central set gives at its stopping stage,
in the coordinates of the box. -/
theorem stop_clauses {A : ArcLabel} {e : End} {N : ℕ} {H : ℝ} {F : BoxData}
    (hF : LabelBox A e N H F) {c : Curve} (hh : halfChord c) (hs : c.Simple)
    (hu : A.uses e false c) {K : Set Curve} {n m : ℝ} (hc : startIn K e n m (centralPart A e c)) :
    (centralPart A e c).start ∈ F.box.v ∧ startIn K e n m (centralPart A e c) ∧
      (centralPart A e c).through F.box.w ∈ F.K ∧
      (centralPart A e c).trace ∩ F.box.v ⊆ {(centralPart A e c).start} ∧
      ((e.outward c).rev.through F.box.v).rev = centralPart A e c := by
  have hB : A.B.valid := hF.box ▸ hF.valid.1
  have h := stop_tip hB hu.1
  refine ⟨?_, hc, ?_, ?_, ?_⟩
  · rw [hF.box]; exact h.1
  · rw [hF.box]
    change (A.B.fromV (e.outward c)).through A.B.w ∈ F.K
    rw [through_fromV hB]
    exact hF.box ▸ hF.crossing c hh hs hu
  · rw [hF.box]; exact h.2.1
  · rw [hF.box]; exact h.2.2

/-- A region whose closure holds the path drawn so far meets the area of the box. -/
theorem stop_meets {F : BoxData} (hI : Inner F) {N : ℕ} {H : ℝ}
    (hF : N11_4R.boxValid F N H) {c : Curve} (hK : c.through F.box.w ∈ F.K)
    {Ω : Set Sph} (hc : c.trace ⊆ closure Ω) : (Ω ∩ F.box.area).Nonempty := by
  obtain ⟨η, hη, hn, hp, hfin⟩ := hI.corridor
  have ho : IsOpen (F.small.patch 0) := hF.2.2.2.2.1.2 0 (by rw [hn]; norm_num)
  have hsub : (c.through F.box.w).trace ⊆ c.trace := by
    refine (Lib.N4_1.trace_through_subset c _).trans ?_
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨t, ⟨ht.1, ht.2.trans (Lib.N4_1.firstTime_mem c _).2⟩, rfl⟩
  have hx : (c.through F.box.w).finish ∈ c.trace := hsub ⟨1, unitInterval.one_mem, rfl⟩
  obtain ⟨y, hy, hyΩ⟩ := mem_closure_iff.1 (hc hx) _ ho (hfin _ hK)
  refine ⟨y, hyΩ, ?_⟩
  rw [hp] at hy
  refine image_mono (fun z (hz : z ∈ tipPatch η) => ?_) hy
  obtain ⟨⟨h1, h2⟩, h3⟩ := hz
  exact ⟨⟨by linarith, by linarith⟩, by linarith [hη.1]⟩

/-- Stopping a walk `c` at the preimage of the box and then passing to the coordinates of the box
gives what stopping it at the box in those coordinates gives. -/
theorem stop_zoom {a : ℝ} (ha : 0 < a) {V : Set Sph} (hV : IsClosed V) (c : Curve) :
    ((c.through (dilation a ⁻¹' V)).rev).map (dilation a) = ((c.map (dilation a)).through V).rev := by
  have hsurj : Function.Surjective (dilation a) := (Lib.N14_2.dilationHomeo ha).surjective
  have h := Lib.N4_1.through_map_injective (N17_2Rev.continuous_dilation ha)
    (Lib.N14_2.dilationHomeo ha).injective (hV.preimage (N17_2Rev.continuous_dilation ha)) c
  rw [image_preimage_eq V hsurj] at h
  rw [h]
  -- reversing and applying a continuous map commute
  generalize c.through (dilation a ⁻¹' V) = b
  have hg := N17_2Rev.continuous_dilation ha
  have hb := N11_3Fin.run_cont b
  have hz : ContinuousOn (dilation a ∘ b.run) unitInterval := hg.comp_continuousOn hb
  have h1 : b.rev = N11_3Fin.seg b.run 1 0 := by
    conv_lhs => rw [N11_3Fin.seg_run b]
    rw [N11_3Fin.seg_rev hb N11_3Fin.I0 N11_3Fin.I1]
  have h2 : (b.map (dilation a)).rev = N11_3Fin.seg (dilation a ∘ b.run) 1 0 := by
    have e : b.map (dilation a) = N11_3Fin.seg (dilation a ∘ b.run) 0 1 := by
      rw [N11_3Fin.seg_all]; rfl
    rw [e, N11_3Fin.seg_rev hz N11_3Fin.I0 N11_3Fin.I1]
  rw [h1, h2]
  exact N5_2.map_ofFun (hb.comp (by fun_prop) fun x hx => N11_3Fin.mid_mem N11_3Fin.I1 N11_3Fin.I0 hx) hg

end IGBlueprint.Lib.N11_4
