import IGBlueprint.Lib.S2_N11_4LabelBox
import IGBlueprint.Lib.S2_N11_4Models
import IGBlueprint.Lib.S2_N11_4FirstChord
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

/-- The part after the box of a passing walk goes past `w` as the walk does. -/
theorem fromW_fromV {B : EndBox} (hB : B.valid) {a : Curve} (h : B.passes a) :
    B.fromW (B.fromV a) = B.fromW a := by
  have hz := N11_3Fin.run_cont a
  obtain ⟨T, τ, c, -, -⟩ := N11_3Fin.exists_cut hB a
  have hτ : τ ∈ unitInterval := ⟨c.σ_mem.1, c.σ_mem.2.trans c.T_mem.2⟩
  have hf : B.fromV a = N11_3Fin.seg a.run τ 1 := by
    unfold EndBox.fromV
    rw [c.toV]
    have h := N11_3Fin.seg_after (F := a.run) hz N11_3Fin.I0 N11_3Fin.I1 hτ
    rw [← N11_3Fin.seg_run a, show (0 : ℝ) + (1 - 0) * τ = τ by ring] at h
    exact h
  have hw : a.run T ∈ B.w := by
    have h1 := h.2.1.2.2.1
    rw [c.cross, (N11_3Fin.seg_ends hz hτ c.T_mem).2] at h1
    exact h1
  obtain ⟨x, hx, ex, hlt⟩ : ∃ x ∈ unitInterval, τ + (1 - τ) * x = T ∧
      ∀ y ∈ unitInterval, y < x → τ + (1 - τ) * y < T := by
    have h1 : τ ≤ T := c.σ_mem.2
    have h2 : T ≤ 1 := c.T_mem.2
    rcases eq_or_lt_of_le hτ.2 with h3 | h3
    · exact ⟨0, N11_3Fin.I0, by linarith, fun y hy h => absurd (hy.1.trans_lt h) (lt_irrefl _)⟩
    · have h4 : (0 : ℝ) < 1 - τ := by linarith
      have e : τ + (1 - τ) * ((T - τ) / (1 - τ)) = T := by
        rw [mul_div_cancel₀ _ h4.ne']
        ring
      refine ⟨(T - τ) / (1 - τ), ⟨div_nonneg (by linarith) h4.le, ?_⟩, e, fun y _ h => ?_⟩
      · rw [div_le_one h4]
        linarith
      · have := mul_lt_mul_of_pos_left h h4
        linarith
  have hth : (N11_3Fin.seg a.run τ 1).through B.w = N11_3Fin.seg a.run τ T := by
    have h1 := N11_3Fin.seg_through_eq hz hτ N11_3Fin.I1 (N11_3Fin.w_closed hB) hx
      (fun y hy h => c.w_off _ (N11_3Fin.mid_mem hτ N11_3Fin.I1 hy) (hlt y hy h))
      (by rw [ex]; exact hw)
    rwa [ex] at h1
  unfold EndBox.fromW EndBox.toW at *
  rw [hf, hth]
  have h1 := N11_3Fin.seg_after (F := a.run) hz hτ N11_3Fin.I1 hx
  rw [ex] at h1
  rw [h1]
  exact c.fromW.symm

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

/-- A region whose closure holds the end of a member of the box family meets the area of the
box. -/
theorem meets_of_mem {F : BoxData} (hI : Inner F) {N : ℕ} {H : ℝ} (hF : N11_4R.boxValid F N H)
    {b : Curve} (hK : b ∈ F.K) {Ω : Set Sph} (hc : b.finish ∈ closure Ω) :
    (Ω ∩ F.box.area).Nonempty := by
  obtain ⟨η, hη, hn, hp, hfin⟩ := hI.corridor
  have ho : IsOpen (F.small.patch 0) := hF.2.2.2.2.1.2 0 (by rw [hn]; norm_num)
  obtain ⟨y, hy, hyΩ⟩ := mem_closure_iff.1 hc _ ho (hfin _ hK)
  refine ⟨y, hyΩ, ?_⟩
  rw [hp] at hy
  refine image_mono (fun z (hz : z ∈ tipPatch η) => ?_) hy
  obtain ⟨⟨h1, h2⟩, h3⟩ := hz
  exact ⟨⟨by linarith, by linarith⟩, by linarith [hη.1]⟩

/-- A walk that uses its label, stopped at its first hit of `w`, is a front of the box family. -/
theorem stop_front {A : ArcLabel} {e : End} {N : ℕ} {H : ℝ} {F : BoxData}
    (hF : LabelBox A e N H F) {c : Curve} (hh : halfChord c) (hs : c.Simple)
    (hu : A.uses e false c) : F.front (F.box.toW (e.outward c)) := by
  have hB : A.B.valid := hF.box ▸ hF.valid.1
  have hK := hF.crossing c hh hs hu
  have h := hu.1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [hF.box]
  · exact (N11_3Fin.toW_idem hB _).symm
  · have hz := N11_3Fin.run_cont (e.outward c)
    obtain ⟨T, τ, k, -, -⟩ := N11_3Fin.exists_cut hB (e.outward c)
    have hτ : τ ∈ unitInterval := ⟨k.σ_mem.1, k.σ_mem.2.trans k.T_mem.2⟩
    have h1 := h.2.1.2.2.1
    rw [k.cross, (N11_3Fin.seg_ends hz hτ k.T_mem).2] at h1
    rw [k.toW, (N11_3Fin.seg_ends hz N11_3Fin.I0 k.T_mem).2]
    exact h1
  · rw [N11_3Fin.crossing_toW hB]; exact hF.box ▸ hK
  · rw [hF.outer, N11_3Fin.toV_toW hB]; exact hu.2.2
  · rw [N11_3Fin.toV_toW hB]; exact h.1

/-- The reversed path in the coordinates of a box starts where the path ends. -/
theorem start_map_rev {a : ℝ} (ha : 0 < a) (b : Curve) :
    ((b.rev).map (dilation a)).start = dilation a b.finish := by
  have hg := N17_2Rev.continuous_dilation ha
  have hb := N11_3Fin.run_cont b
  have h1 : b.rev = N11_3Fin.seg b.run 1 0 := by
    conv_lhs => rw [N11_3Fin.seg_run b]
    rw [N11_3Fin.seg_rev hb N11_3Fin.I0 N11_3Fin.I1]
  have h2 : (b.rev).map (dilation a) = N11_3Fin.seg (dilation a ∘ b.run) 1 0 := by
    rw [h1]
    exact N5_2.map_ofFun (hb.comp (by fun_prop) fun x hx => N11_3Fin.mid_mem N11_3Fin.I1 N11_3Fin.I0 hx) hg
  rw [h2, (N11_3Fin.seg_ends (hg.comp_continuousOn hb) N11_3Fin.I1 N11_3Fin.I0).1]
  rfl

/-- A good chord is launched in the closure of its region. -/
theorem image_closure_of_launch {d : ChordData} (h : d.good) : d.launch ∈ closure d.region :=
  h.2.1.2.image_closure ⟨pt 0, by
    exact Lib.N4_5.pt_mem_closure_half (by simp), rfl⟩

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
