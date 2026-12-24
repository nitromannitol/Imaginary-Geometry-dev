import IGBlueprint.Lib.N79_1DmfEdg
import IGBlueprint.Lib.N79_1DmfZig
import IGBlueprint.Lib.N79_1DmfGap
import IGBlueprint.Lib.N79_1DlvRst

/-!
# Node 79.1, line 2 of a grown cut: the reading map keeps the order along the joined piece

`bow_read`: the points of the segment and of line 1 of `J`, in their order, are read at points of the segment and of line 1 of `I`, in their order.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N79_1Dmf

open IGBlueprint N79_1Rul N79_1Dlv Set Filter Topology
open IGBlueprint.Root79Tail (Grown Closes)
open IGBlueprint.Lib.N79_1RingEdge (τ)
open scoped Real Classical

variable {I J : AnnularCut} {A B C : Curve} {T : ℝ} {Φ Φc : ℂ → ℂ}

/-- What is used of one line 1. -/
structure Held (I : AnnularCut) (B : Curve) : Prop where
  pos : 0 < I.modulus
  low : I.driver < I.force
  high : I.force < I.driver + fullTurn
  simple : B.Simple
  start : B.start = pt ((I.driver : ℂ) * Complex.I)
  fin : ∀ t ∈ Icc (0 : ℝ) 1, B.run t = pt (value (B.run t))
  lid : B.trace ⊆ lid I
  free : ∀ t ∈ Icc (I.force - fullTurn) I.force, pt ((t : ℂ) * Complex.I) ∈ B.trace → t = I.driver

theorem held_of (hI : I.marked) (hs : I.separated) {G : Curve} (ho : I.ordered (B, G)) (ht : B.trace ⊆ I.strip ∪ I.base ∪ I.oneEdge) : Held I B := by
  obtain ⟨h1, h2, -⟩ := ho.1 false
  have st : B.start = pt ((I.driver : ℂ) * Complex.I) := h2
  refine ⟨hI.2.2.2.1, by linarith [hs.1], by linarith [hs.2], h1, st, Root79TailDeep.lineFinite_of ht, ht, fun t ht' hm => ?_⟩
  by_contra hne
  refine Set.disjoint_left.1 ho.2.1 ⟨hm, fun h => hne ?_⟩ ⟨_, ⟨t, ht', rfl⟩, rfl⟩
  have h3 : (t : ℂ) * Complex.I = (I.driver : ℂ) * Complex.I := OnePoint.coe_injective ((show pt _ = B.start from h).trans st)
  exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero h3

theorem Held.base (H : Held I B) : ∀ t ∈ uIcc I.driver I.force, pt ((t : ℂ) * Complex.I) ∈ B.trace → t = I.driver := fun t ht =>
  H.free t (by rw [uIcc_of_le H.low.le] at ht; exact ⟨by linarith [ht.1, H.high], ht.2⟩)

theorem Held.zig_hi (H : Held I B) {s : ℝ} (hs : 0 ≤ s) : zig I.force I.driver B s = value (B.run s) := by
  unfold zig
  rcases hs.lt_or_eq with h | h
  · rw [ite_eq_right (not_le.2 h)]
  · subst h
    rw [ite_eq_left le_rfl, show B.run 0 = B.start from rfl, H.start]
    show _ = (I.driver : ℂ) * Complex.I
    push_cast; ring

theorem zig_lo {f d s : ℝ} (hs : s ≤ 0) : zig f d B s = ((d - s * (f - d) : ℝ) : ℂ) * Complex.I := ite_eq_left hs

theorem Held.zig_cont (H : Held I B) : ContinuousOn (zig I.force I.driver B) (Icc (-1) 1) := by
  have h1 : ContinuousOn (zig I.force I.driver B) (Icc (-1) 0) :=
    (show Continuous fun s : ℝ => ((I.driver - s * (I.force - I.driver) : ℝ) : ℂ) * Complex.I by fun_prop).continuousOn.congr fun s hs => zig_lo hs.2
  have h2 : ContinuousOn (zig I.force I.driver B) (Icc 0 1) := (value_cont H.lid H.pos).1.congr fun s hs => H.zig_hi hs.1
  have := h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc
  rwa [Icc_union_Icc_eq_Icc (by norm_num) zero_le_one] at this

theorem Held.zig_inj (H : Held I B) : InjOn (zig I.force I.driver B) (Icc (-1) 1) := by
  have hp : 0 < I.force - I.driver := sub_pos.2 H.low
  have mix : ∀ s ∈ Icc (-1 : ℝ) 1, ∀ s' ∈ Icc (-1 : ℝ) 1, s ≤ 0 → 0 < s' → zig I.force I.driver B s = zig I.force I.driver B s' → False := by
    intro s hs s' hs' h h' e
    rw [zig_lo h, H.zig_hi h'.le] at e
    have m' : s' ∈ Icc (0 : ℝ) 1 := ⟨h'.le, hs'.2⟩
    have e1 : B.run s' = pt (((I.driver - s * (I.force - I.driver) : ℝ) : ℂ) * Complex.I) := (H.fin s' m').trans (congrArg pt e.symm)
    have h1 := H.free (I.driver - s * (I.force - I.driver)) ⟨by nlinarith [H.high], by nlinarith [hs.1]⟩ (e1 ▸ ⟨s', m', rfl⟩)
    rw [h1, ← H.start] at e1
    exact h'.ne' (H.simple m' ⟨le_rfl, zero_le_one⟩ e1)
  intro s hs s' hs' e
  rcases le_or_gt s 0 with a | a <;> rcases le_or_gt s' 0 with b | b
  · rw [zig_lo a, zig_lo b] at e
    have h1 : I.driver - s * (I.force - I.driver) = I.driver - s' * (I.force - I.driver) := by exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero e
    exact mul_right_cancel₀ hp.ne' (by linarith)
  · exact (mix s hs s' hs' a b e).elim
  · exact (mix s' hs' s hs b a e.symm).elim
  · rw [H.zig_hi a.le, H.zig_hi b.le] at e
    refine H.simple ⟨a.le, hs.2⟩ ⟨b.le, hs'.2⟩ ?_
    rw [H.fin s ⟨a.le, hs.2⟩, H.fin s' ⟨b.le, hs'.2⟩, e]

/-- **The reading map keeps the order along the piece.** -/
theorem bow_read (R : Rest I J A B C T Φ Φc) (HI : Held I B) (HJ : Held J C) :
    ∃ θ : ℝ → ℝ, MapsTo θ (Icc (-1) 1) (Icc (-1) 1) ∧ MonotoneOn θ (Icc (-1) 1) ∧
      ∀ s ∈ Icc (-1 : ℝ) 1, Φc (zig J.force J.driver C s) = zig I.force I.driver B (θ s) := by
  have E := N79_1Dlm.edgeRead R.grown R.closes
  have hpI : 0 < I.force - I.driver := sub_pos.2 HI.low
  have hpJ : 0 < J.force - J.driver := sub_pos.2 HJ.low
  have hT := R.grown.time
  obtain ⟨t, ht, htA⟩ := R.pre
  have run : ∀ v ∈ Icc (0 : ℝ) 1, A.run v = B.run (t * v) := fun v hv => by rw [← htA, N48_3Fin.part_run B ht hv]
  set b : ℝ := t * T with hb
  have b0 : 0 ≤ b := mul_nonneg ht.1 hT.1.le
  have b1 : b ≤ 1 := by nlinarith [ht.1, ht.2, hT.1, hT.2, mul_nonneg ht.1 hT.1.le]
  have sub : Icc (-1) b ⊆ Icc (-1 : ℝ) 1 := Icc_subset_Icc le_rfl b1
  -- a time up to the tip on line 1 of `I`
  have early : ∀ v ∈ Icc (0 : ℝ) b, ∃ w ∈ Icc (0 : ℝ) T, B.run v = A.run w := by
    intro v hv
    rcases ht.1.lt_or_eq with h | h
    · have h1 : v / t ∈ Icc (0 : ℝ) T := ⟨div_nonneg hv.1 h.le, (div_le_iff₀ h).2 (by rw [mul_comm]; exact hv.2)⟩
      exact ⟨v / t, h1, by rw [run _ ⟨h1.1, h1.2.trans hT.2.le⟩, mul_div_cancel₀ _ h.ne']⟩
    · have h1 : v = 0 := le_antisymm (by have := hv.2; rwa [hb, ← h, zero_mul] at this) hv.1
      exact ⟨0, ⟨le_rfl, hT.1.le⟩, by rw [run 0 ⟨le_rfl, zero_le_one⟩, mul_zero, h1]⟩
  have tip : zig I.force I.driver B b = Φc (J.driver * Complex.I) := by
    rw [HI.zig_hi b0, E.tip, run T ⟨hT.1.le, hT.2.le⟩]
  have off : ∀ v ∈ Icc (-1) b, zig I.force I.driver B v ∉ Φ '' N79_1RingEdge.strip J.modulus := by
    intro v hv hm
    rcases le_or_gt v 0 with h | h
    · rw [zig_lo h] at hm
      obtain ⟨w, hw, e⟩ := hm
      have h1 := (E.maps hw).1
      rw [e] at h1
      simp at h1
    · rw [HI.zig_hi h.le] at hm
      obtain ⟨w, hw, e⟩ := early v ⟨h.le, hv.2⟩
      have := E.off 0 w hw
      rw [← e] at this
      exact this (by simpa using hm)
  have pos : ∀ v ∈ Icc (-1) b, 0 ≤ (zig I.force I.driver B v).re := by
    intro v hv
    rcases le_or_gt v 0 with h | h
    · rw [zig_lo h]; simp
    · rw [HI.zig_hi h.le]
      obtain ⟨w, hw, e⟩ := early v ⟨h.le, hv.2⟩
      rw [e]; exact E.nonneg w hw
  -- the heights of the inner edge
  have edge : ∀ s ∈ Icc (-1 : ℝ) 0, ∃ u ∈ Icc (-1) b, Φc (zig J.force J.driver C s) = zig I.force I.driver B u := by
    intro s hs
    rw [zig_lo hs.2]
    rcases (Root79Stays.arm_sets R.grown R.closes).1 (J.driver - s * (J.force - J.driver)) ⟨by nlinarith [hs.2], by nlinarith [hs.1]⟩ with ⟨x, hx, e⟩ | ⟨u, hu, e⟩
    · have h1 : 0 ≤ (x - I.driver) / (I.force - I.driver) := div_nonneg (by linarith [hx.1]) hpI.le
      have h2 : (x - I.driver) / (I.force - I.driver) ≤ 1 := (div_le_one hpI).2 (by linarith [hx.2])
      refine ⟨-((x - I.driver) / (I.force - I.driver)), ⟨by linarith, by linarith⟩, ?_⟩
      rw [e, zig_lo (by linarith)]
      congr 2; field_simp; ring
    · have hTu : T * u ∈ Icc (0 : ℝ) T := ⟨mul_nonneg hT.1.le hu.1, mul_le_of_le_one_right hT.1.le hu.2⟩
      refine ⟨t * (T * u), ⟨by linarith [mul_nonneg ht.1 hTu.1], mul_le_mul_of_nonneg_left hTu.2 ht.1⟩, ?_⟩
      rw [e, HI.zig_hi (mul_nonneg ht.1 hTu.1), N48_3Fin.part_run A ⟨hT.1.le, hT.2.le⟩ hu, run _ ⟨hTu.1, hTu.2.trans hT.2.le⟩]
  choose! ω hω eω using edge
  have ω0 : ω 0 = b := by
    have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 0 := ⟨by norm_num, le_rfl⟩
    refine HI.zig_inj (sub (hω 0 h0)) (sub ⟨by linarith, le_rfl⟩) ?_
    rw [← eω 0 h0, tip, zig_lo le_rfl]
    congr 2; push_cast; ring
  have ωm : ∀ s ∈ Icc (-1 : ℝ) 0, ∀ s' ∈ Icc (-1 : ℝ) 0, s ≤ s' → ω s ≤ ω s' := by
    intro s hs s' hs' h
    rcases h.lt_or_eq with h | rfl
    swap
    · exact le_rfl
    rcases hs'.2.lt_or_eq with h' | rfl
    swap
    · rw [ω0]; exact (hω s hs).2
    rcases (hω s hs).2.lt_or_eq with h3 | h3
    · have e1 := eω s hs
      have e2 := eω s' hs'
      rw [zig_lo hs.2] at e1
      rw [zig_lo hs'.2] at e2
      exact edge_later E (HI.zig_cont.mono sub) (HI.zig_inj.mono sub) (by rw [zig_lo (by norm_num)]; simp) pos tip off (y := J.driver - s' * (J.force - J.driver))
        (y' := J.driver - s * (J.force - J.driver)) (by nlinarith) (by nlinarith) (hω s' hs') ⟨(hω s hs).1, h3⟩ e2 e1
    · -- only the tip is read at the tip
      exfalso
      have e1 := eω s hs
      rw [h3, tip, zig_lo hs.2] at e1
      have inj := (Root79Tail.base_inj R.grown R.closes).1 0
      have e2 : J.driver - s * (J.force - J.driver) = J.driver := inj
        ⟨by push_cast; nlinarith [hs.2], by push_cast; have := HJ.high; unfold fullTurn at this; nlinarith [hs.1]⟩ ⟨by simp, by simp; positivity⟩ e1
      nlinarith
  -- the rest of the line
  obtain ⟨T₀, hT₀, eR⟩ := R.rest
  obtain ⟨θ, hθ, eθ⟩ := N79_1Dln.clock_of_tail (C := C) HI.simple (σ := 1) ⟨one_pos, le_rfl⟩ hT₀ ((cont_lid R.closes HJ.pos).mono HJ.lid)
    (by rw [N60_4Fin.part_all]; exact eR)
  rw [one_mul] at hθ
  have T₀b : T₀ = b := by
    refine HI.simple ⟨hT₀.1, hT₀.2.le⟩ ⟨b0, b1⟩ ?_
    have h1 := eθ 0 ⟨le_rfl, zero_le_one⟩
    rw [hθ.zero hT₀.2.le, show C.run 0 = C.start from rfl, HJ.start] at h1
    rw [← h1, ← run T ⟨hT.1.le, hT.2.le⟩, E.fin T ⟨hT.1.le, le_rfl⟩, ← E.tip]; rfl
  have late : ∀ s ∈ Icc (0 : ℝ) 1, Φc (value (C.run s)) = zig I.force I.driver B (θ s) := by
    intro s hs
    have h1 := (hθ.maps hs).1
    rw [HI.zig_hi (hT₀.1.trans h1), ← eθ s hs]; rfl
  refine ⟨fun s => if s ≤ 0 then ω s else θ s, fun s hs => ?_, fun s hs s' hs' h => ?_, fun s hs => ?_⟩
  · show (if s ≤ 0 then ω s else θ s) ∈ _
    rcases le_or_gt s 0 with a | a
    · rw [ite_eq_left a]; exact sub (hω s ⟨hs.1, a⟩)
    · rw [ite_eq_right (not_le.2 a)]
      have h1 := hθ.maps (⟨a.le, hs.2⟩ : s ∈ Icc (0 : ℝ) 1)
      exact ⟨by linarith [h1.1, hT₀.1], h1.2⟩
  · show (if s ≤ 0 then ω s else θ s) ≤ (if s' ≤ 0 then ω s' else θ s')
    rcases le_or_gt s 0 with a | a <;> rcases le_or_gt s' 0 with c | c
    · rw [ite_eq_left a, ite_eq_left c]; exact ωm s ⟨hs.1, a⟩ s' ⟨hs'.1, c⟩ h
    · rw [ite_eq_left a, ite_eq_right (not_le.2 c)]
      exact (hω s ⟨hs.1, a⟩).2.trans (T₀b ▸ (hθ.maps ⟨c.le, hs'.2⟩).1)
    · linarith
    · rw [ite_eq_right (not_le.2 a), ite_eq_right (not_le.2 c)]; exact hθ.mono ⟨a.le, hs.2⟩ ⟨c.le, hs'.2⟩ h
  · show _ = zig I.force I.driver B (if s ≤ 0 then ω s else θ s)
    rcases le_or_gt s 0 with a | a
    · rw [ite_eq_left a]; exact eω s ⟨hs.1, a⟩
    · rw [ite_eq_right (not_le.2 a), HJ.zig_hi a.le]; exact late s ⟨a.le, hs.2⟩

end IGBlueprint.Lib.N79_1Dmf
