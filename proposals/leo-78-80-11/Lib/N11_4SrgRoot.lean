import IGBlueprint.Lib.N11_4SrgPth
import IGBlueprint.Lib.N11_4SrcSit

/-! # Node 11.4, the middle of a walk: `OrderStepFree`, the order for the gate `1` at an end without a box

`slb_of`: a bank which lies in `N`, on its arc and in `C` (`N11_4Src.Flank`) runs through these three in this order. `orderStepFree`: **`OrderStepFree`** (A7). -/

set_option autoImplicit false
open Set Filter Topology
open scoped Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Srg
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdn
open IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Sdm IGBlueprint.Lib.N11_4Sqg
open IGBlueprint.Lib.N11_4Sdj (dir)
open IGBlueprint.Lib.N11_3Fin (I0 I1)
open IGBlueprint.Lib.N12_2Fin (tip)
open IGBlueprint.Lib.N11_4Sqm (mem_up)
open IGBlueprint.Lib.N11_4Src (Flank zt zt_tip)

local notation "I" => unitInterval

variable {A : Scheme} {Φ : Strand A} {N₀ : ℕ} {B₀ : ℝ} {z : Pt} {N C : Set Sph} {a c : Curve}

/-- An interval of times at which a path lies in `N` or in `C` lies in one of the two. -/
theorem one_of {G : ℝ → Sph} (hN : IsClosed N) (hC : IsClosed C) (hd : ∀ p, p ∈ N → p ∈ C → False) {x y : ℝ} (hG : ContinuousOn G (Icc x y))
    (h : ∀ u ∈ Icc x y, G u ∈ N ∨ G u ∈ C) {u₀ : ℝ} (h0 : u₀ ∈ Icc x y) : (G u₀ ∈ N → ∀ u ∈ Icc x y, G u ∈ N) ∧ (G u₀ ∈ C → ∀ u ∈ Icc x y, G u ∈ C) := by
  have cn : IsPreconnected (G '' Icc x y) := isPreconnected_Icc.image _ hG
  have cov : G '' Icc x y ⊆ N ∪ C := by rintro _ ⟨u, hu, rfl⟩; exact h u hu
  have key := isPreconnected_closed_iff.1 cn N C hN hC cov
  constructor
  · intro k u hu
    refine (h u hu).resolve_right fun k' => ?_
    obtain ⟨p, -, p1, p2⟩ := key ⟨_, mem_image_of_mem G h0, k⟩ ⟨_, mem_image_of_mem G hu, k'⟩
    exact hd p p1 p2
  · intro k u hu
    refine (h u hu).resolve_left fun k' => ?_
    obtain ⟨p, -, p1, p2⟩ := key ⟨_, mem_image_of_mem G hu, k'⟩ ⟨_, mem_image_of_mem G h0, k⟩
    exact hd p p1 p2

/-- **A bank runs through `N`, its arc and `C` in this order.** -/
theorem slb_of (T : N11_4Src.Sit Φ N₀ B₀ z N C) (F : Flank Φ N C c a) (hs : c.Simple) (hh : halfChord c) : ∃ σ τ, Slb Φ N C (frm Φ c) a σ τ := by
  have cF := frm_cont Φ c
  have iF := frm_inj Φ hs
  have cG : ContinuousOn (fun u => zt Φ (frm Φ c u)) I := (zm_cont _ _).comp_continuousOn cF
  have iG : InjOn (fun u => zt Φ (frm Φ c u)) I := fun u hu v hv h => iF hu hv (zm_inj _ _ h)
  have G0 : zt Φ (frm Φ c 0) ∈ N := by rw [frm_zero Φ hh, zt_tip]; exact T.tipN
  have G1 : zt Φ (frm Φ c 1) ∈ C := by rw [frm_one Φ hh, zt_tip]; exact T.tipC
  have ex : ∀ s ∈ I, ∃ u ∈ I, zt Φ (frm Φ c u) = a.run s ∧ ∀ v ∈ Icc 0 u, frm Φ c v ∈ wnd Φ Φ.a := fun s hs => F.reach _ ⟨s, hs, rfl⟩
  choose! κ k1 k2 k3 using ex
  have ck : ContinuousOn κ I := inv_cont isCompact_Icc cG iG k1 ((N11_3Fin.run_cont a).congr fun s hs => k2 s hs)
  have ik : InjOn κ I := fun s hs s' hs' e => F.arc.simple hs hs' (by rw [← k2 s hs, ← k2 s' hs', e])
  -- off the times of the arc the bank lies in one of the two sets
  have off : ∀ u ∈ I, (∀ s ∈ I, κ s ≠ u) → zt Φ (frm Φ c u) ∈ N ∨ zt Φ (frm Φ c u) ∈ C := fun u hu h => by
    rcases F.cov _ ((frm_trace Φ c).2 ⟨u, hu, rfl⟩) with k | k | ⟨s, hs, e⟩
    · exact Or.inl k
    · exact Or.inr k
    · exact absurd (iG (k1 s hs) hu ((k2 s hs).trans e)) (h s hs)
  have st : zt Φ (frm Φ c (κ 0)) ∈ N := by rw [k2 0 I0]; exact F.arc.start
  have fi : zt Φ (frm Φ c (κ 1)) ∈ C := by rw [k2 1 I1]; exact F.arc.finish
  have hNc := T.H.pair.nClosed
  have hCc := T.H.pair.cClosed
  have mono : StrictMonoOn κ I := by
    rcases ck.strictMonoOn_of_injOn_Icc' zero_le_one ik with m | m
    · exact m
    exfalso
    have hi : ∀ u ∈ Icc (κ 0) 1, zt Φ (frm Φ c u) ∈ N ∨ zt Φ (frm Φ c u) ∈ C := fun u hu => by
      rcases hu.1.eq_or_lt with e | h
      · exact Or.inl (e ▸ st)
      · exact off u ⟨(k1 0 I0).1.trans hu.1, hu.2⟩ fun s hs e => absurd (m.antitoneOn I0 hs hs.1) (not_le.2 (e ▸ h))
    have := (one_of hNc hCc (fun p => T.disj) (cG.mono (Icc_subset_Icc_left (k1 0 I0).1)) hi ⟨le_rfl, (k1 0 I0).2⟩).1 st 1 ⟨(k1 0 I0).2, le_rfl⟩
    exact T.disj this G1
  refine ⟨κ 0, κ 1, (k1 0 I0).1, mono I0 I1 zero_lt_one, ?_, ⟨κ, ck, mono, rfl, rfl, fun s hs => ?_⟩, fun u hu => mem_up.2 ?_, fun u hu => mem_up.2 ?_, k3 1 I1⟩
  · refine lt_of_le_of_ne (k1 1 I1).2 fun e => ?_
    have h1 := k3 1 I1 (κ 1) ⟨(k1 1 I1).1, le_rfl⟩
    rw [e, frm_one Φ hh] at h1
    have h2 := N11_4Ssa.tip_far Φ.b (Φ.h Φ.a - 40 * Φ.L)
    rw [show N11_4Sdj.oth Φ.b = Φ.a from N11_4Sdj.oth_B _] at h2
    exact h2 h1
  · rw [← k2 s hs]; exact (zm_inj Φ.a (Φ.h Φ.a) (zm_dil Φ.a _ _)).symm
  · refine (one_of hNc hCc (fun p => T.disj) (cG.mono (Icc_subset_Icc_right (k1 0 I0).2)) (fun u hu => ?_) ⟨(k1 0 I0).1, le_rfl⟩).1 st u hu
    rcases hu.2.eq_or_lt with e | h
    · exact Or.inl (e ▸ st)
    · exact off u ⟨hu.1, hu.2.trans (k1 0 I0).2⟩ fun s hs e => absurd (mono.monotoneOn I0 hs hs.1) (not_le.2 (e ▸ h))
  · refine (one_of hNc hCc (fun p => T.disj) (cG.mono (Icc_subset_Icc_left (k1 1 I1).1)) (fun u hu => ?_) ⟨le_rfl, (k1 1 I1).2⟩).2 fi u hu
    rcases hu.1.eq_or_lt with e | h
    · exact Or.inr (e ▸ fi)
    · exact off u ⟨(k1 1 I1).1.trans hu.1, hu.2⟩ fun s hs e => absurd (mono.monotoneOn hs I1 hs.2) (not_le.2 (e ▸ h))

/-- The wall as a flank: at a flat end the flank is the wall as far as the window goes. -/
theorem flank_flat (T : N11_4Src.Sit Φ N₀ B₀ z N C) (hf : Flat Φ.i Φ.a Φ.u) : Flank Φ N C (flk Φ z.x z.y Φ.s) (N11_4Sqg.rayArc Φ.J₀ Φ.s) := by
  obtain ⟨φ, V, L, -⟩ := T.r.1.lane
  set η := flk Φ z.x z.y Φ.s with hη
  have F := T.flank_ray
  have ew : η.trace = wal Φ z.y := N11_4Sha.flk_wal z.x z.y
  have wr : wal Φ z.y ∩ wnd Φ Φ.a = closure Φ.s.physicalRay ∩ wnd Φ Φ.a :=
    N11_4Sha.ray_wal T.r.1.around.first fun hi => by unfold Flat at hf; rw [hi] at hf; exact le_of_eq hf
  have tr : (alongRay Φ.s).trace = closure Φ.s.physicalRay := N11_4Sdy.ray_tr Φ.s
  have cη := frm_cont Φ η
  have cR := frm_cont Φ (alongRay Φ.s)
  have Wo : IsOpen (wnd Φ Φ.a) := N10_9Fin.isOpen_near _ _
  have key : ∀ u ∈ I, (∀ v ∈ Icc 0 u, frm Φ (alongRay Φ.s) v ∈ wnd Φ Φ.a) →
      ∃ v ∈ I, frm Φ η v = frm Φ (alongRay Φ.s) u ∧ ∀ w ∈ Icc 0 v, frm Φ η w ∈ wnd Φ Φ.a := by
    intro u hu h1
    -- the first time of the flank outside the window
    have n1 : frm Φ η 1 ∉ wnd Φ Φ.a := by
      rw [frm_one Φ L.chord]
      have h2 := N11_4Ssa.tip_far Φ.b (Φ.h Φ.a - 40 * Φ.L)
      rwa [show N11_4Sdj.oth Φ.b = Φ.a from N11_4Sdj.oth_B _] at h2
    have K : IsCompact (I ∩ frm Φ η ⁻¹' (wnd Φ Φ.a)ᶜ) :=
      isCompact_Icc.of_isClosed_subset (cη.preimage_isClosed_of_isClosed isClosed_Icc Wo.isClosed_compl) inter_subset_left
    obtain ⟨v₀, ⟨hv, hv'⟩, least⟩ := K.exists_isLeast ⟨1, I1, n1⟩
    have bef : ∀ v ∈ I, v < v₀ → frm Φ η v ∈ wnd Φ Φ.a := fun v hv1 h2 => by
      by_contra k
      exact absurd (least ⟨hv1, k⟩) (not_le.2 h2)
    -- the clock of the flank on the wall
    have sv : Icc 0 v₀ ⊆ I := Icc_subset_Icc_right hv.2
    have v0 : 0 < v₀ := lt_of_le_of_ne hv.1 fun e => hv' (by rw [← e, frm_zero Φ L.chord]; exact N12_2Fin.tip_near _ _)
    have onR : ∀ v ∈ Icc 0 v₀, frm Φ η v ∈ (alongRay Φ.s).trace := fun v hv1 => by
      have h2 : ∀ v ∈ Ico 0 v₀, frm Φ η v ∈ closure Φ.s.physicalRay := fun v hv2 =>
        (wr.subset ⟨ew ▸ (frm_trace Φ η).2 ⟨v, sv ⟨hv2.1, hv2.2.le⟩, rfl⟩, bef v (sv ⟨hv2.1, hv2.2.le⟩) hv2.2⟩).1
      have c1 : ContinuousOn (frm Φ η) (closure (Ico 0 v₀)) := by rw [closure_Ico v0.ne]; exact cη.mono sv
      have := c1.image_closure (mem_image_of_mem (frm Φ η) (by rw [closure_Ico v0.ne]; exact hv1 : v ∈ closure (Ico 0 v₀)))
      exact tr ▸ closure_minimal (by rintro _ ⟨v, hv, rfl⟩; exact h2 v hv) isClosed_closure this
    have rs : (alongRay Φ.s).Simple := N7_3Fin.alongRay_simple Φ.s
    have ex : ∀ v ∈ Icc 0 v₀, ∃ r ∈ I, frm Φ (alongRay Φ.s) r = frm Φ η v := fun v hv1 => (frm_trace Φ _).1 (onR v hv1)
    choose! k k1 k2 using ex
    have ck : ContinuousOn k (Icc 0 v₀) := inv_cont isCompact_Icc cR (frm_inj Φ rs) k1 ((cη.mono sv).congr fun v hv1 => k2 v hv1)
    have m0 : (0 : ℝ) ∈ Icc 0 v₀ := ⟨le_rfl, hv.1⟩
    have m1 : v₀ ∈ Icc 0 v₀ := ⟨hv.1, le_rfl⟩
    have k0 : k 0 = 0 := frm_inj Φ rs (k1 0 m0) I0 (by rw [k2 0 m0, frm_zero Φ L.chord, frm_zero Φ (N9_4Fin.ray_chord Φ.s)])
    have ku : u < k v₀ := by
      by_contra c
      have := h1 (k v₀) ⟨(k1 v₀ m1).1, not_lt.1 c⟩
      exact hv' (k2 v₀ m1 ▸ this)
    obtain ⟨v, hv1, e1⟩ := intermediate_value_Icc hv.1 ck ⟨by rw [k0]; exact hu.1, ku.le⟩
    have hlt : v < v₀ := lt_of_le_of_ne hv1.2 fun e2 => by rw [← e1, e2] at ku; exact lt_irrefl _ ku
    exact ⟨v, sv hv1, by rw [← k2 v hv1, e1], fun w hw => bef w ⟨hw.1, hw.2.trans (sv hv1).2⟩ (hw.2.trans_lt hlt)⟩
  refine ⟨F.arc, fun p hp => ?_, fun q hq => ?_, fun p hp hC => ?_⟩
  · by_cases k : p ∈ wnd Φ Φ.a
    · exact F.cov p (tr ▸ (wr.subset ⟨ew ▸ hp, k⟩).1)
    · exact Or.inr (Or.inl (T.out (L.chord.2.2 hp) k))
  · obtain ⟨u, hu, e, h1⟩ := F.reach q hq
    obtain ⟨v, hv, e1, h2⟩ := key u hu h1
    exact ⟨v, hv, by show zt Φ (frm Φ η v) = q; rw [e1]; exact e, h2⟩
  · have k : p ∈ wnd Φ Φ.a := by
      by_contra k
      exact hC (T.out (L.chord.2.2 hp) k)
    obtain ⟨u, hu, e, h1⟩ := F.run p (tr ▸ (wr.subset ⟨ew ▸ hp, k⟩).1) hC
    obtain ⟨v, hv, e1, h2⟩ := key u hu h1
    exact ⟨v, hv, e1.trans e, h2⟩

/-- **A7 of `SetStepA`: the order for the gate `1` at an end without a box.** -/
theorem orderStepFree : OrderStepFree := by
  intro A Φ N₀ B₀ z N C S H hz hb
  have T : N11_4Src.Sit Φ N₀ B₀ z N C := ⟨S, H, hz⟩
  have h := hz.1
  obtain ⟨φ, V, L, -⟩ := h.lane
  obtain ⟨σ, τ, X⟩ := slb_of T T.flank_x.1 L.mid.2.1 L.mid.1
  have FY : Flank Φ N C (flk Φ z.x z.y Φ.s) (arcY Φ (key Φ z)) := by
    rcases (N11_4Sdj.states Φ.i Φ.a Φ.u).resolve_left hb with hf | ht
    · have nt : ¬Twin Φ.i Φ.a Φ.u := fun k => by
        unfold Flat at hf; rw [k.1] at hf
        exact k.2.ne' hf
      unfold arcY
      rw [ite_eq_right hb, ite_eq_right nt]; exact flank_flat T hf
    · have e : flk Φ z.x z.y Φ.s = z.y := by unfold flk; rw [ite_eq_left rfl, ht.1]; rfl
      rw [e]; exact (T.flank_twin ht).1
  obtain ⟨σ', τ', Y⟩ := slb_of T FY L.simple L.chord
  obtain ⟨P₂, h1, h2, h3, h4, h5, h6⟩ := rest T.geo S.b₀ h hb Y fun p hp hn => mem_up.2 (T.out hp hn)
  exact order_free T.geo S.b₀ h X Y h1 h2 h3 h4 h5 h6

end IGBlueprint.Lib.N11_4Srg
