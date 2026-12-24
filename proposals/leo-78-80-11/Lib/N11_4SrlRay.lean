import IGBlueprint.Lib.N11_4SqmDefs
import IGBlueprint.Lib.N11_4SdjEnd
import IGBlueprint.Lib.N11_4SdjEvt
import IGBlueprint.Lib.N11_4SdyVal
import IGBlueprint.Lib.N11_4SsaPos

/-! # Node 11.4, the second end: the piece of the wall

`ray_arc`: `rayArc` is a simple arc on the closed ray. `ray_conn`: the closed ray beyond a level is connected (serves both ends). -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N11_4Srl

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sdj
open IGBlueprint.Lib.N11_4Sqm (rayTop rayArc)
open IGBlueprint.Lib.N12_2Fin (tip level_iff near_iff)

/-- **The piece of the wall is a simple arc on the ray.** -/
theorem ray_arc (J : Junction) (hL : 0 < J.L) (s : Side) (bx : Prop) : (rayArc J s bx).Simple ∧ (rayArc J s bx).trace ⊆ closure s.physicalRay := by
  set e := J.e with he
  set c := e.outward (alongRay s) with hc
  set h := rayTop J bx with hh
  have h0 : 0 ≤ h := by rw [hh]; unfold rayTop; split_ifs <;> linarith
  have cr := N11_3Fin.run_cont c
  have ch := N11_4Sdy.ray_half s
  have cs : c.Simple := N12_2Fin.out_simple (N11_4Sdy.ray_simple s)
  have ct : c.trace = closure s.physicalRay := by rw [hc, N12_2Fin.out_trace, N11_4Sdy.ray_tr]
  have st : c.start = tip e := N12_2Fin.out_start ch
  have fi : c.finish = tip (oth e) := N12_2Fin.out_finish ch
  have clo : ∀ d, IsClosed (extendedLevel e d) := fun d => N14_1.isClosed_atLevel _
  obtain ⟨t, E, -⟩ := endAt_flat' (e := e) (h := h) (r := h - 1) (σ := s) cs st (by
    rw [fi]
    have h3 := N11_4Ssa.tip_far (oth e) h
    rwa [oth_oth] at h3) (by linarith) (ct ▸ inter_subset_left)
  have t1 : t < 1 := lt_of_le_of_ne E.mem.2 fun k => by
    have h1 := E.at_w
    rw [k, show c.run 1 = tip (oth e) from fi] at h1
    obtain ⟨a1, a2, -⟩ := level_iff.1 h1
    revert a1 a2
    cases e <;> intro a1 a2
    exacts [a2 rfl, a1 rfl]
  have e1 : c.through (extendedLevel e h) = seg c.run 0 t := by
    have := seg_through_eq cr I0 I1 (clo h) E.mem (fun y hy hyt => by rw [show (0 : ℝ) + (1 - 0) * y = y by ring]; exact E.w_off y hy hyt)
      (by rw [show (0 : ℝ) + (1 - 0) * t = t by ring]; exact E.at_w)
    rwa [← seg_run, show (0 : ℝ) + (1 - 0) * t = t by ring] at this
  have e2 : c.after (seg c.run 0 t) = seg c.run t 1 := by
    have := seg_after cr I0 I1 E.mem
    rwa [← seg_run, show (0 : ℝ) + (1 - 0) * t = t by ring] at this
  obtain ⟨x, hx, -, k2, k3⟩ := seg_through cr E.mem I1 (clo (-(6 * J.L)))
  have e3 : rayArc J s bx = seg c.run t (t + (1 - t) * x) := by
    show (c.after (c.through (extendedLevel e h))).through (extendedLevel e (-(6 * J.L))) = _
    rw [e1, e2, k3]
  have x0 : 0 < x := lt_of_le_of_ne hx.1 fun k => by
    have h1 := k2 (by rw [← k]; exact one_pos)
    rw [← k, mul_zero, add_zero] at h1
    have h2 := (level_iff.1 h1).2.2
    have h3 := (level_iff.1 E.at_w).2.2
    linarith
  have hlt : t < t + (1 - t) * x := by have := mul_pos (sub_pos.2 t1) x0; linarith
  have hm : t + (1 - t) * x ∈ unitInterval := ⟨E.mem.1.trans hlt.le, by nlinarith [hx.2]⟩
  rw [e3]
  refine ⟨simple_part cs cr E.mem hm hlt, ?_⟩
  rw [N11_3Fin.seg_trace cr E.mem hm, uIcc_of_le hlt.le, ← ct]
  exact image_mono (Icc_subset_Icc E.mem.1 hm.2)

/-- Beyond or at the level `d`. -/
theorem beyond_iff {e : End} {d : ℝ} {q : Sph} : q ∈ e.near d ∪ extendedLevel e d ↔ q = tip e ∨ (q ≠ pt 0 ∧ q ≠ pole ∧ d ≤ e.sign * level q) := by
  constructor
  · rintro (h | h)
    · exact (near_iff.1 h).imp id fun h => ⟨h.1, h.2.1, h.2.2.le⟩
    · obtain ⟨h1, h2, h3⟩ := level_iff.1 h; exact Or.inr ⟨h1, h2, h3.ge⟩
  · rintro (h | ⟨h1, h2, h3⟩)
    · exact Or.inl (near_iff.2 (Or.inl h))
    · rcases h3.eq_or_lt with h | h
      · exact Or.inr (level_iff.2 ⟨h1, h2, h.symm⟩)
      · exact Or.inl (near_iff.2 (Or.inr ⟨h1, h2, h⟩))

/-- **The closed ray beyond a level is connected.** -/
theorem ray_conn (e : End) (s : Side) (d : ℝ) : IsPreconnected (closure s.physicalRay ∩ (e.near d ∪ extendedLevel e d)) := by
  set c := e.outward (alongRay s) with hc
  have cr := N11_3Fin.run_cont c
  have ch := N11_4Sdy.ray_half s
  have cs : c.Simple := N12_2Fin.out_simple (N11_4Sdy.ray_simple s)
  have ct : c.trace = closure s.physicalRay := by rw [hc, N12_2Fin.out_trace, N11_4Sdy.ray_tr]
  have st : c.start = tip e := N12_2Fin.out_start ch
  have fi : c.finish = tip (oth e) := N12_2Fin.out_finish ch
  have t0 : tip e ∈ closure s.physicalRay ∩ (e.near d ∪ extendedLevel e d) := ⟨ct ▸ st ▸ ⟨0, I0, rfl⟩, beyond_iff.2 (Or.inl rfl)⟩
  refine isPreconnected_of_forall (tip e) fun q hq => ?_
  rcases beyond_iff.1 hq.2 with rfl | ⟨q1, q2, q3⟩
  · exact ⟨{tip e}, singleton_subset_iff.2 t0, rfl, rfl, isPreconnected_singleton⟩
  set h := e.sign * level q with hh
  have ex : ∀ r < h, ∃ t, EndAt (extendedLevel e h) (extendedLevel e h) (e.near r) c.run t t := fun r hr => by
    obtain ⟨t, E, -⟩ := endAt_flat' (e := e) (h := h) (r := r) (σ := s) cs st (by
      rw [fi]
      have h3 := N11_4Ssa.tip_far (oth e) h
      rwa [oth_oth] at h3) hr (ct ▸ inter_subset_left)
    exact ⟨t, E⟩
  obtain ⟨t, E⟩ := ex (h - 1) (by linarith)
  have mem : ∀ u ∈ Icc 0 t, c.run u ∈ closure s.physicalRay := fun u hu => ct ▸ ⟨u, ⟨hu.1, hu.2.trans E.mem.2⟩, rfl⟩
  refine ⟨c.run '' Icc 0 t, ?_, ⟨0, ⟨le_rfl, E.mem.1⟩, st⟩, ⟨t, ⟨E.mem.1, le_rfl⟩, ?_⟩, isPreconnected_Icc.image _ (cr.mono fun u hu => ⟨hu.1, hu.2.trans E.mem.2⟩)⟩
  · rintro _ ⟨u, hu, rfl⟩
    refine ⟨mem u hu, beyond_iff.2 ?_⟩
    have key : ∀ r < h, c.run u ∈ e.near r := fun r hr => by
      obtain ⟨t', E'⟩ := ex r hr
      have : t' = t := by
        rcases lt_trichotomy t' t with k | k | k
        · exact absurd E'.at_w (E.w_off t' E'.mem k)
        · exact k
        · exact absurd E.at_w (E'.w_off t E.mem k)
      exact E'.near u (this ▸ hu)
    by_cases k : c.run u = tip e
    · exact Or.inl k
    · obtain ⟨a1, a2, -⟩ := (near_iff.1 (key (h - 1) (by linarith))).resolve_left k
      refine Or.inr ⟨a1, a2, q3.trans (le_of_forall_lt fun r hr => ?_)⟩
      exact ((near_iff.1 (key r hr)).resolve_left k).2.2
  · exact N12_2Fin.ray_unique (mem t ⟨E.mem.1, le_rfl⟩) hq.1 E.at_w (level_iff.2 ⟨q1, q2, rfl⟩)

end IGBlueprint.Lib.N11_4Srl
