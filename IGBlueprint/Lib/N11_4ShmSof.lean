import IGBlueprint.Lib.N11_4ShbPth
import IGBlueprint.Lib.N59_2FinBase

/-! # Node 11.4, `KeepStep`: the clause `Sofar`

`startIn_pre`: a beginning of a path which starts like a central arc starts like a beginning of one. `sofar_pre`: **a beginning of the arc of a walk of `Mid` which ends off the
window of the first end is `Sofar`.** -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Shm
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N7_3Fin IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda
open IGBlueprint.Lib.N11_4Sdm (wnd Sofar)
open IGBlueprint.Lib.N11_4Shb (pre_refl pre_sub pre_start pre_total join_pre join_start after_nc const_of simple_nt arc_start front_path)
open IGBlueprint.Lib.N11_4Sdj (Geo)

local notation "I" => unitInterval

variable {A : Scheme} {Φ : Strand A} {y c m : Curve} {J J' : Curve} {K : Set Curve} {e : End} {l l' : ℝ}

theorem startIn_pre (h : startIn K e l l' J) (hp : J'.Prefix J) (hl : l' ≤ l) (h1 : J'.finish ∉ e.near (-l)) :
    startIn {c | ∃ c' ∈ K, c.Prefix c'} e l l' J' := by
  obtain ⟨t, ht, hK, h2, h3⟩ := h
  obtain ⟨τ, hτ, rfl⟩ := hp
  rcases le_or_gt τ t with h4 | h4
  · refine ⟨1, ⟨zero_le_one, le_rfl⟩, ⟨J.part 0 t, hK, ?_⟩, h1, fun u hu => ?_⟩
    · rw [N1_1.part_zero_one]
      exact N63_6Fin.part_part' J ht hτ h4
    · rw [le_antisymm hu.2 hu.1]
      exact fun h5 => h1 (N11_4Rdn.near_mono (by linarith) h5)
  · have τ0 : 0 < τ := ht.1.trans_lt h4
    have t'I : t / τ ∈ I := ⟨div_nonneg ht.1 τ0.le, (div_le_one τ0).2 h4.le⟩
    have e1 : τ * (t / τ) = t := mul_div_cancel₀ _ τ0.ne'
    refine ⟨t / τ, t'I, ⟨_, hK, ?_⟩, ?_, fun u hu => ?_⟩
    · rw [N1_1.part_part J hτ t'I, e1]; exact pre_refl _
    · rw [N17_1Fin.part_run J hτ t'I, e1]; exact h2
    · have uI : u ∈ I := ⟨t'I.1.trans hu.1, hu.2⟩
      rw [N17_1Fin.part_run J hτ uI]
      refine h3 _ ⟨?_, (unitInterval.mul_mem hτ uI).2⟩
      rw [← e1]; exact mul_le_mul_of_nonneg_left hu.1 τ0.le

theorem after_self (m : Curve) : (m.after m).trace ⊆ {m.finish} := by
  by_cases hn : m.trace.Nontrivial
  · have e := N8_4Fin.join_const m
    have h := after_nc (P := m) (Y := Curve.const m.finish) (N11_4Shb.const_start _).symm (by rw [e]; exact hn)
    rw [e] at h
    rw [h, DefectA06.trace_const]
  · obtain ⟨e1, e2⟩ := N64_2Fin.join_after (pre_refl m)
    have h : (m.after m).trace ⊆ m.trace := by conv_rhs => rw [← e1, trace_join e2]
                                               exact subset_union_right
    intro q hq
    exact not_nontrivial_iff.1 hn (h hq) (finish_mem m)

/-- What is left after a common first part. -/
theorem after_sub {d m C : Curve} (hC : C.trace.Nontrivial) (h : d.Prefix m) (h' : m.Prefix C) : (m.after d).trace ⊆ (C.after d).trace := by
  obtain ⟨e1, e2⟩ := N64_2Fin.join_after h
  obtain ⟨e3, e4⟩ := N64_2Fin.join_after h'
  set z := m.after d
  set z' := C.after m
  have h1 : z.finish = z'.start := by rw [← e4, ← e1, N11_4Shb.join_finish e2]
  have e5 : C = d.join (z.join z') := by rw [← N8_2Arc.join_assoc e2 h1, e1, e3]
  have h2 : C.after d = z.join z' := by
    rw [e5] at hC ⊢
    exact after_nc (e2.trans (join_start h1).symm) hC
  rw [h2, trace_join h1]; exact subset_union_left

/-- **A beginning of the arc which ends off the window of the first end.** -/
theorem sofar_pre (G : Geo Φ) (M : Φ.Mid y c) (hm : m.Prefix (Φ.arc c)) (hf : m.finish ∉ wnd Φ Φ.a) : Sofar Φ y (Φ.front c) m := by
  have L0 := G.pos
  have cz := N11_4Rdn.zm_cont Φ.a (Φ.h Φ.a)
  have pz : (zoomEnd Φ.a (Φ.h Φ.a) m).Prefix (zoomEnd Φ.a (Φ.h Φ.a) (Φ.arc c)) := N60_4Fin.prefix_map hm cz.continuousOn
  have ends : ∀ o : Curve, (zoomEnd Φ.a (Φ.h Φ.a) o).start = N11_4Rdn.zm Φ.a (Φ.h Φ.a) o.start ∧ (zoomEnd Φ.a (Φ.h Φ.a) o).finish = N11_4Rdn.zm Φ.a (Φ.h Φ.a) o.finish :=
    fun o => ⟨(N59_2Fin.map_facts' isCompact_univ (subset_univ _) cz.continuousOn).1, (N59_2Fin.map_facts' isCompact_univ (subset_univ _) cz.continuousOn).2.1⟩
  constructor
  · intro hb
    obtain ⟨h1, h2⟩ := M.boxed₀ hb
    have lk : (Φ.front c).1.finish = m.start := by rw [(front_path G c).2, arc_start, ← pre_start hm]
    have lz : (zoomEnd Φ.a (Φ.h Φ.a) (Φ.front c).1).finish = (zoomEnd Φ.a (Φ.h Φ.a) m).start := by rw [(ends _).2, (ends _).1, lk]
    refine ⟨startIn_pre h1 (join_pre lz pz) (by linarith) ?_, h2.mono_left (pre_sub pz)⟩
    rw [N11_4Shb.join_finish lz, (ends _).2]
    intro h3
    have h4 := (N11_4.zoom_mem_near _ _ _ _).1 h3
    exact hf (N11_4Rdn.near_mono (by linarith) h4)
  · intro hb
    obtain ⟨d, hd, h1, h2, h3⟩ := M.free₀ hb
    rcases pre_total hd hm with h | h
    · exact ⟨d, h, h1.mono_left (after_sub (simple_nt M.simple) h hm), h2, h3⟩
    · refine ⟨m, pre_refl _, disjoint_left.2 fun q hq hn => ?_, fun hf => (pre_sub h).trans (h2 hf), fun ht => StrongMarkov.prefix_trans h (h3 ht)⟩
      rw [after_self m hq] at hn
      exact hf hn

end IGBlueprint.Lib.N11_4Shm

end
