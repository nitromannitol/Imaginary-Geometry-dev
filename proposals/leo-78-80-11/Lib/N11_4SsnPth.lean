import IGBlueprint.Lib.N11_4SsnStp
import IGBlueprint.Lib.N11_4SdcMat
import IGBlueprint.Lib.N11_4SdmSta
import IGBlueprint.Lib.N10_9MsFin
import IGBlueprint.Lib.N8_4FinTail
import IGBlueprint.Lib.N8_2ArcJoin

/-! # Node 11.4, `SeenPart`: the order of the points along the paths

`Before` on a simple path and on its first part (`pre_order`), on two paths which match (`match_order`). `OffSame` for paths which differ only by pieces in `W`. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Ssn
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Sdm
open IGBlueprint.Lib.N11_3Fin (run_cont I0 I1)

variable {A : Scheme} {a b c c' w : Curve} {p q : Sph} {W Z : Set Sph}

theorem part_run (c : Curve) (x y : ℝ) : c.part x y = N11_3Fin.seg c.run x y := rfl

theorem not_refl (hc : c.Simple) : ¬Before c p p := by
  rintro ⟨s, hs, t, ht, h, e1, e2⟩
  exact h.ne (hc hs ht (e1.trans e2.symm))

/-- A first part of a simple path, on the clock of the path. -/
theorem pre_clock (hc : c.Simple) (h : a.Prefix c) :
    ∃ t ∈ unitInterval, (t = 0 ∧ a.trace ⊆ {c.start}) ∨ ∃ α, Along c a α ∧ α 0 = 0 ∧ α 1 = t := by
  obtain ⟨t, ht, rfl⟩ := h
  refine ⟨t, ht, ?_⟩
  rcases ht.1.eq_or_lt with h0 | h0
  · subst h0
    refine Or.inl ⟨rfl, ?_⟩
    have := N11_3Fin.seg_trace (run_cont c) I0 I0
    rw [part_run, this, uIcc_self, image_singleton]; exact Subset.rfl
  · exact Or.inr (along_part hc I0 ht h0)

theorem pre_trace (hc : c.Simple) (h : a.Prefix c) : a.trace ⊆ c.trace := by
  obtain ⟨t, ht, ⟨-, h1⟩ | ⟨α, h1, -⟩⟩ := pre_clock hc h
  · exact h1.trans (singleton_subset_iff.2 ⟨0, I0, rfl⟩)
  · rintro _ ⟨u, hu, rfl⟩; exact ⟨α u, h1.maps u hu, (h1.run u hu).symm⟩

/-- **The order on a first part is that on the path.** -/
theorem pre_order (hc : c.Simple) (h : a.Prefix c) (hp : p ∈ a.trace) (hq : q ∈ a.trace) (hne : p ≠ q) : Before a p q ↔ Before c p q := by
  obtain ⟨t, ht, ⟨-, h1⟩ | ⟨α, h1, -⟩⟩ := pre_clock hc h
  · exact absurd ((h1 hp).trans (h1 hq).symm) hne
  obtain ⟨u, hu, rfl⟩ := hp
  obtain ⟨v, hv, rfl⟩ := hq
  constructor
  · rintro ⟨s, hs, t, ht, hst, e1, e2⟩
    exact ⟨α s, h1.maps s hs, α t, h1.maps t ht, h1.mono hs ht hst, (h1.run s hs).symm.trans e1, (h1.run t ht).symm.trans e2⟩
  · rintro ⟨s, hs, t, ht, hst, e1, e2⟩
    have k1 := hc hs (h1.maps u hu) (e1.trans (h1.run u hu))
    have k2 := hc ht (h1.maps v hv) (e2.trans (h1.run v hv))
    rw [k1, k2] at hst
    exact ⟨u, hu, v, hv, (h1.mono.lt_iff_lt hu hv).1 hst, rfl, rfl⟩

theorem match_symm {Z : Region} (h : OrderedMatch Z c c') : OrderedMatch Z c' c := by
  obtain ⟨u, hu⟩ := h
  refine ⟨u.symm, fun t ht => ?_⟩
  have := hu (u.symm t)
  rw [u.apply_symm_apply] at this
  exact (this ht.symm).symm

/-- Paths which match in `Z` have the same points there, in the same order. -/
theorem match_sub (h : OrderedMatch Z c c') : c.trace ∩ Z ⊆ c'.trace := by
  obtain ⟨φ, h1, h2, h3⟩ := N11_4Rmt.mat_of_ordered h
  rintro _ ⟨⟨s, hs, rfl⟩, hZ⟩
  exact ⟨φ s, h2.subset (mem_image_of_mem φ hs), (h3 s hs (Or.inl hZ)).symm⟩

theorem match_order' (h : OrderedMatch Z c c') (hp : p ∈ Z) (hq : q ∈ Z) (hb : Before c p q) : Before c' p q := by
  obtain ⟨φ, h1, h2, h3⟩ := N11_4Rmt.mat_of_ordered h
  obtain ⟨s, hs, t, ht, hst, rfl, rfl⟩ := hb
  exact ⟨φ s, h2.subset (mem_image_of_mem φ hs), φ t, h2.subset (mem_image_of_mem φ ht), h1 hs ht hst, (h3 s hs (Or.inl hp)).symm, (h3 t ht (Or.inl hq)).symm⟩

theorem match_set (h : OrderedMatch Z c c') : c.trace ∩ Z = c'.trace ∩ Z :=
  Subset.antisymm (fun _ hp => ⟨match_sub h hp, hp.2⟩) fun _ hp => ⟨match_sub (match_symm h) hp, hp.2⟩

theorem OffSame.of_match (h : OrderedMatch Z c c') : OffSame W Z c c' where
  set := by
    ext p
    have := Set.ext_iff.1 (match_set h) p
    simp only [mem_inter_iff, mem_diff] at this ⊢
    tauto
  order p hp q hq := ⟨match_order' h hp.2 hq.2, match_order' (match_symm h) hp.2 hq.2⟩

theorem OffSame.symm (h : OffSame W Z c c') : OffSame W Z c' c :=
  ⟨h.set.symm, fun p hp q hq => (h.order p (h.set ▸ hp) q (h.set ▸ hq)).symm⟩

theorem OffSame.trans {c'' : Curve} (h : OffSame W Z c c') (h' : OffSame W Z c' c'') : OffSame W Z c c'' :=
  ⟨h.set.trans h'.set, fun p hp q hq => (h.order p hp q hq).trans (h'.order p (h.set ▸ hp) q (h.set ▸ hq))⟩

/-- Two simple paths with a common first part, off `W` equal to it. -/
theorem OffSame.of_pre (hc : c.Simple) (hc' : c'.Simple) (h : a.Prefix c) (h' : a.Prefix c') (hW : c.trace ∩ Z ⊆ a.trace ∪ W) (hW' : c'.trace ∩ Z ⊆ a.trace ∪ W) :
    OffSame W Z c c' where
  set := by
    ext p
    refine ⟨fun hp => ⟨⟨pre_trace hc' h' ((hW ⟨hp.1.1, hp.2⟩).resolve_right hp.1.2), hp.1.2⟩, hp.2⟩,
      fun hp => ⟨⟨pre_trace hc h ((hW' ⟨hp.1.1, hp.2⟩).resolve_right hp.1.2), hp.1.2⟩, hp.2⟩⟩
  order p hp q hq := by
    by_cases hne : p = q
    · subst hne; exact iff_of_false (not_refl hc) (not_refl hc')
    · have h1 := (hW ⟨hp.1.1, hp.2⟩).resolve_right hp.1.2
      have h2 := (hW ⟨hq.1.1, hq.2⟩).resolve_right hq.1.2
      exact (pre_order hc h h1 h2 hne).symm.trans (pre_order hc' h' h1 h2 hne)

theorem OffSame.rfl' (c : Curve) : OffSame W Z c c := ⟨rfl, fun _ _ _ _ => Iff.rfl⟩

theorem prefix_refl (c : Curve) : c.Prefix c := ⟨1, I1, by rw [part_run]; exact (N11_3Fin.seg_run c).symm⟩

theorem prefix_start (h : a.Prefix c) : a.start = c.start := by
  obtain ⟨t, ht, rfl⟩ := h
  exact ((N11_3Fin.seg_ends (run_cont c) I0 ht).1)

/-- The path up to one of its points. -/
theorem thr (hc : c.Simple) (hq : q ∈ c.trace) (h0 : q ≠ c.start) : (c.through {q}).Prefix c ∧ (c.through {q}).Simple ∧ (c.through {q}).finish = q ∧
    (c.through {q}).start = c.start := by
  obtain ⟨t, ht, e⟩ := hq
  have key : c.firstTime {q} = t := by
    unfold Curve.firstTime
    have : {s ∈ unitInterval | c.run s ∈ ({q} : Set Sph)} = {t} := by
      ext s
      refine ⟨fun hs => hc hs.1 ht (hs.2.trans e.symm), fun hs => ?_⟩
      rw [mem_singleton_iff.1 hs]; exact ⟨ht, e⟩
    rw [this]
    exact le_antisymm (csInf_le ⟨0, by rintro x (rfl | rfl); exacts [zero_le_one, ht.1]⟩ (Or.inr rfl))
      (le_csInf ⟨1, Or.inl rfl⟩ (by rintro x (rfl | rfl); exacts [ht.2, le_rfl]))
  have t0 : 0 < t := ht.1.lt_of_ne fun h => h0 (by rw [← e, ← h]; rfl)
  have hP : (c.through {q}).Prefix c := ⟨t, ht, by rw [Curve.through, key]⟩
  obtain ⟨α, h1, h2, h3⟩ := along_part hc I0 ht t0
  have e' : c.through {q} = c.part 0 t := by rw [Curve.through, key]
  refine ⟨hP, ?_, ?_, prefix_start hP⟩
  · rw [e']
    intro u hu v hv huv
    rw [h1.run u hu, h1.run v hv] at huv
    exact h1.mono.injOn hu hv (hc (h1.maps u hu) (h1.maps v hv) huv)
  · rw [e']
    show (c.part 0 t).run 1 = q
    rw [h1.run 1 I1, h3, e]

theorem thr_finish (hc : c.Simple) : c.through {c.finish} = c := by
  have h0 : c.finish ≠ c.start := fun h => one_ne_zero (hc I1 I0 h)
  obtain ⟨⟨t, ht, e⟩, h2, h3, -⟩ := thr hc ⟨1, I1, rfl⟩ h0
  have : t = 1 := by
    have h4 : (c.part 0 t).finish = c.run t := (N11_3Fin.seg_ends (run_cont c) I0 ht).2
    rw [e, h3] at h4
    exact (hc I1 ht h4).symm
  have e' : c.through {c.finish} = c.part 0 t := e.symm
  rw [e', this, part_run]; exact (N11_3Fin.seg_run c).symm

end IGBlueprint.Lib.N11_4Ssn
