import IGBlueprint.Lib.N59_1FinDefs
import IGBlueprint.Lib.N47_3FinCrv
import IGBlueprint.Lib.N44_1FinBac
import IGBlueprint.Lib.N4_5B
import IGBlueprint.Lib.N15_1Gaps

/-!
# Node 59.1: common pieces of two simple curves

`arc_eq`: pieces of simple curves with the same start and the same trace are equal. `arc_cut`, `arc_glue`: common pieces can be
cut and joined. `arc_all`: a common piece which can always be continued goes to the end of one of the curves.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N59_1Fin

variable {A B : Curve} {a b t v p q : ℝ}

theorem arc_simple (hA : A.Simple) (ha : 0 ≤ a) (hat : a < t) (ht : t ≤ 1) : (A.part a t).Simple :=
  N4_5B.simple_part hA ha hat ht

theorem arc_nontrivial (hA : A.Simple) (ha : 0 ≤ a) (hat : a < t) (ht : t ≤ 1) : (A.part a t).Nontrivial := by
  unfold Curve.Nontrivial
  rw [N47_3Fin.trace_part A ha hat.le ht]
  refine ⟨_, mem_image_of_mem _ ⟨le_rfl, hat.le⟩, _, mem_image_of_mem _ ⟨hat.le, le_rfl⟩, fun h => ?_⟩
  exact hat.ne (hA ⟨ha, hat.le.trans ht⟩ ⟨ha.trans hat.le, ht⟩ h)

theorem arc_eq (hA : A.Simple) (hB : B.Simple) (ha : 0 ≤ a) (hat : a < t) (ht : t ≤ 1) (hb : 0 ≤ b) (hbv : b < v) (hv : v ≤ 1)
    (h0 : A.run a = B.run b) (h : A.run '' Icc a t = B.run '' Icc b v) : A.part a t = B.part b v := by
  refine N44_1Fin.BacAux.simple_same (arc_simple hA ha hat ht) (arc_simple hB hb hbv hv) ?_ ?_
  · rw [N47_3Fin.trace_part A ha hat.le ht, N47_3Fin.trace_part B hb hbv.le hv, h]
  · rw [N47_3Fin.run_part_zero, N47_3Fin.run_part_zero, h0]

theorem arc_run (h : A.part a t = B.part b v) : A.run a = B.run b ∧ A.run t = B.run v := by
  have h1 := congrArg Curve.start h
  have h2 := congrArg Curve.finish h
  rw [N47_3Fin.run_part_zero, N47_3Fin.run_part_zero] at h1
  rw [N47_3Fin.run_part_one, N47_3Fin.run_part_one] at h2
  exact ⟨h1, h2⟩

theorem arc_image (ha : 0 ≤ a) (hat : a ≤ t) (ht : t ≤ 1) (hb : 0 ≤ b) (hbv : b ≤ v) (hv : v ≤ 1)
    (h : A.part a t = B.part b v) : A.run '' Icc a t = B.run '' Icc b v := by
  rw [← N47_3Fin.trace_part A ha hat ht, ← N47_3Fin.trace_part B hb hbv hv, h]

/-- A common piece is cut at a time of the second curve. -/
theorem arc_cut (_ : A.Simple) (hB : B.Simple) (_ : 0 ≤ a) (hat : a < t) (_ : t ≤ 1) (hb : 0 ≤ b) (hbv : b < v) (hv : v ≤ 1)
    (h : A.part a t = B.part b v) {c : ℝ} (hc : c ∈ Ico b v) :
    ∃ c' ∈ Ico a t, A.run c' = B.run c ∧ A.part c' t = B.part c v ∧ (b < c → a < c' ∧ A.part a c' = B.part b c) := by
  obtain ⟨c', hc', h1, h2, h3⟩ := N47_3Fin.cut_common hbv.le hat.le h (arc_nontrivial hB hb hbv hv) ⟨hc.1, hc.2.le⟩
  refine ⟨c', ⟨hc'.1, lt_of_le_of_ne hc'.2 fun e => ?_⟩, h3, h2, fun hbc => ⟨lt_of_le_of_ne hc'.1 fun e => ?_, h1⟩⟩
  · have h4 := (arc_run h).2
    rw [e] at h3
    exact hc.2.ne (hB ⟨hb.trans hc.1, hc.2.le.trans hv⟩ ⟨hb.trans hbv.le, hv⟩ (h3.symm.trans h4))
  · have h4 := (arc_run h).1
    rw [← e] at h3
    exact hbc.ne (hB ⟨hb, hbv.le.trans hv⟩ ⟨hb.trans hc.1, hc.2.le.trans hv⟩ (h4.symm.trans h3))

theorem arc_open (hA : A.Simple) (ha : 0 ≤ a) (hat : a < t) (ht : t ≤ 1) : (A.part a t).openTrace = A.run '' Ioo a t :=
  N15_1.openTrace_part' hA ha hat ht

theorem arc_point (h : A.run t = B.run v) : A.part t t = B.part v v := by
  unfold Curve.part
  congr 1
  funext s
  simp only [sub_self, zero_mul, add_zero, h]

theorem arc_glue (hA : A.Simple) (hB : B.Simple) (ha : 0 ≤ a) (hat : a < t) (htp : t ≤ p) (hp : p ≤ 1) (hb : 0 ≤ b) (hbv : b < v)
    (hvq : v ≤ q) (hq : q ≤ 1) (h : A.part a t = B.part b v) (h' : A.part t p = B.part v q) : A.part a p = B.part b q := by
  refine arc_eq hA hB ha (hat.trans_le htp) hp hb (hbv.trans_le hvq) hq (arc_run h).1 ?_
  rw [← Icc_union_Icc_eq_Icc hat.le htp, ← Icc_union_Icc_eq_Icc hbv.le hvq, image_union, image_union,
    arc_image ha hat.le (htp.trans hp) hb hbv.le (hvq.trans hq) h,
    arc_image (ha.trans hat.le) htp hp (hb.trans hbv.le) hvq hq h']

/-- **A common piece which can always be continued goes to the end.** -/
theorem arc_all (hA : A.Simple) (hB : B.Simple) (ha : 0 ≤ a) (hat : a < t) (ht : t ≤ 1) (hb : 0 ≤ b) (hbv : b < v) (hv : v ≤ 1)
    (h : A.part a t = B.part b v)
    (hstep : ∀ p ∈ Ico t 1, ∀ q ∈ Ico v 1, A.part a p = B.part b q → ∃ p' ∈ Ioc p 1, ∃ q' ∈ Ioc q 1, A.part a p' = B.part b q') :
    ∃ p ∈ Icc t 1, ∃ q ∈ Icc v 1, A.part a p = B.part b q ∧ (p = 1 ∨ q = 1) := by
  classical
  let P : Set ℝ := {p | p ∈ Icc t 1 ∧ ∃ q ∈ Icc v 1, A.part a p = B.part b q}
  have hP0 : t ∈ P := ⟨⟨le_rfl, ht⟩, v, ⟨le_rfl, hv⟩, h⟩
  have hbd : BddAbove P := ⟨1, fun p hp => hp.1.2⟩
  set p₀ := sSup P with hp₀
  have htp₀ : t ≤ p₀ := le_csSup hbd hP0
  have hp₀1 : p₀ ≤ 1 := csSup_le ⟨t, hP0⟩ fun p hp => hp.1.2
  have cA := N17_2Window.continuous_run A
  have cB := N17_2Window.continuous_run B
  obtain ⟨u, hu, hulim, huP⟩ := exists_seq_tendsto_sSup ⟨t, hP0⟩ hbd
  choose hu1 z hz1 hz2 using huP
  have hzm : Monotone z := monotone_nat_of_le_succ fun n => by
    by_contra hn
    have hn := not_le.1 hn
    have h1 := arc_image (ha.trans le_rfl) (hat.le.trans (hu1 n).1) (hu1 n).2 hb (hbv.le.trans (hz1 n).1) (hz1 n).2 (hz2 n)
    have h2 := arc_image ha (hat.le.trans (hu1 (n + 1)).1) (hu1 (n + 1)).2 hb (hbv.le.trans (hz1 (n + 1)).1) (hz1 (n + 1)).2 (hz2 (n + 1))
    have h3 : B.run (z n) ∈ B.run '' Icc b (z (n + 1)) := by
      rw [← h2]
      have h4 : B.run (z n) ∈ A.run '' Icc a (u n) := by
        rw [h1]; exact mem_image_of_mem _ ⟨hbv.le.trans (hz1 n).1, le_rfl⟩
      exact image_mono (Icc_subset_Icc le_rfl (hu (Nat.le_succ n))) h4
    obtain ⟨x, hx, he⟩ := h3
    have := hB ⟨hb.trans hx.1, hx.2.trans (hz1 _).2⟩ ⟨hb.trans (hbv.le.trans (hz1 n).1), (hz1 n).2⟩ he
    exact absurd (this ▸ hx.2) (not_le.2 hn)
  have hzb : BddAbove (range z) := ⟨1, by rintro _ ⟨n, rfl⟩; exact (hz1 n).2⟩
  set q₀ := ⨆ n, z n with hq₀
  have hzlim : Tendsto z atTop (𝓝 q₀) := tendsto_atTop_ciSup hzm hzb
  have hzq : ∀ n, z n ≤ q₀ := fun n => le_ciSup hzb n
  have hq₀1 : q₀ ≤ 1 := ciSup_le fun n => (hz1 n).2
  have hvq₀ : v ≤ q₀ := (hz1 0).1.trans (hzq 0)
  have hup : ∀ n, u n ≤ p₀ := fun n => le_csSup hbd ⟨hu1 n, z n, hz1 n, hz2 n⟩
  have hend : A.run p₀ = B.run q₀ := by
    refine tendsto_nhds_unique ((cA.tendsto p₀).comp hulim) ?_
    refine ((cB.tendsto q₀).comp hzlim).congr fun n => ?_
    exact ((arc_run (hz2 n)).2).symm
  have himg : A.run '' Icc a p₀ = B.run '' Icc b q₀ := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      rcases hx.2.eq_or_lt with e | hlt
      · rw [e, hend]; exact mem_image_of_mem _ ⟨hbv.le.trans hvq₀, le_rfl⟩
      · obtain ⟨n, hn⟩ := (hulim.eventually (lt_mem_nhds hlt)).exists
        have h1 := arc_image ha (hat.le.trans (hu1 n).1) (hu1 n).2 hb (hbv.le.trans (hz1 n).1) (hz1 n).2 (hz2 n)
        have : A.run x ∈ B.run '' Icc b (z n) := h1 ▸ mem_image_of_mem _ ⟨hx.1, hn.le⟩
        exact image_mono (Icc_subset_Icc le_rfl (hzq n)) this
    · rintro _ ⟨x, hx, rfl⟩
      rcases hx.2.eq_or_lt with e | hlt
      · rw [e, ← hend]; exact mem_image_of_mem _ ⟨hat.le.trans htp₀, le_rfl⟩
      · obtain ⟨n, hn⟩ := (hzlim.eventually (lt_mem_nhds hlt)).exists
        have h1 := arc_image ha (hat.le.trans (hu1 n).1) (hu1 n).2 hb (hbv.le.trans (hz1 n).1) (hz1 n).2 (hz2 n)
        have : B.run x ∈ A.run '' Icc a (u n) := h1 ▸ mem_image_of_mem _ ⟨hx.1, hn.le⟩
        exact image_mono (Icc_subset_Icc le_rfl (hup n)) this
  have he := arc_eq hA hB ha (hat.trans_le htp₀) hp₀1 hb (hbv.trans_le hvq₀) hq₀1 (arc_run h).1 himg
  refine ⟨p₀, ⟨htp₀, hp₀1⟩, q₀, ⟨hvq₀, hq₀1⟩, he, ?_⟩
  by_contra hne
  rw [not_or] at hne
  obtain ⟨p', hp', q', hq', he'⟩ := hstep p₀ ⟨htp₀, lt_of_le_of_ne hp₀1 hne.1⟩ q₀ ⟨hvq₀, lt_of_le_of_ne hq₀1 hne.2⟩ he
  exact absurd (le_csSup hbd ⟨⟨htp₀.trans hp'.1.le, hp'.2⟩, q', ⟨hvq₀.trans hq'.1.le, hq'.2⟩, he'⟩) (not_le.2 hp'.1)

end IGBlueprint.Lib.N59_1Fin
