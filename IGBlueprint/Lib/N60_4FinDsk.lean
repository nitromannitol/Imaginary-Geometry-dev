import IGBlueprint.Lib.N60_4FinLst

/-!
# Node 60.4: the last disk of the limit is a disk of the pair

`union_front`: the boundary of the union of the last disks is on the two limit walks. `union_fits`: the union has a chart with the two walks on
the right sides. `last_disk`: the resulting disk of `Z`, and what the path does in it.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N60_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (run_mem mem0 mem1 fill_mono first_run prec_iff contact_on contact_of disk_ne open_sub part_arc between_arc edge_free frontier_eq_rim front_cases across_open frontier_local same_side real_cl isClosed_fill)

local notation "I" => unitInterval

variable {X : Curve} {Z : BankPair} {W : ℕ → BankPair} {σ : ℕ → ℝ} {K t t₁ : ℝ} {s : Side} {x y z e : Sph} {C D : Chamber} {n m N : ℕ}
  {G : ℕ → Chamber}

namespace Lim

variable (L : Lim K X Z σ W) (T : Tail X Z W e t₁ N G) (he : e ∈ Z.contacts) (hep : e ≠ X.finish)
  (hlast : ∀ w ∈ Z.contacts, w ≠ X.finish → ft X w ≤ ft X e)
include L he hep

theorem prec_end (s : Side) : (Z s).precedes X.finish e :=
  (L.bk.prec (L.end_on s) (contact_on s he)).2 (by rw [L.fin1]; exact (ft_mem X e).2)

/-- The arc of a limit walk from the end to the last contact. -/
theorem arc_e (s : Side) : N47_2Fin.ArcOf (Z s) ((Z s).between X.finish e) X.finish e := between_arc (L.walk s).1 (L.prec_end he hep s) hep.symm

include T hlast

theorem union_front : frontier (⋃ k, (G (N + k)).U) ⊆ ((Z .left).between X.finish e).trace ∪ ((Z .right).between X.finish e).trace := by
  set U := ⋃ k, (G (N + k)).U with hU
  have hGU : ∀ n, N ≤ n → (G n).U ⊆ U := fun n hn => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    exact subset_iUnion (fun k => (G (N + k)).U) k
  intro y hy
  by_cases hyp : y = X.finish
  · subst hyp
    exact Or.inl ((L.bk.mem_arc (L.prec_end he hep .left)).2 ⟨L.end_on _, by rw [L.fin1]; exact (ft_mem X e).2, le_rfl⟩)
  obtain ⟨c, r, hr, hO, hin⟩ := small_disk L.fresh (isOpen_compl_singleton (x := y)) (fun h => hyp h.symm)
  have hyB : y ∉ disk c r := fun h => hO h rfl
  obtain ⟨ρ, hρ, hρB⟩ := late_time X isOpen_interior hin
  obtain ⟨n, ⟨hn, hlv, hsub⟩, hsame⟩ := ((L.tail_off T hr.le hin fun t ht => L.leave_late hlast ht).and (L.same ρ hρ.2)).exists
  have hC := T.mem n hn
  have hfr : y ∈ frontier (G n).U := by
    refine frontier_local (disk_isClosed c r) (Subset.antisymm (fun z hz => ⟨?_, hz.2⟩) (sdiff_subset_sdiff_left (hGU n hn))) hyB hy
    obtain ⟨k, hk⟩ := mem_iUnion.1 hz.1
    exact hsub (N + k) (Nat.le_add_right _ _) ⟨hk, hz.2⟩
  rcases front_cases hC hfr with rfl | rfl | ⟨s, h⟩
  · exact absurd hlv hyB
  · rw [T.enter n hn]
    exact Or.inl ((L.bk.mem_arc (L.prec_end he hep .left)).2 ⟨he.1, le_rfl, by rw [L.fin1]; exact (ft_mem X e).2⟩)
  · obtain ⟨h1, h2, -⟩ := ((L.bkn n).mem_edge hC).1 h
    have hyX := (L.bkn n).sub h1
    have h3 : ft X y ≤ ρ := by
      by_contra h4
      exact hyB (interior_subset (hρB ⟨_, ⟨(not_le.1 h4).le, (ft_mem X y).2⟩, first_run hyX⟩))
    have h5 : y ∈ ((Z s).between X.finish e).trace := (L.bk.mem_arc (L.prec_end he hep s)).2
      ⟨(hsame.2 s y hyX h3).1 h1, by rw [← T.enter n hn]; exact h2.le, by rw [L.fin1]; exact (ft_mem X y).2⟩
    cases s; exacts [Or.inl h5, Or.inr h5]

/-- **The union has the two limit walks on the right sides.** -/
theorem union_fits : frontier (⋃ k, (G (N + k)).U) = ((Z .left).between X.finish e).trace ∪ ((Z .right).between X.finish e).trace ∧
    ∃ f, StripChart f (⋃ k, (G (N + k)).U) X.finish e ∧ ∀ s, bank f s = ((Z s).between X.finish e).openTrace := by
  have harc := L.arc_e he hep
  have hbs : ∀ s, ((Z s).between X.finish e).trace ⊆ (Z s).trace := fun s => N15_8Fin.between_sub (L.prec_end he hep s)
  have hpX : pole ∉ X.trace := fun h => by
    rcases L.fresh.sub h with h | h
    · exact N47_2Fin.pole_cdisc (h ▸ L.fresh.start_cl)
    · exact finite_disc h rfl
  have hpt : ∀ s, pole ∉ ((Z s).between X.finish e).trace := fun s h => hpX (L.bk.sub (hbs s h))
  have hpU : pole ∉ ⋃ k, (G (N + k)).U := fun h => by
    obtain ⟨k, hk⟩ := mem_iUnion.1 h
    exact band_pole (L.band _) (interior_subset (L.d_int (T.mem (N + k) (Nat.le_add_right _ _)) le_rfl hk))
  obtain ⟨hfr, f, hf, hb⟩ := jordan_strip (harc .left).simple (harc .right).simple ((harc .left).start.trans (harc .right).start.symm)
    ((harc .left).finish.trans (harc .right).finish.symm) (disjoint_left.2 fun z h1 h2 => by
      obtain ⟨a1, a2, a3⟩ := (L.bk.mem_open (L.prec_end he hep .left) hep.symm).1 h1
      obtain ⟨b1, -, -⟩ := (L.bk.mem_open (L.prec_end he hep .right) hep.symm).1 h2
      exact (hlast z ⟨a1, b1⟩ fun h => a3.ne (by rw [h])).not_gt a2) (hpt _) (hpt _) (tail_region T) hpU (L.union_front T he hep hlast)
    (disjoint_left.2 fun z h1 h2 => by
      obtain ⟨k, hk⟩ := mem_iUnion.1 h1
      have hC := T.mem (N + k) (Nat.le_add_right _ _)
      exact h2.elim (fun h => L.d_off hC (hbs _ h) hk) fun h => L.d_off hC (hbs _ h) hk)
  refine ⟨hfr, f, ?_, ?_⟩
  · have h1 := hf; rwa [(harc .left).start, (harc .left).finish] at h1
  rcases hb with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · intro s; cases s; exacts [h1, h2]
  exfalso
  -- a piece of the left edge next to `e`
  have hC := T.mem N le_rfl
  have hCe := T.enter N le_rfl
  have hWs := ((L.band N).1.1 .left).1
  have hac := across_arc hWs hC
  obtain ⟨z, hz, hz1, hz2⟩ := T.mid .left
  have hzX := L.bk.sub hz
  have hzW : z ∈ (W N .left).trace := (T.same N le_rfl _ z hzX hz2).2 hz
  obtain ⟨u, hu, e1⟩ := ((L.bkn N).mem_edge hC).2 ⟨hzW, hCe.symm ▸ hz1, hz2.trans_lt (T.leave N le_rfl)⟩
  obtain ⟨g, hg, hgb⟩ := hC.2.2.2
  obtain ⟨g', hg', hgb'⟩ := move_ends (c := (W N).across (G N) .left) (by rw [hac.start, hac.finish]; exact hg) hac.simple (hgb .left)
    hu.1 (show u < (u + 1) / 2 by linarith [hu.2]) (by linarith [hu.2])
  have hu' : u ∈ I := ⟨hu.1.le, hu.2.le⟩
  have hv' : (u + 1) / 2 ∈ I := ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have ha := part_arc hac.simple hu' hv' (by linarith [hu.2])
  have hop := N15_1.openTrace_part' hac.simple hu.1.le (show u < (u + 1) / 2 by linarith [hu.2]) hv'.2
  set a := ((W N).across (G N) .left).part u ((u + 1) / 2)
  have hedge : ∀ q ∈ Ioo u ((u + 1) / 2), ((W N).across (G N) .left).run q ∈ (Z .left).trace ∧
      ft X e < ft X (((W N).across (G N) .left).run q) := fun q hq => by
    have mq : q ∈ I := ⟨hu.1.le.trans hq.1.le, hq.2.le.trans hv'.2⟩
    have h3 : ((W N).across (G N) .left).run q ∈ ((W N).across (G N) .left).openTrace :=
      ⟨q, ⟨hu.1.trans hq.1, hq.2.trans (by linarith [hu.2])⟩, rfl⟩
    obtain ⟨k1, k2, -⟩ := ((L.bkn N).mem_edge hC).1 h3
    have k3 := (hac.prec _ (run_mem _ hu') _ (run_mem _ mq)).1 ((prec_iff hac.simple hu' mq).2 hq.1.le)
    have k4 := ((L.bkn N).prec k3.1 k3.2.1).1 k3
    rw [e1] at k4
    exact ⟨(T.same N le_rfl _ _ ((L.bkn N).sub k1) (k4.trans hz2)).1 k1, hCe ▸ k2⟩
  have hsub : a.openTrace ⊆ ((Z .left).between X.finish e).openTrace := by
    rw [hop]
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨k1, k2⟩ := hedge q hq
    refine (L.bk.mem_open (L.prec_end he hep .left) hep.symm).2 ⟨k1, k2, ?_⟩
    rw [L.fin1]
    refine L.ft_lt (L.bk.sub k1) fun h => ?_
    have mq : q ∈ I := ⟨hu.1.le.trans hq.1.le, hq.2.le.trans hv'.2⟩
    have k3 := (hac.prec _ (run_mem _ hu') _ (run_mem _ mq)).1 ((prec_iff hac.simple hu' mq).2 hq.1.le)
    have k4 := ((L.bkn N).prec k3.1 k3.2.1).1 k3
    rw [e1, h, L.fin1] at k4
    linarith [T.lt1]
  have := same_side (s := .left) (s' := .right) (h := f) ha.simple (harc .left).simple (U := (G N).U) (f := g')
    (by rw [ha.start, ha.finish]; exact hg') (by rw [hgb', hop]) hf h2 (subset_iUnion (fun k => (G (N + k)).U) 0) hpU hsub (fun h => ?_)
    fun p hp q hq hpq => ?_
  · cases this
  · rw [ha.start, e1, (harc .left).finish] at h
    exact hz1.ne' (by rw [h])
  · have k1 := (L.bk.mem_open (L.prec_end he hep .left) hep.symm).1 (hsub ⟨p, hp, rfl⟩)
    have k2 := (L.bk.mem_open (L.prec_end he hep .left) hep.symm).1 (hsub ⟨q, hq, rfl⟩)
    have mp := Ioo_subset_Icc_self hp
    have mq := Ioo_subset_Icc_self hq
    have k3 := (ha.prec _ (run_mem _ mp) _ (run_mem _ mq)).1 ((prec_iff ha.simple mp mq).2 hpq.le)
    have k4 := (hac.prec _ k3.1 _ k3.2.1).1 k3
    have k5 := ((L.bkn N).prec k4.1 k4.2.1).1 k4
    exact ((harc .left).prec _ (open_sub _ (hsub ⟨p, hp, rfl⟩)) _ (open_sub _ (hsub ⟨q, hq, rfl⟩))).2 ((L.bk.prec k1.1 k2.1).2 k5)

omit T in
/-- **The last disk.** -/
theorem last_disk : ∃ D ∈ Z.disks, D.enter = e ∧ D.leave = X.finish ∧ D.covered X ∧ D.U ⊆ planarFill X.trace ∧
    (∀ y ∈ D.U, ∀ᶠ n in atTop, ∃ C ∈ (W n).disks, C.enter = e ∧ y ∈ C.U) ∧
    ∀ᶠ n in atTop, ∀ C ∈ (W n).disks, C.enter = e → C.U ⊆ D.U := by
  obtain ⟨t₁, N, G, T⟩ := L.exists_tail he hep hlast
  obtain ⟨hfr, f, hf, hb⟩ := L.union_fits T he hep hlast
  have hpe := L.prec_end he hep
  have hlt : ft X e < 1 := T.lt.trans T.lt1
  have heX := L.bk.sub he.1
  have hGU : ∀ n, N ≤ n → (G n).U ⊆ ⋃ k, (G (N + k)).U := fun n hn => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    exact subset_iUnion (fun k => (G (N + k)).U) k
  have hf1 : X.firstTime {X.finish} = 1 := L.fin1
  have hXf : X.finish ∈ X.trace := run_mem X mem1
  have hpiece : ((⟨⋃ k, (G (N + k)).U, e, X.finish⟩ : Chamber).piece X).trace = X.run '' Icc (ft X e) 1 := by
    show (X.between e X.finish).trace = _
    rw [N47_2Fin.trace_between ⟨heX, hXf, by rw [hf1]; exact hlt.le⟩, hf1]
  refine ⟨⟨⋃ k, (G (N + k)).U, e, X.finish⟩, ⟨he, ⟨L.end_on _, L.end_on _⟩, hpe, f, hf, hb⟩, rfl, rfl, ⟨heX, hXf, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · show X.firstTime {e} < X.firstTime {X.finish}
    rw [hf1]; exact hlt
  · rw [hpiece]
    have h1 : X.run '' Ico (ft X e) 1 ⊆ closure (⋃ k, (G (N + k)).U) := by
      rintro _ ⟨u, hu, rfl⟩
      obtain ⟨n, h2, hn⟩ := ((L.leave_late hlast hu.2).and (eventually_ge_atTop N)).exists
      exact closure_mono (hGU n hn) (L.d_close (T.mem n hn) ⟨u, ⟨by rw [T.enter n hn]; exact hu.1, (h2 _ (T.mem n hn) (T.enter n hn)).le⟩, rfl⟩)
    rw [← closure_Ico hlt.ne]
    exact (image_closure_subset_closure_image (N17_2Window.continuous_run X)).trans (closure_minimal h1 isClosed_closure)
  · rw [hpiece]
    show frontier (⋃ k, (G (N + k)).U) ⊆ _
    rw [hfr]
    have : ∀ s, ((Z s).between X.finish e).trace ⊆ X.run '' Icc (ft X e) 1 := fun s z hz => by
      obtain ⟨h1, h2, -⟩ := (L.bk.mem_arc (hpe s)).1 hz
      exact ⟨_, ⟨h2, (ft_mem X z).2⟩, first_run (L.bk.sub h1)⟩
    exact union_subset (this _) (this _)
  · refine iUnion_subset fun k => (L.d_int (T.mem (N + k) (Nat.le_add_right _ _)) le_rfl).trans (interior_subset.trans (fill_mono ?_))
    rw [cut_trace X (L.mem _)]; exact image_mono (Icc_subset_Icc le_rfl (L.lt _).le)
  · intro y hy
    obtain ⟨k, hk⟩ := mem_iUnion.1 hy
    filter_upwards [eventually_ge_atTop (N + k)] with n hn
    have hn' := (Nat.le_add_right N k).trans hn
    exact ⟨G n, T.mem n hn', T.enter n hn', T.nest _ n (Nat.le_add_right _ _) hn hk⟩
  · filter_upwards [eventually_ge_atTop N] with n hn C hC hCe
    suffices C = G n by rw [this]; exact hGU n hn
    by_contra hne
    have h1 := (L.bkn n).lt hC
    have h2 := (L.bkn n).lt (T.mem n hn)
    rcases L.d_prior hC (T.mem n hn) hne with h | h
    · rw [T.enter n hn, ← hCe] at h; linarith
    · rw [hCe, ← T.enter n hn] at h; linarith

end Lim

end IGBlueprint.Lib.N60_4Fin
