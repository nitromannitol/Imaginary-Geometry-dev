import IGBlueprint.Lib.N47_4FinVSlt
import IGBlueprint.Lib.N47_4FinTls

/-!
# Node 47.4: a program with interior stops reaches its tests

`step_inside`: a stage which stops inside uses its letter and moves. `stages`: the first stages of the letters. `reached_of_times`: a simple curve
which meets the tests one after the other at increasing times reaches them. `strict_times`: the times of the letters increase strictly.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N47_4Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin IGBlueprint.Lib.N47_3Fin
open IGBlueprint.Lib.N47_2Fin (runOf)
open IGBlueprint.Lib.N62_8Fin (Sample)

variable {k : ℝ} {b : Steps} {v : BoundaryPlan} {c x : Outward} {ω : HField} {C : Set Sample} {r : ℝ}

/-- **A step which stops inside.** -/
theorem step_inside (hk : flowing k) (hst : St k b v x) (hla : N42_1Fin.Launch k v x) (hst' : St k b v (x.step k v)) (he : ¬ x.ended v)
    (hin : (x.step k v).insideTip) : (x.step k v).index = x.index + 1 ∧ (x.step k v).state.past.finish ∉ x.state.past.trace := by
  obtain ⟨hd, i, hi, hidx⟩ := exists_turn he
  have hfit := (hst.live hd).1
  have hl' := live_of_inside hst' hin
  have hr : x.state.runs k i.θ := by
    by_contra hr
    rw [step_walk he hidx hr] at hin
    exact walk_not_stp hin.2
  have hg := hla i hidx hr
  have hgeo' := (hst'.live hl').1.geo
  rw [step_flow he hidx hr] at hin hl' hgeo' ⊢
  obtain ⟨h1, e, h2, h3, -, h4⟩ := hin
  have h5 : (x.flow k i).log.getLast? = some _ := List.getLast?_concat
  rw [h5, Option.some_inj] at h2
  subst h2
  have hlt : i.test x.log (x.state.strand k i.θ) < (x.state.strand k i.θ).life := not_le.1 (of_decide_eq_false h4)
  have hf : ftime x k i = i.test x.log (x.state.strand k i.θ) := min_eq_left hlt.le
  have hft : ftime x k i < ⊤ := by rw [hf]; exact hlt.trans_le le_top
  have htc : ((ftime x k i).toNNReal : ℝ≥0∞) = ftime x k i := ENNReal.coe_toNNReal hft.ne
  have h3' : 0 < ftime x k i := h3
  have ht0 : 0 < (ftime x k i).toNNReal := ENNReal.coe_pos.1 (htc.symm ▸ h3')
  have htl : (ftime x k i).toNNReal < (x.state.strand k i.θ).life := by rw [htc, hf]; exact hlt
  refine ⟨by rw [flow_fin hft]; exact ite_eq_left hlt.le, ?_⟩
  have hreg : Reg (x.state.turn k i.θ) (x.state.strand k i.θ) := hg.ok.reg
  have e1 : (x.flow k i).state.past.finish = x.state.chart (pt ((x.state.strand k i.θ).η (ftime x k i).toNNReal)) := by
    rw [← hgeo'.tip, flow_fin hft]
    show x.state.chart ((x.state.strand k i.θ).zipChart (ftime x k i).toNNReal (pt 0)) = _
    rw [(N4_6PostPhys.zipChart_geom hreg.gen hreg.fr.1 hreg.zero ht0 htl).2.2.2]
  rw [e1] at h1 ⊢
  have h6 := N47_2Fin.Pie.strand_in hk.1 hfit hi hg.ok ht0 htl.le h1
  exact (hfit.geo.up ⟨_, h6, rfl⟩).2

/-- **The stages of the letters.** -/
theorem stages (hk : flowing k) (hP : N42_1Fin.Path k (c.stepMean k) v c.state.h) {N J : ℕ} (hlen : J + 1 < v.length)
    (h0 : ∀ n < N, (runOf k v c n).index = 0 ∧ (runOf k v c n).state.done = false) (hi : (runOf k v c N).index = 1)
    (h1 : ∀ m ≤ J, (runOf k v c (N + m)).insideTip) :
    (∀ m ≤ J, (runOf k v c (N + m)).index = m + 1 ∧ stg k v c (m + 1) = N + m) ∧
      ∀ m < J, (runOf k v c (N + (m + 1))).state.past.finish ∉ (runOf k v c (N + m)).state.past.trace := by
  have hl : ∀ m ≤ J, (runOf k v c (N + m)).state.done = false := fun m hm => live_of_inside (hP.st _) (h1 m hm)
  have key : ∀ m < J, (runOf k v c (N + m)).index = m + 1 → (runOf k v c (N + (m + 1))).index = m + 1 + 1 ∧
      (runOf k v c (N + (m + 1))).state.past.finish ∉ (runOf k v c (N + m)).state.past.trace := fun m hm e => by
    have he : ¬ (runOf k v c (N + m)).ended v := by
      rintro (h | h)
      · rw [hl m hm.le] at h; exact Bool.noConfusion h
      · rw [e] at h; omega
    have e1 : runOf k v c (N + (m + 1)) = (runOf k v c (N + m)).step k v := atStage_succ _
    have h2 := step_inside hk (hP.st (N + m)) (hP.launch (N + m)) (by have := hP.st (N + (m + 1)); exact e1 ▸ this) he (by have := h1 (m + 1) hm; rwa [e1] at this)
    rw [e1]
    exact ⟨h2.1.trans (by rw [show (Outward.atStage k (c.stepMean k) v c.state.h (N + m)).index = m + 1 from e]), h2.2⟩
  have hidx : ∀ m ≤ J, (runOf k v c (N + m)).index = m + 1 := fun m => by
    induction m with
    | zero => exact fun _ => hi
    | succ m ih => exact fun hm => (key m hm (ih (Nat.le_of_succ_le hm))).1
  refine ⟨fun m hm => ⟨hidx m hm, le_antisymm (Nat.sInf_le (Or.inl (hidx m hm).ge)) (le_csInf ⟨N + m, Or.inl (hidx m hm).ge⟩ ?_)⟩,
    fun m hm => (key m hm (hidx m hm.le)).2⟩
  rintro n hn
  by_contra hc
  rcases lt_or_ge n N with h2 | h2
  · obtain ⟨h3, h4⟩ := h0 n h2
    rcases hn with h | h
    · omega
    · rw [h4] at h; exact Bool.noConfusion h
  · obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le h2
    have h3 : m' ≤ J := by omega
    rcases hn with h | h
    · rw [hidx m' h3] at h; omega
    · rw [hl m' h3] at h; exact Bool.noConfusion h

/-- **Tests at increasing times are reached.** -/
theorem reached_of_times {D : HitBook} {X : Curve} (hX : X.Simple) (l : List (ℝ × HitName)) : ∀ (S : ℕ → ℝ), 0 ≤ S 0 → (∀ j ≤ l.length, S j < 1) →
    (∀ j < l.length, S j < S (j + 1)) → (∀ (j : ℕ) (hj : j < l.length), X.run (S (j + 1)) ∈ pt '' D.tests l[j].2 ∧
      ∀ t ∈ Ico (S j) (S (j + 1)), X.run t ∉ pt '' D.tests l[j].2) → reached D (X.part (S 0) 1) l := by
  induction l with
  | nil => exact fun _ _ _ _ _ => trivial
  | cons a l ih =>
    intro S h0 h1 h2 h3
    obtain ⟨θ, i⟩ := a
    have hS0 : S 0 ∈ Ico (0 : ℝ) 1 := ⟨h0, h1 0 (Nat.zero_le _)⟩
    have hS1 : S 0 < S 1 := h2 0 (by simp)
    have hS1' : S 1 < 1 := h1 1 (by simp)
    obtain ⟨hhit, hmiss⟩ := h3 0 (by simp)
    set Y := X.part (S 0) 1 with hY
    have hYs : Y.Simple := N59_1Fin.arc_simple hX h0 hS0.2 le_rfl
    obtain ⟨x, hx, e1, e2, e3⟩ := tail_from (X := Y) hX ⟨le_rfl, one_pos⟩ hS0 (N1_1.part_zero_one Y) ⟨hS1.le, hS1'⟩
    have hx0 : 0 < x := by
      refine hx.1.lt_of_ne fun e => hS1.ne ?_
      refine hX ⟨h0, hS0.2.le⟩ ⟨h0.trans hS1.le, hS1'.le⟩ ?_
      rw [← e1, ← e]
      exact (N47_3Fin.run_part_zero X (S 0) 1).symm
    have hA : Y.firstTime (pt '' D.tests i) = x := by
      refine firstTime_eq ⟨hx.1, hx.2.le⟩ (by rw [e1]; exact hhit) fun s hs hm => ?_
      have h4 : Y.run s ∈ X.run '' Icc (S 0) (S 1) := by
        rw [← trace_part X h0 hS1.le hS1'.le, ← e3, trace_part Y le_rfl hx.1 hx.2.le]
        exact mem_image_of_mem _ ⟨hs.1, hs.2.le⟩
      obtain ⟨t, ht, e4⟩ := h4
      rcases ht.2.eq_or_lt with e5 | e5
      · refine hs.2.ne (hYs ⟨hs.1, hs.2.le.trans hx.2.le⟩ ⟨hx.1, hx.2.le⟩ ?_)
        rw [e1, ← e4, e5]
      · exact hmiss t ⟨ht.1, e5⟩ (e4 ▸ hm)
    show 0 < Y.firstTime _ ∧ Y.run (Y.firstTime _) ∈ _ ∧ reached D (Y.part (Y.firstTime _) 1) l
    rw [hA, e1, e2]
    refine ⟨hx0, hhit, ih (fun j => S (j + 1)) (h0.trans hS1.le) (fun j hj => h1 (j + 1) (Nat.succ_le_succ hj)) (fun j hj => h2 (j + 1) (Nat.succ_lt_succ hj))
      fun j hj => h3 (j + 1) (Nat.succ_lt_succ hj)⟩

/-- **The times of the letters increase strictly.** -/
theorem strict_times (h : Prg k C b r v c ω) {N J M : ℕ} (hlen : v.length = J + 2) (hM : (runOf k v c M).ended v)
    (hfin : (runOf k v c M).state.past.finish = pole) (h0 : ∀ n < N, (runOf k v c n).index = 0 ∧ (runOf k v c n).state.done = false)
    (hi : (runOf k v c N).index = 1) (h1 : ∀ m ≤ J, (runOf k v c (N + m)).insideTip) {aim : ℕ → Set Sph} {T : ℕ → ℝ}
    (hL : Legs (way k r v c M) T aim v.length) (hT : ∀ j ≤ v.length, Time k r v c M (stg k v c j) (T j)) (ha : emb r c (pt 0) ∉ aim 0) :
    (∀ j ≤ J + 1, T j < 1) ∧ (∀ j < J + 1, T j < T (j + 1) ∧ (way k r v c M).run (T (j + 1)) ∈ aim j) ∧ N + J ≤ M := by
  obtain ⟨hs, hoff⟩ := stages h.hk h.path (by omega) h0 hi h1
  have hT' : ∀ m ≤ J, Time k r v c M (N + m) (T (m + 1)) := fun m hm => (hs m hm).2 ▸ hT (m + 1) (by omega)
  have hhalf : ∀ m ≤ J, (way k r v c M).run (T (m + 1)) ∈ half := fun m hm => by
    rw [(hT' m hm).run h]
    exact (N47_2Fin.Pie.tr_half r).2 (h.fit.geo.up (h1 m hm).1).1
  have hpole : (way k r v c M).run 1 = pole := by
    refine Eq.trans (h.way_facts M).2.1 ?_
    rw [hfin, h.emb_pole]
  have hne : ∀ m ≤ J, T (m + 1) ≠ 1 := fun m hm e => pole_not_half (hpole ▸ e ▸ hhalf m hm)
  have hhit : ∀ m ≤ J, (way k r v c M).run (T (m + 1)) ∈ aim m := fun m hm =>
    (hL.hit m (by omega)).resolve_right fun e => hne m hm e.1
  have hz : T 0 < T 1 := by
    refine (hL.mono (Nat.zero_le 1)).lt_of_ne fun e => ha ?_
    have h2 := hhit 0 (Nat.zero_le _)
    rw [zero_add, ← e, hL.zero] at h2
    have h3 : (way k r v c M).run 0 = emb r c (pt 0) := (h.way_facts M).1
    rwa [h3] at h2
  refine ⟨fun j hj => ?_, fun j hj => ⟨?_, hhit j (by omega)⟩, ?_⟩
  · rcases j with _ | j
    · rw [hL.zero]; exact one_pos
    · exact (hL.le_one _).lt_of_ne (hne j (by omega))
  · rcases j with _ | j
    · exact hz
    refine (hL.mono (Nat.le_succ _)).lt_of_ne fun e => hoff j (by omega) ?_
    have h2 := (hT' j (by omega)).image h
    have h3 := (hT' (j + 1) (by omega)).image h
    rw [← e, h2] at h3
    have h4 : emb r c (runOf k v c (N + (j + 1))).state.past.finish ∈ emb r c '' (runOf k v c (N + j)).state.past.trace := by
      rw [h3]; exact mem_image_of_mem _ (N7_3Fin.finish_mem _)
    obtain ⟨y, hy, e2⟩ := h4
    exact h.emb_inj (h.inSeen _ hy) (h.inSeen _ (N7_3Fin.finish_mem _)) e2 ▸ hy
  · rw [← (hs J le_rfl).2]; exact stg_le hM (by omega)

end IGBlueprint.Lib.N47_4Fin
