import IGBlueprint.Lib.N28_2FinPerScene
import IGBlueprint.Lib.N28_2FinHelp
import IGBlueprint.Lib.N28_2FinAtlas

/-!
# Node 28.2, persistence: the contacts of a ladder of loops

`mem_loop`: a later visit to the closed past is a visit to the loop. `first_of_fresh`, `first_of_prev`: shortly before a
closing time the passage is off its past. `Ladder.exists_contact`: every visit of a ladder which is not fresh is a
`Contact` with one of its loops. `Ladder.induct`: induction over the loops.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N28_2P8

open IGBlueprint IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N28_2FinPer
open IGBlueprint.Lib.N28_2Fin (IsPath fresh_of localArc_cont)

/-- The closure of the outside of a closed set adds only points of the set. -/
theorem closure_outer {C : Set ℂ} (hC : IsClosed C) : closure (outer C) ⊆ outer C ∪ C := by
  intro x hx
  by_cases h : x ∈ C
  · exact Or.inr h
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 hC.isOpen_compl x h
  obtain ⟨y, ⟨U, hU, hpc, hyU, hun⟩, hxy⟩ := Metric.mem_closure_iff.1 hx r hr
  exact Or.inl ⟨U ∪ ball x r, union_subset hU hb, hpc.union y hyU (by rwa [mem_ball, dist_comm])
    (convex_ball x r).isPreconnected, Or.inr (mem_ball_self hr), fun h => hun (h.subset subset_union_left)⟩

variable {a : Passage} {u t v w : ℝ}

theorem closed_loop (pa : IsPath a) (hI : Icc u t ⊆ a.I) : IsClosed (a.pos '' Icc u t) :=
  (isCompact_Icc.image_of_continuousOn (pa.cont.mono hI)).isClosed

/-- A visit after the closing time to the closed past is a visit to the loop. -/
theorem mem_loop (pa : IsPath a) (hL : Loop a u t) (hv : v ∈ a.I) (htv : t < v) (h : a.pos v ∈ a.earlier t) :
    ∃ y ∈ Ico u t, a.pos v = a.pos y := by
  rcases closure_outer (closed_loop pa hL.sub) (hL.future v hv htv) with h1 | ⟨y, hy, hye⟩
  · exact absurd h1 (disjoint_left.1 hL.past h)
  · rcases hy.2.eq_or_lt with h2 | h2
    · exact ⟨u, ⟨le_rfl, hL.lt⟩, by rw [← hye, h2, hL.base]⟩
    · exact ⟨y, ⟨hy.1, h2⟩, hye.symm⟩

theorem earlier_split (pa : IsPath a) {q : ℝ} (ht : t ∈ a.I) (hq : q ∈ a.I) :
    a.earlier q ⊆ a.earlier t ∪ a.pos '' Icc t q := by
  refine closure_minimal ?_ (isClosed_closure.union (closed_loop pa (pa.ord.out ht hq)))
  rintro _ ⟨x, ⟨hx, hxq⟩, rfl⟩
  rcases le_total x t with h | h
  · exact Or.inl (subset_closure ⟨x, ⟨hx, h⟩, rfl⟩)
  · exact Or.inr ⟨x, ⟨h, hxq⟩, rfl⟩

/-- Fresh visits are off the past shortly before. -/
theorem first_of_fresh (hut : u < t) (hw : w < u) (hf : ∀ s ∈ Ioo w t, a.fresh s) :
    ∃ q ∈ Ioo u t, ∀ v ∈ Ioo q t, a.pos v ∉ a.earlier q := by
  refine ⟨(u + t) / 2, ⟨by linarith, by linarith⟩, fun v hv h => ?_⟩
  refine (hf v ⟨by linarith [hv.1], hv.2⟩).2.2 (Ioi ((u + t) / 2)) (Ioi_mem_nhds hv.1) ?_
  have hsub : a.I ∩ Iic ((u + t) / 2) ⊆ (a.I ∩ Iic v) \ Ioi ((u + t) / 2) := fun x hx =>
    ⟨⟨hx.1, le_trans hx.2 hv.1.le⟩, fun h1 => absurd (mem_Ioi.1 h1) (not_lt.2 hx.2)⟩
  exact closure_mono (image_mono hsub) h

/-- A closed set which is visited at times close to `t` contains the position at `t`. -/
theorem mem_of_late (pa : IsPath a) (ht : t ∈ a.I) (hut : u < t) {K : Set ℂ} (hK : IsClosed K)
    (h : ∀ q ∈ Ioo u t, ∃ v ∈ Ioo q t, a.pos v ∈ K) : a.pos t ∈ K := by
  by_contra hn
  obtain ⟨d, hd, hd'⟩ := Metric.eventually_nhds_iff.1
    ((localArc_cont (pa.arc t ht)).eventually (hK.isOpen_compl.mem_nhds hn))
  have h1 : max ((u + t) / 2) (t - d / 2) ∈ Ioo u t :=
    ⟨lt_max_of_lt_left (by linarith), max_lt (by linarith) (by linarith)⟩
  obtain ⟨v, hv, hvK⟩ := h _ h1
  refine hd' ?_ hvK
  have := (le_max_right ((u + t) / 2) (t - d / 2)).trans_lt hv.1
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [hv.2]

/-- **Before the next closing time the contacts with the last loop stop.** Contacts follow the loop in the order of
time, so they cannot come back to the start of the next loop. -/
theorem first_of_prev (pa : IsPath a) {u' t' : ℝ} (hL : Loop a u t) (htu : t' < u)
    (hP : ∀ S ∈ Ioo t' t, PastLoop a u' t' S) : ∃ q ∈ Ioo u t, ∀ v ∈ Ioo q t, a.pos v ∉ a.earlier q := by
  have hut := hL.lt
  have uI : u ∈ a.I := hL.sub ⟨le_rfl, hut.le⟩
  have tI : t ∈ a.I := hL.sub ⟨hut.le, le_rfl⟩
  have hP₁ := hP u ⟨htu, hut⟩
  have hL' : Loop a u' t' := hP₁.loop
  have t'I : t' ∈ a.I := hL'.sub ⟨hL'.lt.le, le_rfl⟩
  have hA : ∃ q ∈ Ioo u t, ∀ v ∈ Ioo q t, a.pos v ∉ a.pos '' Icc u' t' := by
    by_contra! hcon
    obtain ⟨y, hy, hye⟩ := mem_of_late pa tI hut (closed_loop pa hL'.sub) hcon
    obtain ⟨v₀, hv₀, y₀, hy₀, hye₀⟩ := hcon ((u + t) / 2) ⟨by linarith, by linarith⟩
    have hu0 : u < v₀ := by linarith [hv₀.1]
    have hP₂ := hP v₀ ⟨htu.trans hu0, hv₀.2⟩
    have h1 := (hP₂.order u ⟨htu, hu0.le⟩ v₀ ⟨htu.trans hu0, le_rfl⟩ y hy y₀ hy₀ (hL.base.trans hye.symm)
      hye₀.symm).2.2 hu0
    have h2 : a.pos t ∈ a.pos '' Icc y₀ t' := by
      refine mem_of_late pa tI hut (closed_loop pa ((Icc_subset_Icc hy₀.1 le_rfl).trans hL'.sub)) fun q hq => ?_
      obtain ⟨v, hv, x, hx, hxe⟩ := hcon (max q v₀) ⟨lt_max_of_lt_left hq.1, max_lt hq.2 hv₀.2⟩
      have hv0 : v₀ < v := (le_max_right _ _).trans_lt hv.1
      have h3 := ((hP v ⟨htu.trans (hu0.trans hv0), hv.2⟩).order v₀ ⟨htu.trans hu0, hv0.le⟩ v
        ⟨htu.trans (hu0.trans hv0), le_rfl⟩ y₀ hy₀ x hx hye₀.symm hxe.symm).2.2 hv0
      exact ⟨v, ⟨(le_max_left _ _).trans_lt hv.1, hv.2⟩, x, ⟨h3.le, hx.2⟩, hxe⟩
    obtain ⟨x, hx, hxe⟩ := h2
    have hx' : x ∈ Icc u' t' := ⟨hy₀.1.trans hx.1, hx.2⟩
    have huu : u ∈ Ioc t' u := ⟨htu, le_rfl⟩
    have h4 := hP₁.order u huu u huu y hy x hx' (hL.base.trans hye.symm) (hL.base.trans hxe.symm)
    have h5 := hP₁.order u huu u huu x hx' y hy (hL.base.trans hxe.symm) (hL.base.trans hye.symm)
    have h6 := hL'.inj ⟨hy.1, h4.2.1⟩ ⟨hx'.1, h5.2.1⟩ (hye.trans hxe.symm)
    linarith [hx.1]
  obtain ⟨q, hq, hqa⟩ := hA
  refine ⟨q, hq, fun v hv h => ?_⟩
  have hqI : q ∈ a.I := hL.sub ⟨hq.1.le, hq.2.le⟩
  have hvI : v ∈ a.I := hL.sub ⟨(hq.1.trans hv.1).le, hv.2.le⟩
  have htv : t' < v := htu.trans (hq.1.trans hv.1)
  rcases earlier_split pa t'I hqI h with h1 | ⟨x, hx, hxe⟩
  · obtain ⟨y, hy, hye⟩ := mem_loop pa hL' hvI htv h1
    exact hqa v hv ⟨y, Ico_subset_Icc_self hy, hye.symm⟩
  · have := (hP v ⟨htv, hv.2⟩).inj ⟨hx.1, hx.2.trans hv.1.le⟩ ⟨htv.le, le_rfl⟩ hxe
    linarith [hx.2, hv.1]

/-- A visit beyond the last loop which is not fresh is a contact. -/
theorem exists_contact (pa : IsPath a) {S s : ℝ} (hP : PastLoop a u t S) (hs : s ∈ Ico t S) (hf : ¬ a.fresh s)
    (h1 : ∃ q ∈ Ioo u t, ∀ v ∈ Ioo q t, a.pos v ∉ a.earlier q) : ∃ y, Contact a u t S s y := by
  rcases hs.1.eq_or_lt with h2 | h2
  · exact ⟨u, hP, hs, ⟨le_rfl, hP.loop.lt⟩, by rw [← h2, hP.loop.base], fun _ => ⟨rfl, h1⟩⟩
  · have tI : t ∈ a.I := hP.loop.sub ⟨hP.loop.lt.le, le_rfl⟩
    have sI : s ∈ a.I := pa.ord.out tI hP.mem ⟨h2.le, hs.2.le⟩
    have h3 : a.pos s ∈ a.earlier t := by
      by_contra h
      exact hf (fresh_of pa h2 tI sI (hP.inj.mono (Icc_subset_Icc le_rfl hs.2.le)) h)
    obtain ⟨y, hy, hye⟩ := mem_loop pa hP.loop sI h2 h3
    exact ⟨y, hP, hs, hy, hye, fun h => absurd h h2.ne'⟩

variable {T : ℝ} {n : ℕ} {U C : ℕ → ℝ}

theorem ladder_low (hL : Ladder a w T n U C) : ∀ i ≤ n, w < U i := by
  intro i
  induction i with
  | zero => exact fun _ => hL.first
  | succ i ih => exact fun h => ((ih (by omega)).trans (hL.loop i (by omega)).lt).trans (hL.after i (by omega))

theorem ladder_mono (hL : Ladder a w T n U C) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ n) : C i ≤ C j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih =>
    exact (ih (by omega)).trans ((hL.after j (by omega)).trans (hL.loop (j + 1) hj).lt).le

/-- **Every visit of a ladder which is not fresh is a contact with one of its loops.** -/
theorem exists_ladder_contact (pa : IsPath a) (hL : Ladder a w T n U C) {s : ℝ} (hs : s ∈ Ioo w T)
    (hf : ¬ a.fresh s) : ∃ i ≤ n, ∃ S y, Contact a (U i) (C i) S s y := by
  classical
  have h0 : C 0 ≤ s := not_lt.1 fun h => hf (hL.fresh s ⟨hs.1, h⟩)
  set i := Nat.findGreatest (fun i => C i ≤ s) n with hi
  have hin : i ≤ n := Nat.findGreatest_le n
  have hCi : C i ≤ s := Nat.findGreatest_spec (P := fun i => C i ≤ s) (Nat.zero_le n) h0
  refine ⟨i, hin, ?_⟩
  -- the passage was off its past before the closing time
  have hfirst : ∃ q ∈ Ioo (U i) (C i), ∀ v ∈ Ioo q (C i), a.pos v ∉ a.earlier q := by
    rcases Nat.eq_zero_or_pos i with h | h
    · rw [h]; exact first_of_fresh (hL.loop 0 (Nat.zero_le n)).lt hL.first hL.fresh
    · obtain ⟨j, hj⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      rw [hj]
      exact first_of_prev pa (hL.loop (j + 1) (hj ▸ hin)) (hL.after j (by omega)) (hL.beyond j (by omega))
  rcases hin.eq_or_lt with h | h
  · obtain ⟨y, hy⟩ := exists_contact pa (hL.last T ⟨h ▸ hCi.trans_lt hs.2, le_rfl⟩) ⟨h ▸ hCi, hs.2⟩ hf (h ▸ hfirst)
    exact ⟨T, y, by rw [h]; exact hy⟩
  · have h1 : s < C (i + 1) := by
      by_contra h2
      exact absurd (Nat.le_findGreatest (P := fun i => C i ≤ s) h (not_lt.1 h2)) (by omega)
    obtain ⟨y, hy⟩ := exists_contact pa (S := (s + C (i + 1)) / 2)
      (hL.beyond i h _ ⟨by linarith, by linarith⟩) ⟨hCi, by linarith⟩ hf hfirst
    exact ⟨_, y, hy⟩

/-- **Induction over the loops of a ladder.** -/
theorem ladder_induct (pa : IsPath a) (hL : Ladder a w T n U C) {P : ℝ → Prop}
    (h0 : ∀ s ∈ Ioo w T, a.fresh s → P s)
    (h1 : ∀ s ∈ Ioo w T, ∀ u t S y, w < u → Contact a u t S s y → (∀ r ∈ Ioo w t, P r) → P s) :
    ∀ s ∈ Ioo w T, P s := by
  have key : ∀ i, i ≤ n → ∀ s ∈ Ioo w T, ∀ S y, Contact a (U i) (C i) S s y → P s := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro hi s hs S y hC
      refine h1 s hs _ _ S y (ladder_low hL i hi) hC fun r hr => ?_
      have hrT : r ∈ Ioo w T := ⟨hr.1, hr.2.trans (hC.mem.1.trans_lt hs.2)⟩
      by_cases hf : a.fresh r
      · exact h0 r hrT hf
      · obtain ⟨j, hj, S', y', hC'⟩ := exists_ladder_contact pa hL hrT hf
        have hji : j < i := by
          by_contra h
          exact absurd (hC'.mem.1.trans_lt hr.2) (not_lt.2 (ladder_mono hL (not_lt.1 h) hj))
        exact ih j hji hj r hrT S' y' hC'
  intro s hs
  by_cases hf : a.fresh s
  · exact h0 s hs hf
  · obtain ⟨i, hi, S, y, hC⟩ := exists_ladder_contact pa hL hs hf
    exact key i hi s hs S y hC

end IGBlueprint.Lib.N28_2P8
