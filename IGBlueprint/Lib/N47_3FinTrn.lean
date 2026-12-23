import IGBlueprint.Lib.N47_3FinTms
import IGBlueprint.Lib.N47_3FinTwo

/-!
# Node 47.3, `ContStep`: common initial parts

`Pr A B t t'`: the parts of `A` until `t` and of `B` until `t'` are the same. `meet_pr`, `ahead_pr`: common pieces of two curves and of two other curves
with the same initial parts. `Prg.hatted`: a letter of a path is a piece of the path in which this letter is held for ever.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N47_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N47_2Fin (runOf)
open IGBlueprint.Lib.N62_8Fin (Sample)
open IGBlueprint.Lib.N59_1Fin (Meet Ahead arc_eq arc_run arc_cut arc_image)

local notation "𝕀" => unitInterval

variable {A B P Q P' Q' : Curve} {a b t t' u u' v v' : ℝ}

/-- The parts of `A` until `t` and of `B` until `t'` are the same. -/
structure Pr (A B : Curve) (t t' : ℝ) : Prop where
  mem : t ∈ 𝕀
  mem' : t' ∈ 𝕀
  eq : A.part 0 t = B.part 0 t'

namespace Pr

theorem symm (h : Pr A B t t') : Pr B A t' t := ⟨h.mem', h.mem, h.eq.symm⟩

theorem run (h : Pr A B t t') : A.run t = B.run t' := (arc_run h.eq).2

theorem image (h : Pr A B t t') : A.run '' Icc 0 t = B.run '' Icc 0 t' := arc_image le_rfl h.mem.1 h.mem.2 le_rfl h.mem'.1 h.mem'.2 h.eq

theorem lt (hA : A.Simple) (h : Pr A B t t') (h' : Pr A B u u') (htu : t < u) : t' < u' := by
  by_contra hc
  have h1 : B.run u' ∈ B.run '' Icc 0 t' := mem_image_of_mem _ ⟨h'.mem'.1, not_lt.1 hc⟩
  rw [← h.image, ← h'.run] at h1
  obtain ⟨x, hx, h2⟩ := h1
  have h3 := hA ⟨hx.1, hx.2.trans h.mem.2⟩ h'.mem h2
  linarith [hx.2]

theorem part (hA : A.Simple) (hB : B.Simple) (h : Pr A B t t') (h' : Pr A B u u') (htu : t < u) : A.part t u = B.part t' u' := by
  have hlt := h.lt hA h' htu
  refine arc_eq hA hB h.mem.1 htu h'.mem.2 h.mem'.1 hlt h'.mem'.2 h.run ?_
  have key : ∀ {A B : Curve} {t t' u u' : ℝ}, A.Simple → t' ≤ u' → Pr A B t t' → Pr A B u u' → A.run '' Icc t u ⊆ B.run '' Icc t' u' := by
    rintro A B t t' u u' hA htu' h h' _ ⟨x, hx, rfl⟩
    have h1 : A.run x ∈ B.run '' Icc 0 u' := by rw [← h'.image]; exact mem_image_of_mem _ ⟨h.mem.1.trans hx.1, hx.2⟩
    obtain ⟨y, hy, h2⟩ := h1
    rcases le_or_gt t' y with h3 | h3
    · exact ⟨y, ⟨h3, hy.2⟩, h2⟩
    · have h4 : B.run y ∈ A.run '' Icc 0 t := by rw [h.image]; exact mem_image_of_mem _ ⟨hy.1, h3.le⟩
      obtain ⟨z, hz, h5⟩ := h4
      have h6 : z = x := hA ⟨hz.1, hz.2.trans h.mem.2⟩ ⟨h.mem.1.trans hx.1, hx.2.trans h'.mem.2⟩ (h5.trans h2)
      have h7 : x = t := le_antisymm (h6 ▸ hz.2) hx.1
      exact ⟨t', ⟨le_rfl, htu'⟩, by rw [h7, h.run]⟩
  exact Subset.antisymm (key hA hlt.le h h') (key hB htu.le h.symm h'.symm)

theorem down (hA : A.Simple) (hB : B.Simple) (h : Pr A B u u') (ht : t ∈ Icc 0 u) : ∃ t' ∈ Icc 0 u', Pr A B t t' := by
  have ht01 : t ∈ 𝕀 := ⟨ht.1, ht.2.trans h.mem.2⟩
  have h0 : A.run 0 = B.run 0 := (arc_run h.eq).1
  rcases ht.1.eq_or_lt with e | e
  · subst e
    exact ⟨0, ⟨le_rfl, h.mem'.1⟩, ⟨N43_4Fin.mem0, N43_4Fin.mem0, N59_1Fin.arc_point h0⟩⟩
  have h1 : A.run t ∈ B.run '' Icc 0 u' := by rw [← h.image]; exact mem_image_of_mem _ ⟨ht.1, ht.2⟩
  obtain ⟨x, hx, h2⟩ := h1
  have hu : 0 < u := e.trans_le ht.2
  have hu' : 0 < u' := by
    refine lt_of_le_of_ne h.mem'.1 fun e' => ?_
    have h3 := h.image
    rw [← e', Icc_self, image_singleton] at h3
    have h4 : A.run u ∈ ({B.run 0} : Set Sph) := by rw [← h3]; exact mem_image_of_mem _ ⟨hu.le, le_rfl⟩
    exact hu.ne' (hA h.mem N43_4Fin.mem0 (h4.trans h0.symm))
  rcases ht.2.eq_or_lt with e' | e'
  · exact ⟨u', ⟨h.mem'.1, le_rfl⟩, e' ▸ h⟩
  obtain ⟨c, hc, h3, -, h4⟩ := arc_cut hB hA le_rfl hu' h.mem'.2 le_rfl hu h.mem.2 h.eq.symm (c := t) ⟨ht.1, e'⟩
  exact ⟨c, ⟨hc.1, hc.2.le⟩, ⟨ht01, ⟨hc.1, hc.2.le.trans h.mem'.2⟩, (h4 e).2.symm⟩⟩

end Pr

/-- A common piece is cut behind a time of the first curve. -/
theorem arc_head (hA : A.Simple) (hB : B.Simple) (ha : 0 ≤ a) (hat : a < t) (ht : t ≤ 1) (hb : 0 ≤ b) (hbv : b < v) (hv : v ≤ 1)
    (h : A.part a t = B.part b v) {c : ℝ} (hc : c ∈ Ioc a t) : ∃ c' ∈ Ioc b v, A.part a c = B.part b c' := by
  rcases hc.2.eq_or_lt with e | e
  · exact ⟨v, ⟨hbv, le_rfl⟩, e ▸ h⟩
  · obtain ⟨c', hc', -, -, h1⟩ := arc_cut hB hA hb hbv hv ha hat ht h.symm (c := c) ⟨hc.1.le, e⟩
    obtain ⟨h2, h3⟩ := h1 hc.1
    exact ⟨c', ⟨h2, hc'.2.le⟩, h3.symm⟩

theorem meet_pr (hP : P.Simple) (hP' : P'.Simple) (hQ : Q.Simple) (hQ' : Q'.Simple) (h : Meet P Q t v) (h1 : Pr P P' t t') (h2 : Pr Q Q' v v') :
    Meet P' Q' t' v' := by
  obtain ⟨a, ha, b, hb, h⟩ := h
  obtain ⟨a', ha', h3⟩ := h1.down hP hP' ⟨ha.1, ha.2.le⟩
  obtain ⟨b', hb', h4⟩ := h2.down hQ hQ' ⟨hb.1, hb.2.le⟩
  exact ⟨a', ⟨ha'.1, h3.lt hP h1 ha.2⟩, b', ⟨hb'.1, h4.lt hQ h2 hb.2⟩, by rw [← h3.part hP hP' h1 ha.2, ← h4.part hQ hQ' h2 hb.2, h]⟩

/-- **Pieces ahead**: from the curves `P'`, `Q'` to `P`, `Q`, when there is room. -/
theorem ahead_pr (hP : P.Simple) (hP' : P'.Simple) (hQ : Q.Simple) (hQ' : Q'.Simple) (h : Ahead P' Q' t' v') (h1 : Pr P P' t t') (h2 : Pr Q Q' v v')
    (h3 : Pr P P' u u') (htu : t < u) {w w' : ℝ} (h4 : Pr Q Q' w w') (hvw : v < w) : Ahead P Q t v := by
  obtain ⟨p, hp, q, hq, h⟩ := h
  have l1 := h1.lt hP h3 htu
  have l2 := h2.lt hQ h4 hvw
  obtain ⟨q₁, hq₁, e1⟩ := arc_head hP' hQ' h1.mem'.1 hp.1 hp.2 h2.mem'.1 hq.1 hq.2 h (c := min p u') ⟨lt_min hp.1 l1, min_le_left _ _⟩
  have m1 : t' < min p u' := lt_min hp.1 l1
  obtain ⟨p₂, hp₂, e2⟩ := arc_head hQ' hP' h2.mem'.1 hq₁.1 (hq₁.2.trans hq.2) h1.mem'.1 m1 ((min_le_left _ _).trans hp.2) e1.symm (c := min q₁ w')
    ⟨lt_min hq₁.1 l2, min_le_left _ _⟩
  obtain ⟨x, hx, k1⟩ := h3.symm.down hP' hP (t := p₂) ⟨h1.mem'.1.trans hp₂.1.le, hp₂.2.trans (min_le_right _ _)⟩
  obtain ⟨y, hy, k2⟩ := h4.symm.down hQ' hQ (t := min q₁ w') ⟨h2.mem'.1.trans (lt_min hq₁.1 l2).le, min_le_right _ _⟩
  have n1 := h1.symm.lt hP' k1 hp₂.1
  have n2 := h2.symm.lt hQ' k2 (lt_min hq₁.1 l2)
  exact ⟨x, ⟨n1, k1.mem'.2⟩, y, ⟨n2, k2.mem'.2⟩, by
    rw [← h1.symm.part hP' hP k1 hp₂.1, ← h2.symm.part hQ' hQ k2 (lt_min hq₁.1 l2), e2]⟩

variable {k : ℝ} {C : Set Sample} {bd : Steps} {r : ℝ} {pl : BoundaryPlan} {c : Outward} {ω : HField} {j n N N' : ℕ} {i : BoundaryTurn}

theorem hat_complete : (hat pl j i).complete := ⟨hold i, by unfold hat; rw [List.getLast?_append]; rfl, fun _ _ => rfl, fun _ _ => rfl⟩

theorem hat_state (hj : pl[j]? = some i) (hN : (runOf k pl c N).ended pl) (hlt : stg k pl c j < stg k pl c (j + 1)) :
    ∃ n, stg k pl c (j + 1) = n + 1 ∧ stg k pl c j ≤ n ∧ (∀ m, stg k pl c j ≤ m → m ≤ n → runOf k (hat pl j i) c m = runOf k pl c m) ∧
      ∀ m, stg k pl c j ≤ m → m ≤ n → (runOf k pl c m).index = j ∧ (runOf k pl c m).state.done = false := by
  have hjl : j < pl.length := (List.getElem?_eq_some_iff.1 hj).1
  have hm : ∀ m, stg k pl c j ≤ m → m < stg k pl c (j + 1) → (runOf k pl c m).index = j ∧ (runOf k pl c m).state.done = false :=
    fun m h1 h2 => idx_mid hN hjl h1 h2
  exact ⟨stg k pl c (j + 1) - 1, by omega, by omega, fun m h1 h2 => hat_eq hj m (hm m h1 (by omega)).1.le, fun m h1 h2 => hm m h1 (by omega)⟩

/-- The path with the letter held for ever. -/
theorem Prg.hat_run (h : Prg k C bd r (hat pl j i) c ω) (hj : j ≤ pl.length) : ∃ N, Run k C bd r (hat pl j i) c ω N j (hold i) := by
  have he := ended_bound h.hk h.ang h.path
  refine ⟨bound (c.stepMean k) (hat pl j i), h, hat_at hj, fun _ _ => rfl, fun _ _ => rfl, ?_⟩
  rcases he with h1 | h1
  · exact h1
  · exact complete_done hat_complete _ h1

/-- **A letter of a path is a piece of the path in which this letter is held for ever.** -/
theorem Prg.hatted (h : Prg k C bd r pl c ω) (H : Run k C bd r (hat pl j i) c ω N' j (hold i)) (hP : (way k r pl c N).Simple) (hj : pl[j]? = some i)
    (hN : (runOf k pl c N).ended pl) (h0 : Time k r pl c N (stg k pl c j) t) (h1 : Time k r pl c N (stg k pl c (j + 1)) u) (htu : t < u) :
    stg k pl c j < stg k pl c (j + 1) ∧ stg k pl c j ≤ N' ∧
      ∃ t' u', Time k r (hat pl j i) c N' (stg k pl c j) t' ∧ Pr (way k r pl c N) (way k r (hat pl j i) c N') t t' ∧
        Pr (way k r pl c N) (way k r (hat pl j i) c N') u u' := by
  have hjl : j < pl.length := (List.getElem?_eq_some_iff.1 hj).1
  have hlt : stg k pl c j < stg k pl c (j + 1) := by
    refine lt_of_le_of_ne (stg_mono hN hjl (Nat.le_succ j)) fun e => ?_
    have h2 := h0.eq
    rw [e] at h2
    exact htu.ne (hP h0.mem h1.mem (arc_run (h2.trans h1.eq.symm)).2)
  obtain ⟨n, e1, e2, e3, e4⟩ := hat_state hj hN hlt
  have hlow : ∀ m, stg k pl c j ≤ m → m ≤ n → m < N' := fun m h2 h3 => by
    by_contra hc
    have h4 := done_mono (not_lt.1 hc) H.done
    rw [e3 m h2 h3, (e4 m h2 h3).2] at h4; exact Bool.noConfusion h4
  refine ⟨hlt, (hlow _ le_rfl e2).le, ?_⟩
  obtain ⟨t', ht'⟩ := H.prg.exists_time (r := r) (hlow _ le_rfl e2).le
  obtain ⟨s, hs⟩ := H.prg.exists_time (r := r) (Nat.succ_le_of_lt (hlow n e2 le_rfl))
  refine ⟨t', ?_⟩
  have h2 : (way k r pl c (n + 1)).Prefix (way k r (hat pl j i) c N') := by
    have h3 : (runOf k pl c (n + 1)).state.past.Prefix (runOf k (hat pl j i) c (n + 1)).state.past := by
      rw [Run.succ_eq, Run.succ_eq, e3 n e2 le_rfl]
      exact step_hold (h.st n) (h.launch n) hj (e4 n e2 le_rfl).1 (e4 n e2 le_rfl).2
    exact StrongMarkov.prefix_trans (pre_map h3 (H.prg.emb_cont.mono (H.prg.sub _))) (H.prg.way_pre (hlow n e2 le_rfl))
  obtain ⟨u', hu', h3⟩ := h2
  refine ⟨u', ht', ⟨h0.mem, ht'.mem, ?_⟩, ⟨h1.mem, hu', ?_⟩⟩
  · rw [h0.eq, ht'.eq]; unfold way; rw [e3 _ le_rfl e2]
  · rw [h1.eq, h3, e1]

end IGBlueprint.Lib.N47_3Fin
