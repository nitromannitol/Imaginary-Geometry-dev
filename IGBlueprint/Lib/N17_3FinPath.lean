import IGBlueprint.Lib.N17_3FinFloor
import IGBlueprint.Lib.N17_3FinJoin
import IGBlueprint.Lib.N17_3FinDet

/-!
# Node 17.3: the path glued from the past and the future

`Passes a c`: the path `c` in the strip traverses the gaps of the arms `a` in the order of their positions on the
floor, and the gaps lie on the two sides of a visit of zero. `passes`: this holds for the glued path of 17.1.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N17_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N15_8Fin hiding glue
open IGBlueprint.Lib.N17_1Fin (Fit Once Meet glue wallB glue_undo glue_trace floor_once pathL_eq gap_half)

local notation "I" => unitInterval

theorem Laid.congr {q : ℝ → Sph} {A : Set ℕ} {E E' : ℕ → Chamber} {u v u' v' : ℕ → ℝ} (h : Laid q A E u v)
    (hE : ∀ i ∈ A, E i = E' i) (hu : ∀ i ∈ A, u i = u' i) (hv : ∀ i ∈ A, v i = v' i) : Laid q A E' u' v' := by
  refine ⟨⟨fun i hi => ?_, fun i hi j hj hij => ?_, fun s t hs hst ht => ?_⟩, fun i hi => ?_, fun i hi => ?_,
    fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · rw [← hu i hi, ← hv i hi]; exact h.data.1 i hi
  · rw [← hu i hi, ← hv i hi, ← hu j hj, ← hv j hj]; exact h.data.2.1 i hi j hj hij
  · obtain ⟨i, hi, hx⟩ := h.data.2.2 s t hs hst ht
    exact ⟨i, hi, by rw [← hu i hi, ← hv i hi]; exact hx⟩
  · rw [← hE i hi, ← hu i hi]; exact h.enter i hi
  · rw [← hE i hi, ← hv i hi]; exact h.leave i hi
  · rw [← hE i hi, ← hu i hi, ← hv i hi]; exact h.inside i hi
  · rw [← hE i hi, ← hu i hi, ← hv i hi]; exact h.rim i hi
  · rw [← hE i hi]; exact h.ne i hi

theorem Clocked.ends {c : Curve} {q : ℝ → Sph} {φ : ℝ → ℝ} (h : Clocked c q φ) : c.start = q 0 ∧ c.finish = q 1 := by
  have i0 : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
  have i1 : (1 : ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
  obtain ⟨u, hu, he⟩ := h.surj i0
  obtain ⟨v, hv, he'⟩ := h.surj i1
  have h0 : φ 0 = 0 := le_antisymm ((h.mono i0 hu hu.1).trans he.le) (h.maps i0).1
  have h1 : φ 1 = 1 := le_antisymm (h.maps i1).2 (he'.ge.trans (h.mono hv i1 hv.2))
  have e0 := h.run 0 i0
  have e1 := h.run 1 i1
  rw [h0] at e0; rw [h1] at e1
  exact ⟨e0, e1⟩

/-- The gaps on both sides of the cut. -/
def allGaps (a : Arms) : Set Chamber := pastGaps a ∪ actualFuture a

/-- An enumeration of a family of chambers. -/
def Enum (A : Set ℕ) (E : ℕ → Chamber) (G : Set Chamber) : Prop := InjOn E A ∧ E '' A = G

/-- The path traverses the gaps of the arms. -/
structure Passes (a : Arms) (c : Curve) : Prop where
  within : c.trace ⊆ closure half
  start : c.start = pole
  finish : c.finish = realPt (-1)
  count : (allGaps a).Countable
  good : ∀ C ∈ allGaps a, C.marked ∧ C.U ⊆ half ∧ C.enter ∈ Floor ∧ C.leave ∈ Floor
  laid : ∀ A E, Enum A E (allGaps a) → Laid c.run A E (fun i => (E i).first c) (fun i => (E i).last c) ∧
    (∀ i ∈ A, ∀ j ∈ A, i ≠ j → ((E i).last c ≤ (E j).first c ↔ pos (E j).enter ≤ pos (E i).leave)) ∧
    ∃ t ∈ I, c.run t = pt 0 ∧ ∀ i ∈ A, (E i).last c ≤ t ∨ t ≤ (E i).first c

/-! ### The gaps of a frontier pair along the ray -/

theorem gap_ends {L : Curve} {C : Chamber} (h : C.gap L (alongRay .right)) :
    C.enter ∈ (alongRay .right).trace ∧ C.leave ∈ (alongRay .right).trace ∧ pos C.leave < pos C.enter := by
  obtain ⟨h1, h2, h3⟩ := h.2.2.2.1
  refine ⟨h2, h1, lt_of_le_of_ne ((ray_order h1 h2).1 ⟨h1, h2, h3⟩) fun e => ?_⟩
  have h4 := ((ray_order h2 h1).2 e.ge).2.2
  have h5 := le_antisymm h3 h4
  have e1 := (N17_2Step.firstTime_spec h1).2
  have e2 := (N17_2Step.firstTime_spec h2).2
  exact marked_ne h.1 (by rw [← e1, ← e2, h5])

theorem front_order {L c : Curve} (h : frontierOrder L (alongRay .right) c) {C D : Chamber}
    (hC : C.gap L (alongRay .right)) (hD : D.gap L (alongRay .right)) (hne : C ≠ D) :
    C.last c ≤ D.first c ↔ pos D.enter ≤ pos C.leave := by
  have h1 := h.2.2.2.2.2.2.2.2.2.2.1 C hC D hD hne
  have h2 := h.2.2.2.2.1 D.enter ⟨hD.2.2.1.2.1, (gap_ends hD).1⟩ C.leave ⟨hC.2.2.1.1, (gap_ends hC).2.1⟩
  exact h1.trans (h2.trans (ray_order (gap_ends hD).1 (gap_ends hC).2.1))

/-! ### First visits of a join -/

section Join

variable {p q : Curve} {φ : ℝ → ℝ}

theorem first_left (hφ : Clocked (p.join q) (after p.run q.run) φ) {x : Sph} (hx : x ∈ p.trace) :
    (p.join q).firstTime {x} = φ (p.firstTime {x} / 2) := by
  obtain ⟨h1, h2⟩ := N17_2Step.firstTime_spec hx
  refine hφ.first ⟨by linarith [h1.1], by linarith [h1.2]⟩ ((after_left _ _ h1.2).trans h2) fun u hu he => ?_
  unfold after at he
  split_ifs at he with h
  · linarith [N16_1Fin.firstTime_le (c := p) (r := x) (t := 2 * u) ⟨by linarith [hu.1], by linarith⟩ he]
  · linarith [h1.2, not_le.1 h]

theorem first_right (hφ : Clocked (p.join q) (after p.run q.run) φ) (hab : p.finish = q.start) {x : Sph}
    (hx : x ∈ q.trace) (ho : Once p x) :
    (p.join q).firstTime {x} = φ ((1 + q.firstTime {x}) / 2) := by
  obtain ⟨h1, h2⟩ := N17_2Step.firstTime_spec hx
  refine hφ.first ⟨by linarith [h1.1], by linarith [h1.2]⟩ ((after_right hab h1.1).trans h2) fun u hu he => ?_
  unfold after at he
  split_ifs at he with h
  · have h3 : 2 * u = 1 := ho _ ⟨by linarith [hu.1], by linarith⟩ he
    rw [h3, show p.run 1 = q.run 0 from hab] at he
    linarith [N16_1Fin.firstTime_le (c := q) (r := x) (t := 0) ⟨le_rfl, zero_le_one⟩ he]
  · linarith [N16_1Fin.firstTime_le (c := q) (r := x) (t := 2 * u - 1) ⟨by linarith [not_le.1 h], by linarith [hu.2]⟩ he]

end Join

variable {A B p f : Curve}

/-- The gaps of the future in the strip. -/
theorem future_eq (h : Fit A B p f) : actualFuture (A, inread (A, B)) =
    (fun D : Chamber => D.image (undo (A, inread (A, B)))) '' {D | D.gap (wallB B) (alongRay .right)} := by
  unfold actualFuture
  rw [unroll_eq h.past.1]
  congr 1
  show {C : Chamber | C.gap (pathL _) (alongRay .right)} = _
  rw [pathL_eq h.shape]

/-- The image of a gap of the future. -/
theorem future_good {a : Arms} (ha : landed a.1) {D : Chamber} (hm : D.marked) (hU : D.U ⊆ half) :
    (D.image (undo a)).marked ∧ (D.image (undo a)).U ⊆ half := by
  have hs := undo_strip ha
  have hD := chart_spec hm
  have hdom : undo a '' half ⊆ half := by
    rw [undo_half ha]
    exact fun z hz => (N6_6Region.dom_in (exists_inc ha).spec.1 hz).1
  have hpd : pole ∉ onSphere (incident a.1 (-1)).dom := by
    rintro ⟨z, -, hz⟩; exact OnePoint.coe_ne_infty z hz
  have hs' : StripChart (undo a) (onSphere (incident a.1 (-1)).dom) (undo a (pt 0)) (undo a pole) := by
    rw [(undo_facts ha).2.2.2.1, (undo_facts ha).2.2.2.2]; exact hs
  exact ⟨⟨_, N17_2Comp.stripChart_comp hpd hs' hD hU⟩, (image_mono hU).trans hdom⟩

/-- **The glued path passes the gaps.** -/
theorem passes (h : Fit A B p f) : Passes (A, inread (A, B)) (p.join (glue (A, f))) := by
  set a : Arms := (A, inread (A, B)) with ha
  have hA : landed a.1 := h.past.1
  obtain ⟨u1, u2, u3, u4, u5⟩ := undo_facts hA
  set T := undo a with hT
  have hfut := future_eq h
  rw [← ha] at hfut
  have hp := h.past.2.2.order
  have hf := h.fut.order
  set q := glue (A, f) with hq
  have hqe : q = f.map T := glue_undo hA h.half _
  have hab : p.finish = q.start := h.meet.finish.trans h.meet.start.symm
  have hrun : ∀ s, f.run s ∈ closure half := fun s => h.half (N9_8.run_mem_trace f s)
  obtain ⟨ψ, hψ⟩ := clocked_fun (u1.comp (N1_2.continuousOn_run f) fun s _ => hrun s)
  rw [← map_fun f T, ← hqe] at hψ
  obtain ⟨φ, hφ⟩ := clocked_fun (WindSwap.continuous_gj hab).continuousOn
  change Clocked (p.join q) (after p.run q.run) φ at hφ
  have hpg : ∀ C ∈ pastGaps a, C.gap (escaping A) (alongRay .right) := fun _ hC => hC
  have hfg : ∀ D : Chamber, D.gap (wallB B) (alongRay .right) → pos (D.image T).leave < pos (D.image T).enter ∧
      (D.image T).leave ∈ Floor ∧ (D.image T).enter ∈ Floor ∧ pos (D.image T).enter ≤ pos (pt 0) ∧
      pos (D.image T).leave ≤ pos (pt 0) := by
    intro D hD
    obtain ⟨g1, g2, g3⟩ := gap_ends hD
    have o1 := undo_order hA g1 g2
    have o2 := undo_order hA g2 g1
    exact ⟨lt_of_not_ge fun hn => absurd (o1.1.1 hn) (not_le.2 g3), o2.2.1, o1.2.1, o1.2.2, o2.2.2⟩
  have hTi : ∀ D D' : Chamber, D.gap (wallB B) (alongRay .right) → D'.gap (wallB B) (alongRay .right) →
      D.image T = D'.image T → D = D' := by
    intro D D' hD hD' he
    obtain ⟨g1, g2, -⟩ := gap_ends hD
    obtain ⟨g1', g2', -⟩ := gap_ends hD'
    have hrc : (alongRay .right).trace ⊆ closure half := N17_1Fin.ray_good.2.2.2
    have e1 : T '' D.U = T '' D'.U := congrArg Chamber.U he
    have e2 : T D.enter = T D'.enter := congrArg Chamber.enter he
    have e3 : T D.leave = T D'.leave := congrArg Chamber.leave he
    have k1 : D.U = D'.U := (u2.image_eq_image_iff ((gap_half hD).trans subset_closure)
      ((gap_half hD').trans subset_closure)).1 e1
    have k2 := u2 (hrc g1) (hrc g1') e2
    have k3 := u2 (hrc g2) (hrc g2') e3
    cases D; cases D'; simp only at k1 k2 k3; subst k1 k2 k3; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [N7_3Fin.trace_join hab]; exact union_subset h.meet.inP h.meet.inQ
  · have := after_left p.run q.run zero_le_one
    rw [zero_div] at this
    rw [hφ.ends.1, this]; exact h.meet.first
  · have := after_right (a := p.run) (b := q.run) hab zero_le_one
    rw [show ((1 : ℝ) + 1) / 2 = 1 by norm_num] at this
    rw [hφ.ends.2, this]; exact h.meet.last
  · refine (tiled_countable hp.2.2.2.2.2.2.2.1).union ?_
    rw [hfut]; exact (tiled_countable hf.2.2.2.2.2.2.2.1).image _
  · rintro C (hC | hC)
    · obtain ⟨g1, g2, -⟩ := gap_ends (hpg C hC)
      exact ⟨hC.1, gap_half (hpg C hC), (ray_floor g1).1, (ray_floor g2).1⟩
    · rw [hfut] at hC
      obtain ⟨D, hD, rfl⟩ := hC
      obtain ⟨k1, k2⟩ := future_good hA hD.1 (gap_half hD)
      exact ⟨k1, k2, (hfg D hD).2.2.1, (hfg D hD).2.1⟩
  intro N E ⟨hE, hEG⟩
  classical
  set N₁ := {i ∈ N | E i ∈ pastGaps a} with hN₁
  set N₂ := {i ∈ N | E i ∉ pastGaps a} with hN₂
  have hN : N = N₁ ∪ N₂ := by
    ext i; by_cases hi : E i ∈ pastGaps a <;> simp [hN₁, hN₂, hi]
  have hch : ∀ i, ∃ D : Chamber, i ∈ N₂ → D.gap (wallB B) (alongRay .right) ∧ D.image T = E i := by
    intro i
    by_cases hi : i ∈ N₂
    · have h1 : E i ∈ allGaps a := hEG ▸ mem_image_of_mem E hi.1
      rcases h1 with h1 | h1
      · exact absurd h1 hi.2
      · rw [hfut] at h1
        obtain ⟨D, hD, he⟩ := h1
        exact ⟨D, fun _ => ⟨hD, he⟩⟩
    · exact ⟨default, fun h => absurd h hi⟩
  choose D hD using hch
  have l1 : Laid p.run N₁ E (fun i => (E i).first p) fun i => (E i).last p :=
    laid_of hp.2.2.2.2.2.2.2.1 (hE.mono fun i hi => hi.1) (fun i hi => hi.2) fun C hC => by
      have h1 : C ∈ E '' N := hEG ▸ Or.inl hC
      obtain ⟨i, hi, rfl⟩ := h1
      exact ⟨i, ⟨hi, hC⟩, rfl⟩
  have hdis : ∀ C : Chamber, C.gap (wallB B) (alongRay .right) → C.image T ∉ pastGaps a := by
    intro C hC hC'
    obtain ⟨g1, g2, g3⟩ := gap_ends (hpg _ hC')
    exact absurd ((hfg C hC).2.2.2.1.trans (ray_floor g2).2) (not_le.2 g3)
  have l2 : Laid f.run N₂ D (fun i => (D i).first f) fun i => (D i).last f := by
    refine laid_of hf.2.2.2.2.2.2.2.1 (fun i hi j hj he => ?_) (fun i hi => (hD i hi).1) fun C hC => ?_
    · exact hE hi.1 hj.1 (by rw [← (hD i hi).2, ← (hD j hj).2, he])
    · have h1 : C.image T ∈ E '' N := hEG ▸ Or.inr (by rw [hfut]; exact ⟨C, hC, rfl⟩)
      obtain ⟨i, hi, he⟩ := h1
      have hi2 : i ∈ N₂ := ⟨hi, by rw [he]; exact hdis C hC⟩
      exact ⟨i, hi2, hTi _ _ (hD i hi2).1 hC ((hD i hi2).2.trans he)⟩
  have l0 := l2.chart u1 u2 hrun fun i hi => ⟨gap_half (hD i hi).1, by
    obtain ⟨g, hg⟩ := (future_good hA (hD i hi).1.1 (gap_half (hD i hi).1)).1
    exact hg.1.1.1.2.1.1⟩
  have l3 := l0.clock hψ
  have l4 := l3.congr (E' := E) (fun i hi => (hD i hi).2) (fun _ _ => rfl) fun _ _ => rfl
  have l5 := (laid_join (show p.run 1 = q.run 0 from hab) l1 l4 fun i hi hi' => hi.2 hi'.2)
  have l6 := l5.clock hφ
  rw [← hN] at l5 l6
  -- the first visits
  have hTf : ∀ x ∈ f.trace, q.firstTime {T x} = ψ (f.firstTime {x}) := by
    intro x hx
    obtain ⟨k1, k2⟩ := N17_2Step.firstTime_spec hx
    refine hψ.first k1 (congrArg T k2) fun u hu he => N16_1Fin.firstTime_le hu (u2 (hrun u) (h.half hx) he)
  have hTq : ∀ x ∈ f.trace, T x ∈ q.trace := fun x hx => by
    rw [show q.trace = T '' f.trace from glue_trace hA h.half _]; exact mem_image_of_mem T hx
  have t1 : ∀ i ∈ N, φ (times2 N₁ (fun i => (E i).first p) (ψ ∘ fun i => (D i).first f) i) =
      (E i).first (p.join q) := by
    intro i hi
    rw [hN] at hi
    rcases hi with hi | hi
    · rw [times2_left hi]
      exact (first_left hφ (hp.2.2.2.2.2.2.2.1.1 _ hi.2).2.1).symm
    · rw [times2_right fun h => hi.2 h.2]
      have hc := (hf.2.2.2.2.2.2.2.1.1 _ (hD i hi).1).2.1
      show _ = (p.join q).firstTime {(E i).enter}
      rw [← (hD i hi).2]
      show _ = (p.join q).firstTime {T (D i).enter}
      rw [first_right hφ hab (hTq _ hc) (floor_once h (gap_ends (hD i hi).1).1 _), hTf _ hc]
      rfl
  have t2 : ∀ i ∈ N, φ (times2 N₁ (fun i => (E i).last p) (ψ ∘ fun i => (D i).last f) i) =
      (E i).last (p.join q) := by
    intro i hi
    rw [hN] at hi
    rcases hi with hi | hi
    · rw [times2_left hi]
      exact (first_left hφ (hp.2.2.2.2.2.2.2.1.1 _ hi.2).2.2.1).symm
    · rw [times2_right fun h => hi.2 h.2]
      have hc := (hf.2.2.2.2.2.2.2.1.1 _ (hD i hi).1).2.2.1
      show _ = (p.join q).firstTime {(E i).leave}
      rw [← (hD i hi).2]
      show _ = (p.join q).firstTime {T (D i).leave}
      rw [first_right hφ hab (hTq _ hc) (floor_once h (gap_ends (hD i hi).1).2.1 _), hTf _ hc]
      rfl
  have hhalf : (1 / 2 : ℝ) ∈ I := ⟨by norm_num, by norm_num⟩
  refine ⟨l6.congr (fun _ _ => rfl) t1 t2, fun i hi j hj hij => ?_, φ (1 / 2), hφ.maps hhalf, ?_, fun i hi => ?_⟩
  · rw [← t2 i hi, ← t1 j hj, l5.clock_order hφ hi hj hij]
    have hne : E i ≠ E j := fun e => hij (hE hi hj e)
    rw [hN] at hi hj
    rcases hi with hi | hi <;> rcases hj with hj | hj
    · rw [times2_left hi, times2_left hj, ← front_order hp (hpg _ hi.2) (hpg _ hj.2) hne]
      constructor <;> intro h <;> linarith
    · rw [times2_left hi, times2_right fun h => hj.2 h.2]
      refine iff_of_true ?_ ?_
      · have := (l1.mem_v hi).2
        have := (l4.mem_u hj).1
        linarith
      · rw [← (hD j hj).2]
        exact (hfg _ (hD j hj).1).2.2.2.1.trans (ray_floor (gap_ends (hpg _ hi.2)).2.1).2
    · rw [times2_right fun h => hi.2 h.2, times2_left hj]
      refine iff_of_false ?_ ?_
      · have h1 := (l1.mem_u hj).2
        have h2 := (l4.data.1 i hi).1
        have h3 := (l4.data.1 i hi).2.1
        linarith
      · rw [not_le, ← (hD i hi).2]
        obtain ⟨g1, g2, g3⟩ := gap_ends (hpg _ hj.2)
        exact ((hfg _ (hD i hi).1).2.2.2.2.trans (ray_floor g2).2).trans_lt g3
    · rw [times2_right fun h => hi.2 h.2, times2_right fun h => hj.2 h.2]
      have hneD : D i ≠ D j := fun e => hne (by rw [← (hD i hi).2, ← (hD j hj).2, e])
      have k1 := l0.clock_order hψ hi hj hij
      have k2 := front_order hf (hD i hi).1 (hD j hj).1 hneD
      have k3 := (undo_order hA (gap_ends (hD j hj).1).1 (gap_ends (hD i hi).1).2.1).1
      rw [← (hD i hi).2, ← (hD j hj).2]
      refine Iff.trans ?_ (k1.trans (k2.trans k3.symm))
      show (1 + ψ _) / 2 ≤ (1 + ψ _) / 2 ↔ ψ _ ≤ ψ _
      constructor <;> intro h <;> linarith
  · rw [hφ.run _ hhalf]
    have := after_left p.run q.run le_rfl
    rw [this]; exact h.meet.finish
  · rw [← t1 i hi, ← t2 i hi]
    rw [hN] at hi
    rcases hi with hi | hi
    · left
      rw [times2_left hi]
      have := l1.mem_v hi
      exact hφ.mono ⟨by linarith [this.1], by linarith [this.2]⟩ hhalf (by linarith [this.2])
    · right
      rw [times2_right fun h => hi.2 h.2]
      have := l4.mem_u hi
      exact hφ.mono hhalf ⟨by linarith [this.1], by linarith [this.2]⟩ (by linarith [this.1])

end IGBlueprint.Lib.N17_3Fin
