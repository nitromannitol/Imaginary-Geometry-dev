import IGBlueprint.Lib.N42_1FinState

/-!
# Node 42.1: the walk stops after a bounded number of steps

`pot`: twice the number of unused instructions and of visible changes of the boundary data ahead, plus
one while an active piece can be launched. It decreases at every step (`pot_step`).
`atStage_const`: the state does not change after `bound b u` steps, `result_eq`.
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N42_1Fin

open IGBlueprint IGBlueprint.Lib.N7_3Fin

variable {k : ℝ} {b : Steps} {u : BoundaryPlan} {c : Outward} {i : BoundaryTurn}

/-- The changes of the data which are visible from the current chart. -/
def ahead (b : Steps) (f : SphereMap) (q : Curve) : Set ℝ :=
  {y | y ∈ b.changes ∧ ∃ s : Side, ∃ x ∈ s.ray, f (realPt x) = realPt y ∧ realPt y ∉ q.trace}

theorem ahead_finite (b : Steps) (f : SphereMap) (q : Curve) : (ahead b f q).Finite :=
  b.changes.finite_toSet.subset fun _ h => h.1

theorem ahead_sub {f ζ : SphereMap} {q d : Curve} (h : Geo f q) (g : Geo ζ d)
    (hexp : ∀ s : Side, ∀ x ∈ s.ray, realPt x ∈ d.trace → f (realPt x) ∉ q.trace) :
    ahead b (f ∘ ζ) (q.join (d.map f)) ⊆ ahead b f q := by
  rintro y ⟨h1, s, x, hx, he, hn⟩
  obtain ⟨a, ha, -, -, h3, h4⟩ := h.vis_comp g hexp hx he hn
  exact ⟨h1, s, a, ha, h3, h4⟩

/-- An active piece can be launched. -/
def active (k : ℝ) (u : BoundaryPlan) (c : Outward) : Prop :=
  ∃ i, u[c.index]? = some i ∧ c.state.runs k i.θ

def pot (k : ℝ) (b : Steps) (u : BoundaryPlan) (c : Outward) : ℕ :=
  if c.ended u then 0 else
    2 * ((u.length - c.index) + (ahead b c.state.chart c.state.past).ncard) +
      if active k u c then 1 else 0

theorem index_lt (h : ¬ c.ended u) : c.index < u.length := by
  unfold Outward.ended at h
  push Not at h
  exact h.2

theorem ready_same {w : Word} (h : (turnW k w 0).ready) : w.ready := by
  have h1 := ready_iff.1 h
  refine ready_iff.2 ⟨?_, fun s => ?_⟩
  · refine ordered_iff.2 ?_
    have h2 := ordered_iff.1 h1.1
    have h3 : ∀ s : Side, ∃ p, (turnW k w 0).atSide s = p :: w.atSide s := by
      intro s
      cases s
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
    intro s j hj
    obtain ⟨p, hp⟩ := h3 s
    have h4 := h2 s (j + 1) (by rw [hp, List.length_cons]; omega)
    rw [hp] at h4
    exact ⟨h4.1, fun i hi => h4.2 (i + 1) (by omega)⟩
  · have h2 := h1.2 s
    rw [N14_1.cum_list'] at h2 ⊢
    cases s <;> simpa [turnW, Word.atSide, Side.select] using h2

/-- An instruction which was used. -/
theorem pot_used {c' : Outward} (he : ¬ c.ended u) (hidx : c'.index = c.index + 1)
    (hs : ahead b c'.state.chart c'.state.past ⊆ ahead b c.state.chart c.state.past) :
    pot k b u c' < pot k b u c := by
  have h1 := index_lt he
  have h2 := ncard_le_ncard hs (ahead_finite _ _ _)
  unfold pot
  rw [ite_eq_right he, hidx]
  split_ifs <;> omega

theorem pot_flow (hk : flowing k) (h : St k b u c)
    (he : ¬ c.ended u) (hi : i ∈ u) (hidx : u[c.index]? = some i) (hr : c.state.runs k i.θ)
    (hg : Good k (c.state.turn k i.θ) (c.state.strand k i.θ)) (he' : ¬ (c.flow k i).ended u) :
    pot k b u (c.flow k i) < pot k b u c := by
  have hd : c.state.done = false := hr.1
  obtain ⟨hfit, -⟩ := h.live hd
  have ho : (c.state.turn k i.θ).ordered := turnW_ordered hfit.ord _
  rcases lt_or_eq_of_le (le_top : ftime c k i ≤ ⊤) with ht | ht
  · have hle : ftime c k i ≤ (c.state.strand k i.θ).life := min_le_right _ _
    have ht' : ((ftime c k i).toNNReal : ℝ≥0∞) ≤ (c.state.strand k i.θ).life := by
      rwa [ENNReal.coe_toNNReal ht.ne]
    have hp := hg.ok.reg.pieceAll hk ho hg.ok.pos ht'
    have hexp : ∀ s : Side, ∀ x ∈ s.ray, realPt x ∈ ((c.state.strand k i.θ).segment
        (ftime c k i).toNNReal).trace → c.state.chart (realPt x) ∉ c.state.past.trace := by
      intro s x hx hm
      obtain ⟨r, hr, he⟩ := segment_pt hg.ok.reg _ hm
      exact hfit.exp_strand hk.1 hi hg.ok ((ENNReal.coe_le_coe.2 hr).trans ht') hx
        (OnePoint.coe_injective he).symm
    have hsub := ahead_sub (b := b) hfit.geo hp.geo hexp
    have e := flow_fin ht
    by_cases hused : i.test c.log (c.state.strand k i.θ) ≤ (c.state.strand k i.θ).life
    · rw [e]
      exact pot_used he (ite_eq_left hused) hsub
    · have h2 := ncard_le_ncard hsub (ahead_finite _ _ _)
      have hlife : ftime c k i = (c.state.strand k i.θ).life := min_eq_right (not_le.1 hused).le
      have hact : active k u c := ⟨i, hidx, hr⟩
      have hna : ¬ active k u (c.flow k i) := by
        rintro ⟨j, hj, hj'⟩
        rw [e] at hj hj'
        simp only [ite_eq_right hused] at hj
        rw [hidx] at hj
        have hj2 : i = j := Option.some_injective _ hj
        subst hj2
        have h3 := hj'.2
        rw [turn_eq, sub_self] at h3
        refine hg.thr (hlife ▸ ht) ?_
        rw [← hlife]
        exact ready_same h3
      have hx : (c.flow k i).index = c.index := by
        rw [e]
        exact ite_eq_right hused
      have h2' : (ahead b (c.flow k i).state.chart (c.flow k i).state.past).ncard ≤
          (ahead b c.state.chart c.state.past).ncard := by
        rw [e]
        exact h2
      unfold pot
      rw [ite_eq_right he, ite_eq_right he', ite_eq_left hact, ite_eq_right hna, hx]
      omega
  · exfalso
    rw [flow_top ht] at he'
    exact he' (Or.inl rfl)

theorem wend_site (h : wtime c k i < ⊤)
    (hn : ¬ i.walk c.log (wside c k i) ≤ Outward.lengthToVertex (c.state.turn k i.θ) (wside c k i)) :
    wend c k i ∈ (c.state.turn k i.θ).sites (wside c k i) ∧ wend c k i ∈ (wside c k i).ray := by
  set s := wside c k i
  set v := c.state.turn k i.θ
  have h1 : wtime c k i = Outward.lengthToVertex v s := min_eq_right (not_le.1 hn).le
  have hfin : (v.sites s ∩ s.ray).Finite := by
    refine Finite.subset (((v.atSide s).map Prod.fst).toFinset.finite_toSet) ?_
    rintro x ⟨⟨r, hr⟩, -⟩
    simp only [List.coe_toFinset, List.mem_map, mem_ofPred_eq]
    exact ⟨_, hr, rfl⟩
  have hne : (v.sites s ∩ s.ray).Nonempty := by
    by_contra h2
    rw [not_nonempty_iff_eq_empty] at h2
    unfold Outward.lengthToVertex at h1
    rw [h2, image_empty, sInf_empty] at h1
    exact h.ne h1
  obtain ⟨x, hx, hx'⟩ := (hne.image (ENNReal.ofReal ∘ abs)).csInf_mem (hfin.image _)
  have h3 : wtime c k i = ENNReal.ofReal |x| := h1.trans hx'.symm
  have h4 : wend c k i = x := by
    unfold wend
    rw [h3, ENNReal.toReal_ofReal (abs_nonneg _), abs_ray hx.2, ← mul_assoc, N7_3Fin.sign_sq, one_mul]
  rw [h4]
  exact hx

theorem pot_walk (hk : flowing k) (hu : ∀ i ∈ u, ∀ j ∈ u, |i.θ - j.θ| ≤ π) (h : St k b u c)
    (he : ¬ c.ended u) (hi : i ∈ u) (hr : ¬ c.state.runs k i.θ) (hd : c.state.done = false)
    (he' : ¬ (c.goAlong k i).ended u) : pot k b u (c.goAlong k i) < pot k b u c := by
  obtain ⟨hfit, -⟩ := h.live hd
  have ho : (c.state.turn k i.θ).ordered := turnW_ordered hfit.ord _
  have hn : ¬ (c.state.turn k i.θ).ready := fun h => hr ⟨hd, h⟩
  have hcum := wside_dead ho hn
  rcases lt_or_eq_of_le (le_top : wtime c k i ≤ ⊤) with ht | ht
  · have hp := piece_walk hk ho wend_nonneg hcum fun x hx hx' => wend_free hx hx'
    have hexp : ∀ s : Side, ∀ x ∈ s.ray, realPt x ∈ (linePiece 0 (wend c k i)).trace →
        c.state.chart (realPt x) ∉ c.state.past.trace := by
      intro s' x hx hm
      rw [mem_linePiece wend_nonneg] at hm
      have hs : x ∈ (wside c k i).ray := lt_of_le_of_ne hm.1 fun h0 =>
        ray_ne hx ((mul_eq_zero.1 h0.symm).resolve_left (N7_3Fin.sign_ne _))
      exact hfit.exp_walk hk.1 hi hcum hs fun z hz hz' => hm.2.trans (wend_free hz hz')
    have hsub := ahead_sub (b := b) hfit.geo hp.geo hexp
    have htr := (walk_fit hk hu hfit hi hcum wend_nonneg fun x hx hx' => wend_free hx hx').2
    rw [walk_fin ht] at he' ⊢
    by_cases hused : i.walk c.log (wside c k i) ≤
        Outward.lengthToVertex (c.state.turn k i.θ) (wside c k i)
    · exact pot_used he (ite_eq_left hused) hsub
    · obtain ⟨h1, h2⟩ := wend_site ht hused
      have hself : realPt (wend c k i) ∈ (linePiece 0 (wend c k i)).trace :=
        (mem_linePiece wend_nonneg _).2 ⟨wend_nonneg, le_rfl⟩
      have hvis := hexp _ _ h2 hself
      obtain ⟨y, -, hy⟩ := (hfit.geo.bd _ _ h2).resolve_left hvis
      have hm : wend c k i ∈ c.state.w.marks := by
        have h3 : wend c k i ∈ (turnW k c.state.w (i.θ - c.state.last)).marks :=
          (N7_1H.mem_marks _ _).2 (by
            obtain ⟨r, hr⟩ := h1
            right
            cases hs : wside c k i <;> rw [hs] at hr
            · exact Or.inl ⟨_, hr, rfl⟩
            · exact Or.inr ⟨_, hr, rfl⟩)
        rwa [turnW_marks] at h3
      have hy1 : y ∈ ahead b c.state.chart c.state.past :=
        ⟨hfit.mrk _ _ h2 hm y hy (hy ▸ hvis), _, _, h2, hy, hy ▸ hvis⟩
      have hlt := ncard_lt_ncard (ssubset_of_subset_of_ne hsub fun h' => by
        have h4 := h' ▸ hy1
        obtain ⟨-, s, x, -, -, h5⟩ := h4
        refine h5 ?_
        have h6 : realPt y ∈ c.state.past.trace ∪ c.state.chart '' (linePiece 0 (wend c k i)).trace :=
          Or.inr ⟨_, hself, hy⟩
        rw [← htr] at h6
        exact h6) (ahead_finite _ _ _)
      unfold pot
      rw [ite_eq_right he, ite_eq_right he']
      simp only [ite_eq_right hused]
      split_ifs <;> omega
  · exfalso
    rw [walk_top ht] at he'
    exact he' (Or.inl rfl)

/-- The strands of the active steps are good. -/
def Launch (k : ℝ) (u : BoundaryPlan) (c : Outward) : Prop :=
  ∀ i, u[c.index]? = some i → c.state.runs k i.θ → Good k (c.state.turn k i.θ) (c.state.strand k i.θ)

theorem pot_step (hk : flowing k) (hu : ∀ i ∈ u, ∀ j ∈ u, |i.θ - j.θ| ≤ π) (h : St k b u c)
    (hg : Launch k u c) (he : ¬ c.ended u) : pot k b u (c.step k u) < pot k b u c := by
  by_cases he' : (c.step k u).ended u
  · have h1 := index_lt he
    unfold pot
    rw [ite_eq_left he', ite_eq_right he]
    omega
  · obtain ⟨hd, i, hi, hidx⟩ := exists_turn he
    by_cases hr : c.state.runs k i.θ
    · rw [step_flow he hidx hr] at he' ⊢
      exact pot_flow hk h he hi hidx hr (hg i hidx hr) he'
    · rw [step_walk he hidx hr] at he' ⊢
      exact pot_walk hk hu h he hi hr hd he'

/-! ### The bounded number of steps -/

/-- Good states and launches along the walk of a field. -/
structure Path (k : ℝ) (b : Steps) (u : BoundaryPlan) (h : HField) : Prop where
  st : ∀ n, St k b u (Outward.atStage k b u h n)
  launch : ∀ n, Launch k u (Outward.atStage k b u h n)

def bound (b : Steps) (u : BoundaryPlan) : ℕ := 2 * (u.length + b.changes.card) + 1

variable {h : HField}

theorem atStage_succ (n : ℕ) :
    Outward.atStage k b u h (n + 1) = (Outward.atStage k b u h n).step k u :=
  Function.iterate_succ_apply' _ _ _

theorem atStage_ended {m n : ℕ} (hmn : m ≤ n) (he : (Outward.atStage k b u h m).ended u) :
    Outward.atStage k b u h n = Outward.atStage k b u h m := by
  induction n, hmn using Nat.le_induction with
  | base => rfl
  | succ n _ ih => rw [atStage_succ, ih, step_ended he]

theorem pot_bound (hk : flowing k) (hu : ∀ i ∈ u, ∀ j ∈ u, |i.θ - j.θ| ≤ π) (hp : Path k b u h) (n : ℕ) :
    (Outward.atStage k b u h n).ended u ∨
      pot k b u (Outward.atStage k b u h n) + n ≤ bound b u := by
  induction n with
  | zero =>
    right
    have h1 : (ahead b (Outward.atStage k b u h 0).state.chart
        (Outward.atStage k b u h 0).state.past).ncard ≤ b.changes.card := by
      rw [← ncard_coe_finset]
      exact ncard_le_ncard (fun _ h => h.1) b.changes.finite_toSet
    unfold pot bound
    split_ifs <;> omega
  | succ n ih =>
    by_cases he : (Outward.atStage k b u h n).ended u
    · left
      rw [atStage_ended n.le_succ he]
      exact he
    · right
      have h1 := ih.resolve_left he
      have h2 := pot_step hk hu (hp.st n) (hp.launch n) he
      rw [atStage_succ]
      omega

theorem ended_bound (hk : flowing k) (hu : ∀ i ∈ u, ∀ j ∈ u, |i.θ - j.θ| ≤ π) (hp : Path k b u h) :
    (Outward.atStage k b u h (bound b u)).ended u := by
  rcases pot_bound hk hu hp (bound b u) with h1 | h1
  · exact h1
  · by_contra he
    have h2 : pot k b u (Outward.atStage k b u h (bound b u)) = 0 := by omega
    have h3 := index_lt he
    unfold pot at h2
    rw [ite_eq_right he] at h2
    omega

/-- **The final state is the state at a fixed number of steps.** -/
theorem result_eq (hk : flowing k) (hu : ∀ i ∈ u, ∀ j ∈ u, |i.θ - j.θ| ≤ π) (hp : Path k b u h) :
    Outward.result k b u h = Outward.atStage k b u h (bound b u) := by
  have hne : {n | (Outward.atStage k b u h n).ended u}.Nonempty := ⟨_, ended_bound hk hu hp⟩
  exact (atStage_ended (Nat.sInf_le (ended_bound hk hu hp)) (Nat.sInf_mem hne)).symm

end IGBlueprint.Lib.N42_1Fin
