import IGBlueprint.Lib.N32_1FinDen
import IGBlueprint.Lib.N32_1FinWi
import IGBlueprint.Lib.N31_1FinN4A

/-!
# Node 32.1: the points of a disc are bracketed

`uniform`: by the finite nets of both families, the dyadic points of a disc are, for every seed outside of one large disc, on
the same side as one of finitely many dyadic points. `bracketStep`: the step `BracketStep`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N32_1Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N31_6Fin
open IGBlueprint.Lib.N31_1Fin (Joined)
open IGBlueprint.Lib.N31_2Fin (Nets)

variable {k : ℝ} {e e' : ℂ → PlaneRay} {S : Set ℂ} {u v a : ℂ}

/-- The dyadic points are dense. -/
theorem dense_dy : Dense (dyadicSeeds ⊤) := fun z => by
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨p, hp⟩ := N31_1Fin.dy_dense n z
  refine ⟨N31_1Fin.dy n p, N31_1Fin.mem_seeds.2 ⟨n, N31_1Fin.dy_mem n p⟩, ?_⟩
  rw [dist_comm, dist_eq_norm]; exact hp.trans_lt hn

/-- A finite set with a strict total order has a first element. -/
theorem exists_first {r : ℂ → ℂ → Prop} (tr : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, r a b → r b c → r a c)
    (tot : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → r a b ∨ r b a) {J : Set ℂ} (hJ : J.Finite) (hJS : J ⊆ S) (hne : J.Nonempty) :
    ∃ m ∈ J, ∀ j ∈ J, j = m ∨ r m j := by
  induction J, hJ using Set.Finite.induction_on with
  | empty => exact absurd hne not_nonempty_empty
  | @insert a J _ _ ih =>
    have ha : a ∈ S := hJS (mem_insert _ _)
    have hJ' : J ⊆ S := (subset_insert _ _).trans hJS
    rcases J.eq_empty_or_nonempty with rfl | h
    · exact ⟨a, mem_insert _ _, fun j hj => Or.inl (by simpa using hj)⟩
    obtain ⟨m, hm, h1⟩ := ih hJ' h
    by_cases ham : a = m
    · subst ham
      exact ⟨a, mem_insert _ _, fun j hj => hj.elim Or.inl (h1 j)⟩
    rcases tot a ha m (hJ' hm) ham with h2 | h2
    · refine ⟨a, mem_insert _ _, fun j hj => hj.elim Or.inl fun hj => Or.inr ?_⟩
      rcases h1 j hj with rfl | h3
      · exact h2
      · exact tr a ha m (hJ' hm) j (hJ' hj) h2 h3
    · refine ⟨m, mem_insert_of_mem _ hm, fun j hj => hj.elim (fun h => Or.inr (h ▸ h2)) (h1 j)⟩

/-- Two rays are joined in some disc. -/
theorem joined_disc (W : World k e e' S) (hu : u ∈ S) (hv : v ∈ S) :
    ∃ R, Joined (pth e u) (pth e v) (closedBall 0 R) := by
  obtain ⟨s, t, h⟩ := W.mL u hu v hv
  obtain ⟨R, hR⟩ := ((N31_2Fin.bounded_past (W.ridge hu) s).union
    (N31_2Fin.bounded_past (W.ridge hv) t)).subset_closedBall 0
  exact ⟨R, s, t, h, fun r hr => hR (Or.inl ⟨r, hr, rfl⟩), fun r hr => hR (Or.inr ⟨r, hr, rfl⟩)⟩

/-- One disc for a finite set. -/
theorem joined_finite (W : World k e e' S) {J : Set ℂ} (hJ : J.Finite) (hJS : J ⊆ S) :
    ∃ R, ∀ u ∈ J, ∀ v ∈ J, Joined (pth e u) (pth e v) (closedBall 0 R) := by
  have h1 : ∀ p : ℂ × ℂ, ∃ R, p ∈ J ×ˢ J → Joined (pth e p.1) (pth e p.2) (closedBall 0 R) := fun p => by
    by_cases hp : p ∈ J ×ˢ J
    · obtain ⟨R, hR⟩ := joined_disc W (hJS hp.1) (hJS hp.2)
      exact ⟨R, fun _ => hR⟩
    · exact ⟨0, fun h => absurd h hp⟩
  choose ρ hρ using h1
  obtain ⟨R, hR⟩ := ((hJ.prod hJ).image ρ).bddAbove
  exact ⟨R, fun u hu v hv => (hρ (u, v) ⟨hu, hv⟩).widen
    (closedBall_subset_closedBall (hR ⟨(u, v), ⟨hu, hv⟩, rfl⟩))⟩

/-- **Finitely many dyadic points decide the side for the far seeds.** -/
theorem uniform (W : World k e e' S) (hD : dyadicSeeds ⊤ ⊆ S) (nL : Nets (pth e)) (nR : Nets (pth e')) (o : ℂ) {t : ℝ}
    (ht : 0 < t) : ∃ J : Set ℂ, J.Finite ∧ J ⊆ S ∧ ∃ R, ball o t ⊆ closedBall 0 R ∧ J ⊆ closedBall 0 R ∧
      ∀ l ∈ dyadicSeeds ⊤, l ∈ ball o t → ∃ j ∈ J, ∀ a ∈ S, R < ‖a‖ → (Lt e l a ↔ Lt e j a) := by
  obtain ⟨J, hJ, hJs, h1⟩ := nL o t ht
  obtain ⟨J', hJ', hJs', h2⟩ := nR o (2 * t) (by linarith)
  obtain ⟨R₀, h3⟩ := joined_finite W.sw hJ' fun x hx => hD (hJs' hx).1
  set R := max R₀ (‖o‖ + 2 * (2 * t)) with hR
  have hb : ∀ s ≤ 2 * (2 * t), ball o s ⊆ closedBall 0 R := fun s hs p hp => by
    rw [mem_ball, dist_eq_norm] at hp
    rw [mem_closedBall, dist_zero_right]
    have h4 : ‖p‖ ≤ ‖p - o‖ + ‖o‖ := by simpa using norm_add_le (p - o) o
    linarith [le_max_right R₀ (‖o‖ + 2 * (2 * t))]
  refine ⟨J, hJ, fun x hx => hD (hJs hx).1, R, hb _ (by linarith), (hJs.trans inter_subset_right).trans
    (hb _ (by linarith)), fun l hl hlo => ?_⟩
  obtain ⟨j, hj, h4⟩ := h1 l ⟨hl, hlo⟩
  have hjo := hJs hj
  obtain ⟨n, hn, h5⟩ := h2 l ⟨hl, ball_subset_ball (by linarith) hlo⟩
  obtain ⟨n', hn', h6⟩ := h2 j hjo
  have h7 : Joined (pth e' j) (pth e' l) (closedBall 0 R) :=
    ((h6.trans (h3 n' hn' n hn)).trans h5.symm).widen (union_subset (union_subset (hb _ le_rfl)
      (closedBall_subset_closedBall (le_max_left _ _))) (hb _ le_rfl))
  refine ⟨j, hj, fun a ha hRa => same_far W (hD hl) (hD hjo.1) (h4.widen (hb _ (by linarith))) h7 ha hRa ?_ ?_⟩
  · rintro rfl
    have := hb t (by linarith) hlo
    rw [mem_closedBall, dist_zero_right] at this; linarith
  · rintro rfl
    have := hb _ (by linarith) hjo.2
    rw [mem_closedBall, dist_zero_right] at this; linarith

/-- **Step `BracketStep`.** -/
theorem bracketStep : BracketStep := by
  intro k e e' S W hD nL nR A hAS hA o t ht
  have tr := transStep k e e' S W
  have anti := antiStep k e e' S W
  have tot : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Lt e a b ∨ Lt e b a := fun a ha b hb hab => by
    by_cases h : Lt e b a
    · exact Or.inr h
    · exact Or.inl ((anti a ha b hb hab).2 h)
  obtain ⟨J, hJ, hJS, R, hbR, hJR, hu⟩ := uniform W hD nL nR o ht
  obtain ⟨l₀, hl₀, hl₀o⟩ := dense_dy.inter_open_nonempty _ (isOpen_ball (x := o) (ε := t)) ⟨o, mem_ball_self ht⟩
  have hJne : J.Nonempty := by obtain ⟨j, hj, -⟩ := hu l₀ hl₀o hl₀; exact ⟨j, hj⟩
  have off : ∀ l ∈ ball o t, ∀ a, R < ‖a‖ → l ≠ a := by
    rintro l hl a ha rfl
    have := hbR hl
    rw [mem_closedBall, dist_zero_right] at this; linarith
  -- the lower point
  obtain ⟨m, hm, hmJ⟩ := exists_first tr tot hJ hJS hJne
  obtain ⟨a, haA, -, -, hRa, -, ham, -⟩ := farStep k e e' S W A hAS hA m (hJS hm) R
  have haS := hAS haA
  have h1 : ∀ l ∈ dyadicSeeds ⊤, l ∈ ball o t → Lt e a l := fun l hl hlo => by
    obtain ⟨j, hj, h2⟩ := hu l hl hlo
    have h3 : Lt e a j := (hmJ j hj).elim (fun h => h ▸ ham) fun h => tr a haS m (hJS hm) j (hJS hj) ham h
    have hla := off l hlo a hRa
    refine (anti a haS l (hD hl) hla.symm).2 fun h4 => ?_
    exact (anti a haS j (hJS hj) h3.1).1 h3 ((h2 a haS hRa).1 h4)
  have h1' : ∀ l ∈ S, l ∈ ball o t → Lt e a l := fun l hl hlo => by
    have hla := off l hlo a hRa
    refine (anti a haS l hl hla.symm).2 fun h4 => ?_
    obtain ⟨d, hd⟩ := W.alt a haS
    obtain ⟨l', hl', h5, h6⟩ := dense_meet dense_dy (isOpen_ball (x := o) (ε := t)) (open_lf W haS d) hlo
      (subset_closure (lf_of_lt W hl haS hd h4))
    have h7 := h1 l' hl' h5
    exact (anti a haS l' (hD hl') h7.1).1 h7 (lt_of_lf W (hD hl') haS hd h6)
  -- the upper point
  obtain ⟨m', hm', hmJ'⟩ := exists_first (r := fun a b => Lt e b a) (fun a ha b hb c hc h h' => tr c hc b hb a ha h' h)
    (fun a ha b hb hab => (tot a ha b hb hab).symm) hJ hJS hJne
  obtain ⟨-, -, w, hwA, -, hRw, -, hmw⟩ := farStep k e e' S W A hAS hA m' (hJS hm') R
  have hwS := hAS hwA
  have h2 : ∀ l ∈ dyadicSeeds ⊤, l ∈ ball o t → Lt e l w := fun l hl hlo => by
    obtain ⟨j, hj, h2⟩ := hu l hl hlo
    exact (h2 w hwS hRw).2 ((hmJ' j hj).elim (fun h => h ▸ hmw) fun h => tr j (hJS hj) m' (hJS hm') w hwS h hmw)
  have h2' : ∀ l ∈ S, l ∈ ball o t → Lt e l w := fun l hl hlo => by
    have hla := off l hlo w hRw
    refine (anti l hl w hwS hla).2 fun h4 => ?_
    obtain ⟨d, hd⟩ := W.alt w hwS
    obtain ⟨l', hl', h5, h6⟩ := dense_meet dense_dy (isOpen_ball (x := o) (ε := t)) (open_rt W hwS d) hlo
      (subset_closure (rt_of_lt W hl hwS hd h4))
    have h7 := h2 l' hl' h5
    exact (anti l' (hD hl') w hwS h7.1).1 h7 (lt_of_rt W (hD hl') hwS hd h6)
  exact ⟨a, haA, w, hwA, tr a haS l₀ (hD hl₀o) w hwS (h1' l₀ (hD hl₀o) hl₀) (h2' l₀ (hD hl₀o) hl₀),
    fun l hl hlo => ⟨h1' l hl hlo, h2' l hl hlo⟩⟩

end IGBlueprint.Lib.N32_1Fin
