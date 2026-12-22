import IGBlueprint.Lib.N31_2FinDefs

/-!
# Node 31.2, step 4: finitely many passages

`finishStep : FinishStep`. Every passage of the path `y` through the small disc ends, at its exit from the large disc, with
an arc of one of finitely many paths `L₀ j`. Two passages with the same `j` have a common last arc, and then the path
retraces its past.

`Sub x q z e`: arbitrarily short last arcs of `z` before the time `e` contain last arcs of `x` before the time `q`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N31_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_4Fin

/-- Every last arc of `z` before `e` contains a last arc of `x` before `q`. -/
def Sub (x : ℝ → ℂ) (q : ℝ) (z : ℝ → ℂ) (e : ℝ) : Prop :=
  ∀ v < e, ∃ p < q, x '' Icc p q ⊆ z '' Icc v e

variable {x y z : ℝ → ℂ} {p q e s t : ℝ} {B : Set ℂ}

theorem Sub.trans (h : Sub x p y q) (h' : Sub y q z e) : Sub x p z e := fun v hv => by
  obtain ⟨u, hu, h1⟩ := h' v hv
  obtain ⟨r, hr, h2⟩ := h u hu
  exact ⟨r, hr, h2.trans h1⟩

theorem Sub.of_eq (h : ∀ r ≤ q, x r = y r) : Sub x q y q := fun v hv =>
  ⟨v, hv, by rintro _ ⟨r, hr, rfl⟩; exact ⟨r, hr, (h r hr.2).symm⟩⟩

/-- The first exit of a path from a set. -/
def Exit (x : ℝ → ℂ) (B : Set ℂ) (e : ℝ) : Prop := (∀ r < e, x r ∈ B) ∧ x e ∉ B

theorem Exit.unique (h : Exit x B e) (h' : Exit x B q) : e = q :=
  le_antisymm (not_lt.1 fun hl => h'.2 (h.1 q hl)) (not_lt.1 fun hl => h.2 (h'.1 e hl))

theorem Exit.lt (h : Exit x B e) (h' : ∀ r ≤ t, x r ∈ B) : t < e := not_le.1 fun hl => h.2 (h' e hl)

theorem sub_of_iso (φ : Ici s ≃o Ici t) (hφ : ∀ r : Ici s, y (φ r) = x r) (q : Ici s) (hq : s < q) :
    Sub x q y (φ q) := by
  intro v hv
  have ht : t < φ q := by
    have h1 : φ ⟨s, self_mem_Ici⟩ < φ q := φ.lt_iff_lt.2 hq
    have h2 : ((φ ⟨s, self_mem_Ici⟩ : Ici t) : ℝ) < φ q := h1
    rwa [iso_base] at h2
  let u : Ici t := ⟨max v t, mem_Ici.2 (le_max_right v t)⟩
  have hu : u < φ q := show max v t < φ q from max_lt hv ht
  have hp : φ.symm u < q := by rw [← φ.lt_iff_lt, φ.apply_symm_apply]; exact hu
  refine ⟨φ.symm u, hp, ?_⟩
  rintro _ ⟨r, hr, rfl⟩
  have hrs : s ≤ r := (mem_Ici.1 (φ.symm u).2).trans hr.1
  have h1 : u ≤ φ ⟨r, hrs⟩ := by
    rw [← φ.symm_apply_le]; exact hr.1
  have h2 : φ ⟨r, hrs⟩ ≤ φ q := φ.monotone hr.2
  exact ⟨φ ⟨r, hrs⟩, ⟨(le_max_left v t).trans h1, h2⟩, hφ ⟨r, hrs⟩⟩

/-- A common tail carries the first exit of `y` to the first exit of `x` after `s`, with the last arcs. -/
theorem exit_of_mat (h : Mat x y s t) (he : Exit y B e) (hte : t < e) :
    ∃ q, s < q ∧ (∀ r, s ≤ r → r < q → x r ∈ B) ∧ x q ∉ B ∧ Sub x q y e ∧ Sub y e x q := by
  obtain ⟨φ, hφ⟩ := h
  let e' : Ici t := ⟨e, hte.le⟩
  have h1 : φ (φ.symm e') = e' := φ.apply_symm_apply _
  have hsq : s < φ.symm e' := by
    have h2 : φ.symm ⟨t, self_mem_Ici⟩ < φ.symm e' := φ.symm.lt_iff_lt.2 hte
    have h3 : ((φ.symm ⟨t, self_mem_Ici⟩ : Ici s) : ℝ) < φ.symm e' := h2
    rwa [iso_base] at h3
  refine ⟨φ.symm e', hsq, fun r hr hrq => ?_, ?_, ?_, ?_⟩
  · rw [← hφ ⟨r, hr⟩]
    refine he.1 _ ?_
    have h2 : φ ⟨r, hr⟩ < φ (φ.symm e') := φ.lt_iff_lt.2 hrq
    rw [h1] at h2
    exact h2
  · rw [← hφ, h1]; exact he.2
  · have := sub_of_iso φ hφ (φ.symm e') hsq
    rwa [h1] at this
  · exact sub_of_iso φ.symm (fun r => by rw [← hφ, φ.apply_symm_apply]) e' hte

/-- The two first exits of joined paths have the same last arcs. -/
theorem exit_of_joined {S : Set ℂ} (h : N31_1Fin.Joined x y S) (hS : S ⊆ B) (hx : Exit x B q) (hy : Exit y B e) :
    Sub x q y e ∧ Sub y e x q := by
  obtain ⟨s, t, hm, h1, h2⟩ := h
  obtain ⟨q', -, h4, h5, h6⟩ := exit_of_mat hm hy (hy.lt fun r hr => hS (h2 r hr))
  have : Exit x B q' := ⟨fun r hr => (le_total r s).elim (fun h => hS (h1 r h)) fun h => h4 r h hr, h5⟩
  rwa [hx.unique this]

theorem SameTill.exit {o : ℂ} {R : ℝ} (h : SameTill x y o R) :
    ∃ e, Exit x (ball o R) e ∧ Exit y (ball o R) e ∧ ∀ r ≤ e, x r = y r := by
  obtain ⟨e, h1, h2, h3⟩ := h
  have h4 : x e ∉ ball o R := fun h => (mem_ball.1 h).ne h1
  exact ⟨e, ⟨h2, h4⟩, ⟨fun r hr => h3 r hr.le ▸ h2 r hr, h3 e le_rfl ▸ h4⟩, h3⟩

/-- **One passage.** After a time `a` in the small disc the path `L 0` leaves the large disc with a last arc of `L₀ j`. -/
theorem passage {L L₀ : ℂ → ℝ → ℂ} {o : ℂ} {s a b : ℝ} {J : Set ℂ} (hs : 0 < s) (hL : Fit L)
    (hJ : ∀ w ∈ dy ∩ ball o s, ∃ j ∈ J, N31_1Fin.Joined (L₀ w) (L₀ j) (ball o (2 * s))) {E : ℂ → ℝ}
    (hE : ∀ j ∈ J, Exit (L₀ j) (ball o (4 * s)) (E j))
    (hsame : ∀ w ∈ dy ∩ ball o (2 * s), SameTill (L w) (L₀ w) o (4 * s)) (hab : a < b) (ha : L 0 a ∈ ball o s)
    (hb : L 0 b ∉ ball o (4 * s)) :
    ∃ j ∈ J, ∃ q, a < q ∧ q ≤ b ∧ Sub (L 0) q (L₀ j) (E j) ∧ Sub (L₀ j) (E j) (L 0) q := by
  have hd : dist (L 0 a) o < s := ha
  obtain ⟨w, hw, c, hc, t, hm, ht⟩ := hL.recruits a b hab ((s - dist (L 0 a) o) / 2) (by linarith)
  have hball : closedBall (L 0 a) ((s - dist (L 0 a) o) / 2) ⊆ ball o s :=
    closedBall_subset_ball' (by linarith)
  have hwb : w ∈ ball o s := hball <| isClosed_closedBall.mem_of_tendsto (hL.ridge w hw).bot <|
    (eventually_le_atBot t).mono fun r hr => ball_subset_closedBall (ht r hr)
  obtain ⟨e, he, he₀, heq⟩ := (hsame w ⟨hw, ball_subset_ball (by linarith) hwb⟩).exit
  obtain ⟨q, hcq, hq1, -, hq3, hq4⟩ := exit_of_mat hm he
    (he.lt fun r hr => ball_subset_ball (by linarith) (hball (ball_subset_closedBall (ht r hr))))
  obtain ⟨j, hj, hjoin⟩ := hJ w ⟨hw, hwb⟩
  obtain ⟨h1, h2⟩ := exit_of_joined hjoin (ball_subset_ball (by linarith)) he₀ (hE j hj)
  exact ⟨j, hj, q, hc.1.trans hcq, not_lt.1 fun hl => hb (hq1 b hc.2.le hl),
    (hq3.trans (Sub.of_eq heq)).trans h1, (h2.trans (Sub.of_eq fun r hr => (heq r hr).symm)).trans hq4⟩

/-- **Step 4 of node 31.2.** -/
theorem finishStep : FinishStep := by
  intro y T o s L₀ hs hT hL₀ hL hout
  by_contra hcon
  push Not at hcon
  obtain ⟨J, hJf, hJs, hJ⟩ := hL₀.nets o s hs
  -- the exits of the finitely many paths
  have hE : ∀ j, ∃ e, j ∈ J → Exit (L₀ j) (ball o (4 * s)) e := fun j => by
    by_cases hj : j ∈ J
    · obtain ⟨L, -, -, h⟩ := hL 0
      obtain ⟨e, -, h2, -⟩ := (h j (hJs hj)).exit
      exact ⟨e, fun _ => h2⟩
    · exact ⟨0, fun h => absurd h hj⟩
  choose E hE using hE
  -- a passage after every level
  let P : ℕ → ℂ → Prop := fun i j =>
    ∃ q n, T i < q ∧ q ≤ T n ∧ Sub y q (L₀ j) (E j) ∧ Sub (L₀ j) (E j) y q
  have hP : ∀ i, ∃ j ∈ J, P i j := fun i => by
    obtain ⟨t, ⟨n, hn⟩, hit, hmem⟩ := hcon i
    obtain ⟨m, hm, hnm⟩ := (hout.and (eventually_ge_atTop n)).exists
    obtain ⟨L, hF, heq, hsame⟩ := hL m
    have htm : t < T m := (hn.trans (hT hnm)).lt_of_ne fun h =>
      hm (h ▸ ball_subset_ball (by linarith) hmem)
    obtain ⟨j, hj, q, h1, h2, h3, h4⟩ := passage hs hF hJ hE hsame htm (heq t htm.le ▸ hmem)
      (heq (T m) le_rfl ▸ hm)
    have h5 : ∀ r ≤ q, y r = L 0 r := fun r hr => heq r (hr.trans h2)
    exact ⟨j, hj, q, m, hit.trans h1, h2, (Sub.of_eq h5).trans h3, h4.trans (Sub.of_eq fun r hr => (h5 r hr).symm)⟩
  -- one path serves after every level
  obtain ⟨j, -, hj⟩ : ∃ j ∈ J, ∀ i, P i j := by
    by_contra hno
    push Not at hno
    choose! N hN using hno
    obtain ⟨M, hM⟩ := (hJf.image N).bddAbove
    obtain ⟨j, hj, q, n, h1, h2⟩ := hP M
    exact hN j hj ⟨q, n, (hT (hM (mem_image_of_mem N hj))).trans_lt h1, h2⟩
  obtain ⟨q, n, -, hqn, -, h1⟩ := hj 0
  obtain ⟨q', n', hnq, hqn', h2, -⟩ := hj n
  obtain ⟨p, hp, hsub⟩ := (h2.trans h1) (q - 1) (by linarith)
  obtain ⟨L, hF, heq, -⟩ := hL n'
  have hpq : max p q < q' := max_lt hp (hqn.trans_lt hnq)
  refine hF.fwd (max p q) q' hpq ?_
  rintro _ ⟨r, hr, rfl⟩
  obtain ⟨u, hu, hur⟩ := hsub ⟨r, ⟨(le_max_left _ _).trans hr.1, hr.2⟩, rfl⟩
  have hu' : u ≤ max p q := hu.2.trans (le_max_right _ _)
  exact ⟨u, hu', by rw [← heq u ((hu'.trans hpq.le).trans hqn'), ← heq r (hr.2.trans hqn')]; exact hur⟩

end IGBlueprint.Lib.N31_2Fin

