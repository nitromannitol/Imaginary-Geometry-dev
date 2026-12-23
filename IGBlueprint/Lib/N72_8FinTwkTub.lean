import IGBlueprint.Lib.N72_8FinTwkWrd
import IGBlueprint.Lib.N72_8FinTtl

/-!
# Node 72.8, `WalkStep`: the word of a tube

`exists_data`: for a tube in the set `N` of a stage there are step data, from a countable list, with the heights of the word of the stage in the tube. They change only at the root and at points
which the tube does not send to the line in its order: at the points of the wall, and at rational points in the gaps of `J`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N72_8Fin.Twk

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N65_1Fin (lam_pos)
open IGBlueprint.Lib.N62_4 (openingWord)
open IGBlueprint.Lib.N72_8Fin.Tsn (Stem Matched)

variable {τ : Tsn.Tube} {v : Word}

theorem real_eq (hτ : τ.Good) {x : ℝ} (hx : x ∈ τ.J) : (((τ.ψ x).re : ℝ) : ℂ) = τ.ψ x := Complex.ext (by simp) (by simp [(hτ.real x hx).1])

theorem psi_cont (hτ : τ.Good) : Continuous fun x : ℝ => τ.ψ x :=
  continuousOn_univ.1 ((Ttl.tube_cont hτ).1.comp Complex.continuous_ofReal.continuousOn fun x _ => by simp)

theorem psi_neg (hτ : τ.Good) {x : ℝ} (hx : x ∈ τ.J) : (x < 0 ↔ (τ.ψ x).re < 0) ∧ (0 < x ↔ 0 < (τ.ψ x).re) := by
  have h0 : (τ.ψ ((0 : ℝ) : ℂ)).re = 0 := by rw [Complex.ofReal_zero, hτ.zero]; rfl
  have h1 := hτ.mono.lt_iff_lt hx hτ.mem
  have h2 := hτ.mono.lt_iff_lt hτ.mem hx
  simp only [h0] at h1 h2
  exact ⟨h1.symm, h2.symm⟩

/-- **A gap of `J` at a mark has a rational point.** -/
theorem exists_gap (hτ : τ.Good) {m : ℝ} (hm : ∀ x : ℝ, τ.ψ x ≠ (m : ℂ)) :
    ∃ D : Finset ℝ, ↑D ⊆ range ((↑) : ℚ → ℝ) ∩ τ.Jᶜ ∧ ∀ x ∈ τ.J, ∀ y ∈ τ.J, (τ.ψ x).re < m → m < (τ.ψ y).re → ∃ p ∈ D, x < p ∧ p < y := by
  set A : Set ℝ := {x | x ∈ τ.J ∧ (τ.ψ x).re < m} with hA
  set B : Set ℝ := {x | x ∈ τ.J ∧ m < (τ.ψ x).re} with hB
  by_cases hne : A.Nonempty ∧ B.Nonempty
  swap
  · exact ⟨∅, by simp, fun x hx y hy h1 h2 => absurd (⟨⟨x, hx, h1⟩, ⟨y, hy, h2⟩⟩ : A.Nonempty ∧ B.Nonempty) hne⟩
  obtain ⟨⟨x₀, hx₀⟩, ⟨y₀, hy₀⟩⟩ := hne
  have hlt : ∀ x ∈ A, ∀ y ∈ B, x < y := fun x hx y hy => (hτ.mono.lt_iff_lt hx.1 hy.1).1 (hx.2.trans hy.2)
  have hbA : BddAbove A := ⟨y₀, fun x hx => (hlt x hx _ hy₀).le⟩
  have hbB : BddBelow B := ⟨x₀, fun y hy => (hlt _ hx₀ y hy).le⟩
  set a := sSup A
  set b := sInf B
  have hle : a ≤ b := csSup_le ⟨_, hx₀⟩ fun x hx => le_csInf ⟨_, hy₀⟩ fun y hy => (hlt x hx y hy).le
  have hc := psi_cont hτ
  have ha : (τ.ψ a).im = 0 ∧ (τ.ψ a).re ≤ m := by
    have h1 : IsClosed {x : ℝ | (τ.ψ x).im = 0 ∧ (τ.ψ x).re ≤ m} :=
      (isClosed_eq (Complex.continuous_im.comp hc) continuous_const).inter (isClosed_le (Complex.continuous_re.comp hc) continuous_const)
    have h2 : A ⊆ {x : ℝ | (τ.ψ x).im = 0 ∧ (τ.ψ x).re ≤ m} := fun x hx => ⟨(hτ.real x hx.1).1, hx.2.le⟩
    exact closure_minimal h2 h1 (csSup_mem_closure ⟨_, hx₀⟩ hbA)
  have hb : m ≤ (τ.ψ b).re := by
    have h1 : IsClosed {x : ℝ | m ≤ (τ.ψ x).re} := isClosed_le continuous_const (Complex.continuous_re.comp hc)
    exact closure_minimal (fun x (hx : x ∈ B) => hx.2.le) h1 (csInf_mem_closure ⟨_, hy₀⟩ hbB)
  have hab : a < b := lt_of_le_of_ne hle fun h => hm a (Complex.ext (le_antisymm ha.2 (h ▸ hb)) (by rw [ha.1, Complex.ofReal_im]))
  obtain ⟨p, h1, h2⟩ := exists_rat_btwn hab
  refine ⟨{(p : ℝ)}, fun q hq => ?_, fun x hx y hy h3 h4 => ⟨p, Finset.mem_singleton_self _, (le_csSup hbA ⟨hx, h3⟩).trans_lt h1, h2.trans_le (csInf_le hbB ⟨hy, h4⟩)⟩⟩
  rw [Finset.coe_singleton, mem_singleton_iff] at hq
  rw [hq]
  refine ⟨⟨p, rfl⟩, fun hp => ?_⟩
  rcases lt_trichotomy (τ.ψ (p : ℝ)).re m with h | h | h
  · exact absurd (le_csSup hbA ⟨hp, h⟩) (not_le.2 h1)
  · exact hm p (by rw [← real_eq hτ hp, h])
  · exact absurd (csInf_le hbB ⟨hp, h⟩) (not_le.2 h2)

/-- The heights of a word are the same if no mark is between. -/
theorem heights_same {k u w : ℝ} (h : ∀ m ∈ Icc u w, m ∉ v.marks) (huw : u ≤ w) : v.heights k u = v.heights k w := by
  have hc : @ContinuousOn ℝ ℝ _ ⊥ (v.heights k) (Icc u w) := fun x hx => by
    show Tendsto _ _ (@nhds ℝ ⊥ _)
    rw [@nhds_discrete ℝ ⊥ (discreteTopology_bot ℝ)]
    exact tendsto_pure.2 (nhdsWithin_le_nhds (N42_1Fin.heights_near k v (h x hx)))
  exact @IsPreconnected.constant ℝ _ ℝ ⊥ (discreteTopology_bot ℝ) _ isPreconnected_Icc _ hc _ _ ⟨le_rfl, huw⟩ ⟨huw, le_rfl⟩

/-- The heights next to the root. -/
theorem heights_root {k : ℝ} (hv : v.ordered) (ho : openingWord v = Word.adjacent 0 0) :
    ∀ᶠ x in 𝓝 (0 : ℝ), (x < 0 → v.heights k x = -lam k) ∧ (0 < x → v.heights k x = lam k) := by
  have h0 : ∀ s, v.cum s 0 = 0 := by
    simp only [openingWord, Word.adjacent, Word.mk.injEq, List.cons.injEq, Prod.mk.injEq, true_and, and_true] at ho
    intro s; cases s
    exacts [ho.1, ho.2]
  have hm : ∀ᶠ x in 𝓝 (0 : ℝ), x ∈ v.marks → x = 0 := by
    have h1 : (v.marks \ {0})ᶜ ∈ 𝓝 (0 : ℝ) := ((N7_1H.finite_marks v).subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
    filter_upwards [h1] with x hx hxm
    by_contra h2; exact hx ⟨hxm, h2⟩
  have hs : ∀ s : Side, ∀ᶠ x in 𝓝 (0 : ℝ), 0 < s.sign * x → v.cum s (s.sign * x) = 0 := fun s => by
    have h1 := eventually_nhdsWithin_iff.1 (N7_3Fin.cum_right_cont hv s 0)
    have h2 : Tendsto (fun x : ℝ => s.sign * x) (𝓝 0) (𝓝 0) := by
      have := (continuous_const_mul s.sign).tendsto (0 : ℝ); rwa [mul_zero] at this
    filter_upwards [h2.eventually h1] with x hx h3
    exact (hx h3).trans (h0 s)
  have key : ∀ s : Side, ∀ᶠ x in 𝓝 (0 : ℝ), 0 < s.sign * x → v.heights k x = s.sign * lam k := fun s => by
    filter_upwards [hm, hs s] with x h1 h2 h3
    have hab : |x| = s.sign * x := by
      cases s
      · simp only [Side.sign] at h3 ⊢; rw [abs_of_neg (by linarith)]; ring
      · simp only [Side.sign] at h3 ⊢; rw [abs_of_pos (by linarith)]; ring
    rw [N42_1Fin.heights_cum hv h3 fun h => by rw [h1 h, mul_zero] at h3; exact lt_irrefl _ h3, hab, h2 h3, add_zero, mul_one]
  filter_upwards [key .left, key .right] with x h1 h2
  simp only [Side.sign] at h1 h2
  exact ⟨fun h => by rw [h1 (by linarith)]; ring, fun h => by rw [h2 (by linarith)]; ring⟩

/-- **The data of a tube.** -/
theorem exists_data {k η T : ℝ} {Z : Stage} {N : Set ℂ} {Q V : Set ℝ} (hk : 0 < k) (hS : Stem k η v Z N T) (hv : v.ordered) (hτ : τ.Good)
    (hN : ∀ z : ℂ, 0 ≤ z.im → τ.ψ z ∈ N) (hQ : range ((↑) : ℚ → ℝ) ⊆ Q) (hQ' : {x : ℝ | x ∉ τ.J ∧ τ.ψ x ∉ H} ⊆ Q)
    (hV : η ∈ V ∧ -lam k ∈ V ∧ lam k ∈ V) :
    ∃ (C : Finset ℝ) (l : List ℝ), (↑C ⊆ Q ∧ ∀ e ∈ l, e ∈ V) ∧ Low k C l ∧ openingWord (wd k C l) = Word.adjacent 0 0 ∧
      (∀ x ∈ C, x = 0 ∨ x ∉ τ.J) ∧ (∀ x : ℝ, x ∉ C → x ∉ τ.J → τ.ψ x ∈ H) ∧ (∀ x ∈ τ.J, x ∉ C → (sts C l).value x = v.heights k (τ.ψ x).re) ∧
      Matched k τ (wd k C l) v := by
  classical
  have hl := lam_pos hk
  have hmem : ∀ x ∈ τ.J, (((τ.ψ x).re : ℝ) : ℂ) ∈ N := fun x hx => by rw [real_eq hτ hx]; exact hN x (by simp)
  have hne : ∀ x ∈ τ.J, x ≠ 0 → (τ.ψ x).re ≠ 0 := fun x hx h0 h => by
    rcases lt_or_gt_of_ne h0 with h1 | h1
    · exact absurd h ((psi_neg hτ hx).1.1 h1).ne
    · exact absurd h ((psi_neg hτ hx).2.1 h1).ne'
  have hmk : ∀ x ∈ τ.J, x ≠ 0 → (τ.ψ x).re ∉ v.marks := fun x hx h0 => hS.marks _ (hmem x hx) (hne x hx h0)
  -- the changes
  have hgap : ∀ m : ℝ, ∃ D : Finset ℝ, m ∈ v.marks → m ≠ 0 → ↑D ⊆ range ((↑) : ℚ → ℝ) ∩ τ.Jᶜ ∧
      ∀ x ∈ τ.J, ∀ y ∈ τ.J, (τ.ψ x).re < m → m < (τ.ψ y).re → ∃ p ∈ D, x < p ∧ p < y := fun m => by
    by_cases h : m ∈ v.marks ∧ m ≠ 0
    · obtain ⟨D, h1⟩ := exists_gap hτ (m := m) fun x e => hS.marks m (e ▸ hN x (by simp)) h.2 h.1
      exact ⟨D, fun _ _ => h1⟩
    · exact ⟨∅, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose D hD using hgap
  let M : Finset ℝ := (N7_1H.finite_marks v).toFinset.erase 0
  have hM : ∀ m, m ∈ M ↔ m ∈ v.marks ∧ m ≠ 0 := fun m => by simp [M, and_comm]
  let C : Finset ℝ := insert 0 (hτ.wall.toFinset ∪ M.biUnion D)
  have hC : ∀ x, x ∈ C ↔ x = 0 ∨ (x ∉ τ.J ∧ τ.ψ x ∉ H) ∨ ∃ m, (m ∈ v.marks ∧ m ≠ 0) ∧ x ∈ D m := fun x => by
    simp only [C, Finset.mem_insert, Finset.mem_union, Finite.mem_toFinset, mem_ofPred_eq, Finset.mem_biUnion, hM]
  have h0C : (0 : ℝ) ∈ C := (hC 0).2 (Or.inl rfl)
  have hCJ : ∀ x ∈ C, x = 0 ∨ x ∉ τ.J := fun x hx => by
    rcases (hC x).1 hx with h | h | ⟨m, h, h1⟩
    · exact Or.inl h
    · exact Or.inr h.1
    · exact Or.inr ((hD m h.1 h.2).1 h1).2
  have hJC : ∀ x ∈ τ.J, x ≠ 0 → x ∉ C := fun x hx h0 h => (hCJ x h).elim h0 fun h => h hx
  have hsame : ∀ x ∈ τ.J, ∀ y ∈ τ.J, x ∉ C → y ∉ C → Same C x y → v.heights k (τ.ψ x).re = v.heights k (τ.ψ y).re := by
    have key : ∀ x ∈ τ.J, ∀ y ∈ τ.J, x ∉ C → y ∉ C → Same C x y → x < y → v.heights k (τ.ψ x).re = v.heights k (τ.ψ y).re := fun x hx y hy hxC hyC hs hxy => by
      have hxy' := hτ.mono hx hy hxy
      have ex : x ≠ 0 := fun h => hxC (h ▸ h0C)
      have ey : y ≠ 0 := fun h => hyC (h ▸ h0C)
      refine heights_same (fun m hm hmv => ?_) hxy'.le
      rcases hm.1.eq_or_lt with e | h1
      · exact hmk x hx ex (e ▸ hmv)
      rcases hm.2.eq_or_lt with e | h2
      · exact hmk y hy ey (e ▸ hmv)
      by_cases h0 : m = 0
      · rw [h0] at h1 h2
        have a1 := (psi_neg hτ hx).1.2 h1
        have a2 := (psi_neg hτ hy).2.2 h2
        exact absurd ((hs 0 h0C).2 a2) (not_lt.2 a1.le)
      · obtain ⟨p, hp, h3, h4⟩ := (hD m hmv h0).2 x hx y hy h1 h2
        exact absurd ((hs p ((hC p).2 (Or.inr (Or.inr ⟨m, ⟨hmv, h0⟩, hp⟩)))).2 h4) (not_lt.2 h3.le)
    intro x hx y hy hxC hyC hs
    rcases lt_trichotomy x y with h | h | h
    · exact key x hx y hy hxC hyC hs h
    · rw [h]
    · exact (key y hy x hx hyC hxC (fun p hp => (hs p hp).symm) h).symm
  obtain ⟨l, l1, l2, l3⟩ := exists_sts h0C (J := τ.J) (g := fun x => v.heights k (τ.ψ x).re) (lam k) hsame
  have hval : ∀ y ∈ τ.J, y ∉ C → (y < 0 → v.heights k (τ.ψ y).re < lam k) ∧ (0 < y → -lam k < v.heights k (τ.ψ y).re) ∧ v.heights k (τ.ψ y).re ∈ V := fun y hy hyC => by
    have ey : y ≠ 0 := fun h => hyC (h ▸ h0C)
    have h1 := hS.hgt _ (hmem y hy) (hne y hy ey)
    obtain ⟨a1, a2⟩ := psi_neg hτ hy
    rcases h1 with h | ⟨h, h2, h3⟩
    · rcases lt_or_gt_of_ne ey with h4 | h4
      · rw [ite_eq_left (a1.1 h4)] at h
        rw [h]; exact ⟨fun _ => by linarith, fun h5 => absurd h5 (not_lt.2 h4.le), hV.2.1⟩
      · rw [ite_eq_right (not_lt.2 (a2.1 h4).le)] at h
        rw [h]; exact ⟨fun h5 => absurd h5 (not_lt.2 h4.le), fun _ => by linarith, hV.2.2⟩
    · rw [h]; exact ⟨fun h4 => h2 (a1.1 h4), fun h4 => h3 (a2.1 h4), hV.1⟩
  have hroot : ∀ᶠ x in 𝓝 (0 : ℝ), (x < 0 → (sts C l).value x = -lam k) ∧ (0 < x → (sts C l).value x = lam k) := by
    have h1 : Tendsto (fun x : ℝ => (τ.ψ x).re) (𝓝 0) (𝓝 0) := by
      have h2 := (Complex.continuous_re.comp (psi_cont hτ)).tendsto (0 : ℝ)
      rwa [show (Complex.re ∘ fun x : ℝ => τ.ψ x) 0 = 0 by show (τ.ψ ((0 : ℝ) : ℂ)).re = 0; rw [Complex.ofReal_zero, hτ.zero]; rfl] at h2
    filter_upwards [h1.eventually (heights_root (k := k) hv hS.opening), hτ.opn.mem_nhds hτ.mem] with x h3 hx
    obtain ⟨a1, a2⟩ := psi_neg hτ hx
    exact ⟨fun h => (l2 x hx (hJC x hx h.ne)).trans (h3.1 (a1.1 h)), fun h => (l2 x hx (hJC x hx h.ne')).trans (h3.2 (a2.1 h))⟩
  refine ⟨C, l, ⟨fun x hx => ?_, fun e he => ?_⟩, ⟨h0C, fun x hx => ?_⟩, ?_, hCJ, fun x hx hxJ => ?_, l2, fun x hx => ?_⟩
  · rcases (hC x).1 hx with h | h | ⟨m, h, h1⟩
    · exact hQ ⟨0, by rw [h]; simp⟩
    · exact hQ' h
    · exact hQ ((hD m h.1 h.2).1 h1).1
  · rcases l1 e he with ⟨y, hy, hyC, h⟩ | h | h
    · rw [h]; exact (hval y hy hyC).2.2
    · rw [h]; exact hV.2.1
    · rw [h]; exact hV.2.2
  · rcases l3 x hx with ⟨y, hy, hyC, hs, h⟩ | ⟨h, h1⟩ | ⟨h, h1⟩
    · rw [h]
      have hy0 : y ≠ 0 := fun h => hyC (h ▸ h0C)
      have e := hs 0 h0C
      refine ⟨fun h4 => (hval y hy hyC).1 (lt_of_le_of_ne (not_lt.1 fun h5 => absurd (e.2 h5) (not_lt.2 h4.le)) hy0), fun h4 => (hval y hy hyC).2.1 (e.1 h4)⟩
    · rw [h1]; exact ⟨fun _ => by linarith, fun h4 => absurd h4 (not_lt.2 h.le)⟩
    · rw [h1]; exact ⟨fun h4 => absurd h4 (not_lt.2 h.le), fun _ => by linarith⟩
  · refine wd_opening hk ?_ ?_
    · exact eventually_nhdsWithin_iff.2 (hroot.mono fun x h => h.1)
    · exact eventually_nhdsWithin_iff.2 (hroot.mono fun x h => h.2)
  · by_contra h
    exact hx ((hC x).2 (Or.inr (Or.inl ⟨hxJ, h⟩)))
  · obtain ⟨r, hr, h1⟩ := Metric.isOpen_iff.1 hτ.opn x (hτ.flat x hx)
    rw [Real.ball_eq_Ioo] at h1
    refine ⟨r, hr, fun t ht h0 => ?_⟩
    have htC := hJC t (h1 ht) h0
    exact ⟨wd_marks h0 htC, hmk t (h1 ht) h0, (wd_heights hk h0 htC).trans (l2 t (h1 ht) htC)⟩

end IGBlueprint.Lib.N72_8Fin.Twk
