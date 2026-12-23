import IGBlueprint.Lib.N72_3FinCfgDat

/-!
# Node 72.3, `CfgStep`: which points of the walls are new

* `fresh`: right after the collision the path meets the upper wall before `x₀` at points with one visit, over old points of the lower wall before `y₀`.
* `new_b`: no point of the upper wall before `x₀` is old. `exists_y₁`: the old points of the lower wall are those from a time `y₁ < y₀` on.
* `old_down`: a new point below an old sheet is new. `far`, `sub_down`: the domain of the past is near the end and on the lower side of the new wall.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Function

namespace IGBlueprint.Lib.N72_3Fin.Cfg

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N72_3Fin.Roo
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N29_5Fin (Below)
open IGBlueprint.Lib.N55_1Fin (Bd Wl)
open IGBlueprint.Lib.N77_2Fin (deck_cancel)

variable {e : Prop} {a b : Passage} {T : Set Lens} {d : InwardLift} {s : ℝ} {E : ℂ → ℂ} {Y : ℝ → ℂ}

namespace Cg

variable (h : Cg e a b T d s E Y)
include h

/-- A wall point has at most two visits. -/
theorem visits_ctb {u : ℂ} (hu : u ∈ Wl a b) : {t | d.L t = u}.Countable := by
  by_cases h1 : ∃ t₁ t₂, t₁ < t₂ ∧ d.L t₁ = u ∧ d.L t₂ = u
  · obtain ⟨t₁, t₂, h2, h3, h4⟩ := h1
    refine (Set.countable_insert.2 (countable_singleton t₂)).mono (s₁ := {t | d.L t = u}) (s₂ := {t₁, t₂}) fun t (ht : d.L t = u) => ?_
    have key : ∀ p q r, p < q → q < r → d.L p = u → d.L q = u → d.L r = u → False := fun p q r a1 a2 b1 b2 b3 =>
      h.sf.two p q r a1 a2 (b1.trans b2.symm) (b2.trans b3.symm) (b2 ▸ hu)
    rcases lt_trichotomy t t₁ with h5 | h5 | h5
    · exact (key _ _ _ h5 h2 ht h3 h4).elim
    · exact Or.inl h5
    · rcases lt_trichotomy t t₂ with h6 | h6 | h6
      · exact (key _ _ _ h5 h6 h3 ht h4).elim
      · exact Or.inr h6
      · exact (key _ _ _ h2 h6 h3 h4 ht).elim
  · refine Set.Subsingleton.countable fun t ht t' ht' => ?_
    by_contra hne
    rcases lt_or_gt_of_ne hne with h2 | h2
    · exact h1 ⟨_, _, h2, ht, ht'⟩
    · exact h1 ⟨_, _, h2, ht', ht⟩

variable {x₀ y₀ : ℝ} (hx₀ : d.L s = b.pos x₀) (hy₀ : b.pos x₀ = deck 1 (a.pos y₀))
include hx₀ hy₀

/-- **Single visits of the upper wall right after the collision.** -/
theorem fresh {ε : ℝ} (hε : 0 < ε) : ∃ t ∈ Ioo s (s + ε), ∃ x < x₀, ∃ y < y₀, d.L t = b.pos x ∧ b.pos x = deck 1 (a.pos y) ∧ Old d s (a.pos y) ∧
    ∀ t', d.L t' = b.pos x → t' = t := by
  have h1 : ∀ᶠ t in 𝓝 s, (Y t).im < fullTurn := by
    have : Tendsto (fun t => (Y t).im) (𝓝 s) (𝓝 (Y s).im) := (Complex.continuous_im.comp h.cY).tendsto s
    rw [h.Ys] at this
    exact this.eventually (gt_mem_nhds (by simpa using ft_pos))
  obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff.1 h1
  have key : ∀ x > 0, ∀ t ∈ Ioo s (s + min ε δ), Y t = ax x → E (ax x) = d.L t ∧ ∃ t' ≤ s, d.L t = deck 1 (d.L t') := fun x hx t ht e1 => by
    have h3 := h2 (show dist t s < δ by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2, min_le_right ε δ])
    rw [e1, ax_im] at h3
    have h4 : E (ax x) = d.L t := by rw [← e1, h.tim t ht.1.le]
    obtain ⟨t', ht', e2⟩ := h.rim x 1 ⟨by push_cast; linarith, by push_cast; nlinarith [ft_pos]⟩
    exact ⟨h4, t', ht', by rw [← h4, e2]⟩
  obtain ⟨x, ⟨hx, t, ht, e1⟩, hD⟩ : ∃ x ∈ {x : ℝ | 0 < x ∧ ∃ t ∈ Ioo s (s + min ε δ), Y t = ax x}, E (ax x) ∉ {u ∈ Wl a b | ∃ s t, s < t ∧ d.L s = u ∧ d.L t = u} := by
    by_contra hn
    push Not at hn
    refine h.pos (min ε δ) (lt_min hε hδ) ?_
    have h3 : {x : ℝ | 0 < x ∧ ∃ t ∈ Ioo s (s + min ε δ), Y t = ax x} ⊆
        (fun t => (Y t).im / fullTurn) '' ⋃ u ∈ {u ∈ Wl a b | ∃ s t, s < t ∧ d.L s = u ∧ d.L t = u}, {t | d.L t = u} := by
      rintro x ⟨hx, t, ht, e1⟩
      refine ⟨t, ?_, by show (Y t).im / fullTurn = x; rw [e1, ax_im]; field_simp [ft_pos.ne']⟩
      have := hn x ⟨hx, t, ht, e1⟩
      rw [(key x hx t ht e1).1] at this
      exact mem_iUnion₂.2 ⟨_, this, rfl⟩
    exact ((h.sf.cnt.biUnion fun u hu => h.visits_ctb hu.1).image _).mono h3
  obtain ⟨e2, t', ht', e3⟩ := key x hx t ht e1
  obtain ⟨⟨y', hy'⟩, x', hx'⟩ := two_near h.sf.str (h.bd t') (e3 ▸ h.bd t)
  have e4 : d.L t = b.pos x' := e3.trans hx'.symm
  have e5 : b.pos x' = deck 1 (a.pos y') := by rw [hx', hy']
  have hone : ∀ t'', d.L t'' = b.pos x' → t'' = t := fun t'' h3 => by
    by_contra hne
    refine hD ?_
    rw [e2]
    refine ⟨Or.inr ⟨x', e4.symm⟩, ?_⟩
    rcases lt_or_gt_of_ne hne with h4 | h4
    · exact ⟨_, _, h4, h3.trans e4.symm, rfl⟩
    · exact ⟨_, _, h4, rfl, h3.trans e4.symm⟩
  have hlt : x' < x₀ := by
    rcases lt_trichotomy x' x₀ with h3 | h3 | h3
    · exact h3
    · exact absurd (hone s (h3 ▸ hx₀)) ht.1.ne
    · obtain ⟨r, hr, e6⟩ := h.sf.bkc x₀ x' h3 s hx₀
      exact absurd (hone r e6) (hr.trans ht.1).ne
  exact ⟨t, ⟨ht.1, ht.2.trans_le (by linarith [min_le_left ε δ])⟩, x', hlt, y', h.ord1 e5 hy₀ hlt, e4, e5, ⟨t', ht', hy'.symm⟩, hone⟩

/-- **The upper wall before the tip is new.** -/
theorem new_b {x : ℝ} (hx : x < x₀) : ¬ Old d s (b.pos x) := by
  rintro ⟨t, ht, e1⟩
  have h1 : IsClosed (b.pos '' Iic x) := (N29_9Fin.line_embedding h.lb).isClosedMap _ isClosed_Iic
  have h2 : d.L s ∈ (b.pos '' Iic x)ᶜ := by
    rw [hx₀]; rintro ⟨x', hx', e2⟩
    have := h.lb.inj e2
    exact absurd hx (not_lt.2 (this ▸ hx'))
  obtain ⟨ε, hε, h3⟩ := Metric.mem_nhds_iff.1 (h.cL.continuousAt (x := s) (h1.isOpen_compl.mem_nhds h2))
  obtain ⟨t', ht', x', hx', y', hy', e2, -, -, h4⟩ := h.fresh hx₀ hy₀ hε
  have h5 : x < x' := by
    by_contra hn
    exact h3 (show t' ∈ ball s ε by rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [ht'.1, ht'.2]) ⟨x', not_lt.1 hn, e2.symm⟩
  obtain ⟨r, hr, e3⟩ := h.sf.bkc x x' h5 t e1
  have := h4 r e3
  linarith [ht'.1]

theorem old_b {x : ℝ} : Old d s (b.pos x) ↔ x₀ ≤ x := by
  refine ⟨fun h1 => not_lt.1 fun h2 => h.new_b hx₀ hy₀ h2 h1, fun h1 => ?_⟩
  rcases h1.eq_or_lt with h2 | h2
  · exact ⟨s, le_rfl, h2 ▸ hx₀⟩
  · obtain ⟨r, hr, e1⟩ := h.sf.bkc x₀ x h2 s hx₀
    exact ⟨r, hr.le, e1⟩

omit hx₀ hy₀ in
theorem mono_a {y y' : ℝ} (h1 : y ≤ y') (h2 : Old d s (a.pos y)) : Old d s (a.pos y') := by
  rcases h1.eq_or_lt with h3 | h3
  · exact h3 ▸ h2
  · obtain ⟨t, ht, e1⟩ := h2
    obtain ⟨r, hr, e2⟩ := h.sf.bka y y' h3 t e1
    exact ⟨r, hr.le.trans ht, e2⟩

omit hx₀ hy₀ in
theorem old_tip (hx₀ : d.L s = b.pos x₀) (hy₀ : b.pos x₀ = deck 1 (a.pos y₀)) : Old d s (a.pos y₀) := by
  obtain ⟨x, y, e1, e2, e3⟩ := h.tip
  have := h.lb.inj (e1.symm.trans hx₀)
  subst this
  have := h.la.inj (deck_inj 1 (e2.symm.trans hy₀))
  exact this ▸ e3

/-- One sheet down from an old point of the upper wall. -/
theorem old_step {u : ℂ} (hu : u ∈ range a.pos) (h1 : deck 1 u ∈ range b.pos) (h2 : Old d s (deck 1 u)) : Old d s u := by
  obtain ⟨y, rfl⟩ := hu
  obtain ⟨x, hx⟩ := h1
  rw [← hx, h.old_b hx₀ hy₀] at h2
  refine h.mono_a ?_ (h.old_tip hx₀ hy₀)
  rcases h2.eq_or_lt with h3 | h3
  · subst h3; exact (h.la.inj (deck_inj 1 (hy₀.symm.trans hx))).le
  · exact (h.ord1 hy₀ hx h3).le

/-- **A point of the band below an old point is old.** -/
theorem old_down {u : ℂ} (hu : u ∈ Bd a b) {j : ℤ} (hj : 0 ≤ j) (h1 : Old d s (deck j u)) : Old d s u := by
  induction j, hj using Int.leInduction with
  | base => rwa [dz] at h1
  | succ k hk ih =>
    have h2 : deck (k + 1) u ∈ Bd a b := by obtain ⟨t, -, e1⟩ := h1; exact e1 ▸ h.bd t
    obtain ⟨h3, h4⟩ := h.sheets (by omega : (1:ℤ) ≤ k + 1) hu h2
    refine ih (h.old_step hx₀ hy₀ (h3 k hk (by omega)) ?_ ?_)
    · rw [dk, add_comm]; exact h4 _ (by omega) le_rfl
    · rwa [dk, add_comm]

/-- A new point of the band is on no old sheet of a number `≤ 0`. -/
theorem new_low {u : ℂ} (hu : u ∈ Bd a b) (h1 : ¬ Old d s u) : u ∉ Pj d s (Iic 0) := by
  rintro ⟨j, hj, t, ht, e1⟩
  refine h1 (h.old_down hx₀ hy₀ hu (j := -j) (by simpa using hj) ⟨t, ht, ?_⟩)
  rw [e1, deck_cancel]

/-- **The first old time of the lower wall.** -/
theorem exists_y₁ : ∃ y₁ < y₀, ∀ y, Old d s (a.pos y) ↔ y₁ ≤ y := by
  set S := {y | Old d s (a.pos y)}
  have h1 : IsClosed S := (h.closed_im (S := Iic s) isClosed_Iic).preimage h.la.cont
  have h2 : y₀ ∈ S := h.old_tip hx₀ hy₀
  have h3 : BddBelow S := by
    obtain ⟨A, hA⟩ : ∃ A, ∀ t ≤ s, A ≤ (d.L t).re := by
      obtain ⟨t₁, h1⟩ := (h.lo.eventually (eventually_ge_atTop 0)).exists_forall_of_atBot
      obtain ⟨C, hC⟩ := (isCompact_Icc (a := t₁) (b := s)).exists_bound_of_continuousOn (Complex.continuous_re.comp h.cL).continuousOn
      refine ⟨min 0 (-C), fun t ht => ?_⟩
      rcases le_total t t₁ with h2 | h2
      · exact (min_le_left _ _).trans (h1 t h2)
      · exact (min_le_right _ _).trans (abs_le.1 (hC t ⟨h2, ht⟩)).1
    obtain ⟨y₂, h4⟩ := (h.la.lo.eventually (eventually_lt_atBot A)).exists_forall_of_atBot
    refine ⟨y₂, fun y ⟨t, ht, e1⟩ => ?_⟩
    by_contra hn
    have h5 : (a.pos y).re < A := h4 y (not_le.1 hn).le
    rw [← e1] at h5
    exact absurd h5 (not_lt.2 (hA t ht))
  have h4 := h1.csInf_mem ⟨_, h2⟩ h3
  refine ⟨sInf S, ?_, fun y => ⟨fun h5 => csInf_le h3 h5, fun h5 => h.mono_a h5 h4⟩⟩
  obtain ⟨t, -, x, hx, y, hy, -, -, h5, -⟩ := h.fresh hx₀ hy₀ one_pos
  exact (csInf_le h3 h5).trans_lt hy

omit hx₀ hy₀

/-- A point under the upper wall is on no old sheet of a number `≥ 1`. -/
theorem down_free {z : ℂ} (hz : z ∈ downSet b.pos) : z ∉ Pj d s (Ici 1) := by
  rintro ⟨j, hj, t, ht, rfl⟩
  have h1 : Below (deck 1 ∘ a.pos) (deck j ∘ a.pos) := N29_5Fin.below_deck h.la (h.below1.trans h.below2) hj
  have h2 := h1.1 (h.below2.1 hz)
  rw [N56_4Fin.mem_dn h.la, deck_cancel] at h2
  exact (h.bd t).1 h2

theorem split_P (z : ℂ) : z ∈ Pj d s univ ↔ z ∈ Pj d s (Iic 0) ∨ z ∈ Pj d s (Ici 1) := by
  constructor
  · rintro ⟨j, -, h1⟩
    rcases le_or_gt j 0 with h2 | h2
    · exact Or.inl ⟨j, h2, h1⟩
    · exact Or.inr ⟨j, h2, h1⟩
  · rintro (⟨j, -, h1⟩ | ⟨j, -, h1⟩) <;> exact ⟨j, trivial, h1⟩

/-- **The part of the domain of the past near the end.** -/
theorem far : ∃ R, ∀ z : ℂ, z.re < R → z ∈ E '' Hl := by
  obtain ⟨t₁, h1⟩ := (h.lo.eventually (eventually_ge_atTop 0)).exists_forall_of_atBot
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := t₁) (b := s)).exists_bound_of_continuousOn (Complex.continuous_re.comp h.cL).continuousOn
  set R := min 0 (-C)
  have hA : ∀ t ≤ s, R ≤ (d.L t).re := fun t ht => by
    rcases le_total t t₁ with h2 | h2
    · exact (min_le_left _ _).trans (h1 t h2)
    · exact (min_le_right _ _).trans (abs_le.1 (hC t ⟨h2, ht⟩)).1
  refine ⟨R, h.max {z | z.re < R} (convex_halfSpace_re_lt R).isPreconnected (fun z hz j t ht e1 => ?_) ?_⟩
  · have := hA t ht
    have h2 : z.re < R := hz
    rw [e1, deck_re] at h2; linarith
  · obtain ⟨t, h2, h3, h4⟩ := ((h.top.eventually (eventually_lt_atBot 0)).and ((h.hi.eventually (eventually_lt_atBot R)).and (eventually_ge_atTop s))).exists
    exact ⟨d.L t, h3, Y t, h2, h.tim t h4⟩

theorem open_U : IsOpen (E '' Hl) := by
  have ho : IsOpen Hl := isOpen_lt Complex.continuous_re continuous_const
  exact QuantumZipper.CA.isOpen_image_of_injOn ho h.hol (fun z hz w hw e1 => h.inj z hz w (le_of_lt hw) e1) ho subset_rfl

theorem conn_U : IsPreconnected (E '' Hl) :=
  (convex_halfSpace_re_lt 0).isPreconnected.image _ (h.cE.mono fun z hz => le_of_lt (show z.re < 0 from hz))

theorem disj_U : Disjoint (E '' Hl) (Pj d s univ) := by
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨z, hz, rfl⟩ ⟨j, -, t, ht, e1⟩
  exact h.out z hz j t ht e1

end Cg

end IGBlueprint.Lib.N72_3Fin.Cfg
