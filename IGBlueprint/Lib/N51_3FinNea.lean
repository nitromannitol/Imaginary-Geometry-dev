import IGBlueprint.Lib.N51_3FinTwg

/-!
# Node 51.3: points which are close in the tour are close in space (combinatorics)

`F` is a finite set of branches, `P i ℓ` the point of the branch `i` at the length `ℓ`, `b x` the boundary point with the coordinate `x`.
`near`: if no piece of length `η` of a branch in `F` lies between `A` and `B` in the order, the points of `A` and `B` are at most `5 ε` apart.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology

namespace IGBlueprint.Lib.N51_3Fin

namespace Twig

variable {ι : Type*} (T : Twig ι)

theorem Lpos (i : ι) : 0 < T.L i := T.self i ▸ T.pos i i

theorem lt_congr {i i' j : ι} {a b : ℝ} (h : a ≤ T.κ i i') : T.lt (i, a) (j, b) ↔ T.lt (i', a) (j, b) := by
  unfold lt
  simp only
  by_cases h1 : a ≤ T.κ i j
  · have h2 : a ≤ T.κ i' j := T.ultra i' i j _ (by rw [T.symm]; exact h) h1
    constructor
    · rintro (h | h)
      · exact Or.inl ⟨Or.inl h2, h.2⟩
      · linarith [h.1]
    · rintro (h | h)
      · exact Or.inl ⟨Or.inl h1, h.2⟩
      · linarith [h.1]
  · push Not at h1
    have e : T.κ i' j = T.κ i j := by
      rw [T.symm i' j, T.iso (i := j) (j := i) (k := i') (by rw [T.symm j i]; linarith), T.symm]
    rw [e, T.fst_left (h1.trans_le h)]

theorem lt_congr' {i j j' : ι} {a b : ℝ} (h : b ≤ T.κ j j') : T.lt (i, a) (j, b) ↔ T.lt (i, a) (j', b) := by
  unfold lt
  simp only
  by_cases h1 : b ≤ T.κ i j
  · have h2 : b ≤ T.κ i j' := T.ultra i j j' _ h1 h
    constructor
    · rintro (h | h)
      · exact Or.inl ⟨Or.inr h2, h.2⟩
      · linarith [h.2.1]
    · rintro (h | h)
      · exact Or.inl ⟨Or.inr h1, h.2⟩
      · linarith [h.2.1]
  · push Not at h1
    have e : T.κ i j' = T.κ i j := T.iso (h1.trans_le h)
    rw [e, T.fst_right (h1.trans_le h)]

/-- A point on the later side of a separation is not before a point on the earlier side. -/
theorem not_lt_of_fst {i q : ι} {a r : ℝ} (h : T.Fst i q) (h1 : T.κ i q < a) (h2 : T.κ i q < r) : ¬ T.lt (q, r) (i, a) :=
  fun h' => T.lt_asymm h' (Or.inr ⟨h1, h2, h⟩)

theorem lt_of_fst {i q : ι} {a r : ℝ} (h : T.Fst i q) (h1 : T.κ i q < a) (h2 : T.κ i q < r) : T.lt (i, a) (q, r) :=
  Or.inr ⟨h1, h2, h⟩

variable {M : Type*} [PseudoMetricSpace M]

/-- The finite set `F` of branches is fine at the scale `ε`, with pieces of the length `η`. -/
structure Fine (F : Set ι) (P : ι → ℝ → M) (b : ℝ → M) (ε η : ℝ) : Prop where
  eta : 0 < η
  congr : ∀ i j ℓ, ℓ ≤ T.κ i j → P i ℓ = P j ℓ
  ends : ∀ i, P i (T.L i) = b (T.s i)
  forks : ∀ i j, T.Fk i j → P i (T.κ i j) = b (T.X i (T.κ i j))
  small : ∀ i, ∃ f ∈ F, (∀ g ∈ F, T.κ i g ≤ T.κ i f) ∧ ∀ ℓ, T.κ i f ≤ ℓ → ℓ ≤ T.L i → dist (P i ℓ) (P i (T.κ i f)) ≤ ε
  osc : ∀ f ∈ F, ∀ ℓ ℓ', 0 ≤ ℓ → ℓ ≤ ℓ' → ℓ' ≤ T.L f → ℓ' - ℓ ≤ η → dist (P f ℓ) (P f ℓ') ≤ ε
  mesh : ∀ x y : ℝ, (∀ q ∈ F, ¬ (x < T.s q ∧ T.s q < y) ∧ ¬ (y < T.s q ∧ T.s q < x)) → dist (b x) (b y) ≤ ε
  room : ∀ f ∈ F, ∀ q ∈ F, T.κ f q < T.L q → η < T.L q - T.κ f q

variable {T} {F : Set ι} {P : ι → ℝ → M} {b : ℝ → M} {ε η : ℝ}

theorem Fine.nonneg (h : T.Fine F P b ε η) (i : ι) : 0 ≤ ε := by
  obtain ⟨f, -, -, h1⟩ := h.small i
  exact dist_nonneg.trans (h1 _ le_rfl (T.le _ _))

/-- `q` is strictly between `f` and `x`, on one side of the closing. -/
def Btw (T : Twig ι) (f q : ι) (x : ℝ) : Prop := x < 0 ∧ T.s f < T.s q ∧ T.s q < x ∨ 0 < x ∧ x < T.s q ∧ T.s q < T.s f

theorem Btw.not_le {f q : ι} {x : ℝ} (h : T.Btw f q x) (hne : q ≠ f) : T.κ f q < T.L q := by
  refine lt_of_le_of_ne (T.le' f q) fun e => ?_
  have h1 := T.miss q f hne (by rw [T.symm q f]; exact e)
  rcases h with h | h
  · rcases h1.1 (by linarith [h.1, h.2.1, h.2.2]) with h2 | h2 <;> linarith [h.1, h.2.1, h.2.2]
  · rcases h1.2 (by linarith [h.1, h.2.1, h.2.2]) with h2 | h2 <;> linarith [h.1, h.2.1, h.2.2]

theorem Btw.ne {f q : ι} {x : ℝ} (h : T.Btw f q x) : q ≠ f := by
  rintro rfl
  rcases h with h | h <;> linarith [h.2.1, h.2.2]

theorem Btw.fst {f q : ι} {x : ℝ} (h : T.Btw f q x) (h1 : T.κ f q < T.L f) : T.Fst f q := by
  have h2 := h.not_le h.ne
  rcases T.fst_or ⟨h1, h2⟩ with h3 | h3
  · exact h3
  · obtain ⟨-, h3⟩ := h3
    exfalso
    rcases h with h | h <;> rcases h3 with h3 | h3 <;> linarith [h.1, h.2.1, h.2.2, h3.1, h3.2.1, h3.2.2]

/-- **The side before the separation.** The point `(i, a)` is after the separation from `j`, on the earlier side, and no piece of a branch of
that side is between it and the separation. Then it is close to the point of the separation. -/
theorem Fine.early (h : T.Fine F P b ε η) {i j : ι} {a : ℝ} (hij : T.Fst i j) (ha : T.κ i j < a) (haL : a ≤ T.L i)
    (hg : ∀ q ∈ F, T.κ i j < T.κ i q → ∀ r r', T.κ i j < r → r' ≤ T.L q → η ≤ r' - r → ¬ T.lt (q, r) (i, a) → False) :
    dist (P i a) (P i (T.κ i j)) ≤ 3 * ε := by
  have h0 := h.nonneg i
  obtain ⟨f, hf, hmax, hsm⟩ := h.small i
  rcases le_or_gt (T.κ i f) (T.κ i j) with h1 | h1
  · have h2 := hsm a (h1.trans ha.le) haL
    have h3 := hsm _ h1 (T.le _ _)
    calc dist (P i a) (P i (T.κ i j)) ≤ dist (P i a) (P i (T.κ i f)) + dist (P i (T.κ i j)) (P i (T.κ i f)) := dist_triangle_right _ _ _
      _ ≤ 3 * ε := by linarith
  set c := T.κ i j with hc
  set x := T.X i c with hx
  -- `f` is on the side of `i`
  have hfj : T.Fst f j := (T.fst_left (i := i) (k := f) h1).1 hij
  have kfj : T.κ f j = c := by
    have := T.iso (i := j) (j := i) (k := f) (by rw [T.symm j i]; exact h1)
    rw [T.symm f j, this, T.symm]
  have xfj : T.X f (T.κ f j) = x := by rw [kfj]; exact (T.congr i f c h1.le).symm
  have hPx : P i c = b x := h.forks i j hij.1
  -- the arcs between `f` and the separation
  have harc : ∀ q ∈ F, T.Btw f q x → c < T.κ i q ∧ c < T.κ f q := by
    intro q hq hb
    have h2 : c < T.κ f q := by
      have := T.arc f j q (by rw [kfj]; exact h1.trans_le (T.le' i f)) (by rw [kfj]; exact hij.1.2) (by
        rw [xfj]
        rcases hb with hb | hb
        · exact Or.inr hb.2
        · exact Or.inl hb.2)
      rwa [kfj] at this
    exact ⟨(lt_min h1 h2).trans_le (T.ultra i f q _ (min_le_left _ _) (min_le_right _ _)), h2⟩
  -- the general contradiction
  have key : ∀ q ∈ F, T.Btw f q x → (∀ r, T.κ f q < r → r ≤ T.L q → ¬ T.lt (q, r) (i, a)) → False := by
    intro q hq hb hr
    have h2 := h.room f hf q hq (hb.not_le hb.ne)
    have h3 := harc q hq hb
    have h4 := h.eta
    exact hg q hq h3.1 (T.L q - η) (T.L q) (by linarith) le_rfl (by linarith) (hr _ (by linarith) (by linarith))
  -- the sign of the separation
  have hsgn : x < 0 ∧ T.s f < x ∧ T.s i < x ∨ 0 < x ∧ x < T.s f ∧ x < T.s i := by
    have g1 := hij.2
    have g2 := hfj.2
    simp only [xfj] at g2
    rcases g1 with g1 | g1 <;> rcases g2 with g2 | g2
    · exact Or.inl ⟨g1.1, g2.2.1, g1.2.1⟩
    · linarith [g1.1, g2.1]
    · linarith [g1.1, g2.1]
    · exact Or.inr ⟨g1.1, g2.2.2, g1.2.2⟩
  -- from the end of `f`
  have hend : (∀ q ∈ F, T.Btw f q x → False) → dist (P f (T.L f)) (P i c) ≤ ε := by
    intro hn
    rw [h.ends, hPx]
    refine h.mesh _ _ fun q hq => ⟨fun h2 => ?_, fun h2 => ?_⟩
    · rcases hsgn with g | g
      · exact hn q hq (Or.inl ⟨g.1, h2⟩)
      · linarith [g.2.1, h2.1, h2.2]
    · rcases hsgn with g | g
      · linarith [g.2.1, h2.1, h2.2]
      · exact hn q hq (Or.inr ⟨g.1, h2⟩)
  rcases le_or_gt a (T.κ i f) with h2 | h2
  · -- the point is on `f`
    have e : P i a = P f a := h.congr i f a h2
    have hL : a ≤ T.L f := h2.trans (T.le' _ _)
    have h3 : T.L f - a ≤ η := by
      by_contra! h3
      refine hg f hf h1 a (T.L f) ha le_rfl h3.le ?_
      rw [← T.lt_congr h2]; exact T.lt_irrefl _
    have h4 := h.osc f hf a (T.L f) (by linarith [T.pos i j]) hL le_rfl h3
    have h5 := hend fun q hq hb => by
      refine key q hq hb fun r hr hrL => ?_
      rcases le_or_gt a (T.κ f q) with h6 | h6
      · rw [T.lt_congr' (i := q) (a := r) (j := i) (j' := q) (T.ultra i f q _ h2 h6), T.lt_same hrL]
        linarith
      · have h7 : T.κ i q = T.κ f q := by
          rw [T.symm i q, T.iso (i := q) (j := f) (k := i) (by rw [T.symm q f, T.symm f i]; linarith), T.symm]
        have h8 : T.Fst i q := (T.fst_left (i := i) (k := f) (j := q) (by rw [h7]; linarith)).2 (hb.fst (by linarith))
        exact T.not_lt_of_fst h8 (by rw [h7]; exact h6) (by rw [h7]; exact hr)
    rw [e]
    linarith [dist_triangle (P f a) (P f (T.L f)) (P i c)]
  have h3 := hsm a h2.le haL
  have eP : P i (T.κ i f) = P f (T.κ i f) := h.congr i f _ le_rfl
  rcases (T.le' i f).lt_or_eq with h4 | h4
  · -- `i` and `f` separate before the ends
    have hfk : T.Fk i f := ⟨h2.trans_le haL, h4⟩
    rcases T.fst_or hfk with h5 | h5
    · -- the rest of `f` comes later
      have h6 : T.L f - T.κ i f ≤ η := by
        by_contra! h6
        have := h.eta
        exact hg f hf h1 (T.L f - η) (T.L f) (by linarith) le_rfl (by linarith) (T.not_lt_of_fst h5 h2 (by linarith))
      have h7 := h.osc f hf (T.κ i f) (T.L f) (T.pos _ _).le h4.le le_rfl h6
      have h8 := hend fun q hq hb => by
        refine key q hq hb fun r hr hrL => ?_
        have hq1 : T.κ i q ≤ T.κ i f := hmax q hq
        rcases lt_trichotomy (T.κ i f) (T.κ f q) with h9 | h9 | h9
        · have e := T.iso h9
          exact T.not_lt_of_fst ((T.fst_right h9).1 h5) (by rw [e]; exact h2) (by rw [e]; linarith)
        · exact (T.no_chain h5 (hb.fst (by rw [← h9]; exact h4)) h9).elim
        · have h10 : T.Fst f q := hb.fst (by linarith)
          have h7 : T.κ i q = T.κ f q := by
            rw [T.symm i q, T.iso (i := q) (j := f) (k := i) (by rw [T.symm q f, T.symm f i]; linarith), T.symm]
          exact T.not_lt_of_fst ((T.fst_left (i := i) (k := f) (j := q) (by rw [h7]; linarith)).2 h10)
            (by rw [h7]; linarith) (by rw [h7]; exact hr)
      rw [eP] at h3
      linarith [dist_triangle (P i a) (P f (T.κ i f)) (P i c), dist_triangle (P f (T.κ i f)) (P f (T.L f)) (P i c)]
    · -- the rest of `f` comes earlier
      set y := T.X i (T.κ i f) with hy
      have hy' : T.X f (T.κ f i) = y := T.X_symm i f
      have g := h5.2
      simp only [hy'] at g
      have hPy : P i (T.κ i f) = b y := h.forks i f hfk
      have h8 : dist (P i (T.κ i f)) (P i c) ≤ ε := by
        rw [hPy, hPx]
        have hn : ∀ q ∈ F, (y < 0 ∧ y < T.s q ∧ T.s q < x ∨ 0 < y ∧ x < T.s q ∧ T.s q < y) → False := by
          intro q hq hb
          have hb' : T.Btw f q x := by
            rcases hb with hb | hb <;> rcases g with g | g <;> rcases hsgn with s | s <;>
              first
              | exact Or.inl ⟨by linarith [hb.1, hb.2.1, hb.2.2, g.1, g.2.1, g.2.2, s.1, s.2.1, s.2.2], by linarith [hb.1, hb.2.1, hb.2.2, g.1, g.2.1, g.2.2, s.1, s.2.1, s.2.2], hb.2.2⟩
              | exact Or.inr ⟨by linarith [hb.1, hb.2.1, hb.2.2, g.1, g.2.1, g.2.2, s.1, s.2.1, s.2.2], hb.2.1, by linarith [hb.1, hb.2.1, hb.2.2, g.1, g.2.1, g.2.2, s.1, s.2.1, s.2.2]⟩
          have hq1 : T.κ i q ≤ T.κ i f := hmax q hq
          -- `q` and `i` do not separate at the length of the separation of `f` and `i`
          have hno : T.κ i f < T.κ f q → False := by
            intro h9
            have e := T.iso h9
            have h10 : T.Fst q i := (T.fst_left (i := f) (k := q) (j := i) (by rw [T.symm f i]; exact h9)).1 h5
            have g' := h10.2
            have e3 : T.X q (T.κ q i) = y := by
              rw [T.symm q i, e]; exact (T.congr f q _ h9.le).symm.trans (T.congr i f _ le_rfl).symm
            simp only [e3] at g'
            rcases hb with hb | hb <;> rcases g' with g' | g' <;> linarith [hb.1, hb.2.1, hb.2.2, g'.1, g'.2.1, g'.2.2]
          rcases lt_trichotomy (T.κ i f) (T.κ f q) with h9 | h9 | h9
          · exact hno h9
          · have h10 : T.Fst f q := hb'.fst (by rw [← h9]; exact h4)
            have := T.two_right (i := i) (j := q) (k := f) h5 h10 (by rw [T.symm f i]; exact h9)
            rw [T.symm f i] at this
            linarith
          · refine key q hq hb' fun r hr hrL => ?_
            have h10 : T.Fst f q := hb'.fst (by linarith)
            have h7 : T.κ i q = T.κ f q := by
              rw [T.symm i q, T.iso (i := q) (j := f) (k := i) (by rw [T.symm q f, T.symm f i]; linarith), T.symm]
            exact T.not_lt_of_fst ((T.fst_left (i := i) (k := f) (j := q) (by rw [h7]; linarith)).2 h10)
              (by rw [h7]; linarith) (by rw [h7]; exact hr)
        refine h.mesh _ _ fun q hq => ⟨fun h2 => ?_, fun h2 => ?_⟩
        · rcases g with g | g
          · exact hn q hq (Or.inl ⟨g.1, h2⟩)
          · rcases hsgn with s | s <;> linarith [g.1, g.2.1, g.2.2, s.1, s.2.1, s.2.2, h2.1, h2.2]
        · rcases g with g | g
          · rcases hsgn with s | s <;> linarith [g.1, g.2.1, g.2.2, s.1, s.2.1, s.2.2, h2.1, h2.2]
          · exact hn q hq (Or.inr ⟨g.1, h2⟩)
      linarith [dist_triangle (P i a) (P i (T.κ i f)) (P i c)]
  · -- the point is after the end of `f`
    have h8 := hend fun q hq hb => by
      have hq1 : T.κ i q ≤ T.κ i f := hmax q hq
      rcases (T.le f q).lt_or_eq with h9 | h9
      · refine key q hq hb fun r hr hrL => ?_
        have h7 : T.κ i q = T.κ f q := by
          rw [T.symm i q, T.iso (i := q) (j := f) (k := i) (by rw [T.symm q f, T.symm f i]; linarith), T.symm]
        exact T.not_lt_of_fst ((T.fst_left (i := i) (k := f) (j := q) (by rw [h7]; linarith)).2 (hb.fst h9))
          (by rw [h7]; linarith) (by rw [h7]; exact hr)
      · -- `f` is a beginning of `q` and of `i`
        have h10 : T.κ i q = T.L f := by
          refine le_antisymm (h4 ▸ hq1) (T.ultra i f q _ h4.ge h9.ge)
        have h11 : T.Fk i q := ⟨by rw [h10, ← h4]; exact h2.trans_le haL, by rw [h10, ← h9]; exact hb.not_le hb.ne⟩
        obtain ⟨-, h12⟩ := T.fork i q h11.1 h11.2
        have e3 : T.X i (T.κ i q) = T.s f := by rw [h10, T.congr i f _ h4.ge, T.ends]
        rw [e3] at h12
        have hne : f ≠ i := by
          rintro rfl
          rw [T.self] at h2; linarith
        have h13 := T.miss f i hne (by rw [T.symm]; exact h4)
        rcases hb with hb | hb <;> rcases h12 with h12 | h12 <;> rcases hsgn with s | s <;>
          first
          | (rcases h13.1 (by linarith [hb.1, hb.2.1, hb.2.2, h12.1, h12.2, s.1, s.2.1, s.2.2]) with h | h <;>
              linarith [hb.1, hb.2.1, hb.2.2, h12.1, h12.2, s.1, s.2.1, s.2.2])
          | (rcases h13.2 (by linarith [hb.1, hb.2.1, hb.2.2, h12.1, h12.2, s.1, s.2.1, s.2.2]) with h | h <;>
              linarith [hb.1, hb.2.1, hb.2.2, h12.1, h12.2, s.1, s.2.1, s.2.2])
    rw [eP, h4] at h3
    linarith [dist_triangle (P i a) (P f (T.L f)) (P i c)]

/-- **The side after the separation.** -/
theorem Fine.late (h : T.Fine F P b ε η) {j i : ι} {a : ℝ} (ha : T.κ j i < a) (haL : a ≤ T.L j)
    (hg : ∀ q ∈ F, T.κ j i < T.κ j q → ∀ r r', T.κ j i < r → η ≤ r' - r → r' ≤ T.κ j q → r' ≤ a → False) :
    dist (P j a) (P j (T.κ j i)) ≤ 2 * ε := by
  have h0 := h.nonneg j
  obtain ⟨f, hf, hmax, hsm⟩ := h.small j
  set c := T.κ j i with hc
  have hcp : 0 < c := T.pos _ _
  rcases le_or_gt (T.κ j f) c with h1 | h1
  · have h2 := hsm a (h1.trans ha.le) haL
    have h3 := hsm _ h1 (T.le _ _)
    linarith [dist_triangle_right (P j a) (P j c) (P j (T.κ j f))]
  set m := min a (T.κ j f) with hm
  have hcm : c < m := lt_min ha h1
  have h2 : m - c ≤ η := by
    by_contra! h2
    have := h.eta
    exact hg f hf h1 (m - η) m (by linarith) (by linarith) (min_le_right _ _) (min_le_left _ _)
  have h3 := h.osc f hf c m hcp.le hcm.le ((min_le_right _ _).trans (T.le' _ _)) h2
  rw [← h.congr j f c h1.le, ← h.congr j f m (min_le_right _ _)] at h3
  have h4 : dist (P j a) (P j m) ≤ ε := by
    rcases le_total a (T.κ j f) with h5 | h5
    · rw [hm, min_eq_left h5, dist_self]; exact h0
    · rw [hm, min_eq_right h5]; exact hsm a h5 haL
  rw [dist_comm] at h3
  linarith [dist_triangle (P j a) (P j m) (P j c)]

/-- **Points which are close in the order are close in space.** -/
theorem Fine.near (h : T.Fine F P b ε η) {A B : ι × ℝ} (hA : A ∈ T.Pt) (hB : B ∈ T.Pt) (hAB : ¬ T.lt B A)
    (hg : ∀ f ∈ F, ∀ r r', 0 ≤ r → r' ≤ T.L f → η ≤ r' - r → ¬ T.lt (f, r) A → ¬ T.lt B (f, r') → False) :
    dist (P A.1 A.2) (P B.1 B.2) ≤ 5 * ε := by
  obtain ⟨i, a⟩ := A
  obtain ⟨j, b'⟩ := B
  obtain ⟨hA0, hA1⟩ := hA
  obtain ⟨hB0, hB1⟩ := hB
  simp only at hA0 hA1 hB0 hB1 ⊢
  have h0 := h.nonneg i
  have heta := h.eta
  by_cases hf : T.κ i j < a ∧ T.κ i j < b'
  · obtain ⟨h1, h2⟩ := hf
    have h3 : T.Fst i j := by
      rcases T.fst_or ⟨h1.trans_le hA1, h2.trans_le hB1⟩ with h3 | h3
      · exact h3
      · exact (hAB (T.lt_of_fst h3 (by rw [T.symm]; exact h2) (by rw [T.symm]; exact h1))).elim
    have e1 := h.early h3 h1 hA1 fun q hq hk r r' hr hr' hn hlt => by
      refine hg q hq r r' ((T.pos i j).le.trans hr.le) hr' hn hlt fun h4 => ?_
      have h5 : T.Fst q j := (T.fst_left hk).1 h3
      have h6 : T.κ q j = T.κ i j := by
        rw [T.symm q j, T.iso (i := j) (j := i) (k := q) (by rw [T.symm j i]; exact hk), T.symm]
      exact T.lt_asymm h4 (T.lt_of_fst h5 (by rw [h6]; linarith) (by rw [h6]; exact h2))
    have e2 := h.late (j := j) (i := i) (by rw [T.symm]; exact h2) hB1 fun q hq hk r r' hr hn hq' hb => by
      rw [T.symm j i] at hk hr
      refine hg q hq r r' ((T.pos i j).le.trans hr.le) (hq'.trans (T.le' _ _)) hn ?_ ?_
      · have e := T.iso hk
        exact T.not_lt_of_fst ((T.fst_right hk).1 h3) (by rw [e]; exact h1) (by rw [e]; exact hr)
      · rw [← T.lt_congr' hq', T.lt_same hB1]; linarith
    have e3 : P j (T.κ j i) = P i (T.κ i j) := by rw [T.symm j i]; exact (h.congr i j _ le_rfl).symm
    rw [e3] at e2
    rw [dist_comm] at e2
    linarith [dist_triangle (P i a) (P i (T.κ i j)) (P j b')]
  · -- one branch
    have hor : a ≤ T.κ i j ∨ b' ≤ T.κ i j := by
      by_contra! h'; exact hf h'
    have hab : a ≤ b' := by
      by_contra! h'
      exact hAB (Or.inl ⟨by rw [T.symm]; exact hor.symm, h'⟩)
    have ha : a ≤ T.κ i j := by rcases hor with h1 | h1 <;> linarith
    rw [h.congr i j a ha]
    obtain ⟨f, hf, hmax, hsm⟩ := h.small j
    have hgap : ∀ m, a ≤ m → m ≤ b' → m ≤ T.κ j f → m - a ≤ η := by
      intro m h1 h2 h3
      by_contra! h4
      refine hg f hf a m hA0 (h3.trans (T.le' _ _)) h4.le ?_ ?_
      · rw [T.lt_congr' ha, T.lt_congr' (h1.trans h3)]
        exact T.lt_irrefl _
      · rw [← T.lt_congr' h3, T.lt_same hB1]; linarith
    rcases le_or_gt (T.κ j f) a with h1 | h1
    · have h2 := hsm a h1 (hab.trans hB1)
      have h3 := hsm b' (h1.trans hab) hB1
      linarith [dist_triangle_right (P j a) (P j b') (P j (T.κ j f))]
    · set m := min b' (T.κ j f) with hm
      have ham : a ≤ m := le_min hab h1.le
      have h3 := h.osc f hf a m hA0 ham ((min_le_right _ _).trans (T.le' _ _)) (hgap m ham (min_le_left _ _) (min_le_right _ _))
      rw [← h.congr j f a h1.le, ← h.congr j f m (min_le_right _ _)] at h3
      have h4 : dist (P j b') (P j m) ≤ ε := by
        rcases le_total b' (T.κ j f) with h5 | h5
        · rw [hm, min_eq_left h5, dist_self]; exact h0
        · rw [hm, min_eq_right h5]; exact hsm b' h5 hB1
      rw [dist_comm] at h4
      linarith [dist_triangle (P j a) (P j m) (P j b')]

end Twig
end IGBlueprint.Lib.N51_3Fin
