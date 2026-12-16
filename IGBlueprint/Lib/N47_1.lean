import IGBlueprint.Geometry

set_option autoImplicit false
noncomputable section

open Set Filter Topology

/-! Helpers for node 47.1: successive first-hit lists. The definitions `req`, `finish`,
`small` and `testsOf` restate `HitBook.requests`, `HitBook.finish`, `HitBook.small` and
`HitBook.tests` with identical bodies, generic in the alphabet of test names. -/

namespace IGBlueprint.Lib.N47

open IGBlueprint

variable {ι : Type}

/-- Successive first hits, as `HitBook.requests`. -/
def req (T : ι → Set ℂ) (X : ℝ → ℂ) (a b : ℝ) : List (ι × ℝ) → Prop
  | [] => a ≤ b
  | (i,t)::l => a < t ∧ IsLeast {s ∈ Icc a b | X s ∈ T i} t ∧ req T X t b l

/-- As `HitBook.finish`. -/
def finish (a : ℝ) (l : List (ι × ℝ)) := (l.getLast?.map Prod.snd).getD a

/-- As `HitBook.small`. -/
def small (X : ℝ → ℂ) (a b ε : ℝ) (l : List (ι × ℝ)) :=
  let E := insert a (insert b ((Prod.snd) '' {e | e ∈ l}))
  ∀ s ∈ E, ∀ t ∈ E, s < t → Disjoint E (Ioo s t) →
    t-s < ε ∧ ∀ u ∈ Icc s t, ∀ v ∈ Icc s t, dist (X u) (X v) < ε

/-- Successive time steps below `δ`. -/
def steps (δ : ℝ) : ℝ → List (ι × ℝ) → Prop
  | _, [] => True
  | a, (_,v)::l => v - a < δ ∧ steps δ v l

theorem finish_nil (a : ℝ) : finish a ([] : List (ι × ℝ)) = a := rfl

theorem finish_indep {l : List (ι × ℝ)} (h : l ≠ []) (a b : ℝ) : finish a l = finish b l := by
  simp [finish, List.getLast?_eq_getLast h]

theorem finish_cons (a : ℝ) (e : ι × ℝ) (l : List (ι × ℝ)) :
    finish a (e :: l) = finish e.2 l := by
  cases l with
  | nil => simp [finish]
  | cons e' l' =>
    simp only [finish, List.getLast?_cons_cons]
    exact finish_indep (List.cons_ne_nil _ _) a e.2

theorem finish_append_single (a : ℝ) (l : List (ι × ℝ)) (e : ι × ℝ) :
    finish a (l ++ [e]) = e.2 := by
  simp [finish]

variable {T : ι → Set ℂ} {X : ℝ → ℂ}

theorem req_le {a b : ℝ} {l : List (ι × ℝ)} (h : req T X a b l) : a ≤ b := by
  induction l generalizing a with
  | nil => exact h
  | cons e l ih =>
    obtain ⟨i, t⟩ := e
    obtain ⟨h1, -, h3⟩ := h
    exact le_trans h1.le (ih h3)

theorem finish_le {a b : ℝ} {l : List (ι × ℝ)} (h : req T X a b l) : finish a l ≤ b := by
  induction l generalizing a with
  | nil => exact h
  | cons e l ih =>
    obtain ⟨i, t⟩ := e
    obtain ⟨-, -, h3⟩ := h
    rw [finish_cons]; exact ih h3

theorem le_finish {a b : ℝ} {l : List (ι × ℝ)} (h : req T X a b l) : a ≤ finish a l := by
  induction l generalizing a with
  | nil => exact le_rfl
  | cons e l ih =>
    obtain ⟨i, t⟩ := e
    obtain ⟨h1, -, h3⟩ := h
    rw [finish_cons]; exact le_trans h1.le (ih h3)

theorem req_times {a b : ℝ} {l : List (ι × ℝ)} (h : req T X a b l) :
    ∀ e ∈ l, a < e.2 ∧ e.2 ≤ b := by
  induction l generalizing a with
  | nil => simp
  | cons e l ih =>
    obtain ⟨i, t⟩ := e
    obtain ⟨h1, -, h3⟩ := h
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨h1, req_le h3⟩
    · have := ih h3 e he
      exact ⟨lt_trans h1 this.1, this.2⟩

theorem req_congr {Y : ℝ → ℂ} {b : ℝ} (l : List (ι × ℝ)) :
    ∀ a, EqOn X Y (Icc a b) → (req T X a b l ↔ req T Y a b l) := by
  induction l with
  | nil => intro a _; exact Iff.rfl
  | cons e l ih =>
    obtain ⟨i, t⟩ := e
    intro a hXY
    have hset : {s ∈ Icc a b | X s ∈ T i} = {s ∈ Icc a b | Y s ∈ T i} := by
      ext s
      constructor
      · rintro ⟨hs, h⟩; exact ⟨hs, hXY hs ▸ h⟩
      · rintro ⟨hs, h⟩; exact ⟨hs, (hXY hs).symm ▸ h⟩
    show (a < t ∧ IsLeast {s ∈ Icc a b | X s ∈ T i} t ∧ req T X t b l) ↔
      (a < t ∧ IsLeast {s ∈ Icc a b | Y s ∈ T i} t ∧ req T Y t b l)
    rw [hset]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, h2, (ih t (hXY.mono (Icc_subset_Icc h1.le le_rfl))).mp h3⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, h2, (ih t (hXY.mono (Icc_subset_Icc h1.le le_rfl))).mpr h3⟩

theorem req_mono {a b c : ℝ} {l : List (ι × ℝ)} (h : req T X a b l) (hbc : b ≤ c) :
    req T X a c l := by
  induction l generalizing a with
  | nil => exact le_trans (show a ≤ b from h) hbc
  | cons e l ih =>
    obtain ⟨i, t⟩ := e
    obtain ⟨h1, h2, h3⟩ := h
    have htb : t ≤ b := req_le h3
    refine ⟨h1, ⟨⟨⟨h2.1.1.1, le_trans htb hbc⟩, h2.1.2⟩, ?_⟩, ih h3⟩
    rintro x ⟨⟨hx1, hx2⟩, hx3⟩
    by_cases hxb : x ≤ b
    · exact h2.2 ⟨⟨hx1, hxb⟩, hx3⟩
    · push_neg at hxb; linarith

theorem req_append {a b : ℝ} (h k : List (ι × ℝ)) :
    req T X a b (h ++ k) ↔ req T X a b h ∧ req T X (finish a h) b k := by
  induction h generalizing a with
  | nil => exact ⟨fun hk => ⟨req_le hk, hk⟩, fun hk => hk.2⟩
  | cons e h ih =>
    obtain ⟨j, w⟩ := e
    rw [finish_cons]
    show (a < w ∧ _ ∧ req T X w b (h ++ k)) ↔ (a < w ∧ _ ∧ req T X w b h) ∧ _
    rw [ih]
    tauto

theorem steps_append_single {δ a : ℝ} (l : List (ι × ℝ)) (i : ι) (v : ℝ) :
    steps δ a (l ++ [(i, v)]) ↔ steps δ a l ∧ v - finish a l < δ := by
  induction l generalizing a with
  | nil => simp [steps, finish]
  | cons e l ih =>
    obtain ⟨j, w⟩ := e
    rw [finish_cons]
    show (w - a < δ ∧ steps δ w (l ++ [(i, v)])) ↔ (w - a < δ ∧ steps δ w l) ∧ _
    rw [ih]
    tauto

theorem times_cons (e : ι × ℝ) (l : List (ι × ℝ)) :
    (Prod.snd '' {x | x ∈ e :: l}) = insert e.2 (Prod.snd '' {x | x ∈ l}) := by
  ext y
  simp only [mem_image, mem_setOf_eq, List.mem_cons, mem_insert_iff]
  constructor
  · rintro ⟨x, rfl | hx, rfl⟩
    · left; rfl
    · right; exact ⟨x, hx, rfl⟩
  · rintro (rfl | ⟨x, hx, rfl⟩)
    · exact ⟨e, Or.inl rfl, rfl⟩
    · exact ⟨x, Or.inr hx, rfl⟩

theorem next_point {δ t : ℝ} (l : List (ι × ℝ)) :
    ∀ p, req T X p t l → steps δ p l → t - finish p l < δ →
      ∀ x ∈ insert p (Prod.snd '' {e | e ∈ l}), x < t →
        ∃ y ∈ insert t (Prod.snd '' {e | e ∈ l}), x < y ∧ y < x + δ := by
  induction l with
  | nil =>
    intro p _ _ hfin x hx hxt
    have : x = p := by simpa using hx
    subst this
    exact ⟨t, mem_insert _ _, hxt, by rw [finish_nil] at hfin; linarith⟩
  | cons e l ih =>
    obtain ⟨i, v⟩ := e
    intro p hreq hsteps hfin x hx hxt
    obtain ⟨h1, -, h3⟩ := hreq
    obtain ⟨s1, s2⟩ := hsteps
    rw [finish_cons] at hfin
    rw [times_cons] at hx ⊢
    rcases hx with rfl | hx
    · exact ⟨v, mem_insert_of_mem _ (mem_insert _ _), h1, by linarith⟩
    · obtain ⟨y, hy, hxy⟩ := ih v h3 s2 hfin x hx hxt
      refine ⟨y, ?_, hxy⟩
      rcases hy with rfl | hy
      · exact mem_insert _ _
      · exact mem_insert_of_mem _ (mem_insert_of_mem _ hy)

/-- Dense first-hit lists from a separating family of closed tests. -/
theorem dense_lists (X : ℝ → ℂ) (a b : ℝ) (hc : ContinuousOn X (Icc a b))
    (hT : ∀ i, IsClosed (T i))
    (htest : ∀ p q, a ≤ p → p < q → q ≤ b → ∃ i, X p ∉ T i ∧ ∃ u ∈ Ioc p q, X u ∈ T i)
    (s t : ℝ) (hs : a ≤ s) (hst : s < t) (ht : t ≤ b) (ε : ℝ) (hε : 0 < ε) :
    ∃ l : List (ι × ℝ), req T X s t l ∧ small X s t ε l ∧ t - finish s l < ε := by
  obtain ⟨δ, hδ, hU⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hc) ε hε
  set δ' := min δ ε with hδ'
  have hδ'0 : 0 < δ' := lt_min hδ hε
  let A : Set ℝ := {p | ∃ l : List (ι × ℝ), req T X s t l ∧ finish s l = p ∧ steps δ' s l}
  have hA0 : s ∈ A := ⟨[], hst.le, rfl, trivial⟩
  have hAb : ∀ p ∈ A, p ≤ t := by
    rintro p ⟨l, hl, rfl, -⟩
    exact finish_le hl
  have hAbdd : BddAbove A := ⟨t, hAb⟩
  have key : ∃ p ∈ A, t - δ' < p := by
    by_contra hcon
    push_neg at hcon
    have hm : sSup A ≤ t - δ' := csSup_le ⟨s, hA0⟩ hcon
    have hsm : s ≤ sSup A := le_csSup hAbdd hA0
    set m := sSup A with hmdef
    set q := min t (m + δ'/2) with hqdef
    have hmq : m < q := lt_min (by linarith) (by linarith)
    have hqt : q ≤ t := min_le_left _ _
    obtain ⟨i, hmi, u, ⟨hu1, hu2⟩, hui⟩ := htest m q (by linarith) hmq (le_trans hqt ht)
    have hmab : m ∈ Icc a b := ⟨by linarith, by linarith⟩
    obtain ⟨η, hη, hη'⟩ : ∃ η > 0, ∀ x ∈ Icc a b, dist x m < η → X x ∉ T i := by
      have hopen : (T i)ᶜ ∈ 𝓝 (X m) := (hT i).isOpen_compl.mem_nhds hmi
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hopen
      obtain ⟨η, hη, h⟩ := Metric.continuousWithinAt_iff.mp (hc m hmab) r hr
      exact ⟨η, hη, fun x hx hxm => hball (h hx hxm)⟩
    have hμ : 0 < min η (δ'/2) := lt_min hη (half_pos hδ'0)
    obtain ⟨p, ⟨l, hl, hlp, hls⟩, hp⟩ :=
      exists_lt_of_lt_csSup ⟨s, hA0⟩ (show m - min η (δ'/2) < m by linarith)
    have hpm : p ≤ m := le_csSup hAbdd ⟨l, hl, hlp, hls⟩
    have hsp : s ≤ p := hlp ▸ le_finish hl
    let S : Set ℝ := {x ∈ Icc p t | X x ∈ T i}
    have huS : u ∈ S := ⟨⟨by linarith, le_trans hu2 hqt⟩, hui⟩
    have hSc : IsClosed S := by
      have : ContinuousOn X (Icc p t) := hc.mono (Icc_subset_Icc (by linarith) ht)
      exact this.preimage_isClosed_of_isClosed isClosed_Icc (hT i)
    have hSb : BddBelow S := ⟨p, fun x hx => hx.1.1⟩
    have hv : IsLeast S (sInf S) := ⟨hSc.csInf_mem ⟨u, huS⟩ hSb, fun x hx => csInf_le hSb hx⟩
    have hvu : sInf S ≤ u := csInf_le hSb huS
    have hv1 := hv.1
    have hmv : m < sInf S := by
      by_contra hle
      push_neg at hle
      apply hη' (sInf S) ⟨by linarith [hv1.1.1], by linarith [hv1.1.2]⟩ _ hv1.2
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hv1.1.1, min_le_left η (δ'/2)]
    have hvA : sInf S ∈ A := by
      refine ⟨l ++ [(i, sInf S)], ?_, finish_append_single _ _ _, ?_⟩
      · rw [req_append]
        refine ⟨hl, ?_⟩
        rw [hlp]
        exact ⟨by linarith, hv, hv1.1.2⟩
      · rw [steps_append_single]
        refine ⟨hls, ?_⟩
        rw [hlp]
        have : u ≤ m + δ'/2 := le_trans hu2 (min_le_right _ _)
        linarith [min_le_right η (δ'/2)]
    have := le_csSup hAbdd hvA
    linarith
  obtain ⟨p, ⟨l, hl, hlp, hls⟩, hp⟩ := key
  refine ⟨l, hl, ?_, by rw [hlp]; linarith [min_le_right δ ε]⟩
  have hfin : t - finish s l < δ' := by rw [hlp]; linarith
  intro x hx y hy hxy hdisj
  have hE : ∀ z ∈ insert s (insert t ((Prod.snd) '' {e | e ∈ l})), s ≤ z ∧ z ≤ t := by
    rintro z (rfl | rfl | ⟨e, he, rfl⟩)
    · exact ⟨le_rfl, hst.le⟩
    · exact ⟨hst.le, le_rfl⟩
    · have := req_times hl e he; exact ⟨this.1.le, this.2⟩
  have hxt : x < t := lt_of_lt_of_le hxy (hE y hy).2
  have hx' : x ∈ insert s ((Prod.snd) '' {e | e ∈ l}) := by
    rcases hx with rfl | rfl | h
    · exact mem_insert _ _
    · exact absurd hxt (lt_irrefl _)
    · exact mem_insert_of_mem _ h
  obtain ⟨z, hz, hxz, hzx⟩ := next_point l s hl hls hfin x hx' hxt
  have hzE : z ∈ insert s (insert t ((Prod.snd) '' {e | e ∈ l})) := mem_insert_of_mem _ hz
  have hyz : y ≤ z := by
    by_contra h
    push_neg at h
    exact Set.disjoint_left.mp hdisj hzE ⟨hxz, h⟩
  have hgap : y - x < δ' := by linarith
  refine ⟨lt_of_lt_of_le hgap (min_le_right _ _), ?_⟩
  intro u hu v hv
  have hxs := (hE x hx).1
  have hyt := (hE y hy).2
  refine hU u ⟨by linarith [hu.1], by linarith [hu.2]⟩ v ⟨by linarith [hv.1], by linarith [hv.2]⟩ ?_
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [hu.1, hu.2, hv.1, hv.2, min_le_left δ ε]

/-- Implementing a pending list from the start of the walk. -/
theorem implements_of (X : ℝ → ℂ) (a b : ℝ) (hc : ContinuousOn X (Icc a b))
    (hT : ∀ i, IsClosed (T i))
    (htest : ∀ p q, a ≤ p → p < q → q ≤ b → ∃ i, X p ∉ T i ∧ ∃ u ∈ Ioc p q, X u ∈ T i) :
    ∀ s t, a ≤ s → s < t → t ≤ b → ∀ (i : ι) v l,
      req T X s t ((i,v)::l) →
        ∃ h : List (ι × ℝ), finish a h ∈ Ioo s v ∧ req T X a b (h ++ (i,v)::l) := by
  intro s t has hst htb i v l hreq
  obtain ⟨hsv, hleast, hrest⟩ := hreq
  have hvt : v ≤ t := hleast.1.1.2
  set w := (s + v) / 2 with hw
  have hsw : s < w := by linarith
  have hwv : w < v := by linarith
  obtain ⟨h, hh, -, hfin⟩ :=
    dense_lists (T := T) X a b hc hT htest a w le_rfl (by linarith) (by linarith) (w - s)
      (by linarith)
  have hfw : finish a h ≤ w := finish_le hh
  have hsf : s < finish a h := by linarith
  refine ⟨h, ⟨hsf, by linarith⟩, ?_⟩
  rw [req_append]
  refine ⟨req_mono hh (by linarith), by linarith, ⟨⟨⟨by linarith, by linarith⟩, hleast.1.2⟩, ?_⟩,
    req_mono hrest htb⟩
  rintro x ⟨⟨hx1, hx2⟩, hx3⟩
  by_contra hxv
  push_neg at hxv
  have := hleast.2 ⟨⟨by linarith, by linarith⟩, hx3⟩
  linarith

/-! ### The concrete tests -/

/-- As `HitBook.tests`. -/
def testsOf (bd : ℕ → ℂ) : (ℚ × ℚ × ℚ) ⊕ ℕ → Set ℂ
  | .inl q =>
    let x := (q.1 : ℂ) + (q.2.1 : ℂ)*Complex.I
    if 0 < q.2.2 ∧ ‖x‖ + q.2.2 < 1 then Metric.closedBall x q.2.2 else ∅
  | .inr j => {bd j}

theorem disk_test (bd : ℕ → ℂ) (y z : ℂ) (hy : ‖y‖ < 1) (hyz : y ≠ z) :
    ∃ i, y ∈ testsOf bd i ∧ z ∉ testsOf bd i := by
  set ρ := min (1 - ‖y‖) ‖y - z‖ with hρdef
  have hρ : 0 < ρ := lt_min (by linarith) (norm_pos_iff.mpr (sub_ne_zero.mpr hyz))
  obtain ⟨r, hr0, hr⟩ := exists_rat_btwn (show (0:ℝ) < ρ/3 by linarith)
  obtain ⟨x1, hx1a, hx1b⟩ := exists_rat_btwn (show y.re - r/2 < y.re + r/2 by linarith)
  obtain ⟨x2, hx2a, hx2b⟩ := exists_rat_btwn (show y.im - r/2 < y.im + r/2 by linarith)
  set x : ℂ := ((x1 : ℚ) : ℂ) + ((x2 : ℚ) : ℂ) * Complex.I with hxdef
  have hxy : ‖y - x‖ < r := by
    have h0 := Complex.norm_le_abs_re_add_abs_im (y - x)
    have h1 : (y - x).re = y.re - x1 := by simp [hxdef]
    have h2 : (y - x).im = y.im - x2 := by simp [hxdef]
    rw [h1, h2] at h0
    have e1 : |y.re - x1| < r/2 := abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
    have e2 : |y.im - x2| < r/2 := abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
    linarith
  have hρ1 : ρ ≤ 1 - ‖y‖ := min_le_left _ _
  have hρ2 : ρ ≤ ‖y - z‖ := min_le_right _ _
  have hxn : ‖x‖ + (r : ℝ) < 1 := by
    have : ‖x‖ ≤ ‖y‖ + ‖y - x‖ := by
      have := norm_sub_norm_le x y
      rw [norm_sub_rev] at this
      linarith
    linarith
  have hcond : 0 < r ∧ ‖x‖ + (r : ℝ) < 1 := ⟨by exact_mod_cast hr0, hxn⟩
  refine ⟨.inl (x1, x2, r), ?_, ?_⟩
  · simp only [testsOf]
    rw [if_pos hcond]
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact hxy.le
  · simp only [testsOf]
    rw [if_pos hcond]
    rw [Metric.mem_closedBall, dist_eq_norm, not_le]
    have : ‖y - z‖ ≤ ‖y - x‖ + ‖z - x‖ := by
      have := norm_sub_le_norm_sub_add_norm_sub y x z
      rw [norm_sub_rev x z] at this
      exact this
    linarith

theorem circle_injective {z0 y1 y2 : ℂ} (hz0 : ‖z0‖ = 1) (h1 : ‖y1‖ = 1) (h2 : ‖y2‖ = 1)
    (r1 : 0 < (y1 * (starRingEnd ℂ) z0).re) (r2 : 0 < (y2 * (starRingEnd ℂ) z0).re)
    (him : (y1 * (starRingEnd ℂ) z0).im = (y2 * (starRingEnd ℂ) z0).im) : y1 = y2 := by
  set k1 := y1 * (starRingEnd ℂ) z0
  set k2 := y2 * (starRingEnd ℂ) z0
  have hn1 : ‖k1‖ = 1 := by simp [k1, h1, hz0]
  have hn2 : ‖k2‖ = 1 := by simp [k2, h2, hz0]
  have q1 : k1.re ^ 2 + k1.im ^ 2 = 1 := by
    have := Complex.sq_norm k1
    rw [hn1, Complex.normSq_apply] at this
    nlinarith
  have q2 : k2.re ^ 2 + k2.im ^ 2 = 1 := by
    have := Complex.sq_norm k2
    rw [hn2, Complex.normSq_apply] at this
    nlinarith
  have hre : k1.re = k2.re := by
    have : k1.re ^ 2 = k2.re ^ 2 := by rw [him] at q1; linarith
    exact (pow_left_inj₀ r1.le r2.le two_ne_zero).mp this
  have hk : k1 = k2 := Complex.ext hre him
  have hzz : (starRingEnd ℂ) z0 * z0 = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz0]; norm_num
  calc y1 = k1 * z0 := by simp only [k1]; rw [mul_assoc, hzz, mul_one]
    _ = k2 * z0 := by rw [hk]
    _ = y2 := by simp only [k2]; rw [mul_assoc, hzz, mul_one]

theorem re_pos_of_near {z0 y : ℂ} (hz0 : ‖z0‖ = 1) (hy : ‖y - z0‖ < 1/2) :
    1/2 < (y * (starRingEnd ℂ) z0).re := by
  have hzz : z0 * (starRingEnd ℂ) z0 = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz0]; norm_num
  have heq : y * (starRingEnd ℂ) z0 - 1 = (y - z0) * (starRingEnd ℂ) z0 := by
    rw [sub_mul, hzz]
  have hn : ‖y * (starRingEnd ℂ) z0 - 1‖ < 1/2 := by
    rw [heq, norm_mul, Complex.norm_conj, hz0, mul_one]; exact hy
  have := Complex.abs_re_le_norm (y * (starRingEnd ℂ) z0 - 1)
  rw [Complex.sub_re, Complex.one_re] at this
  have := (abs_lt.mp (lt_of_le_of_lt this hn)).1
  linarith

theorem circle_test (bd : ℕ → ℂ) (hbd : range bd ⊆ circle) (hdense : circle ⊆ closure (range bd))
    (X : ℝ → ℂ) (w1 w : ℝ) (hw : w1 < w) (hc : ContinuousOn X (Icc w1 w))
    (hcirc : ∀ u ∈ Icc w1 w, ‖X u‖ = 1) (hnear : ∀ u ∈ Icc w1 w, ‖X u - X w‖ < 1/2)
    (hnt : (X '' Icc w1 w).Nontrivial) : ∃ j, ∃ u ∈ Icc w1 w, X u = bd j := by
  set z0 := X w with hz0def
  have hwJ : w ∈ Icc w1 w := ⟨hw.le, le_rfl⟩
  have hz0 : ‖z0‖ = 1 := hcirc w hwJ
  set K : ℂ → ℂ := fun y => y * (starRingEnd ℂ) z0 with hK
  have hzz : z0 * (starRingEnd ℂ) z0 = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz0]; norm_num
  let h : ℝ → ℝ := fun u => (K (X u)).im
  have hcont : ContinuousOn h (Icc w1 w) :=
    Complex.continuous_im.comp_continuousOn (hc.mul continuousOn_const)
  have hre : ∀ u ∈ Icc w1 w, 1/2 < (K (X u)).re := fun u hu => re_pos_of_near hz0 (hnear u hu)
  have hsq : ∀ u ∈ Icc w1 w, (K (X u)).re ^ 2 + (K (X u)).im ^ 2 = 1 := by
    intro u hu
    have hn : ‖K (X u)‖ = 1 := by simp [hK, hcirc u hu, hz0]
    have := Complex.sq_norm (K (X u))
    rw [hn, Complex.normSq_apply] at this
    nlinarith
  obtain ⟨x1, ⟨u1, hu1, rfl⟩, x2, ⟨u2, hu2, rfl⟩, hne⟩ := hnt
  have hhne : h u1 ≠ h u2 := by
    intro heq
    exact hne (circle_injective hz0 (hcirc u1 hu1) (hcirc u2 hu2)
      (by linarith [hre u1 hu1]) (by linarith [hre u2 hu2]) heq)
  obtain ⟨ua, hua, ub, hub, hlt⟩ : ∃ ua ∈ Icc w1 w, ∃ ub ∈ Icc w1 w, h ua < h ub := by
    rcases lt_or_gt_of_ne hhne with hl | hl
    · exact ⟨u1, hu1, u2, hu2, hl⟩
    · exact ⟨u2, hu2, u1, hu1, hl⟩
  set α := h ua
  set β := h ub
  have hbound : ∀ u ∈ Icc w1 w, |h u| < 1 := by
    intro u hu
    have h1 := hsq u hu
    have h2 := hre u hu
    show |(K (X u)).im| < 1
    rw [← sq_lt_one_iff_abs_lt_one]
    nlinarith
  set m := (α + β) / 2 with hm
  have hm1 : m ^ 2 < 1 := by
    have h1 := abs_lt.mp (hbound ua hua)
    have h2 := abs_lt.mp (hbound ub hub)
    rw [sq_lt_one_iff_abs_lt_one, abs_lt]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  set c := Real.sqrt (1 - m ^ 2) with hc'
  have hcpos : 0 < c := Real.sqrt_pos.mpr (by linarith)
  have hcsq : c ^ 2 = 1 - m ^ 2 := Real.sq_sqrt (by linarith)
  set ystar : ℂ := ((c : ℂ) + (m : ℂ) * Complex.I) * z0 with hystar
  have hKy : K ystar = (c : ℂ) + (m : ℂ) * Complex.I := by
    simp only [hK, hystar]; rw [mul_assoc, hzz, mul_one]
  have hystar_n : ‖ystar‖ = 1 := by
    rw [hystar, norm_mul, hz0, mul_one]
    have : ‖(c : ℂ) + (m : ℂ) * Complex.I‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp; nlinarith
    nlinarith [norm_nonneg ((c : ℂ) + (m : ℂ) * Complex.I)]
  have hycirc : ystar ∈ circle := by
    show ystar ∈ Metric.sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm]; exact hystar_n
  set ε0 := min ((β - α) / 2) c with hε0
  have hε0pos : 0 < ε0 := lt_min (by linarith) hcpos
  obtain ⟨b0, ⟨j, rfl⟩, hb⟩ := Metric.mem_closure_iff.mp (hdense hycirc) ε0 hε0pos
  have hbcirc : ‖bd j‖ = 1 := by
    have := hbd ⟨j, rfl⟩
    exact mem_sphere_zero_iff_norm.mp this
  have hdiff : ‖K (bd j) - K ystar‖ < ε0 := by
    have : K (bd j) - K ystar = (bd j - ystar) * (starRingEnd ℂ) z0 := by
      simp only [hK]; ring
    rw [this, norm_mul, Complex.norm_conj, hz0, mul_one, ← dist_eq_norm, dist_comm]
    exact hb
  rw [hKy] at hdiff
  have him : |(K (bd j)).im - m| < ε0 := by
    have := Complex.abs_im_le_norm (K (bd j) - K ystar)
    rw [Complex.sub_im, hKy] at this
    simp at this
    linarith
  have hreb : 0 < (K (bd j)).re := by
    have := Complex.abs_re_le_norm (K (bd j) - K ystar)
    rw [Complex.sub_re, hKy] at this
    simp at this
    have := (abs_lt.mp (lt_of_le_of_lt this hdiff)).1
    have : ε0 ≤ c := by rw [hε0]; exact min_le_right _ _
    linarith
  have hin : (K (bd j)).im ∈ Icc (h ua) (h ub) := by
    rw [abs_lt] at him
    have : ε0 ≤ (β - α) / 2 := by rw [hε0]; exact min_le_left _ _
    constructor <;> linarith
  have hsub : Icc w1 w ⊆ Icc w1 w := le_rfl
  obtain ⟨u, hu, hhu⟩ := isPreconnected_Icc.intermediate_value hua hub hcont hin
  refine ⟨j, u, hu, ?_⟩
  exact circle_injective hz0 (hcirc u hu) hbcirc (by linarith [hre u hu]) hreb hhu

/-- A test missing the value at `p` and hit in `(p,q]`. -/
theorem exists_test (bd : ℕ → ℂ) (hbd : range bd ⊆ circle)
    (hdense : circle ⊆ closure (range bd)) (X : ℝ → ℂ) (a b : ℝ)
    (hc : ContinuousOn X (Icc a b)) (hmap : MapsTo X (Icc a b) (closure D))
    (hnt : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s < t → (X '' Icc s t).Nontrivial)
    (p q : ℝ) (hp : a ≤ p) (hpq : p < q) (hq : q ≤ b) :
    ∃ i, X p ∉ testsOf bd i ∧ ∃ u ∈ Ioc p q, X u ∈ testsOf bd i := by
  have hcl : closure D = Metric.closedBall (0 : ℂ) 1 := closure_ball (0 : ℂ) one_ne_zero
  have hle : ∀ u ∈ Icc a b, ‖X u‖ ≤ 1 := by
    intro u hu
    have := hmap hu
    rw [hcl, mem_closedBall_zero_iff] at this
    exact this
  have hIoc : ∀ u ∈ Ioc p q, u ∈ Icc a b := fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩
  obtain ⟨w, hwI, hwp⟩ : ∃ w ∈ Ioc p q, X w ≠ X p := by
    obtain ⟨x1, ⟨u1, hu1, rfl⟩, x2, ⟨u2, hu2, rfl⟩, hne⟩ :=
      hnt p ⟨hp, by linarith⟩ q ⟨by linarith, hq⟩ hpq
    have key : ∀ u ∈ Icc p q, X u ≠ X p → ∃ w ∈ Ioc p q, X w ≠ X p := by
      intro u hu hne'
      refine ⟨u, ⟨lt_of_le_of_ne hu.1 ?_, hu.2⟩, hne'⟩
      rintro rfl; exact hne' rfl
    by_cases h1 : X u1 = X p
    · exact key u2 hu2 (fun h2 => hne (h1.trans h2.symm))
    · exact key u1 hu1 h1
  by_cases hA : ∃ u ∈ Ioc p q, ‖X u‖ < 1 ∧ X u ≠ X p
  · obtain ⟨u, hu, hu1, hu2⟩ := hA
    obtain ⟨i, hi1, hi2⟩ := disk_test bd (X u) (X p) hu1 hu2
    exact ⟨i, hi2, u, hu, hi1⟩
  push_neg at hA
  have hone : ∀ u ∈ Ioc p q, X u ≠ X p → ‖X u‖ = 1 := by
    intro u hu hne
    by_contra h
    exact hne (hA u hu (lt_of_le_of_ne (hle u (hIoc u hu)) h))
  set κ := min (1/2 : ℝ) ‖X w - X p‖ with hκ
  have hκpos : 0 < κ := lt_min (by norm_num) (norm_pos_iff.mpr (sub_ne_zero.mpr hwp))
  obtain ⟨η, hη, hηc⟩ := Metric.continuousWithinAt_iff.mp (hc w (hIoc w hwI)) κ hκpos
  set w1 := max (w - η/2) ((p + w)/2) with hw1
  have hw1w : w1 < w := max_lt (by linarith) (by linarith [hwI.1])
  have hpw1 : p < w1 := lt_of_lt_of_le (by linarith [hwI.1]) (le_max_right _ _)
  have hJ : ∀ u ∈ Icc w1 w, u ∈ Ioc p q := fun u hu =>
    ⟨lt_of_lt_of_le hpw1 hu.1, le_trans hu.2 hwI.2⟩
  have hnearκ : ∀ u ∈ Icc w1 w, ‖X u - X w‖ < κ := by
    intro u hu
    rw [← dist_eq_norm]
    apply hηc (hIoc u (hJ u hu))
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hu.1, hu.2, le_max_left (w - η/2) ((p + w)/2)]
  have hneJ : ∀ u ∈ Icc w1 w, X u ≠ X p := by
    intro u hu heq
    have := hnearκ u hu
    rw [heq, norm_sub_rev] at this
    linarith [min_le_right (1/2 : ℝ) ‖X w - X p‖]
  obtain ⟨j, u, hu, hXu⟩ := circle_test bd hbd hdense X w1 w hw1w
    (hc.mono fun u hu => hIoc u (hJ u hu))
    (fun u hu => hone u (hJ u hu) (hneJ u hu))
    (fun u hu => lt_of_lt_of_le (hnearκ u hu) (min_le_left _ _))
    (hnt w1 (hIoc w1 (hJ w1 ⟨le_rfl, hw1w.le⟩)) w (hIoc w hwI) hw1w)
  refine ⟨.inr j, ?_, u, hJ u hu, ?_⟩
  · show X p ∉ ({bd j} : Set ℂ)
    rw [mem_singleton_iff, ← hXu]
    exact fun h => hneJ u hu h.symm
  · show X u ∈ ({bd j} : Set ℂ)
    exact hXu

end IGBlueprint.Lib.N47
