import IGBlueprint.Lib.NoCrossEnd
import IGBlueprint.Lib.NoCrossTrans

/-!
# No crossing after a contact: the root

`first_half` is the theorem for a later time of `y`; the other half is the same with the two lines exchanged.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.NoCross

variable {P β c : ℝ} {x y : ℝ → ℂ} {S Sx Sy : ℝ → ℝ → ℝ} {s0 t0 : ℝ} {e0 : Side} {D0 : ℤ}

theorem first_half (h : Lines P β c x y Sx Sy) (h0 : Start P c x y Sx Sy s0 t0 e0 D0) {n : ℤ} (hn : Adm β n) {s t : ℝ}
    {e : Side} (hs : 0 < s) (ht : t0 < t) (hst : deck n (x s) = y t) : ¬Crs (up n x) y s t e := by
  intro hC
  obtain ⟨m, s1, t1, e1, D1, h1⟩ := first_event h h0 hn hs ht hst hC
  by_cases hm : m = 0
  · subst hm
    exact end_zero h h0 h1
  · exact end_deck h h0 hm h1

theorem start_symm (h : Lines P β c x y Sx Sy) (h0 : Start P c x y Sx Sy s0 t0 e0 D0) :
    Start P (-c) y x Sy Sx t0 s0 e0.opp (-D0) := by
  have hO : Obeys P x y Sx Sy c := by
    have := h.rule 0 (Or.inl rfl)
    simpa [up_zero] using this
  have hT := touch_of h.pos h0.hs h0.ht (h.lx.sec _ h0.hs) (h.ly.sec _ h0.ht) hO h0.meet h0.nb h0.arr h0.pos
  have key : e0.opp.sign * (-c + P * ((-D0 : ℤ) : ℝ)) = e0.sign * (c + P * D0) := by
    rw [opp_sign]; push_cast; ring
  exact ⟨h0.ht, h0.hs, h0.meet.symm, fun hb => h0.nb (bef_symm.2 hb), hT.back, key ▸ h0.pos, key ▸ h0.small⟩

theorem core (h : Lines P β c x y Sx Sy) (h0 : Start P c x y Sx Sy s0 t0 e0 D0) {n : ℤ} (hn : Adm β n) {s t : ℝ}
    {e : Side} (hs : 0 < s) (ht : 0 < t) (hl : s0 < s ∨ t0 < t) (hst : deck n (x s) = y t) :
    ¬Crs (up n x) y s t e := by
  rcases hl with hl | hl
  · intro hC
    have hO := h.rule n hn
    have sa : Sec (up n x) Sx s := sec_up n (h.lx.sec s hs)
    have sb : Sec y Sy t := h.ly.sec t ht
    have hf : ¬Bef (up n x) y s t := crs_fresh hs ht hO hst hC
    have hL : Low (up n x) y s t := by
      have := low_of h (i := (false, n)) (j := (true, 0)) (by simpa using hn) hs ht
        (by have h1 : up n x s = y t := hst
            simpa [cv, up_zero] using h1) (by simpa [cv, up_zero] using hf)
      simpa [cv, up_zero] using this
    have hC' : Crs y (up n x) t s e.opp := crs_swap h.pos hs ht sa sb hO hst hf hL hC
    have hC2 : Crs (up (-n) y) x t s e.opp := by
      have := (crs_up (-n)).2 hC'
      simpa [up_up, up_zero] using this
    have hn' : Adm β (-n) := hn.imp (fun h => by simp [h]) id
    have hst' : deck (-n) (y t) = x s := by
      rw [← hst]; exact congrFun ((up_up n (-n) x).trans (by simp [up_zero])) s
    exact first_half (lines_symm h) (start_symm h h0) hn' ht hl hst' hC2
  · exact first_half h h0 hn hs hl hst

theorem line_up (m : ℤ) (h : Line P β x S) : Line P β (up m x) S where
  cont := h.cont.add continuous_const
  sec s hs := sec_up m (h.sec s hs)
  esc := by
    have : (fun s => |(up m x s).re|) = fun s => |(x s).re| := by
      funext s; simp [up, deck]
    rw [this]; exact h.esc
  rule n hn := by
    have := obeys_up m (h.rule n hn)
    rwa [up_up, add_comm, ← up_up] at this
  nocross n hn s t e hs hst he hC := by
    have he' : deck n (x s) = x t := by
      simp only [deck, up] at he ⊢
      linear_combination he
    refine h.nocross n hn s t e hs hst he' ((crs_up m).1 ?_)
    rwa [up_up, add_comm, ← up_up]

/-- The premises on one line. -/
theorem line_of {A : Passage} {k α : ℝ} (hk : 0 < k) (hk4 : k < 4) (hx : Continuous x)
    (hA : A.pos = fun r => Complex.exp (x r)) (la : ∀ q, 0 < q → A.localArc q) (iA : A.I ⊆ Ioi 0)
    (ex : Tendsto (fun r => |(x r).re|) atTop atTop)
    (h0 : ∀ (s t : ℝ) (e : Side), 0 < s → 0 < t → x s = x t → ¬A.crossesAt A s t e)
    (H : ∀ (m : ℤ) (s t : ℝ), 0 < s → 0 < t → deck m (x s) = x t →
      let Am : Passage := { A with offset := A.offset - fullTurn * α * m }
      (Am.sameIn A s t → Am.matchedIn A k s t ∧ Am.matchedOut A k s t) ∧ (¬Am.sameIn A s t → Am.rule A k s t))
    (hS : 0 ≤ α → A.selfCrossings = ∅) : Line (period k) (fullTurn * α) x (lsec A x) where
  cont := hx
  sec s hs := sec_of hx hA (la s hs)
  esc := ex
  rule m _ := by
    have one : ∀ (n : ℤ) (s t : ℝ), 0 < s → 0 < t → deck n (x s) = x t →
        OneWay (period k) (up n x) x (lsec A x) (lsec A x) (n * (period k + fullTurn * α)) s t := by
      intro n s t hs ht hst
      have := oneWay_of hk hk4 hx hx hA hA la la iA iA hs ht hst (H n s t hs ht hst).1 (H n s t hs ht hst).2
      convert this using 1
      ring
    refine obeys_mk (fun s t hs ht hst => one m s t hs ht hst) fun s t hs ht hst => ?_
    have h' : deck (-m) (x t) = x s := by
      rw [← hst]; exact congrFun ((up_up m (-m) x).trans (by simp [up_zero])) s
    have := oneWay_up m (one (-m) t s ht hs h')
    rw [up_up, neg_add_cancel, up_zero] at this
    convert this using 1
    push_cast; ring
  nocross m hm s t e hs hst he hC := by
    have ht := hs.trans hst
    have hc := (crs_iff hA hA (la s hs) (la t ht) he).2 hC
    rcases hm with rfl | hm
    · exact h0 s t e hs ht (by simpa [deck] using he) hc
    · have h2 : (0 : ℝ) < fullTurn := by unfold fullTurn; positivity
      have := hS (nonneg_of_mul_nonneg_right hm h2)
      have hmem : (s, t) ∈ A.selfCrossings := ⟨⟨e, hc⟩, hst⟩
      rw [this] at hmem
      exact hmem

theorem pos_time {A : Passage} {r : ℝ} (iA : A.I ⊆ Ioi 0) (h : A.localArc r) : 0 < r := by
  obtain ⟨w, hw, hI, -⟩ := h
  exact iA (hI ⟨by linarith, by linarith⟩)

theorem chi_pos_of {k : ℝ} (hk : 0 < k) (hk4 : k < 4) : 0 < chi k := by
  have h0 := Real.sqrt_pos.2 hk
  have h1 : √k < 2 := by
    rw [show (2 : ℝ) = √(2 ^ 2) by rw [Real.sqrt_sq zero_le_two]]
    exact Real.sqrt_lt_sqrt hk.le (by linarith [hk4])
  show 0 < 2 / √k - √k / 2
  have h2 : 1 < 2 / √k := (one_lt_div h0).2 h1
  linarith

/-- `A` and `B` are two paths around the origin, read in the logarithmic plane through `x` and `y`. Near every positive
time each of them is a simple arc, `|Re x|` and `|Re y|` tend to infinity, and neither path visits the start of the other.
Suppose that the local rule of flow lines, with the weight `α` at the origin, holds at every meeting of a lift of `A` with
`B`, and at every meeting of one of the two paths with a lift of itself, that no path crosses itself on one lift, and
that for `0 ≤ α` no path crosses itself at all. Then after a contact with a gap in `(0, π χ]` there is no later crossing
with the same number of turns, and for `0 ≤ α` no later crossing with any number of turns. The meetings may accumulate.
Nothing here is random. -/
def NoCrossLifts : Prop :=
  ∀ (A B : Passage) (x y : ℝ → ℂ) (k α : ℝ), 0 < k → k < 4 →
    Continuous x → Continuous y → A.pos = (fun r => Complex.exp (x r)) → B.pos = (fun r => Complex.exp (y r)) →
    (∀ q, 0 < q → A.localArc q) → (∀ q, 0 < q → B.localArc q) → A.I ⊆ Ioi 0 → B.I ⊆ Ioi 0 →
    Tendsto (fun r => |(x r).re|) atTop atTop → Tendsto (fun r => |(y r).re|) atTop atTop →
    (∀ (s t : ℝ) (e : Side), 0 < s → 0 < t → x s = x t → ¬A.crossesAt A s t e) →
    (∀ (s t : ℝ) (e : Side), 0 < s → 0 < t → y s = y t → ¬B.crossesAt B s t e) →
    (∀ q, B.pos q ≠ A.pos 0) → (∀ q, A.pos q ≠ B.pos 0) →
    (∀ (m : ℤ) (s t : ℝ), 0 < s → 0 < t → deck m (x s) = y t →
      let Am : Passage := { A with offset := A.offset - fullTurn * α * m }
      ((Am.sameIn B s t → Am.matchedIn B k s t ∧ Am.matchedOut B k s t) ∧ (¬Am.sameIn B s t → Am.rule B k s t)) ∧
        ((B.sameIn Am t s → B.matchedIn Am k t s ∧ B.matchedOut Am k t s) ∧
          (¬B.sameIn Am t s → B.rule Am k t s))) →
    (∀ (m : ℤ) (s t : ℝ), 0 < s → 0 < t → deck m (x s) = x t →
      let Am : Passage := { A with offset := A.offset - fullTurn * α * m }
      (Am.sameIn A s t → Am.matchedIn A k s t ∧ Am.matchedOut A k s t) ∧ (¬Am.sameIn A s t → Am.rule A k s t)) →
    (∀ (m : ℤ) (s t : ℝ), 0 < s → 0 < t → deck m (y s) = y t →
      let Bm : Passage := { B with offset := B.offset - fullTurn * α * m }
      (Bm.sameIn B s t → Bm.matchedIn B k s t ∧ Bm.matchedOut B k s t) ∧ (¬Bm.sameIn B s t → Bm.rule B k s t)) →
    (0 ≤ α → A.selfCrossings = ∅ ∧ B.selfCrossings = ∅) →
    ∀ (m : ℤ) (s t : ℝ) (e : Side) (d : ℝ),
      let Am : Passage := { A with offset := A.offset - fullTurn * α * m }
      Am.freshAt B s t → deck m (x s) = y t → Am.signed B k s t e d → e.sign * d ∈ Ioc 0 (π * chi k) →
        ∀ (s' t' : ℝ) (e' : Side) (m' : ℤ), deck m' (x s') = y t' → 0 ≤ α ∨ m' = m → s < s' ∨ t < t' →
          ¬A.crossesAt B s' t' e'

/-- **No crossing after a contact.** The topological step in clause (i) of Theorem 1.7 of Imaginary Geometry IV. -/
theorem noCrossLifts : NoCrossLifts := by
  intro A B x y k α hk hk4 hx hy hA hB la lb iA iB ex ey nx ny sB sA R Rx Ry hS m s t e d Am hfr hst hsg hd s' t' e' m' hst'
    hm hlt hC
  have hchi := chi_pos_of hk hk4
  have hPp : 0 < period k := by unfold period; positivity
  have hs : 0 < s := pos_time iA hsg.1.1
  have ht : 0 < t := pos_time iB hsg.1.2.1
  have hs' : 0 < s' := pos_time iA hC.1.1
  have ht' : 0 < t' := pos_time iB hC.1.2.1
  have LX := line_of (α := α) hk hk4 hx hA la iA ex nx Rx fun h => (hS h).1
  have LY := line_of (α := α) hk hk4 hy hB lb iB ey ny Ry fun h => (hS h).2
  set r := period k + fullTurn * α with hr
  set c := B.offset - A.offset + m * r with hc
  have hL : Lines (period k) (fullTurn * α) c (up m x) y (lsec A x) (lsec B y) := by
    refine ⟨hPp, line_up m LX, LY, fun n _ => ?_, fun n t ht h => ?_, fun n s hs h => ?_⟩
    · rw [up_up]
      refine obeys_mk (fun s t hs ht h => ?_) fun s t hs ht h => ?_
      · have H := (R (m + n) s t hs ht h).1
        have := oneWay_of hk hk4 hx hy hA hB la lb iA iB hs ht h H.1 H.2
        convert this using 1
        rw [hc, hr]; push_cast; ring
      · have H := (R (m + n) s t hs ht h).2
        have h' : deck (-(m + n)) (y t) = x s := by
          rw [← h]; exact congrFun ((up_up (m + n) (-(m + n)) x).trans (by simp only [add_neg_cancel, up_zero])) s
        have := oneWay_of (A := B) (B := { A with offset := A.offset - fullTurn * α * ((m + n : ℤ) : ℝ) }) (o := B.offset)
          hk hk4 hy hx hB hA lb la iB iA ht hs h' H.1 H.2
        have := oneWay_up (m + n) this
        rw [up_up, neg_add_cancel, up_zero] at this
        convert this using 1
        all_goals first | (rw [hc, hr]; push_cast; ring) | rfl
    · refine sB t ?_
      rw [hA, hB]
      simp only [← h, up, exp_deck]
    · refine sA s ?_
      rw [hA, hB]
      simp only [← h, up, exp_deck]
  obtain ⟨D, hD, rfl⟩ := (signed_iff hA hB (la s hs) (lb t ht) hst).1 hsg
  have key : B.offset - (A.offset - fullTurn * α * m) + m * period k + period k * D = c + period k * D := by
    rw [hc, hr]; ring
  rw [key] at hd
  have h0 : Start (period k) c (up m x) y (lsec A x) (lsec B y) s t e D :=
    ⟨hs, ht, hst, arr_nb hst hD, hD, hd.1, by have := hd.2; unfold period; unfold period at this; linarith⟩
  have hm' : Adm (fullTurn * α) (m' - m) := by
    rcases hm with hm | hm
    · exact Or.inr (mul_nonneg (by unfold fullTurn; positivity) hm)
    · exact Or.inl (by simp [hm])
  have he : deck (m' - m) (up m x s') = y t' := by
    rw [← hst']
    exact (congrFun (up_up m (m' - m) x) s').trans (by simp [up])
  refine core hL h0 hm' (e := e') hs' ht' hlt he ?_
  rw [up_up, add_sub_cancel]
  exact (crs_iff hA hB (la s' hs') (lb t' ht') hst').1 hC

end IGBlueprint.NoCross
