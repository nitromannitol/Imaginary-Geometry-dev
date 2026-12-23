import IGBlueprint.Lib.N51_3FinTre
import IGBlueprint.Lib.N51_3FinNea

/-!
# Node 51.3: the order of the tour of the branches

`BTree.twig`: the lengths, the common lengths and the boundary coordinates of the branches satisfy the axioms of `Twig`. `P v ℓ` is the
point of the branch to `v` at the length `ℓ`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N51_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N1_1 (Lc Lc_part Lc_nonneg part_part part_zero_one)
open IGBlueprint.Lib.N36_2Fin (Past isClosed_past past_mono Ends)
open IGBlueprint.Lib.N51_1Fin.Tre (Av closed_trace)

local notation "I" => unitInterval

variable {S : Set Sph} {B : Sph → Curve}

/-- The labels of the branches which are not constant. -/
abbrev Lab (S : Set Sph) := {v : Sph // v ∈ S ∧ v ≠ pt 0}

/-- The length of the common beginning. -/
def com (B : Sph → Curve) (u v : Sph) : ℝ := if u = v then Lc (B u) else Lc ((B u).toSplit half u v)

/-- The point at the length `ℓ`. -/
def at' (B : Sph → Curve) (v : Sph) (ℓ : ℝ) : Sph := (B v).run (ℓ / Lc (B v))

theorem BTree.com_self (v : Sph) : com B v v = Lc (B v) := if_pos rfl

theorem BTree.two' (h : BTree S B) {u v : Lab S} (huv : u ≠ v) : Two (B u) (B v) u v (com B u v) := by
  have : (u : Sph) ≠ v := fun e => huv (Subtype.ext e)
  unfold com; rw [if_neg this]
  exact h.two u.2.1 v.2.1 u.2.2 v.2.2 this

theorem BTree.com_symm (h : BTree S B) (u v : Lab S) : com B u v = com B v u := by
  by_cases e : u = v
  · rw [e]
  · have : (u : Sph) ≠ v := fun e' => e (Subtype.ext e')
    unfold com
    rw [if_neg this, if_neg this.symm, h.split u u.2.1 v v.2.1 u.2.2 v.2.2 this, toSplit_symm]

theorem BTree.len' (h : BTree S B) (v : Lab S) : 0 < Lc (B v) := h.len v.2.1 v.2.2

theorem BTree.bd_sg (h : BTree S B) (v : Lab S) : bd (sg v) = v := N51_3Fin.bd_sg (h.sub v.2.1) v.2.2

theorem BTree.sg_ne (h : BTree S B) {u v : Lab S} (e : u ≠ v) : sg u ≠ sg v := fun e' => e (Subtype.ext (by rw [← h.bd_sg u, e', h.bd_sg v]))

theorem BTree.com_le (h : BTree S B) (u v : Lab S) : com B u v ≤ Lc (B u) := by
  by_cases e : u = v
  · rw [e, BTree.com_self]
  · exact (h.two' e).lc

theorem BTree.com_pos (h : BTree S B) (u v : Lab S) : 0 < com B u v := by
  by_cases e : u = v
  · rw [e, BTree.com_self]; exact h.len' v
  · exact (h.two' e).pos

/-- The beginnings up to the common length are equal. -/
theorem BTree.com_eq (h : BTree S B) {u v : Lab S} {ℓ : ℝ} (h0 : 0 ≤ ℓ) (h1 : ℓ ≤ com B u v) : bg (B u) ℓ = bg (B v) ℓ := by
  by_cases e : u = v
  · rw [e]
  · have t := h.two' e
    refine bg_common (h.len' u) (h.len' v) (bg_prefix (h.len' u) t.pos.le t.lc) (by rw [t.eq]; exact bg_prefix (h.len' v) t.pos.le t.ld) h0 ?_
    rw [bg_len (h.len' u) t.pos.le t.lc]; exact h1

/-- Equal beginnings are common. -/
theorem BTree.le_com (h : BTree S B) {u v : Lab S} {ℓ : ℝ} (h0 : 0 ≤ ℓ) (h1 : ℓ ≤ Lc (B u)) (h2 : ℓ ≤ Lc (B v)) (he : bg (B u) ℓ = bg (B v) ℓ) :
    ℓ ≤ com B u v := by
  by_cases e : u = v
  · rw [e, BTree.com_self]; exact h2
  · exact (h.two' e).max ℓ h0 h1 h2 he

/-- A target is not visited before the end. -/
theorem BTree.free (h : BTree S B) (u : Lab S) {ℓ : ℝ} (h0 : 0 ≤ ℓ) (h1 : ℓ < Lc (B u)) : (u : Sph) ∉ (bg (B u) ℓ).trace := by
  rw [bg_trace (h.len' u) h0 h1.le]
  rintro ⟨t, ht, e⟩
  have h2 : ℓ / Lc (B u) < 1 := (div_lt_one (h.len' u)).2 h1
  have := (h.runs u u.2.1 u.2.2).1.2 t ⟨ht.1, ht.2.trans h2.le⟩ e
  linarith [ht.2]

theorem bg_conn (c : Curve) : IsPreconnected c.trace :=
  isPreconnected_Icc.image _ (N17_2Window.continuous_run c).continuousOn

theorem BTree.bg_sub (h : BTree S B) (u : Lab S) {ℓ : ℝ} (h0 : 0 ≤ ℓ) (h1 : ℓ ≤ Lc (B u)) :
    (bg (B u) ℓ).trace ⊆ closure half ∧ pt 0 ∈ (bg (B u) ℓ).trace := by
  refine ⟨(N49_3Fin.trace_prefix (bg_prefix (h.len' u) h0 h1)).trans (h.trace u u.2.1 u.2.2), ?_⟩
  rw [bg_trace (h.len' u) h0 h1]
  exact ⟨0, ⟨le_rfl, div_nonneg h0 (h.len' u).le⟩, h.start u u.2.1 u.2.2⟩

/-- **The separation is the first visit of the interval between the targets.** -/
theorem BTree.fork (h : BTree S B) {u v : Lab S} (hlt : sg u < sg v) (h1 : com B u v < Lc (B u)) (h2 : com B u v < Lc (B v)) :
    ∃ x ∈ Ioo (sg u) (sg v), at' B u (com B u v) = bd x ∧ ∀ y ∈ Icc (sg u) (sg v), bd y ∈ (bg (B u) (com B u v)).trace → y = x := by
  have e : u ≠ v := by rintro rfl; exact lt_irrefl _ hlt
  have t := h.two' e
  set κ := com B u v with hκ
  have hu := h.free u t.pos.le h1
  have hv := h.free v t.pos.le h2
  rw [← t.eq] at hv
  obtain ⟨hs1, hs2⟩ := h.bg_sub u t.pos.le t.lc
  -- some point is visited
  obtain ⟨x, hx, hxC⟩ : ∃ x ∈ Icc (sg u) (sg v), bd x ∈ (bg (B u) κ).trace := by
    by_contra! hno
    obtain ⟨W, w1, w2, w3, w4⟩ := collar (closed_trace _) hlt.le hno
    refine t.not (av_of_conn hu hv w1 w2 w3 ?_ ?_)
    · have := w4 _ (left_mem_Icc.2 hlt.le); rwa [h.bd_sg] at this
    · have := w4 _ (right_mem_Icc.2 hlt.le); rwa [h.bd_sg] at this
  -- each visited point is the last one
  have hlast : ∀ y ∈ Icc (sg u) (sg v), bd y ∈ (bg (B u) κ).trace → bd y = at' B u κ := by
    intro y hy hyC
    have y1 : sg u < y := lt_of_le_of_ne hy.1 fun e' => hu ((h.bd_sg u).symm.trans (congrArg bd e') ▸ hyC)
    have y2 : y < sg v := lt_of_le_of_ne hy.2 fun e' => hv (by rw [← h.bd_sg v, ← e']; exact hyC)
    rw [bg_trace (h.len' u) t.pos.le t.lc] at hyC
    obtain ⟨r, hr, er⟩ := hyC
    rcases hr.2.lt_or_eq with h3 | h3
    · exfalso
      have hL := h.len' u
      have h4 : r * Lc (B u) < κ := by
        calc r * Lc (B u) < κ / Lc (B u) * Lc (B u) := mul_lt_mul_of_pos_right h3 hL
          _ = κ := div_mul_cancel₀ _ hL.ne'
      have h5 : 0 ≤ r * Lc (B u) := mul_nonneg hr.1 hL.le
      obtain ⟨W, w1, w2, w3, w4, w5⟩ := av_conn (t.av _ h5 h4)
      obtain ⟨s1, s2⟩ := h.bg_sub u h5 (h4.le.trans t.lc)
      refine crossing (closed_trace _) (bg_conn _) s1 y1 y2 s2 ?_ ?_ ?_ w2 w1 (by rwa [h.bd_sg]) (by rwa [h.bd_sg])
      · rw [bg_trace hL h5 (h4.le.trans t.lc), mul_div_cancel_right₀ _ hL.ne']
        exact ⟨r, ⟨hr.1, le_rfl⟩, er⟩
      · rw [h.bd_sg]; exact (t.av _ h5 h4).1
      · rw [h.bd_sg]; exact (t.av _ h5 h4).2.1
    · rw [← er, h3]; rfl
  have hx' := hlast x hx hxC
  refine ⟨x, ⟨lt_of_le_of_ne hx.1 fun e' => hu ((h.bd_sg u).symm.trans (congrArg bd e') ▸ hxC),
    lt_of_le_of_ne hx.2 fun e' => hv (by rw [← h.bd_sg v, ← e']; exact hxC)⟩, hx'.symm, fun y hy hyC => ?_⟩
  exact bd_inj ((hlast y hy hyC).trans hx'.symm)

/-- **The targets on the side of a separation leave the other side later.** -/
theorem BTree.arc (h : BTree S B) {u v q : Lab S} (hC : ∀ y ∈ Icc (min (sg u) (sg q)) (max (sg u) (sg q)), bd y ∉ (bg (B u) (com B u v)).trace) :
    com B u v < com B u q := by
  by_cases e : u = q
  · subst e
    refine lt_of_le_of_ne (by rw [BTree.com_self]; exact h.com_le _ _) fun e' => ?_
    rw [BTree.com_self] at e'
    refine hC (sg u) ⟨min_le_left _ _, le_max_left _ _⟩ ?_
    rw [e', bg_all (h.len' u), h.bd_sg]
    exact ⟨1, ⟨zero_le_one, le_rfl⟩, (h.runs u u.2.1 u.2.2).1.1⟩
  · by_contra! hle
    have t := h.two' e
    obtain ⟨W, w1, w2, w3, w4⟩ := collar (closed_trace _) min_le_max hC
    have a := w4 (sg u) ⟨min_le_left _ _, le_max_left _ _⟩
    have b := w4 (sg q) ⟨min_le_right _ _, le_max_right _ _⟩
    have a' := hC (sg u) ⟨min_le_left _ _, le_max_left _ _⟩
    have b' := hC (sg q) ⟨min_le_right _ _, le_max_right _ _⟩
    rw [h.bd_sg] at a b a' b'
    refine t.not (av_mono ?_ (av_of_conn a' b' w1 w2 w3 a b))
    exact N49_3Fin.trace_prefix (bg_mono (h.len' u) t.pos.le hle (h.com_le _ _))

theorem run_neg (c : Curve) {t : ℝ} (ht : t < 0) : c.run t = c.run 0 := by
  unfold Curve.run
  rw [dif_neg fun h => absurd h.1 (not_le.2 ht), if_pos ht, dif_pos ⟨le_rfl, zero_le_one⟩]; rfl

theorem BTree.at_zero (h : BTree S B) (u : Lab S) {ℓ : ℝ} (h0 : ℓ ≤ 0) : at' B u ℓ = pt 0 := by
  unfold at'
  rcases h0.lt_or_eq with h1 | rfl
  · rw [run_neg _ (div_neg_of_neg_of_pos h1 (h.len' u))]; exact h.start u u.2.1 u.2.2
  · rw [zero_div]; exact h.start u u.2.1 u.2.2

theorem BTree.at_congr (h : BTree S B) {u v : Lab S} {ℓ : ℝ} (h1 : ℓ ≤ com B u v) : at' B u ℓ = at' B v ℓ := by
  rcases le_or_gt 0 ℓ with h0 | h0
  · have h2 := congrArg Curve.finish (h.com_eq h0 h1)
    rwa [bg_finish (h.len' u) h0 (h1.trans (h.com_le _ _)), bg_finish (h.len' v) h0 (h1.trans (by rw [h.com_symm]; exact h.com_le _ _))] at h2
  · rw [h.at_zero u h0.le, h.at_zero v h0.le]

theorem BTree.at_end (h : BTree S B) (v : Lab S) : at' B v (Lc (B v)) = v := by
  unfold at'; rw [div_self (h.len' v).ne']; exact (h.runs v v.2.1 v.2.2).1.1

theorem BTree.at_mem (h : BTree S B) (v : Lab S) {ℓ : ℝ} (h0 : 0 ≤ ℓ) (h1 : ℓ ≤ Lc (B v)) : at' B v ℓ ∈ (B v).trace :=
  mem_image_of_mem _ (frac_mem (h.len' v) h0 h1)

/-- The separation with all its properties. -/
theorem BTree.fork' (h : BTree S B) (hp : pole ∈ S) {u v : Lab S} (h1 : com B u v < Lc (B u)) (h2 : com B u v < Lc (B v)) :
    ∃ x : ℝ, x ≠ 0 ∧ at' B u (com B u v) = bd x ∧ (sg u < x ∧ x < sg v ∨ sg v < x ∧ x < sg u) ∧
      ∀ y ∈ Icc (min (sg u) (sg v)) (max (sg u) (sg v)), bd y ∈ (bg (B u) (com B u v)).trace → y = x := by
  have e : u ≠ v := by rintro rfl; rw [BTree.com_self] at h1; exact lt_irrefl _ h1
  -- the closing is not visited
  have key : ∀ {v : Lab S}, pole ∈ (B v).trace → ¬ 0 < sg v := by
    intro v hv h3
    have hne : pole ≠ (v : Sph) := fun e' => by rw [← e', sg_pole] at h3; exact lt_irrefl _ h3
    have := (h.miss pole hp v v.2.1 (fun e' => OnePoint.infty_ne_coe _ e') v.2.2 hne hv).2 h3
    rw [sg_pole] at this
    rcases this with h4 | h4 <;> linarith
  have tr : at' B u (com B u v) = at' B v (com B u v) := h.at_congr le_rfl
  have m1 := h.at_mem u (h.com_pos u v).le h1.le
  have m2 := h.at_mem v (h.com_pos u v).le h2.le
  rw [← tr] at m2
  rcases lt_or_gt_of_ne (h.sg_ne e) with h3 | h3
  · obtain ⟨x, hx, e1, e2⟩ := h.fork h3 h1 h2
    rw [min_eq_left h3.le, max_eq_right h3.le]
    refine ⟨x, ?_, e1, Or.inl hx, e2⟩
    rintro rfl
    rw [e1, bd_zero] at m2
    exact key m2 hx.2
  · rw [h.com_symm u v] at h1 h2
    obtain ⟨x, hx, e1, e2⟩ := h.fork h3 h2 h1
    rw [min_eq_right h3.le, max_eq_left h3.le]
    have e3 : bg (B u) (com B v u) = bg (B v) (com B v u) := (h.com_eq (h.com_pos v u).le le_rfl).symm
    rw [h.com_symm u v, e3]
    rw [h.com_symm u v] at m1 tr
    refine ⟨x, ?_, tr.trans e1, Or.inr hx, e2⟩
    rintro rfl
    rw [tr, e1, bd_zero] at m1
    exact key m1 hx.2

/-- **The branches satisfy the axioms of a twig.** -/
def BTree.twig (h : BTree S B) (hp : pole ∈ S) : Twig (Lab S) where
  L v := Lc (B v)
  κ u v := com B u v
  s v := sg v
  X v ℓ := sg (at' B v ℓ)
  symm := h.com_symm
  self v := BTree.com_self _
  le := h.com_le
  pos := h.com_pos
  ultra i j k c h1 h2 := by
    rcases le_or_gt 0 c with h0 | h0
    · refine h.le_com h0 (h1.trans (h.com_le _ _)) (h2.trans (by rw [h.com_symm]; exact h.com_le _ _)) ?_
      rw [h.com_eq h0 h1, h.com_eq h0 h2]
    · exact h0.le.trans (h.com_pos _ _).le
  congr i j ℓ h1 := congrArg sg (h.at_congr h1)
  ends v := congrArg sg (h.at_end v)
  sep i j e := h.sg_ne e
  fork i j h1 h2 := by
    obtain ⟨x, h3, h4, h5, -⟩ := h.fork' hp h1 h2
    show sg (at' B i (com B i j)) ≠ 0 ∧ _
    rw [h4, sg_bd]; exact ⟨h3, h5⟩
  arc i j q h1 h2 h3 := by
    obtain ⟨x, -, h4, h5, h6⟩ := h.fork' hp h1 h2
    rw [h4, sg_bd] at h3
    refine h.arc fun y hy hyC => ?_
    have h7 : y ≠ x := by
      rintro rfl
      rcases h3 with h3 | h3
      · rw [min_eq_right h3.2.le] at hy; linarith [hy.1]
      · rw [max_eq_right h3.1.le] at hy; linarith [hy.2]
    refine h7 (h6 y ?_ hyC)
    rcases h3 with h3 | h3
    · rw [min_eq_right h3.2.le, max_eq_left h3.2.le] at hy
      rcases h5 with h5 | h5
      · linarith [h3.1, h3.2]
      · rw [min_eq_right (h5.1.trans h5.2).le, max_eq_left (h5.1.trans h5.2).le]
        exact ⟨by linarith [hy.1], hy.2⟩
    · rw [min_eq_left h3.1.le, max_eq_right h3.1.le] at hy
      rcases h5 with h5 | h5
      · rw [min_eq_left (h5.1.trans h5.2).le, max_eq_right (h5.1.trans h5.2).le]
        exact ⟨hy.1, by linarith [hy.2]⟩
      · linarith [h3.1, h3.2]
  miss i j e he := by
    refine h.miss i i.2.1 j j.2.1 i.2.2 j.2.2 (fun e' => e (Subtype.ext e')) ?_
    have h1 : at' B i (com B i j) = at' B j (com B i j) := h.at_congr le_rfl
    rw [he, h.at_end] at h1
    rw [h1, ← he]
    exact h.at_mem j (h.com_pos _ _).le (by rw [h.com_symm]; exact h.com_le _ _)

end IGBlueprint.Lib.N51_3Fin
