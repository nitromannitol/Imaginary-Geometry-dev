import IGBlueprint.Lib.N53_3FinLoC
import IGBlueprint.Lib.N53_3FinLaw

/-!
# Node 53.3: the vertex is read from the traces

`gap`: each interval off the turn has a point whose impression is not in the past. `seen_int`: the interior of the seen set is the turn.
`locates_of`: a valid view locates its cut. `locStep : LocStep`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real NNReal

namespace IGBlueprint.Lib.N53_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N53_2Fin (CCut Cell Contacts Raw Flank Fl lo up Joint Bdf Jt ShrU ShrD imp imp_eq imp_deck)
open IGBlueprint.Lib.N48_4Fin (sig_mem lt_sig)
open IGBlueprint.Lib.N29_5Fin (pk lt lineArc lineArc_mid)
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N36_2Fin (dk dk_pk)

variable {c : ThinCut} {G : HGraph} {U : Window} {T : Set ℂ} {l h s : ℝ} {f : SphereMap} {a : ℝ → ℝ} {σ₁ τ₁ β : ℝ} {o : OuterView} {A P : ℝ → ℂ}

theorem ft_eq : fullTurn = 2 * π := rfl

/-- **Off the turn, on another sheet.** -/
theorem gap_in (C : Cell c U T l h) (hv : N53_1Fin.valid G c) (hT : Thin (lo c) (up c)) (t : Turn c U l h s f a σ₁ τ₁ β) {p q : ℝ} (hpq : p < q)
    (hp : β - 2 * π ≤ p) (hq : q ≤ β) {m : ℤ} (hm : m ≠ 0) : ∃ x ∈ Ioo p q, imp f s (x + m * fullTurn) ∉ c.raw.trace := by
  have J := t.jo
  have hlr := C.flank.lt
  have hsl := sig_mem l
  have hsh := sig_mem h
  rcases lt_or_ge p (a (c.newEdge .left)) with h1 | h1
  · obtain ⟨k, k1, k2, k3, k4, k5⟩ := t.shD
    obtain ⟨α, γ, b1, b2, b3, b4⟩ := pull (k := fun x => -k x) (p := -(min q (a (c.newEdge .left)) + 2 * π)) (q := -(p + 2 * π)) J.t1.1
      (fun x hx y hy hxy => neg_lt_neg (k1 hx hy hxy)) k2.neg
      (by have := lt_min hpq h1; linarith) (by rw [k3]; linarith [min_le_right q (a (c.newEdge .left))]) (by rw [k4]; linarith)
    obtain ⟨r, hr, hr'⟩ := free_L C.raw hT J.min b1 b2.1 b3.2 J.t1.2 hm
    have hr0 : r ∈ Icc (Real.sigmoid l) τ₁ := ⟨b2.1.trans hr.1.le, hr.2.le.trans b3.2⟩
    have hr1 : r ∈ Ioo (0 : ℝ) 1 := ⟨hsl.1.trans_le hr0.1, hr.2.trans_le (b3.2.trans J.t1.2)⟩
    have h2 := b4 r hr
    refine ⟨k r - 2 * π, ⟨by linarith [h2.2], by linarith [h2.1, min_le_left q (a (c.newEdge .left))]⟩, ?_⟩
    rw [show k r - 2 * π + m * fullTurn = k r + ((m - 1 : ℤ) : ℝ) * fullTurn by rw [ft_eq]; push_cast; ring, imp_deck, k5 r hr0, lineArc_mid hr1]
    show dk (m - 1) (pt (pk (deck 1 _))) ∉ _
    rw [dk_dk', sub_add_cancel, C.trc]
    exact hr'
  rcases lt_or_ge p (a (c.newEdge .right)) with h2 | h2
  · obtain ⟨α, γ, b1, b2, b3, b4⟩ := pull (q := min q (a (c.newEdge .right))) hlr.le t.bd.mono t.bd.cont (lt_min hpq h2) h1 (min_le_right _ _)
    obtain ⟨r, hr, hr'⟩ := free_F C hv b1 b2.1 b3.2 hm
    have hr0 : r ∈ Icc (c.newEdge .left) (c.newEdge .right) := ⟨b2.1.trans hr.1.le, hr.2.le.trans b3.2⟩
    refine ⟨a r, ⟨(b4 r hr).1, (b4 r hr).2.trans_le (min_le_left _ _)⟩, ?_⟩
    rw [imp_deck, t.bd.val r hr0, dk_pk, C.trc]
    exact hr'
  · obtain ⟨k, k1, k2, k3, k4, k5⟩ := t.shU
    obtain ⟨α, γ, b1, b2, b3, b4⟩ := pull J.s1.1 k1 k2 hpq (by rw [k3]; exact h2) (by rw [k4]; exact hq)
    obtain ⟨r, hr, hr'⟩ := free_R C.raw hT J.min b1 b2.1 b3.2 J.s1.2 hm
    have hr0 : r ∈ Icc (Real.sigmoid h) σ₁ := ⟨b2.1.trans hr.1.le, hr.2.le.trans b3.2⟩
    have hr1 : r ∈ Ioo (0 : ℝ) 1 := ⟨hsh.1.trans_le hr0.1, hr.2.trans_le (b3.2.trans J.s1.2)⟩
    refine ⟨k r, b4 r hr, ?_⟩
    rw [imp_deck, k5 r hr0, lineArc_mid hr1, dk_pk, C.trc]
    exact hr'

/-- **The turn is seen.** -/
theorem seen_turn (C : Cell c U T l h) (t : Turn c U l h s f a σ₁ τ₁ β) {x : ℝ} (hx : x ∈ Icc (β - 2 * π) β) : imp f s x ∈ c.raw.trace := by
  have J := t.jo
  have hsl := sig_mem l
  have hsh := sig_mem h
  have hd : ∀ {k : ℤ} {y : Sph}, y = pt 1 → dk k y = pt 1 := fun {k y} e => by rw [e]; exact (N36_2Fin.dk_vertex k).2
  rcases le_or_gt x (a (c.newEdge .left)) with h1 | h1
  · obtain ⟨q, hq, e, -⟩ := t.inD (x := x + 2 * π) ⟨by linarith [hx.1], by linarith⟩
    rw [show x = x + 2 * π + ((-1 : ℤ) : ℝ) * fullTurn by rw [ft_eq]; push_cast; ring, imp_deck, e]
    rcases (hq.2.trans J.t1.2).eq_or_lt with h2 | h2
    · rw [hd (by rw [h2, N29_5Fin.lineArc_one])]; exact C.one
    · have hq1 : q ∈ Ioo (0 : ℝ) 1 := ⟨hsl.1.trans_le hq.1, h2⟩
      rw [lineArc_mid hq1]
      show dk (-1) (pt (pk (deck 1 _))) ∈ _
      rw [dk_dk', neg_add_cancel, N53_2Fin.deck_zero', C.trc, C.raw.memA, ← lt_sig l, N53_2Fin.lt_mono_le hsl hq1]
      exact hq.1
  rcases le_or_gt x (a (c.newEdge .right)) with h2 | h2
  · obtain ⟨r, hr, rfl⟩ := intermediate_value_Icc C.flank.lt.le t.bd.cont ⟨h1.le, h2⟩
    rw [t.bd.val r hr, C.trc]
    exact C.flank.mem r hr
  · obtain ⟨q, hq, e, -⟩ := t.inU ⟨h2.le, hx.2⟩
    rw [e]
    rcases (hq.2.trans J.s1.2).eq_or_lt with h2 | h2
    · rw [h2, N29_5Fin.lineArc_one]; exact C.one
    · have hq1 : q ∈ Ioo (0 : ℝ) 1 := ⟨hsh.1.trans_le hq.1, h2⟩
      rw [lineArc_mid hq1, C.trc, C.raw.memP, ← lt_sig h, N53_2Fin.lt_mono_le hsh hq1]
      exact hq.1

/-- **The seen set.** -/
theorem seen_int (C : Cell c U T l h) (hv : N53_1Fin.valid G c) (hT : Thin (lo c) (up c)) (t : Turn c U l h s f a σ₁ τ₁ β) :
    interior {x | imp f s x ∈ c.raw.trace} = Ioo (β - 2 * π) β := by
  have hπ := Real.pi_pos
  refine Subset.antisymm (fun x hx => ?_) (interior_maximal (fun x hx => seen_turn C t (Ioo_subset_Icc_self hx)) isOpen_Ioo)
  by_contra hn
  obtain ⟨p, q, hxp, hpq⟩ := mem_nhds_iff_exists_Ioo_subset.1 (mem_interior_iff_mem_nhds.1 hx)
  -- an interval off the turn
  obtain ⟨p', q', h1, h2, h3⟩ : ∃ p' q', p' < q' ∧ Ioo p' q' ⊆ Ioo p q ∧ Disjoint (Ioo p' q') (Ioo (β - 2 * π) β) := by
    rcases le_or_gt β x with h4 | h4
    · exact ⟨x, q, hxp.2, Ioo_subset_Ioo hxp.1.le le_rfl, disjoint_left.2 fun y hy hy' => by linarith [hy.1, hy'.2]⟩
    · have h5 : x ≤ β - 2 * π := not_lt.1 fun h => hn ⟨h, h4⟩
      exact ⟨p, x, hxp.1, Ioo_subset_Ioo le_rfl hxp.2.le, disjoint_left.2 fun y hy hy' => by linarith [hy.2, hy'.1]⟩
  obtain ⟨n, hn1, -⟩ := existsUnique_add_zsmul_mem_Ico (by positivity : (0 : ℝ) < 2 * π) ((p' + q') / 2) (β - 2 * π)
  rw [zsmul_eq_mul, sub_add_cancel] at hn1
  have hn0 : n ≠ 0 := by
    rintro rfl
    simp only [Int.cast_zero, zero_mul, add_zero] at hn1
    have h6 : (p' + q') / 2 < min q' β := lt_min (by linarith) hn1.2
    have h7 : ((p' + q') / 2 + min q' β) / 2 ∈ Ioo p' q' := ⟨by linarith, by linarith [min_le_left q' β]⟩
    exact disjoint_left.1 h3 h7 ⟨by linarith [hn1.1], by linarith [min_le_right q' β]⟩
  obtain ⟨x', hx', hx2⟩ := gap_in C hv hT t (p := (p' + q') / 2 + n * (2 * π)) (q := min (q' + n * (2 * π)) β) (lt_min (by linarith) hn1.2) hn1.1
    (min_le_right _ _) (m := -n) (by omega)
  refine hx2 (hpq (h2 ⟨?_, ?_⟩))
  · have := hx'.1; rw [ft_eq]; push_cast; linarith
  · have := hx'.2.trans_le (min_le_left _ _); rw [ft_eq]; push_cast; linarith

/-- **A valid view locates its cut.** -/
theorem locates_of (C : Cell c (dom G c) T l h) (W : Contacts c.p c.d) (hT : Thin (lo c) (up c)) (hv : valid G o c) : o.locates c := by
  have hπ := Real.pi_pos
  obtain ⟨a, σ₁, τ₁, β, t⟩ := turn_of C (⟨hv.2.2.1, hv.2.2.2.1⟩ : N45_1Fin.Chart (dom G c) o.time o.f)
  have hw := view_w C hv t
  have hb := view_v C W hv t
  have J := t.jo
  have hi : o.impression = imp o.f o.time := funext fun x => imp_eq (w := o.w) (v := o.v) x
  have hd : driver c ∈ Icc (c.newEdge .left) (c.newEdge .right) := C.cut.drv
  have h01 : c.newEdge .left ≤ c.newEdge .right := C.flank.lt.le
  have m1 : a (c.newEdge .left) ≤ a (driver c) := t.bd.mono.monotoneOn ⟨le_rfl, h01⟩ hd hd.1
  have m2 : a (driver c) ≤ a (c.newEdge .right) := t.bd.mono.monotoneOn hd ⟨h01, le_rfl⟩ hd.2
  unfold OuterView.locates
  split_ifs with hr
  · have hσ := (J.top_iff C W).2 hr
    have hτ : τ₁ = 1 := by
      have h1 := J.eq
      rw [hσ, N29_5Fin.lineArc_one, ← N29_5Fin.lineArc_one (f := deck 1 ∘ lo c)] at h1
      exact (N29_5Fin.lineArc_injOn (N29_2.properLine_deck C.raw.hA 1) ⟨zero_le_one, le_rfl⟩ J.t01 h1).symm
    have hbβ : o.f (cpt β) = pole := by
      by_contra hn
      have h1 := t.val
      rw [hσ, N29_5Fin.lineArc_one] at h1
      unfold N53_2Fin.imp at h1
      rw [ite_eq_right hn] at h1
      exact N29_5Fin.one_notMem_Diam (OnePoint.coe_injective h1 ▸ N29_5Fin.pk_mem _)
    have hper : ∀ (x : ℝ) (n : ℤ), cpt (x + n * (2 * π)) = cpt x := fun x n => by
      show pt (cis _) = pt (cis _)
      unfold cis
      congr 1
      rw [show ((x + n * (2 * π) : ℝ) : ℂ) * Complex.I = x * Complex.I + n * (2 * π * Complex.I) by push_cast; ring, Complex.exp_add,
        Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have hvβ : cpt o.v = cpt β := by rw [← hb, ft_eq]; have := hper o.v 1; simpa using this.symm
    refine ⟨Subset.antisymm ?_ ?_, ?_, ?_⟩
    · rintro u ⟨⟨w, hw', rfl⟩, hu⟩
      obtain ⟨x, rfl⟩ : ∃ x : ℝ, w = cis x := by
        have h2 : ‖w‖ = 1 := by simpa [circle] using hw'
        exact ⟨w.arg, by have := Complex.norm_mul_exp_arg_mul_I w; rw [h2, Complex.ofReal_one, one_mul] at this; exact this.symm⟩
      obtain ⟨n, hn, -⟩ := existsUnique_add_zsmul_mem_Ico (by positivity : (0 : ℝ) < 2 * π) x (a (c.newEdge .left))
      rw [zsmul_eq_mul] at hn
      have h3 : imp o.f o.time (x + n * (2 * π)) = pt 1 := by
        unfold N53_2Fin.imp; rw [hper]; exact ite_eq_left hu
      have h4 : x + n * (2 * π) = β := by
        refine t.only C ⟨?_, hn.2.le⟩ (by rw [h3, hσ, N29_5Fin.lineArc_one])
        by_contra hlt
        obtain ⟨r, hr', e⟩ := intermediate_value_Icc C.flank.lt.le t.bd.cont ⟨hn.1, (not_le.1 hlt).le⟩
        have h5 := t.bd.val r hr'
        rw [e, h3] at h5
        exact N29_5Fin.one_notMem_Diam ((OnePoint.coe_injective h5) ▸ N29_5Fin.pk_mem _)
      show cpt x = cpt o.v
      rw [hvβ, ← h4, hper]
    · rintro _ rfl
      refine ⟨⟨_, ?_, rfl⟩, by rw [hvβ]; exact hbβ⟩
      show _ ∈ circle
      simp [circle, cis, Complex.norm_exp]
    · show 0 < o.w - o.v
      obtain ⟨k, k1, -, k3, k4, -⟩ := t.shD
      have h1 := k1 ⟨le_rfl, J.t1.1⟩ ⟨J.t1.1, le_rfl⟩ (by rw [hτ]; exact (sig_mem l).2)
      rw [k3, k4] at h1
      rw [hw]; rw [ft_eq] at hb; linarith
    · obtain ⟨k, k1, -, k3, k4, -⟩ := t.shU
      have h1 := k1 ⟨le_rfl, J.s1.1⟩ ⟨J.s1.1, le_rfl⟩ (by rw [hσ]; exact (sig_mem h).2)
      rw [k3, k4] at h1
      rw [hw]; linarith
  · intro j
    have h1 := seen_int C hv.1 hT t
    have h2 : {x | o.impression x ∈ packedDeck j '' c.raw.trace} = (Homeomorph.addRight (-(j * fullTurn) : ℝ)) ⁻¹' {x | imp o.f o.time x ∈ c.raw.trace} := by
      ext x
      show _ ↔ imp o.f o.time (x + -(j * fullTurn)) ∈ c.raw.trace
      have h3 : o.impression x = dk j (imp o.f o.time (x + -(j * fullTurn))) := by rw [hi, ← imp_deck]; congr 1; ring
      show o.impression x ∈ packedDeck j '' c.raw.trace ↔ _
      rw [h3]
      have h4 : ∀ y ∈ c.raw.trace, packedDeck j y = dk j y := fun y hy => N53_2Fin.pd_dk j (C.sub y hy)
      constructor
      · rintro ⟨y, hy, e⟩
        rw [h4 y hy] at e
        exact (dk j).injective e ▸ hy
      · exact fun hy => ⟨_, hy, h4 _ hy⟩
    rw [h2, ← Homeomorph.preimage_interior, h1]
    ext x
    show x + -(j * fullTurn) ∈ Ioo (β - 2 * π) β ↔ x ∈ Ioo (o.v + (((j - 1 : ℤ) : ℝ) + 1) * fullTurn) (o.v + ((j : ℝ) + 1) * fullTurn)
    rw [← hb, ft_eq]
    push_cast
    constructor <;> rintro ⟨h5, h6⟩ <;> constructor <;> linarith

end IGBlueprint.Lib.N53_3Fin
