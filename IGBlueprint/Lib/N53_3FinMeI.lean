import IGBlueprint.Lib.N53_3FinMeH

/-!
# Node 53.3, `MeasStep`: the second mark is read from the lifted past

`seen_int'`: the interior of the set of all boundary parameters whose impression is in the lifted past is the turn. The proofs are those of `N53_3FinLoD`,
for a set `T'` with the same two feet. `Sit.seen`: this at one visit.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal Classical

namespace IGBlueprint.Lib.N53_3Fin.Me

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N53_2Fin (CCut Cell Contacts Raw Flank Fl lo up Joint Bdf Jt ShrU ShrD imp imp_eq imp_deck Pas)
open IGBlueprint.Lib.N48_4Fin (sig_mem lt_sig stp stp_zero stp_one stp_mid stp_cont)
open IGBlueprint.Lib.N29_5Fin (pk lt lineArc lineArc_mid)
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N36_2Fin (dk dk_pk)

variable {c : ThinCut} {G : HGraph} {U : Window} {T T' : Set ℂ} {M : Set Sph} {l h s : ℝ} {f : SphereMap} {a : ℝ → ℝ} {σ₁ τ₁ β : ℝ} {o : OuterView}

/-- **On the flank.** -/
theorem free_F' (C : Cell c U T l h) (hv : N53_1Fin.valid G c) (R : Raw (lo c) (up c) T' l h) {α γ : ℝ} (hαγ : α < γ) (h0 : c.newEdge .left ≤ α) (h1 : γ ≤ c.newEdge .right)
    {m : ℤ} (hm : m ≠ 0) : ∃ t ∈ Ioo α γ, deck m (Fl c.l c.cut t) ∉ T' := by
  obtain ⟨t, ht, h2⟩ := flank_free C.cut hαγ h0 h1
  obtain ⟨h3, h4⟩ := off_wall C hv h2
  refine ⟨t, ht, fun e => ?_⟩
  have key : ∀ {k : ℝ → ℂ}, ProperLine k → ∀ n z, (deck n z ∈ upSet (deck n ∘ k) ↔ z ∈ upSet k) ∧ (deck n z ∈ downSet (deck n ∘ k) ↔ z ∈ downSet k) :=
    fun hk n z => by have := N29_5Fin.side_deck hk 0 n z; rwa [zero_add, N29_5Fin.deck_zero_comp] at this
  rcases lt_or_gt_of_ne hm with hm | hm
  · exact R.down _ e ((R.nPA (by omega)).1 ((key R.hP m _).2.2 h4))
  · exact R.up _ e ((R.PA hm).2 ((key R.hA m _).1.2 h3))

/-- **Off the turn, on another sheet.** -/
theorem gap_in' (C : Cell c U T l h) (hv : N53_1Fin.valid G c) (R : Raw (lo c) (up c) T' l h) (hM : ∀ w : ℂ, pt (pk w) ∈ M ↔ w ∈ T') (hT : Thin (lo c) (up c)) (t : Turn c U l h s f a σ₁ τ₁ β) {p q : ℝ} (hpq : p < q)
    (hp : β - 2 * π ≤ p) (hq : q ≤ β) {m : ℤ} (hm : m ≠ 0) : ∃ x ∈ Ioo p q, imp f s (x + m * fullTurn) ∉ M := by
  have J := t.jo
  have hlr := C.flank.lt
  have hsl := sig_mem l
  have hsh := sig_mem h
  rcases lt_or_ge p (a (c.newEdge .left)) with h1 | h1
  · obtain ⟨k, k1, k2, k3, k4, k5⟩ := t.shD
    obtain ⟨α, γ, b1, b2, b3, b4⟩ := pull (k := fun x => -k x) (p := -(min q (a (c.newEdge .left)) + 2 * π)) (q := -(p + 2 * π)) J.t1.1
      (fun x hx y hy hxy => neg_lt_neg (k1 hx hy hxy)) k2.neg
      (by have := lt_min hpq h1; linarith) (by rw [k3]; linarith [min_le_right q (a (c.newEdge .left))]) (by rw [k4]; linarith)
    obtain ⟨r, hr, hr'⟩ := free_L R hT J.min b1 b2.1 b3.2 J.t1.2 hm
    have hr0 : r ∈ Icc (Real.sigmoid l) τ₁ := ⟨b2.1.trans hr.1.le, hr.2.le.trans b3.2⟩
    have hr1 : r ∈ Ioo (0 : ℝ) 1 := ⟨hsl.1.trans_le hr0.1, hr.2.trans_le (b3.2.trans J.t1.2)⟩
    have h2 := b4 r hr
    refine ⟨k r - 2 * π, ⟨by linarith [h2.2], by linarith [h2.1, min_le_left q (a (c.newEdge .left))]⟩, ?_⟩
    rw [show k r - 2 * π + m * fullTurn = k r + ((m - 1 : ℤ) : ℝ) * fullTurn by rw [ft_eq]; push_cast; ring, imp_deck, k5 r hr0, lineArc_mid hr1]
    show dk (m - 1) (pt (pk (deck 1 _))) ∉ _
    rw [dk_dk', sub_add_cancel, hM]
    exact hr'
  rcases lt_or_ge p (a (c.newEdge .right)) with h2 | h2
  · obtain ⟨α, γ, b1, b2, b3, b4⟩ := pull (q := min q (a (c.newEdge .right))) hlr.le t.bd.mono t.bd.cont (lt_min hpq h2) h1 (min_le_right _ _)
    obtain ⟨r, hr, hr'⟩ := free_F' C hv R b1 b2.1 b3.2 hm
    have hr0 : r ∈ Icc (c.newEdge .left) (c.newEdge .right) := ⟨b2.1.trans hr.1.le, hr.2.le.trans b3.2⟩
    refine ⟨a r, ⟨(b4 r hr).1, (b4 r hr).2.trans_le (min_le_left _ _)⟩, ?_⟩
    rw [imp_deck, t.bd.val r hr0, dk_pk, hM]
    exact hr'
  · obtain ⟨k, k1, k2, k3, k4, k5⟩ := t.shU
    obtain ⟨α, γ, b1, b2, b3, b4⟩ := pull J.s1.1 k1 k2 hpq (by rw [k3]; exact h2) (by rw [k4]; exact hq)
    obtain ⟨r, hr, hr'⟩ := free_R R hT J.min b1 b2.1 b3.2 J.s1.2 hm
    have hr0 : r ∈ Icc (Real.sigmoid h) σ₁ := ⟨b2.1.trans hr.1.le, hr.2.le.trans b3.2⟩
    have hr1 : r ∈ Ioo (0 : ℝ) 1 := ⟨hsh.1.trans_le hr0.1, hr.2.trans_le (b3.2.trans J.s1.2)⟩
    refine ⟨k r, b4 r hr, ?_⟩
    rw [imp_deck, k5 r hr0, lineArc_mid hr1, dk_pk, hM]
    exact hr'

/-- **The seen set.** -/
theorem seen_int' (C : Cell c U T l h) (hv : N53_1Fin.valid G c) (R : Raw (lo c) (up c) T' l h) (hM : ∀ w : ℂ, pt (pk w) ∈ M ↔ w ∈ T') (hs : c.raw.trace ⊆ M) (hT : Thin (lo c) (up c)) (t : Turn c U l h s f a σ₁ τ₁ β) :
    interior {x | imp f s x ∈ M} = Ioo (β - 2 * π) β := by
  have hπ := Real.pi_pos
  refine Subset.antisymm (fun x hx => ?_) (interior_maximal (fun x hx => hs <| seen_turn C t (Ioo_subset_Icc_self hx)) isOpen_Ioo)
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
  obtain ⟨x', hx', hx2⟩ := gap_in' C hv R hM hT t (p := (p' + q') / 2 + n * (2 * π)) (q := min (q' + n * (2 * π)) β) (lt_min (by linarith) hn1.2) hn1.1
    (min_le_right _ _) (m := -n) (by omega)
  refine hx2 (hpq (h2 ⟨?_, ?_⟩))
  · have := hx'.1; rw [ft_eq]; push_cast; linarith
  · have := hx'.2.trans_le (min_le_left _ _); rw [ft_eq]; push_cast; linarith

/-- The lifted past in the packed plane. -/
def Pk (S : ℝ → ℂ) (x : ℝ) : Set Sph := (fun q => pt (stp S q)) '' Icc 0 (Real.sigmoid x)

theorem Pk_eq (S : ℝ → ℂ) (x : ℝ) : Pk S x = insert (pt 1) ((fun y => pt (pk (S y))) '' Iic x) := by
  ext w
  constructor
  · rintro ⟨u, hu, rfl⟩
    rcases N29_5Fin.Icc_cases ⟨hu.1, hu.2.trans (sig_mem x).2.le⟩ with rfl | rfl | h
    · exact .inl (by simp only [stp_zero])
    · exact absurd hu.2 (not_le.2 (sig_mem x).2)
    · exact .inr ⟨lt u, Real.sigmoid_le_iff.1 (by rw [N48_4Fin.sig_lt h]; exact hu.2), by simp only [stp_mid S h]⟩
  · rintro (rfl | ⟨y, hy, rfl⟩)
    · exact ⟨0, ⟨le_rfl, (sig_mem x).1.le⟩, by simp only [stp_zero]⟩
    · exact ⟨Real.sigmoid y, ⟨(sig_mem y).1.le, Real.sigmoid_le_iff.2 hy⟩, by simp only [N48_4Fin.stp_sig]⟩

variable {Ts : Set Lens} {φ ψ : Lens → ℝ → ℝ} {S S' : ℝ → ℂ} {q : Lens → ℝ → ℝ} {L : Lens} {x₀ l₀ h₀ : ℝ}

/-- **The seen set of the lifted past at one visit.** -/
theorem Sit.seen (H : Sit G c Ts φ ψ S S' q L x₀ l₀ h₀) (hv : valid G o c) :
    interior {x | imp o.f o.time x ∈ Pk S x₀} = Ioo o.v (o.v + fullTurn) ∧ IsClosed (Pk S x₀) := by
  have hE := H.cfg.era
  obtain ⟨a, σ₁, τ₁, β, t⟩ := turn_of H.cell (⟨hv.2.2.1, hv.2.2.2.1⟩ : N45_1Fin.Chart (dom G c) o.time o.f)
  have hb := view_v H.cell H.con hv t
  have R := raw_lift hE (x := x₀) (by rw [H.now]; exact H.cell.raw)
  obtain ⟨p1, p2, p3, p4⟩ := N53_2Fin.pas_pts S (sig_mem x₀) (R := Pk S x₀) rfl
  have hs : c.raw.trace ⊆ Pk S x₀ := fun x hx => by
    rcases H.cell.sub x hx with rfl | rfl | ⟨w, rfl⟩
    · exact absurd hx H.cell.neg
    · exact p2
    · rw [H.cell.trc] at hx
      rw [p1]
      refine pas_sub hE ?_
      rw [H.now]; exact hx
  refine ⟨?_, ?_⟩
  · rw [seen_int' H.cell H.val R p1 hs H.thin t, ← hb, ft_eq]
    congr 1; ring
  · refine (isCompact_Icc.image_of_continuousOn (OnePoint.continuous_coe.comp_continuousOn ?_)).isClosed
    exact (stp_cont hE.one.cS hE.one.top hE.one.bot).mono (Icc_subset_Icc_right (sig_mem x₀).2.le)

end IGBlueprint.Lib.N53_3Fin.Me
