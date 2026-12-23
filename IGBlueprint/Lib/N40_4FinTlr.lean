import IGBlueprint.Lib.N40_4FinTis

/-!
# Node 40.4: the charts of the tail

`Tail.rel`: the hydrodynamic chart of the whole path at a time after `τ` is the chart of its past after the chart of the tail,
and the derivative arguments add.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_4Fin IGBlueprint.Lib.N29_8Fin
open QuantumZipper (logDerivFwd)

variable {I : Set ℝ} {Z Z' : ℝ → ℂ} {W W' : ℝ≥0 → ℝ} {τ s : ℝ} {a : Stage} {t : ℝ≥0}

/-- The derivative argument of the mapping-out function of the past of `a`, in the chart. -/
def lg (a : Stage) (t : ℝ≥0) (z : ℂ) : ℝ := (logDerivFwd a.toDrive.realDriver t (a.unzip t z)).im

theorem Tail.rel (h : Cut I Z W τ a t) (H' : Tail I Z W τ a t Z') (hW' : (runPath (I ∩ Ioi τ) Z').driven W')
    (hs : s ∈ I ∩ Ioi τ) :
    Tl (runPath I Z) (ck I Z s).toNNReal (runPath (I ∩ Ioi τ) Z') (ck (I ∩ Ioi τ) Z' s).toNNReal (a.unzip t) (lg a t)
      (W (ck I Z s).toNNReal - W' (ck (I ∩ Ioi τ) Z' s).toNNReal) := by
  have R' := Tail.run h H'
  have hv := run_valid h.run
  have hi := run_inj h.run
  have hv' := run_valid R'
  have hi' := run_inj R'
  have hτ : t = cc I Z τ := h.eq
  have hlt : ∀ s ∈ I ∩ Ioi τ, t < cc I Z s := fun s hs => hτ ▸ cc_lt h.run h.mem hs.1 hs.2
  obtain ⟨c, e, hp⟩ := h.pc (ck I Z s).toNNReal
  obtain ⟨c', hc'⟩ := exists_rdr hv' hi' hW' (ck (I ∩ Ioi τ) Z' s).toNNReal
  set v := cc I Z s - t with hvd
  have hv0 : 0 < v := tsub_pos_of_lt (hlt s hs)
  have htv : t + v = cc I Z s := add_tsub_cancel_of_le (hlt s hs).le
  have hloc := H'.loc s hs c e hp
  have ex : ∀ r : ℝ≥0, 0 < r → r ≤ v → ∃ q ∈ I ∩ Ioi τ, q ≤ s ∧ cc I Z q - t = r := fun r h0 hr => by
    obtain ⟨q, hq, h1, h2⟩ := cc_surj h.run (r := t + r) (h.pos.trans_le le_self_add) hs.1 (by rw [← htv]; exact add_le_add_right hr t)
    refine ⟨q, ⟨hq, ?_⟩, h1, by rw [h2, add_tsub_cancel_left]⟩
    by_contra h3
    have h4 : cc I Z q ≤ cc I Z τ := by
      rcases eq_or_lt_of_le (not_lt.1 (show ¬ τ < q from h3)) with h5 | h5
      · rw [h5]
      · exact (cc_lt h.run hq h.mem h5).le
    rw [h2, ← hτ] at h4
    exact absurd h4 (not_le.2 (lt_add_of_pos_right t h0))
  have hinj : InjOn e.η (Icc 0 v) := by
    intro r hr r' hr' he
    rcases eq_or_lt_of_le hr.1 with h0 | h0 <;> rcases eq_or_lt_of_le hr'.1 with h0' | h0'
    · rw [← h0, ← h0']
    · obtain ⟨q, hq, h1, h2⟩ := ex r' h0' hr'.2
      rw [← h0, good_zero hp.ge, ← h2, ← hloc q hq h1] at he
      exact absurd he.symm (Tail.ne h H' hq)
    · obtain ⟨q, hq, h1, h2⟩ := ex r h0 hr.2
      rw [← h0', good_zero hp.ge, ← h2, ← hloc q hq h1] at he
      exact absurd he (Tail.ne h H' hq)
    · obtain ⟨q, hq, h1, h2⟩ := ex r h0 hr.2
      obtain ⟨q', hq', h1', h2'⟩ := ex r' h0' hr'.2
      rw [← h2, ← h2', ← hloc q hq h1, ← hloc q' hq' h1'] at he
      rw [← h2, ← h2', R'.inj hq hq' he]
  have h0' : 0 < cc (I ∩ Ioi τ) Z' s := by
    have := cap_strict hv' hi' (ckn_pos R' hs)
    rwa [cap_zero hv'] at this
  have hinj' : InjOn c'.η (Icc 0 (cc (I ∩ Ioi τ) Z' s)) := by
    intro r hr r' hr' e
    obtain ⟨q, hq, h1⟩ := exists_time hv' (T := (ck (I ∩ Ioi τ) Z' s).toNNReal) (u := r) ⟨r.2, by exact_mod_cast hr.2⟩
    obtain ⟨q', hq', h1'⟩ := exists_time hv' (T := (ck (I ∩ Ioi τ) Z' s).toNNReal) (u := r') ⟨r'.2, by exact_mod_cast hr'.2⟩
    obtain rfl : r = (runPath (I ∩ Ioi τ) Z').cap q := by exact_mod_cast h1
    obtain rfl : r' = (runPath (I ∩ Ioi τ) Z').cap q' := by exact_mod_cast h1'
    rw [hc'.η q hq, hc'.η q' hq'] at e
    rw [hi' e]
  have htr : c'.η '' Icc 0 (cc (I ∩ Ioi τ) Z' s) = e.η '' Icc 0 v := by
    refine (hc'.track hv' hi' le_rfl).trans ((run_track R' hs).trans ?_)
    ext z
    constructor
    · rintro (rfl | ⟨r, ⟨hr, hrs⟩, rfl⟩)
      · exact ⟨0, ⟨le_rfl, zero_le⟩, good_zero hp.ge⟩
      · refine ⟨cc I Z r - t, ⟨zero_le, tsub_le_tsub_right ?_ t⟩, (hloc r hr hrs).symm⟩
        rcases eq_or_lt_of_le (show r ≤ s from hrs) with h5 | h5
        · rw [h5]
        · exact (cc_lt h.run hr.1 hs.1 h5).le
    · rintro ⟨r, hr, rfl⟩
      rcases eq_or_lt_of_le hr.1 with h0 | h0
      · rw [← h0, good_zero hp.ge]; exact Or.inl rfl
      · obtain ⟨q, hq, h1, h2⟩ := ex r h0 hr.2
        exact Or.inr ⟨q, ⟨hq, h1⟩, by rw [hloc q hq h1, h2]⟩
  obtain ⟨k1, k2, -⟩ := same_past hc'.good hp.ge h0' hv0 hinj' hinj htr
    ((hc'.η _ le_rfl).trans ((run_ck R' hs).trans (hloc s hs le_rfl)))
  have hb := h.base (ckn_le h.run h.mem hs.1 (le_of_lt hs.2)) hp.rd
  have hcs : (runPath I Z).cap (ck I Z s).toNNReal = t + v := htv.symm
  have hcs' : (runPath (I ∩ Ioi τ) Z').cap (ck (I ∩ Ioi τ) Z' s).toNNReal = v := k1
  rw [show cc (I ∩ Ioi τ) Z' s = v from k1] at k2
  have hbz : ∀ y : ℂ, a.unzip t y = c.unzip t y := unzip_congr hb.2.1 h.good hp.rd.good
  have hbl : logDerivFwd a.toDrive.realDriver t = logDerivFwd c.toDrive.realDriver t := log_congr hb.2.1
  have hez : ∀ y : ℂ, c'.unzip v y = e.unzip v y := unzip_congr k2 hc'.good hp.ge
  have hel : logDerivFwd c'.toDrive.realDriver v = logDerivFwd e.toDrive.realDriver v := log_congr k2
  have key : ∀ y : ℂ, y + ((W (ck I Z s).toNNReal - W' (ck (I ∩ Ioi τ) Z' s).toNNReal : ℝ) : ℂ) =
      (y + ((-W' (ck (I ∩ Ioi τ) Z' s).toNNReal : ℝ) : ℂ)) + W (ck I Z s).toNNReal := fun y => by push_cast; ring
  have key' : ∀ y : ℂ, y = (y + ((-W' (ck (I ∩ Ioi τ) Z' s).toNNReal : ℝ) : ℂ)) + W' (ck (I ∩ Ioi τ) Z' s).toNNReal := fun y => by
    push_cast; ring
  have hfi : ∀ y ∈ H, Fi (runPath (I ∩ Ioi τ) Z') (ck (I ∩ Ioi τ) Z' s).toNNReal y =
      e.unzip v (y + ((-W' (ck (I ∩ Ioi τ) Z' s).toNNReal : ℝ) : ℂ)) := fun y hy => by
    conv_lhs => rw [key' y]
    rw [hc'.fi hv' hi' le_rfl (mem_shift hy _), hcs', hez]
  refine ⟨fun y hy => ?_, fun y hy => ?_⟩
  · rw [key, hp.rd.fi hv hi le_rfl (mem_shift hy _), hcs, rest_unzip hp.rd.good hp.ge hp.W (mem_shift hy _), hfi y hy, hbz]
  · have h1 := hc'.al hv' hi' le_rfl (mem_shift hy (-W' (ck (I ∩ Ioi τ) Z' s).toNNReal))
    rw [← key' y, hcs', hez, hel] at h1
    rw [key, hp.rd.al hv hi le_rfl (mem_shift hy _), hcs, rest_log hp.rd.good hp.ge hp.W (mem_shift hy _), h1, hfi y hy]
    unfold lg
    rw [hbz, hbl, Complex.add_im]; ring

end IGBlueprint.Lib.N40_4Fin
