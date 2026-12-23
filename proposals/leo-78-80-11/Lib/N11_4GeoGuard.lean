import IGBlueprint.Lib.N11_4GeoKeep
import IGBlueprint.Lib.N11_4AdmFix

/-!
# Node 11.4: the clause `Guarded` from the held tubes

`guarded_of_held`: labels with `Geom`, `Data.Tight` and `Data.Held` satisfy `Guarded` (`N11_4AdmFix`) for
the realized triples.  The discs of two labels of one configuration are apart at all levels; a free end
starts above the discs of the neighbour (`HeldTo.below`); and a bank which has climbed past a gate of the
test stays there (`Climbs`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N11_4Geo
open IGBlueprint IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4GeoA IGBlueprint.Lib.N11_4Fix

/-- The patch in which a curve that follows a tube is, and the order of these patches. -/
theorem follows_order {T : Tube} {c : Curve} (h : T.follows c) {u v : ℝ} (hu : u ∈ unitInterval)
    (hv : v ∈ unitInterval) (huv : u ≤ v) :
    ∃ k l, k ≤ l ∧ l < T.n ∧ c.run u ∈ T.patch k ∧ c.run v ∈ T.patch l := by
  obtain ⟨a, ⟨a0, a1, amono⟩, hc⟩ := h
  have mono : ∀ i j, i ≤ j → j ≤ T.n → a i ≤ a j := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ j _ ih => exact fun hj => (ih (by omega)).trans (amono j (by omega))
  have part_mem : ∀ i, i < T.n → ∀ x ∈ Icc (a i) (a (i + 1)), c.run x ∈ T.patch i := by
    intro i hi x hx
    apply hc i hi
    rw [N15_1.trace_part c (a0 ▸ mono 0 i (Nat.zero_le _) hi.le) (amono i hi)
      (a1 ▸ mono (i + 1) T.n hi le_rfl)]
    exact ⟨x, hx, rfl⟩
  have find : ∀ n ≤ T.n, ∀ x, 0 ≤ x → x ≤ a n → 0 < n → ∃ i < n, x ∈ Icc (a i) (a (i + 1)) := by
    intro n
    induction n with
    | zero => exact fun _ _ _ _ h => absurd h (lt_irrefl 0)
    | succ n ih =>
      intro hn x h0 hx _
      rcases le_or_gt (a n) x with h1 | h1
      · exact ⟨n, Nat.lt_succ_self n, h1, hx⟩
      · rcases Nat.eq_zero_or_pos n with rfl | hpos
        · rw [a0] at h1; exact absurd h0 (not_le.2 h1)
        · obtain ⟨i, hi, hxi⟩ := ih (by omega) x h0 h1.le hpos
          exact ⟨i, hi.trans (Nat.lt_succ_self n), hxi⟩
  have hn : 0 < T.n := by
    rcases Nat.eq_zero_or_pos T.n with h | h
    · rw [h, a0] at a1; exact absurd a1 (by norm_num)
    · exact h
  obtain ⟨k, hk, hku⟩ := find T.n le_rfl u hu.1 (a1 ▸ hu.2) hn
  obtain ⟨l, hl, hlv⟩ := find T.n le_rfl v hv.1 (a1 ▸ hv.2) hn
  rcases le_or_gt k l with hkl | hkl
  · exact ⟨k, l, hkl, hl, part_mem k hk u hku, part_mem l hl v hlv⟩
  · have h1 : a (l + 1) ≤ a k := mono _ _ hkl hk.le
    have h2 : u = v := le_antisymm huv (hlv.2.trans (h1.trans hku.1))
    exact ⟨l, l, le_rfl, hl, h2 ▸ part_mem l hl v hlv, part_mem l hl v hlv⟩

theorem run_mem (c : Curve) {u : ℝ} (hu : u ∈ unitInterval) : c.run u ∈ c.trace := ⟨u, hu, rfl⟩

/-- A curve moved along the end runs through the moved points of the curve, on a clock. -/
theorem moved_clock (e : End) (t : ℝ) (c : Curve) {u v : ℝ} (hu : u ∈ unitInterval)
    (hv : v ∈ unitInterval) (huv : u ≤ v) :
    ∃ u' ∈ unitInterval, ∃ v' ∈ unitInterval, u' ≤ v' ∧
      (movedTo e t c).run u = dilation (Real.exp (e.sign * t)) (c.run u') ∧
      (movedTo e t c).run v = dilation (Real.exp (e.sign * t)) (c.run v') := by
  have hG : ContinuousOn (dilation (Real.exp (e.sign * t)) ∘ c.run) unitInterval :=
    (N11_4GeoA.dil_cont _).comp_continuousOn (N11_3Fin.run_cont c)
  obtain ⟨φ, h1, h2, h3, h4, h4', h5, h6⟩ := _root_.IGBlueprint.Lib.N11_1FinFin.clock_exists hG
  obtain ⟨u', hu', eu⟩ := h5 u hu
  obtain ⟨v', hv', ev⟩ := h5 v hv
  have ru : (movedTo e t c).run u = dilation (Real.exp (e.sign * t)) (c.run u') := by
    rw [← eu]; exact h6 u' hu'
  have rv : (movedTo e t c).run v = dilation (Real.exp (e.sign * t)) (c.run v') := by
    rw [← ev]; exact h6 v' hv'
  rcases huv.eq_or_lt with rfl | hlt
  · exact ⟨u', hu', u', hu', le_rfl, ru, ru⟩
  · refine ⟨u', hu', v', hv', ?_, ru, rv⟩
    by_contra hc
    have := h1 hv' hu' (not_le.1 hc).le
    rw [eu, ev] at this
    exact absurd this (not_le.2 hlt)

/-- `reach`, in the frame of the configuration. -/
theorem reach_of {e : End} {L s n m : ℝ} {S : Tube} (h : HeldTo e L S n m) :
    2 ≤ S.n ∧ patchAt e s S (S.n - 2) ⊆ e.near (s + (n + 7 / 4) * L) := by
  refine ⟨h.two, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  rw [add_comm]
  exact (dil_near e s _ z).2 (h.reach hz)

/-- `off`: the discs are apart, and the free end of `T` is above the discs of `S`. -/
theorem off_of {e : End} {L s t n m k' : ℝ} {S T : Tube} (h : HeldTo e L S n m)
    (hT : T.patch (T.n - 1) = e.near (k' * L)) (hle : m * L + s ≤ k' * L + t)
    (hd : ∀ k l, k + 1 < S.n → l + 1 < T.n →
      Disjoint (closure (patchAt e s S k)) (closure (patchAt e t T l)))
    {c : Curve} (hc : T.follows c) {k : ℕ} (hk : k + 1 < S.n) :
    Disjoint (movedTo e t c).trace (closure (patchAt e s S k)) := by
  rw [trace_movedTo, Set.disjoint_left]
  rintro _ ⟨z, hz, rfl⟩ hzS
  obtain ⟨u, hu, rfl⟩ := hz
  obtain ⟨-, l, -, hl, -, hzl⟩ := follows_order hc hu hu le_rfl
  by_cases h1 : l + 1 < T.n
  · exact Set.disjoint_left.1 (hd k l hk h1) hzS (subset_closure ⟨_, hzl, rfl⟩)
  · obtain rfl : l = T.n - 1 := by omega
    rw [hT] at hzl
    have h2 := near_mono e hle ((dil_near e t _ _).2 hzl)
    rw [closure_patchAt] at hzS
    obtain ⟨w, hw, hwz⟩ := hzS
    rw [← hwz] at h2
    exact Set.disjoint_left.1 (h.below k hk) hw ((dil_near e s _ w).1 h2)

/-- `rise`: a gate of `T` at the height `g` in its own frame. -/
theorem rise_of {e : End} {L s t n g : ℝ} {T : Tube} (h : Climbs e L T g) (hg : g * L + t = n * L + s + L)
    {c : Curve} (hc : T.follows c) {u v : ℝ} (hu : u ∈ unitInterval) (hv : v ∈ unitInterval)
    (huv : u ≤ v) (h1 : (movedTo e t c).run u ∈ e.near (s + (n + 5 / 4) * L)) :
    (movedTo e t c).run v ∈ e.near (s + (n + 3 / 4) * L) := by
  obtain ⟨u', hu', v', hv', huv', ru, rv⟩ := moved_clock e t c hu hv huv
  rw [ru, show s + (n + 5 / 4) * L = (g + 1 / 4) * L + t by linarith, dil_near] at h1
  rw [rv, show s + (n + 3 / 4) * L = (g - 1 / 4) * L + t by linarith, dil_near]
  obtain ⟨k, l, hkl, hl, hk', hl'⟩ := follows_order hc hu' hv' huv'
  exact h k l hkl hl (Set.not_disjoint_iff.2 ⟨_, hk', h1⟩) hl'

/-- The closed discs of two labels whose chords are far are apart, at all levels. -/
theorem disc_pair {ρ L h μ D o o' : ℝ} {e : End} {c c' : Curve} {S T : Tube}
    (K : Setting ρ (30 * L) h (40 * L) μ c c')
    (r : |e.sign * (D + o) - h| + 30 * L + 1 ≤ 40 * L)
    (r' : |e.sign * (D + o') - h| + 30 * L + 1 ≤ 40 * L)
    (hT : ∀ k, k + 1 < S.n →
      Hugs ρ (30 * L) (e.sign * (D + o)) (e.sign * (D + o)) c (closure (S.patch k)))
    (hT' : ∀ k, k + 1 < T.n →
      Hugs ρ (30 * L) (e.sign * (D + o')) (e.sign * (D + o')) c' (closure (T.patch k))) :
    ∀ k l, k + 1 < S.n → l + 1 < T.n →
      Disjoint (closure (patchAt e o S k)) (closure (patchAt e o' T l)) := by
  intro k l hk hl
  have fr : ∀ v : ℝ, e.sign * D + e.sign * v = e.sign * (D + v) := fun v => (mul_add _ _ _).symm
  have q : Hugs ρ (30 * L) (e.sign * D) (e.sign * (D + o)) c (closure (patchAt e o S k)) := by
    rw [closure_patchAt]; exact (hT k hk).frame _ _ (fr o)
  have q' : Hugs ρ (30 * L) (e.sign * D) (e.sign * (D + o')) c' (closure (patchAt e o' T l)) := by
    rw [closure_patchAt]; exact (hT' l hl).frame _ _ (fr o')
  exact K.disjoint q q' r r'

/-- The clause, from the held tubes. -/
theorem guarded_of_held {p : Profile} {e : End} {L ρ δ : ℝ} {T : BandTests} {d : Data}
    (hT : T.valid p e 40 L (fun i => gates i * L)) (hL1 : 1 ≤ L) (hρ0 : 0 < ρ)
    (hρ1 : ρ ≤ 1 / 16) (hρ2 : ρ ≤ T.margin / 16) (hg : Geom d p e L δ) (ht : d.Tight ρ p e L)
    (hh : d.Held p e L) : Guarded (d.labels (d.Realized p e L T)) p e L := by
  have hL : 0 < L := by linarith
  -- the two offsets of a realized triple are equal or differ by one unit
  have offs : ∀ {i h j a b}, d.Realized p e L T i h j a b →
      ((max a b : ℕ) : ℝ) = a ∨ ((max a b : ℕ) : ℝ) = a + 1 := by
    rintro i h j a b ⟨ha, hb, -⟩
    have : max a b = a ∨ max a b = a + 1 := by omega
    rcases this with h | h
    · exact Or.inl (by rw [h])
    · exact Or.inr (by rw [h]; push_cast; ring)
  have discs : ∀ {i h j a b}, d.Realized p e L T i h j a b → ∀ s, e.wallValue (p.wall s) ≠ 0 →
      (∀ k l, k + 1 < (d.mid i).broad.n → l + 1 < (d.edge h s).broad.n →
        Disjoint (closure (patchAt e (a * L) (d.mid i).broad k))
          (closure (patchAt e (((max a b : ℕ) : ℝ) * L) (d.edge h s).broad l))) ∧
      ∀ k l, k + 1 < (d.mid i).longer.n → l + 1 < (d.edge h s).broad.n →
        Disjoint (closure (patchAt e (a * L) (d.mid i).longer k))
          (closure (patchAt e (((max a b : ℕ) : ℝ) * L) (d.edge h s).broad l)) := by
    intro i h j a b hf s hs
    obtain ⟨D, u, v, c, ⟨a0, at', -, -, t1⟩, ⟨Ui, Ui2⟩, -, Uc, -, -, -, Suc, -, -⟩ :=
      config (d := d) hT hL hρ0 hρ1 hρ2 hg.narrower hf
    have aL := at'.trans t1
    have t0 := a0.trans at'
    obtain ⟨-, -, Ti⟩ := held (ht.mid i) Ui
    obtain ⟨-, -, Te⟩ := held (ht.edge h s hs) (Uc s hs)
    exact ⟨disc_pair (Suc s) (level_near a0 aL a0 aL hL1) (level_near t0 t1 a0 aL hL1)
        (Ti _ rfl) (Te _ rfl),
      disc_pair (Suc s) (level_near a0 aL a0 aL hL1) (level_near t0 t1 a0 aL hL1)
        (held_long (ht.long i) Ui Ui2) (Te _ rfl)⟩
  refine ⟨hh.lane, fun i h j a b hf s hs => ?_, fun i h j a b hf s hs => ?_⟩
  · obtain ⟨-, k8, k9⟩ := hh.edge h s hs
    have ht' := offs hf
    refine ⟨reach_of (hh.mid i), fun c hc _ k hk => ?_, fun c hc _ u hu v hv huv h1 => ?_⟩
    · refine off_of (hh.mid i) (hg.edgeEnd h s hs) ?_ (discs hf s hs).1 hc hk
      rcases ht' with h | h <;> rw [h] <;> linarith
    · rcases ht' with h | h
      · exact rise_of k9 (by rw [h]; ring) hc hu hv huv h1
      · exact rise_of k8 (by rw [h]; ring) hc hu hv huv h1
  · obtain ⟨k13, k14⟩ := hh.long i
    have ht' := offs hf
    refine ⟨reach_of (hh.edge h s hs).1, fun c hc _ k hk => ?_, fun c hc _ u hu v hv huv h1 => ?_⟩
    · refine off_of (hh.edge h s hs).1 (hg.midEnd i).2 ?_
        (fun k l hk hl => ((discs hf s hs).2 l k hl hk).symm) hc hk
      rcases ht' with h | h <;> rw [h] <;> linarith
    · rcases ht' with h | h
      · exact rise_of k13 (by rw [h]; ring) hc hu hv huv h1
      · exact rise_of k14 (by rw [h]; ring) hc hu hv huv h1

end IGBlueprint.Lib.N11_4Geo
