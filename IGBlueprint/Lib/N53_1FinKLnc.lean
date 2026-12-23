import IGBlueprint.Lib.N53_1FinKBet
import IGBlueprint.Lib.N53_1FinKLau

/-!
# Node 53.1, `HostStep`: the short curves are curves from the label

`lnc_of`: a family of curves in open sets which shrink to the label `x`, each one a prefix of the curves of the larger sets, gives the data `Lnc`.
`disk_data`: the sets of a sequence of travel disks which shrink to `x`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N53_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N36_2Fin (ang)
open IGBlueprint.Lib.N43_1Fin (Basis)
open IGBlueprint.Lib.N47_2Fin.Pie (cds Ix)

local notation "I" => unitInterval

variable {ι : Type} {K : ℝ} {q : ℕ → ℂ} {w : ι → Window × Window} {h : HField} {x : ℂ}

/-- A prefix has the same first point. -/
theorem pre_zero {c c' : Curve} (h : c.Prefix c') : c.run 0 = c'.run 0 := by
  obtain ⟨t, -, rfl⟩ := h
  exact N47_3Fin.run_part_zero _ _ _

/-- The sets of the short curves. -/
structure Shr (U : ℕ → Set ℂ) (x : ℂ) : Prop where
  opn : ∀ j, IsOpen (U j)
  mem : ∀ j, x ∈ U j
  sm : ∀ ε > 0, ∃ j, closure (U j) ⊆ ball x ε
  cpt : ∀ j, IsCompact (closure (U j))
  conn : ∀ j, IsConnected (closure (U j))
  sub : ∀ j, closure (U j) ⊆ H

theorem Shr.small {U : ℕ → Set ℂ} (S : Shr U x) {W : Set ℂ} (hW : IsOpen W) (hx : x ∈ W) : ∃ i, closure (U i) ⊆ W := by
  obtain ⟨ε, hε, h1⟩ := Metric.isOpen_iff.1 hW x hx
  obtain ⟨i, hi⟩ := S.sm ε hε
  exact ⟨i, hi.trans h1⟩

/-- **The data `Lnc` of the short curves.** -/
theorem lnc_of (hw : Basis (points hWin) w) {n : ℕ} (hn : q n = x) {U : ℕ → Set ℂ} (S : Shr U x) (e : Side) {c : ℕ → Curve}
    (tr : ∀ j, (c j).trace ⊆ pt '' closure (U j)) (pre : ∀ i j, U i ⊆ U j → (c i).Prefix (c j))
    (cod : ∀ p : Ix q w, q p.1.1 = x → ∀ j, U j ⊆ points (w p.1.2).1 → (c j).Prefix (cds (dual K) (ang e) q w h p))
    (loc : ∀ p : Ix q w, LocI (cds (dual K) (ang e) q w h p)) (non : ∀ j, ∃ r ∈ I, (c j).run r ≠ (c j).run 0) (j : ℕ) :
    Lnc K q w h x e (closure (U j)) (c j) := by
  have hcode : ∃ p : Ix q w, (c j).Prefix (cds (dual K) (ang e) q w h p) := by
    obtain ⟨l, h1, -⟩ := hw.ex (closure (U j)) H (S.cpt j) (S.conn j) hWin.isOpen (S.sub j) subset_rfl
    exact ⟨⟨(n, l), by show q n ∈ _; rw [hn]; exact h1 (subset_closure (S.mem j))⟩, cod _ hn j (subset_closure.trans h1)⟩
  refine ⟨?_, tr j, ?_, fun p hp => ?_, hcode⟩
  · obtain ⟨y, hy, hy'⟩ := tr j ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
    by_contra hne
    have hxy : x ∈ ({y}ᶜ : Set ℂ) := fun h' => hne (by rw [← hy', h'])
    obtain ⟨i, hi⟩ := S.small ((S.opn j).inter isOpen_compl_singleton) ⟨S.mem j, hxy⟩
    have h1 := pre_zero (pre i j (subset_closure.trans (hi.trans inter_subset_left)))
    obtain ⟨y', a1, a2⟩ := tr i ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
    exact (hi a1).2 (OnePoint.coe_injective (a2.trans (h1.trans hy'.symm)))
  · obtain ⟨p, hp⟩ := hcode
    obtain ⟨σ, s1, s2, s3, s4, s5⟩ := pre_clk hp (non j)
    obtain ⟨r, hr, hne⟩ := non j
    have z0 : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
    have z1 : (1 : ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
    have h' := (loc p).resolve_left fun h' => hne (by rw [← s5 r hr, ← s5 0 z0, h' _ (s3 hr), h' _ (s3 z0)])
    intro t ht
    have ht' : t ∈ I := ⟨ht.1.le, ht.2.le⟩
    obtain ⟨d, hd, hi⟩ := h' (σ t) ⟨s4 ▸ s2 z0 ht' ht.1, (s2 ht' z1 ht.2).trans_le (s3 z1).2⟩
    have h2 : ∀ᶠ r in 𝓝[>] t, σ r < d ∧ r ∈ Ioo t 1 := by
      refine Filter.Eventually.and ?_ (Ioo_mem_nhdsGT ht.2)
      exact ((s1.continuousAt (Icc_mem_nhds ht.1 ht.2)).eventually_lt_const hd).filter_mono nhdsWithin_le_nhds
    obtain ⟨r, h3, h4⟩ := h2.exists
    have hr' : r ∈ I := ⟨ht.1.le.trans h4.1.le, h4.2.le⟩
    refine ⟨r, h4.1, fun a ha b hb e' => ?_⟩
    have ha' : a ∈ I := ⟨ht'.1.trans ha.1, ha.2.trans hr'.2⟩
    have hb' : b ∈ I := ⟨ht'.1.trans hb.1, hb.2.trans hr'.2⟩
    rw [← s5 a ha', ← s5 b hb'] at e'
    have m := s2.monotoneOn
    exact s2.injOn ha' hb' (hi ⟨m ht' ha' ha.1, (m ha' hr' ha.2).trans h3.le⟩ ⟨m ht' hb' hb.1, (m hb' hr' hb.2).trans h3.le⟩ e')
  · have h1 : x ∈ points (w p.1.2).1 := hp ▸ p.2
    obtain ⟨i, hi⟩ := S.small ((S.opn j).inter (w p.1.2).1.isOpen) ⟨S.mem j, h1⟩
    have h2 := subset_closure.trans hi
    exact ⟨c i, pre i j (h2.trans inter_subset_left), cod p hp i (h2.trans inter_subset_right), non i⟩

/-- **The travel disks.** -/
theorem shr_disks (hx : x ∈ H) : ∃ D : ℕ → TravelDisk, (∀ j, (D j).allowed hWin) ∧ (∀ j, x ∈ points (D j).inside) ∧ Shr (fun j => points (D j).inside) x := by
  obtain ⟨D, h1, h2, h3⟩ := exists_disks hx
  have hb : ∀ j, points (D j).inside = ball (D j).z (D j).r := fun j => isOpen_ball.interior_eq
  refine ⟨D, h1, h2, fun j => (D j).inside.isOpen, h2, h3, fun j => ?_, fun j => ?_, fun j => ?_⟩
  · show IsCompact (closure (points (D j).inside))
    rw [hb]; exact isBounded_ball.isCompact_closure
  · show IsConnected (closure (points (D j).inside))
    exact ⟨⟨x, subset_closure (h2 j)⟩, by rw [hb]; exact (convex_ball _ _).isPreconnected.closure⟩
  · have h4 := (h1 j).2.2.2
    refine Subset.trans ?_ (h4.trans sdiff_subset)
    refine closure_mono ?_
    have h5 : points (D j).outer = ball (D j).z (3 * (D j).r) := isOpen_ball.interior_eq
    show points (D j).inside ⊆ _
    rw [hb, h5]; exact ball_subset_ball (by linarith [(h1 j).1])

end IGBlueprint.Lib.N53_1Fin
