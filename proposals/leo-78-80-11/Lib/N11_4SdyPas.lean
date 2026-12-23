import IGBlueprint.Lib.N12_2FinLau

/-!
# Node 11.4, `StayStep`: a pass which runs along its bank stays there

`gap`: an interval of the bank contains an interval which misses the active pieces. `rest_on`: a pass whose path contains an interval
of the bank, with no positive wall value beyond it, contains the bank beyond it.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N11_4Sdy

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N7_3Fin
open IGBlueprint.Lib.N9_3Fin (Cht pieceOf Rim)
open IGBlueprint.Lib.N10_7Fin
open IGBlueprint.Lib.N12_2Fin (bp bp_cont bp_inj Thn thn_cht times conn_mid conn_end ready_val)

variable {p : Pass}

/-- The part of the path drawn from the cursor `n`. -/
def bit (p : Pass) (n : ℕ) : Set Sph := (p.cursor n).chart '' (pieceOf p.k p.side (p.cursor n)).trace

/-- A closed set without real interval misses a part of each interval of the bank. -/
theorem gap_one {Q : Set Sph} (hQ : IsClosed Q) (hT : Thn Q) (s : Side) {a b : ℝ} (hab : a < b) :
    ∃ a' b' : ℝ, a ≤ a' ∧ a' < b' ∧ b' ≤ b ∧ ∀ y ∈ Icc a' b', bp s y ∉ Q := by
  obtain ⟨y, hy, hyQ⟩ : ∃ y ∈ Icc ((2*a+b)/3) ((a+2*b)/3), bp s y ∉ Q := by
    cases s
    · obtain ⟨z, hz, h⟩ := hT (-((a+2*b)/3)) (-((2*a+b)/3)) (by linarith)
      exact ⟨-z, ⟨by linarith [hz.2], by linarith [hz.1]⟩, by simpa [bp, Side.sign] using h⟩
    · obtain ⟨z, hz, h⟩ := hT ((2*a+b)/3) ((a+2*b)/3) (by linarith)
      exact ⟨z, hz, by simpa [bp, Side.sign] using h⟩
  obtain ⟨ε, hε, h⟩ := Metric.isOpen_iff.1 (hQ.isOpen_compl.preimage (bp_cont s)) y hyQ
  refine ⟨y, min (y + ε/2) b, by linarith [hy.1], lt_min (by linarith) (by linarith [hy.2]), min_le_right _ _, fun z hz => ?_⟩
  refine h ?_
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith [hz.1, hz.2.trans (min_le_left _ _)]

theorem gap (hk : ordinary p.k) (hu : p.data.valid) (hR : Regular p) {m : ℕ} (h0 : (p.cursor m).done = false) {a b : ℝ} (hab : a < b) :
    ∃ a' b' : ℝ, a ≤ a' ∧ a' < b' ∧ b' ≤ b ∧ ∀ n ≤ m, (p.cursor n).w.ready → ∀ y ∈ Icc a' b', bp p.side y ∉ bit p n := by
  have key : ∀ N ≤ m + 1, ∃ a' b' : ℝ, a ≤ a' ∧ a' < b' ∧ b' ≤ b ∧
      ∀ n < N, (p.cursor n).w.ready → ∀ y ∈ Icc a' b', bp p.side y ∉ bit p n := by
    intro N
    induction N with
    | zero => exact fun _ => ⟨a, b, le_rfl, hab, le_rfl, fun n hn => absurd hn (Nat.not_lt_zero n)⟩
    | succ N ih =>
      intro hN
      obtain ⟨a₁, b₁, h1, h2, h3, h4⟩ := ih (by omega)
      by_cases hr : (p.cursor N).w.ready
      · have hd := nd_le h0 (show N ≤ m by omega)
        have hT := (st_all hk hu hR N hd).1.trav
        have hw := (N12_1Fin.piece_walk hk hu hR hd).1
        have hc : IsClosed (bit p N) :=
          (((N9_8.isClosed_trace _).isCompact).image_of_continuousOn (hT.emb.cht.cont.mono hw.sub)).isClosed
        have ht : Thn (bit p N) := by
          refine thn_cht hT.emb.cht hw.sub ?_
          unfold pieceOf
          rw [ite_eq_left hr]
          exact (hR N hd hr).thin
        obtain ⟨a₂, b₂, g1, g2, g3, g4⟩ := gap_one hc ht p.side h2
        refine ⟨a₂, b₂, h1.trans g1, g2, g3.trans h3, fun n hn hr' y hy => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hn with h | h
        · exact h4 n h hr' y ⟨g1.trans hy.1, hy.2.trans g3⟩
        · subst h; exact g4 y hy
      · refine ⟨a₁, b₁, h1, h2, h3, fun n hn hr' y hy => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hn with h | h
        · exact h4 n h hr' y hy
        · subst h; exact absurd hr' hr
  obtain ⟨a', b', h1, h2, h3, h4⟩ := key (m + 1) le_rfl
  exact ⟨a', b', h1, h2, h3, fun n hn => h4 n (by omega)⟩

/-- **A pass which runs along its bank stays there**, if no positive wall value follows. -/
theorem rest_on (hk : ordinary p.k) (hu : p.data.valid) (hR : Regular p) {y₀ y₁ : ℝ} (hy : y₀ < y₁)
    (h : ∀ y ∈ Icc y₀ y₁, bp p.side y ∈ p.arc.trace)
    (hv : ∀ x z, y₀ ≤ x → x < z → ∃ r ∈ Ioo x z, p.data.val r ≤ 0) : ∀ y, y₁ ≤ y → bp p.side y ∈ p.arc.trace := by
  obtain ⟨m, m0, m1⟩ := exists_end hk hu hR
  obtain ⟨τ, t1, -, t3, -⟩ := times hk hu hR m0
  obtain ⟨a, b, a1, ab, b1, hgap⟩ := gap hk hu hR m0 hy
  obtain ⟨j, hj, h2⟩ := (arc_pieces hk hu hR m0 m1).1 (h a ⟨a1, ab.le.trans b1⟩)
  have hrj : ¬ (p.cursor j).w.ready := fun hr => hgap j hj hr a ⟨le_rfl, ab.le⟩ h2
  have pos : τ j ≤ a ∧ (j < m → a ≤ τ (j + 1)) := by
    rcases hj.lt_or_eq with h4 | rfl
    · rw [conn_mid hk hu hR (nd_le m0 (show j + 1 ≤ m from h4)) hrj (t1 j hj) (t1 (j + 1) h4)] at h2
      obtain ⟨y, hy, e⟩ := h2
      obtain rfl := bp_inj _ e
      exact ⟨hy.1, fun _ => hy.2⟩
    · rw [conn_end hk hu hR m0 m1 hrj (t1 j hj)] at h2
      rcases h2 with e | ⟨y, hy, e⟩
      · exact absurd e (OnePoint.coe_ne_infty _)
      · obtain rfl := bp_inj _ e
        exact ⟨hy, fun h => absurd h (lt_irrefl _)⟩
  have hnr : ∀ n, j ≤ n → n ≤ m → ¬ (p.cursor n).w.ready := fun n h1 hn hr => by
    rcases h1.eq_or_lt with rfl | h3
    · exact hrj hr
    obtain ⟨t', ht', h5⟩ := ready_val hk hu hR (nd_le m0 hn) hr (t1 n hn)
    have h6 : τ (j + 1) ≤ τ n := by
      rcases (show j + 1 ≤ n from h3).eq_or_lt with h7 | h7
      · rw [h7]
      · exact (t3 _ _ h7 hn).le
    obtain ⟨r, hr1, hr2⟩ := hv (τ n) t' ((a1.trans (pos.2 (by omega))).trans h6) ht'
    linarith [h5 r hr1]
  intro y hy'
  have hy0 : τ j ≤ y := pos.1.trans ((ab.le.trans b1).trans hy')
  by_contra hno
  have key : ∀ n, j ≤ n → n ≤ m → τ n ≤ y := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact fun _ => hy0
    | succ n hn ih =>
      intro hnm
      by_contra h4
      refine hno ((arc_pieces hk hu hR m0 m1).2 ⟨n, by omega, ?_⟩)
      rw [conn_mid hk hu hR (nd_le m0 hnm) (hnr n hn (by omega)) (t1 n (by omega)) (t1 _ hnm)]
      exact ⟨y, ⟨ih (by omega), (not_le.1 h4).le⟩, rfl⟩
  refine hno ((arc_pieces hk hu hR m0 m1).2 ⟨m, le_rfl, ?_⟩)
  rw [conn_end hk hu hR m0 m1 (hnr m hj le_rfl) (t1 m le_rfl)]
  exact Or.inr ⟨y, key m hj le_rfl, rfl⟩

end IGBlueprint.Lib.N11_4Sdy

end
