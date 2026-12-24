import IGBlueprint.Lib.N80_5FinStbNxt

/-!
# Node 80.5, `LevelStubs`

`levelStubs`: in a tail coupled entrance law all level cuts are initial parts of one stub, which follows the listed ray.
Used: 79.1 in its frozen words, two pieces of its proof (`Nested`, `DrivenLines`: two lines of one field are nested; a line
continues the ray of the stub), and `GrowthVersion`.

For levels `r ≤ r'` of the listed cuts `n`, `m`: both level cuts are growths of the listed cut `max n m` (`next_eq`), and these are
nested (`same_order`). The listed cut `0` is compared with a level below `s 0` as its own growth (`own_facts`), and with a level
`s m ≤ r < s (m + 1)` through the listed cut `m` (`step_order`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal Real Classical

namespace IGBlueprint.Lib.N80_5FinStb

open IGBlueprint IGBlueprint.Lib IGBlueprint.Root80_5

variable {p : PairParameters} {M : OuterObservation} {s : ℕ → ℝ} {P : Measure (markedHistory M)}

theorem prefix_refl (c : Curve) : c.Prefix c := ⟨1, ⟨zero_le_one, le_rfl⟩, N60_4Fin.part_all _⟩

theorem prefix_trans {a b c : Curve} (h : a.Prefix b) (h' : b.Prefix c) : a.Prefix c := by
  obtain ⟨t, ht, rfl⟩ := h
  obtain ⟨u, hu, rfl⟩ := h'
  exact ⟨u * t, unitInterval.mul_mem hu ht, (N1_1.part_part c hu ht).symm⟩

/-- **The statement on one fibre.** -/
theorem Fib.stubs (F : Fib p M s P) (hp : p.good) (h79 : N79_1) (hN : QMeas.Nested p) (hD : QMeas.DrivenLines p) (hV : GrowthVersion p)
    {K : LevelIndex s → markedHistory M → AnnularCut} (hK : ∀ i, IsLevelCut p s P i (K i)) : ∀ᵐ x ∂P, StubsAt M s K x := by
  have := F.prob
  have hs : ∀ n, 0 < s n := by
    obtain ⟨x, hx⟩ := F.good.exists
    exact fun n => (hx n).2.2.1 ▸ (hx n).1.1.2.2.2.1
  have hc : ∀ i, Cut p M P i.1.1 (i.1.2 : ℝ) (K i) := fun i => ⟨(hK i).1, (hK i).2.2⟩
  have a1 : ∀ᵐ x ∂P, ∀ i, (K i x).marked := ae_all_iff.2 fun i => (hK i).2.1.mono fun x h => h.2.2.1
  have a2 : ∀ᵐ x ∂P, ∀ i, (K i x).outer = M ∧ (K i x).modulus = (i.1.2 : ℝ) ∧ (x.1 i.1.1).stub.Prefix (K i x).stub :=
    ae_all_iff.2 fun i => F.own_facts hp h79 i.2 (hc i)
  have a3 : ∀ᵐ x ∂P, ∀ i j : LevelIndex s, i.1.1 = j.1.1 → (i.1.2 : ℝ) ≤ j.1.2 → (K j x).stub.Prefix (K i x).stub :=
    ae_all_iff.2 fun i => ae_all_iff.2 fun j => eventually_imp_distrib_left.2 fun h => eventually_imp_distrib_left.2 fun h' =>
      F.same_order hp h79 hN hD i.2.1 h' j.2.2 (h ▸ hc i) (hc j)
  have a4 : ∀ᵐ x ∂P, ∀ i j : LevelIndex s, j.1.1 = i.1.1 + 1 → j.1.2 = i.1.2 → K j x = K i x :=
    ae_all_iff.2 fun i => ae_all_iff.2 fun j => eventually_imp_distrib_left.2 fun h => eventually_imp_distrib_left.2 fun h' => by
      have h1 := hc j
      rw [h, h'] at h1
      exact F.next_eq hp h79 hV hs i.2 (hc i) h1
  have a5 : ∀ᵐ x ∂P, ∀ (n : ℕ) (i : LevelIndex s), i.1.1 = n + 1 → s n ≤ (i.1.2 : ℝ) → (K i x).stub.Prefix (x.1 n).stub :=
    ae_all_iff.2 fun n => ae_all_iff.2 fun i => eventually_imp_distrib_left.2 fun h => eventually_imp_distrib_left.2 fun h' => by
      have h1 := hc i
      have h2 := i.2.2
      rw [h] at h1 h2
      exact F.step_order hp h79 hN hD hV hs h' h2 h1
  filter_upwards [a1, a2, a3, a4, a5, F.good, F.nest] with x h1 h2 h3 h4 h5 h6 h7
  have up : ∀ (k : ℕ) (i : LevelIndex s) (h : (i.1.2 : ℝ) < s (i.1.1 + k)), K ⟨(i.1.1 + k, i.1.2), i.2.1, h⟩ x = K i x := by
    intro k
    induction k with
    | zero => exact fun i h => rfl
    | succ k ih =>
      intro i h
      have h' : (i.1.2 : ℝ) < s (i.1.1 + k) := i.2.2.trans_le (F.mono.monotone (Nat.le_add_right _ _))
      exact (h4 ⟨(i.1.1 + k, i.1.2), i.2.1, h'⟩ ⟨(i.1.1 + (k + 1), i.1.2), i.2.1, h⟩ rfl rfl).trans (ih i h')
  have eq : ∀ i j : LevelIndex s, i.1.2 = j.1.2 → i.1.1 ≤ j.1.1 → K j x = K i x := by
    rintro i ⟨⟨m, r⟩, hj⟩ (hr : i.1.2 = r) (hm : i.1.1 ≤ m)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
    subst hr
    exact up k i hj.2
  have at' : ∀ (i : LevelIndex s) (N : ℕ), i.1.1 ≤ N → (i.1.2 : ℝ) < s N := fun i N h => i.2.2.trans_le (F.mono.monotone h)
  refine stubsAt_of (fun i => ⟨h1 i, (h2 i).1, (h2 i).2.1⟩) (h6 0).1.1 (fun i j hij => ?_) (fun i hi => ?_) fun i hi => ?_
  · set N := max i.1.1 j.1.1 with hNdef
    have hi := at' i N (le_max_left _ _)
    have hj := at' j N (le_max_right _ _)
    rw [← eq i ⟨(N, i.1.2), i.2.1, hi⟩ rfl (le_max_left _ _), ← eq j ⟨(N, j.1.2), j.2.1, hj⟩ rfl (le_max_right _ _)]
    exact h3 _ _ rfl (by exact_mod_cast hij)
  · rw [eq ⟨(0, i.1.2), i.2.1, hi⟩ i rfl (Nat.zero_le _)]
    exact (h2 ⟨(0, i.1.2), i.2.1, hi⟩).2.2
  · have hex : ∃ m, (i.1.2 : ℝ) < s m := ⟨_, i.2.2⟩
    obtain ⟨m, hm⟩ : ∃ m, Nat.find hex = m + 1 := Nat.exists_eq_succ_of_ne_zero fun h0 => by
      have := Nat.find_spec hex
      rw [h0] at this
      exact absurd this (not_lt.2 hi)
    have hm1 : (i.1.2 : ℝ) < s (m + 1) := hm ▸ Nat.find_spec hex
    have hm0 : s m ≤ (i.1.2 : ℝ) := not_lt.1 (Nat.find_min hex (by omega))
    have hle : m + 1 ≤ i.1.1 := hm ▸ Nat.find_min' hex i.2.2
    rw [eq ⟨(m + 1, i.1.2), i.2.1, hm1⟩ i rfl hle]
    refine prefix_trans (h5 m ⟨(m + 1, i.1.2), i.2.1, hm1⟩ rfl hm0) ?_
    rcases Nat.eq_zero_or_pos m with rfl | h0
    · exact prefix_refl _
    · exact (h7 0 m h0).1

/-- What holds almost surely under a mixture holds almost surely in almost every part. -/
theorem ae_part {X : Type*} [MeasurableSpace X] {ζ : Measure ℝ} (L : Kernel ℝ X) {R : Measure X} (hR : R = Measure.bind ζ L) {Q : X → Prop}
    (h : ∀ᵐ x ∂ R, Q x) : ∀ᵐ c ∂ζ, ∀ᵐ x ∂L c, Q x := by
  subst hR
  exact Measure.ae_ae_of_ae_bind L.measurable.aemeasurable h

/-- **`LevelStubs`** for a tail coupled entrance law. -/
theorem levelStubs (p : PairParameters) (hp : p.good) (h79 : N79_1) (hN : QMeas.Nested p) (hD : QMeas.DrivenLines p) (hV : GrowthVersion p) :
    LevelStubs p (TailCoupled p) := by
  intro M _ hMm s μ hsel R hR ζ _ L _ hRL hfib hT
  have hgood : ∀ᵐ x ∂ R, (∀ n, Good p (x.1 n) ∧ (x.1 n).outer = M ∧ (x.1 n).modulus = s n ∧ (x.1 n).window ≤ big M) ∧
      ∀ i n, i < n → (x.1 n).stub.StrictPrefix (x.1 i).stub := by
    have h1 : ∀ n, ∀ᵐ x ∂ R, (x.1 n).marked ∧ (x.1 n).separated ∧ (x.1 n).outer = M ∧ (x.1 n).modulus = s n := by
      intro n
      refine ae_of_ae_map (p := fun I : AnnularCut => I.marked ∧ I.separated ∧ I.outer = M ∧ I.modulus = s n) (meas_cut n).aemeasurable ?_
      rw [(hR.1 n).1]
      refine (withDensity_absolutelyContinuous _ _).ae_le ?_
      exact (hsel.2.2.1 n).2.mono fun I h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
    filter_upwards [ae_all_iff.2 h1, hR.2.2.1] with x hx hx2
    refine ⟨fun n => ⟨⟨(hx n).1, (hx n).2.1, ?_⟩, (hx n).2.2.1, (hx n).2.2.2, ?_⟩, hx2.2.2⟩
    · rw [(hx n).2.2.1]; exact hMm
    · exact interior_mono (preimage_mono ((subset_iUnion (fun n => (x.1 n).region) n).trans hx2.2.1.subset))
  filter_upwards [hfib, hT, ae_part L hRL hgood] with c hc hTc hg
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ K hK
  have F : Fib p M s (L c) :=
    ⟨hc.1, hsel.1, hsel.2.1, hg.mono fun x h => h.1, hg.mono fun x h => h.2, hc.2.2.1, hTc⟩
  exact F.stubs hp h79 hN hD hV hK

end IGBlueprint.Lib.N80_5FinStb
