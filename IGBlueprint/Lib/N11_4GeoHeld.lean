import IGBlueprint.Lib.N11_4GeoLabel
import IGBlueprint.Lib.N11_4GeoCut

/-!
# Node 11.4: the tubes of a cell are held and climb

For the model `μ` of a cell with all the gates: the last disc of the broad tube is beyond
`(n1 + 7/4) L` (`cell_reach`), all its discs are below the free ends of the neighbours (`cell_below`), and
each tube climbs at the gates below its last patch (`cell_climbs`).  The centres of the discs run along `μ`,
their order is that of `Ordered`, and `noReturn` of `μ` gives the rest.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N11_4Geo
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4La IGBlueprint.Lib.N11_4Fam
open IGBlueprint.Lib.N11_4Md (box boxPatch tubeOf turn_turn)
attribute [local irreducible] sdist

local notation "I" => unitInterval

theorem level_low {h : ℝ} {z : Sph} (h0 : z ≠ pt 0) : low h z → level z < h := by
  rintro (h1 | ⟨-, h1⟩)
  · exact absurd h1 h0
  · exact h1

theorem le_level {h : ℝ} {z : Sph} (h1 : z ≠ pole) (hz : ¬ low h z) : h ≤ level z :=
  not_lt.1 fun hl => hz (Or.inr ⟨h1, hl⟩)

theorem mem_near_level {e : End} {d : ℝ} {q : Sph} (h0 : e.turn q ≠ pt 0) (h1 : e.turn q ≠ pole) :
    q ∈ e.near d ↔ level (e.turn q) < -d :=
  ⟨fun h => level_low h0 h, fun h => Or.inr ⟨h1, h⟩⟩

section
variable {e : End} {L r n1 n2 r' ρ δ : ℝ} {μ : Curve} (C : Cell e L r n1 n2 μ)

/-- The level of a centre. -/
theorem centre_level (hL : 0 < L) {i : ℕ} (hi : i < C.K) :
    μ.run (C.p i) ≠ pt 0 ∧ μ.run (C.p i) ≠ pole ∧ |level (μ.run (C.p i))| ≤ 25 * L := by
  set w := e.turn (μ.run (C.p i)) with hw
  have hwd : w ∈ N11_4D.disc w C.ρ := by
    change sdist w w < C.ρ
    rw [CurveBorel.sdist_self]
    exact C.ρ0
  have hwn := (C.disc i hi hwd).1
  rw [N11_4Md.mem_near, neg_neg, hw, turn_turn] at hwn
  have hwh := C.centre i hi.le
  obtain ⟨h0, h1⟩ := ne_of_high_low hwh hwn
  refine ⟨h0, h1, ?_⟩
  have h2 : -(21 * L) < level (μ.run (C.p i)) := by
    rcases hwh with h | ⟨-, h⟩
    · exact absurd h h1
    · exact h
  have h3 := level_low h0 hwn
  rw [abs_le]
  constructor <;> linarith

/-- Points within the radius of a centre have its level, up to `1`. -/
theorem level_of_close (hs : Scale ρ L δ r r') {i : ℕ} (hi : i < C.K) {z : Sph}
    (hz : sdist (μ.run (C.p i)) z ≤ C.ρ) :
    z ≠ pt 0 ∧ z ≠ pole ∧ |level z - level (μ.run (C.p i))| ≤ 1 := by
  have hL : 0 < L := by linarith [hs.L1]
  obtain ⟨h0, h1, h2⟩ := centre_level C hL hi
  obtain ⟨h3, h4, h5⟩ := hs.rel _ z h0 h1 h2 (by linarith [C.ρr, hs.r4, hs.δ0])
  exact ⟨h3, h4, level_close h0 h1 h3 h4
    (h5.trans_le (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)))⟩

theorem level_of_disc (hs : Scale ρ L δ r r') {i : ℕ} (hi : i < C.K) {q : Sph}
    (hq : q ∈ closure (N11_4D.disc (e.turn (μ.run (C.p i))) C.ρ)) :
    e.turn q ≠ pt 0 ∧ e.turn q ≠ pole ∧ |level (e.turn q) - level (μ.run (C.p i))| ≤ 1 := by
  refine level_of_close C hs hi ?_
  have h := N11_4Ce.closure_disc hq
  rwa [← N11_4Md.sdist_turn e, turn_turn] at h

theorem centres_anti {i j : ℕ} (hij : i ≤ j) (hj : j ≤ C.K) : C.p j ≤ C.p i := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (C.ord.anti j (by omega)).trans (ih (by omega))

/-- The patch of a disc, closed, lies in the closed disc. -/
theorem closure_mid {n : ℝ} {M k : ℕ} (hk : k ≠ 0) (hkM : k ≤ M) :
    closure ((tubeOf e C.H μ C.p C.ρ L n M).patch k) ⊆
      closure (N11_4D.disc (e.turn (μ.run (C.p (k - 1)))) C.ρ) := closure_mono (patch_mid C hk hkM)

theorem patch_first (n : ℝ) (M : ℕ) :
    (tubeOf e C.H μ C.p C.ρ L n M).patch 0 = (box e C.H).F '' boxPatch := N11_4Tu.patch_first

theorem patch_last (n : ℝ) (M : ℕ) :
    (tubeOf e C.H μ C.p C.ρ L n M).patch (M + 1) = e.near (n * L) := N11_4Tu.patch_end (by omega)

/-- The closed first patch lies below every level beyond the box. -/
theorem first_below (hL : 0 < L) {n a : ℝ} {M : ℕ} (ha : 1 / 2 ≤ a) :
    Disjoint (closure ((tubeOf e C.H μ C.p C.ρ L n M).patch 0)) (e.near (a * L)) := by
  rw [patch_first C, Set.disjoint_left]
  intro q hq hn
  obtain ⟨z, hz, rfl⟩ := patch0_closure C hq
  exact not_near_of_band e (show L / 2 ≤ a * L by nlinarith) (area_band C hL ⟨z, hz.1, rfl⟩) hn

theorem cell_lane : (broad C).n ≤ (longer C).n ∧
    ∀ k, k + 1 < (broad C).n → (longer C).patch k ⊆ (broad C).patch k := by
  refine ⟨Nat.add_le_add_right C.MK 2, fun k hk => ?_⟩
  have hk' : k + 1 < C.M + 2 := hk
  have hMK := C.MK
  unfold longer broad
  rcases Nat.eq_zero_or_pos k with rfl | h0
  · rw [patch_first C, patch_first C]
  · unfold tubeOf
    rw [N11_4Tu.patch_disc h0.ne' (by omega), N11_4Tu.patch_disc h0.ne' (by omega)]

theorem cell_reach (hs : Scale ρ L δ r r') (hL : 40 ≤ L) :
    2 ≤ (broad C).n ∧ (broad C).patch ((broad C).n - 2) ⊆ e.near ((n1 + 7 / 4) * L) := by
  refine ⟨Nat.le_add_left 2 C.M, ?_⟩
  change (tubeOf e C.H μ C.p C.ρ L n1 C.M).patch C.M ⊆ _
  have hM := C.ord.one
  have hi : C.M - 1 < C.K := by have := C.MK; omega
  intro q hq
  obtain ⟨h0, h1, h2⟩ := level_of_disc C hs hi (closure_mid C (by omega) le_rfl (subset_closure hq))
  obtain ⟨s, -, hs1, hs2, -, hs4⟩ := C.ord.cut
  have hstep := C.ord.step (C.M - 1) hi s ⟨by rwa [show C.M - 1 + 1 = C.M by omega], hs2⟩
  obtain ⟨k0, -, k2⟩ := level_of_close C hs hi hstep.le
  have hl := level_low k0 hs4
  rw [mem_near_level h0 h1]
  rw [abs_le] at h2 k2
  nlinarith [h2.1, h2.2, k2.1, k2.2]

/-- The discs of the broad tube are below the level `m`, if there is a gate below `m - 1` which the cut has
not reached. -/
theorem cell_below (hs : Scale ρ L δ r r') (hL : 40 ≤ L) {g m : ℝ} (hret : noReturn (-(g * L)) (L / 10) μ)
    (hg : n1 + 37 / 20 < g - 1 / 10) (hm : g + 1 ≤ m) (hm0 : 1 / 2 ≤ m) :
    ∀ k, k + 1 < (broad C).n → Disjoint (closure ((broad C).patch k)) (e.near (m * L)) := by
  intro k hk
  have hk' : k + 1 < C.M + 2 := hk
  have hL0 : 0 < L := by linarith
  rcases Nat.eq_zero_or_pos k with rfl | h0
  · exact first_below C hL0 hm0
  have hMK := C.MK
  have hi : k - 1 < C.K := by omega
  obtain ⟨s, hsI, -, hs2, hs3, -⟩ := C.ord.cut
  have hsp : s ≤ C.p (k - 1) := hs2.trans (centres_anti C (by omega) (by omega))
  obtain ⟨c0, c1, -⟩ := centre_level C hL0 hi
  have hc : -((g + 1 / 10) * L) ≤ level (μ.run (C.p (k - 1))) := by
    rcases hsp.eq_or_lt with heq | hlt
    · have := le_level c1 (heq ▸ hs3)
      nlinarith
    · have hp1 : C.p (k - 1) ≤ 1 := (C.pI _ hi.le).2
      have hh : high (-(g * L) + L / 10) (μ.run s) := not_low_high (by nlinarith) hs3
      have := le_level c1 (hret s _ hsI.1 hlt hp1 hh)
      linarith
  rw [Set.disjoint_left]
  intro q hq hn
  obtain ⟨h1, h2, h3⟩ := level_of_disc C hs hi (closure_mid C h0.ne' (by omega) hq)
  rw [mem_near_level h1 h2] at hn
  rw [abs_le] at h3
  nlinarith [h3.1]

/-- A tube of the cell climbs at a gate `g` of the model below its last patch. -/
theorem cell_climb (hs : Scale ρ L δ r r') (hL : 40 ≤ L) {g n : ℝ} {M : ℕ} (hM : M ≤ C.K)
    (hret : noReturn (-(g * L)) (L / 10) μ) (hg0 : 1 / 4 ≤ g) (hgn : g ≤ n) :
    Climbs e L (tubeOf e C.H μ C.p C.ρ L n M) g := by
  intro k l hkl hl hmeet
  have hl' : l < M + 2 := hl
  have hL0 : 0 < L := by linarith
  rcases Nat.eq_zero_or_pos k with rfl | h0
  · exact absurd ((first_below C hL0 (by linarith)).mono_left subset_closure) hmeet
  rcases Nat.lt_or_ge l (M + 1) with hlM | hlM
  swap
  · obtain rfl : l = M + 1 := by omega
    rw [patch_last C]
    exact near_mono e (by nlinarith)
  have hi : k - 1 < C.K := by omega
  have hj : l - 1 < C.K := by omega
  obtain ⟨q, hq, hqn⟩ := Set.not_disjoint_iff.1 hmeet
  obtain ⟨a0, a1, a2⟩ := level_of_disc C hs hi (closure_mid C h0.ne' (by omega) (subset_closure hq))
  rw [mem_near_level a0 a1] at hqn
  obtain ⟨c0, c1, -⟩ := centre_level C hL0 hi
  obtain ⟨d0, d1, -⟩ := centre_level C hL0 hj
  rw [abs_le] at a2
  have hk : level (μ.run (C.p (k - 1))) < -(g * L) - L / 10 := by nlinarith [a2.1]
  have hle : C.p (l - 1) ≤ C.p (k - 1) := centres_anti C (by omega) hj.le
  have hc : level (μ.run (C.p (l - 1))) ≤ -(g * L) + L / 10 := by
    rcases hle.eq_or_lt with heq | hlt
    · rw [heq]; linarith
    · by_contra hcon
      exact hret _ _ (C.pI _ hj.le).1 hlt (C.pI _ hi.le).2 (Or.inr ⟨d0, not_le.1 hcon⟩)
        (Or.inr ⟨c1, hk⟩)
  intro z hz
  obtain ⟨b0, b1, b2⟩ := level_of_disc C hs hj (closure_mid C (by omega) (by omega) (subset_closure hz))
  rw [mem_near_level b0 b1]
  rw [abs_le] at b2
  nlinarith [b2.2]

theorem gates_four : ∀ i, 0 < gates i → 4 ≤ gates i := by
  intro i
  fin_cases i <;> norm_num [gates]

/-- The clauses of the label which the clause `Guarded` needs. -/
theorem cell_held (hs : Scale ρ L δ r r') (hL : 40 ≤ L) {m : ℝ} (hn : Levels n1 n2 m)
    (hret : ∀ i, noReturn (gates i * L) (L / 10) μ) :
    HeldTo e L (broad C) n1 m ∧ ClimbsTo e L (broad C) n1 ∧ ClimbsTo e L (longer C) n2 := by
  have neg : ∀ i, noReturn (-(gates i * L)) (L / 10) μ := fun i => by
    obtain ⟨j, hj⟩ := gates_neg i
    have := hret j
    rwa [hj, neg_mul] at this
  refine ⟨⟨(cell_reach C hs hL).1, (cell_reach C hs hL).2, ?_⟩,
    fun i h0 hi => cell_climb C hs hL C.MK (neg i) (by linarith [gates_four i h0]) hi,
    fun i h0 hi => cell_climb C hs hL le_rfl (neg i) (by linarith [gates_four i h0]) hi⟩
  rcases hn with ⟨h1, -, h3⟩ | ⟨h1, -, h3⟩
  · refine cell_below C hs hL (g := 11) (m := m) ?_ (by rw [h1]; norm_num) (by rw [h3]; norm_num)
      (by rw [h3]; norm_num)
    have := neg 5
    rwa [show gates 5 = 11 by norm_num [gates]] at this
  · refine cell_below C hs hL (g := 14) (m := m) ?_ (by rw [h1]; norm_num) (by rw [h3]; norm_num)
      (by rw [h3]; norm_num)
    have := neg 8
    rwa [show gates 8 = 14 by norm_num [gates]] at this

end

end IGBlueprint.Lib.N11_4Geo
