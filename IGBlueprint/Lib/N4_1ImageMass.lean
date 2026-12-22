import IGBlueprint.Lib.N4_1WallAtoms
import IGBlueprint.Lib.N4_1WallLimits
import IGBlueprint.Lib.N4_1PartsDefs
import IGBlueprint.Lib.N6_1Path

/-!
# Node 4.1, the law of the image: the masses of the two words near the driver

`near A l r p`: the position `p` is the image of a point of `(l, r)`. The marks near the driver
have the same total weights at corresponding positions (`mass_left`, `mass_right`); `carry` is
the change of coordinate from the wall of `A` to the wall of `B`.
-/

set_option autoImplicit false
noncomputable section
open Set
open scoped Classical

namespace IGBlueprint.Lib.N4_1Image
open IGBlueprint IGBlueprint.Lib.N4_1 IGBlueprint.Lib.N4_1Parts IGBlueprint.Lib.N6_1

variable {N : Nest} {A B : Launch} {l r q : ℝ}

/-- The position `p` is strictly between the two walls of `l` and `r`. -/
def near (A : Launch) (l r p : ℝ) : Prop := A.wall l < p ∧ p < A.wall r

/-- The coordinate change from the wall of `A` to the wall of `B`. -/
def carry (A B : Launch) (l r p : ℝ) : ℝ := B.wall (Function.invFunOn A.wall (Icc l r) p)

theorem Icc_sub (hlr : Outside N l r) : Icc l r ⊆ Ioo N.outer.l N.outer.r := fun _ hx =>
  ⟨hlr.1.1.trans_le hx.1, hx.2.trans_lt hlr.2.2⟩

theorem wall_strictMono (hA : A.valid N) (hlr : Outside N l r) : StrictMonoOn A.wall (Icc l r) :=
  hA.2.2.2.2.2.2.2.2.1.mono ((Icc_sub hlr).trans Ioo_subset_Icc_self)

theorem carry_wall (hA : A.valid N) (hlr : Outside N l r) {x : ℝ} (hx : x ∈ Icc l r) :
    carry A B l r (A.wall x) = B.wall x := by
  unfold carry
  rw [(wall_strictMono hA hlr).injOn.leftInvOn_invFunOn hx]

theorem outside_signs (hN : N.valid) (hlr : Outside N l r) : l < 0 ∧ 0 < r :=
  ⟨hlr.1.2.trans hN.2.1.1, hN.2.1.2.1.trans hlr.2.1⟩

/-- Every near position is the image of a point of `(l, r)`. -/
theorem exists_wall (hN : N.valid) (hA : A.valid N) (hlr : Outside N l r) {p : ℝ}
    (hp : near A l r p) : ∃ x ∈ Ioo l r, A.wall x = p := by
  obtain ⟨hl, hr⟩ := outside_signs hN hlr
  have hc : ContinuousOn A.wall (Icc l r) := fun _ hx =>
    (wall_continuous hN hA (Icc_sub hlr hx)).continuousWithinAt
  exact intermediate_value_Ioo (hl.trans hr).le hc hp

theorem near_wall (hA : A.valid N) (hlr : Outside N l r) {x : ℝ} (hx : x ∈ Ioo l r) :
    near A l r (A.wall x) := by
  have h : l ≤ r := (hx.1.trans hx.2).le
  have hm := wall_strictMono hA hlr
  exact ⟨hm (left_mem_Icc.2 h) (Ioo_subset_Icc_self hx) hx.1,
    hm (Ioo_subset_Icc_self hx) (right_mem_Icc.2 h) hx.2⟩

/-- A weighted sum over marks, position by position. -/
theorem msum_eq_finsum (m : Marks) (φ : ℝ → ℝ) : msum m φ = ∑ᶠ p, N6_1.mass m p * φ p := by
  rw [msum_eq_sum_mass (P := posSet m) (fun p hp => mem_posSet hp) φ]
  simp only [mul_comm (φ _)]
  refine (finsum_eq_sum_of_support_subset (fun p => N6_1.mass m p * φ p)
    (s := posSet m) ?_).symm
  intro p hp
  by_contra hn
  apply hp
  have : N6_1.mass m p = 0 := by
    show ∑ i : Fin m.length, (m.get i).2 * (if (m.get i).1 = p then (1 : ℝ) else 0) = 0
    apply Finset.sum_eq_zero
    intro i _
    have hne : (m.get i).1 ≠ p := fun h => hn (by
      have := mem_posSet (l := m) (List.get_mem m i)
      rw [h] at this
      exact this)
    rw [ite_eq_right hne, mul_zero]
  simp [this]

/-- Near sums in the common coordinate. -/
theorem near_sum {wall : ℝ → ℝ} {I J : Set ℝ} (hb : BijOn wall I J) {m : Marks} {ne : ℝ → Prop}
    (hJ : ∀ p ∈ m, (ne p.1 ↔ p.1 ∈ J)) (φ : ℝ → ℝ) :
    msum m (fun p => if ne p then φ p else 0) = ∑ᶠ x ∈ I, N6_1.mass m (wall x) * φ (wall x) := by
  have h1 : msum m (fun p => if ne p then φ p else 0) = msum m (fun p => if p ∈ J then φ p else 0) :=
    msum_congr fun p hp => by
      by_cases h : ne p.1
      · rw [ite_eq_left h, ite_eq_left ((hJ p hp).1 h)]
      · rw [ite_eq_right h, ite_eq_right fun h' => h ((hJ p hp).2 h')]
  rw [h1, msum_eq_finsum, finsum_mem_eq_of_bijOn wall hb
    (g := fun p => N6_1.mass m p * φ p) fun x _ => rfl, finsum_mem_def]
  refine finsum_congr fun p => ?_
  by_cases h : p ∈ J
  · rw [ite_eq_left h, indicator_of_mem h]
  · rw [ite_eq_right h, indicator_of_notMem h, mul_zero]

theorem mass_eq_left (w : Word) (p : ℝ) :
    N6_1.mass w.left p = ∑ i ∈ Finset.univ.filter (fun i => w.xL i = p), w.ρL i := by
  rw [Finset.sum_filter]
  show ∑ i : Fin w.left.length, w.ρL i * (if w.xL i = p then (1 : ℝ) else 0) = _
  refine Finset.sum_congr rfl fun i _ => ?_
  show w.ρL i * (if w.xL i = p then 1 else 0) = _
  split_ifs <;> simp

theorem mass_eq_right (w : Word) (p : ℝ) :
    N6_1.mass w.right p = ∑ i ∈ Finset.univ.filter (fun i => w.xR i = p), w.ρR i := by
  rw [Finset.sum_filter]
  show ∑ i : Fin w.right.length, w.ρR i * (if w.xR i = p then (1 : ℝ) else 0) = _
  refine Finset.sum_congr rfl fun i _ => ?_
  show w.ρR i * (if w.xR i = p then 1 else 0) = _
  split_ifs <;> simp

theorem mem_left {w : Word} {p : ℝ × ℝ} (h : p ∈ w.left) : ∃ i, w.xL i = p.1 := by
  obtain ⟨i, rfl⟩ := List.get_of_mem h
  exact ⟨i, rfl⟩

theorem mem_right {w : Word} {p : ℝ × ℝ} (h : p ∈ w.right) : ∃ i, w.xR i = p.1 := by
  obtain ⟨i, rfl⟩ := List.get_of_mem h
  exact ⟨i, rfl⟩

theorem bij_right (hN : N.valid) (hA : A.valid N) (hlr : Outside N l r) :
    BijOn A.wall (Ico 0 r) (Ico 0 (A.wall r)) := by
  obtain ⟨hl, hr⟩ := outside_signs hN hlr
  have hm := wall_strictMono hA hlr
  have h0 := wall_origin hA
  have m0 : (0 : ℝ) ∈ Icc l r := ⟨hl.le, hr.le⟩
  have mr : r ∈ Icc l r := ⟨(hl.trans hr).le, le_rfl⟩
  have hs : Ico 0 r ⊆ Icc l r := fun x hx => ⟨hl.le.trans hx.1, hx.2.le⟩
  refine ⟨fun x hx => ⟨?_, hm (hs hx) mr hx.2⟩, hm.injOn.mono hs, fun p hp => ?_⟩
  · rw [← h0]; exact hm.monotoneOn m0 (hs hx) hx.1
  · have hlw : A.wall l < 0 := by rw [← h0]; exact hm (left_mem_Icc.2 (hl.trans hr).le) m0 hl
    obtain ⟨x, hx, rfl⟩ := exists_wall hN hA hlr ⟨hlw.trans_le hp.1, hp.2⟩
    refine ⟨x, ⟨?_, hx.2⟩, rfl⟩
    rw [← h0] at hp
    exact (hm.le_iff_le m0 (Ioo_subset_Icc_self hx)).1 hp.1

theorem bij_left (hN : N.valid) (hA : A.valid N) (hlr : Outside N l r) :
    BijOn A.wall (Ioc l 0) (Ioc (A.wall l) 0) := by
  obtain ⟨hl, hr⟩ := outside_signs hN hlr
  have hm := wall_strictMono hA hlr
  have h0 := wall_origin hA
  have m0 : (0 : ℝ) ∈ Icc l r := ⟨hl.le, hr.le⟩
  have ml : l ∈ Icc l r := ⟨le_rfl, (hl.trans hr).le⟩
  have hs : Ioc l 0 ⊆ Icc l r := fun x hx => ⟨hx.1.le, hx.2.trans hr.le⟩
  refine ⟨fun x hx => ⟨hm ml (hs hx) hx.1, ?_⟩, hm.injOn.mono hs, fun p hp => ?_⟩
  · rw [← h0]; exact hm.monotoneOn (hs hx) m0 hx.2
  · have hrw : 0 < A.wall r := by rw [← h0]; exact hm m0 (right_mem_Icc.2 (hl.trans hr).le) hr
    obtain ⟨x, hx, rfl⟩ := exists_wall hN hA hlr ⟨hp.1, hp.2.trans_lt hrw⟩
    refine ⟨x, ⟨hx.1, ?_⟩, rfl⟩
    rw [← h0] at hp
    exact (hm.le_iff_le (Ioo_subset_Icc_self hx) m0).1 hp.2

section Match

variable (hq : 0 < q) (hN : N.valid) (hA : A.valid N) (hB : B.valid N) (hAB : A.matchesOn N q B)
  (hlr : Outside N l r)
include hq hN hA hB hAB hlr

/-- **The right marks near the driver have the same weights.** -/
theorem mass_right (φ : ℝ → ℝ) :
    msum A.word.right (fun p => if near A l r p then φ (carry A B l r p) else 0) =
      msum B.word.right (fun p => if near B l r p then φ p else 0) := by
  obtain ⟨hl, hr⟩ := outside_signs hN hlr
  have key : ∀ {C : Launch}, C.valid N → ∀ p ∈ C.word.right,
      (near C l r p.1 ↔ p.1 ∈ Ico 0 (C.wall r)) := fun {C} hC p hp => by
    obtain ⟨i, hi⟩ := mem_right hp
    have h0 : 0 ≤ p.1 := hi ▸ hC.1.1.2.2.2 i
    have hlw : C.wall l < 0 := by
      rw [← wall_origin hC]
      exact wall_strictMono hC hlr (left_mem_Icc.2 (hl.trans hr).le) ⟨hl.le, hr.le⟩ hl
    exact ⟨fun h => ⟨h0, h.2⟩, fun h => ⟨hlw.trans_le h0, h.2⟩⟩
  rw [near_sum (bij_right hN hA hlr) (key hA), near_sum (bij_right hN hB hlr) (key hB)]
  refine finsum_mem_congr rfl fun x hx => ?_
  have hx' : x ∈ Icc l r := ⟨hl.le.trans hx.1, hx.2.le⟩
  rw [carry_wall hA hlr hx', mass_eq_right, mass_eq_right,
    (matched_wall_atoms hq hN hA hB hAB (Icc_sub hlr hx')).2 hx.1]

/-- **The left marks near the driver have the same weights.** -/
theorem mass_left (φ : ℝ → ℝ) :
    msum A.word.left (fun p => if near A l r p then φ (carry A B l r p) else 0) =
      msum B.word.left (fun p => if near B l r p then φ p else 0) := by
  obtain ⟨hl, hr⟩ := outside_signs hN hlr
  have key : ∀ {C : Launch}, C.valid N → ∀ p ∈ C.word.left,
      (near C l r p.1 ↔ p.1 ∈ Ioc (C.wall l) 0) := fun {C} hC p hp => by
    obtain ⟨i, hi⟩ := mem_left hp
    have h0 : p.1 ≤ 0 := hi ▸ hC.1.1.2.1 i
    have hrw : 0 < C.wall r := by
      rw [← wall_origin hC]
      exact wall_strictMono hC hlr ⟨hl.le, hr.le⟩ (right_mem_Icc.2 (hl.trans hr).le) hr
    exact ⟨fun h => ⟨h.1, h0⟩, fun h => ⟨h.1, h0.trans_lt hrw⟩⟩
  rw [near_sum (bij_left hN hA hlr) (key hA), near_sum (bij_left hN hB hlr) (key hB)]
  refine finsum_mem_congr rfl fun x hx => ?_
  have hx' : x ∈ Icc l r := ⟨hx.1.le, hx.2.trans hr.le⟩
  rw [carry_wall hA hlr hx', mass_eq_left, mass_eq_left,
    (matched_wall_atoms hq hN hA hB hAB (Icc_sub hlr hx')).1 hx.2]

end Match

end IGBlueprint.Lib.N4_1Image
