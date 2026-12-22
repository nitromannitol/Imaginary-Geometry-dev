import IGBlueprint.Lib.N11_1FinStpHull
import IGBlueprint.Lib.N4_1ChainDrive
import IGBlueprint.Lib.N4_6ForwardBank
import IGBlueprint.Lib.N4_1GapReal

/-! # Node 11.1, `Step`: the force images at a time and the edges of the hull

Let `r` be the largest real point of a trace up to the time `T`. The points which are alive at `T` on the right side
are the points beyond `r`, and the images of all force points in `[0, r]` are at the right edge of the hull. -/

set_option autoImplicit false
noncomputable section

open Set Metric Filter Topology Complex
open InteractingSLE hiding isMapOut_mapOut
open InteractingSLE.MartChar.RealFlow
open QuantumZipper (H Hbar fwdHull fwdMap IsForwardSol)
open IGBlueprint.Lib.N4_1Chain

namespace IGBlueprint.Lib.N11_1FinStpHull

variable {W : ℝ → ℝ} {η : ℝ → ℂ} {S T l r : ℝ}

/-- The largest real point of a trace on the right side. -/
structure Rmax (W : ℝ → ℝ) (η : ℝ → ℂ) (S T r : ℝ) : Prop where
  cont : Continuous W
  zero : W 0 = 0
  tr : IsLoewnerTraceLT W S η
  pos : 0 < T
  lt : T < S
  nn : 0 ≤ r
  vis : 0 < r → ∃ u, 0 < u ∧ u ≤ T ∧ η u = r ∧ ∀ v ∈ Ico 0 u, η v ≠ r
  free : ∀ q, r < q → IsFree (fwdHull W T) q

namespace Rmax

variable (h : Rmax W η S T r)
include h

theorem alive_iff (q : ℝ) : Alive W q T ↔ r < q := by
  constructor
  · intro hq
    by_contra hqr
    rw [not_lt] at hqr
    have h0 : 0 < q := by
      have h1 := (hq.isPosSol h.cont).2 0 ⟨le_rfl, h.pos.le⟩
      have h2 : cflow W q 0 = q := by simpa [h.zero] using h1.2
      rw [h2] at h1; exact h1.1
    obtain ⟨u, hu, huT, hur, hv⟩ := h.vis (h0.trans_le hqr)
    have h1 : rightImg W q u = W u := (Theorem14.SB.Vr.rightImg_eq_iff_at_first_visit_pt h.cont h.zero h.tr hu
      (huT.trans_lt h.lt) (h0.trans_le hqr) hur hv q).2 hqr
    have h2 := hq.mono huT
    rw [rightImg_eq_gImg h.cont hu.le h2] at h1
    exact (h2.lt_gImg h.cont ⟨hu.le, le_rfl⟩).ne' h1
  · intro hq
    have h0 : 0 < q := h.nn.trans_lt hq
    exact (InteractingSLE.Certify2426.exists_isForwardSol_iff_alive h.cont (by rwa [h.zero])).1 (alive h.cont h.zero h.pos.le (h.free q hq) h0.ne')

theorem img {q : ℝ} (hq : r < q) : gImg W q T = bv (fwdHull W T) q := by
  have h1 := WangWu.isForwardSol_of_alive h.cont ((h.alive_iff q).2 hq)
  have h2 := (bv_fwdHull h.cont h.zero h1 (t := T) ⟨h.pos.le, le_rfl⟩).1
  rw [h2, gImg, ofReal_re, add_comm]

theorem low {q : ℝ} (hq : q ≤ r) : rightImg W q T = hi (fwdHull W T) r := by
  unfold rightImg hi
  congr 1
  ext g
  constructor
  · rintro ⟨y, -, hy, rfl⟩
    have hy' := (h.alive_iff y).1 hy
    exact ⟨y, hy', (h.img hy').symm⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, hq.trans_lt hy, (h.alive_iff y).2 hy, h.img hy⟩

theorem high {q : ℝ} (hq : r < q) : rightImg W q T = bv (fwdHull W T) q := by
  rw [rightImg_eq_gImg h.cont h.pos.le ((h.alive_iff q).2 hq), h.img hq]

theorem le_hi : W T ≤ hi (fwdHull W T) r := by
  rw [← h.low le_rfl]; exact le_rightImg h.cont _ h.pos.le

/-- The tip at the largest real point is the edge. -/
theorem hi_eq (h0 : 0 < r) (hT : η T = r) (hv : ∀ v ∈ Ico 0 T, η v ≠ r) : hi (fwdHull W T) r = W T := by
  rw [← h.low le_rfl]
  exact (Theorem14.SB.Vr.rightImg_eq_iff_at_first_visit_pt h.cont h.zero h.tr h.pos h.lt h0 hT hv r).2 le_rfl

/-- A point which is not beyond `r` is not free. -/
theorem not_free {q : ℝ} (h0 : 0 < q) (hq : q ≤ r) : ¬ IsFree (fwdHull W T) q := fun hf =>
  absurd ((h.alive_iff q).1 ((InteractingSLE.Certify2426.exists_isForwardSol_iff_alive h.cont (by rwa [h.zero])).1
    (alive h.cont h.zero h.pos.le hf h0.ne'))) hq.not_gt

end Rmax

/-! ### The left side -/

theorem isFree_neg {q : ℝ} (hT : 0 ≤ T) (hq : IsFree (fwdHull W T) q) : IsFree (fwdHull (-W) T) (-q) := by
  obtain ⟨ρ, hρ, hd⟩ := hq
  refine ⟨ρ, hρ, disjoint_left.2 fun z hz hz' => ?_⟩
  rw [LP.fwdHull_neg] at hz'
  obtain ⟨y, hy, rfl⟩ := hz'
  refine disjoint_left.1 hd ?_ hy
  rw [mem_ball, dist_eq_norm] at hz ⊢
  have e : LP.reflectC y - ((-q : ℝ) : ℂ) = LP.reflectC (y - q) := by
    apply Complex.ext <;> simp [LP.reflectC]
    ring
  rw [e, LP.norm_reflectC] at hz
  exact hz

theorem bv_neg (hW : Continuous W) (hW0 : W 0 = 0) (hT : 0 ≤ T) {q : ℝ} (hq0 : q ≠ 0)
    (hq : IsFree (fwdHull W T) q) : bv (fwdHull (-W) T) (-q) = -bv (fwdHull W T) q := by
  obtain ⟨v, hv⟩ := alive hW hW0 hT hq hq0
  have h1 := (bv_fwdHull hW hW0 hv (t := T) ⟨hT, le_rfl⟩).1
  have hv' := LP.isForwardSol_neg hv
  have e : LP.reflectC (q : ℂ) = ((-q : ℝ) : ℂ) := LP.reflectC_ofReal q
  rw [e] at hv'
  have h2 := (bv_fwdHull hW.neg (by simp [hW0]) hv' (t := T) ⟨hT, le_rfl⟩).1
  rw [h2, h1]
  simp [LP.reflectC]
  ring

/-- The smallest real point of a trace on the left side. -/
structure Lmin (W : ℝ → ℝ) (η : ℝ → ℂ) (S T l : ℝ) : Prop where
  cont : Continuous W
  zero : W 0 = 0
  tr : IsLoewnerTraceLT W S η
  pos : 0 < T
  lt : T < S
  nn : l ≤ 0
  vis : l < 0 → ∃ u, 0 < u ∧ u ≤ T ∧ η u = l ∧ ∀ v ∈ Ico 0 u, η v ≠ l
  free : ∀ q, q < l → IsFree (fwdHull W T) q

theorem reflect_eq {z : ℂ} {l : ℝ} : LP.reflectC z = ((-l : ℝ) : ℂ) ↔ z = l := by
  constructor
  · intro e
    have h1 := congrArg Complex.re e
    have h2 := congrArg Complex.im e
    simp [LP.reflectC] at h1 h2
    exact Complex.ext h1 h2
  · rintro rfl
    exact LP.reflectC_ofReal l

namespace Lmin

variable (h : Lmin W η S T l)
include h

theorem neg : Rmax (-W) (fun s => LP.reflectC (η s)) S T (-l) where
  cont := h.cont.neg
  zero := by simp [h.zero]
  tr := Theorem14.SB.Vo.isLoewnerTraceLT_reflect h.tr
  pos := h.pos
  lt := h.lt
  nn := neg_nonneg.2 h.nn
  vis := fun h0 => by
    obtain ⟨u, h1, h2, h3, h4⟩ := h.vis (neg_pos.1 h0)
    exact ⟨u, h1, h2, reflect_eq.2 h3, fun v hv e => h4 v hv (reflect_eq.1 e)⟩
  free := fun q hq => by
    have := isFree_neg h.pos.le (h.free (-q) (by linarith))
    rwa [neg_neg] at this

theorem hi_neg : hi (fwdHull (-W) T) (-l) = -lo (fwdHull W T) l := by
  unfold hi lo
  rw [← Real.sInf_neg]
  congr 1
  ext g
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hy' : -y < l := by have : -l < y := hy; linarith
    refine ⟨-y, hy', ?_⟩
    have := bv_neg h.cont h.zero h.pos.le (hy'.trans_le h.nn).ne (h.free _ hy')
    rw [neg_neg] at this
    linarith
  · rintro ⟨y, hy, e⟩
    have hy' : y < l := hy
    refine ⟨-y, neg_lt_neg hy', ?_⟩
    rw [bv_neg h.cont h.zero h.pos.le (hy'.trans_le h.nn).ne (h.free _ hy'), e, neg_neg]

theorem low {q : ℝ} (hq : l ≤ q) : -rightImg (-W) (-q) T = lo (fwdHull W T) l := by
  rw [h.neg.low (neg_le_neg hq), h.hi_neg, neg_neg]

theorem high {q : ℝ} (hq : q < l) : -rightImg (-W) (-q) T = bv (fwdHull W T) q := by
  rw [h.neg.high (neg_lt_neg hq), bv_neg h.cont h.zero h.pos.le (hq.trans_le h.nn).ne (h.free _ hq), neg_neg]

theorem lo_le : lo (fwdHull W T) l ≤ W T := by
  have := h.neg.le_hi
  rw [h.hi_neg] at this
  simp only [Pi.neg_apply] at this
  linarith

theorem lo_eq (h0 : l < 0) (hT : η T = l) (hv : ∀ v ∈ Ico 0 T, η v ≠ l) : lo (fwdHull W T) l = W T := by
  have := h.neg.hi_eq (neg_pos.2 h0) (reflect_eq.2 hT) fun v hv' e => hv v hv' (reflect_eq.1 e)
  rw [h.hi_neg] at this
  simp only [Pi.neg_apply] at this
  linarith

theorem not_free {q : ℝ} (h0 : q < 0) (hq : l ≤ q) : ¬ IsFree (fwdHull W T) q := fun hf =>
  h.neg.not_free (neg_pos.2 h0) (neg_le_neg hq) (isFree_neg h.pos.le hf)

end Lmin

end IGBlueprint.Lib.N11_1FinStpHull
