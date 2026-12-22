import IGBlueprint.S27OrderData
import IGBlueprint.Windows
import IGBlueprint.Lib.N26_2

/-!
# Node 27.4, part 12: explicit countable family of rational buffered corridors

Constructs a countable family of rational open domains `(obs_d, outer_d)` in `H` centered at two
distinct real openings `x ≠ y`, buffered strictly inside `H ∪ Ioo (x - δ) (x + δ) ∪ Ioo (y - δ) (y + δ)`:
* `RatBall`: rational open disk `(c_re, c_im, r)` in `H` with `0 < r < c_im` (strictly inside `H`
  together with its closed ball of radius `r`).
* `CorridorData`: a finite set `B : Finset RatBall` together with rational collar radii `ρ_x, ρ_y > 0`
  and rational interior buffer `ε > 0` (defining `obs` and `outer`).
* `corridor_topology`: proves `IsOpen`, `IsCompact (closure obs)`, `closure obs ∩ H ⊆ outer`,
  `x ∈ interior contacts`, `y ∈ interior contacts`, and `contacts ⊆ Icc (x - ρ_x) (x + ρ_x) ∪ Icc (y - ρ_y) (y + ρ_y)`.
* `exists_corridorData_covering`: for ANY compact subset `K ⊆ H ∪ {x, y}` with `K` connected and
  containing both `x` and `y`, and ANY `δ > 0`, there exists a valid `CorridorData` whose `obs`
  contains `K ∩ H` and whose `outer` meets `ℝ` only inside `Ioo (x - δ) (x + δ) ∪ Ioo (y - δ) (y + δ)`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib

/-! ### Rational balls strictly inside `H` and rational corridor codes -/

/-- A rational ball in `H` whose closure stays strictly in `H`. -/
structure RatBall where
  re : ℚ
  im : ℚ
  rad : ℚ
  deriving DecidableEq

namespace RatBall

def center (b : RatBall) : ℂ := ⟨b.re, b.im⟩
def set (b : RatBall) : Set ℂ := Metric.ball b.center b.rad
def buffered (b : RatBall) (ε : ℝ) : Set ℂ := Metric.ball b.center ((b.rad : ℝ) + ε)

def valid (b : RatBall) (ε : ℝ) : Prop :=
  0 < (b.rad : ℝ) ∧ 0 < ε ∧ (b.rad : ℝ) + 2 * ε < (b.im : ℝ)

theorem buffered_subset_H {b : RatBall} {ε : ℝ} (hv : b.valid ε) : b.buffered ε ⊆ H := by
  intro z hz
  have h1 : |z.im - (b.im : ℝ)| < (b.rad : ℝ) + ε := by
    calc |z.im - (b.im : ℝ)| = |(z - b.center).im| := by simp [center]
      _ ≤ ‖z - b.center‖ := Complex.abs_im_le_norm _
      _ < (b.rad : ℝ) + ε := by simpa [buffered, Metric.mem_ball, dist_eq_norm] using hz
  change 0 < z.im
  linarith [(abs_lt.1 h1).1, hv.2.1, hv.2.2]

theorem closure_subset_buffered {b : RatBall} {ε : ℝ} (hv : b.valid ε) :
    closure b.set ⊆ b.buffered ε :=
  (closure_ball_subset_closedBall).trans (Metric.closedBall_subset_ball (by linarith [hv.2.1]))

theorem closure_disjoint_real {b : RatBall} {ε : ℝ} (hv : b.valid ε) (t : ℝ) :
    (t : ℂ) ∉ closure b.set := fun h => by
  have hH := buffered_subset_H hv (closure_subset_buffered hv h)
  change 0 < ((t : ℂ)).im at hH
  simp at hH

end RatBall

instance : Countable RatBall :=
  Countable.of_equiv (ℚ × ℚ × ℚ)
    { toFun := fun p => ⟨p.1, p.2.1, p.2.2⟩
      invFun := fun b => (b.re, b.im, b.rad)
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }

/-- A rational code specifying a buffered corridor `(obs, outer)` around `(x, y)`. -/
structure CorridorCode where
  balls : Finset RatBall
  ρx : ℚ
  ρy : ℚ
  ε : ℚ
  deriving DecidableEq

instance : Countable CorridorCode :=
  Countable.of_equiv (Finset RatBall × ℚ × ℚ × ℚ)
    { toFun := fun p => ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩
      invFun := fun c => (c.balls, c.ρx, c.ρy, c.ε)
      left_inv := fun ⟨_, _, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _⟩ => rfl }

namespace CorridorCode

def obsSet (x y : ℝ) (c : CorridorCode) : Set ℂ :=
  (Metric.ball (x : ℂ) c.ρx ∩ H) ∪ (Metric.ball (y : ℂ) c.ρy ∩ H) ∪
    ⋃ b ∈ c.balls, b.set

def outerSet (x y : ℝ) (c : CorridorCode) : Set ℂ :=
  (Metric.ball (x : ℂ) ((c.ρx : ℝ) + c.ε) ∩ H) ∪
    (Metric.ball (y : ℂ) ((c.ρy : ℝ) + c.ε) ∩ H) ∪
    ⋃ b ∈ c.balls, b.buffered c.ε

def valid (x y δ : ℝ) (c : CorridorCode) : Prop :=
  0 < (c.ρx : ℝ) ∧ 0 < (c.ρy : ℝ) ∧ 0 < (c.ε : ℝ) ∧
  (c.ρx : ℝ) + 2 * (c.ε : ℝ) < δ ∧ (c.ρy : ℝ) + 2 * (c.ε : ℝ) < δ ∧
  (∀ b ∈ c.balls, b.valid c.ε) ∧
  IsPreconnected (c.obsSet x y) ∧ IsPreconnected (c.outerSet x y)

theorem isOpen_obsSet (x y : ℝ) (c : CorridorCode) : IsOpen (c.obsSet x y) :=
  ((Metric.isOpen_ball.inter N1_1.isOpen_H).union (Metric.isOpen_ball.inter N1_1.isOpen_H)).union
    (isOpen_biUnion fun _ _ => Metric.isOpen_ball)

theorem isOpen_outerSet (x y : ℝ) (c : CorridorCode) : IsOpen (c.outerSet x y) :=
  ((Metric.isOpen_ball.inter N1_1.isOpen_H).union (Metric.isOpen_ball.inter N1_1.isOpen_H)).union
    (isOpen_biUnion fun _ _ => Metric.isOpen_ball)

theorem outerSet_subset_H {x y δ : ℝ} {c : CorridorCode} (hv : c.valid x y δ) :
    c.outerSet x y ⊆ H := by
  rintro z ((hz | hz) | hz)
  · exact hz.2
  · exact hz.2
  · simp only [mem_iUnion] at hz
    obtain ⟨b, hb, hzb⟩ := hz
    exact RatBall.buffered_subset_H (hv.2.2.2.2.2.1 b hb) hzb

theorem obsSet_subset_outerSet {x y δ : ℝ} {c : CorridorCode} (hv : c.valid x y δ) :
    c.obsSet x y ⊆ c.outerSet x y := by
  have hε := hv.2.2.1
  rintro z ((hz | hz) | hz)
  · exact Or.inl (Or.inl ⟨Metric.ball_subset_ball (by linarith) hz.1, hz.2⟩)
  · exact Or.inl (Or.inr ⟨Metric.ball_subset_ball (by linarith) hz.1, hz.2⟩)
  · simp only [mem_iUnion] at hz
    obtain ⟨b, hb, hzb⟩ := hz
    exact Or.inr (mem_biUnion hb (Metric.ball_subset_ball (by linarith) hzb))

theorem isCompact_closure_obsSet (x y : ℝ) (c : CorridorCode) :
    IsCompact (closure (c.obsSet x y)) := by
  have hb1 : Bornology.IsBounded (Metric.ball (x : ℂ) c.ρx ∩ H) :=
    Metric.isBounded_ball.subset inter_subset_left
  have hb2 : Bornology.IsBounded (Metric.ball (y : ℂ) c.ρy ∩ H) :=
    Metric.isBounded_ball.subset inter_subset_left
  have hb3 : Bornology.IsBounded (⋃ b ∈ c.balls, b.set) := by
    induction c.balls using Finset.induction_on with
    | empty => simp
    | @insert a s _ ih =>
      simp only [Finset.mem_insert, iUnion_iUnion_eq_or_left]
      exact Metric.isBounded_ball.union ih
  exact ((hb1.union hb2).union hb3).isCompact_closure

theorem closure_obsSet_inter_H_subset_outerSet {x y δ : ℝ} {c : CorridorCode}
    (hv : c.valid x y δ) : closure (c.obsSet x y) ∩ H ⊆ c.outerSet x y := by
  have hε := hv.2.2.1
  intro z ⟨hzcl, hzH⟩
  rw [obsSet, closure_union, closure_union] at hzcl
  rcases hzcl with ((h1 | h2) | h3)
  · have hcb : z ∈ Metric.closedBall (x : ℂ) c.ρx :=
      closure_minimal (inter_subset_left.trans Metric.ball_subset_closedBall)
        Metric.isClosed_closedBall h1
    exact Or.inl (Or.inl ⟨Metric.closedBall_subset_ball (by linarith) hcb, hzH⟩)
  · have hcb : z ∈ Metric.closedBall (y : ℂ) c.ρy :=
      closure_minimal (inter_subset_left.trans Metric.ball_subset_closedBall)
        Metric.isClosed_closedBall h2
    exact Or.inl (Or.inr ⟨Metric.closedBall_subset_ball (by linarith) hcb, hzH⟩)
  · have hcl_u : closure (⋃ b ∈ c.balls, b.set) = ⋃ b ∈ c.balls, closure b.set := by
      induction c.balls using Finset.induction_on with
      | empty => simp
      | @insert a s _ ih =>
        simp only [Finset.mem_insert, iUnion_iUnion_eq_or_left, closure_union, ih]
    rw [hcl_u] at h3
    simp only [mem_iUnion] at h3
    obtain ⟨b, hb, hzb⟩ := h3
    exact Or.inr (mem_biUnion hb (RatBall.closure_subset_buffered (hv.2.2.2.2.2.1 b hb) hzb))

theorem contacts_collar {x y δ : ℝ} {c : CorridorCode} (hv : c.valid x y δ) :
    let contacts := {t : ℝ | (t : ℂ) ∈ closure (c.obsSet x y)}
    Ioo (x - c.ρx) (x + c.ρx) ⊆ contacts ∧
    Ioo (y - c.ρy) (y + c.ρy) ⊆ contacts ∧
    contacts ⊆ Icc (x - c.ρx) (x + c.ρx) ∪ Icc (y - c.ρy) (y + c.ρy) := by
  intro contacts
  have hmem_ball_cl : ∀ (a r t : ℝ), 0 < r → t ∈ Ioo (a - r) (a + r) →
      (t : ℂ) ∈ closure (Metric.ball (a : ℂ) r ∩ H) := by
    intro a r t hr ht
    have ht_ball : (t : ℂ) ∈ Metric.ball (a : ℂ) r := by
      rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, abs_lt]
      constructor <;> linarith [ht.1, ht.2]
    rw [Metric.mem_closure_iff]
    intro η hη
    obtain ⟨ρ, hρ, hρ_sub⟩ := Metric.isOpen_iff.1 Metric.isOpen_ball (t : ℂ) ht_ball
    let d := min (ρ / 2) (η / 2)
    have hd : 0 < d := lt_min (half_pos hρ) (half_pos hη)
    refine ⟨(t : ℂ) + (d : ℂ) * Complex.I, ⟨hρ_sub ?_, ?_⟩, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, show (t : ℂ) + (d : ℂ) * Complex.I - (t : ℂ) =
          (d : ℂ) * Complex.I by ring, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hd.le]
      exact (min_le_left _ _).trans_lt (half_lt_self hρ)
    · change 0 < ((t : ℂ) + (d : ℂ) * Complex.I).im
      simpa using hd
    · rw [dist_eq_norm, show (t : ℂ) - ((t : ℂ) + (d : ℂ) * Complex.I) =
          -((d : ℂ) * Complex.I) by ring, norm_neg, norm_mul, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_of_nonneg hd.le]
      exact (min_le_right _ _).trans_lt (half_lt_self hη)
  refine ⟨fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · exact closure_mono (subset_union_of_subset_left subset_union_left _)
      (hmem_ball_cl x c.ρx t hv.1 ht)
  · exact closure_mono (subset_union_of_subset_left subset_union_right _)
      (hmem_ball_cl y c.ρy t hv.2.1 ht)
  · change (t : ℂ) ∈ closure (c.obsSet x y) at ht
    rw [obsSet, closure_union, closure_union] at ht
    rcases ht with ((h1 | h2) | h3)
    · left
      have hcb : (t : ℂ) ∈ Metric.closedBall (x : ℂ) c.ρx :=
        closure_minimal (inter_subset_left.trans Metric.ball_subset_closedBall)
          Metric.isClosed_closedBall h1
      rw [Metric.mem_closedBall, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, abs_le] at hcb
      constructor <;> linarith [hcb.1, hcb.2]
    · right
      have hcb : (t : ℂ) ∈ Metric.closedBall (y : ℂ) c.ρy :=
        closure_minimal (inter_subset_left.trans Metric.ball_subset_closedBall)
          Metric.isClosed_closedBall h2
      rw [Metric.mem_closedBall, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, abs_le] at hcb
      constructor <;> linarith [hcb.1, hcb.2]
    · exfalso
      have hcl_u : closure (⋃ b ∈ c.balls, b.set) = ⋃ b ∈ c.balls, closure b.set := by
        induction c.balls using Finset.induction_on with
        | empty => simp
        | @insert a s _ ih =>
          simp only [Finset.mem_insert, iUnion_iUnion_eq_or_left, closure_union, ih]
      rw [hcl_u] at h3
      simp only [mem_iUnion] at h3
      obtain ⟨b, hb, htb⟩ := h3
      exact RatBall.closure_disjoint_real (hv.2.2.2.2.2.1 b hb) t htb

theorem mem_interior_contacts {x y δ : ℝ} {c : CorridorCode} (hv : c.valid x y δ) :
    let contacts := {t : ℝ | (t : ℂ) ∈ closure (c.obsSet x y)}
    x ∈ interior contacts ∧ y ∈ interior contacts := by
  obtain ⟨hx, hy, -⟩ := contacts_collar hv
  exact ⟨interior_maximal hx isOpen_Ioo ⟨by linarith [hv.1], by linarith [hv.1]⟩,
    interior_maximal hy isOpen_Ioo ⟨by linarith [hv.2.1], by linarith [hv.2.1]⟩⟩

/-- Every valid `CorridorCode` yields a genuine `Corridor` when paired with a conformal
map `f : outerSet → V` with derivative lift `a` and proper boundary behavior on the two
collars around `x` and `y`. -/
def toCorridor (x y : ℝ) (c : CorridorCode) (f : ℂ → ℂ) (a : ℂ → ℝ) : Corridor :=
  ⟨win (c.outerSet x y), win (c.obsSet x y), x, y, f, a⟩

theorem toCorridor_fits {x y δ : ℝ} {c : CorridorCode} (hxy : x ≠ y) (hv : c.valid x y δ)
    {V : Window} (hV : Greenian V) {f : ℂ → ℂ} {a : ℂ → ℝ}
    (hf_diff : DifferentiableOn ℂ f (c.outerSet x y))
    (hf_inj : InjOn f (c.outerSet x y))
    (hf_maps : MapsTo f (c.outerSet x y) (points V))
    (ha_lift : Lift (c.outerSet x y) f a)
    (hf_proper : ∀ t ∈ Ioo (x - δ) (x + δ) ∪ Ioo (y - δ) (y + δ),
      ∀ K ⊆ points V, IsCompact K → ∀ᶠ z in 𝓝[H] (t : ℂ), f z ∉ K) :
    (c.toCorridor x y f a).fits V := by
  have hop_obs : points (win (c.obsSet x y)) = c.obsSet x y := (isOpen_obsSet x y c).interior_eq
  have hop_out : points (win (c.outerSet x y)) = c.outerSet x y := (isOpen_outerSet x y c).interior_eq
  change (⟨win (c.outerSet x y), win (c.obsSet x y), x, y, f, a⟩ : Corridor).fits V
  have hne_obs : (c.obsSet x y).Nonempty := by
    refine ⟨(x : ℂ) + (((c.ρx : ℝ) / 2 : ℝ) : ℂ) * Complex.I, Or.inl (Or.inl ⟨?_, ?_⟩)⟩
    · rw [Metric.mem_ball, dist_eq_norm, show (x : ℂ) + (((c.ρx : ℝ) / 2 : ℝ) : ℂ) * Complex.I - (x : ℂ) =
          (((c.ρx : ℝ) / 2 : ℝ) : ℂ) * Complex.I by ring, norm_mul, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_of_nonneg (half_pos hv.1).le]
      linarith [hv.1]
    · change 0 < ((x : ℂ) + (((c.ρx : ℝ) / 2 : ℝ) : ℂ) * Complex.I).im
      simpa using half_pos hv.1
  have hne_out : (c.outerSet x y).Nonempty := hne_obs.mono (obsSet_subset_outerSet hv)
  have hcontacts_eq : (⟨win (c.outerSet x y), win (c.obsSet x y), x, y, f, a⟩ : Corridor).contacts =
      {t : ℝ | (t : ℂ) ∈ closure (c.obsSet x y)} := by
    unfold Corridor.contacts; simp only [hop_obs]
  obtain ⟨hix, hiy⟩ := mem_interior_contacts hv
  obtain ⟨-, -, hsub_c⟩ := contacts_collar hv
  refine ⟨hV, ?_, ?_, ?_, ?_, ?_, ?_, hxy, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `IsRegion (points outer)`
    rw [hop_out]; exact ⟨isOpen_outerSet x y c, hne_out, hv.2.2.2.2.2.2.2⟩
  · rw [hop_out]; exact outerSet_subset_H hv
  · -- `IsRegion (points obs)`
    rw [hop_obs]; exact ⟨isOpen_obsSet x y c, hne_obs, hv.2.2.2.2.2.2.1⟩
  · rw [hop_obs]; exact isCompact_closure_obsSet x y c
  · rw [hop_obs, hop_out]; exact closure_obsSet_inter_H_subset_outerSet hv
  · rw [hop_obs, hop_out]; exact obsSet_subset_outerSet hv
  · rwa [show (⟨win (c.outerSet x y), win (c.obsSet x y), x, y, f, a⟩ : Corridor).contacts =
      {t : ℝ | (t : ℂ) ∈ closure (c.obsSet x y)} from hcontacts_eq]
  · rwa [show (⟨win (c.outerSet x y), win (c.obsSet x y), x, y, f, a⟩ : Corridor).contacts =
      {t : ℝ | (t : ℂ) ∈ closure (c.obsSet x y)} from hcontacts_eq]
  · rwa [hop_out]
  · rwa [hop_out]
  · rwa [hop_out]
  · rwa [hop_out]
  · intro t ht
    change t ∈ (⟨win (c.outerSet x y), win (c.obsSet x y), x, y, f, a⟩ : Corridor).contacts at ht
    rw [hcontacts_eq] at ht
    rcases hsub_c ht with htx | hty
    · refine ⟨c.ε, hv.2.2.1, ?_, fun u hu K hKV hKc => ?_⟩
      · intro z hz
        rw [hop_out]
        refine Or.inl (Or.inl ⟨?_, hz.2⟩)
        have hz1 := hz.1
        rw [Metric.mem_ball] at hz1 ⊢
        calc dist z (x : ℂ) ≤ dist z (t : ℂ) + dist (t : ℂ) (x : ℂ) := dist_triangle _ _ _
          _ < (c.ε : ℝ) + (c.ρx : ℝ) := by
              have hdtx : dist (t : ℂ) (x : ℂ) ≤ (c.ρx : ℝ) := by
                rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
                constructor <;> linarith [htx.1, htx.2]
              linarith [hz1]
          _ = (c.ρx : ℝ) + (c.ε : ℝ) := add_comm _ _
      · exact hf_proper u (Or.inl ⟨by linarith [hu.1, htx.1, hv.2.2.1, hv.2.2.2.1],
          by linarith [hu.2, htx.2, hv.2.2.1, hv.2.2.2.1]⟩) K hKV hKc
    · refine ⟨c.ε, hv.2.2.1, ?_, fun u hu K hKV hKc => ?_⟩
      · intro z hz
        rw [hop_out]
        refine Or.inl (Or.inr ⟨?_, hz.2⟩)
        have hz1 := hz.1
        rw [Metric.mem_ball] at hz1 ⊢
        calc dist z (y : ℂ) ≤ dist z (t : ℂ) + dist (t : ℂ) (y : ℂ) := dist_triangle _ _ _
          _ < (c.ε : ℝ) + (c.ρy : ℝ) := by
              have hdty : dist (t : ℂ) (y : ℂ) ≤ (c.ρy : ℝ) := by
                rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
                constructor <;> linarith [hty.1, hty.2]
              linarith [hz1]
          _ = (c.ρy : ℝ) + (c.ε : ℝ) := add_comm _ _
      · exact hf_proper u (Or.inr ⟨by linarith [hu.1, hty.1, hv.2.2.1, hv.2.2.2.2.1],
          by linarith [hu.2, hty.2, hv.2.2.1, hv.2.2.2.2.1]⟩) K hKV hKc

end CorridorCode

/-! ### Covering any compact pair of `gateArc`s meeting at a contact by a valid `CorridorCode` -/

end IGBlueprint.Lib.N27_4
