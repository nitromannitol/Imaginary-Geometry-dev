import MoT.Sk35Def

/-!
# Piece 35.S4b, part B: the correspondence of the points of two sides with the same code

Two sides with the same code `s`. `Img x y` says that the point `x` of the second side and the point `y` of the first have the same name: the same
time on the contour, or the same place in the disk of the same time, where the charts of the two disks differ by `z ↦ a z + b`. Here: every
point has a partner (`Img.total`), only one (`Img.unique`), the relation is symmetric (`Img.symm`), and it holds on the closed disks (`img_closed`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S35S4B

open Sk35 For

variable {γ : ℝ}

/-! ## The maps `z ↦ a z + b` -/

theorem aff_im (a b : ℝ) (z : ℂ) : (affChart a b z).im = a * z.im := by simp [affChart]

theorem aff_real (a b x : ℝ) : affChart a b (x : ℂ) = ((a * x + b : ℝ) : ℂ) := by simp [affChart]

theorem aff_mem {a b : ℝ} (ha : 0 < a) {z : ℂ} (hz : z ∈ IGBlueprint.H) : affChart a b z ∈ IGBlueprint.H := by
  show 0 < (affChart a b z).im
  rw [aff_im]; exact mul_pos ha hz

theorem aff_inv {a : ℝ} (b : ℝ) (ha : 0 < a) (z : ℂ) : affChart a b (affChart a⁻¹ (-(b / a)) z) = z := by
  have : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
  simp only [affChart]; push_cast; field_simp; ring

theorem aff_inv' {a : ℝ} (b : ℝ) (ha : 0 < a) (z : ℂ) : affChart a⁻¹ (-(b / a)) (affChart a b z) = z := by
  have : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
  simp only [affChart]; push_cast; field_simp; ring

theorem confOnto_aff {a : ℝ} (b : ℝ) (ha : 0 < a) : ConfOnto (affChart a b) hWin hWin := by
  refine ⟨((differentiable_id.const_mul (a : ℂ)).add_const (b : ℂ)).differentiableOn, fun z hz => aff_mem ha hz, ?_, ?_⟩
  · intro z _ w _ h
    rw [← aff_inv' b ha z, h, aff_inv' b ha]
  · intro z hz
    exact ⟨_, aff_mem (inv_pos.2 ha) hz, aff_inv b ha z⟩

theorem continuous_affSph {a : ℝ} (b : ℝ) (ha : 0 < a) : Continuous (atInfinity (affChart a b)) := by
  have h0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
  refine OnePoint.continuous_map ((continuous_const.mul continuous_id).add continuous_const) ?_
  rw [coclosedCompact_eq_cocompact]
  exact ((Homeomorph.mulLeft₀ (a : ℂ) h0).trans (Homeomorph.addRight (b : ℂ))).isClosedEmbedding.tendsto_cocompact

theorem affSph_closed {a : ℝ} (b : ℝ) (ha : 0 < a) : MapsTo (atInfinity (affChart a b)) (closure half) (closure half) := by
  refine MapsTo.closure ?_ (continuous_affSph b ha)
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨_, aff_mem ha hz, rfl⟩

/-- A point of the closed half-plane is inside, real, or `∞`. -/
theorem closed_cases {w : Sph} (hw : w ∈ closure half) : (∃ z ∈ IGBlueprint.H, w = pt z) ∨ (∃ x : ℝ, w = realPt x) ∨ w = pole := by
  induction w using OnePoint.rec with
  | infty => exact .inr (.inr rfl)
  | coe z =>
    have h : 0 ≤ z.im := Lib.N1_1.mem_closure_half hw
    rcases h.lt_or_eq with h | h
    · exact .inl ⟨z, h, rfl⟩
    · exact .inr (.inl ⟨z.re, congrArg pt (Complex.ext rfl h.symm)⟩)

/-! ## Fields of the same rooted disk -/

theorem same_symm {a b : ℝ} (ha : 0 < a) {g g' : HField} (h : g' = chg γ hWin (affChart a b) g) :
    g = chg γ hWin (affChart a⁻¹ (-(b / a))) g' := by
  rw [h, chg_comp γ (confOnto_aff b ha).conf (confOnto_aff _ (inv_pos.2 ha)).conf,
    show affChart a b ∘ affChart a⁻¹ (-(b / a)) = id from funext (aff_inv b ha), chg_id]

theorem same_equiv : Equivalence (SameRooted γ) where
  refl g := ⟨1, 0, one_pos, by rw [show affChart 1 0 = id from funext fun z => by simp [affChart], chg_id]⟩
  symm := fun ⟨a, b, ha, h⟩ => ⟨_, _, inv_pos.2 ha, same_symm ha h⟩
  trans := by
    rintro g g' g'' ⟨a, b, ha, rfl⟩ ⟨c, d, hc, rfl⟩
    refine ⟨a * c, a * d + b, mul_pos ha hc, ?_⟩
    rw [chg_comp γ (confOnto_aff b ha).conf (confOnto_aff d hc).conf]
    congr 1
    funext z; simp only [affChart, Function.comp]; push_cast; ring

theorem same_of_mk {g g' : HField} (h : RDisk.mk γ g = RDisk.mk γ g') : SameRooted γ g g' :=
  same_equiv.eqvGen_iff.1 (Quot.eqvGen_exact h)

/-! ## Two sides with one code -/

variable {e : Side} {s : Zip.SideCode γ} {X X' : Set Pos} {Q Q' : ℝ → Pos} {Dk Dk' : ℝ → (Sph → Pos) → HField → Prop}

/-- The disks of the time `r` on both sides, with charts which differ by `z ↦ a z + b`. -/
structure Pair (γ : ℝ) (Dk Dk' : ℝ → (Sph → Pos) → HField → Prop) (r : ℝ) (φ φ' : Sph → Pos) (a b : ℝ) : Prop where
  pos : 0 < a
  ex : ∃ g g', Dk r φ g ∧ Dk' r φ' g' ∧ g' = chg γ hWin (affChart a b) g

/-- `x` on the second side and `y` on the first have the same name. -/
def Img (γ : ℝ) (Q Q' : ℝ → Pos) (Dk Dk' : ℝ → (Sph → Pos) → HField → Prop) (x y : Pos) : Prop :=
  (∃ t, x = Q' t ∧ y = Q t) ∨
  ∃ r φ φ' a b, Pair γ Dk Dk' r φ φ' a b ∧ ∃ z ∈ IGBlueprint.H, x = φ' (pt z) ∧ y = φ (pt (affChart a b z))

theorem Pair.symm {r : ℝ} {φ φ' : Sph → Pos} {a b : ℝ} (h : Pair γ Dk Dk' r φ φ' a b) :
    Pair γ Dk' Dk r φ' φ a⁻¹ (-(b / a)) := by
  obtain ⟨g, g', h1, h2, h3⟩ := h.ex
  exact ⟨inv_pos.2 h.pos, g', g, h2, h1, same_symm h.pos h3⟩

theorem Img.symm {x y : Pos} (h : Img γ Q Q' Dk Dk' x y) : Img γ Q' Q Dk' Dk y x := by
  rcases h with ⟨t, h1, h2⟩ | ⟨r, φ, φ', a, b, hp, z, hz, h1, h2⟩
  · exact .inl ⟨t, h2, h1⟩
  · exact .inr ⟨r, φ', φ, _, _, hp.symm, _, aff_mem hp.pos hz, h2, by rw [aff_inv' b hp.pos]; exact h1⟩

/-- The chart of a pair is `z ↦ a z + b` on the coordinate. -/
theorem Pair.zPt (A : IsSlide γ e s X Q Dk) {r : ℝ} {φ φ' : Sph → Pos} {a b : ℝ} (h : Pair γ Dk Dk' r φ φ' a b) :
    ∃ g g', Dk r φ g ∧ Dk' r φ' g' ∧ ∀ v, Zip.zPt γ e g v = atInfinity (affChart a b) (Zip.zPt γ e g' v) := by
  obtain ⟨g, g', h1, h2, h3⟩ := h.ex
  exact ⟨g, g', h1, h2, fun v => h3 ▸ A.chart r φ g h1 a b h.pos v⟩

variable (A : IsSlide γ e s X Q Dk) (B : IsSlide γ e s X' Q' Dk')
include A B

/-- `a` and `b` are determined by the two fields. -/
theorem Pair.unique {r : ℝ} {φ φ' ψ ψ' : Sph → Pos} {a b c d : ℝ} (h : Pair γ Dk Dk' r φ φ' a b)
    (k : Pair γ Dk Dk' r ψ ψ' c d) : φ = ψ ∧ φ' = ψ' ∧ affChart a b = affChart c d := by
  obtain ⟨g, g', h1, h2, h3⟩ := h.zPt A
  obtain ⟨f, f', k1, k2, k3⟩ := k.zPt A
  obtain ⟨rfl, rfl⟩ := A.uniq _ _ _ _ _ h1 k1
  obtain ⟨rfl, rfl⟩ := B.uniq _ _ _ _ _ h2 k2
  refine ⟨rfl, rfl, ?_⟩
  have key : ∀ x : ℝ, a * x + b = c * x + d := fun x => by
    obtain ⟨v, -, hv⟩ : realPt x ∈ Zip.zPt γ e g' '' Ioo 0 (-Lev.jump s.path r) := (B.bdry _ _ _ h2).2 ▸ mem_range_self x
    have h4 := (h3 v).symm.trans (k3 v)
    rw [hv] at h4
    have h5 : affChart a b (x : ℂ) = affChart c d (x : ℂ) := OnePoint.coe_injective h4
    rw [aff_real, aff_real] at h5
    exact Complex.ofReal_injective h5
  have h0 := key 0
  have h1 := key 1
  have hb : b = d := by linarith
  have hc : a = c := by linarith
  rw [hb, hc]

theorem fibre_iff (t t' : ℝ) : Q' t = Q' t' ↔ Q t = Q t' := by
  rcases lt_trichotomy t t' with h | rfl | h
  · rw [A.fibre _ _ h, B.fibre _ _ h]
  · simp
  · rw [eq_comm, eq_comm (a := Q t), A.fibre _ _ h, B.fibre _ _ h]

theorem Img.unique {x y y' : Pos} (h : Img γ Q Q' Dk Dk' x y) (h' : Img γ Q Q' Dk Dk' x y') : y = y' := by
  have off : ∀ {t r φ φ' a b z}, Pair γ Dk Dk' r φ φ' a b → z ∈ IGBlueprint.H → Q' t ≠ φ' (pt z) := by
    intro t r φ φ' a b z hp hz h
    obtain ⟨g, g', -, h2, -⟩ := hp.ex
    exact disjoint_left.1 (B.open_inj _ _ _ h2).2 ⟨_, ⟨z, hz, rfl⟩, rfl⟩ ⟨t, h⟩
  rcases h with ⟨t, h1, h2⟩ | ⟨r, φ, φ', a, b, hp, z, hz, h1, h2⟩ <;>
    rcases h' with ⟨t', k1, k2⟩ | ⟨r', ψ, ψ', c, d, kp, w, hw, k1, k2⟩
  · rw [h2, k2]; exact (fibre_iff A B t t').1 (h1.symm.trans k1)
  · exact (off kp hw (h1.symm.trans k1)).elim
  · exact (off hp hz (k1.symm.trans h1)).elim
  · have hr : r = r' := by
      by_contra hr
      obtain ⟨g, g', -, hd, -⟩ := hp.ex
      obtain ⟨f, f', -, kd, -⟩ := kp.ex
      exact disjoint_left.1 (B.open_disj _ _ _ _ _ _ hd kd hr) ⟨_, ⟨z, hz, rfl⟩, h1.symm⟩ ⟨_, ⟨w, hw, rfl⟩, k1.symm⟩
    subst hr
    obtain ⟨rfl, rfl, hac⟩ := hp.unique A B kp
    obtain ⟨g, g', -, hd, -⟩ := hp.ex
    have hzw : z = w := OnePoint.coe_injective ((B.open_inj _ _ _ hd).1 ⟨z, hz, rfl⟩ ⟨w, hw, rfl⟩ (h1.symm.trans k1))
    rw [h2, k2, hac, hzw]

/-- Each disk of the second side has its partner on the first. -/
theorem exists_pair {r : ℝ} {φ' : Sph → Pos} {g' : HField} (h : Dk' r φ' g') :
    ∃ φ g a b, 0 < a ∧ Dk r φ g ∧ g' = chg γ hWin (affChart a b) g := by
  obtain ⟨h1, h2, -, -⟩ := B.mark _ _ _ h
  obtain ⟨φ, g, hd⟩ := A.disk r h1
  obtain ⟨a, b, ha, hg⟩ := same_of_mk ((A.mark _ _ _ hd).2.1.trans h2.symm)
  exact ⟨φ, g, a, b, ha, hd, hg⟩

theorem Img.total {x : Pos} (hx : x ∈ X') : ∃ y ∈ X, Img γ Q Q' Dk Dk' x y := by
  rw [B.union] at hx
  rcases hx with ⟨t, rfl⟩ | ⟨r, φ', g', z, hz, hd, rfl⟩
  · exact ⟨Q t, A.union ▸ .inl (mem_range_self t), .inl ⟨t, rfl, rfl⟩⟩
  · obtain ⟨φ, g, a, b, ha, h1, h2⟩ := exists_pair A B hd
    exact ⟨φ (pt (affChart a b z)), (A.closed _ _ _ h1).1 (subset_closure ⟨_, aff_mem ha hz, rfl⟩),
      .inr ⟨r, φ, φ', a, b, ⟨ha, g, g', h1, hd, h2⟩, z, hz, rfl, rfl⟩⟩

/-- On the closed disks, with boundary and root, the correspondence is `z ↦ a z + b`: by (slidepass) and `φ(∞) = Q r`. -/
theorem img_closed {r : ℝ} {φ φ' : Sph → Pos} {a b : ℝ} (h : Pair γ Dk Dk' r φ φ' a b) {w : Sph} (hw : w ∈ closure half) :
    Img γ Q Q' Dk Dk' (φ' w) (φ (atInfinity (affChart a b) w)) := by
  rcases closed_cases hw with ⟨z, hz, rfl⟩ | ⟨x, rfl⟩ | rfl
  · exact .inr ⟨r, φ, φ', a, b, h, z, hz, rfl, rfl⟩
  · obtain ⟨g, g', h1, h2, h3⟩ := h.zPt A
    obtain ⟨v, hv, hx⟩ : realPt x ∈ Zip.zPt γ e g' '' Ioo 0 (-Lev.jump s.path r) := (B.bdry _ _ _ h2).2 ▸ mem_range_self x
    refine .inl ⟨sSup {v' | v' < r ∧ s.path v' < s.path r + v}, ?_, ?_⟩
    · rw [← hx, B.pass _ _ _ h2 v hv]
    · rw [← hx, ← h3, A.pass _ _ _ h1 v hv]
  · obtain ⟨g, g', h1, h2, -⟩ := h.ex
    exact .inl ⟨r, (B.mark _ _ _ h2).2.2.2, (A.mark _ _ _ h1).2.2.2⟩

end MoT.S35S4B
