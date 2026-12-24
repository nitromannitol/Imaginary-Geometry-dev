import IGBlueprint.Lib.N11_4RgaPair
import IGBlueprint.Lib.N17_2Chart

/-!
# Node 11.4, the uniform gate: finitely many classes

`classes`: the pairs `(T, W)` with `T` a connected set in the closed half plane with the point `0`, inside the closed unit
disc, `W` a connected set with the point `∞`, and `T`, `W` at a distance at least `κ`, lie in finitely many pairs
of the same kind. Two sets `T` are in the same class when they are near the same points of a finite net.
`uniform`: so one finite list of disc charts serves for all of them.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric

namespace IGBlueprint.Lib.N11_4Rga

open Lib.N11_4 Lib.N11_4FrG

/-- The pairs with a relative distance `κ`. -/
structure Apart (κ : ℝ) (T : Set ℂ) (W : Set Sph) : Prop where
  conn : IsPreconnected T
  zero : (0 : ℂ) ∈ T
  up : ∀ z ∈ T, 0 ≤ z.im
  size : ∀ z ∈ T, ‖z‖ ≤ 1
  wconn : IsPreconnected W
  wpole : pole ∈ W
  wup : W ⊆ closure half
  wfin : ∃ w : ℂ, pt w ∈ W
  far : ∀ z ∈ T, ∀ w : ℂ, pt w ∈ W → κ ≤ ‖z - w‖

/-- What one disc chart does for a pair. -/
structure Serves (L : ℂ → ℂ) (r : ℝ) (T : Set ℂ) (W : Set Sph) : Prop where
  off : Disjoint W (lsph L '' ball 0 1)
  hold : ∀ z ∈ T, ∃ w : ℂ, 0 ≤ w.im ∧ ‖w‖ ≤ r ∧ L w = z

/-- A disc chart which is joined to `∞` beyond every circle. -/
def Joins (L : ℂ → ℂ) : Prop := ∀ ρ : ℝ, 0 < ρ → ρ < 1 → ∃ C : Set Sph, IsPreconnected C ∧ pole ∈ C ∧ C ⊆ closure half ∧
  Disjoint C (lsph L '' {w | 0 ≤ w.im ∧ ‖w‖ = ρ}) ∧ lsph L '' sec ρ 1 ⊆ C

theorem preconn_bUnion {X Y : Type*} [TopologicalSpace Y] {P : Set X} {g : X → Set Y} (y : Y) (h1 : ∀ p ∈ P, y ∈ g p)
    (h2 : ∀ p ∈ P, IsPreconnected (g p)) : IsPreconnected (⋃ p ∈ P, g p) := by
  rw [← sUnion_image]
  exact isPreconnected_sUnion y _ (by rintro _ ⟨p, hp, rfl⟩; exact h1 p hp) (by rintro _ ⟨p, hp, rfl⟩; exact h2 p hp)

/-- One chart for all pairs which are near the same set `A` of points. -/
theorem one_class {κ : ℝ} (hκ : 0 < κ) (A : Set ℂ) : ∃ (L : ℂ → ℂ) (r : ℝ), Dsk L ∧ 0 < r ∧ r < 1 ∧ Joins L ∧
    ∀ T W, Apart κ T W → (∀ z ∈ T, ∃ x ∈ A, ‖z - x‖ ≤ κ / 8) → (∀ x ∈ A, ∃ z ∈ T, ‖z - x‖ ≤ κ / 8) → Serves L r T W := by
  set P : Set (Set ℂ × Set Sph) := {p | Apart κ p.1 p.2 ∧ (∀ z ∈ p.1, ∃ x ∈ A, ‖z - x‖ ≤ κ / 8) ∧
    ∀ x ∈ A, ∃ z ∈ p.1, ‖z - x‖ ≤ κ / 8} with hP
  by_cases hne : P.Nonempty
  swap
  · -- the identity serves for no pair
    refine ⟨id, 1 / 2, ⟨differentiableOn_id, injOn_id _, rfl, fun _ _ => Iff.rfl, fun _ _ h => h⟩, by norm_num, by norm_num,
      fun ρ hρ hρ1 => ?_, fun T W h h1 h2 => (hne ⟨(T, W), h, h1, h2⟩).elim⟩
    have hd := (⟨differentiableOn_id, injOn_id _, rfl, fun _ _ => Iff.rfl, fun _ _ h => h⟩ : Dsk id)
    refine ⟨insert pole (pt '' {w : ℂ | 0 < w.im ∧ ρ < ‖w‖}), ?_, mem_insert _ _, ?_, ?_, ?_⟩
    · have e : {w : ℂ | 0 < w.im ∧ ρ < ‖w‖} = pol '' (Ioi ρ ×ˢ Ioo 0 Real.pi) := by
        ext w
        constructor
        · intro hw
          have h1 : w ∈ sec ρ (‖w‖ + 1) := ⟨hw.1, hw.2, by linarith⟩
          rw [sec_eq hρ.le] at h1
          obtain ⟨p, hp, rfl⟩ := h1
          exact ⟨p, ⟨hp.1.1, hp.2⟩, rfl⟩
        · rintro ⟨p, hp, rfl⟩
          have h1 : pol p ∈ sec ρ (p.1 + 1) := by rw [sec_eq hρ.le]; exact ⟨p, ⟨⟨hp.1, by linarith⟩, hp.2⟩, rfl⟩
          exact ⟨h1.1, h1.2.1⟩
      have hc : IsPreconnected (pt '' {w : ℂ | 0 < w.im ∧ ρ < ‖w‖}) := by
        rw [e]
        exact ((isPreconnected_Ioi.prod isPreconnected_Ioo).image _ continuous_pol.continuousOn).image _
          OnePoint.continuous_coe.continuousOn
      refine hc.subset_closure (subset_insert _ _) (insert_subset ?_ subset_closure)
      refine mem_closure_of_tendsto (f := fun n : ℕ => pt (((n : ℝ) + ρ + 1 : ℝ) * I)) (b := atTop) ?_ (Eventually.of_forall fun n => ?_)
      · refine OnePoint.tendsto_coe_infty.comp ?_
        rw [coclosedCompact_eq_cocompact, ← cobounded_eq_cocompact]
        refine tendsto_norm_atTop_iff_cobounded.1 (tendsto_atTop_mono (fun n : ℕ => ?_) tendsto_natCast_atTop_atTop)
        rw [norm_mul, norm_I, mul_one, norm_real]
        exact (by linarith : (n : ℝ) ≤ (n : ℝ) + ρ + 1).trans (le_abs_self _)
      · have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        refine ⟨_, ⟨?_, ?_⟩, rfl⟩
        · rw [im_ofReal_mul, I_im, mul_one]; linarith
        · rw [norm_mul, norm_I, mul_one, norm_real]
          exact (by linarith : ρ < (n : ℝ) + ρ + 1).trans_le (le_abs_self _)
    · refine insert_subset N17_2Chart.pole_mem ?_
      rintro _ ⟨w, hw, rfl⟩
      exact N6_1.pt_mem_closure_half' hw.1.le
    · refine disjoint_left.2 ?_
      rintro q (rfl | ⟨w, hw, rfl⟩) ⟨u, ⟨-, hu⟩, e⟩
      · exact OnePoint.coe_ne_infty _ e
      · have : u = w := OnePoint.coe_injective e
        exact hw.2.ne' (this ▸ hu)
    · rintro _ ⟨w, hw, rfl⟩
      exact Or.inr ⟨w, ⟨hw.1, hw.2.1⟩, rfl⟩
  · obtain ⟨p₀, hp₀⟩ := hne
    set T₁ : Set ℂ := closure (⋃ p ∈ P, p.1) with hT₁
    set W₁ : Set Sph := closure (⋃ p ∈ P, p.2) with hW₁
    have hsize : T₁ ⊆ closedBall 0 1 := closure_minimal (iUnion₂_subset fun p hp z hz =>
      mem_closedBall_zero_iff.2 (hp.1.size z hz)) isClosed_closedBall
    have hT₁c : IsCompact T₁ := (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure hsize
    have hT₁p : IsPreconnected T₁ := (preconn_bUnion (0 : ℂ) (fun p hp => hp.1.zero) fun p hp => hp.1.conn).closure
    have hW₁p : IsPreconnected W₁ := (preconn_bUnion (pole : Sph) (fun p hp => hp.1.wpole) fun p hp => hp.1.wconn).closure
    have hup : ∀ z ∈ T₁, 0 ≤ z.im := fun z hz => closure_minimal (iUnion₂_subset fun p hp z hz => hp.1.up z hz)
      (isClosed_le continuous_const continuous_im) hz
    -- the distance of the unions
    have hfar : ∀ p ∈ P, ∀ z ∈ p.1, ∀ q ∈ P, ∀ w : ℂ, pt w ∈ q.2 → 3 * κ / 4 ≤ ‖z - w‖ := by
      intro p hp z hz q hq w hw
      obtain ⟨x, hx, h1⟩ := hp.2.1 z hz
      obtain ⟨z', hz', h2⟩ := hq.2.2 x hx
      have h3 := hq.1.far z' hz' w hw
      have h4 : ‖z' - w‖ ≤ ‖z' - x‖ + ‖z - x‖ + ‖z - w‖ := by
        have e : z' - w = (z' - x) - (z - x) + (z - w) := by ring
        rw [e]
        exact (norm_add_le _ _).trans (by linarith [norm_sub_le (z' - x) (z - x)])
      linarith
    have hdis : Disjoint (pt '' T₁) W₁ := by
      refine disjoint_left.2 ?_
      rintro _ ⟨z, hz, rfl⟩ hW
      have hO : pt '' ball z (κ / 4) ∈ 𝓝 (pt z) := OnePoint.isOpenMap_coe.image_mem_nhds (ball_mem_nhds z (by linarith))
      obtain ⟨_, ⟨w, hw, rfl⟩, h1⟩ := mem_closure_iff_nhds.1 hW _ hO
      obtain ⟨q, hq, hwq⟩ := mem_iUnion₂.1 h1
      obtain ⟨z', hz', h2⟩ := mem_closure_iff_nhds.1 hz _ (ball_mem_nhds z (show 0 < κ / 4 by linarith))
      obtain ⟨p, hp, hzp⟩ := mem_iUnion₂.1 h2
      have h3 := hfar p hp z' hzp q hq w hwq
      have h4 : ‖z' - w‖ ≤ ‖z' - z‖ + ‖w - z‖ := by
        rw [show z' - w = (z' - z) - (w - z) by ring]; exact norm_sub_le _ _
      have h5 := mem_ball_iff_norm.1 hz'
      have h6 := mem_ball_iff_norm.1 hw
      linarith
    have hsubT : ∀ p ∈ P, p.1 ⊆ T₁ := fun p hp => (subset_iUnion₂ (s := fun (p : Set ℂ × Set Sph) (_ : p ∈ P) => p.1) p hp).trans subset_closure
    have hsubW : ∀ p ∈ P, p.2 ⊆ W₁ := fun p hp => (subset_iUnion₂ (s := fun (p : Set ℂ × Set Sph) (_ : p ∈ P) => p.2) p hp).trans subset_closure
    obtain ⟨w, hw⟩ := hp₀.1.wfin
    obtain ⟨L, h1, h2, ⟨r, hr0, hr1, hr⟩, h3⟩ := exists_dsk (T := pt '' T₁) (W := W₁) (hT₁c.image OnePoint.continuous_coe)
      (hT₁p.image _ OnePoint.continuous_coe.continuousOn) ⟨0, hsubT p₀ hp₀ hp₀.1.zero, rfl⟩
      (by rintro _ ⟨z, hz, rfl⟩; exact N6_1.pt_mem_closure_half' (hup z hz))
      (by rintro ⟨z, -, e⟩; exact OnePoint.coe_ne_infty _ e) isClosed_closure hW₁p (hsubW p₀ hp₀ hp₀.1.wpole)
      (closure_minimal (iUnion₂_subset fun p hp => hp.1.wup) isClosed_closure) ⟨w, hsubW p₀ hp₀ hw⟩ hdis
    refine ⟨L, r, h1, hr0, hr1, h3, fun T W h h4 h5 => ⟨?_, fun z hz => ?_⟩⟩
    · exact h2.mono_left (hsubW (T, W) ⟨h, h4, h5⟩)
    · obtain ⟨w, hw1, hw2, e⟩ := hr (pt z) ⟨z, hsubT (T, W) ⟨h, h4, h5⟩ hz, rfl⟩
      exact ⟨w, hw1, hw2, OnePoint.coe_injective e⟩

/-- **Finitely many charts serve for all pairs at a relative distance `κ`.** -/
theorem uniform {κ : ℝ} (hκ : 0 < κ) : ∃ (ι : Type) (_ : Finite ι) (L : ι → ℂ → ℂ) (r : ι → ℝ),
    (∀ i, Dsk (L i) ∧ 0 < r i ∧ r i < 1 ∧ Joins (L i)) ∧ ∀ T W, Apart κ T W → ∃ i, Serves (L i) (r i) T W := by
  obtain ⟨N, -, hNf, hN⟩ := finite_approx_of_totallyBounded (isCompact_closedBall (0 : ℂ) 1).totallyBounded (κ / 8) (by linarith)
  have hfin : Finite (Set.powerset N) := hNf.finite_subsets
  choose L r h1 h2 h3 h4 h5 using fun A : Set.powerset N => one_class hκ (A : Set ℂ)
  refine ⟨Set.powerset N, hfin, L, r, fun A => ⟨h1 A, h2 A, h3 A, h4 A⟩, fun T W h => ?_⟩
  refine ⟨⟨{x ∈ N | ∃ z ∈ T, ‖z - x‖ ≤ κ / 8}, fun x hx => hx.1⟩, h5 _ T W h (fun z hz => ?_) fun x hx => hx.2⟩
  obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.1 (hN (mem_closedBall_zero_iff.2 (h.size z hz)))
  have h6 := (mem_ball_iff_norm.1 hzx).le
  exact ⟨x, ⟨hx, z, hz, h6⟩, h6⟩

end IGBlueprint.Lib.N11_4Rga
