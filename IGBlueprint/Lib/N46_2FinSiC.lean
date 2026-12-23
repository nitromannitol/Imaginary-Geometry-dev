import IGBlueprint.Lib.N46_2FinSiB
import IGBlueprint.Lib.N46_2FinGlu

/-!
# Node 46.2: the sight

`sgt`: the event, the domain and the record of each label, read from the tested pairs. `sgt_inv`: adding a smooth function supported in
the domain changes none of them.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real ENNReal Classical

namespace IGBlueprint.Lib.N46_2Fin

open IGBlueprint IGBlueprint.Lib

/-- The areas of the labels. -/
def area (z : SeedList) (R : Rdr) (y : Fam) (i : ℕ) : ℝ := sphericalArea (hull z (R.pr i y))

/-- The successful pair in the pin of its own domain. -/
def keep (R : Rdr) {r : ℝ} (g : WPField r) (y : Fam) (i j : ℕ) : Option RegularPair :=
  if R.pr i y j then some (R.su j (exteriorIndex g (out (R.dom j y))) y) else none

/-- **The sight.** -/
def sgt (p : Seed) (z : SeedList) (R : Rdr) : Sight p where
  E i := {g | fam p z g ∈ R.ev i}
  U i g := R.dom i (fam p z g)
  Z i g := (area z R (fam p z g) i, areaPath z (R.pr i (fam p z g)) (area z R (fam p z g)) i, keep R g (fam p z g) i,
    outer g (out (R.dom i (fam p z g))))

theorem areaPath_congr {z : SeedList} {β : ℕ → Prop} {a b : ℕ → ℝ} {i : ℕ} (hi : a i = b i) (h : ∀ j, β j → a j = b j) :
    areaPath z β a i = areaPath z β b i := by
  funext t
  unfold areaPath
  have e : ∀ n : ℕ, {j | β j ∧ |a j - t| < 1/((n : ℝ)+1)} = {j | β j ∧ |b j - t| < 1/((n : ℝ)+1)} := fun n => by
    ext j
    exact and_congr_right fun hj => by rw [h j hj]
  simp only [hi, e]

section Pin
variable {r : ℝ} {U : Window} {ψ : PlaneTest} {g : WPField r} {k : ℤ}

/-- The index of the pin moves with the representative. -/
theorem index_add (hr : 0 < r) (hU : Site U) (hψ : tsupport ψ ⊆ points U) (h : (add ψ g).rep = shift (g.rep + regular ⊤ ψ) (k * r)) :
    exteriorIndex (add ψ g) (out U) + k = exteriorIndex g (out U) := by
  have h1 := pinned_add hr hU hψ g
  unfold pinned at h1
  rw [h, N25_2Pin.shift_shift, shift_add_reg] at h1
  have h2 := add_right_cancel h1
  refine shift_inj hr (h := g.rep) ?_
  rw [← h2]; congr 1; push_cast; ring

theorem outer_add (hr : 0 < r) (hU : Site U) (hψ : tsupport ψ ⊆ points U) : outer (add ψ g) (out U) = outer g (out U) := by
  unfold outer
  congr 1
  show restrictField (out U) (pinned U (add ψ g)) = restrictField (out U) (pinned U g)
  rw [pinned_add hr hU hψ g]
  refine N25_2.fld_ext fun φ => ?_
  rw [res_apply, res_apply]
  show pinned U g (up φ) + regular ⊤ ψ (up φ) = pinned U g (up φ)
  rw [N34_5FinPrj.reg_test, integral_eq_zero_of_ae, add_zero]
  refine ae_of_all _ fun w => ?_
  show ψ w * up φ w = 0
  by_cases hw : w ∈ tsupport ψ
  · have h1 : w ∉ tsupport φ := fun h2 => by
      have h3 : w ∈ points (out U) := φ.tsupport_subset h2
      rw [points_out] at h3
      exact h3 (subset_closure (hψ hw))
    rw [up_apply, image_eq_zero_of_notMem_tsupport h1, mul_zero]
  · rw [image_eq_zero_of_notMem_tsupport hw, zero_mul]

end Pin

variable {p : Seed} {z : SeedList} {R : Rdr}

theorem tsupport_neg' (ψ : PlaneTest) : tsupport (-ψ : PlaneTest) = tsupport ψ := by
  have : ((-ψ : PlaneTest) : ℂ → ℝ) = -(ψ : ℂ → ℝ) := rfl
  rw [this]
  unfold tsupport
  rw [Function.support_neg]

theorem add_neg {r : ℝ} (hr : 0 < r) (ψ : PlaneTest) (g : WPField r) : add (-ψ) (add ψ g) = g := by
  rw [add_add hr, add_neg_cancel, add_zero' hr]

/-- The labels before `i` stay. -/
theorem pr_same (hp : p.good) (hq : p.q < 4) (hC : ∀ᵐ g ∂wpField p.r, R.Con (fam p z g) (pos p z g)) (ψ : PlaneTest) :
    ∀ᵐ g ∂wpField p.r, ∀ i, fam p z g ∈ R.ev i → tsupport ψ ⊆ points (R.dom i (fam p z g)) →
      R.pr i (fam p z (add ψ g)) = R.pr i (fam p z g) := by
  have hr := N21_2.seed_r_pos hp
  refine ae_all_iff.2 fun i => ?_
  filter_upwards [stay z R hp hq hC i ψ, ae_add hr ψ (stay z R hp hq hC i (-ψ)), hC, ae_add hr ψ hC] with g h1 h2 h3 h4 hi hψ
  obtain ⟨k, hk⟩ := h1 hi hψ
  have hii := h3.self i hi
  have hi' := hk.ev i hii
  obtain ⟨l, hl⟩ := h2 hi' (by rw [tsupport_neg', hk.dom i hii]; exact hψ)
  have hii' := h4.self i hi'
  funext j
  refine propext ⟨fun hj => ?_, fun hj => hk.pr j i hj hii hj⟩
  have := hl.pr j i hj hii' hj
  rwa [add_neg hr] at this

/-- **The record does not see the field in the domain.** -/
theorem sgt_inv (hp : p.good) (hq : p.q < 4) (hC : ∀ᵐ g ∂wpField p.r, R.Con (fam p z g) (pos p z g)) (i : ℕ) (ψ : PlaneTest) :
    ∀ᵐ g ∂wpField p.r, g ∈ (sgt p z R).E i → tsupport ψ ⊆ points ((sgt p z R).U i g) →
      add ψ g ∈ (sgt p z R).E i ∧ (sgt p z R).Z i (add ψ g) = (sgt p z R).Z i g := by
  have hr := N21_2.seed_r_pos hp
  filter_upwards [stay z R hp hq hC i ψ, pr_same hp hq hC ψ, hC] with g h1 h2 h3 hi hψ
  obtain ⟨k, hk⟩ := h1 hi hψ
  have hii := h3.self i hi
  have hsub : ∀ j, R.pr i (fam p z g) j → tsupport ψ ⊆ points (R.dom j (fam p z g)) := fun j hj => hψ.trans (h3.mono i j hi hj)
  have hpr := h2 i hi hψ
  have harea : ∀ j, R.pr i (fam p z g) j → area z R (fam p z (add ψ g)) j = area z R (fam p z g) j := fun j hj => by
    unfold area; rw [h2 j hj.1 (hsub j hj)]
  refine ⟨hk.ev i hii, ?_⟩
  show (_, _, _, _) = (_, _, _, _)
  refine Prod.ext (harea i hii) (Prod.ext ?_ (Prod.ext ?_ ?_))
  · show areaPath z (R.pr i (fam p z (add ψ g))) _ i = areaPath z (R.pr i (fam p z g)) _ i
    rw [hpr]; exact areaPath_congr (harea i hii) harea
  · funext j
    show keep R _ _ i j = keep R _ _ i j
    unfold keep
    rw [hpr]
    by_cases hj : R.pr i (fam p z g) j
    · rw [ite_eq_left hj, ite_eq_left hj, hk.su j _ hj, hk.dom j hj, index_add hr (h3.site j hj.1) (hsub j hj) hk.rep]
    · rw [ite_eq_right hj, ite_eq_right hj]
  · show outer _ (out (R.dom i _)) = outer _ (out (R.dom i _))
    rw [hk.dom i hii]; exact outer_add hr (h3.site i hi) hψ

end IGBlueprint.Lib.N46_2Fin
