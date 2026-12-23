import IGBlueprint.Lib.N37_4FinBnkRadA
import IGBlueprint.Lib.N29_7FinSwal
import IGBlueprint.Lib.SectorSeparation
import IGBlueprint.Lib.N73_1FinGood

/-!
# Node 37.4: `FreeLater`, the tools

`tip_unique`: a new tip of a plane ray has one preimage under the exterior chart (from `tipOnce`). `free_join`: a path from the tip, a join and a
path to infinity give a path to infinity. `path_domain`: a path to infinity off the trace runs in the exterior.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal Real ComplexConjugate

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_1Fin (inward_allGen step_at tip_closure)
open IGBlueprint.Lib.N29_7Fin (ext_inv later_closure domain_anti)

variable {e : PlaneRay} {T s : ℝ}

/-- A point of the closed exterior which is off the trace is in the exterior. -/
theorem tip_domain {x : Sph} (h1 : x ∈ closure (e.domain T)) (h2 : x ∉ pt '' e.trace T) : x ∈ e.domain T := by
  have h0 : pole ∈ e.domain T := mem_connectedComponentIn (fun ⟨z, _, h⟩ => OnePoint.coe_ne_infty z h)
  have hp : IsPreconnected (e.domain T) := isPreconnected_connectedComponentIn
  have h3 : IsPreconnected (insert x (e.domain T)) := hp.subset_closure (subset_insert _ _) (insert_subset h1 subset_closure)
  exact h3.subset_connectedComponentIn (mem_insert_of_mem _ h0) (insert_subset h2 (connectedComponentIn_subset _ _)) (mem_insert _ _)

theorem inv_off (hg : e.generated) (T : ℝ) {z : ℂ} (hz : ‖z‖ = 1) : e.inv T (pt z) ∉ e.domain T := by
  have h1 := SectorSeparation.bdry_notMem (ext_inv hg T) z.arg
  have h2 : cis z.arg = z := N74_1Full.cis_arg hz
  rwa [cpt, h2] at h1

theorem inv_in (hg : e.generated) (T : ℝ) {z : ℂ} (hz : ‖z‖ < 1) : e.inv T (pt z) ∈ e.domain T :=
  N24_5Ray.mem_of_mem_D (N24_5Ray.atTip_of_generated hg T).1 (rad_mem_D.2 hz)

theorem inv_inj (hg : e.generated) (T : ℝ) {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) (h : e.inv T (pt z) = e.inv T (pt w)) : z = w :=
  OnePoint.coe_injective ((ext_inv hg T).1.2.2.1.injOn (mem_image_of_mem pt (rad_mem_D.2 hz)) (mem_image_of_mem pt (rad_mem_D.2 hw)) h)

/-- **A new tip has one preimage under the exterior chart.** -/
theorem tip_unique (hg : e.generated) (h0 : e.η T ≠ 0) (hn : ∀ u < T, e.η u ≠ e.η T) : ∃ ξ : ℂ, ‖ξ‖ = 1 ∧
    e.inv T (pt ξ) = pt (e.η T) ∧ ∀ z : ℂ, ‖z‖ ≤ 1 → e.inv T (pt z) = pt (e.η T) → z = ξ := by
  set c : ℝ := T - 1 with hc
  have hT : c + ((1 : ℝ≥0) : ℝ) = T := by simp [hc]
  have hA := inward_allGen hg c
  obtain ⟨-, a2, a3⟩ := step_at hg c 1
  rw [hT] at a2 a3
  have hoff : pt (e.η T) ∉ pt '' e.trace c := by
    rintro ⟨z, hz, hz'⟩
    have hz' : z = e.η T := OnePoint.coe_injective hz'
    rcases hz with rfl | ⟨u, hu, rfl⟩
    · exact h0 hz'.symm
    · exact hn u (lt_of_le_of_lt hu (by rw [hc]; linarith)) hz'
  have hin : pt (e.η T) ∈ e.domain c := tip_domain (later_closure hg (by rw [hc]; linarith)) hoff
  have key : ∀ q : ℂ, q ∈ closure D → e.inv c (pt q) = pt (e.η T) → ‖q‖ < 1 := fun q hq h => by
    refine lt_of_le_of_ne (rad_mem_cl.1 hq) fun h1 => ?_
    exact inv_off hg c h1 (h ▸ hin)
  have ht : ‖radialTip (e.inward c).W 1‖ < 1 := key _ (tip_closure hg c 1) a2
  have hnew : ∀ t < (1 : ℝ≥0), radialTip (e.inward c).W t ≠ radialTip (e.inward c).W 1 := fun t ht h => by
    have h1 := N73_1Fin.chart_tip hg c t
    rw [show (e.inward c).tip t = radialTip (e.inward c).W 1 from h] at h1
    have h2 : pt (e.η (c + t)) = pt (e.η T) := h1.symm.trans a2
    have ht' : (t : ℝ) < 1 := ht
    exact hn _ (by rw [hc]; linarith) (OnePoint.coe_injective h2)
  have huniq : ∀ z : ℂ, ‖z‖ ≤ 1 → e.inv T (pt z) = pt (e.η T) → z = cis ((e.inward c).W 1) := fun z hz h => by
    have hz1 : ‖z‖ = 1 := by
      refine le_antisymm hz (not_lt.1 fun h1 => ?_)
      have h2 := inv_in hg T h1
      rw [h] at h2
      exact connectedComponentIn_subset _ _ h2 (mem_image_of_mem pt (Or.inr ⟨T, self_mem_Iic, rfl⟩))
    have hzc : z ∈ closure D := rad_mem_cl.2 hz
    have hq : radialInv (e.inward c).W 1 z ∈ closure D := RadSew.radialInv_mem_closure hA.cont (hA.gen0 1).1 hzc
    have h3 : e.inv c (pt (radialInv (e.inward c).W 1 z)) = pt (e.η T) := (a3 z hzc).symm.trans h
    exact tipOnce _ hA 1 (rad_mem_D.2 ht) hnew z (by simpa [circle] using hz1) (inv_inj hg c (key _ hq h3) ht (h3.trans a2.symm))
  have hw : e.inv T (pt (cis (e.w T))) = pt (e.η T) := (N24_5Ray.atTip_of_generated hg T).2
  exact ⟨_, rad_norm_cis _, by rw [← huniq _ (rad_norm_cis _).le hw]; exact hw, huniq⟩

/-- **A path to infinity from three pieces.** -/
theorem free_join {G : Set ℂ} {φ γ : ℝ → ℂ} {y : ℝ} (hφ : ContinuousOn φ (Icc 0 1)) (hφG : ∀ x ∈ Ioc (0 : ℝ) 1, φ x ∈ G)
    (hj : JoinedIn G (φ 1) (γ y)) (hγ : Continuous γ) (hγG : ∀ x ≥ y, γ x ∈ G) (ht : Tendsto γ atTop (Bornology.cobounded ℂ)) :
    ∃ Γ : ℝ → ℂ, Continuous Γ ∧ Γ 0 = φ 0 ∧ Tendsto Γ atTop (Bornology.cobounded ℂ) ∧ ∀ x > 0, Γ x ∈ G := by
  obtain ⟨p, hp⟩ := hj
  have h01 : (0 : ℝ) ≤ 1 := zero_le_one
  let a : ℝ → ℂ := IccExtend h01 ((Icc (0 : ℝ) 1).domRestrict φ)
  have ha : Continuous a := (continuousOn_iff_continuous_domRestrict.1 hφ).Icc_extend'
  have hae : ∀ x ∈ Icc (0 : ℝ) 1, a x = φ x := fun x hx => IccExtend_of_mem h01 _ hx
  let b : ℝ → ℂ := fun x => if x ≤ 2 then p.extend (x - 1) else γ (y + (x - 2))
  have hb : Continuous b := by
    refine Continuous.if_le (p.continuous_extend.comp (continuous_id.sub continuous_const))
      (hγ.comp (continuous_const.add (continuous_id.sub continuous_const))) continuous_id continuous_const fun x hx => ?_
    subst hx
    show p.extend (2 - 1) = γ (y + (2 - 2))
    norm_num
  refine ⟨fun x => if x ≤ 1 then a x else b x, Continuous.if_le ha hb continuous_id continuous_const fun x hx => ?_, ?_, ?_, fun x hx => ?_⟩
  · subst hx
    show a 1 = if (1 : ℝ) ≤ 2 then p.extend (1 - 1) else _
    rw [ite_eq_left (by norm_num), hae 1 ⟨zero_le_one, le_rfl⟩]
    norm_num
  · show (if (0 : ℝ) ≤ 1 then a 0 else b 0) = φ 0
    rw [ite_eq_left zero_le_one, hae 0 ⟨le_rfl, zero_le_one⟩]
  · have h1 : Tendsto (fun x : ℝ => γ (y + (x - 2))) atTop (Bornology.cobounded ℂ) :=
      ht.comp (tendsto_atTop_add_const_left _ _ (tendsto_atTop_add_const_right _ _ tendsto_id))
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 2] with x hx
    show _ = if x ≤ 1 then a x else if x ≤ 2 then p.extend (x - 1) else γ (y + (x - 2))
    rw [ite_eq_right (by linarith), ite_eq_right (by linarith)]
  · show (if x ≤ 1 then a x else if x ≤ 2 then p.extend (x - 1) else γ (y + (x - 2))) ∈ G
    split_ifs with h1 h2
    · rw [hae x ⟨hx.le, h1⟩]; exact hφG x ⟨hx, h1⟩
    · have : x - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      rw [p.extend_apply this]; exact hp _
    · exact hγG _ (by linarith)

/-- **A path to infinity off the trace runs in the exterior.** -/
theorem path_domain {γ : ℝ → ℂ} (hγ : Continuous γ) (ht : Tendsto γ atTop (Bornology.cobounded ℂ)) (h : ∀ x > 0, γ x ∉ e.trace T) :
    ∀ x > 0, pt (γ x) ∈ e.domain T := by
  have hp : IsPreconnected ((fun x => pt (γ x)) '' Ioi 0) :=
    isPreconnected_Ioi.image _ (OnePoint.continuous_coe.comp hγ).continuousOn
  have hcl : pole ∈ closure ((fun x => pt (γ x)) '' Ioi 0) := by
    refine mem_closure_of_tendsto (N24_5Ray.tendsto_pt_cobounded.comp ht) ?_
    filter_upwards [eventually_gt_atTop 0] with x hx using ⟨x, hx, rfl⟩
  have h3 : IsPreconnected (insert pole ((fun x => pt (γ x)) '' Ioi 0)) :=
    hp.subset_closure (subset_insert _ _) (insert_subset hcl subset_closure)
  have h4 : insert pole ((fun x => pt (γ x)) '' Ioi 0) ⊆ e.domain T := by
    refine h3.subset_connectedComponentIn (mem_insert _ _) (insert_subset (fun ⟨z, _, hz⟩ => OnePoint.coe_ne_infty z hz) ?_)
    rintro _ ⟨x, hx, rfl⟩ ⟨z, hz, he⟩
    exact h x hx ((OnePoint.coe_injective he : z = γ x) ▸ hz)
  exact fun x hx => h4 (mem_insert_of_mem _ ⟨x, hx, rfl⟩)

end IGBlueprint.Lib.N37_4Fin
