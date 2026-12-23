import IGBlueprint.Lib.N79_1FshFit
import IGBlueprint.Lib.N79_1FogeoSmp
import IGBlueprint.Lib.N78_TipOnce
import IGBlueprint.Lib.N77_1FinCan

/-!
# `HullStep` of 79.1, part 4: the end

`hull_eq`: the image of the domain of the path at the time `s` is the outer domain of the stub and the second line up to the clock.
`hullStep`: the exact text of `N79_1FsvTxt`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N79_1Fsh

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1Fog IGBlueprint.Lib.N79_1Fob IGBlueprint.Lib.N79_1Fsv IGBlueprint.Lib.N29_7Fin
open IGBlueprint.Lib.N79_1RulOrd (exists_global)
open IGBlueprint.Lib.N79_1Fot (Fit cmp ncis rot_mem)

/-- **The image of the domain of the path.** -/
theorem hull_eq {e₁ e₂ : PlaneRay} {a : ℝ} {W : Angle} {R : ℝ≥0 → ℝ} (F : Fit e₁ e₂ a W R) {s : ℝ≥0} (hs : 0 < s) :
    cmp e₁ a W s '' disc = unboundedComp (e₁.trace 1 ∪ e₂.trace (R s)) := by
  have hE := F.ext_s s
  have hpole : pole ∈ cmp e₁ a W s '' disc := by
    refine ⟨pt 0, mem_image_of_mem pt (mem_ball_self one_pos), ?_⟩
    show e₁.inv 1 (pt (cis a * radialInv W s 0)) = pole
    rw [radialInv_zero (RadSew.contW F.cont s), mul_zero]
    exact (N24_5Ray.atTip_of_generated F.g1 1).1.2.1
  have hoff : cmp e₁ a W s '' disc ⊆ (pt '' (e₁.trace 1 ∪ e₂.trace (R s)))ᶜ := by
    intro x hx h
    rw [image_union] at h
    rcases h with h | h
    · exact connectedComponentIn_subset _ _ (F.sub1 s hx) h
    · exact connectedComponentIn_subset _ _ (F.sub2 hs le_rfl hx) h
  refine Subset.antisymm (hE.1.2.1.2.isPreconnected.subset_connectedComponentIn hpole hoff) ?_
  -- the image is closed in the outer domain
  have hcomp : IsCompact (closure disc) := isClosed_closure.isCompact
  have hcl : closure (cmp e₁ a W s '' disc) ⊆ cmp e₁ a W s '' closure disc :=
    closure_minimal (image_mono subset_closure) (hcomp.image_of_continuousOn hE.2).isClosed
  have hbd : ∀ x ∈ unboundedComp (e₁.trace 1 ∪ e₂.trace (R s)), x ∈ closure (cmp e₁ a W s '' disc) → x ∈ cmp e₁ a W s '' disc := by
    intro x hx hxc
    obtain ⟨y, hy, rfl⟩ := hcl hxc
    obtain ⟨z, hz, rfl⟩ : ∃ z ∈ closure D, pt z = y := by
      have h1 : closure disc ⊆ pt '' closure D := by
        refine closure_minimal (image_mono subset_closure) ?_
        exact (((isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset isClosed_closure (closure_ball (0 : ℂ) one_ne_zero).le).image OnePoint.continuous_coe).isClosed
      exact h1 hy
    by_cases hzD : z ∈ D
    · exact ⟨_, mem_image_of_mem pt hzD, rfl⟩
    exfalso
    refine connectedComponentIn_subset _ _ hx ?_
    rw [image_union]
    show e₁.inv 1 (pt (cis a * radialInv W s z)) ∈ _
    rcases N20_0.radialInv_boundary_mem_trace_or_circle F.cont (F.gen s) hz hzD with h2 | ⟨u, hu, h2⟩
    · refine Or.inl (F.circle ?_)
      have h3 := RadSew.radialInv_mem_closure F.cont (F.gen s).1 hz
      rw [N79_1Foe2.clD, mem_closedBall_zero_iff] at h3
      exact le_antisymm h3 (not_lt.1 fun h4 => h2 (mem_ball_zero_iff.2 h4))
    · rw [h2]
      rcases eq_or_ne u 0 with rfl | h0
      · exact Or.inl (F.circle F.zero)
      · have hu0 : 0 < u := pos_iff_ne_zero.2 h0
        rw [F.read hu0]
        exact Or.inr (mem_image_of_mem pt (mem_insert_of_mem _ ⟨_, F.Rm.monotoneOn hu0 hs hu.2, rfl⟩))
  refine isPreconnected_connectedComponentIn.subset_left_of_subset_union (v := (closure (cmp e₁ a W s '' disc))ᶜ) hE.1.2.1.1 isClosed_closure.isOpen_compl
    (disjoint_compl_right.mono_left subset_closure) (fun x hx => ?_) ⟨pole, mem_connectedComponentIn (hoff hpole), hpole⟩
  by_cases h : x ∈ closure (cmp e₁ a W s '' disc)
  · exact Or.inl (hbd x hx h)
  · exact Or.inr h

variable {p : PairParameters} {v : ℝ}

/-- One good sample. -/
theorem hull_of {k : Smp p} {n : ℤ} {Y : Smp p → Radial} (G : Good p k n) (hY : Carries p v k (Y k)) {t : ℝ≥0} (ht : 0 < t) : Hull p v Y k t := by
  obtain ⟨F, hF⟩ := exists_global G.mid.lb
  have hT : Clock p v k (Y k) (clk p v Y k) := Classical.epsilon_spec hY.line
  have hfit := fit G hF hY hT
  have hE := gen_disk G.fine1.gen 1
  have hb : BijOn (radialInv (Y k).W t) D (radialDomain (Y k).W t) := (hY.gen t).2.2.1
  have hsubD : radialDomain (Y k).W t ⊆ D := fun z hz => RadSew.radialDomain_subset_D hz
  have hval : ∀ y ∈ D, y ≠ 0 → (one p k).inv 1 (pt (cis (rot p v k) * y)) = pt (N79_1Fog.chart p v k y) := fun y hy h0 => by
    refine (SectorSeparation.pt_value_of_ne fun h => ?_).symm
    rw [← hE.2.1] at h
    have h1 := OnePoint.coe_injective (hE.1.1.2.2.1.injOn (mem_image_of_mem pt (rot_mem hy)) (mem_image_of_mem pt (mem_ball_self one_pos)) h)
    exact (mul_ne_zero (norm_ne_zero_iff.1 (by rw [ncis]; exact one_ne_zero)) h0) h1
  show N79_1Fog.chart p v k '' (radialDomain (Y k).W t \ {0}) = pt ⁻¹' unboundedComp ((one p k).trace 1 ∪ (two p k).trace (clk p v Y k t))
  rw [← hull_eq hfit ht]
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨z, hz, hzy⟩ := hb.surjOn hy.1
    refine ⟨pt z, mem_image_of_mem pt hz, ?_⟩
    show (one p k).inv 1 (pt (cis (rot p v k) * radialInv (Y k).W t z)) = _
    rw [hzy, hval y (hsubD hy.1) hy.2]
  · rintro ⟨_, ⟨z, hz, rfl⟩, hzx⟩
    have h1 : (one p k).inv 1 (pt (cis (rot p v k) * radialInv (Y k).W t z)) = pt x := hzx
    have h2 := hb.mapsTo hz
    have h0 : radialInv (Y k).W t z ≠ 0 := fun h0 => by
      rw [h0, mul_zero, hE.2.1] at h1
      exact OnePoint.coe_ne_infty _ h1.symm
    refine ⟨_, ⟨h2, h0⟩, ?_⟩
    rw [hval _ (hsubD h2) h0] at h1
    exact OnePoint.coe_injective h1

/-- The good samples have full measure. -/
theorem ae_good (hp : p.good) : ∀ᵐ k ∂wpField (ps p).r, ∃ n, Good p k n := by
  obtain ⟨n, -, h1⟩ := N79_1Fogeo.ae_mid hp
  have h2 := N77_1Fin.ae_version (ps_good hp) hp.1.2 0 (N78_TipOnce.ae_tip_once (ps p) (ps_good hp) hp.1.2 1)
  filter_upwards [h1, h2] with k a b
  have e : k.raise (0 * (ps p).σ) = k := by unfold ModField.raise; rw [zero_mul, N21_2.shift_zero, N21_2.reduce_rep (N21_2.seed_r_pos (ps_good hp))]
  rw [e] at b
  exact ⟨n k, a.1, a.2.1, a.2.2, b.2.2⟩

/-- **`HullStep`.** -/
theorem hullStep : HullStep := by
  intro p hp v Y _ hY
  filter_upwards [hY, ae_good hp] with k h1 h2 t ht
  obtain ⟨n, G⟩ := h2
  exact hull_of G h1 ht

end IGBlueprint.Lib.N79_1Fsh
