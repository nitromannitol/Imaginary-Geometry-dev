import IGBlueprint.Lib.N68_4FinCry
import IGBlueprint.Lib.N68_4FinRoo
import IGBlueprint.Lib.N49_2FinSml

/-!
# Node 68.4: the clock of a block, and short flows in the disc

`clock_of`: if the block of `A` in the domain `U` is the curve `B.map f`, then `A = f ∘ B ∘ Θ` on the time interval of the block, with a strictly increasing `Θ`.
`flow_short`: for a small driver the inverse map of the radial flow is close to the identity on the closed disc, and the removed part of the disc is near the driver.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N68_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N36_2Fin (NC same_clock Sparse Shape)

variable {A B : Curve} {f : SphereMap} {U : Region}

/-- The visits of the points of the half-plane which are visited once. -/
def one (A : Curve) : Set ℝ := {t | ∃ v ∈ H, A.times (pt v) = {t}}

theorem one_mem {t : ℝ} (h : t ∈ one A) : t ∈ unitInterval ∧ A.run t ∈ half ∧ ∀ x ∈ unitInterval, A.run x = A.run t → x = t := by
  obtain ⟨v, hv, e⟩ := h
  have h1 : t ∈ A.times (pt v) := by rw [e]; rfl
  refine ⟨h1.1, by rw [h1.2]; exact ⟨v, hv, rfl⟩, fun x hx hxt => ?_⟩
  have : x ∈ A.times (pt v) := ⟨hx, hxt.trans h1.2⟩
  rwa [e] at this

theorem one_between (hA : unitInterval ⊆ closure (one A)) {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ 1) : ∃ t ∈ one A, t ∈ Ioo x y := by
  obtain ⟨m, hm⟩ := exists_between hxy
  obtain ⟨t, h1, h2⟩ := mem_closure_iff.1 (hA ⟨hx.trans hm.1.le, hm.2.le.trans hy⟩) (Ioo x y) isOpen_Ioo hm
  exact ⟨t, h2, h1⟩

/-- **The clock of a block.** -/
theorem clock_of (hf : Extended f half U) (hU : U ⊆ half) (sA : unitInterval ⊆ closure (one A)) (hB : B.trace ⊆ closure half) (sB : unitInterval ⊆ closure (one B))
    (hb : A.singleBlock U) (h : A.inBlock U = B.map f) :
    0 ≤ A.firstIn U ∧ A.firstIn U < A.lastIn U ∧ A.lastIn U ≤ 1 ∧ ∃ Θ : ℝ → ℝ, Continuous Θ ∧ StrictMonoOn Θ (Icc (A.firstIn U) (A.lastIn U)) ∧
      (∀ t, Θ t ∈ unitInterval) ∧ Θ (A.firstIn U) = 0 ∧ Θ (A.lastIn U) = 1 ∧ ∀ t ∈ Icc (A.firstIn U) (A.lastIn U), A.run t = f (B.run (Θ t)) := by
  set s := A.firstIn U with hsd
  set l := A.lastIn U with hld
  have hne := hb.1
  have h0 : 0 ≤ s := le_csInf hne fun x hx => hx.1.1
  have h1 : l ≤ 1 := csSup_le hne fun x hx => hx.1.2
  have hpU : pole ∉ U := fun h => by obtain ⟨x, -, e⟩ := hU h; exact OnePoint.coe_ne_infty x e
  have nB : NC (f ∘ B.run) := fun a ha b hb' hab => by
    obtain ⟨t, ht, htI⟩ := one_between sB ha.1 hab hb'.2
    obtain ⟨t1, t2, t3⟩ := one_mem ht
    refine ⟨t, ⟨htI.1.le, htI.2.le⟩, fun e => ?_⟩
    have h2 : f (B.run a) ∈ U := by
      rw [show f (B.run a) = f (B.run t) from e.symm]; exact hf.1.2.2.1.mapsTo t2
    have h3 := N36_2Fin.bd_of hf hpU _ (run_cl hB ha) h2
    exact htI.1.ne (t3 a ha (hf.1.2.2.1.injOn h3 t2 e.symm))
  have cB : ContinuousOn (f ∘ B.run) unitInterval := hf.2.comp (N59_2Fin.continuous_run B).continuousOn fun t ht => run_cl hB ht
  have cA : ContinuousOn (fun x => A.run (s + (l - s) * x)) unitInterval := ((N59_2Fin.continuous_run A).comp (by fun_prop)).continuousOn
  have hsl : s < l := by
    have h2 : s ≤ l := by obtain ⟨x, hx⟩ := hne; exact (csInf_le ⟨0, fun y hy => hy.1.1⟩ hx).trans (le_csSup ⟨1, fun y hy => hy.1.2⟩ hx)
    refine lt_of_le_of_ne h2 fun e => ?_
    -- the image of `B` is not one point
    obtain ⟨φ, hφ⟩ := N62_7Fin.exists_clocked cB
    obtain ⟨ψ, hψ⟩ := N62_7Fin.exists_clocked cA
    have k : ∀ t ∈ unitInterval, (A.inBlock U).run t = A.run s := fun t ht => by
      obtain ⟨u, hu, rfl⟩ := hψ.surj ht
      rw [show A.inBlock U = Curve.ofFun fun x => A.run (s + (l - s) * x) from rfl, hψ.run u hu, ← e]; simp
    have k2 : ∀ t ∈ unitInterval, f (B.run t) = A.run s := fun t ht => by
      rw [show f (B.run t) = (f ∘ B.run) t from rfl, ← hφ.run t ht, ← k _ (hφ.maps ht), h]; rfl
    obtain ⟨t, ht, h3⟩ := nB 0 ⟨le_rfl, zero_le_one⟩ 1 ⟨zero_le_one, le_rfl⟩ zero_lt_one
    exact h3 ((k2 t ht).trans (k2 0 ⟨le_rfl, zero_le_one⟩).symm)
  have hp : 0 < l - s := sub_pos.2 hsl
  have nA : NC fun x => A.run (s + (l - s) * x) := fun a ha b hb' hab => by
    have r : ∀ {x : ℝ}, x ∈ unitInterval → s + (l - s) * x ∈ unitInterval := fun {x} hx => ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
    obtain ⟨t, ht, htI⟩ := one_between sA (r ha).1 (show s + (l - s) * a < s + (l - s) * b by nlinarith) (r hb').2
    obtain ⟨t1, t2, t3⟩ := one_mem ht
    have e1 : s + (l - s) * ((t - s) / (l - s)) = t := by field_simp; ring
    refine ⟨(t - s) / (l - s), ⟨(le_div_iff₀ hp).2 (by linarith [htI.1]), (div_le_iff₀ hp).2 (by linarith [htI.2])⟩, fun e => ?_⟩
    simp only [e1] at e
    exact htI.1.ne (t3 _ (r ha) e.symm)
  obtain ⟨e, he⟩ := same_clock cA cB nA nB h
  let x : ℝ → ℝ := fun t => (t - s) / (l - s)
  have xI : ∀ t ∈ Icc s l, x t ∈ unitInterval := fun t ht => ⟨div_nonneg (by linarith [ht.1]) hp.le, (div_le_one hp).2 (by linarith [ht.2])⟩
  have xv : ∀ t, s + (l - s) * x t = t := fun t => by simp only [x]; field_simp; ring
  have x0 : x s = 0 := by simp [x]
  have x1 : x l = 1 := by simp only [x]; exact div_self hp.ne'
  have pe : ∀ t (ht : x t ∈ unitInterval), projIcc 0 1 zero_le_one (x t) = ⟨x t, ht⟩ := fun t ht => projIcc_of_mem _ ht
  have o0 : (0 : ℝ) ∈ unitInterval := ⟨le_rfl, zero_le_one⟩
  have o1 : (1 : ℝ) ∈ unitInterval := ⟨zero_le_one, le_rfl⟩
  refine ⟨h0, hsl, h1, fun t => (e (projIcc 0 1 zero_le_one (x t)) : ℝ), ?_, ?_, fun t => (e _).2, ?_, ?_, fun t ht => ?_⟩
  · have h2 : Continuous x := by fun_prop
    exact continuous_subtype_val.comp (e.continuous.comp (continuous_projIcc.comp h2))
  · intro t ht t' ht' hlt
    simp only [pe t (xI t ht), pe t' (xI t' ht')]
    refine e.strictMono (Subtype.mk_lt_mk.2 ?_)
    exact div_lt_div_of_pos_right (by linarith) hp
  · simp only
    rw [show projIcc (0 : ℝ) 1 zero_le_one (x s) = (⊥ : unitInterval) from by rw [x0]; exact projIcc_left _, e.map_bot]; rfl
  · simp only
    rw [show projIcc (0 : ℝ) 1 zero_le_one (x l) = (⊤ : unitInterval) from by rw [x1]; exact projIcc_right _, e.map_top]; rfl
  · have h2 := he ⟨x t, xI t ht⟩
    simp only [xv] at h2
    rw [h2]; simp only [pe t (xI t ht)]; rfl

/-! ### Short flows -/

theorem closD' : closure D = closedBall (0 : ℂ) 1 := closure_ball _ one_ne_zero

/-- **A short flow** is close to the identity, and the hull is near the driver. -/
theorem flow_short {W : Angle} (hW : Continuous W) (hg : ∀ t, diskGenerated W t) {t : ℝ≥0} {κ : ℝ} (hκ : 0 < κ) (hκ4 : κ ≤ 1 / 100) (ht : (t : ℝ) ≤ κ ^ 2)
    (ho : ∀ r ∈ Icc (0 : ℝ) t, |W r.toNNReal - W 0| ≤ κ) : (∀ z ∈ closedBall (0 : ℂ) 1, ‖radialInv W t z - z‖ ≤ 20 * κ) ∧
      ∀ z ∈ ball (0 : ℂ) 1, z ∉ radialDomain W t → ‖z - cis (W 0)‖ ≤ 42 * κ := by
  have near : ∀ s ≤ t, ∀ z ∈ closedBall (0 : ℂ) 1, ‖radialInv W s z - z‖ ≤ 20 * κ := fun s hs => by
    have h1 := N29_1.radialInv_near_of_osc hW (c := s) hκ (by linarith) ((NNReal.coe_le_coe.2 hs).trans ht) fun r hr => ho r ⟨hr.1, hr.2.trans (NNReal.coe_le_coe.2 hs)⟩
    intro z hz
    rw [← closD'] at hz
    have hc : ContinuousOn (fun z => ‖radialInv W s z - z‖) (closure D) := ((hg s).1.sub continuousOn_id).norm
    exact (hc.mono subset_rfl).image_closure.trans (closure_minimal (by rintro _ ⟨y, hy, rfl⟩; exact h1 y hy) isClosed_Iic) ⟨z, hz, rfl⟩
  refine ⟨near t le_rfl, fun z hz hzd => ?_⟩
  by_contra hcon
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
  rw [(hg t).2.2.2.2.2] at hzd
  refine hzd ?_
  have hsub : segment ℝ 0 z ⊆ D \ radialTip W '' Icc 0 t := by
    intro x hx
    obtain ⟨a, ⟨a0, a1⟩, rfl⟩ := (segment_eq_image' ℝ (0:ℂ) z).subset hx
    have hx' : (0:ℂ) + a • (z - 0) = (a:ℂ) * z := by rw [zero_add, sub_zero, Complex.real_smul]
    show (0:ℂ) + a • (z - 0) ∈ _
    rw [hx']
    have hn : ‖(a:ℂ) * z‖ = a * ‖z‖ := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg a0]
    refine ⟨mem_ball_zero_iff.2 (by rw [hn]; nlinarith [norm_nonneg z]), ?_⟩
    rintro ⟨s, hs, e⟩
    have h4 : ‖radialTip W s - cis (W 0)‖ ≤ 21 * κ := by
      have h5 := near s hs.2 (cis (W s)) (mem_closedBall_zero_iff.2 (norm_cis _).le)
      have h8 : |W s - W 0| ≤ κ := by have := ho s ⟨s.2, NNReal.coe_le_coe.2 hs.2⟩; rwa [Real.toNNReal_coe] at this
      have h6 := (N20_1T.norm_cis_sub_le (W s) (W 0)).trans h8
      have h7 := norm_sub_le_norm_sub_add_norm_sub (radialTip W s) (cis (W s)) (cis (W 0))
      change ‖radialTip W s - cis (W s)‖ ≤ _ at h5
      linarith
    have e' : radialTip W s = (a:ℂ) * z := e
    rw [e'] at h4
    have h5 : 1 - 21 * κ ≤ a * ‖z‖ := by
      have := norm_sub_norm_le (cis (W 0)) ((a:ℂ) * z)
      rw [norm_sub_rev, norm_cis, hn] at this; linarith
    have h6 : ‖z - (a:ℂ) * z‖ ≤ 21 * κ := by
      rw [show z - (a:ℂ) * z = ((1 - a : ℝ) : ℂ) * z by push_cast; ring, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      nlinarith [norm_nonneg z]
    have h7 := norm_sub_le_norm_sub_add_norm_sub z ((a:ℂ) * z) (cis (W 0))
    linarith
  exact (convex_segment (0:ℂ) z).isPreconnected.subset_connectedComponentIn (left_mem_segment ℝ 0 z) hsub (right_mem_segment ℝ 0 z)

end IGBlueprint.Lib.N68_4Fin
