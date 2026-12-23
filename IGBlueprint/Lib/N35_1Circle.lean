import IGBlueprint.Lib.N35_1Defs
import IGBlueprint.Lib.N26_3_ReadIndex
import IGBlueprint.Lib.N26_3_RingCapacity
import IGBlueprint.Lib.N27_1Lands

/-! Node 35.1, piece circle351: a branch which approaches the deleted circle has the same index in
the two samples, because its capacity diverges and then its geometry determines its index. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N35_1

open IGBlueprint IGBlueprint.Lib

variable {a : ℂ} {R : ℝ}

theorem points_ext351 (a : ℂ) (R : ℝ) : points (ext351 a R) = {v : ℂ | R < ‖v-a‖} :=
  IsOpen.interior_eq (isOpen_lt continuous_const (continuous_norm.comp (continuous_sub_right a)))

theorem ext351_ne_top (hR : 0 < R) : ext351 a R ≠ ⊤ := by
  intro h
  have ha : a ∈ points (ext351 a R) := by
    rw [h]
    exact mem_univ a
  rw [points_ext351] at ha
  simp only [mem_setOf_eq, sub_self, norm_zero] at ha
  exact absurd ha (not_lt.2 hR.le)

/-- Connected sets from a fixed point which come arbitrarily close to the deleted circle have
divergent capacity. -/
theorem capacity_near351 (hR : 0 < R) {K : ℕ → Set ℂ} {z : ℂ}
    (hK : ∀ n, IsCompact (K n) ∧ K n ⊆ points (ext351 a R) ∧ IsPreconnected (K n) ∧ z ∈ K n)
    (hm : Monotone K) (hnear : ∀ δ : ℝ, 0 < δ → ∃ n, ∃ v ∈ K n, ‖v-a‖ < R + δ) :
    Tendsto (fun n => capacity (ext351 a R) (K n)) atTop atTop := by
  choose n v hv hvn using fun k : ℕ => hnear (1 / ((k : ℝ) + 1)) (by positivity)
  have hvU : ∀ k, R < ‖v k - a‖ := fun k => by
    have := (hK (n k)).2.1 (hv k)
    rwa [points_ext351] at this
  have hbd : ∀ k, v k ∈ Metric.closedBall a (R+1) := fun k => by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have h1 : 1 / ((k : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      linarith
    linarith [hvn k]
  obtain ⟨p, -, φ, hφ, hlim⟩ := (isCompact_closedBall a (R+1)).tendsto_subseq hbd
  have hnorm : Tendsto (fun k => ‖v (φ k) - a‖) atTop (𝓝 ‖p - a‖) :=
    (hlim.sub_const a).norm
  have hp : ‖p - a‖ = R := by
    refine le_antisymm ?_ (ge_of_tendsto' hnorm fun k => (hvU (φ k)).le)
    have h0 : Tendsto (fun k => R + 1 / ((φ k : ℝ) + 1)) atTop (𝓝 (R + 0)) :=
      tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
    rw [add_zero] at h0
    exact le_of_tendsto_of_tendsto' hnorm h0 fun k => (hvn (φ k)).le
  have hzU : R < ‖z - a‖ := by
    have := (hK 0).2.1 (hK 0).2.2.2
    rwa [points_ext351] at this
  have hzp : 0 < ‖z - p‖ := by
    refine norm_pos_iff.2 (sub_ne_zero.2 fun h => ?_)
    rw [h, hp] at hzU
    exact lt_irrefl _ hzU
  set d := min ‖z - p‖ R with hd
  have hd0 : 0 < d := lt_min hzp hR
  refine tendsto_atTop.2 fun M => ?_
  have hE1 : 1 < Real.exp (max M 0 * (2 * Real.pi)^2 + 1) :=
    Real.one_lt_exp_iff.2 (by positivity)
  set E := Real.exp (max M 0 * (2 * Real.pi)^2 + 1) with hE
  have hE0 : 0 < E := zero_lt_one.trans hE1
  have hlog : M ≤ Real.log E / (2 * Real.pi)^2 := by
    rw [hE, Real.log_exp, le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_right (le_max_left M 0) (sq_nonneg (2 * Real.pi))
    linarith
  have hε : 0 < d / E := div_pos hd0 hE0
  have hεd : d / E < d := div_lt_self hd0 hE1
  obtain ⟨k, hk⟩ : ∃ k, dist (v (φ k)) p < d / E := (Metric.tendsto_nhds.1 hlim _ hε).exists
  filter_upwards [eventually_ge_atTop (n (φ k))] with j hj
  have hvj : v (φ k) ∈ K j := hm hj (hv _)
  have h0 : ∀ r ∈ Ioo (d / E) d, ∃ w ∈ Metric.sphere p r, w ∉ points (ext351 a R) := by
    intro r hr
    have hr0 : 0 < r := hε.trans hr.1
    have hrR : r < R := hr.2.trans_le (min_le_right _ _)
    have ht0 : 0 ≤ r / R := (div_pos hr0 hR).le
    have ht1 : 0 ≤ 1 - r / R := sub_nonneg.2 ((div_le_one hR).2 hrR.le)
    refine ⟨p + ((r / R : ℝ) : ℂ) * (a - p), ?_, ?_⟩
    · rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_mul,
        Complex.norm_of_nonneg ht0, norm_sub_rev, hp, div_mul_cancel₀ r hR.ne']
    · rw [points_ext351, mem_setOf_eq, not_lt]
      have e : p + ((r / R : ℝ) : ℂ) * (a - p) - a = ((1 - r / R : ℝ) : ℂ) * (p - a) := by
        push_cast
        ring
      rw [e, norm_mul, Complex.norm_of_nonneg ht1, hp, sub_mul, one_mul,
        div_mul_cancel₀ r hR.ne']
      linarith
  have h1 : ∀ r ∈ Ioo (d / E) d, ∃ w ∈ Metric.sphere p r, w ∈ K j := by
    intro r hr
    have h2 : dist (v (φ k)) p ≤ r := (hk.trans hr.1).le
    have h3 : r ≤ dist z p := by
      rw [dist_eq_norm]
      exact (hr.2.trans_le (min_le_left _ _)).le
    obtain ⟨y, hy, hyr⟩ := (hK j).2.2.1.intermediate_value₂ hvj (hK j).2.2.2
      (f := fun y => dist y p) (g := fun _ => r)
      (continuous_id.dist continuous_const).continuousOn continuousOn_const h2 h3
    exact ⟨y, hyr, hy⟩
  have h := N26_3.ring_capacity (hK j).1 (hK j).2.1 hε hεd h0 h1
  have e : d / (d / E) = E := by
    field_simp
  rw [e] at h
  exact hlog.trans h

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {b : Background} {k θ : ℝ} {z : ℂ}

/-- The rays of a sample in a proper domain are consistent. -/
theorem consistent351 {h : Ω → Fld b.U} {γ : Ω → Ray}
    (hk : flowing k) (hf : b.fits (.flow k 0 0)) (hu : b.U ≠ ⊤)
    (hs : RaySample b (.flow k 0 0) P z θ h γ) :
    ∀ᵐ x ∂P, Ray.consistent (exhauster (around b.U z)) (γ x) := by
  obtain ⟨-, -, hJ, -⟩ := N26_3.proper_sample hk hf hu hs
  have h1 := hJ.2.1
  have hs2 := hs.2.2
  dsimp only at hs2
  rw [if_neg hu] at hs2
  rw [← hs2.2] at h1
  filter_upwards [ae_of_ae_map hs2.1 h1] with x hx using hx

/-- One reader of the indices from the geometry, on the event of divergent capacity, for all
samples of the same ray. -/
theorem reader351 {h h' : Ω → Fld b.U} {γ γ' : Ω → Ray}
    (hk : flowing k) (hf : b.fits (.flow k 0 0)) (hu : b.U ≠ ⊤)
    (hs : RaySample b (.flow k 0 0) P z θ h γ)
    (hs' : RaySample b (.flow k 0 0) P z θ h' γ') :
    ∃ g : OpenPath → ℕ → ℤ,
      (∀ᵐ x ∂P, divergent b.U (Ray.geometry b.U z (γ x)) →
        Ray.indices (around b.U z) (γ x) = g (Ray.geometry b.U z (γ x))) ∧
      (∀ᵐ x ∂P, divergent b.U (Ray.geometry b.U z (γ' x)) →
        Ray.indices (around b.U z) (γ' x) = g (Ray.geometry b.U z (γ' x))) := by
  set V := around b.U z with hVdef
  obtain ⟨hV, hE, hJ, -⟩ := N26_3.proper_sample hk hf hu hs
  have hp : (Seed.flow k 0 0).good := N26_1.flow_seed_good hk
  have hUniq : N26_1.ExitUniquePremise (Seed.flow k 0 0) (around b.U z)
      (fun w => b.m (w + z) + θ * (Seed.flow k 0 0).σ) :=
    fun W hW => ((n22_1 _ _ _ hp hV).1 W hW).1
  have hr := N26_1.recovers_indices_of_exitUnique hk hV hUniq hE hJ
  obtain ⟨-, g, -, he⟩ := hr
  have hJe := ae_imp_of_ae_restrict he
  have key : ∀ (h'' : Ω → Fld b.U) (γ'' : Ω → Ray),
      RaySample b (.flow k 0 0) P z θ h'' γ'' →
      ∀ᵐ x ∂P, divergent b.U (Ray.geometry b.U z (γ'' x)) →
        Ray.indices V (γ'' x) = g (N26_3.shiftCode (-z) (Ray.geometry b.U z (γ'' x))) := by
    intro h'' γ'' hs''
    obtain ⟨-, -, -, hgood⟩ := N26_3.proper_sample hk hf hu hs''
    have hs2 := hs''.2.2
    dsimp only at hs2
    rw [if_neg hu] at hs2
    have hJ2 := hJe
    rw [← hs2.2] at hJ2
    filter_upwards [ae_of_ae_map hs2.1 hJ2, hgood] with x hx hg hd
    have hdV : divergent V (Ray.code V (γ'' x)) := by
      have e : (fun n => capacity b.U (Ray.geometry b.U z (γ'' x) n).finiteTrace) =
          fun n => capacity V (Ray.code V (γ'' x) n).finiteTrace := by
        funext n
        have h1 : (Ray.geometry b.U z (γ'' x) n).finiteTrace =
            (fun w => w + z) '' (γ'' x n).trace (Ray.endTime V (γ'' x) n) :=
          (N26_3.move_trace (hg n).2 z).1
        have h2 : (Ray.code V (γ'' x) n).finiteTrace = (γ'' x n).trace (Ray.endTime V (γ'' x) n) :=
          N26_1.prefixTo_finiteTrace_eq (hg n).2
        rw [h1, h2]
        exact N26_3.move_capacity hu z _
      unfold divergent at hd ⊢
      rwa [e] at hd
    show Ray.indices V (γ'' x) =
      g (N26_3.shiftCode (-z) (N26_3.shiftCode z (Ray.code V (γ'' x))))
    rw [(N26_3.shift_code z).2]
    exact (hx hdV).symm
  exact ⟨fun Y => g (N26_3.shiftCode (-z) Y), key h γ hs, key h' γ' hs'⟩

/-- The compact exits of one branch are increasing connected sets from its seed. -/
theorem exits351 (hR : 0 < R) {z : ℂ} {γ : Ray}
    (hE : Exhausts (around (ext351 a R) z) (exhauster (around (ext351 a R) z)))
    (hc : Ray.consistent (exhauster (around (ext351 a R) z)) γ)
    (hg : ∀ n, (γ n).stoppedAt (exhauster (around (ext351 a R) z) n) ∧
      (γ n).geometricTo (Ray.endTime (around (ext351 a R) z) γ n)) :
    (∀ n, IsCompact (Ray.geometry (ext351 a R) z γ n).finiteTrace ∧
      (Ray.geometry (ext351 a R) z γ n).finiteTrace ⊆ points (ext351 a R) ∧
      IsPreconnected (Ray.geometry (ext351 a R) z γ n).finiteTrace ∧
      z ∈ (Ray.geometry (ext351 a R) z γ n).finiteTrace) ∧
    Monotone fun n => (Ray.geometry (ext351 a R) z γ n).finiteTrace := by
  set V := around (ext351 a R) z with hV
  have e : ∀ n, (Ray.geometry (ext351 a R) z γ n).finiteTrace =
      (fun w => w + z) '' (γ n).trace (Ray.endTime V γ n) :=
    fun n => (N26_3.move_trace (hg n).2 z).1
  have hsub : ∀ n, (γ n).trace (Ray.endTime V γ n) ⊆ points V := by
    intro n
    have hgeo := (hg n).2
    have hst := (hg n).1
    refine subset_trans ?_ (hE.1 n).1.2.2.2
    rintro w (rfl | ⟨u, hu, rfl⟩)
    · exact subset_closure (hE.1 n).1.1
    · rcases (Set.mem_Iic.1 hu).lt_or_eq with hlt | rfl
      · exact subset_closure (hst.2.1 u hlt)
      · have hlim : Tendsto (γ n).η (𝓝[<] (Ray.endTime V γ n))
            (𝓝 ((γ n).η (Ray.endTime V γ n))) :=
          (hgeo.2.2.1 _ (Set.mem_Iic.2 le_rfl)).mono_left (nhdsWithin_mono _ Iio_subset_Iic_self)
        exact mem_closure_of_tendsto hlim
          (eventually_nhdsWithin_of_forall fun u hu => hst.2.1 u hu)
  refine ⟨fun n => ?_, ?_⟩
  · rw [e n]
    have hm := N26_3.move_trace (hg n).2 z
    have hadd : Continuous fun w : ℂ => w + z := continuous_add_const z
    refine ⟨hm.2.1.image hadd, ?_, hm.2.2.image _ hadd.continuousOn,
      0, mem_insert _ _, zero_add z⟩
    rintro _ ⟨u, hu, rfl⟩
    have h1 := hsub n hu
    rw [hV] at h1
    unfold around at h1
    rw [if_neg (ext351_ne_top hR)] at h1
    exact interior_subset (s := {w : ℂ | w + z ∈ points (ext351 a R)}) h1
  · obtain ⟨hmono, hstep⟩ := N27_1.mono_step_of_consistent hE hc
    refine monotone_nat_of_le_succ fun n => ?_
    show (Ray.geometry (ext351 a R) z γ n).finiteTrace ⊆
      (Ray.geometry (ext351 a R) z γ (n+1)).finiteTrace
    rw [e n, e (n+1)]
    refine image_mono ?_
    have himg : (γ n).η '' Iic (Ray.endTime V γ n) = (γ (n+1)).η '' Iic (Ray.endTime V γ n) :=
      image_congr fun u hu => (hstep n u hu).symm
    unfold PlaneRay.trace
    rw [himg]
    exact insert_subset_insert (image_mono (Iic_subset_Iic.2 (hmono n.le_succ)))

variable {m θ' : ℝ} {zs w : ℕ → ℂ} {A B : View351 a R Ω}

theorem circle351 (d : Pair351 P m θ' zs w A B) :
    ∀ᵐ x ∂P, ∀ i, ¬ Outer351 a R (A.sample.additional w x) i →
      (A.sample.bankIndex w x - B.sample.bankIndex w x) i = 0 := by
  have hsA := d.l.1.2.2.2
  have hsB := d.r.1.2.2.2
  have hu : ext351 a R ≠ ⊤ := ext351_ne_top d.radius
  have hi : ∀ i, ∀ᵐ x ∂P, A.sample.additional w x = B.sample.additional w x →
      ¬ Outer351 a R (A.sample.additional w x) i →
      (A.sample.bankIndex w x - B.sample.bankIndex w x) i = 0 := by
    intro i
    obtain ⟨g, hgA, hgB⟩ := reader351 hsA.1 hsA.2.1 hu (hsA.2.2.2.2 i) (hsB.2.2.2.2 i)
    obtain ⟨-, hE, -, hgood⟩ := N26_3.proper_sample hsA.1 hsA.2.1 hu (hsA.2.2.2.2 i)
    filter_upwards [hgA, hgB, hgood, consistent351 hsA.1 hsA.2.1 hu (hsA.2.2.2.2 i)]
      with x hA hB hg hc heq hout
    have heqi : Ray.geometry (ext351 a R) (w i) (A.sample.extra x i) =
        Ray.geometry (ext351 a R) (w i) (B.sample.extra x i) := congrFun heq i
    have hex := exits351 d.radius hE hc hg
    have hdiv : divergent (ext351 a R)
        (Ray.geometry (ext351 a R) (w i) (A.sample.extra x i)) := by
      refine capacity_near351 d.radius hex.1 hex.2 fun δ hδ => ?_
      by_contra hcon
      push Not at hcon
      exact hout ⟨δ, hδ, fun n v hv => hcon n v hv⟩
    have h1 := congrFun (hA hdiv) 0
    have h2 := congrFun (hB (heqi ▸ hdiv)) 0
    have h3 : g (Ray.geometry (ext351 a R) (w i) (A.sample.extra x i)) 0 =
        g (Ray.geometry (ext351 a R) (w i) (B.sample.extra x i)) 0 := by rw [heqi]
    rw [Pi.sub_apply, sub_eq_zero]
    exact h1.trans (h3.trans h2.symm)
  filter_upwards [ae_all_iff.2 hi, d.extra] with x hx heq i using hx i heq

end IGBlueprint.Lib.N35_1
