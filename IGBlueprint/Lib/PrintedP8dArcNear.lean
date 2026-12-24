import IGBlueprint.Lib.PrintedP5S6aDefs
import IGBlueprint.Lib.PrintedP5S6aArc
import IGBlueprint.Lib.PrintedP5S6aTrace
import IGBlueprint.Lib.N29_7WallsSingle
import IGBlueprint.Lib.N29_7FinSwal
import IGBlueprint.Lib.CurveRepMeasurable
import IGBlueprint.Lib.N11_4PathJan
import IGBlueprint.Lib.N11_4GeoArcs
import IGBlueprint.Lib.N17_2Chart

/-!
A simple piece of a ray and a second ray which draws the same arc.

Near a point which the ray visits only once, both sides of the arc are in the exterior domain of a
slightly later time. A ray whose history is the arc draws it at increasing times. So the two rays can
be compared by the statement about two rays through a common arc.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped NNReal Real Classical

namespace IGBlueprint.PrintedIV.P8d
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_7

/-- Two rays through a common arc: near an interior point their means differ by a whole number of
periods, on the whole neighbourhood of that point. -/
def CommonArc : Prop :=
  ∀ (k : ℝ), 0 < k → k < 4 →
    ∀ (arc : ℝ → ℂ), ContinuousOn arc (Icc 0 1) → InjOn arc (Icc 0 1) →
    ∀ τ₀ ∈ Ioo (0 : ℝ) 1, ∀ ρ : ℝ, 0 < ρ →
      arc 0 ∉ closedBall (arc τ₀) ρ → arc 1 ∉ closedBall (arc τ₀) ρ →
    ∀ (e₁ e₂ : PlaneRay) (T₁ T₂ : ℝ) (q₁ q₂ : ℂ),
      ArcRay e₁ T₁ q₁ arc (arc τ₀) ρ → ArcRay e₂ T₂ q₂ arc (arc τ₀) ρ →
      ∃ n : ℤ, ∃ δ ∈ Ioc 0 ρ, ∀ y ∈ arc '' Icc 0 1 ∩ ball (arc τ₀) δ,
        Tendsto (fun z => e₁.mean (Seed.flow k 0 0) T₁ (z - q₁) -
            e₂.mean (Seed.flow k 0 0) T₂ (z - q₂))
          (𝓝[ball (arc τ₀) δ \ arc '' Icc 0 1] y) (𝓝 (n * period k))

/-- A simple finite arc of a lifted line is, after translation to the origin, the history of a
canonical ray with banks. -/
def ArcCanon : Prop :=
  ∀ (a : OffRay) (s r : ℝ), s < r → ContinuousOn a.pos (Icc s r) → InjOn a.pos (Icc s r) →
    ∃ (E : PlaneRay) (T : ℝ),
      E.canonicalTo T ∧ (∀ k : ℝ, 0 < k → E.hasBanks (Seed.flow k 0 0) T) ∧
        E.prefixTo T = (a.piece s r).map (translate (-a.pos s))

/-! ## Equal curves, one of them simple -/

section Reparam
open IGBlueprint.Lib.CurveBorel IGBlueprint.Lib.CurveRepMeasurable
attribute [local instance] sphMetric

theorem exists_monotone_of_ofFun_eq {F G : ℝ → Sph} (hF : ContinuousOn F (Icc 0 1))
    (hG : ContinuousOn G (Icc 0 1)) (hGi : InjOn G (Icc 0 1)) (h : Curve.ofFun F = Curve.ofFun G) :
    ∃ φ : unitInterval → unitInterval, Continuous φ ∧ Monotone φ ∧ φ 0 = 0 ∧ φ 1 = 1 ∧
      ∀ u : unitInterval, F u = G (φ u) := by
  set p : RawCurve := ⟨fun u : unitInterval => F u, hF.restrict⟩ with hp
  set q : RawCurve := ⟨fun u : unitInterval => G u, hG.restrict⟩ with hq
  have h1 : Curve.ofFun F = Curve.ofRaw p := N17_2Chart.ofFun_eq fun _ => rfl
  have h2 : Curve.ofFun G = Curve.ofRaw q := N17_2Chart.ofFun_eq fun _ => rfl
  rw [h1, h2] at h
  have h0 : matchCost p q = 0 := matchCost_eq_zero_of_ofRaw_eq h
  have hex : ∀ k : ℕ, ∃ e : unitInterval ≃o unitInterval, mc p q e < 1 / ((k : ℝ) + 1) :=
    fun k => exists_mc_lt (by rw [h0]; positivity)
  choose e he using hex
  have hqi : Function.Injective q := fun x y hxy => Subtype.ext (hGi x.2 y.2 hxy)
  have hlim : ∀ u, Tendsto (fun k => q (e k u)) atTop (𝓝 (p u)) := by
    intro u
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) (fun k => ?_)
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [dist_comm]
    have h2 : dist (p u) (q (e k u)) ≤ sdist (p u) (q (e k u)) := by
      rw [sph_dist, CurveBorel.sdist_eq]
      have h0 : 0 ≤ Real.arcsin (sarg (p u) (q (e k u))) := Real.arcsin_nonneg.2 (sarg_nonneg _ _)
      have h1 := Real.sin_le h0
      rw [Real.sin_arcsin (by linarith [sarg_nonneg (p u) (q (e k u))]) (sarg_le_one _ _)] at h1
      linarith
    exact h2.trans ((le_mc p q (e k) u).trans (he k).le)
  have hsub : ∀ (u : unitInterval) (ns : ℕ → ℕ), Tendsto ns atTop atTop →
      ∃ a, ∃ ms : ℕ → ℕ, q a = p u ∧ Tendsto (fun k => e (ns (ms k)) u) atTop (𝓝 a) := by
    intro u ns hns
    obtain ⟨a, -, ms, hms, ha⟩ := isCompact_univ.tendsto_subseq (x := fun k => e (ns k) u)
      (fun _ => mem_univ _)
    refine ⟨a, ms, ?_, ha⟩
    exact tendsto_nhds_unique ((q.continuous.tendsto a).comp ha)
      ((hlim u).comp (hns.comp hms.tendsto_atTop))
  have hval : ∀ u, ∃ a, q a = p u := fun u => by
    obtain ⟨a, -, ha, -⟩ := hsub u id tendsto_id
    exact ⟨a, ha⟩
  choose φ hφ using hval
  have hconv : ∀ u, Tendsto (fun k => e k u) atTop (𝓝 (φ u)) := by
    intro u
    refine tendsto_of_subseq_tendsto fun ns hns => ?_
    obtain ⟨a, ms, ha, hat⟩ := hsub u ns hns
    have : a = φ u := hqi (ha.trans (hφ u).symm)
    exact ⟨ms, this ▸ hat⟩
  refine ⟨φ, ?_, ?_, ?_, ?_, fun u => (hφ u).symm⟩
  · have hemb := (q.continuous.isClosedEmbedding hqi).isInducing
    rw [hemb.continuous_iff]
    have : (q ∘ φ) = p := funext hφ
    rw [this]
    exact p.continuous
  · intro x y hxy
    exact le_of_tendsto_of_tendsto' (hconv x) (hconv y) fun k => (e k).monotone hxy
  · refine tendsto_nhds_unique (hconv 0) (tendsto_const_nhds.congr fun k => ?_)
    exact ((e k).map_bot).symm
  · refine tendsto_nhds_unique (hconv 1) (tendsto_const_nhds.congr fun k => ?_)
    exact ((e k).map_top).symm

end Reparam

/-! ## The second ray draws the arc at increasing times -/

/-- A canonical ray whose history is the arc `A` on `[s, r]`, translated to the origin. -/
theorem exists_times {A : ℝ → ℂ} {s r : ℝ} (hsr : s < r) (hc : ContinuousOn A (Icc s r))
    (hi : InjOn A (Icc s r)) {E : PlaneRay} {T : ℝ} (hg : E.geometricTo T)
    (hpre : E.prefixTo T = (Curve.ofFun fun u => pt (A (s + (r - s) * u))).map (translate (-A s))) :
    ∃ ψ : ℝ → ℝ, ContinuousOn ψ (Iic T) ∧ StrictMonoOn ψ (Iic T) ∧ MapsTo ψ (Iic T) (Ioc s r) ∧
      SurjOn ψ (Iic T) (Ioc s r) ∧ ∀ w ≤ T, E.η w = A (ψ w) - A s := by
  have hrs : 0 < r - s := sub_pos.2 hsr
  have haff : MapsTo (fun u : ℝ => s + (r - s) * u) (Icc 0 1) (Icc s r) := fun u hu =>
    ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
  set H : ℝ → Sph := fun u => pt (A (s + (r - s) * u)) with hH
  have hHc : ContinuousOn H (Icc 0 1) :=
    OnePoint.continuous_coe.comp_continuousOn (hc.comp (by fun_prop) haff)
  have hHi : InjOn H (Icc 0 1) := fun x hx y hy h => by
    have := hi (haff hx) (haff hy) (OnePoint.coe_injective h)
    exact mul_left_cancel₀ hrs.ne' (add_left_cancel this)
  obtain ⟨θ, hθm, hθc, hθI, hθ0, hθ1, -, hrun⟩ := N11_4Ar.run_ofFun_inj hHc hHi
  set G : ℝ → Sph := fun x => pt (A (s + (r - s) * θ x) - A s) with hG
  have hrunG : ∀ x ∈ Icc (0:ℝ) 1, translate (-A s) ((Curve.ofFun H).run x) = G x := by
    intro x hx
    rw [hrun x hx, hG, hH]
    show pt (_ + -A s) = _
    rw [← sub_eq_add_neg]
  have hGc : ContinuousOn G (Icc 0 1) :=
    OnePoint.continuous_coe.comp_continuousOn
      ((hc.comp ((continuousOn_const.mul hθc).const_add s) (haff.comp hθI)).sub continuousOn_const)
  have hGi : InjOn G (Icc 0 1) := fun x hx y hy h => by
    have h' := sub_left_injective (OnePoint.coe_injective h)
    have h2 := hi (haff (hθI hx)) (haff (hθI hy)) h'
    exact hθm.injOn hx hy (mul_left_cancel₀ hrs.ne' (add_left_cancel h2))
  set F : ℝ → Sph := fun t => if t ≤ 0 then pt 0 else pt (E.η (T + Real.log t)) with hF
  have hηc : ContinuousOn E.η (Iic T) := hg.2.2.1
  have hFc : ContinuousOn F (Icc 0 1) := by
    have hext : ContinuousOn (fun t : ℝ => if t ≤ 0 then (0:ℂ) else E.η (T + Real.log t))
        (Icc 0 1) := by
      intro t ht
      rcases eq_or_lt_of_le ht.1 with h0 | h0
      · subst h0
        have hlim : Tendsto (fun t => E.η (T + Real.log t)) (𝓝[>] (0:ℝ)) (𝓝 0) :=
          hg.1.comp (tendsto_atBot_add_const_left _ T Real.tendsto_log_nhdsGT_zero)
        have : ContinuousWithinAt (fun t : ℝ => if t ≤ 0 then (0:ℂ) else E.η (T + Real.log t))
            (Ici 0) 0 := by
          rw [← continuousWithinAt_Ioi_iff_Ici]
          unfold ContinuousWithinAt
          simp only [le_refl, if_true]
          refine hlim.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with u hu
          rw [if_neg (not_le.2 hu)]
        exact this.mono Icc_subset_Ici_self
      · have hle : ∀ u ∈ Ioc (0:ℝ) 1, T + Real.log u ≤ T := fun u hu => by
          have := Real.log_nonpos hu.1.le hu.2
          linarith
        have h1 : ContinuousOn (fun u => E.η (T + Real.log u)) (Ioc (0:ℝ) 1) :=
          hηc.comp ((Real.continuousOn_log.mono fun u hu => ne_of_gt hu.1).const_add T) hle
        have h2 : ContinuousWithinAt (fun u => E.η (T + Real.log u)) (Icc 0 1) t := by
          refine (h1 t ⟨h0, ht.2⟩).mono_of_mem_nhdsWithin ?_
          exact mem_of_superset (inter_mem_nhdsWithin _ (Ioi_mem_nhds h0))
            fun u hu => ⟨hu.2, hu.1.2⟩
        refine h2.congr_of_eventuallyEq ?_ (if_neg (not_le.2 h0))
        filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h0)] with u hu
        rw [if_neg (not_le.2 hu)]
    refine (OnePoint.continuous_coe.comp_continuousOn hext).congr fun t _ => ?_
    simp only [hF, Function.comp_apply]
    split <;> rfl
  have heq : Curve.ofFun F = Curve.ofFun G := by
    have h1 : (Curve.ofFun H).map (translate (-A s))
        = Curve.ofFun (translate (-A s) ∘ (Curve.ofFun H).run) := rfl
    have h2 : E.prefixTo T = Curve.ofFun F := rfl
    rw [← h2, hpre, h1]
    exact N17_2Chart.ofFun_congr fun x => hrunG x x.2
  obtain ⟨φ, hφc, hφm, hφ0, hφ1, hφ⟩ := exists_monotone_of_ofFun_eq hFc hGc hGi heq
  have hexp : ∀ w ≤ T, Real.exp (w - T) ∈ Icc (0:ℝ) 1 := fun w hw =>
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (by linarith)⟩
  set c : ℝ → unitInterval := fun w => projIcc 0 1 zero_le_one (Real.exp (w - T)) with hcdef
  have hcv : ∀ w ≤ T, (c w : ℝ) = Real.exp (w - T) := fun w hw => by
    rw [hcdef]
    exact congrArg Subtype.val (projIcc_of_mem zero_le_one (hexp w hw))
  set ψ : ℝ → ℝ := fun w => s + (r - s) * θ (φ (c w)) with hψ
  have hval : ∀ w ≤ T, E.η w = A (ψ w) - A s := by
    intro w hw
    have h1 := hφ (c w)
    rw [hF] at h1
    simp only [hcv w hw, if_neg (not_le.2 (Real.exp_pos _)), Real.log_exp] at h1
    rw [add_sub_cancel] at h1
    exact OnePoint.coe_injective h1
  have hθφ : Continuous fun w => θ (φ (c w)) :=
    hθc.comp_continuous (continuous_subtype_val.comp (hφc.comp
      (continuous_projIcc.comp (Real.continuous_exp.comp (continuous_id.sub continuous_const)))))
      fun w => (φ (c w)).2
  have hψc : Continuous ψ := (hθφ.const_mul _).const_add _
  have hψm : MonotoneOn ψ (Iic T) := by
    intro x _ y _ hxy
    have h1 : φ (c x) ≤ φ (c y) := hφm (monotone_projIcc _ (Real.exp_le_exp.2 (by linarith)))
    have h2 := hθm.monotoneOn (φ (c x)).2 (φ (c y)).2 h1
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h2 hrs.le)
  have hψs : StrictMonoOn ψ (Iic T) := by
    intro x hx y hy hxy
    refine (hψm hx hy hxy.le).lt_of_ne fun h => hxy.ne ?_
    refine IGBlueprint.PrintedP5.trace_strict hg hxy.le hy fun v hv => ?_
    have hvT : v ≤ T := hv.2.trans hy
    have h1 := hψm hx hvT hv.1.le
    have h2 := hψm hvT hy hv.2
    have h3 : ψ v = ψ x := le_antisymm (h ▸ h2) h1
    rw [hval v hvT, h3, ← hval x hx]
    exact mem_insert_of_mem _ (mem_image_of_mem _ self_mem_Iic)
  have hψT : ψ T = r := by
    have h1 : c T = 1 := Subtype.ext (by rw [hcv T le_rfl, sub_self, Real.exp_zero]; rfl)
    simp only [hψ, h1, hφ1]
    have : θ ((1 : unitInterval) : ℝ) = 1 := hθ1
    rw [this]
    ring
  have hψb : Tendsto ψ atBot (𝓝 s) := by
    have h1 : Tendsto c atBot (𝓝 0) := by
      have h2 : Tendsto (fun w => Real.exp (w - T)) atBot (𝓝 0) := by
        refine Real.tendsto_exp_atBot.comp ?_
        simpa only [sub_eq_add_neg, id_eq] using tendsto_atBot_add_const_right atBot (-T) (tendsto_id (α := ℝ))
      have h3 := (continuous_projIcc (h := zero_le_one' ℝ)).tendsto 0
      rw [projIcc_left] at h3
      exact h3.comp h2
    have h4 : Tendsto (fun w => (φ (c w) : ℝ)) atBot (𝓝 0) := by
      have h5 := (continuous_subtype_val.comp hφc).tendsto 0
      simp only [Function.comp_apply, hφ0] at h5
      exact h5.comp h1
    have h6 : Tendsto (fun w => θ (φ (c w))) atBot (𝓝 0) := by
      have h7 : Tendsto θ (𝓝[Icc 0 1] 0) (𝓝 0) := by
        have := hθc 0 ⟨le_rfl, zero_le_one⟩
        unfold ContinuousWithinAt at this
        rwa [hθ0] at this
      exact h7.comp (tendsto_nhdsWithin_iff.2 ⟨h4, Eventually.of_forall fun w => (φ (c w)).2⟩)
    have h8 := (h6.const_mul (r - s)).const_add s
    rwa [mul_zero, add_zero] at h8
  have hψgt : ∀ w ≤ T, s < ψ w := by
    intro w hw
    have h1 : s ≤ ψ (w - 1) := by
      refine le_of_tendsto hψb ?_
      filter_upwards [eventually_le_atBot (w - 1)] with v hv
      exact hψm (hv.trans (by linarith)) (show w - 1 ≤ T by linarith) hv
    exact h1.trans_lt (hψs (show w - 1 ≤ T by linarith) hw (by linarith))
  refine ⟨ψ, hψc.continuousOn, hψs, fun w hw => ⟨hψgt w hw, ?_⟩, fun y hy => ?_, hval⟩
  · exact hψT ▸ hψm hw (self_mem_Iic)  hw
  · obtain ⟨w0, hw0, hw0T⟩ := ((hψb.eventually (gt_mem_nhds hy.1)).and
      (eventually_le_atBot T)).exists
    have h1 : y ∈ Icc (ψ w0) (ψ T) := ⟨hw0.le, hψT ▸ hy.2⟩
    obtain ⟨w, hw, hwy⟩ := intermediate_value_Icc hw0T hψc.continuousOn h1
    exact ⟨w, hw.2, hwy⟩

end IGBlueprint.PrintedIV.P8d

namespace IGBlueprint.PrintedIV.P8d
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_7

/-! ## Both sides of the arc near a once-visited point -/

private theorem isPreconnected_norm_preimage {S : Set ℝ} (hS : IsPreconnected S) (h0 : ∀ x ∈ S, 0 ≤ x) :
    IsPreconnected {z : ℂ | ‖z‖ ∈ S} := by
  have h1 : {z : ℂ | ‖z‖ ∈ S}
      = (fun v : ℝ × ℝ => (v.1 : ℂ) * Complex.exp ((v.2 : ℂ) * I)) '' (S ×ˢ univ) := by
    ext z
    constructor
    · intro hz
      exact ⟨(‖z‖, z.arg), ⟨hz, mem_univ _⟩, Complex.norm_mul_exp_arg_mul_I z⟩
    · rintro ⟨⟨x, θ⟩, ⟨hx, -⟩, rfl⟩
      show ‖(x : ℂ) * Complex.exp ((θ : ℂ) * I)‖ ∈ S
      rwa [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (h0 x hx)]
  rw [h1]
  exact (hS.prod isPreconnected_univ).image _ (by fun_prop)

/-- A point of the unbounded component of the complement of a bounded compact set is joined, inside a
large disk, to every point of the outer ring. -/
private theorem joined_ring {K : Set ℂ} (hK : IsClosed K) {R : ℝ} (hR : 0 < R) (hKR : K ⊆ ball 0 R)
    {z : ℂ} (hz : ‖z‖ < R) (hzc : pt z ∈ connectedComponentIn (pt '' K)ᶜ pole) {q : ℂ}
    (hq : ‖q‖ = 2 * R) : JoinedIn (Kᶜ ∩ ball 0 (3 * R)) z q := by
  have hW : IsOpen (Kᶜ ∩ ball (0:ℂ) (3 * R)) := hK.isOpen_compl.inter isOpen_ball
  have hzK : z ∉ K := fun h =>
    connectedComponentIn_subset _ _ hzc (mem_image_of_mem _ h)
  have hzW : z ∈ Kᶜ ∩ ball (0:ℂ) (3 * R) := ⟨hzK, mem_ball_zero_iff.2 (by linarith)⟩
  set C := connectedComponentIn (Kᶜ ∩ ball (0:ℂ) (3 * R)) z with hC
  have hCo : IsOpen C := hW.connectedComponentIn
  have hzC : z ∈ C := mem_connectedComponentIn hzW
  have hCW : C ⊆ Kᶜ ∩ ball 0 (3 * R) := connectedComponentIn_subset _ _
  have hmeet : ∃ x ∈ C, R ≤ ‖x‖ := by
    by_contra hcon
    push Not at hcon
    set D := connectedComponentIn (pt '' K)ᶜ pole with hD
    have hDs : D ⊆ (pt '' K)ᶜ := connectedComponentIn_subset _ _
    have hpole : pole ∈ (pt '' K)ᶜ := by
      rintro ⟨x, _, hx⟩
      exact OnePoint.coe_ne_infty x hx
    have hopen : IsOpen (pt '' C) := OnePoint.isOpen_image_coe.2 hCo
    have hclos : closure (pt '' C) ∩ D ⊆ pt '' C := by
      rintro w ⟨hw, hwD⟩
      have hsub : pt '' C ⊆ pt '' closedBall (0:ℂ) R :=
        image_mono fun x hx => mem_closedBall_zero_iff.2 (hcon x hx).le
      have hcl : IsClosed (pt '' closedBall (0:ℂ) R) :=
        ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed
      obtain ⟨x, hx, rfl⟩ := closure_minimal hsub hcl hw
      have hxK : x ∉ K := fun h => hDs hwD (mem_image_of_mem _ h)
      have hxW : x ∈ Kᶜ ∩ ball (0:ℂ) (3 * R) :=
        ⟨hxK, mem_ball_zero_iff.2 (by linarith [mem_closedBall_zero_iff.1 hx])⟩
      have hxcl : x ∈ closure C := by
        rw [OnePoint.isOpenEmbedding_coe.isInducing.closure_eq_preimage_closure_image]
        exact hw
      refine mem_image_of_mem _ ?_
      have h1 : IsPreconnected (insert x C) :=
        (isPreconnected_connectedComponentIn).subset_closure (subset_insert _ _)
          (insert_subset hxcl subset_closure)
      exact (h1.subset_connectedComponentIn (mem_insert_of_mem _ hzC)
        (insert_subset hxW hCW)) (mem_insert _ _)
    have hDC : D ⊆ pt '' C :=
      isPreconnected_connectedComponentIn.subset_of_closure_inter_subset hopen
        ⟨pt z, hzc, mem_image_of_mem _ hzC⟩ hclos
    obtain ⟨x, _, hx⟩ := hDC (mem_connectedComponentIn hpole)
    exact OnePoint.coe_ne_infty x hx
  obtain ⟨x, hxC, hxR⟩ := hmeet
  set N : Set ℂ := {w | ‖w‖ ∈ Ico R (3 * R)} with hN
  have hNc : IsPreconnected N :=
    isPreconnected_norm_preimage isPreconnected_Ico fun y hy => hR.le.trans hy.1
  have hNW : N ⊆ Kᶜ ∩ ball 0 (3 * R) := fun w hw =>
    ⟨fun h => absurd (mem_ball_zero_iff.1 (hKR h)) (not_lt.2 hw.1), mem_ball_zero_iff.2 hw.2⟩
  have hxN : x ∈ N := ⟨hxR, mem_ball_zero_iff.1 (hCW hxC).2⟩
  have hunion : C ∪ N ⊆ C :=
    (isPreconnected_connectedComponentIn.union x hxC hxN hNc).subset_connectedComponentIn
      (Or.inl hzC) (union_subset hCW hNW)
  have hqC : q ∈ C := hunion (Or.inr ⟨by rw [hq]; linarith, by rw [hq]; linarith⟩)
  have hpc : IsPathConnected C :=
    hCo.isConnected_iff_isPathConnected.1 ⟨⟨z, hzC⟩, isPreconnected_connectedComponentIn⟩
  exact (hpc.joinedIn z hzC q hqC).mono hCW

/-- The unbounded component of the complement of a compact set with an arc attached at one point. -/
theorem mem_unbounded_union {K B : Set ℂ} (hK : IsCompact K) (hB : IsCompact B)
    (hKB : (K ∩ B).Subsingleton) {z : ℂ} (h1 : pt z ∈ connectedComponentIn (pt '' K)ᶜ pole)
    (h2 : pt z ∈ connectedComponentIn (pt '' B)ᶜ pole) :
    pt z ∈ connectedComponentIn (pt '' (K ∪ B))ᶜ pole := by
  obtain ⟨R, hR, hsub⟩ := ((hK.union hB).isBounded.insert z).subset_ball_lt 0 0
  have hKR : K ⊆ ball 0 R := fun x hx => hsub (mem_insert_of_mem _ (Or.inl hx))
  have hBR : B ⊆ ball 0 R := fun x hx => hsub (mem_insert_of_mem _ (Or.inr hx))
  have hzR : ‖z‖ < R := mem_ball_zero_iff.1 (hsub (mem_insert _ _))
  set q : ℂ := ((2 * R : ℝ) : ℂ) with hq
  set w : ℂ := ((4 * R : ℝ) : ℂ) with hw
  have hnq : ‖q‖ = 2 * R := by rw [hq, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hnw : ‖w‖ = 4 * R := by rw [hw, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hfar : ∀ x : ℂ, R < ‖x‖ → x ∉ K ∪ B := by
    rintro x hx (h | h)
    · exact absurd (mem_ball_zero_iff.1 (hKR h)) (not_lt.2 hx.le)
    · exact absurd (mem_ball_zero_iff.1 (hBR h)) (not_lt.2 hx.le)
  have hwA : pt w ∉ pt '' K := by
    rintro ⟨x, hx, h⟩
    rw [OnePoint.coe_injective h] at hx
    exact hfar w (by rw [hnw]; linarith) (Or.inl hx)
  have hwB : pt w ∉ pt '' B := by
    rintro ⟨x, hx, h⟩
    rw [OnePoint.coe_injective h] at hx
    exact hfar w (by rw [hnw]; linarith) (Or.inr hx)
  have way : ∀ C : Set ℂ, IsClosed C → C ⊆ ball 0 R →
      pt z ∈ connectedComponentIn (pt '' C)ᶜ pole → JoinedIn (pt '' C ∪ {pt w})ᶜ (pt z) (pt q) := by
    intro C hC hCR hzC
    have h := (joined_ring hC hR hCR hzR hzC hnq).map_continuousOn
      (OnePoint.continuous_coe.continuousOn)
    refine h.mono ?_
    rintro _ ⟨x, hx, rfl⟩ (⟨y, hy, hyx⟩ | hxw)
    · exact hx.1 (OnePoint.coe_injective hyx ▸ hy)
    · have h2 := OnePoint.coe_injective hxw
      have h3 := mem_ball_zero_iff.1 hx.2
      rw [h2, hnw] at h3
      linarith
  have hinter : IsPreconnected (pt '' K ∩ pt '' B) := by
    rw [← image_inter (show Function.Injective pt from OnePoint.coe_injective)]
    exact (hKB.image _).isPreconnected
  have hj := N11_4Path.sph_janiszewski (A := pt '' K) (B := pt '' B) (w := w)
    ((hK.image OnePoint.continuous_coe).isClosed) ((hB.image OnePoint.continuous_coe).isClosed)
    hwA hwB hinter (way K hK.isClosed hKR h1) (way B hB.isClosed hBR h2)
  rw [← image_union] at hj
  set N : Set ℂ := {x | ‖x‖ ∈ Ioi R} with hN
  have hNc : IsPreconnected (pt '' N) :=
    (isPreconnected_norm_preimage isPreconnected_Ioi fun y hy => hR.le.trans (le_of_lt hy)).image _
      OnePoint.continuous_coe.continuousOn
  have hpcl : pole ∈ closure (pt '' N) := by
    have h3 : Tendsto (fun n : ℕ => pt ((n : ℝ) : ℂ)) atTop (𝓝 pole) := by
      refine OnePoint.tendsto_coe_infty.comp ?_
      rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
      simpa only [Complex.norm_real, Real.norm_natCast] using
        tendsto_natCast_atTop_atTop (R := ℝ)
    refine mem_closure_of_tendsto h3 ?_
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop R] with n hn
    refine mem_image_of_mem _ ?_
    show R < ‖((n : ℝ) : ℂ)‖
    rwa [Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg n)]
  have hM : IsPreconnected (insert pole (pt '' N)) :=
    hNc.subset_closure (subset_insert _ _) (insert_subset hpcl subset_closure)
  have hMs : insert pole (pt '' N) ⊆ (pt '' (K ∪ B))ᶜ := by
    rintro x (rfl | ⟨y, hy, rfl⟩) ⟨v, hv, hvx⟩
    · exact OnePoint.coe_ne_infty v hvx
    · exact hfar y hy (OnePoint.coe_injective hvx ▸ hv)
  have hqN : pt q ∈ insert pole (pt '' N) :=
    mem_insert_of_mem _ (mem_image_of_mem _ (show R < ‖q‖ by rw [hnq]; linarith))
  have hqp := hM.subset_connectedComponentIn (mem_insert _ _) hMs hqN
  have hzq : pt z ∈ connectedComponentIn (pt '' (K ∪ B))ᶜ (pt q) := by
    refine (isPreconnected_range hj.somePath.continuous).subset_connectedComponentIn
      ⟨1, hj.somePath.target⟩ ?_ ⟨0, hj.somePath.source⟩
    rintro _ ⟨t, rfl⟩
    exact hj.somePath_mem t
  rw [connectedComponentIn_eq hqp]
  exact hzq

/-- Near a point which the ray visits only once, both sides of the arc through it are in the exterior
domain of a slightly later time. -/
theorem near_once {e : PlaneRay} (h : N27_5.GoodRay e) {t a b : ℝ} (hat : a < t) (htb : t < b)
    (hs : ∀ u ∈ Icc a b, Single e b u) :
    ∃ ρ > 0, (∀ z ∈ closedBall (e.η t) ρ, z ∈ e.trace b → z ∈ e.η '' Icc a b) ∧
      (∀ z ∈ ball (e.η t) ρ, z ∉ e.η '' Icc a b → z ∈ e.exterior b) ∧
      e.η a ∉ closedBall (e.η t) ρ ∧ e.η b ∉ closedBall (e.η t) ρ := by
  have hηc := continuous_eta h
  have hab : a ≤ b := (hat.trans htb).le
  have htI : t ∈ Icc a b := ⟨hat.le, htb.le⟩
  have haI : a ∈ Icc a b := left_mem_Icc.2 hab
  have hbI : b ∈ Icc a b := right_mem_Icc.2 hab
  set K := e.trace a with hK
  set B := e.η '' Icc a b with hB
  have hKc : IsCompact K := h.compact_trace a
  have hBc : IsCompact B := isCompact_Icc.image hηc
  have hKcase : ∀ u ∈ Icc a b, e.η u ∈ K → u = a := by
    intro u hu hK'
    rcases hK' with h0 | ⟨v, hv, hvu⟩
    · exact absurd h0 (eta_ne h u)
    · have := hs u hu v ((show v ≤ a from hv).trans hab) hvu
      exact le_antisymm (this ▸ hv) hu.1
  have htK : e.η t ∉ K := fun hc => hat.ne' (hKcase t htI hc)
  have hηab : ∀ u ∈ Icc a b, e.η t = e.η u → t = u := fun u hu htu =>
    hs u hu t htb.le htu
  have hfar : ∀ᶠ ρ in 𝓝[>] (0:ℝ), Disjoint (closedBall (e.η t) ρ) K ∧
      e.η a ∉ closedBall (e.η t) ρ ∧ e.η b ∉ closedBall (e.η t) ρ := by
    obtain ⟨r, hr, hrK⟩ := Metric.isOpen_iff.1 hKc.isClosed.isOpen_compl (e.η t) htK
    have h1 : 0 < dist (e.η a) (e.η t) := dist_pos.2 fun hc => hat.ne' (hηab a haI hc.symm)
    have h2 : 0 < dist (e.η b) (e.η t) := dist_pos.2 fun hc => htb.ne (hηab b hbI hc.symm)
    filter_upwards [Ioo_mem_nhdsGT (lt_min hr (lt_min h1 h2))] with ρ hρ
    have h3 := hρ.2
    rw [lt_min_iff, lt_min_iff] at h3
    refine ⟨Set.disjoint_left.2 fun z hz hzK => ?_, fun hc => ?_, fun hc => ?_⟩
    · exact hrK (mem_ball.2 ((mem_closedBall.1 hz).trans_lt h3.1)) hzK
    · exact absurd (mem_closedBall.1 hc) (not_le.2 h3.2.1)
    · exact absurd (mem_closedBall.1 hc) (not_le.2 h3.2.2)
  obtain ⟨ρ, ⟨hdis, hρa, hρb⟩, hρ⟩ :=
    (hfar.and (self_mem_nhdsWithin : ∀ᶠ ρ in 𝓝[>] (0:ℝ), ρ ∈ Ioi 0)).exists
  have htrace : e.trace b = K ∪ B := by
    rw [hK, hB]
    unfold PlaneRay.trace
    rw [← Iic_union_Icc_eq_Iic hab, image_union, insert_union]
  have hsub : ∀ z ∈ closedBall (e.η t) ρ, z ∈ e.trace b → z ∈ B := by
    intro z hz hzt
    rw [htrace] at hzt
    exact hzt.resolve_left (Set.disjoint_left.1 hdis hz)
  have hKB : (K ∩ B).Subsingleton := by
    have h1 : K ∩ B ⊆ {e.η a} := by
      rintro z ⟨hzK, u, hu, rfl⟩
      rw [hKcase u hu hzK]
      rfl
    exact subsingleton_singleton.anti h1
  have hball : ∀ z ∈ ball (e.η t) ρ, pt z ∈ connectedComponentIn (pt '' K)ᶜ pole := by
    have htcl := N29_7Fin.later_closure (e := e) (s := a) h.generated (t := t) hat.le
    have htC : pt (e.η t) ∈ (pt '' K)ᶜ := by
      rintro ⟨x, hx, hxt⟩
      exact htK (OnePoint.coe_injective hxt ▸ hx)
    have hbc : IsPreconnected (pt '' ball (e.η t) ρ) :=
      (convex_ball _ _).isPreconnected.image _ OnePoint.continuous_coe.continuousOn
    have hbs : pt '' ball (e.η t) ρ ⊆ (pt '' K)ᶜ := by
      rintro _ ⟨z, hz, rfl⟩ ⟨x, hx, hxz⟩
      rw [OnePoint.coe_injective hxz] at hx
      exact Set.disjoint_left.1 hdis (ball_subset_closedBall hz) hx
    obtain ⟨y, hyb, hyd⟩ := mem_closure_iff.1 htcl (pt '' ball (e.η t) ρ)
      (OnePoint.isOpen_image_coe.2 isOpen_ball) (mem_image_of_mem _ (mem_ball_self hρ))
    have hyd' : y ∈ connectedComponentIn (pt '' K)ᶜ pole := hyd
    have h2 := hbc.subset_connectedComponentIn hyb hbs
    rw [← connectedComponentIn_eq hyd'] at h2
    exact fun z hz => h2 (mem_image_of_mem _ hz)
  refine ⟨ρ, hρ, hsub, fun z hz hzB => ?_, hρa, hρb⟩
  have hinj : InjOn e.η (Icc a b) := fun x hx y hy hxy => hs y hy x hx.2 hxy
  have harc : IsPreconnected (pt '' B)ᶜ :=
    (N30_1ArcSphereChart.isConnected_sphere_compl_arc (w := fun τ => e.η (a + (b - a) * τ))
      (by
        refine hηc.comp_continuousOn ?_
        fun_prop)
      (fun x hx y hy hxy => by
        have m : MapsTo (fun τ : ℝ => a + (b - a) * τ) (Icc 0 1) (Icc a b) := fun τ hτ =>
          ⟨by nlinarith [hτ.1], by nlinarith [hτ.2]⟩
        have := hinj (m hx) (m hy) hxy
        exact mul_left_cancel₀ (sub_ne_zero.2 (hat.trans htb).ne') (add_left_cancel this))).isPreconnected
      |> (fun h' => by
        have himg : (fun τ => e.η (a + (b - a) * τ)) '' Icc 0 1 = B := by
          have h3 : (fun τ : ℝ => a + (b - a) * τ) '' Icc 0 1 = Icc a b := by
            have hf : (fun τ : ℝ => a + (b - a) * τ) = (fun x => a + x) ∘ fun τ => (b - a) * τ := rfl
            rw [hf, image_comp, image_mul_left_Icc (by linarith) zero_le_one, image_const_add_Icc]
            congr 1 <;> ring
          rw [hB, ← h3, image_image]
        change IsPreconnected (pt '' ((fun τ => e.η (a + (b - a) * τ)) '' Icc 0 1))ᶜ at h'
        rwa [himg] at h')
  have hzB' : pt z ∈ connectedComponentIn (pt '' B)ᶜ pole := by
    have hp : pole ∈ (pt '' B)ᶜ := by
      rintro ⟨x, _, hx⟩
      exact OnePoint.coe_ne_infty x hx
    refine harc.subset_connectedComponentIn hp subset_rfl ?_
    rintro ⟨x, hx, hxz⟩
    exact hzB (OnePoint.coe_injective hxz ▸ hx)
  have := mem_unbounded_union hKc hBc hKB (hball z hz) hzB'
  rw [← htrace] at this
  exact this

end IGBlueprint.PrintedIV.P8d
