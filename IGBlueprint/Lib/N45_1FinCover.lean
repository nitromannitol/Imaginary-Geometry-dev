import IGBlueprint.Lib.N45_1FinDefs
import IGBlueprint.Lib.N34_5FinSamLvl
import IGBlueprint.Lib.N74_1Circle
import IGBlueprint.Lib.N23_1FinFlow
import IGBlueprint.Lib.N29_1B

/-! # Node 45.1: the logarithm of a normalized chart up to the circle

`lg f s` is the normalized logarithm of `f z / z`, `bd f s` its boundary values, and `lift f s z = i z + bd f s (exp (i z))` the
chart in logarithmic coordinates. `lift_step`: the lift of a later chart is the lift of the earlier chart after the lifted radial flow. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N45_1Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N34_5Fin IGBlueprint.Lib.N23_1
open IGBlueprint.Lib.N74_1Full (pt_value continuousAt_value' closure_D notMem_of_norm_eq_one)
open IGBlueprint.Lib.N29_1 (eqOn_of_exp_const)

/-- A normalized chart, continuous up to the circle. -/
structure Chart (U : Window) (s : ℝ) (f : SphereMap) : Prop where
  norm : normalizedDisk U s f
  cont : ContinuousOn f (closure disc)

def lg (f : SphereMap) (s : ℝ) : ℂ → ℂ := logRatio D (localCoord f) (-s)

def bd (f : SphereMap) (s : ℝ) (v : ℂ) : ℂ := limUnder (𝓝[D] v) (lg f s)

def lift (f : SphereMap) (s : ℝ) (z : ℂ) : ℂ := Complex.I * z + bd f s (Complex.exp (Complex.I * z))

theorem zero_D : (0 : ℂ) ∈ D := mem_ball_self one_pos

theorem open_D : IsOpen D := isOpen_ball

theorem mem_cl_D {z : ℂ} : z ∈ closure D ↔ ‖z‖ ≤ 1 := by rw [closure_D, mem_closedBall_zero_iff]

theorem pt_mem_cl {z : ℂ} (hz : z ∈ closure D) : pt z ∈ closure disc :=
  map_mem_closure OnePoint.continuous_coe hz fun _ => mem_image_of_mem pt

theorem exp_cl {z : ℂ} (hz : 0 ≤ z.im) : Complex.exp (Complex.I * z) ∈ closure D := by
  rw [mem_cl_D, Complex.norm_exp, Real.exp_le_one_iff]; simpa using hz

theorem cis_eq (x : ℝ) : Complex.exp (Complex.I * (x : ℂ)) = cis x := by rw [cis, mul_comm]

/-- A continuous logarithm has a limit where the function has a limit which is not zero. -/
theorem exp_limit {g k : ℂ → ℂ} {c v : ℂ} (hg : ContinuousOn g D) (hk : ContinuousOn k D)
    (he : ∀ z ∈ D, Complex.exp (g z) = k z) (hv : v ∈ closure D) (hc : c ≠ 0) (hl : Tendsto k (𝓝[D] v) (𝓝 c)) :
    ∃ L, Tendsto g (𝓝[D] v) (𝓝 L) ∧ Complex.exp L = c := by
  have hq : Tendsto (fun z => k z / c) (𝓝[D] v) (𝓝 1) := by simpa [hc] using hl.div_const c
  obtain ⟨δ, hδ, h1⟩ := Metric.tendsto_nhdsWithin_nhds.1 hq 1 one_pos
  set S := D ∩ ball v δ
  have hS : ∀ z ∈ S, k z / c ∈ Complex.slitPlane := fun z hz => by
    rw [show k z / c = 1 + (k z / c - 1) by ring]
    refine Complex.mem_slitPlane_of_norm_lt_one ?_
    rw [← dist_eq_norm]; exact h1 hz.1 hz.2
  obtain ⟨z₀, hz₀⟩ : S.Nonempty := by
    obtain ⟨z, h2, h3⟩ := Metric.mem_closure_iff.1 hv δ hδ
    exact ⟨z, h2, by rw [mem_ball, dist_comm]; exact h3⟩
  have hh : ContinuousOn (fun z => g z - Complex.log (k z / c)) S := (hg.mono inter_subset_left).sub fun z hz =>
    (ContinuousAt.comp (f := fun z => k z / c) (continuousAt_clog (hS z hz))
      ((hk.continuousAt (open_D.mem_nhds hz.1)).div_const c)).continuousWithinAt
  have hx : ∀ z ∈ S, Complex.exp (g z - Complex.log (k z / c)) = c := fun z hz => by
    have h0 : k z ≠ 0 := by rw [← he z hz.1]; exact Complex.exp_ne_zero _
    rw [Complex.exp_sub, Complex.exp_log (div_ne_zero h0 hc), he z hz.1]; field_simp
  have hcon := eqOn_of_exp_const ((convex_ball (0 : ℂ) 1).inter (convex_ball v δ)).isPreconnected hh hx hz₀
  refine ⟨_, ?_, hx z₀ hz₀⟩
  have h2 : Tendsto (fun z => (g z₀ - Complex.log (k z₀ / c)) + Complex.log (k z / c)) (𝓝[D] v)
      (𝓝 ((g z₀ - Complex.log (k z₀ / c)) + Complex.log 1)) :=
    tendsto_const_nhds.add ((continuousAt_clog Complex.one_mem_slitPlane).tendsto.comp hq)
  rw [Complex.log_one, add_zero] at h2
  refine h2.congr' ?_
  filter_upwards [inter_mem_nhdsWithin D (ball_mem_nhds v hδ)] with z hz
  rw [← hcon z hz]; ring

variable {U V : Window} {s : ℝ} {f f' : SphereMap}

namespace Chart

theorem at_zero (h : Chart U s f) : localCoord f 0 = 0 := congrArg value h.norm.2.1

theorem ext (h : Chart U s f) : Extended f disc (onSphere U) := ⟨h.norm.1, h.cont⟩

theorem zero_mem (h : Chart U s f) : (0 : ℂ) ∈ points U := by
  have := (chart_val h.norm zero_D).1
  rwa [h.at_zero] at this

theorem ne_zero (h : Chart U s f) {z : ℂ} (hz : z ∈ D) (h0 : z ≠ 0) : localCoord f z ≠ 0 := fun e =>
  h0 (chart_inj h.norm hz zero_D (e.trans h.at_zero.symm))

theorem fin_D (h : Chart U s f) {z : ℂ} (hz : z ∈ D) : f (pt z) ≠ pole := by
  rw [(chart_val h.norm hz).2]; exact OnePoint.coe_ne_infty _

/-- Circle points go out of the domain. -/
theorem out (h : Chart U s f) {z x : ℂ} (hz : ‖z‖ = 1) (hx : f (pt z) = pt x) : x ∉ points U := fun hU =>
  notMem_of_norm_eq_one h.ext (fun ⟨_, _, h1⟩ => OnePoint.coe_ne_infty _ h1) hz (hx ▸ mem_image_of_mem pt hU)

theorem in_iff (h : Chart U s f) {z x : ℂ} (hz : z ∈ closure D) (hx : f (pt z) = pt x) : x ∈ points U ↔ z ∈ D := by
  refine ⟨fun hU => ?_, fun hD => ?_⟩
  · by_contra hn
    refine h.out (le_antisymm (mem_cl_D.1 hz) (not_lt.1 fun h1 => hn (mem_ball_zero_iff.2 h1))) hx hU
  · have := (chart_val h.norm hD).1
    rwa [show localCoord f z = x from congrArg value hx] at this

theorem cont_pt (h : Chart U s f) : ContinuousOn (fun z => f (pt z)) (closure D) :=
  h.cont.comp OnePoint.continuous_coe.continuousOn fun _ => pt_mem_cl

theorem cont_val (h : Chart U s f) {v : ℂ} (hv : v ∈ closure D) (hp : f (pt v) ≠ pole) :
    ContinuousWithinAt (localCoord f) (closure D) v := by
  have h1 : ContinuousAt value (f (pt v)) := by rw [← pt_value hp]; exact continuousAt_value' _
  exact ContinuousAt.comp_continuousWithinAt (f := fun z => f (pt z)) h1 (h.cont_pt v hv)

theorem lg_spec (h : Chart U s f) : DifferentiableOn ℂ (lg f s) D ∧ lg f s 0 = ((-s : ℝ) : ℂ) ∧
    ∀ z ∈ D, Complex.exp (lg f s z) = if z = 0 then deriv (localCoord f) 0 else localCoord f z / z := by
  set F := localCoord f
  have hF := chart_diff h.norm
  have hq : (fun z => if z = 0 then deriv F 0 else F z / z) = dslope F 0 := by
    funext z
    by_cases hz : z = 0
    · rw [ite_eq_left hz, hz, dslope_same]
    · rw [ite_eq_right hz, dslope_of_ne _ hz, slope_def_field, show F 0 = 0 from h.at_zero, sub_zero, sub_zero]
  have hqd : DifferentiableOn ℂ (fun z => if z = 0 then deriv F 0 else F z / z) D := by
    rw [hq]; exact (Complex.differentiableOn_dslope (open_D.mem_nhds zero_D)).2 hF
  have hq0 : ∀ z ∈ D, (if z = 0 then deriv F 0 else F z / z) ≠ 0 := fun z hz => by
    split_ifs with h0
    · rw [h.norm.2.2]; exact Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'
    · exact div_ne_zero (h.ne_zero hz h0) h0
  obtain ⟨g, hgc, hge⟩ := Complex.exists_continuousOn_eqOn_exp_comp isSimplyConnected_D open_D
    hqd.continuousOn (by rintro ⟨z, hz, h0⟩; exact hq0 z hz h0)
  have hge' : ∀ z ∈ D, Complex.exp (g z) = (if z = 0 then deriv F 0 else F z / z) := fun z hz => hge hz
  have hgd : DifferentiableOn ℂ g D := fun z hz =>
    (differentiableAt_of_exp_eq open_D hqd hgc hge' hz).differentiableWithinAt
  have hg0 : Complex.exp (g 0) = Complex.exp ((-s : ℝ) : ℂ) := by
    rw [hge' 0 zero_D, ite_eq_left rfl, h.norm.2.2, Complex.ofReal_exp]
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 hg0
  have spec := Classical.epsilon_spec
    (p := fun g : ℂ → ℂ => DifferentiableOn ℂ g D ∧ g 0 = ((-s : ℝ) : ℂ) ∧
      ∀ x ∈ D, Complex.exp (g x) = (fun z => if z = 0 then deriv F 0 else F z / z) x)
    ⟨fun z => g z - n * (2 * π * Complex.I), hgd.sub_const _, by
      show g 0 - n * (2 * π * Complex.I) = _
      rw [hn]; ring, fun x hx => by
      show Complex.exp (g x - n * (2 * π * Complex.I)) = _
      rw [Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I, div_one]
      exact hge' x hx⟩
  unfold lg logRatio logAt
  exact spec

/-- The logarithm has a limit at each point with a finite value. -/
theorem bd_spec (h : Chart U s f) {v : ℂ} (hv : v ∈ closure D) (hp : f (pt v) ≠ pole) :
    Tendsto (lg f s) (𝓝[D] v) (𝓝 (bd f s v)) ∧ pt (Complex.exp (bd f s v) * v) = f (pt v) := by
  obtain ⟨hd, h0, he⟩ := h.lg_spec
  have hn : (𝓝[D] v).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hv
  by_cases hvD : v ∈ D
  · have h1 : Tendsto (lg f s) (𝓝[D] v) (𝓝 (lg f s v)) := hd.continuousOn v hvD
    have h2 : bd f s v = lg f s v := h1.limUnder_eq
    rw [h2]
    refine ⟨h1, ?_⟩
    rw [he v hvD, ← pt_value hp]
    congr 1
    split_ifs with h3
    · rw [h3, mul_zero]; exact h.at_zero.symm
    · rw [div_mul_cancel₀ _ h3]; rfl
  · have hv1 : ‖v‖ = 1 := le_antisymm (mem_cl_D.1 hv) (not_lt.1 fun h1 => hvD (mem_ball_zero_iff.2 h1))
    have hv0 : v ≠ 0 := by rintro rfl; simp at hv1
    set k : ℂ → ℂ := fun z => if z = 0 then deriv (localCoord f) 0 else localCoord f z / z
    have hk : ContinuousOn k D := (Complex.continuous_exp.comp_continuousOn hd.continuousOn).congr fun z hz => (he z hz).symm
    have hc : localCoord f v / v ≠ 0 := div_ne_zero (fun e => h.out hv1 (x := 0) (by
      rw [← pt_value hp]; exact congrArg pt e) h.zero_mem) hv0
    have hl : Tendsto k (𝓝[D] v) (𝓝 (localCoord f v / v)) := by
      have h1 := ((h.cont_val hv hp).mono_left (nhdsWithin_mono v subset_closure)).div
        (tendsto_id.mono_left nhdsWithin_le_nhds) hv0
      refine h1.congr' ?_
      filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds hv0)] with z hz
      show _ = if z = 0 then _ else _
      rw [ite_eq_right hz]; rfl
    obtain ⟨L, h1, h2⟩ := exp_limit hd.continuousOn hk he hv hc hl
    have h3 : bd f s v = L := h1.limUnder_eq
    rw [h3]
    refine ⟨h1, ?_⟩
    rw [h2, div_mul_cancel₀ _ hv0]; exact pt_value hp

theorem bd_D (h : Chart U s f) {v : ℂ} (hv : v ∈ D) : bd f s v = lg f s v := by
  have hn : (𝓝[D] v).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (subset_closure hv)
  exact Tendsto.limUnder_eq (h.lg_spec.1.continuousOn v hv)

theorem bd_cont (h : Chart U s f) : ContinuousOn (bd f s) {v | v ∈ closure D ∧ f (pt v) ≠ pole} :=
  continuousOn_extendFrom (A := D) (f := lg f s) (fun _ hv => hv.1) fun _ hv => ⟨_, (h.bd_spec hv.1 hv.2).1⟩

/-- The lift is a logarithm of the chart. -/
theorem lift_exp (h : Chart U s f) {z : ℂ} (hz : 0 ≤ z.im) (hp : f (pt (Complex.exp (Complex.I * z))) ≠ pole) :
    pt (Complex.exp (lift f s z)) = f (pt (Complex.exp (Complex.I * z))) := by
  rw [lift, Complex.exp_add, mul_comm]; exact (h.bd_spec (exp_cl hz) hp).2

theorem lift_cont (h : Chart U s f) :
    ContinuousOn (lift f s) {z | 0 ≤ z.im ∧ f (pt (Complex.exp (Complex.I * z))) ≠ pole} := by
  refine (by fun_prop : Continuous fun z : ℂ => Complex.I * z).continuousOn.add ?_
  exact h.bd_cont.comp (by fun_prop : Continuous fun z : ℂ => Complex.exp (Complex.I * z)).continuousOn
    fun z hz => ⟨exp_cl hz.1, hz.2⟩

end Chart

theorem lift_deck (f : SphereMap) (s : ℝ) (z : ℂ) (n : ℤ) :
    lift f s (z + 2 * π * n) = lift f s z + 2 * π * n * Complex.I := by
  have : Complex.exp (Complex.I * (z + 2 * π * n)) = Complex.exp (Complex.I * z) := by
    rw [show Complex.I * (z + 2 * π * n) = Complex.I * z + (n : ℂ) * (2 * π * Complex.I) by ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [lift, lift, this]; ring

variable {W : Angle} {t : ℝ≥0}

theorem lg_step (h : Chart U s f) (h' : Chart V (s + t) f') (hW : Continuous W) (hg : diskGenerated W t)
    (he : ∀ z ∈ closure D, f' (pt z) = f (pt (radialInv W t z))) {v : ℂ} (hv : v ∈ D) :
    lg f' (s + t) v = radialCoverLog W t v + lg f s (radialInv W t v) := by
  obtain ⟨a1, a2, a3⟩ := h.lg_spec
  obtain ⟨b1, b2, b3⟩ := h'.lg_spec
  obtain ⟨c1, c2, c3⟩ := radialCoverLog_spec hW hg
  have hm : MapsTo (radialInv W t) D D := fun z hz => RadSew.radialInv_mem_D hW hz
  have hz0 := radialInv_zero (RadSew.contW hW t)
  have h0 : lg f' (s + t) 0 = radialCoverLog W t 0 + lg f s (radialInv W t 0) := by
    rw [hz0, b2, c2, a2]; push_cast; ring
  refine eq_of_exp_eq_on_D (g₂ := fun v => radialCoverLog W t v + lg f s (radialInv W t v)) b1.continuousOn
    ((c1.mono subset_closure).add (a1.continuousOn.comp (hg.1.mono subset_closure) hm)) (fun z hz => ?_) h0 v hv
  by_cases hz1 : z = 0
  · rw [hz1]; exact congrArg _ h0
  have hz2 : radialInv W t z ≠ 0 := fun e =>
    hz1 (RadGen.injOn_radialInv (RadSew.contW hW t) hz zero_D (e.trans hz0.symm))
  show _ = Complex.exp (_ + _)
  rw [Complex.exp_add, b3 z hz, c3 z (subset_closure hz), a3 _ (hm hz), ite_eq_right hz1, ite_eq_right hz1, ite_eq_right hz2]
  have : localCoord f' z = localCoord f (radialInv W t z) := congrArg value (he z (subset_closure hz))
  rw [this]; field_simp

theorem bd_step (h : Chart U s f) (h' : Chart V (s + t) f') (hW : Continuous W) (hg : diskGenerated W t)
    (he : ∀ z ∈ closure D, f' (pt z) = f (pt (radialInv W t z))) {v : ℂ} (hv : v ∈ closure D) (hp : f' (pt v) ≠ pole) :
    bd f' (s + t) v = radialCoverLog W t v + bd f s (radialInv W t v) := by
  have hn : (𝓝[D] v).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hv
  have h1 := (h'.bd_spec hv hp).1
  have h2 := (h.bd_spec (RadSew.radialInv_mem_closure hW hg.1 hv) (by rwa [← he v hv])).1
  have h3 : Tendsto (radialInv W t) (𝓝[D] v) (𝓝[D] (radialInv W t v)) := tendsto_nhdsWithin_iff.2
    ⟨(hg.1 v hv).mono_left (nhdsWithin_mono v subset_closure),
      eventually_nhdsWithin_of_forall fun z hz => RadSew.radialInv_mem_D hW hz⟩
  have h4 := (((radialCoverLog_spec hW hg).1 v hv).mono_left (nhdsWithin_mono v subset_closure)).add (h2.comp h3)
  exact tendsto_nhds_unique (h1.congr' (eventually_nhdsWithin_of_forall fun z hz => lg_step h h' hW hg he hz)) h4

/-- **The lift of a later chart** is the lift of the earlier chart after the lifted radial flow. -/
theorem lift_step (h : Chart U s f) (h' : Chart V (s + t) f') (hW : Continuous W) (hg : diskGenerated W t)
    (he : ∀ z ∈ closure D, f' (pt z) = f (pt (radialInv W t z))) {z : ℂ} (hz : 0 ≤ z.im)
    (hp : f' (pt (Complex.exp (Complex.I * z))) ≠ pole) : lift f' (s + t) z = lift f s (radialCoverInv W t z) := by
  rw [lift, lift, bd_step h h' hW hg he (exp_cl hz) hp, (radialCoverInv_spec hW hg).2.2.2.2.2.1 z hz, radialCoverInv]
  linear_combination radialCoverLog W t (Complex.exp (Complex.I * z)) * Complex.I_sq

end IGBlueprint.Lib.N45_1Fin
