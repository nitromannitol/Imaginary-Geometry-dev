import IGBlueprint.Lib.N21_1PairDetChain
import IGBlueprint.Lib.N21_1PairTerminalVariation

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

namespace DetPrefixChain

variable {q μ : ℝ} {a : CircleWord} {B : Angle} {z : RawState a} {H : ℝ≥0}
variable (D : DetPrefixChain q μ a B z H)

theorem openPath_spread_nonincreasing {i j : a.Idx} (hij : i ≤ j) :
    AntitoneOn (fun t => liftedForce a D.openPath j t-liftedForce a D.openPath i t) (Iio D.clock) := by
  intro s hs t ht hst
  obtain ⟨n,hn⟩ := D.exists_clock_above ht
  have h₁ := rawPrefix_spread_nonincreasing (D.through n) (D.frozen n) hij hst hn.le
  have h₂ (u : ℝ≥0) (hu : u ≤ t) (k : a.Idx) :
      liftedForce a D.openPath k u=liftedForce a (D.X n) k u := by
    unfold liftedForce
    rw [(D.openPath_agrees n u (hu.trans hn.le)).2]
  rw [← h₂ t le_rfl j,← h₂ t le_rfl i,← h₂ s hst j,← h₂ s hst i] at h₁
  exact h₁

theorem openPath_spread_limit (i j : a.Idx) :
    ∃ d : ℝ, Tendsto (fun t => liftedForce a D.openPath j t-liftedForce a D.openPath i t)
      (𝓝[<] D.clock) (𝓝 d) := by
  let f (t : ℝ≥0) := liftedForce a D.openPath j t-liftedForce a D.openPath i t
  have hbound (t : ℝ≥0) (ht : t < D.clock) : f t∈Icc (-2*π) (2*π) := by
    have ho := (ordered_cut_iff a D.openPath t).1 (D.openPath_prefix t ht t le_rfl).1
    have h₁ := ho.2 i
    have h₂ := ho.2 j
    unfold f liftedForce Radial.gap at *
    exact ⟨by linarith [h₁.2,h₂.1],by linarith [h₁.1,h₂.2]⟩
  rcases le_total i j with h|h
  · have ha : AntitoneOn f (Iio D.clock) := D.openPath_spread_nonincreasing h
    have hb : BddBelow (f '' Iio D.clock) := by
      refine ⟨-2*π,fun u hu => ?_⟩
      obtain ⟨t,ht,rfl⟩ := hu
      exact (hbound t ht).1
    exact ⟨_,ha.tendsto_nhdsLT hb⟩
  · have ha : MonotoneOn f (Iio D.clock) := fun s hs t ht hst => by
      have hh := D.openPath_spread_nonincreasing h hs ht hst
      dsimp [f]
      linarith
    have hb : BddAbove (f '' Iio D.clock) := by
      refine ⟨2*π,fun u hu => ?_⟩
      obtain ⟨t,ht,rfl⟩ := hu
      exact (hbound t ht).2
    exact ⟨_,ha.tendsto_nhdsLT hb⟩

theorem openPath_force_limit_of_noncritical (hB : Continuous B) (hρ : a.total≠-2) (i : a.Idx) :
    ∃ v : ℝ, Tendsto (liftedForce a D.openPath i) (𝓝[<] D.clock) (𝓝 v) := by
  let E (t : ℝ≥0) :=
    (∑ j : a.Idx,(a.ρ j/2)*(liftedForce a D.openPath j t-liftedForce a D.openPath i t))-
    (z.1+Real.sqrt q*B t+q*μ*t+(∑ j : a.Idx,(a.ρ j/2)*(z.2 j+a.offset j)))
  let c := 1+a.total/2
  have hc : c≠0 := fun h => hρ (by dsimp [c] at h; linarith)
  have he (j : a.Idx) := D.openPath_spread_limit i j
  choose v hv using he
  have hE₁ : Tendsto (fun t => ∑ j : a.Idx,(a.ρ j/2)*(liftedForce a D.openPath j t-liftedForce a D.openPath i t))
      (𝓝[<] D.clock) (𝓝 (∑ j : a.Idx,(a.ρ j/2)*v j)) :=
    tendsto_finset_sum _ fun j _ => tendsto_const_nhds.mul (hv j)
  have hE₂ : Tendsto (fun t : ℝ≥0 => z.1+Real.sqrt q*B t+q*μ*t+
      ∑ j : a.Idx,(a.ρ j/2)*(z.2 j+a.offset j)) (𝓝[<] D.clock)
      (𝓝 (z.1+Real.sqrt q*B D.clock+q*μ*D.clock+
      ∑ j : a.Idx,(a.ρ j/2)*(z.2 j+a.offset j))) :=
    (((tendsto_const_nhds.add (tendsto_const_nhds.mul (hB.continuousAt.tendsto.mono_left nhdsWithin_le_nhds))).add
      (tendsto_const_nhds.mul (NNReal.continuous_coe.continuousAt.tendsto.mono_left nhdsWithin_le_nhds))).add
      tendsto_const_nhds)
  have hEt := hE₁.sub hE₂
  apply exists_affine_force_limit hc D.clock_pos
    (V := liftedForce a D.openPath i) (G := D.openPath.gap a i) (E := E)
  · apply ContinuousOn.add
    · exact fun t ht => (D.openPath_V_continuousAt i.val ht).continuousWithinAt
    · exact continuousOn_const
  · exact hEt
  · intro t ht
    rw [rawPrefix_affine_gap (D.openPath_prefix t ht).through le_rfl i]
    dsimp [E,c]
    ring
  · intro t ht
    exact ((ordered_cut_iff a D.openPath t).1 (D.openPath_prefix t ht t le_rfl).1).2 i
  · intro s t hst ht
    have hsi := D.openPath_cot_integrable i (hst.trans_lt ht)
    have hti := D.openPath_cot_integrable i ht
    have hsplit := intervalIntegral.integral_interval_sub_left hti hsi
    have hs := ((D.openPath_prefix s (hst.trans_lt ht) s le_rfl).2.2.1 i).2
    have ht' := ((D.openPath_prefix t ht t le_rfl).2.2.1 i).2
    unfold liftedForce
    rw [hs,ht']
    change cotInt (D.openPath.gap a i) t-cotInt (D.openPath.gap a i) s=
      ∫ r in (s:ℝ)..t,Real.cot (D.openPath.gap a i r.toNNReal/2) at hsplit
    linarith

theorem openPath_driver_limit_of_noncritical (hB : Continuous B) (hρ : a.total≠-2) :
    ∃ w : ℝ, Tendsto D.openPath.W (𝓝[<] D.clock) (𝓝 w) := by
  have he (i : a.Idx) := D.openPath_force_limit_of_noncritical hB hρ i
  choose v hv using he
  let W (t : ℝ≥0) := z.1+Real.sqrt q*B t+q*μ*t+
    (∑ j : a.Idx,(a.ρ j/2)*(z.2 j+a.offset j))-
    ∑ j : a.Idx,(a.ρ j/2)*liftedForce a D.openPath j t
  have hlim : Tendsto W (𝓝[<] D.clock)
      (𝓝 (z.1+Real.sqrt q*B D.clock+q*μ*D.clock+
      (∑ j : a.Idx,(a.ρ j/2)*(z.2 j+a.offset j))-
      ∑ j : a.Idx,(a.ρ j/2)*v j)) :=
    ((((tendsto_const_nhds.add (tendsto_const_nhds.mul (hB.continuousAt.tendsto.mono_left nhdsWithin_le_nhds))).add
      (tendsto_const_nhds.mul (NNReal.continuous_coe.continuousAt.tendsto.mono_left nhdsWithin_le_nhds))).add
      tendsto_const_nhds).sub (tendsto_finset_sum _ fun j _ => tendsto_const_nhds.mul (hv j)))
  refine ⟨_,hlim.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin (s := Iio D.clock)] with t ht
  have hh := rawPrefix_affine_driver (D.openPath_prefix t ht).through le_rfl
  dsimp [W]
  linarith

/-- For a noncritical total force weight every open coherent chain
has bounded absolute velocity primitives and hence a continuous
terminal closure. -/
theorem openPath_noncritical_abs_bound (hB : Continuous B) (hρ : a.total≠-2) (i : a.Idx) :
    ∃ C : ℝ,∀ t < D.clock,(∫ r in (0:ℝ)..t,|Real.cot (D.openPath.gap a i r.toNNReal/2)|) ≤ C := by
  obtain ⟨v,hv⟩ := D.openPath_force_limit_of_noncritical hB hρ i
  obtain ⟨w,hw⟩ := D.openPath_driver_limit_of_noncritical hB hρ
  have hgap : Tendsto (D.openPath.gap a i) (𝓝[<] D.clock) (𝓝 (v-w)) := hv.sub hw
  have hv' : Tendsto (D.openPath.V i.val) (𝓝[<] D.clock) (𝓝 (v-a.offset i)) := by
    have hh := hv.sub (tendsto_const_nhds : Tendsto (fun _ : ℝ≥0 => a.offset i) (𝓝[<] D.clock) (𝓝 (a.offset i)))
    exact hh.congr' (Eventually.of_forall fun t => by unfold liftedForce; ring)
  exact abs_cot_bound_of_terminal_limits D.clock_pos hgap hv'
    (fun t ht => D.openPath_cot_integrable i ht)
    (fun t ht => ((D.openPath_prefix t ht t le_rfl).2.2.1 i).1)
    (fun t ht => by
      have h0 := ((D.openPath_prefix 0 D.clock_pos 0 le_rfl).2.2.1 i).2
      simp only [cotInt,NNReal.coe_zero,intervalIntegral.integral_same,add_zero] at h0
      rw [h0]
      exact ((D.openPath_prefix t ht t le_rfl).2.2.1 i).2)

end DetPrefixChain

end IGBlueprint.Lib.N21_1Pair
