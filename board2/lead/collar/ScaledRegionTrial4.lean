import IGBlueprint.Lib.N4_1FlowReflection
import IGBlueprint.Lib.N4_1ItoNormalize
import IGBlueprint.Lib.N4_1JointHolomorphic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.Instances.NNReal.Lemmas

/-! A collection of local open chart regions around the graph
combines into a single open region. All derivative identities
are local and the continuous functions agree on overlaps. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped NNReal
namespace IGBlueprint.Lib.N4_1

structure RealChartRegion (T : ℝ≥0) (f d h j : ℝ≥0 → ℝ → ℝ) (V : ℝ≥0 × ℝ → ℝ)
    (O : Set (ℝ≥0 × ℝ)) : Prop where
  opened : IsOpen O
  value : ContinuousOn (fun p => f p.1 p.2) O
  velocity : ContinuousOn V O
  third : ContinuousOn (fun p => j p.1 p.2) O
  spatial : ∀ p∈O, HasDerivAt (f p.1) (d p.1 p.2) p.2 ∧
    HasDerivAt (d p.1) (2*h p.1 p.2) p.2 ∧ HasDerivAt (h p.1) (j p.1 p.2) p.2
  temporal : ∀ r : ℝ, 0<r → r<T → ∀ x, (r.toNNReal,x)∈O →
    HasDerivAt (fun t : ℝ => f t.toNNReal x) (V (r.toNNReal,x)) r

theorem exists_open_chart_region {T : ℝ≥0} {X : ℝ≥0 → ℝ}
    {f d h j : ℝ≥0 → ℝ → ℝ} {V : ℝ≥0 × ℝ → ℝ}
    (hlocal : ∀ t∈Icc 0 T, ∃ O, (t,X t)∈O ∧ RealChartRegion T f d h j V O) :
    ∃ O, RealChartRegion T f d h j V O ∧ ∀ t∈Icc 0 T, (t,X t)∈O := by
  classical
  let J := Icc (0:ℝ≥0) T
  let A (t : J) := Classical.choose (hlocal t t.2)
  have hA (t : J) := Classical.choose_spec (hlocal t t.2)
  let O := ⋃ t : J, A t
  have ho (t : J) : RealChartRegion T f d h j V (A t) := (hA t).2
  have hopen (t : J) := (ho t).opened
  refine ⟨O,⟨isOpen_iUnion hopen,
    (continuousOn_iUnion_iff_of_isOpen hopen).2 (fun t => (ho t).value),
    (continuousOn_iUnion_iff_of_isOpen hopen).2 (fun t => (ho t).velocity),
    (continuousOn_iUnion_iff_of_isOpen hopen).2 (fun t => (ho t).third),?_,?_⟩,?_⟩
  · intro p hp
    obtain ⟨t,ht⟩ := mem_iUnion.1 hp
    exact (ho t).spatial p ht
  · intro r hr hrT x hx
    obtain ⟨t,ht⟩ := mem_iUnion.1 hx
    exact (ho t).temporal r hr hrT x ht
  · intro t ht
    exact mem_iUnion.2 ⟨⟨t,ht⟩,(hA ⟨t,ht⟩).1⟩

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.exists_open_chart_region

/-! Joint analytic derivatives and chart velocity on an arbitrary
compact local time interval. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace IGBlueprint.Lib.N4_1

theorem continuousOn_local_velocity {a b : ℝ} {O : Set ℂ} {f : ℝ → ℂ → ℂ} {w : ℝ → ℝ}
    (ho : IsOpen O) (hc : Convex ℝ O)
    (hw : ContinuousOn w (Icc a b)) (hwO : ∀ t ∈ Icc a b, (w t : ℂ) ∈ O)
    (hf : ∀ t ∈ Icc a b, DifferentiableOn ℂ (f t) O)
    (hi : ∀ t ∈ Icc a b, InjOn (f t) O) (ha : ∀ t ∈ Icc a b, deriv (f t) (w t) ≠ 0)
    (h₁ : ContinuousOn (fun p : ℝ × ℂ => deriv (f p.1) p.2) (Icc a b ×ˢ O))
    (h₂ : ContinuousOn (fun p : ℝ × ℂ => deriv (deriv (f p.1)) p.2) (Icc a b ×ˢ O)) :
    ContinuousOn (fun p : ℝ × ℂ => chartVelocity (f p.1) (w p.1) p.2) (Icc a b ×ˢ O) := by
  let F := fun t => f (t+a)
  let W := fun t => w (t+a)
  have hsub (t : ℝ) (ht : t∈Icc 0 (b-a)) : t+a∈Icc a b :=
    ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hmap : MapsTo (fun p : ℝ × ℂ => (p.1+a,p.2)) (Icc 0 (b-a) ×ˢ O) (Icc a b ×ˢ O) :=
    fun p hp => ⟨hsub _ hp.1,hp.2⟩
  have hcont : ContinuousOn (fun p : ℝ × ℂ => (p.1+a,p.2)) (Icc 0 (b-a) ×ˢ O) :=
    ((continuous_fst.add continuous_const).prodMk continuous_snd).continuousOn
  have hv := velocity_on_slab ho hc (w := W) (f := F)
    (hw.comp (continuous_id.add continuous_const).continuousOn hsub)
    (fun t ht => hwO _ (hsub t ht)) (fun t ht => hf _ (hsub t ht))
    (fun t ht => hi _ (hsub t ht)) (fun t ht => ha _ (hsub t ht))
    (h₁.comp hcont hmap) (h₂.comp hcont hmap)
  have hm : MapsTo (fun p : ℝ × ℂ => (p.1-a,p.2)) (Icc a b ×ˢ O) (Icc 0 (b-a) ×ˢ O) :=
    fun p hp => ⟨⟨by linarith [hp.1.1],by linarith [hp.1.2]⟩,hp.2⟩
  have h := hv.comp ((continuous_fst.sub continuous_const).prodMk continuous_snd).continuousOn hm
  simpa [F,W,Function.comp_def] using h

theorem continuousOn_third_deriv_family {J : Set ℝ} (hJ : IsCompact J) {O : Set ℂ} (hO : IsOpen O)
    {f : ℝ → ℂ → ℂ} (hf : ∀ t∈J, DifferentiableOn ℂ (f t) O)
    (hc : ContinuousOn (fun p : ℝ × ℂ => f p.1 p.2) (J ×ˢ O)) :
    ContinuousOn (fun p : ℝ × ℂ => deriv (deriv (deriv (f p.1))) p.2) (J ×ˢ O) :=
  continuousOn_deriv_family hJ hO (fun t ht => ((hf t ht).deriv hO).deriv hO)
    (continuousOn_second_deriv_family hJ hO hf hc)

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.continuousOn_local_velocity
#print axioms IGBlueprint.Lib.N4_1.continuousOn_third_deriv_family

/-! The nonsingular chart velocity identifies the time derivative
on any protected compact local time interval. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
namespace IGBlueprint.Lib.N4_1

theorem reflected_derivative_interval {a b : ℝ} (hab : a≤b) {O : Set ℂ} (hO : IsOpen O)
    {f R : ℝ → ℂ → ℂ} (hf : ∀ t∈Icc a b, ContinuousOn (f t) O)
    (hfc : ContinuousOn (fun p : ℝ × ℂ => f p.1 p.2) (Icc a b ×ˢ O))
    (hR : ContinuousOn (fun p : ℝ × ℂ => R p.1 p.2) (Icc a b ×ˢ O))
    (hpde : ∀ t∈Ioo a b, ∀ z∈O, z.im≠0 → HasDerivAt (fun u => f u z) (R t z) t) :
    ∀ t∈Ioo a b, ∀ z∈O, HasDerivAt (fun u => f u z) (R t z) t := by
  let F := fun t => f (t+a)
  let V := fun t => R (t+a)
  have hsub (t : ℝ) (ht : t∈Icc 0 (b-a)) : t+a∈Icc a b :=
    ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hmap : MapsTo (fun p : ℝ × ℂ => (p.1+a,p.2)) (Icc 0 (b-a) ×ˢ O) (Icc a b ×ˢ O) :=
    fun p hp => ⟨hsub _ hp.1,hp.2⟩
  have hV : ContinuousOn (fun p : ℝ × ℂ => V p.1 p.2) (Icc 0 (b-a) ×ˢ O) :=
    hR.comp ((continuous_fst.add continuous_const).prodMk continuous_snd).continuousOn hmap
  have hFc : ContinuousOn (fun p : ℝ × ℂ => F p.1 p.2) (Icc 0 (b-a) ×ˢ O) :=
    hfc.comp ((continuous_fst.add continuous_const).prodMk continuous_snd).continuousOn hmap
  have he (t : ℝ) (ht : t∈Icc 0 (b-a)) (z : ℂ) (hz : z∈O) (hn : z.im≠0) :
      F t z=F 0 z+∫ u in (0:ℝ)..t,V u z := by
    have hm : MapsTo (fun u : ℝ => (u,z)) (Icc 0 t) (Icc 0 (b-a) ×ˢ O) :=
      fun u hu => ⟨⟨hu.1,hu.2.trans ht.2⟩,hz⟩
    have h₁ := hFc.comp (continuous_id.prodMk continuous_const).continuousOn hm
    have h₂ := hV.comp (continuous_id.prodMk continuous_const).continuousOn hm
    have hD (u : ℝ) (hu : u∈Ioo 0 t) : HasDerivAt (fun r => F r z) (V u z) u := by
      have h := hpde (u+a) ⟨by linarith [hu.1],by linarith [hu.2,ht.2]⟩ z hz hn
      have h' := h.scomp u ((hasDerivAt_id' u).add_const a)
      simpa [F,V,Function.comp_def] using h'
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 h₁ hD
      (h₂.intervalIntegrable_of_Icc (μ := volume) ht.1)
    change _ = F t z-F 0 z at hi
    rw [hi]
    abel
  have h := reflected_time hO (sub_nonneg.2 hab) (fun t ht => hf _ (hsub t ht)) hV he
  intro t ht z hz
  have ht' : t-a∈Ioo 0 (b-a) := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hd := (h z hz).2 (t-a) ht'
  have hh := hd.scomp t ((hasDerivAt_id' t).sub_const a)
  simpa [F,V,Function.comp_def] using hh

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.reflected_derivative_interval

/-! Rescale the protected local complex chart at unit Brownian
variance and freeze it after the stopped old capacity. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex
open scoped NNReal
namespace IGBlueprint.Lib.N4_1

set_option maxHeartbeats 300000 in
theorem scaled_chart_region {T : ℝ≥0} {a b : ℝ} {O : Set ℂ} (hO : IsOpen O)
    (hconv : Convex ℝ O) {k : ℝ} (hk : 0<k) (y : ℝ)
    {f : ℝ → ℂ → ℂ} {w : ℝ → ℝ}
    (hw : Continuous w)
    (hwO : ∀ t ∈ Icc (max 0 a) (min (T:ℝ) b), (w t : ℂ)∈O)
    (hf : ∀ t ∈ Icc (max 0 a) (min (T:ℝ) b), DifferentiableOn ℂ (f t) O)
    (hi : ∀ t ∈ Icc (max 0 a) (min (T:ℝ) b), InjOn (f t) O)
    (ha : ∀ t ∈ Icc (max 0 a) (min (T:ℝ) b), deriv (f t) (w t)≠0)
    (hfc : ContinuousOn (fun p : ℝ × ℂ => f p.1 p.2) (Icc (max 0 a) (min (T:ℝ) b) ×ˢ O))
    (hpde : ∀ t∈Ioo (max 0 a) (min (T:ℝ) b), ∀ z∈O, z.im≠0 →
      HasDerivAt (fun u => f u z)
        (2*deriv (f t) (w t)^2/(f t z-f t (w t))-2*deriv (f t) z/(z-w t)) t)
    (hab : max 0 a ≤ min (T:ℝ) b) :
    let τ := fun t : ℝ≥0 => ((min t T:ℝ≥0):ℝ)
    let F := fun t x => ((f (τ t) (k*x : ℝ)).re-y)/k
    let D := fun t x => (deriv (f (τ t)) (k*x : ℝ)).re
    let H := fun t x => k*(deriv (deriv (f (τ t))) (k*x : ℝ)).re/2
    let J := fun t x => k^2*(deriv (deriv (deriv (f (τ t)))) (k*x : ℝ)).re/2
    let V := fun p : ℝ≥0 × ℝ => (chartVelocity (f (τ p.1)) (w (τ p.1)) (k*p.2 : ℝ)).re/k
    let U := {p : ℝ≥0 × ℝ | τ p.1 ∈ Ioo a b ∧ ((k*p.2:ℝ):ℂ)∈O}
    RealChartRegion T F D H J V U := by
  intro τ F D H J V U
  let R := Icc (max 0 a) (min (T:ℝ) b)
  let Ψ := fun p : ℝ≥0 × ℝ => (τ p.1,((k*p.2:ℝ):ℂ))
  have hτ : Continuous τ := NNReal.continuous_coe.comp (continuous_id.min continuous_const)
  have hΨ : Continuous Ψ := (hτ.comp continuous_fst).prodMk
    (Complex.continuous_ofReal.comp (continuous_const.mul continuous_snd))
  have hU : U = Ψ ⁻¹' (Ioo a b ×ˢ O) := rfl
  have hΨU : MapsTo Ψ U (R ×ˢ O) := by
    intro p hp
    change τ p.1 ∈ Ioo a b ∧ ((k*p.2:ℝ):ℂ)∈O at hp
    exact ⟨⟨max_le (min p.1 T).coe_nonneg hp.1.1.le,
      le_min (NNReal.coe_le_coe.2 (min_le_right _ _)) hp.1.2.le⟩,hp.2⟩
  have h₁ := continuousOn_deriv_family (J := R) isCompact_Icc hO hf hfc
  have h₂ := continuousOn_second_deriv_family (J := R) isCompact_Icc hO hf hfc
  have h₃ := continuousOn_third_deriv_family (J := R) isCompact_Icc hO hf hfc
  have hV := continuousOn_local_velocity hO hconv hw.continuousOn hwO hf hi ha h₁ h₂
  have hpde' (t : ℝ) (ht : t∈Ioo (max 0 a) (min (T:ℝ) b)) (z : ℂ) (hz : z∈O) (hn : z.im≠0) :
      HasDerivAt (fun u => f u z) (chartVelocity (f t) (w t) z) t := by
    have hti := Ioo_subset_Icc_self ht
    have hne : (w t:ℂ)≠z := fun he => hn (by rw [← he]; simp)
    rw [chartVelocity_off hne (fun e => hne (hi t hti (hwO t hti) hz e))]
    exact hpde t ht z hz hn
  have htime := reflected_derivative_interval hab hO (fun t ht => (hf t ht).continuousOn) hfc hV hpde'
  refine ⟨hU ▸ (isOpen_Ioo.prod hO).preimage hΨ,?_,?_,?_,?_,?_⟩
  · exact ((Complex.continuous_re.comp_continuousOn (hfc.comp hΨ.continuousOn hΨU)).sub continuousOn_const).div_const k
  · exact (Complex.continuous_re.comp_continuousOn (hV.comp hΨ.continuousOn hΨU)).div_const k
  · exact (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn (h₃.comp hΨ.continuousOn hΨU))).div_const 2
  · intro p hp
    exact scaled_slice_derivatives hO (hf _ (hΨU hp).1) hk y p.2 (hΨU hp).2
  · intro r hr hrT x hx
    change τ r.toNNReal ∈ Ioo a b ∧ ((k*x:ℝ):ℂ)∈O at hx
    have hτr : τ r.toNNReal=r := by
      dsimp only [τ]
      rw [min_eq_left (Real.toNNReal_le_iff_le_coe.2 hrT.le),Real.coe_toNNReal _ hr.le]
    rw [hτr] at hx
    have hr' : r ∈ Ioo (max 0 a) (min (T:ℝ) b) := ⟨max_lt hr hx.1.1,lt_min hrT hx.1.2⟩
    have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt r (htime r hr' _ hx.2)
    have he := (h.sub_const y).div_const k
    have he' : HasDerivAt (fun t : ℝ => F t.toNNReal x) ((chartVelocity (f r) (w r) (k*x : ℝ)).re/k) r := by
      refine he.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hr hrT] with t ht
      have hτt : τ t.toNNReal=t := by
        dsimp only [τ]
        rw [min_eq_left (Real.toNNReal_le_iff_le_coe.2 ht.2.le),Real.coe_toNNReal _ ht.1.le]
      simp only [F,hτt]
      rfl
    simpa only [V,hτr] using he'

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.scaled_chart_region
