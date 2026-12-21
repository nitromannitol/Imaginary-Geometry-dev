import IGBlueprint.Lib.N4_1ActualLocalChart
import IGBlueprint.Lib.N4_1ActualUpperPDE
import IGBlueprint.Lib.N4_1CompositeSymmetry
import IGBlueprint.Lib.N4_1FlowReflection
import IGBlueprint.Lib.N4_1ItoNormalize
import IGBlueprint.Lib.N4_1JointHolomorphic
import IGBlueprint.Lib.N4_1LowerPDE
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
  first : ContinuousOn (fun p => d p.1 p.2) O
  second : ContinuousOn (fun p => h p.1 p.2) O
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
    (continuousOn_iUnion_iff_of_isOpen hopen).2 (fun t => (ho t).first),
    (continuousOn_iUnion_iff_of_isOpen hopen).2 (fun t => (ho t).second),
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
  refine ⟨hU ▸ (isOpen_Ioo.prod hO).preimage hΨ,?_,?_,?_,?_,?_,?_,?_⟩
  · exact ((Complex.continuous_re.comp_continuousOn (hfc.comp hΨ.continuousOn hΨU)).sub continuousOn_const).div_const k
  · exact (Complex.continuous_re.comp_continuousOn (hV.comp hΨ.continuousOn hΨU)).div_const k
  · exact Complex.continuous_re.comp_continuousOn (h₁.comp hΨ.continuousOn hΨU)
  · exact (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn (h₂.comp hΨ.continuousOn hΨU))).div_const 2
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

/-! The actual passive-retargeted and obstacle-removed chart has
a protected open space-time region along the normalized driver.
Each local rectangle uses the moving real endpoints of the cap. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric
open scoped NNReal ENNReal ComplexConjugate
open InteractingSLE QuantumZipper ConformalImage Zhan.Retarget
namespace IGBlueprint.Lib.N4_1

set_option maxHeartbeats 700000 in
theorem actual_scaled_open_region {W V U : ℝ → ℝ} (hW : Continuous W) (hV : Continuous V) (hV0 : V 0=0) (hU : Continuous U)
    {a l r : ℝ} (hlr : l<r) (hra : r<a) {vk : ℝ≥0 → ℝ} {T S : ℝ≥0} (hTS : T<S)
    (hP : PullData (fun t => W t) vk a (S : ℝ≥0∞))
    (hVeq : ∀ s ∈ Icc 0 (clk (rate a (fun t => W t) vk) T), V s=newDrv a (fun t => W t) vk s.toNNReal)
    (hhullT : fwdHull V (clk (rate a (fun t => W t) vk) T)=Sec7.targetChange a '' fwdHull W T)
    {uL uR uA vL vR : ℝ → ℂ}
    (huL : IsForwardSol W (l : ℂ) T uL) (huR : IsForwardSol W (r : ℂ) T uR) (huA : IsForwardSol W (a : ℂ) T uA)
    (hvL : IsForwardSol V (Sec7.targetChangeReal a l : ℂ) (clk (rate a (fun t => W t) vk) T) vL)
    (hvR : IsForwardSol V (Sec7.targetChangeReal a r : ℂ) (clk (rate a (fun t => W t) vk) T) vR)
    {K : Set ℂ} (hK : IsHPHull K) {φ : ℂ → ℂ} (hφ : IsMapOut K φ)
    (hd : Disjoint (closure K) (closure (fwdHull V (clk (rate a (fun t => W t) vk) T))))
    {s : ℝ → ℝ} (hs : ContinuousOn s (Icc 0 (clk (rate a (fun t => W t) vk) T)))
    (hs0 : s 0=0) (hsm : StrictMonoOn s (Icc 0 (clk (rate a (fun t => W t) vk) T)))
    (hspos : ∀ u ∈ Icc 0 (clk (rate a (fun t => W t) vk) T), 0 ≤ s u)
    (hhull : ∀ u ∈ Icc 0 (clk (rate a (fun t => W t) vk) T), fwdHull U (s u)=φ '' fwdHull V u)
    (heq : ∀ u ∈ Icc 0 (clk (rate a (fun t => W t) vk) T), ∀ z ∈ H \ (K ∪ fwdHull V u),
      gmap U (s u) (φ z)=mapOut (obstacle V K u) (gmap V u z))
    {δ : ℝ} (hδ : 0<δ)
    (hclear : ∀ u ∈ Icc 0 (clk (rate a (fun t => W t) vk) T),
      ∀ y ∈ Icc (fwdMap V u (Sec7.targetChangeReal a l)).re (fwdMap V u (Sec7.targetChangeReal a r)).re,
      ∀ z ∈ closure (fwdMap V u '' K), δ≤‖z-(y : ℂ)‖)
    (hw : ∀ t ∈ Icc 0 (T:ℝ), W t∈Icc (gmap W t l).re (gmap W t r).re)
    {X : ℝ → ℝ} (hX : ∀ t ∈ Icc 0 (T:ℝ), X t∈Icc (gmap W t l).re (gmap W t r).re)
    {k : ℝ} (hk : 0<k) (y : ℝ) :
    let C := clk (rate a (fun t => W t) vk)
    let F := fun t => reflectMapOut (mapOut (obstacle V K (C t))) ∘ mobC a (fun t => W t) vk t
    (∀ t∈Icc 0 (T:ℝ), F t (W t : ℂ)=(U (s (C t)) : ℂ) ∧
      0<(deriv (F t) (W t)).re ∧ deriv (F t) (W t)=((deriv (F t) (W t)).re : ℂ)) →
    (∀ t∈Ioo 0 (T:ℝ), HasDerivAt (s ∘ C) ((deriv (F t) (W t)).re^2) t) →
    let τ := fun t : ℝ≥0 => ((min t T:ℝ≥0):ℝ)
    let f := fun t x => ((F (τ t) (k*x : ℝ)).re-y)/k
    let d := fun t x => (deriv (F (τ t)) (k*x : ℝ)).re
    let h := fun t x => k*(deriv (deriv (F (τ t))) (k*x : ℝ)).re/2
    let j := fun t x => k^2*(deriv (deriv (deriv (F (τ t)))) (k*x : ℝ)).re/2
    let v := fun p : ℝ≥0 × ℝ => (chartVelocity (F (τ p.1)) (W (τ p.1)) (k*p.2 : ℝ)).re/k
    ∃ O, RealChartRegion T f d h j v O ∧ ∀ t∈Icc 0 T, (t,X (τ t)/k)∈O := by
  intro C F hdr hclock τ f d h j v
  apply exists_open_chart_region
  intro t ht
  have ht' : (t:ℝ)∈Icc 0 (T:ℝ) := ⟨t.coe_nonneg,NNReal.coe_le_coe.2 ht.2⟩
  obtain ⟨ε,hε,η,hη,hO,hconv,hint,hhol,hFc,hFd,hFdd,hcl⟩ :=
    actual_local_composite_chart hW hV hV0 hU hlr hra hTS hP hVeq hhullT huL huR huA hvL hvR
      hK hφ hd hs hspos hhull heq hδ hclear ht.2
  let O := thickening η (Complex.ofReal '' Icc (gmap W t l).re (gmap W t r).re)
  let A := Icc (0:ℝ) T ∩ closedBall (t:ℝ) ε
  have hwMem : (W t:ℂ)∈O := hint ⟨W t,hw _ ht',rfl⟩
  have hxMem : (X t:ℂ)∈O := hint ⟨X t,hX _ ht',rfl⟩
  have hWc := Complex.continuous_ofReal.comp hW
  obtain ⟨e,he,he'⟩ := Metric.mem_nhds_iff.1 (hWc.continuousAt.preimage_mem_nhds (hO.mem_nhds hwMem))
  let E := min (ε/2) (e/2)
  have hE : 0<E := lt_min (half_pos hε) (half_pos he)
  let a₀ := (t:ℝ)-E
  let b₀ := (t:ℝ)+E
  let R := Icc (max 0 a₀) (min (T:ℝ) b₀)
  have htR : (t:ℝ)∈R := ⟨max_le t.coe_nonneg (by dsimp [a₀];linarith),
    le_min ht'.2 (by dsimp [b₀];linarith)⟩
  have hR (u : ℝ) (hu : u∈R) : |u-t|≤E := by
    rw [abs_le]
    exact ⟨by linarith [le_max_right 0 a₀,hu.1],by linarith [min_le_right (T:ℝ) b₀,hu.2]⟩
  have hsub : R⊆A := by
    intro u hu
    refine ⟨⟨(le_max_left _ _).trans hu.1,hu.2.trans (min_le_left _ _)⟩,?_⟩
    rw [mem_closedBall,Real.dist_eq]
    exact (hR u hu).trans ((min_le_left _ _).trans (half_le_self hε.le))
  have hwO (u : ℝ) (hu : u∈R) : (W u:ℂ)∈O := by
    apply he'
    rw [mem_ball,Real.dist_eq]
    exact (hR u hu).trans_lt ((min_le_right _ _).trans_lt (half_lt_self he))
  have hsub' : R⊆Icc 0 (T:ℝ) := hsub.trans inter_subset_left
  have hI : Ioo (max 0 a₀) (min (T:ℝ) b₀)⊆Ioo 0 (T:ℝ) := fun u hu =>
    ⟨(le_max_left _ _).trans_lt hu.1,hu.2.trans_le (min_le_left _ _)⟩
  have hI' : Ioo (max 0 a₀) (min (T:ℝ) b₀)⊆A := Ioo_subset_Icc_self.trans hsub
  have hpde (u : ℝ) (hu : u∈Ioo (max 0 a₀) (min (T:ℝ) b₀)) (z : ℂ) (hz : z∈O) (hn : z.im≠0) :
      HasDerivAt (fun v => F v z)
        (2*deriv (F u) (W u)^2/(F u z-F u (W u))-2*deriv (F u) z/(z-W u)) u := by
    have hdriver := hdr u (Ioo_subset_Icc_self (hI hu))
    have hreal : (deriv (F u) (W u)).im=0 := by rw [hdriver.2.2,ofReal_im]
    have hupper (z : ℂ) (hz : z∈O) (hzi : 0<z.im) :=
      actual_upper_pde hW hV hU hTS hP hVeq hhullT hφ (hd.mono subset_closure subset_closure)
        hs hs0 hsm hhull heq isOpen_Ioo hI hO hconv (f := F) (fun _ _ _ _ => rfl)
        (fun u hu => (hhol u (hI' hu)).1) (hFd.mono (prod_mono hI' subset_rfl))
        (fun u hu => hcl u (hI' hu)) hu ⟨hz,hzi⟩ hdriver.1 (hclock u (hI hu)) hreal
    rcases lt_or_gt_of_ne hn with hn'|hp
    · exact lower_pde_of_reflection isOpen_Ioo hO (fun z hz => conj_mem_real_thickening hz)
        (fun u hu => (hhol u (hI' hu)).1)
        (fun u hu z hz hzi => composite_chart_conj_off hP.pos _ _ _ _ hzi)
        hu hdriver.1 hreal hupper hz hn'
    · exact hupper z hz hp
  let P := {p : ℝ≥0 × ℝ | τ p.1∈Ioo a₀ b₀ ∧ ((k*p.2:ℝ):ℂ)∈O}
  refine ⟨P,?_,?_⟩
  · have hτ : τ t=t := by dsimp only [τ];rw [min_eq_left ht.2]
    refine ⟨?_,?_⟩
    · change τ t∈Ioo a₀ b₀
      rw [hτ]
      exact ⟨by dsimp [a₀];linarith,by dsimp [b₀];linarith⟩
    · change ((k*(X (τ t)/k):ℝ):ℂ)∈O
      rw [mul_div_cancel₀ _ hk.ne',hτ]
      exact hxMem
  · exact scaled_chart_region hO hconv hk y hW hwO
      (fun u hu => (hhol u (hsub hu)).1) (fun u hu => (hhol u (hsub hu)).2)
      (fun u hu => by rw [(hdr u (hsub' hu)).2.2]; exact ofReal_ne_zero.mpr (hdr u (hsub' hu)).2.1.ne')
      (hFc.mono (prod_mono hsub subset_rfl)) hpde (htR.1.trans htR.2)

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.actual_scaled_open_region
