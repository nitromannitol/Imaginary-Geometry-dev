import IGBlueprint.Lib.N4_1ActualLocalChart
import IGBlueprint.Lib.N4_1ActualUpperPDE
import IGBlueprint.Lib.N4_1LowerPDE
import IGBlueprint.Lib.N4_1CompositeSymmetry
import IGBlueprint.Lib.N4_1ScaledLocalRegion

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
