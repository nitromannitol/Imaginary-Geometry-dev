import IGBlueprint.Lib.N3_2ZhanRawParameter
import InteractingSLE.Spec.ZhanGT4.MTildeFrozen

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric
open InteractingSLE.ZhanGT4
open QuantumZipper (fwdMap)
namespace IGBlueprint.Lib.N3_2

/-- The actual own conformal-map derivative jets are jointly continuous
on each protected box, by iterating the native holomorphic family
Cauchy formula. -/
theorem own_parameter_joint_iterDeriv {W W' a : ℝ→ℝ} {K : Set ℂ} {φ : ℂ→ℂ} {T : ℝ}
    (h : OwnData W K φ T a W') {b c y r : ℝ} (hJ : Icc b c⊆Icc 0 T)
    (hdisj : ∀ t∈Icc b c,Disjoint (ball (y:ℂ) (2*r)) ((fun z=>fwdMap W t z+W t) '' K)) (j : ℕ) :
    (∀ t∈Icc b c,DifferentiableOn ℂ (deriv^[j] (ownExt W W' a φ t)) (ball (y:ℂ) r)) ∧
      ContinuousOn (fun p : ℝ×ℂ=>deriv^[j] (ownExt W W' a φ p.1) p.2) (Icc b c×ˢball (y:ℂ) r) := by
  induction j with
  | zero => exact ⟨fun t ht=>(h.box_props hJ hdisj ht).1,h.continuousOn_box hJ hdisj⟩
  | succ j ih =>
    refine ⟨fun t ht=>?_,?_⟩
    · rw [Function.iterate_succ_apply']
      exact (ih.1 t ht).deriv isOpen_ball
    · simpa only [Function.iterate_succ_apply'] using
        (continuousOn_deriv_of_holo (F:=fun t=>deriv^[j] (ownExt W W' a φ t)) ih.1 ih.2)

/-- The finite-dimensional parameter vector has the actual native
spatial and time derivatives. The ten frozen-in-space coordinates
carry only their own real time derivatives. -/
theorem actual_own_parameter_box {W W' a : ℝ→ℝ} {K : Set ℂ} {φ : ℂ→ℂ} {T : ℝ}
    (h : OwnData W K φ T a W') {b c y r ρ : ℝ} (hJ : Icc b c⊆Icc 0 T)
    (hdisj : ∀ t∈Icc b c,Disjoint (ball (y:ℂ) (2*r)) ((fun z=>fwdMap W t z+W t) '' K))
    (hWm : ∀ t∈Icc b c,(W t:ℂ)∈ball (y:ℂ) r)
    (hq0 : ∀ t∈Icc b c,∀ z∈ball (y:ℂ) r,dslope (ownExt W W' a φ t) (W t) z≠0)
    (hρ : 0<ρ) (hr : 3*ρ<r)
    {m mt : ℝ→Fin 10→ℝ}
    (hm : ContinuousOn m (Icc b c)) (hmt : ContinuousOn mt (Icc b c))
    (hmd : ∀ t∈Icc b c,HasDerivWithinAt m (mt t) (Icc b c) t)
    {k weight : ℝ} (hk : 0<k) (hk4 : k<4) (hw : 0≤weight)
    (hSafe : ∀ t∈Icc b c,∀ x∈Icc (y-3*ρ) (y+3*ρ),
      Fin.append (m t) ![(ownExt W W' a φ t x).re,(deriv (ownExt W W' a φ t) x).re,x]∈safeRawLog) :
    let F (j : ℕ) (t x : ℝ) := (deriv^[j] (ownExt W W' a φ t) x).re
    let v (t x : ℝ) := Fin.append (m t) ![F 0 t x,F 1 t x,x]
    let v₁ (t x : ℝ) := Fin.append (fun _ : Fin 10=>0) ![F 1 t x,F 2 t x,1]
    let v₂ (t x : ℝ) := Fin.append (fun _ : Fin 10=>0) ![F 2 t x,F 3 t x,0]
    let v₃ (t x : ℝ) := Fin.append (fun _ : Fin 10=>0) ![F 3 t x,F 4 t x,0]
    let vt (t x : ℝ) := Fin.append (mt t)
      ![(dHat (ownExt W W' a φ t) (W t) x).re,(deriv (dHat (ownExt W W' a φ t) (W t)) x).re,0]
    let f := intermediateRawLog k weight
    let L := fun t x=>f (v t x)
    let Lx := fun t x=>jetLift f (v t x,v₁ t x)
    let Lxx := fun t x=>jetLift (jetLift f) ((v t x,v₁ t x),(v₁ t x,v₂ t x))
    let Lxxx := fun t x=>jetLift (jetLift (jetLift f))
      (((v t x,v₁ t x),(v₁ t x,v₂ t x)),((v₁ t x,v₂ t x),(v₂ t x,v₃ t x)))
    let Lt := fun t x=>jetLift f (v t x,vt t x)
    ∀ C : ℝ,0≤C →
      (∀ t∈Icc b c,∀ x∈Icc (y-3*ρ) (y+3*ρ),
        |L t x|≤C ∧ |Lx t x|≤C ∧ |Lxx t x|≤C ∧ |Lxxx t x|≤C ∧ |Lt t x|≤C) →
      IsLogField L Lx Lxx Lxxx Lt b c y ρ C := by
  intro F v v₁ v₂ v₃ vt f L Lx Lxx Lxxx Lt C hC hbound
  let U := Icc b c×ˢIcc (y-3*ρ) (y+3*ρ)
  have hBox (x : ℝ) (hx : x∈Icc (y-3*ρ) (y+3*ρ)) : (x:ℂ)∈ball (y:ℂ) r := by
    rw [mem_ball_ofReal_iff,Real.dist_eq]
    exact (abs_le.2 ⟨by linarith [hx.1],by linarith [hx.2]⟩).trans_lt hr
  have hcF (j : ℕ) : ContinuousOn (fun p : ℝ×ℝ=>F j p.1 p.2) U :=
    Complex.continuous_re.comp_continuousOn ((own_parameter_joint_iterDeriv h hJ hdisj j).2.comp
      (continuous_fst.prodMk (Complex.continuous_ofReal.comp continuous_snd)).continuousOn
      (fun p hp=>⟨hp.1,hBox p.2 hp.2⟩))
  have hdF (t : ℝ) (ht : t∈Icc b c) (x : ℝ) (hx : |x-y|<3*ρ) (j : ℕ) :
      HasDerivAt (F j t) (F (j+1) t x) x :=
    h.hasDerivAt_re_iterDeriv_box hJ hdisj ht (hBox x (by obtain ⟨h₁,h₂⟩:=abs_lt.1 hx;constructor<;>linarith)) j
  have hDhat : ContinuousOn (fun p : ℝ×ℝ=>(dHat (ownExt W W' a φ p.1) (W p.1) p.2).re) U :=
    Complex.continuous_re.comp_continuousOn ((h.continuousOn_dHat_box hJ hdisj hWm hq0).comp
      (continuous_fst.prodMk (Complex.continuous_ofReal.comp continuous_snd)).continuousOn
      (fun p hp=>⟨hp.1,hBox p.2 hp.2⟩))
  have hDhat' : ContinuousOn (fun p : ℝ×ℝ=>(deriv (dHat (ownExt W W' a φ p.1) (W p.1)) p.2).re) U :=
    Complex.continuous_re.comp_continuousOn ((h.continuousOn_deriv_dHat_box hJ hdisj hWm hq0).comp
      (continuous_fst.prodMk (Complex.continuous_ofReal.comp continuous_snd)).continuousOn
      (fun p hp=>⟨hp.1,hBox p.2 hp.2⟩))
  have hmc : ContinuousOn (fun p : ℝ×ℝ=>m p.1) U := hm.comp continuousOn_fst fun _ hp=>hp.1
  have hmtc : ContinuousOn (fun p : ℝ×ℝ=>mt p.1) U := hmt.comp continuousOn_fst fun _ hp=>hp.1
  have append_c {g : ℝ×ℝ→Fin 10→ℝ} {u : ℝ×ℝ→Fin 3→ℝ}
      (hg : ContinuousOn g U) (hu : ContinuousOn u U) :
      ContinuousOn (fun p=>Fin.append (g p) (u p)) U := by
    apply continuousOn_pi.2
    intro i
    refine Fin.addCases (fun j=>?_) (fun j=>?_) i
    · simpa only [Fin.append_left] using (continuousOn_pi.1 hg j)
    · simpa only [Fin.append_right] using (continuousOn_pi.1 hu j)
  have tuple_c {g₀ g₁ g₂ : ℝ×ℝ→ℝ} (h₀ : ContinuousOn g₀ U) (h₁ : ContinuousOn g₁ U) (h₂ : ContinuousOn g₂ U) :
      ContinuousOn (fun p=>![g₀ p,g₁ p,g₂ p]) U := by
    apply continuousOn_pi.2;intro i;fin_cases i <;> assumption
  have hv : ContinuousOn (fun p : ℝ×ℝ=>v p.1 p.2) U := append_c hmc (tuple_c (hcF 0) (hcF 1) continuousOn_snd)
  have hv₁ : ContinuousOn (fun p : ℝ×ℝ=>v₁ p.1 p.2) U := append_c continuousOn_const (tuple_c (hcF 1) (hcF 2) continuousOn_const)
  have hv₂ : ContinuousOn (fun p : ℝ×ℝ=>v₂ p.1 p.2) U := append_c continuousOn_const (tuple_c (hcF 2) (hcF 3) continuousOn_const)
  have hv₃ : ContinuousOn (fun p : ℝ×ℝ=>v₃ p.1 p.2) U := append_c continuousOn_const (tuple_c (hcF 3) (hcF 4) continuousOn_const)
  have hvt : ContinuousOn (fun p : ℝ×ℝ=>vt p.1 p.2) U := append_c hmtc (tuple_c hDhat hDhat' continuousOn_const)
  have append_d {g : ℝ→Fin 10→ℝ} {u : ℝ→Fin 3→ℝ} {z : ℝ} {G : Fin 10→ℝ} {U' : Fin 3→ℝ}
      (hg : HasDerivAt g G z) (hu : HasDerivAt u U' z) :
      HasDerivAt (fun x=>Fin.append (g x) (u x)) (Fin.append G U') z := by
    apply hasDerivAt_pi.2;intro i
    refine Fin.addCases (fun j=>?_) (fun j=>?_) i
    · simpa only [Fin.append_left] using (hasDerivAt_pi.1 hg j)
    · simpa only [Fin.append_right] using (hasDerivAt_pi.1 hu j)
  have tuple_d {g₀ g₁ g₂ : ℝ→ℝ} {z a₀ a₁ a₂ : ℝ}
      (h₀ : HasDerivAt g₀ a₀ z) (h₁ : HasDerivAt g₁ a₁ z) (h₂ : HasDerivAt g₂ a₂ z) :
      HasDerivAt (fun x=>![g₀ x,g₁ x,g₂ x]) ![a₀,a₁,a₂] z := by
    apply hasDerivAt_pi.2;intro i;fin_cases i <;> assumption
  have h₁ (t : ℝ) (ht : t∈Icc b c) (x : ℝ) (hx : |x-y|<3*ρ) : HasDerivAt (v t) (v₁ t x) x :=
    append_d (hasDerivAt_const x (m t)) (tuple_d (hdF t ht x hx 0) (hdF t ht x hx 1) (hasDerivAt_id x))
  have h₂ (t : ℝ) (ht : t∈Icc b c) (x : ℝ) (hx : |x-y|<3*ρ) : HasDerivAt (v₁ t) (v₂ t x) x :=
    append_d (hasDerivAt_const x _) (tuple_d (hdF t ht x hx 1) (hdF t ht x hx 2) (hasDerivAt_const x 1))
  have h₃ (t : ℝ) (ht : t∈Icc b c) (x : ℝ) (hx : |x-y|<3*ρ) : HasDerivAt (v₂ t) (v₃ t x) x :=
    append_d (hasDerivAt_const x _) (tuple_d (hdF t ht x hx 2) (hdF t ht x hx 3) (hasDerivAt_const x 0))
  have ht (t : ℝ) (ht' : t∈Icc b c) (x : ℝ) (hx : |x-y|<3*ρ) :
      HasDerivWithinAt (fun s=>v s x) (vt t x) (Icc b c) t := by
    have hxB := hBox x (by obtain ⟨h₁,h₂⟩:=abs_lt.1 hx;constructor<;>linarith)
    apply hasDerivWithinAt_pi.2
    intro i
    refine Fin.addCases (fun j=>?_) (fun j=>?_) i
    · simpa only [v,vt,Fin.append_left] using (hasDerivWithinAt_pi.1 (hmd t ht') j)
    · fin_cases j
      · simpa [v,vt,F,Fin.append_right] using h.hasDerivWithinAt_re_ownExt_box hJ hdisj hWm hq0 ht' hxB
      · simpa [v,vt,F,Fin.append_right] using h.hasDerivWithinAt_re_deriv_ownExt_box hJ hdisj hWm hq0 ht' hxB
      · simpa [v,vt,Fin.append_right] using hasDerivWithinAt_const t (Icc b c) x
  obtain ⟨Cpath,hpath⟩ := smooth_parameter_log_box isOpen_safeRawLog
    (intermediateRawLog_smooth hk hk4 hw) hρ hSafe hv hv₁ hv₂ hv₃ hvt h₁ h₂ h₃ ht
  exact ⟨hpath.pos,hC,hpath.dx,hpath.dxx,hpath.dxxx,hpath.dt,
    hpath.cont,hpath.contX,hpath.contXX,hpath.contT,fun t ht x hx=>
      hbound t ht x (by obtain ⟨hlo,hhi⟩:=abs_lt.1 hx;constructor<;>linarith)⟩

end IGBlueprint.Lib.N3_2
