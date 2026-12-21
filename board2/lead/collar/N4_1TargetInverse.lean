import IGBlueprint.Lib.N4_1BufferedInverse
import IGBlueprint.Lib.N4_1InitialRealChart

/-! The passive-target and obstacle-removal chart has an inverse on
a uniform closed relative neighborhood of a protected compact trace. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric
open InteractingSLE QuantumZipper ConformalImage
namespace IGBlueprint.Lib.N4_1

def targetInitialChart (a : ℝ) (φ : ℂ → ℂ) (z : ℂ) : ℂ :=
  reflectMapOut φ (Sec7.targetChange a z) - ((reflectMapOut φ 0).re : ℂ)

def targetChartDomain (a l r : ℝ) (E : Set ℂ) : Set ℂ :=
  {z | z≠(a:ℂ) ∧ Sec7.targetChange a z∉closure E ∧ (z.im≠0 ∨ z.re∈Ioo l r)}

theorem targetChange_differentiableAt {a : ℝ} {z : ℂ} (hz : z≠(a:ℂ)) :
    DifferentiableAt ℂ (Sec7.targetChange a) z := by
  unfold Sec7.targetChange
  exact differentiableAt_id.div ((differentiableAt_const (a:ℂ)).sub differentiableAt_id)
    (sub_ne_zero.2 hz.symm)

theorem targetChartDomain_open (a l r : ℝ) (E : Set ℂ) : IsOpen (targetChartDomain a l r E) := by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  rcases hz with ⟨hn,hE,hr⟩
  have h₁ : {(a:ℂ)}ᶜ∈𝓝 z := isOpen_compl_singleton.mem_nhds hn
  have h₂ : Sec7.targetChange a ⁻¹' (closure E)ᶜ∈𝓝 z :=
    (targetChange_differentiableAt hn).continuousAt (isClosed_closure.isOpen_compl.mem_nhds hE)
  have h₃ : ({0}ᶜ : Set ℝ) ∈𝓝 z.im ∨ Ioo l r∈𝓝 z.re :=
    hr.imp (fun h => isOpen_compl_singleton.mem_nhds h) (fun h => isOpen_Ioo.mem_nhds h)
  have h₄ : {w : ℂ | w.im≠0 ∨ w.re∈Ioo l r}∈𝓝 z := by
    rcases h₃ with h|h
    · exact mem_of_superset (continuous_im.continuousAt h) fun w hw => Or.inl hw
    · exact mem_of_superset (continuous_re.continuousAt h) fun w hw => Or.inr hw
  exact inter_mem h₁ (inter_mem h₂ h₄)

theorem targetInitialChart_local {a l r : ℝ} (ha : 0<a) (hl : l≤r) (hr : r<a)
    {E : Set ℂ} {φ : ℂ → ℂ} (hE : IsHPHull E) (hφ : IsMapOut E φ)
    (hc : ∀ y∈Icc (Sec7.targetChangeReal a l) (Sec7.targetChangeReal a r), (y:ℂ)∉closure E) :
    let U := targetChartDomain a l r E
    let f := targetInitialChart a φ
    (∀ z∈U∩Hbar, DifferentiableAt ℂ f z) ∧ InjOn f (U∩Hbar) ∧
      MapsTo f (U∩H) H ∧ (∀ z∈U, z.im=0 → (f z).im=0) := by
  intro U f
  have hreal (z : ℂ) (hz : z∈U) (hzi : z.im=0) :
      DifferentiableAt ℂ (reflectMapOut φ) (Sec7.targetChange a z) ∧
        (reflectMapOut φ (Sec7.targetChange a z)).im=0 := by
    have he : z=(z.re:ℂ) := Complex.ext rfl (by simpa using hzi)
    have ht := hz.2.1
    rw [he,Sec7.targetChange_ofReal] at ht ⊢
    obtain ⟨δ,hδ,hb⟩ := Metric.isOpen_iff.1 isClosed_closure.isOpen_compl _ ht
    have hdis : Disjoint (ball (Sec7.targetChangeReal a z.re:ℂ) δ) E :=
      disjoint_left.2 fun w hw hwE => hb hw (subset_closure hwE)
    have h := reflectMapOut_protected hE hφ hδ hdis
    exact ⟨h.1.differentiableAt (ball_mem_nhds _ (by positivity)),
      h.2.2.2.2 _ (mem_ball_self (by positivity)) (ofReal_im _)⟩
  have hupper (z : ℂ) (hz : z∈U) (hzH : z∈H) :
      Sec7.targetChange a z∈H\E := ⟨Sec7.targetChange_mem_H ha hzH,fun h => hz.2.1 (subset_closure h)⟩
  have hF (z : ℂ) (hz : z∈U) (hzH : z∈H) :
      f z=φ (Sec7.targetChange a z)-((reflectMapOut φ 0).re:ℂ) := by
    exact congrArg (fun w => w-((reflectMapOut φ 0).re:ℂ))
      (reflectMapOut_of_pos φ (Sec7.targetChange_mem_H ha hzH))
  have hH : MapsTo f (U∩H) H := by
    intro z hz
    rw [hF z hz.1 hz.2]
    change 0 < (φ (Sec7.targetChange a z)-((reflectMapOut φ 0).re:ℂ)).im
    rw [sub_im,ofReal_im,sub_zero]
    exact hφ.1.2.mapsTo (hupper z hz.1 hz.2)
  have hR : ∀ z∈U, z.im=0 → (f z).im=0 := by
    intro z hz hzi
    change (reflectMapOut φ (Sec7.targetChange a z)-((reflectMapOut φ 0).re:ℂ)).im=0
    rw [sub_im,ofReal_im,sub_zero]
    exact (hreal z hz hzi).2
  have hdiff : ∀ z∈U∩Hbar, DifferentiableAt ℂ f z := by
    intro z hz
    have hnn : 0≤z.im := hz.2
    have hd : DifferentiableAt ℂ (reflectMapOut φ) (Sec7.targetChange a z) := by
      rcases lt_or_eq_of_le hnn with hp|hp
      · have hD := hupper z hz.1 hp
        have hd' := hφ.1.1.differentiableAt (hE.isOpen.mem_nhds hD)
        have he : reflectMapOut φ =ᶠ[𝓝 (Sec7.targetChange a z)] φ := by
          filter_upwards [isOpen_H.mem_nhds hD.1] with w hw
          exact reflectMapOut_of_pos φ hw
        exact hd'.congr_of_eventuallyEq he
      · exact (hreal z hz.1 hp.symm).1
    exact (hd.comp z (targetChange_differentiableAt hz.1.1)).sub (differentiableAt_const ((reflectMapOut φ 0).re:ℂ))
  have hm := (initialRealChart_order ha hl hr hE hφ hc).2
  have hinj : InjOn f (U∩Hbar) := by
    intro z hz w hw he
    have hz' : 0≤z.im := hz.2
    have hw' : 0≤w.im := hw.2
    rcases lt_or_eq_of_le hz' with hzH|hzR <;> rcases lt_or_eq_of_le hw' with hwH|hwR
    · rw [hF z hz.1 hzH,hF w hw.1 hwH] at he
      exact (Sec7.bijOn_targetChange_H ha).injOn hzH hwH
        (hφ.1.2.injOn (hupper z hz.1 hzH) (hupper w hw.1 hwH) (sub_left_inj.mp he))
    · have h := congrArg Complex.im he
      rw [hR w hw.1 hwR.symm] at h
      exact absurd h (ne_of_gt (show 0<(f z).im from hH ⟨hz.1,hzH⟩))
    · have h := congrArg Complex.im he
      rw [hR z hz.1 hzR.symm] at h
      exact absurd h.symm (ne_of_gt (show 0<(f w).im from hH ⟨hw.1,hwH⟩))
    · have hzr : z=(z.re:ℂ) := Complex.ext rfl (by simpa using hzR.symm)
      have hwr : w=(w.re:ℂ) := Complex.ext rfl (by simpa using hwR.symm)
      have hzI : z.re∈Icc l r := Ioo_subset_Icc_self (hz.1.2.2.resolve_left (not_ne_iff.2 hzR.symm))
      have hwI : w.re∈Icc l r := Ioo_subset_Icc_self (hw.1.2.2.resolve_left (not_ne_iff.2 hwR.symm))
      have h := congrArg Complex.re he
      rw [hzr,hwr] at h
      simp only [f,targetInitialChart,Sec7.targetChange_ofReal,sub_re,ofReal_re] at h
      have hh : z.re=w.re := hm.injOn hzI hwI (show initialRealChart a φ z.re=initialRealChart a φ w.re from h)
      exact Complex.ext hh (hzR.symm.trans hwR)
  exact ⟨hdiff,hinj,hH,hR⟩

theorem target_initial_inverse {C : Set ℂ} (hC : IsCompact C) (hCH : C⊆Hbar)
    {a l r : ℝ} (ha : 0<a) (hl : l≤r) (hr : r<a) {E : Set ℂ} {φ : ℂ → ℂ}
    (hE : IsHPHull E) (hφ : IsMapOut E φ)
    (hc : ∀ y∈Icc (Sec7.targetChangeReal a l) (Sec7.targetChangeReal a r), (y:ℂ)∉closure E)
    (hCU : C⊆targetChartDomain a l r E) :
    let f := targetInitialChart a φ
    ∃ (D : Set ℂ) (g : ℂ → ℂ) (ε : ℝ), IsCompact D ∧ 0<ε ∧ f '' C⊆D ∧
      ContinuousOn g D ∧ InjOn g D ∧ MapsTo g (D∩H) H ∧
      (∀ x∈C, g (f x)=x) ∧
      (∀ z∈D, g z∈targetChartDomain a l r E∩Hbar ∧ f (g z)=z) ∧
      (∀ z∈Hbar, ∀ x∈C, dist z (f x)<ε → z∈D) := by
  obtain ⟨hd,hi,hH,hR⟩ := targetInitialChart_local ha hl hr hE hφ hc
  exact buffered_inverse_collar hC hCH (targetChartDomain_open a l r E) hCU hd hi hH hR

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.target_initial_inverse
