import IGBlueprint.Lib.N4_1FlowReflection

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
