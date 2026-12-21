import IGBlueprint.Lib.N27_5OrderedLocalSide

/-! A strict finite prefix agreeing locally with the real diameter
determines the germ of every proper completion of that prefix.
Remote parts of that completion cannot enter the short bank. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped NNReal Classical

namespace IGBlueprint.Lib.N27_5OrderedBank
open InteractingSLE InteractingSLE.Supp9B N27_5OrderedLocalSide

/-- Properness makes the portion outside any open time interval
closed, so a point of the interval has an actual open neighborhood
disjoint from all of that remote portion. -/
theorem remote_closed_clearance {γ : ℝ≥0→ℂ} (hγ : IsProperCurve γ)
    {u v s : ℝ≥0} (hs : s∈Ioo u v) :
    (γ '' (Ioo u v)ᶜ)ᶜ∈𝓝 (γ s) := by
  apply (isClosed_image hγ isOpen_Ioo.isClosed_compl).isOpen_compl.mem_nhds
  rintro ⟨t,ht,he⟩
  exact ht (hγ.2.1 he ▸ hs)

/-- The true local bank of a proper completion is the real diameter
of the chosen local chart, after shrinking. The original compact
portion lies in the same chart and contains the contact in its
strict time interior. -/
theorem exists_real_bank_radius {γ : ℝ≥0→ℂ} (hγ : IsProperCurve γ)
    (hγ0 : (γ 0).im=0) {E : ℂ→ℂ} {R : ℝ} (hR : 0<R)
    (hE : ContinuousOn E (ball 0 R)) (hi : InjOn E (ball 0 R))
    {q : ℝ≥0→ℂ} {u v s : ℝ≥0} (hs : s∈Ioo u v)
    (hq : ContinuousOn q (Icc u v)) (hMap : MapsTo q (Icc u v) (ball 0 R))
    (hMono : StrictMonoOn (fun t=>(q t).re) (Icc u v))
    (hReal : ∀ t∈Icc u v,(q t).im=0) (hzero : q s=0)
    (hAgree : ∀ t∈Icc u v,γ t=E (q t)) (hUpper : 0<(γ s).im) :
    ∃ r>0,r<R ∧ ∀ z∈ball 0 r,E z∈seedRayClosure γ↔z.im=0 := by
  have hs' := Ioo_subset_Icc_self hs
  have hEs : E 0=γ s := by rw [hAgree s hs',hzero]
  have hRemote := remote_closed_clearance hγ hs
  let N := (γ '' (Ioo u v)ᶜ)ᶜ ∩ {z : ℂ | 0<z.im}
  have hN : N∈𝓝 (E 0) := by
    rw [hEs]
    exact inter_mem hRemote (isOpen_lt continuous_const continuous_im).mem_nhds hUpper
  have hEc := hE.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hR))
  obtain ⟨d,hd,hclear⟩ := Metric.mem_nhds_iff.1 (hEc.preimage_mem_nhds hN)
  have hL : (q u).re<0 := by
    have h := hMono ⟨le_rfl,hs.1.le.trans hs.2.le⟩ hs' hs.1
    simpa [hzero] using h
  have hU : 0<(q v).re := by
    have h := hMono hs' ⟨hs.1.le.trans hs.2.le,le_rfl⟩ hs.2
    simpa [hzero] using h
  let r := min (min R d) (min (-(q u).re) (q v).re)/2
  have hr : 0<r := half_pos (lt_min (lt_min hR hd) (lt_min (neg_pos.2 hL) hU))
  have hrR : r<R := by dsimp [r];linarith [min_le_left (min R d) (min (-(q u).re) (q v).re),
    min_le_left R d]
  have hrd : r≤d := by dsimp [r];linarith [min_le_left (min R d) (min (-(q u).re) (q v).re),
    min_le_right R d]
  have hrl : r≤-(q u).re := by dsimp [r];linarith [min_le_right (min R d) (min (-(q u).re) (q v).re),
    min_le_left (-(q u).re) (q v).re]
  have hru : r≤(q v).re := by dsimp [r];linarith [min_le_right (min R d) (min (-(q u).re) (q v).re),
    min_le_right (-(q u).re) (q v).re]
  refine ⟨r,hr,hrR,fun z hz=>?_⟩
  have hzN : E z∈N := hclear (ball_subset_ball hrd hz)
  constructor
  · intro he
    rw [seedRayClosure_eq_range_union hγ0] at he
    rcases he with ⟨t,ht⟩|he
    · have htI : t∈Ioo u v := by
        by_contra hn
        exact hzN.1 ⟨t,hn,ht⟩
      have ht' := Ioo_subset_Icc_self htI
      have hqz := hi (hMap ht') (ball_subset_ball hrR.le hz) ((hAgree t ht').symm.trans ht)
      rw [←hqz,hReal t ht']
    · exact (not_le_of_gt hzN.2 he.2).elim
  · intro hzreal
    have hnorm : ‖z‖<r := mem_ball_zero_iff.1 hz
    have hZ : z.re∈Icc (q u).re (q v).re := by
      have h := Complex.abs_re_le_norm z
      rw [abs_le] at h
      constructor <;> linarith [h.1,h.2]
    obtain ⟨t,ht,htz⟩ := intermediate_value_Icc (hs.1.le.trans hs.2.le)
      (Complex.continuous_re.comp_continuousOn hq) hZ
    have he : q t=z := Complex.ext htz ((hReal t ht).trans hzreal.symm)
    rw [←he,←hAgree t ht,seedRayClosure_eq_range_union hγ0]
    exact Or.inl ⟨t,rfl⟩

end IGBlueprint.Lib.N27_5OrderedBank

#print axioms IGBlueprint.Lib.N27_5OrderedBank.remote_closed_clearance
#print axioms IGBlueprint.Lib.N27_5OrderedBank.exists_real_bank_radius
