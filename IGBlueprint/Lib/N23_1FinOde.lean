import IGBlueprint.Lib.N23_1FinFlow
import IGBlueprint.Lib.N20_2Flow
import IGBlueprint.Lib.WinDet
import IGBlueprint.Lib.N23_1CoverDomain

/-! A real boundary access off the driver follows the cotangent flow back
in time. The equation is solved backwards from the access, then read by
the inverse radial map. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N23_1Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N23_1 RadSew GapPath WinDet

/-- Backward solution of the cotangent equation from a point off the driver. -/
theorem exists_back {W : Angle} (hW : Continuous W) {v : ℝ≥0} (hv : 0 < v) {c : ℝ}
    (hs : Real.sin ((c-W v)/2) ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ v ∧ ∃ Θ : ℝ → ℝ, Θ v = c ∧
      (∀ u ∈ Icc ((v : ℝ)-δ) v, HasDerivWithinAt Θ (Real.cot ((Θ u-W u.toNNReal)/2)) (Icc ((v : ℝ)-δ) v) u) ∧
      ∀ u ∈ Icc ((v : ℝ)-δ) v, Real.sin ((Θ u-W u.toNNReal)/2) ≠ 0 := by
  have hpi := Real.pi_pos
  have hv' : (0 : ℝ) < v := hv
  let g : ℝ → ℝ := fun u => W u.toNNReal
  have hg : Continuous g := hW.comp continuous_real_toNNReal
  have hgv : g v = W v := by simp only [g,Real.toNNReal_coe]
  let k : ℤ := ⌊(c-W v)/(2*π)⌋
  let y0 := c-W v-2*π*k
  have hy00 : 0 ≤ y0 := by
    have h := Int.floor_le ((c-W v)/(2*π))
    rw [le_div_iff₀ (by positivity)] at h
    dsimp only [y0,k]
    linarith
  have hy02 : y0 < 2*π := by
    have h := Int.lt_floor_add_one ((c-W v)/(2*π))
    rw [div_lt_iff₀ (by positivity)] at h
    dsimp only [y0,k]
    linarith
  have hyne : y0 ≠ 0 := by
    intro h
    apply hs
    have he : (c-W v)/2 = (k : ℝ)*π := by dsimp only [y0] at h; linarith
    rw [he,Real.sin_int_mul_pi]
  have hy0 : 0 < y0 := lt_of_le_of_ne hy00 (Ne.symm hyne)
  let ε := min y0 (2*π-y0)/2
  have hε : 0 < ε := half_pos (lt_min hy0 (by linarith))
  have hε1 : ε < y0 := by have := min_le_left y0 (2*π-y0); dsimp only [ε]; linarith
  have hε2 : y0 < 2*π-ε := by have := min_le_right y0 (2*π-y0); dsimp only [ε]; linarith
  have hεπ : ε < π := by linarith
  let w : ℝ → ℝ := fun r => -(g (v-r)-g v)
  have hw : Continuous w := ((hg.comp (continuous_const.sub continuous_id)).sub continuous_const).neg
  let b : ℝ → ℝ := fun x => -gDrift 1 0 ε x
  have hb : Admissible b := by
    obtain ⟨⟨K,hK⟩,M,hM⟩ := WinDet.admissible_one hε hεπ
    exact ⟨⟨K,hK.neg⟩,M,fun y => by simpa only [b,abs_neg] using hM y⟩
  let X := pathSol b y0 w
  let U := uncSol b y0 w
  have hX0 : X 0 = y0 := by
    change uncSol b y0 w 0+w 0 = y0
    rw [uncSol_zero hb hw]
    simp [w]
  have hXc : ContinuousOn X (Icc 0 (v : ℝ)) := continuousOn_pathSol hb hw hv'.le
  have hU := uncSol_hasDerivWithinAt (x := y0) hb hw hv'.le
  obtain ⟨δ,hδ,hδX⟩ := Metric.continuousOn_iff.1 hXc 0 ⟨le_rfl,hv'.le⟩ (min (y0-ε) (2*π-ε-y0))
    (lt_min (by linarith) (by linarith))
  let d := min (δ/2) v
  have hd : 0 < d := lt_min (half_pos hδ) hv'
  have hdv : d ≤ v := min_le_right _ _
  have hin : ∀ r ∈ Icc 0 d, X r ∈ Icc ε (2*π-ε) := by
    intro r hr
    have h := hδX r ⟨hr.1,hr.2.trans hdv⟩ (by
      rw [Real.dist_eq,sub_zero,abs_of_nonneg hr.1]
      exact (hr.2.trans (min_le_left _ _)).trans_lt (half_lt_self hδ))
    rw [Real.dist_eq,hX0] at h
    obtain ⟨h1,h2⟩ := abs_lt.1 h
    have h3 := min_le_left (y0-ε) (2*π-ε-y0)
    have h4 := min_le_right (y0-ε) (2*π-ε-y0)
    constructor <;> linarith
  let Θ : ℝ → ℝ := fun u => U (v-u)+W v+2*π*k
  have hrel (u : ℝ) : Θ u-W u.toNNReal = X (v-u)+2*π*k := by
    change U (v-u)+W v+2*π*k-W u.toNNReal = (U (v-u)+-(g (v-(v-u))-g v))+2*π*k
    rw [hgv,sub_sub_cancel]
    ring
  have hr (u : ℝ) (hu : u ∈ Icc ((v : ℝ)-d) v) : (v : ℝ)-u ∈ Icc 0 d := ⟨by linarith [hu.2],by linarith [hu.1]⟩
  refine ⟨d,hd,hdv,Θ,?_,?_,?_⟩
  · change U (v-v)+W v+2*π*k = c
    rw [sub_self,show U 0 = y0 from uncSol_zero hb hw]
    dsimp only [y0]
    ring
  · intro u hu
    have hru := hr u hu
    have h1 := hU (v-u) ⟨hru.1,hru.2.trans hdv⟩
    have h2 : HasDerivWithinAt (fun u : ℝ => (v : ℝ)-u) (-1) (Icc ((v : ℝ)-d) v) u :=
      ((hasDerivAt_id u).const_sub (v : ℝ)).hasDerivWithinAt
    have h3 := (h1.comp u h2 (fun a ha => ⟨(hr a ha).1,(hr a ha).2.trans hdv⟩)).add_const (W v)
    have h4 := h3.add_const (2*π*(k : ℝ))
    refine h4.congr_deriv ?_
    change -gDrift 1 0 ε (X (v-u))*(-1) = _
    rw [hrel,half_add,cot_add_int_mul_pi,gDrift_of_mem (hin _ hru)]
    ring
  · intro u hu
    have h := hin _ (hr u hu)
    rw [hrel,half_add,sin_add_int_mul_pi_ne]
    exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [h.1]) (by linarith [h.2])).ne'

theorem cis_eq_exp (x : ℝ) : cis x = Complex.exp (Complex.I*(x : ℂ)) := by
  unfold cis
  rw [mul_comm]

/-- The inverse transition reads a real access off the driver along the
backward cotangent flow. -/
theorem coverStep_back {W : Angle} (hA : AllGen W) {v : ℝ≥0} (hv : 0 < v) {c : ℝ}
    (hs : Real.sin ((c-W v)/2) ≠ 0) :
    ∃ Θ : ℝ → ℝ, Θ v = c ∧ HasDerivWithinAt Θ (Real.cot ((c-W v)/2)) (Iic (v : ℝ)) v ∧
      ∀ᶠ u in 𝓝[Iic (v : ℝ)] (v : ℝ), coverStep W u.toNNReal v c = (Θ u : ℂ) := by
  obtain ⟨δ,hδ,hδv,Θ,hΘv,hΘd,hΘs⟩ := exists_back hA.cont hv hs
  have hvI : (v : ℝ) ∈ Icc ((v : ℝ)-δ) v := ⟨by linarith,le_rfl⟩
  have hdv : HasDerivWithinAt Θ (Real.cot ((c-W v)/2)) (Iic (v : ℝ)) v := by
    have h := hΘd v hvI
    rw [hΘv,Real.toNNReal_coe] at h
    exact h.mono_of_mem_nhdsWithin (Icc_mem_nhdsLE (by linarith))
  refine ⟨Θ,hΘv,hdv,?_⟩
  obtain ⟨δ₂,hδ₂,hnear⟩ := coverStep_near hA v one_pos
  have hcont : ∀ᶠ u in 𝓝[Iic (v : ℝ)] (v : ℝ), |Θ u-c| < 1 := by
    have h := hdv.continuousWithinAt.tendsto
    rw [hΘv] at h
    exact (Metric.tendsto_nhds.1 h 1 one_pos).mono fun u hu => by rwa [Real.dist_eq] at hu
  filter_upwards [hcont,Icc_mem_nhdsLE (show (v : ℝ)-min δ (δ₂/2) < v by linarith [lt_min hδ (half_pos hδ₂)])]
    with u huc hu
  have hu1 : u ∈ Icc ((v : ℝ)-δ) v := ⟨by linarith [hu.1,min_le_left δ (δ₂/2)],hu.2⟩
  have hu0 : 0 ≤ u := by linarith [hu1.1]
  let a := u.toNNReal
  have hac : (a : ℝ) = u := Real.coe_toNNReal _ hu0
  have hav : a ≤ v := NNReal.coe_le_coe.1 (by rw [hac]; exact hu.2)
  have hT : ((v-a : ℝ≥0) : ℝ) = v-u := by rw [NNReal.coe_sub hav,hac]
  have hmap : MapsTo (fun r : ℝ => u+r) (Icc 0 ((v-a : ℝ≥0) : ℝ)) (Icc ((v : ℝ)-δ) v) := fun r hr => by
    rw [hT] at hr
    exact ⟨by linarith [hr.1,hu1.1],by linarith [hr.2]⟩
  have hshift (r : ℝ) (hr : 0 ≤ r) : shiftW W a r.toNNReal = W (u+r).toNNReal := by
    change W (a+r.toNNReal) = _
    rw [←RadSew.toNNReal_add hr,hac]
  have hkey := N20_2.radialInv_cis_of_flow (W := shiftW W a) (T := v-a)
    (RadSew.contW (continuous_shiftW hA.cont a) _) (hA.gen a _).1 (Θ := fun r => Θ (u+r))
    (fun r hr => by
      rw [hshift r hr.1]
      have h1 := hΘd (u+r) (hmap hr)
      have h2 : HasDerivWithinAt (fun r : ℝ => u+r) 1 (Icc 0 ((v-a : ℝ≥0) : ℝ)) r :=
        ((hasDerivAt_id r).const_add u).hasDerivWithinAt
      refine (h1.comp r h2 hmap).congr_deriv ?_
      rw [mul_one,←N20_2.cot_neg]
      congr 1
      ring)
    (fun r hr => by
      rw [hshift r hr.1]
      exact hΘs (u+r) (hmap hr))
  simp only [hT,add_zero,add_sub_cancel] at hkey
  rw [hΘv] at hkey
  have hexp := coverStep_exp hA (u := a) (v := v) (z := (c : ℂ)) (by simp)
  rw [←cis_eq_exp,hkey,cis_eq_exp] at hexp
  obtain ⟨n,hn⟩ := deck_eq_of_cover_exp_eq hexp
  have h1 := hnear a v hav le_rfl (by rw [hac]; linarith [hu.1,min_le_right δ (δ₂/2)]) (c : ℂ) (by simp)
  have hreal : coverStep W a v c = ((Θ u+2*π*n : ℝ) : ℂ) := by rw [hn]; push_cast; ring
  rw [hreal,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at h1
  have hn0 : n = 0 := by
    obtain ⟨h2,h3⟩ := abs_le.1 h1
    obtain ⟨h4,h5⟩ := abs_lt.1 huc
    have h6 : (n : ℝ) < 1 := by
      by_contra! h
      nlinarith [Real.pi_gt_three]
    have h7 : (-1 : ℝ) < n := by
      by_contra! h
      nlinarith [Real.pi_gt_three]
    have h6' : n < 1 := by exact_mod_cast h6
    have h7' : -1 < n := by exact_mod_cast h7
    omega
  change coverStep W a v c = _
  rw [hreal,hn0]
  simp

/-- The backward image `y` of a fixed real access has the cotangent as left
derivative wherever it is real and off the driver. -/
theorem hasDerivWithinAt_back {W : Angle} (hA : AllGen W) {T v : ℝ≥0} (hv : 0 < v) (hvT : v ≤ T)
    {y : ℝ} (him : (coverStep W v T y).im = 0)
    (hs : Real.sin (((coverStep W v T y).re-W v)/2) ≠ 0) :
    HasDerivWithinAt (fun u : ℝ => (coverStep W u.toNNReal T y).re)
      (Real.cot (((coverStep W v T y).re-W v)/2)) (Iic (v : ℝ)) v := by
  obtain ⟨Θ,hΘv,hΘd,hΘ⟩ := coverStep_back hA hv hs
  have hre : coverStep W v T y = ((coverStep W v T y).re : ℂ) := Complex.ext (by simp) (by simpa using him)
  refine hΘd.congr_of_eventuallyEq ?_ (by rw [Real.toNNReal_coe,hΘv])
  filter_upwards [hΘ,self_mem_nhdsWithin] with u hu huv
  have huv' : u.toNNReal ≤ v := Real.toNNReal_le_iff_le_coe.2 huv
  rw [coverStep_comp hA huv' hvT (by simp),hre,hu,Complex.ofReal_re]

end IGBlueprint.Lib.N23_1Fin
