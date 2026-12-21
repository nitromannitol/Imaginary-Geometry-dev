import IGBlueprint.Lib.N23_1RightFrontier
import IGBlueprint.Lib.N20_2Mirror

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal Real ComplexConjugate

namespace IGBlueprint.Lib.N23_1
open IGBlueprint IGBlueprint.Lib

private theorem conj_mem_D_iff (z : ℂ) : conj z ∈ D ↔ z ∈ D := by
  simp only [D,mem_ball_zero_iff,Complex.norm_conj]

/-- Conjugation determines the mirrored inverse on the open disk directly
from uniqueness of the ODE, without a generation hypothesis for the mirror. -/
theorem radialInv_neg_interior {W : Angle} (hW : Continuous W) {t : ℝ≥0}
    {z : ℂ} (hz : z ∈ D) :
    radialInv (fun s => -W s) t z = conj (radialInv W t (conj z)) := by
  have h := RadSew.contW hW t
  have hn := RadSew.contW hW.neg t
  have hv := (conj_mem_D_iff z).2 hz
  obtain ⟨y,hy⟩ := (radialInv_spec h hv).1
  have hy' := N20_2.diskSol_conj hy
  have hm := (radialInv_spec h hv).2
  have hmap : radialMap (fun s => -W s) t (conj (radialInv W t (conj z))) = z := by
    rw [radialMap_eq hy',← radialMap_eq hy,hm,Complex.conj_conj]
  calc
    radialInv (fun s => -W s) t z =
        radialInv (fun s => -W s) t (radialMap (fun s => -W s) t (conj (radialInv W t (conj z)))) :=
      congrArg (radialInv (fun s => -W s) t) hmap.symm
    _ = _ := radialInv_radialMap ⟨_,hy'⟩

/-- The mirrored inverse extends to every closed disk access whenever
one of the two radial chains is generated. -/
theorem radialInv_neg_closed {W : Angle} (hW : Continuous W) {t : ℝ≥0}
    (hg : diskGenerated W t) {z : ℂ} (hz : z ∈ closure D) :
    radialInv (fun s => -W s) t z = conj (radialInv W t (conj z)) := by
  by_cases hd : z ∈ D
  · exact radialInv_neg_interior hW hd
  have hc : ContinuousOn (fun z => conj (radialInv W t (conj z))) (closure D) :=
    Complex.continuous_conj.comp_continuousOn (hg.1.comp Complex.continuous_conj.continuousOn
      (fun z hz => N20_2.conj_mem_closure_D hz))
  haveI : (𝓝[D] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hz
  have ht := (hc z hz).tendsto.mono_left (nhdsWithin_mono _ subset_closure)
  unfold radialInv
  rw [if_neg hd]
  apply Tendsto.limUnder_eq
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  have he := radialInv_neg_interior (t := t) hW hu
  unfold radialInv at he
  rw [if_pos hu] at he
  exact he.symm

/-- The mirror of a generated chain is generated, including its actual
unbounded survivor and all of its closed boundary accesses. -/
theorem diskGenerated_neg {W : Angle} (hW : Continuous W) {T : ℝ≥0}
    (hg : ∀ t ≤ T, diskGenerated W t) {t : ℝ≥0} (ht : t ≤ T) :
    diskGenerated (fun s => -W s) t := by
  let V : Angle := fun s => -W s
  have hn := RadSew.contW hW.neg t
  have htip (s : ℝ≥0) (hs : s ≤ t) : radialTip V s = conj (radialTip W s) := by
    unfold radialTip V
    rw [radialInv_neg_closed hW (hg s (hs.trans ht)) (RadSew.mem_closure_D_cis _),
      N20_2.cis_neg_eq_conj,Complex.conj_conj]
  have hdom : radialDomain V t = conj '' radialDomain W t := by
    ext z
    constructor
    · rintro ⟨y,hy⟩
      have hy' := N20_2.diskSol_conj hy
      have hn' : (fun s => -V s) = W := by funext s; simp [V]
      rw [hn'] at hy'
      exact ⟨conj z,⟨_,hy'⟩,Complex.conj_conj z⟩
    · rintro ⟨z,hz,rfl⟩
      obtain ⟨y,hy⟩ := hz
      exact ⟨_,N20_2.diskSol_conj hy⟩
  let F : ℂ ≃ₜ ℂ := Complex.conjCLE.toHomeomorph
  have hF (z : ℂ) : F z = conj z := rfl
  have hset : F '' (D \ radialTip W '' Icc 0 t) = D \ radialTip V '' Icc 0 t := by
    ext z
    constructor
    · rintro ⟨u,hu,rfl⟩
      refine ⟨(conj_mem_D_iff u).2 hu.1,?_⟩
      rintro ⟨s,hs,he⟩
      exact hu.2 ⟨s,hs,Complex.conjCLE.injective ((htip s hs.2).symm.trans he)⟩
    · rintro ⟨hz,hz'⟩
      refine ⟨conj z,⟨(conj_mem_D_iff z).2 hz,?_⟩,Complex.conj_conj z⟩
      rintro ⟨s,hs,he⟩
      exact hz' ⟨s,hs,by rw [htip s hs.2,he,Complex.conj_conj]⟩
  have h0 : (0 : ℂ) ∈ D \ radialTip W '' Icc 0 t := by
    have hz := RadGen.zero_mem_radialDomain (RadSew.contW hW t)
    rw [(hg t ht).2.2.2.2.2] at hz
    exact connectedComponentIn_subset _ _ hz
  refine ⟨?_,radialInv_differentiableOn hn,RadGen.bijOn_radialInv hn,
    RadGen.invOn_radial hn,RadGen.deriv_radialMap_zero hn,?_⟩
  · exact (Complex.continuous_conj.comp_continuousOn ((hg t ht).1.comp
        Complex.continuous_conj.continuousOn (fun z hz => N20_2.conj_mem_closure_D hz))).congr
      (fun z hz => radialInv_neg_closed hW (hg t ht) hz)
  · change radialDomain V t = _
    rw [hdom,(hg t ht).2.2.2.2.2]
    change F '' connectedComponentIn (D \ radialTip W '' Icc 0 t) 0 = _
    rw [F.image_connectedComponentIn h0,hset,hF,map_zero]

/-- Reflection fixes the normalized real value of the radial logarithm at
zero, so the entire mirrored logarithm is fixed with no deck ambiguity. -/
theorem radialCoverLog_neg {W : Angle} (hW : Continuous W) {T : ℝ≥0}
    (hg : ∀ t ≤ T, diskGenerated W t) {t : ℝ≥0} (ht : t ≤ T)
    {z : ℂ} (hz : z ∈ closure D) :
    radialCoverLog (fun s => -W s) t z = conj (radialCoverLog W t (conj z)) := by
  let V : Angle := fun s => -W s
  let L := radialCoverLog V t
  let R := fun z => conj (radialCoverLog W t (conj z))
  have hg' := diskGenerated_neg hW hg ht
  obtain ⟨hl,hL0,hLe⟩ := radialCoverLog_spec hW.neg hg'
  obtain ⟨hr,hR0,hRe⟩ := radialCoverLog_spec hW (hg t ht)
  have hrc : ContinuousOn R (closure D) := Complex.continuous_conj.comp_continuousOn
    (hr.comp Complex.continuous_conj.continuousOn (fun z hz => N20_2.conj_mem_closure_D hz))
  have hzero : L 0 = R 0 := by
    change L 0 = conj (radialCoverLog W t (conj 0))
    change L 0 = _ at hL0
    rw [map_zero,hL0,hR0,map_neg,Complex.conj_ofReal]
  have he (u : ℂ) (hu : u ∈ D) : Complex.exp (L u) = Complex.exp (R u) := by
    by_cases h0 : u = 0
    · rw [h0,hzero]
    have h0' : conj u ≠ 0 := by simpa using h0
    change Complex.exp (L u) = Complex.exp (conj (radialCoverLog W t (conj u)))
    have hl' := hLe u (subset_closure hu)
    change Complex.exp (L u) = _ at hl'
    rw [Complex.exp_conj,hRe _ (N20_2.conj_mem_closure_D (subset_closure hu)),if_neg h0',
      hl',if_neg h0]
    have hInv : radialInv (-W) t u = conj (radialInv W t (conj u)) :=
      radialInv_neg_closed hW (hg t ht) (subset_closure hu)
    rw [hInv,map_div₀,Complex.conj_conj]
  have hEq : EqOn L R D := eq_of_exp_eq_on_D (hl.mono subset_closure) (hrc.mono subset_closure) he hzero
  exact hEq.of_subset_closure hl hrc subset_closure le_rfl hz

/-- The lifted inverse under reflected driving is obtained by reflecting
through the imaginary axis, with no extra integral turn. -/
theorem radialCoverInv_neg {W : Angle} (hW : Continuous W) {T : ℝ≥0}
    (hg : ∀ t ≤ T, diskGenerated W t) {t : ℝ≥0} (ht : t ≤ T)
    {z : ℂ} (hz : 0 ≤ z.im) :
    radialCoverInv (fun s => -W s) t z = -conj (radialCoverInv W t (-conj z)) := by
  have he : Complex.exp (Complex.I*z) ∈ closure D := by
    rw [D,closure_ball _ one_ne_zero,mem_closedBall_zero_iff,Complex.norm_exp,Complex.mul_re,
      Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_sub,Real.exp_le_one_iff]
    linarith
  have hconj : conj (Complex.exp (Complex.I*z)) = Complex.exp (Complex.I*(-conj z)) := by
    rw [← Complex.exp_conj,map_mul,Complex.conj_I]; ring_nf
  unfold radialCoverInv
  rw [radialCoverLog_neg hW hg ht he,hconj,map_sub,map_mul,Complex.conj_I,map_neg,Complex.conj_conj]
  ring

/-- The mirrored lift of the tip has reversed real coordinate and the
same height. -/
theorem radialCoverTip_neg {W : Angle} (hW : Continuous W) {T : ℝ≥0}
    (hg : ∀ t ≤ T, diskGenerated W t) {t : ℝ≥0} (ht : t ≤ T) :
    radialCoverTip (fun s => -W s) t = -conj (radialCoverTip W t) := by
  unfold radialCoverTip
  rw [radialCoverInv_neg hW hg ht (by simp),Complex.ofReal_neg,map_neg,
    Complex.conj_ofReal,neg_neg]

/-- Leftward contacts have the same interval injectivity as rightward
contacts by reflection of the actual normalized lifted inverse. -/
theorem radialCoverInv_left_frontier_injective {W : Angle} {T τ : ℝ≥0} (hW : Continuous W)
    (hg : ∀ t ≤ T, diskGenerated W t) (hτ : 0 < τ) (hτT : τ < T)
    (hc : ContinuousOn (radialTip W) (Icc 0 T)) (hL : ContinuousOn (radialCoverTip W) (Icc 0 T))
    (hi : InjOn (radialTip W) (Icc 0 T))
    (hτreal : (radialCoverTip W τ).im = 0)
    (hτleft : (radialCoverTip W τ).re < W 0)
    (hcap : ∀ t ≤ T, |(radialCoverTip W t).re-W 0| < π/4)
    (hreal : ∀ t ≤ τ, (radialCoverTip W t).im = 0 → (radialCoverTip W t).re ∈ Icc (radialCoverTip W τ).re (W 0))
    (hTail : ∀ t ∈ Ioc τ T, 0 < (radialCoverTip W t).im)
    (hphys : ∀ t ≤ τ, dist (radialTip W t) (cis (W 0)) < 1/2)
    {ε : ℝ} (hε : ε ≤ 1/4) (hnear : ∀ z ∈ D, ‖radialInv W T z-z‖ ≤ ε) (j : ℤ) :
    InjOn (fun r : ℝ => radialCoverInv W T r) (Icc (W T+2*π*j) (W T+2*π*(j+1))) := by
  let V : Angle := fun s => -W s
  have hgen (t : ℝ≥0) (ht : t ≤ T) : diskGenerated V t := diskGenerated_neg hW hg ht
  have htip (t : ℝ≥0) (ht : t ≤ T) : radialTip V t = conj (radialTip W t) :=
    N20_2.radialTip_neg (hg t ht) (hgen t ht)
  have htipL (t : ℝ≥0) (ht : t ≤ T) : radialCoverTip V t = -conj (radialCoverTip W t) :=
    radialCoverTip_neg hW hg ht
  have hc' : ContinuousOn (radialTip V) (Icc 0 T) :=
    (Complex.continuous_conj.comp_continuousOn hc).congr (fun t ht => htip t ht.2)
  have hL' : ContinuousOn (radialCoverTip V) (Icc 0 T) :=
    (Complex.continuous_conj.comp_continuousOn hL).neg.congr (fun t ht => htipL t ht.2)
  have hi' : InjOn (radialTip V) (Icc 0 T) := by
    intro r hr s hs he
    apply hi hr hs
    rw [htip r hr.2,htip s hs.2] at he
    exact Complex.conjCLE.injective he
  have him (t : ℝ≥0) (ht : t ≤ T) : (radialCoverTip V t).im = (radialCoverTip W t).im := by
    rw [htipL t ht]; simp
  have hre (t : ℝ≥0) (ht : t ≤ T) : (radialCoverTip V t).re = -(radialCoverTip W t).re := by
    rw [htipL t ht]; simp
  have hτreal' : (radialCoverTip V τ).im = 0 := (him τ hτT.le).trans hτreal
  have hτright' : V 0 < (radialCoverTip V τ).re := by rw [hre τ hτT.le]; exact neg_lt_neg hτleft
  have hcap' (t : ℝ≥0) (ht : t ≤ T) : |(radialCoverTip V t).re-V 0| < π/4 := by
    rw [hre t ht,show V 0 = -W 0 from rfl,neg_sub_neg]
    rw [abs_sub_comm]
    exact hcap t ht
  have hreal' (t : ℝ≥0) (ht : t ≤ τ) (hh : (radialCoverTip V t).im = 0) :
      (radialCoverTip V t).re ∈ Icc (V 0) (radialCoverTip V τ).re := by
    rw [him t (ht.trans hτT.le)] at hh
    obtain ⟨hl,hu⟩ := hreal t ht hh
    rw [hre t (ht.trans hτT.le),hre τ hτT.le]
    exact ⟨neg_le_neg hu,neg_le_neg hl⟩
  have hTail' (t : ℝ≥0) (ht : t ∈ Ioc τ T) : 0 < (radialCoverTip V t).im := by
    rw [him t ht.2]; exact hTail t ht
  have hphys' (t : ℝ≥0) (ht : t ≤ τ) : dist (radialTip V t) (cis (V 0)) < 1/2 := by
    rw [htip t (ht.trans hτT.le),show V 0 = -W 0 from rfl,N20_2.cis_neg_eq_conj,Complex.dist_conj_conj]
    exact hphys t ht
  have hnear' (z : ℂ) (hz : z ∈ D) : ‖radialInv V T z-z‖ ≤ ε := by
    rw [radialInv_neg_interior hW hz]
    have he : conj (radialInv W T (conj z))-z = conj (radialInv W T (conj z)-conj z) := by
      rw [map_sub,Complex.conj_conj]
    rw [he,Complex.norm_conj]
    exact hnear _ ((conj_mem_D_iff z).2 hz)
  have hright := radialCoverInv_right_frontier_injective hW.neg hgen hτ hτT hc' hL' hi'
    hτreal' hτright' hcap' hreal' hTail' hphys' hε hnear' (-j-1)
  intro r hr s hs he
  change radialCoverInv W T r = radialCoverInv W T s at he
  have hmem (x : ℝ) (hx : x ∈ Icc (W T+2*π*j) (W T+2*π*(j+1))) :
      -x ∈ Icc (V T+2*π*((-j-1 : ℤ) : ℝ)) (V T+2*π*((-j-1 : ℤ)+1)) := by
    rcases hx with ⟨hl,hu⟩
    constructor <;> dsimp [V] <;> push_cast <;> linarith
  have he' (x : ℝ) : radialCoverInv V T (-x : ℝ) = -conj (radialCoverInv W T x) := by
    rw [radialCoverInv_neg hW hg le_rfl (by simp),Complex.ofReal_neg,map_neg,
      Complex.conj_ofReal,neg_neg]
  have h := hright (hmem r hr) (hmem s hs) (by
    change radialCoverInv V T (-r : ℝ) = radialCoverInv V T (-s : ℝ)
    rw [he',he',he])
  linarith

end IGBlueprint.Lib.N23_1

#print axioms IGBlueprint.Lib.N23_1.radialInv_neg_interior

#print axioms IGBlueprint.Lib.N23_1.radialInv_neg_closed

#print axioms IGBlueprint.Lib.N23_1.diskGenerated_neg

#print axioms IGBlueprint.Lib.N23_1.radialCoverLog_neg

#print axioms IGBlueprint.Lib.N23_1.radialCoverInv_neg

#print axioms IGBlueprint.Lib.N23_1.radialCoverTip_neg

#print axioms IGBlueprint.Lib.N23_1.radialCoverInv_left_frontier_injective
