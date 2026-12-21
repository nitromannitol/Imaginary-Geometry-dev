import IGBlueprint.Lib.N62_4ForwardAccess
import IGBlueprint.Lib.N62_4ForwardCarrier
import InteractingSLE.Spec.RealContact.TermEntryChart

set_option autoImplicit false
noncomputable section
open Set Topology Filter Complex
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N62_4
open QuantumZipper (fwdMap)

/-- A surviving forward bank interval starting at a genuine record
has a continuous, strictly ordered centered real coordinate, with
the original opening mapped to zero. -/
theorem forward_span {a : Stage} (hg : a.generated)
    (hW : Continuous a.W) (h0 : a.W 0=0)
    {t : ℝ≥0} (ht0 : 0<t) (ht : (t:ℝ≥0∞)<a.life)
    {s : Side} (hrec : N2_8.NewRecord a s t) {d : ℝ} (hd : 0<d) :
    let x := (a.η t).re
    ∃ p : ℝ→ℝ,ContinuousOn p (Icc 0 d) ∧ StrictMonoOn p (Icc 0 d) ∧
      p 0=0 ∧ BijOn p (Icc 0 d) (Icc 0 (p d)) ∧
      (∀ v∈Icc 0 d,a.zipChart t (realPt (s.sign*p v))=realPt (x+s.sign*v)) ∧
      ∀ v∈Ioc 0 d,∃ u,QuantumZipper.IsForwardSol a.toDrive.realDriver
        ((x+s.sign*v:ℝ):ℂ) t u ∧
        fwdMap a.toDrive.realDriver t ((x+s.sign*v:ℝ):ℂ)=(s.sign*p v:ℝ) := by
  let x := (a.η t).re
  obtain ⟨f,hflim,hf⟩ := forward_access hg hW h0 ht0 ht hrec
  have hs2 : s.sign*s.sign=1 := by cases s <;> norm_num [Side.sign]
  let Y (v : ℝ) := x+s.sign*v
  let p (v : ℝ) := if v=0 then 0 else s.sign*f (Y v)
  have hY (v : ℝ) (hv : 0<v) : s.sign*x<s.sign*Y v := by
    dsimp [Y]
    rw [mul_add,←mul_assoc,hs2,one_mul]
    linarith
  have hpp (v : ℝ) (hv : 0<v) : s.sign*p v=f (Y v) := by
    dsimp [p]
    rw [if_neg hv.ne',←mul_assoc,hs2,one_mul]
  have hpos (v : ℝ) (hv : 0<v) : 0<p v := by
    rw [show p v=s.sign*f (Y v) by simp [p,hv.ne']]
    exact (hf (Y v) (hY v hv)).1
  have hzip (v : ℝ) (hv : 0≤v) : a.zipChart t (realPt (s.sign*p v))=realPt (Y v) := by
    rcases hv.eq_or_lt with he|h
    · subst v
      simp only [p,if_pos rfl,mul_zero,Y,add_zero]
      change a.zipChart t (pt 0)=_
      rw [(N4_6PostPhys.zipChart_geom hg hW h0 ht0 ht).2.2.2]
      exact congrArg pt (Complex.ext rfl (by simp [hrec.1]))
    · rw [hpp v h]
      exact (hf (Y v) (hY v h)).2.1
  have hc : ContinuousOn p (Icc 0 d) := by
    intro v hv
    by_cases h : v=0
    · subst v
      have hYlim : Tendsto Y (𝓝[Ioi (0:ℝ)] 0) (𝓝[{y | s.sign*x<s.sign*y}] x) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_,eventually_nhdsWithin_of_forall hY⟩
        have ht : ContinuousAt Y (0:ℝ) := (continuous_const.add (continuous_const.mul continuous_id)).continuousAt
        have ht' : Tendsto Y (𝓝 (0:ℝ)) (𝓝 x) := by simpa [Y] using ht.tendsto
        exact ht'.mono_left nhdsWithin_le_nhds
      have hlim := (hflim.comp hYlim).const_mul s.sign
      have hlim' : Tendsto p (𝓝[Ioi (0:ℝ)] 0) (𝓝 0) := by
        rw [mul_zero] at hlim
        refine hlim.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with v hv
        simp [p,(show 0<v from hv).ne']
      have hzero : p 0=0 := by simp [p]
      have hcont0 : ContinuousWithinAt p (Ici 0) 0 := by
        rw [ContinuousWithinAt,hzero,←Ioi_union_left]
        rw [nhdsWithin_union]
        exact tendsto_sup.mpr ⟨hlim',by rw [nhdsWithin_singleton]; simpa only [hzero] using tendsto_pure_nhds p 0⟩
      exact hcont0.mono Icc_subset_Ici_self
    · have hv0 := lt_of_le_of_ne hv.1 (Ne.symm h)
      have hAlive := (hf (Y v) (hY v hv0)).2.2.1
      obtain ⟨u,hu⟩ := hAlive
      have hW' : Continuous a.toDrive.realDriver := hW.comp continuous_real_toNNReal
      have hfc : ContinuousAt (fwdMap a.toDrive.realDriver t) (Y v:ℂ) := InteractingSLE.RealContact.Term.continuousAt_fwdMap_of_alive hW' t.coe_nonneg hu
      have hYc : Continuous fun v : ℝ=>(Y v:ℂ) :=
        continuous_ofReal.comp (continuous_const.add (continuous_const.mul continuous_id))
      have hC : ContinuousAt (fun v=>s.sign*(fwdMap a.toDrive.realDriver t (Y v:ℂ)).re) v :=
        continuousAt_const.mul (continuous_re.continuousAt.comp (hfc.comp (f:=fun v : ℝ=>(Y v:ℂ)) hYc.continuousAt))
      apply (hC.congr ?_).continuousWithinAt
      filter_upwards [Ioi_mem_nhds hv0] with u hu
      have he := (hf (Y u) (hY u hu)).2.2.2
      simp [p,(show 0<u from hu).ne',he]
  have hp0 : p 0=0 := by simp [p]
  have hi : InjOn p (Icc 0 d) := by
    intro v hv w hw he
    have hh := (hzip v hv.1).symm.trans ((congrArg (fun z=>a.zipChart t (realPt (s.sign*z))) he).trans (hzip w hw.1))
    have hh' := Complex.ofReal_injective (OnePoint.coe_injective hh)
    dsimp [Y] at hh'
    have hsne : s.sign≠0 := by cases s <;> norm_num [Side.sign]
    exact mul_left_cancel₀ hsne (add_left_cancel hh')
  have hm : StrictMonoOn p (Icc 0 d) := by
    intro v hv w hw hvw
    by_contra! hn
    have hlt : p w<p v := lt_of_le_of_ne hn (fun he=>hvw.ne (hi hv hw he.symm))
    have hwpos : 0<w := hv.1.trans_lt hvw
    have hvpos : 0<v := by
      by_contra! h
      have he : v=0 := le_antisymm h hv.1
      rw [he,hp0] at hlt
      exact (hpos w hwpos).not_gt hlt
    have hsub : Icc 0 v⊆Icc 0 d := Icc_subset_Icc_right hv.2
    obtain ⟨z,hz,he⟩ := intermediate_value_Icc (show (0:ℝ)≤v from hv.1) (hc.mono hsub)
      (show p w∈Icc (p 0) (p v) from ⟨by rw [hp0]; exact (hpos w hwpos).le,hlt.le⟩)
    have hEq := hi (hsub hz) hw he
    exact hvw.not_ge (hEq ▸ hz.2)
  have hbij : BijOn p (Icc 0 d) (Icc 0 (p d)) := by
    refine ⟨fun v hv=>⟨hp0 ▸ hm.monotoneOn ⟨le_rfl,hd.le⟩ hv hv.1,
      hm.monotoneOn hv ⟨hd.le,le_rfl⟩ hv.2⟩,hi,?_⟩
    change Icc 0 (p d) ⊆ p '' Icc 0 d
    simpa only [hp0] using intermediate_value_Icc hd.le hc
  refine ⟨p,hc,hm,hp0,hbij,fun v hv=>hzip v hv.1,?_⟩
  intro v hv
  obtain ⟨u,hu⟩ := (hf (Y v) (hY v hv.1)).2.2.1
  refine ⟨u,hu,?_⟩
  rw [hpp v hv.1]
  exact (hf (Y v) (hY v hv.1)).2.2.2

end IGBlueprint.Lib.N62_4
