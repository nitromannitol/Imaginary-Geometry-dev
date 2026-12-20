import InteractingSLE.Spec.Sec4.Aux25Real
import InteractingSLE.Foundations.Topology.PathComplement
import InteractingSLE.Spec.Supplement.BHMeanReal
import InteractingSLE.Spec.Restart.RetAux79Zone
import InteractingSLE.Spec.Supplement.GW2ShrFill
import InteractingSLE.Foundations.Loewner.YuanCharacterisationMarkov

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Interval
open QuantumZipper (H Hbar fwdHull fwdMap fwdMapInv)

namespace IGBlueprint.Lib.N15_4

open InteractingSLE MartChar.RealFlow

/-- A negative boundary coordinate of the stopped Loewner inverse with
positive real image belongs to the available trace. It cannot be the image
of a free positive original real point. -/
theorem positive_real_inverse_on_trace {W : ℝ → ℝ} {η : ℝ → ℂ} {T t p z : ℝ}
    (hη : IsLoewnerTraceLT W T η) (hW : Continuous W) (hW0 : W 0=0)
    (ht : 0 ≤ t) (htT : t<T) (hp : p<0) (hz : 0<z)
    (he : extendFrom H (fwdMapInv W t) (p:ℂ)=(z:ℂ)) :
    (z:ℂ)∈η '' Icc 0 t := by
  have hB := hη.hasBdryLimits hW hW0 ht htT
  have hpbar : (p:ℂ)∈Hbar := by simp [Hbar]
  haveI : (𝓝[H] (p:ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (by
    rw [QuantumZipper.CA.Car.closure_H_eq_Hbar]; exact hpbar)
  have hlim := hB.tendsto hpbar
  rw [he] at hlim
  have hcl : (z:ℂ)∈closure (H \ fwdHull W t) :=
    mem_closure_of_tendsto hlim (eventually_nhdsWithin_of_forall fun w hw=>QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull hW hW0 ht hw)
  have hfr : (z:ℂ)∈frontier (H \ fwdHull W t) := by
    rw [(isHPHull_fwdHull hW ht).isOpen.frontier_eq]
    exact ⟨hcl,fun h=>by simpa [H] using h.1⟩
  by_contra hn
  have hzK : (z:ℂ)∉closure (fwdHull W t) := by
    intro hK
    rw [hη.2.2 t ht htT] at hK hfr
    exact hn (YuanCharacterisation.mem_of_mem_closure_of_mem_frontier
      (hη.isCompact_image htT).isClosed (by simp) hK hfr)
  obtain ⟨v,hv⟩ := Supp8.BHMean.exists_isForwardSol_of_notMem_closure hW hW0 ht hzK hz.ne'
  have hf := tendsto_fwdMap_of_isForwardSol hW ht hv
  have hlim' : Tendsto (fwdMapInv W t) (𝓝[H] (p:ℂ)) (𝓝[H] (z:ℂ)) :=
    tendsto_nhdsWithin_iff.2 ⟨hlim,eventually_nhdsWithin_of_forall fun w hw=>QuantumZipper.RS.fwdMapInv_mem_H hW hW0 ht hw⟩
  have hcomp := hf.comp hlim'
  have hid : Tendsto (fun w => fwdMap W t (fwdMapInv W t w)) (𝓝[H] (p:ℂ)) (𝓝 (p:ℂ)) :=
    (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).congr' (eventually_nhdsWithin_of_forall fun w hw=>
      (QuantumZipper.RS.fwdMap_fwdMapInv hW hW0 ht hw).symm)
  have hpv : (p:ℂ)=v t := tendsto_nhds_unique hid hcomp
  obtain ⟨-,hal,hvt⟩ := (Restart.RetAux79.isForwardSol_real_cases hW hW0 ht hv).resolve_right (fun h=>hz.not_gt h.1)
  rw [hvt] at hpv
  have hpeq := Complex.ofReal_injective hpv
  have hge := le_rightImg hW z ht
  rw [rightImg_eq_gImg hW ht hal] at hge
  linarith

/-- At a positive right landing, the left incident force gap is strictly open
and some open subset of that gap maps to the interior flank of the stopped
trace. This uses the full force primitive and absence of real trace intervals. -/
theorem exists_left_flank {W : ℝ → ℝ} {η : ℝ → ℂ} {T t y : ℝ}
    (hη : IsLoewnerTraceLT W T η) (hW : Continuous W) (hW0 : W 0=0)
    (ht : 0<t) (htT : t<T) (hy : 0<y) (hTip : η t=(y:ℂ))
    {u : ℝ→ℝ} (huc : ContinuousOn u (Icc 0 t)) (hu0 : ∀ s∈Icc 0 t,u s≤0)
    (hseed : u 0=0)
    (hueq : ∀ s₁∈Icc (0:ℝ) t,∀ s₂∈Icc (0:ℝ) t,s₁ ≤ s₂ →
      u s₂-u s₁=-(W s₂-W s₁)+∫ s in s₁..s₂,2/u s)
    (huint : IntervalIntegrable (fun s=>2/u s) volume 0 t)
    (hnull : volume {s | s∈Icc (0:ℝ) t ∧ u s=0}=0)
    (hno : ∀ a b : ℝ,a<b → ¬Complex.ofReal '' Icc a b⊆η '' Icc 0 t) :
    ∃ a b : ℝ,u t<a ∧ a<b ∧ b<0 ∧
      ∀ p∈Ioo a b,extendFrom H (fwdMapInv W t) (p:ℂ)∈H ∧
        extendFrom H (fwdMapInv W t) (p:ℂ)∈η '' Icc 0 t := by
  have hut : u t<0 := by
    refine lt_of_le_of_ne (hu0 t ⟨ht.le,le_rfl⟩) ?_
    intro he
    obtain ⟨z,hz,hz0,-⟩ := hη.exists_tip_real_of_collision_left hW hW0 ht.le htT huc hu0 hueq huint hnull he
    rw [hseed] at hz0
    rw [hTip] at hz
    exact hy.not_ge ((Complex.ofReal_injective hz) ▸ hz0)
  let F : ℝ→ℂ := fun p=>extendFrom H (fwdMapInv W t) (p:ℂ)
  have hB := hη.hasBdryLimits hW hW0 ht.le htT
  have hFc : Continuous F := hB.continuousOn.comp_continuous Complex.continuous_ofReal (fun p=>by simp [Hbar])
  have hFH (p:ℝ) : F p∈Hbar := by
    have hpbar : (p:ℂ)∈Hbar := by simp [Hbar]
    have hlim := hB.tendsto hpbar
    haveI : (𝓝[H] (p:ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (by
      rw [QuantumZipper.CA.Car.closure_H_eq_Hbar]; exact hpbar)
    rw [←QuantumZipper.CA.Car.closure_H_eq_Hbar]
    exact mem_closure_of_tendsto hlim (eventually_nhdsWithin_of_forall fun w hw=>QuantumZipper.RS.fwdMapInv_mem_H hW hW0 ht.le hw)
  have hF0 : F 0=(y:ℂ) := by simpa [F,hTip] using hη.extendFrom_zero hW hW0 ht.le htT
  have hleft : (F (u t)).re≤0 := by
    have hcl : IsClosed {p : ℝ | (F p).re≤0} := isClosed_le (Complex.continuous_re.comp hFc) continuous_const
    have hsub : Iio (u t) ⊆ {p : ℝ | (F p).re≤0} := by
      intro p hp
      obtain ⟨Y,hY,hYt,hineq⟩ := Aux25.exists_isForwardSol_of_lt' hW hW0 ht.le huc hu0 hueq huint hnull hp
      have he := hη.extendFrom_eq_of_isForwardSol hW hW0 ht.le htT hY
      rw [hYt] at he
      change (F p).re≤0
      rw [show F p=(Y 0:ℂ) from he,Complex.ofReal_re]
      have h := hineq 0 ⟨le_rfl,ht.le⟩
      rw [hseed] at h
      linarith [show p<u t from hp]
    exact closure_minimal hsub hcl (by rw [closure_Iio]; exact mem_Iic.mpr le_rfl)
  have hex : ∃ p∈Ioo (u t) 0,F p∈H := by
    by_contra! hn
    have him (p:ℝ) (hp : p∈Ioo (u t) 0) : (F p).im=0 :=
      le_antisymm (le_of_not_gt (hn p hp)) (hFH p)
    apply hno (y/3) (2*y/3) (by linarith)
    rintro _ ⟨z,hz,rfl⟩
    have h0z : 0<z := by linarith [hz.1]
    have hzy : z<y := by linarith [hz.2]
    have hIV : z∈(fun p => (F p).re) '' Icc (u t) 0 :=
      intermediate_value_Icc hut.le (Complex.continuous_re.comp hFc).continuousOn
        ⟨hleft.trans h0z.le,by change z≤(F 0).re; rw [hF0,Complex.ofReal_re]; exact hzy.le⟩
    obtain ⟨p,hp,hpz⟩ := hIV
    change (F p).re=z at hpz
    have hp' : p∈Ioo (u t) 0 := ⟨lt_of_le_of_ne hp.1 (fun e=>by rw [e,hpz] at hleft; linarith),
      lt_of_le_of_ne hp.2 (fun e=>by rw [e,hF0,Complex.ofReal_re] at hpz; linarith)⟩
    have he : F p=(z:ℂ) := Complex.ext (by simpa using hpz) (by simp [him p hp'])
    exact positive_real_inverse_on_trace hη hW hW0 ht.le htT hp'.2 h0z he
  obtain ⟨p,hp,hpH⟩ := hex
  have ho : IsOpen (F ⁻¹' H ∩ Ioo (u t) 0) := (QuantumZipper.isOpen_H.preimage hFc).inter isOpen_Ioo
  obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.1 ho p ⟨hpH,hp⟩
  have hleft' : u t < p-δ/2 := (hball (show p-δ/2∈Metric.ball p δ by
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]; constructor <;> linarith)).2.1
  have hright' : p+δ/2<0 := (hball (show p+δ/2∈Metric.ball p δ by
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]; constructor <;> linarith)).2.2
  refine ⟨p-δ/2,p+δ/2,hleft',by linarith,hright',?_⟩
  intro q hq
  have hqH := (hball (show q∈Metric.ball p δ by
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]; constructor <;> linarith [hq.1,hq.2])).1
  haveI : (𝓝[H] (q:ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (by
    rw [QuantumZipper.CA.Car.closure_H_eq_Hbar]; simp [Hbar])
  have hlim := hB.tendsto (show (q:ℂ)∈Hbar by simp [Hbar])
  have hcl : F q∈closure (H \ fwdHull W t) := mem_closure_of_tendsto hlim
    (eventually_nhdsWithin_of_forall fun z hz=>QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull hW hW0 ht.le hz)
  have hn : F q∉H \ fwdHull W t := Theorem14.GW2Shr.bdry_notMem_of_real hW hW0 ht.le
    (by simp [Hbar]) (by simp [H]) hlim
  have hfr : F q∈frontier (H \ fwdHull W t) := by
    rw [(isHPHull_fwdHull hW ht.le).isOpen.frontier_eq]
    exact ⟨hcl,hn⟩
  refine ⟨hqH,?_⟩
  rw [hη.2.2 t ht.le htT] at hfr
  have hb := frontier_H_diff_fillH_subset ((hη.isCompact_image htT).isBounded) hfr
  rcases hb with hb | hb
  · exact False.elim (ne_of_gt hqH hb)
  · rwa [(hη.isCompact_image htT).isClosed.closure_eq] at hb

end IGBlueprint.Lib.N15_4
