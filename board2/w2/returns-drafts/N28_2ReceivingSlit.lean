import IGBlueprint.Lib.N62_4WindowInjective
import IGBlueprint.Lib.N62_4SymmetricDisk
import IGBlueprint.Lib.N4_6RegularBase
import Mathlib.Analysis.Convex.Contractible

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric
open scoped ComplexConjugate ComplexOrder

namespace IGBlueprint.Lib.N28_2
open IGBlueprint N62_4 N4_6RegularBase
open QuantumZipper (H)

/-- Reflecting across the whole common genuine base interval gives
a simply connected symmetric domain containing every compact
upper-side observation whose real contacts are in that interval. -/
theorem receiving_slit_domain {l r : ℝ} (hl : l<0) (hr : 0<r) :
    ∃ U : Set ℂ,IsOpen U ∧ IsPreconnected U ∧ IsSimplyConnected U ∧
      U≠univ ∧ (0:ℂ)∈U ∧ MapsTo conj U U ∧ U∩H=H ∧
      (Complex.ofReal ⁻¹' U)=Ioo l r := by
  let U : Set ℂ := {z | 0<z.im ∨ z.im<0 ∨ z.re∈Ioo l r}
  have ho : IsOpen U :=
    (isOpen_lt continuous_const continuous_im).union ((isOpen_lt continuous_im continuous_const).union
      (isOpen_Ioo.preimage continuous_re))
  have h0 : (0:ℂ)∈U := Or.inr (Or.inr (by simpa using And.intro hl hr))
  have hstar : StarConvex ℝ (0:ℂ) U := by
    intro z hz a b ha hb hab
    simp only [smul_zero,zero_add]
    by_cases hb0 : b=0
    · simpa [hb0] using h0
    have hbpos : 0<b := lt_of_le_of_ne hb hb0.symm
    have hb1 : b≤1 := by linarith
    rcases hz with hp|hn|hR
    · exact Or.inl (by change 0<(b • z).im; rw [smul_im];exact mul_pos hbpos hp)
    · exact Or.inr (Or.inl (by change (b • z).im<0; rw [smul_im];exact mul_neg_of_pos_of_neg hbpos hn))
    · exact Or.inr (Or.inr (by
        change (b • z).re∈Ioo l r
        rw [smul_re]
        have hR' : l<z.re ∧ z.re<r := hR
        constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr hb1) (neg_nonneg.mpr hl.le),
          mul_nonneg (sub_nonneg.mpr hb1) hr.le,
          mul_pos hbpos (sub_pos.mpr hR'.1),mul_pos hbpos (sub_pos.mpr hR'.2)]))
  have hpc := hstar.isPathConnected ⟨0,h0⟩
  have hcontract := hstar.contractibleSpace ⟨0,h0⟩
  refine ⟨U,ho,hpc.isConnected.isPreconnected,SimplyConnectedSpace.ofContractible U,?_,h0,?_,?_,?_⟩
  · intro he
    have h : (r:ℂ)∈U := he.symm ▸ mem_univ _
    simpa [U] using h
  · intro z hz
    rcases hz with hp|hn|hc
    · exact Or.inr (Or.inl (by simpa using neg_neg_of_pos hp))
    · exact Or.inl (by simpa using neg_pos.mpr hn)
    · exact Or.inr (Or.inr (by simpa using hc))
  · exact inter_eq_right.2 fun z hz=>Or.inl hz
  · ext x
    simp [U]

/-- Two half-plane receiving embeddings that are regular on the same
genuine bank interval extend to injective symmetric maps on one
normalized disk, preserving the whole upper-side comparison. -/
theorem two_receiving_disk_maps {l r : ℝ} (hl : l<0) (hr : 0<r)
    {F G : ℂ→ℂ}
    (hFd : DifferentiableOn ℂ F H) (hGd : DifferentiableOn ℂ G H)
    (hFi : InjOn F H) (hGi : InjOn G H)
    (hFm : MapsTo F H H) (hGm : MapsTo G H H)
    (hFr : ∀ x∈Ioo l r,RegularAt F x) (hGr : ∀ x∈Ioo l r,RegularAt G x)
    (hF0 : Tendsto F (𝓝[H] 0) (𝓝 0)) (hG0 : Tendsto G (𝓝[H] 0) (𝓝 0)) :
    ∃ U : Set ℂ,∃ P E E' : ℂ→ℂ,
      IsOpen U ∧ U∩H=H ∧ (Complex.ofReal ⁻¹' U)=Ioo l r ∧
      BijOn P (ball 0 1) U ∧ DifferentiableOn ℂ P (ball 0 1) ∧ P 0=0 ∧ 0<deriv P 0 ∧
      (∀ z∈ball (0:ℂ) 1,P (conj z)=conj (P z)) ∧
      EqOn E F H ∧ EqOn E' G H ∧
      DifferentiableOn ℂ E U ∧ DifferentiableOn ℂ E' U ∧ InjOn E U ∧ InjOn E' U ∧
      E 0=0 ∧ E' 0=0 ∧ 0<deriv E 0 ∧ 0<deriv E' 0 ∧
      (∀ z∈U,E (conj z)=conj (E z)) ∧ (∀ z∈U,E' (conj z)=conj (E' z)) := by
  obtain ⟨U,ho,hc,hsc,hne,h0,hs,hUH,hbase⟩ := receiving_slit_domain hl hr
  obtain ⟨P,hP,hPd,hP0,hPp,hPs⟩ := symmetric_disk ho hc hsc hne h0 hs
  have hIm {M : ℂ→ℂ} (hM : ∀ x∈Ioo l r,RegularAt M x) (x : ℝ) (hx : (x:ℂ)∈U) :
      Tendsto (fun z=>(M z).im) (𝓝[H] (x:ℂ)) (𝓝 0) := by
    have hx' : x∈Ioo l r := hbase ▸ hx
    obtain ⟨δ,hδ,L,hLd,hEq,hReal,_,_⟩ := hM x hx'
    have hh := (N4_6ForwardCoord.realValue_eq hLd.continuousOn hEq (mem_ball_self hδ)).1
    have h := continuous_im.continuousAt.tendsto.comp hh
    rw [hReal _ (mem_ball_self hδ) (ofReal_im _)] at h
    exact h
  obtain ⟨E,hEd,hEe,hEr,hEs⟩ := exists_window_reflection ho hs (hUH.symm ▸ hFd) (hIm hFr)
  obtain ⟨E',hE'd,hE'e,hE'r,hE's⟩ := exists_window_reflection ho hs (hUH.symm ▸ hGd) (hIm hGr)
  have hconv : Convex ℝ (Complex.ofReal ⁻¹' U) := hbase.symm ▸ convex_Ioo l r
  have hEi := reflected_window_injective ho hs hEd ((hUH.symm ▸ hFi).congr hEe.symm)
    ((hUH.symm ▸ hFm).congr hEe.symm) hEr hEs hconv
  have hE'i := reflected_window_injective ho hs hE'd ((hUH.symm ▸ hGi).congr hE'e.symm)
    ((hUH.symm ▸ hGm).congr hE'e.symm) hE'r hE's hconv
  rw [hUH] at hEe hE'e
  have hnorm {M N : ℂ→ℂ} (hd : DifferentiableOn ℂ N U) (he : EqOn N M H)
      (hi : InjOn M H) (hm : MapsTo M H H) (hreal : ∀ z∈U,z.im=0 → (N z).im=0)
      (hM0 : Tendsto M (𝓝[H] 0) (𝓝 0)) : N 0=0 ∧ 0<deriv N 0 := by
    haveI : (𝓝[H] (0:ℂ)).NeBot := by
      change (𝓝[QuantumZipper.H] (0:ℂ)).NeBot
      simpa only [ofReal_zero] using N4_5X.nhdsWithin_QH_neBot 0
    have hN0 := (hd.continuousOn.continuousAt (ho.mem_nhds h0)).tendsto.mono_left nhdsWithin_le_nhds
    refine ⟨tendsto_nhds_unique hN0 (hM0.congr' (self_mem_nhdsWithin.mono fun z hz=>(he hz).symm)),?_⟩
    obtain ⟨ε,hε,hεU⟩ := Metric.isOpen_iff.1 ho 0 h0
    have hm' : MapsTo N (ball 0 ε∩H) H := fun z hz=>he hz.2 ▸ hm hz.2
    have hi' : InjOn N (ball 0 ε∩H) := fun z hz w hw h=>hi hz.2 hw.2 ((he hz.2).symm.trans (h.trans (he hw.2)))
    obtain ⟨d,hdpos,hder⟩ := N4_6PositiveReal.reflected_deriv_positive (x:=0) hε
      (by simpa using hd.mono hεU) (by simpa using fun z hz=>hreal z (hεU hz))
      (by simpa using hm') (by simpa using hi')
    rw [show deriv N (0:ℂ)=(d:ℂ) by simpa using hder,Complex.pos_iff]
    exact ⟨by simpa using hdpos,by simp⟩
  obtain ⟨hE0,hEp⟩ := hnorm hEd hEe hFi hFm hEr hF0
  obtain ⟨hE'0,hE'p⟩ := hnorm hE'd hE'e hGi hGm hE'r hG0
  exact ⟨U,P,E,E',ho,hUH,hbase,hP,hPd,hP0,hPp,hPs,hEe,hE'e,hEd,hE'd,hEi,hE'i,
    hE0,hE'0,hEp,hE'p,hEs,hE's⟩

end IGBlueprint.Lib.N28_2
