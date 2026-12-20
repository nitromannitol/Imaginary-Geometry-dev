import IGBlueprint.Lib.N15_4AboveCap
import IGBlueprint.Lib.N15_4VerticalAccess
import IGBlueprint.Lib.N15_4SimpleAccess
import InteractingSLE.Spec.Supplement.BHMeanReal
import InteractingSLE.Spec.Supplement.Aux10FullTD
import InteractingSLE.Spec.Dimension.TraceBridge
import InteractingSLE.WangWu.ReverseContactBdryChart
import InteractingSLE.Spec.Sec7.SideHeightGeom

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric

namespace IGBlueprint.Lib.N15_4
open InteractingSLE MartChar.RealFlow
open QuantumZipper (H Hbar fwdMap fwdMapInv fwdHull)

/-- Make a simple corridor in a stopped conformal chart connecting an
unvisited real opening outside the test disk to a visible bank coordinate.
The inverse image of the entire corridor stays below a prescribed height. -/
theorem chart_corridor {W : ℝ→ℝ} {η : ℝ→ℂ} {T t x r h : ℝ}
    (hη : IsLoewnerTraceLT W T η) (hW : Continuous W) (hW0 : W 0=0)
    (ht : 0 ≤ t) (htT : t<T) (hr : 0<r) (hx : r<x) (hh : r<h)
    (hHull : closure (fwdHull W t)⊆closedBall 0 r)
    {p : ℝ} (hp : p<0) (hpH : extendFrom H (fwdMapInv W t) (p:ℂ)∈H)
    (hph : (extendFrom H (fwdMapInv W t) (p:ℂ)).im ≤ r) :
    ∃ p₀ : ℝ, p₀<0 ∧ p₀≠p ∧ p₀≤ -rightImg (fun s=> -W s) 0 t-W t ∧ fwdMap W t ((-x:ℝ):ℂ)=(p₀:ℂ) ∧ extendFrom H (fwdMapInv W t) (p₀:ℂ)=((-x:ℝ):ℂ) ∧
      ∃ γ : ℝ→ℂ, ContinuousOn γ unitInterval ∧ InjOn γ unitInterval ∧
        γ 0=(p₀:ℂ) ∧ γ 1=(p:ℂ) ∧ MapsTo γ (Ioo 0 1) H ∧
        ∀ s∈unitInterval,(extendFrom H (fwdMapInv W t) (γ s)).im ≤ h := by
  let F := extendFrom H (fwdMapInv W t)
  let g := fwdMap W t
  have hb := hη.hasBdryLimits hW hW0 ht htT
  have hFx (z : ℂ) (hz : z∈H) : F z=fwdMapInv W t z :=
    extendFrom_H_eq (QuantumZipper.RS.differentiableOn_fwdMapInv hW hW0 ht).continuousOn hz
  have hCB := Aux10.isConformalBijection_fwdMap hW hW0 ht
  have hx0 : 0<x := hr.trans hx
  have hxmiss : ((-x:ℝ):ℂ)∉closure (fwdHull W t) := by
    intro hK
    have hb := hHull hK
    rw [mem_closedBall,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,abs_neg,abs_of_pos hx0] at hb
    exact hx.not_ge hb
  obtain ⟨v,hv⟩ := Supp8.BHMean.exists_isForwardSol_of_notMem_closure hW hW0 ht hxmiss (by linarith)
  let p₀ := (v t).re
  have hp₀ : p₀<0 := QuantumZipper.re_neg_isForwardSol_real hW ht hv (by rw [hW0]; linarith) t ⟨ht,le_rfl⟩
  have hvreal : v t=(p₀:ℂ) := Complex.ext rfl (by simp [im_eq_zero_of_isForwardSol_real hW hv ⟨ht,le_rfl⟩])
  have hp₀g : g ((-x:ℝ):ℂ)=(p₀:ℂ) := (fwdMap_eq_of_isForwardSol hW hv ⟨ht,le_rfl⟩).trans hvreal
  have hp₀bound := WangWu.re_fwdMap_le_neg_rightImg hW hW0 ht (show -x<0 by linarith) hv
  rw [show fwdMap W t ((-x:ℝ):ℂ)=(p₀:ℂ) from hp₀g,Complex.ofReal_re] at hp₀bound
  have hp₀F : F (p₀:ℂ)=((-x:ℝ):ℂ) := by
    rw [←hvreal]
    exact Sec7.SideHeight.extendFrom_eq_of_isForwardSol' hb hW hW0 ht (by simp [Hbar]) hv
  have hpne : p₀≠p := by
    intro he
    rw [he] at hp₀F
    change 0<(F (p:ℂ)).im at hpH
    rw [hp₀F] at hpH
    simpa using hpH
  obtain ⟨d,hd,hdh,hdpre⟩ := vertical_access hW hW0 ht hb (hph.trans_lt hh)
  let Q : ℝ→ℂ := fun s=>(p:ℂ)+(s*d:ℝ)*I
  let z := fwdMapInv W t (Q 1)
  have hz : z.im=h := by simpa [z,Q] using hdh
  obtain ⟨P,hPc,hPi,hP0,hP1,hP⟩ := access_above_cap hx hr hh hz
  have hPactive (s : ℝ) (hs : s∈Ioc 0 1) : P s∈H \ fwdHull W t :=
    ⟨(hP s hs).1.1,fun hK=>(hP s hs).1.2 (hHull (subset_closure hK))⟩
  let A := H \ fwdHull W t
  let U := {w : ℂ | w∈H ∧ (F w).im ≤ h}
  have hgc : ContinuousOn g (insert (((-x:ℝ):ℂ)) A) := by
    intro w hw
    rcases hw with rfl|hw
    · apply ContinuousWithinAt.insert
      change Tendsto g (𝓝[A] (((-x:ℝ):ℂ))) (𝓝 (g (((-x:ℝ):ℂ))))
      rw [hp₀g,←hvreal]
      exact (tendsto_fwdMap_of_isForwardSol hW ht hv).mono_left (nhdsWithin_mono _ diff_subset)
    · exact (hCB.1.continuousOn w hw).insert'
  have hPm : MapsTo P unitInterval (insert (((-x:ℝ):ℂ)) A) := by
    intro s hs
    rcases hs.1.eq_or_lt with he|hs'
    · rw [←he,hP0]; exact mem_insert _ _
    · exact mem_insert_of_mem _ (hPactive s ⟨hs',hs.2⟩)
  let L := g ∘ P
  have hL0 : L 0=(p₀:ℂ) := by change g (P 0)=(p₀:ℂ); rw [hP0]; exact hp₀g
  have hQ0 : Q 0=(p:ℂ) := by simp [Q]
  have hQH (s : ℝ) (hs : 0<s) : Q s∈H := by change 0<(Q s).im; simp [Q]; positivity
  have hLH (s : ℝ) (hs : s∈Ioc 0 1) : L s∈H := hCB.2.1 (hPactive s hs)
  have hLinv (s : ℝ) (hs : s∈Ioc 0 1) : F (L s)=P s := by
    rw [hFx _ (hLH s hs)]
    exact QuantumZipper.RS.fwdMapInv_fwdMap hW hW0 ht (hPactive s hs)
  have hLU (s : ℝ) (hs : s∈Ioc 0 1) : L s∈U := ⟨hLH s hs,by rw [hLinv s hs]; exact (hP s hs).2⟩
  have hQU (s : ℝ) (hs : s∈Ioc 0 1) : Q s∈U := ⟨hQH s hs.1,hdpre s ⟨hs.1.le,hs.2⟩⟩
  have hL0n : L 0∉U := by rw [hL0]; intro h; simpa [U,H] using h.1
  have hQ0n : Q 0∉U := by rw [hQ0]; intro h; simpa [U,H] using h.1
  have hLi : InjOn L unitInterval := by
    intro s hs u hu he
    rcases hs.1.eq_or_lt with hs0|hspos <;> rcases hu.1.eq_or_lt with hu0|hupos
    · linarith
    · exact False.elim (hL0n (by rw [hs0,he]; exact hLU u ⟨hupos,hu.2⟩))
    · exact False.elim (hL0n (by rw [hu0,←he]; exact hLU s ⟨hspos,hs.2⟩))
    · exact hPi hs hu (hCB.2.2.1 (hPactive s ⟨hspos,hs.2⟩) (hPactive u ⟨hupos,hu.2⟩) he)
  have hQc : Continuous Q := by unfold Q; fun_prop
  have hQi : InjOn Q unitInterval := by
    intro s hs u hu he
    have h := congrArg Complex.im he
    simp [Q] at h
    exact h.resolve_right hd.ne'
  have hEnd : L 1=Q 1 := by
    change g (P 1)=Q 1
    rw [hP1]
    exact QuantumZipper.RS.fwdMap_fwdMapInv hW hW0 ht (hQH 1 zero_lt_one)
  obtain ⟨γ,hγc,hγi,hγ0,hγ1,hγU⟩  := connect_accesses (P:=L) (Q:=Q) (hgc.comp hPc hPm) hQc.continuousOn hLi hQi hLU hQU hL0n hQ0n
    (fun he=>hpne (Complex.ofReal_injective (by rwa [hL0,hQ0] at he))) hEnd
  rw [hL0] at hγ0
  rw [hQ0] at hγ1
  refine ⟨p₀,hp₀,hpne,hp₀bound,hp₀g,hp₀F,γ,hγc,hγi,hγ0,hγ1,fun s hs=>(hγU hs).1,?_⟩
  intro s hs
  change (F (γ s)).im ≤ h
  rcases hs.1.eq_or_lt with hs0|hspos
  · rw [←hs0,hγ0,hp₀F]; simpa using (hr.trans hh).le
  rcases hs.2.eq_or_lt with hs1|hslt
  · rw [hs1,hγ1]; exact hph.trans hh.le
  · exact (hγU ⟨hspos,hslt⟩).2

end IGBlueprint.Lib.N15_4
