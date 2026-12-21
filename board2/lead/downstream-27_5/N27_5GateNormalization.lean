import IGBlueprint.Lib.N27_5GatePole
import IGBlueprint.Lib.N27_5GateTurnTransport
import InteractingSLE.Foundations.Complex.RiemannMap

/-! For an eligible fixed circle pole, the one positive affine
normalization sends the two actual ordered prime-end accesses
to 0 and 1 in the common half-plane. Its forward chart and its
inverse coordinate both have jointly Borel reads. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Complex Metric
open scoped Classical
open QuantumZipper.CA

namespace IGBlueprint.Lib.N27_5GateNormalization
open N27_5GatePole

def width (a : ℝ) (u v : ℂ) : ℝ := realCoord a v-realCoord a u

def diskChart (a : ℝ) (u v z : ℂ) : ℂ :=
  cis a*cayley ((width a u v:ℂ)*z+(realCoord a u:ℂ))

def diskRead (a : ℝ) (u v w : ℂ) : ℂ :=
  (cayleyInv ((cis a)⁻¹*w)-(realCoord a u:ℂ))/(width a u v:ℂ)

theorem diskChart_bij {a : ℝ} {u v : ℂ} (ho : realCoord a u<realCoord a v) :
    IsConformalBijection (diskChart a u v) H D := by
  have hW : 0<width a u v := sub_pos.2 ho
  have haff : IsConformalBijection (fun z : ℂ=>(width a u v:ℂ)*z+(realCoord a u:ℂ)) H H :=
    ⟨((differentiable_id.const_mul _).add_const _).differentiableOn,bijOn_affine_H hW⟩
  have hC : IsConformalBijection cayley H D :=
    ⟨fun z hz=>(differentiableAt_cayley (add_I_ne_zero_of_im_nonneg hz.le)).differentiableWithinAt,
      bijOn_cayley_H⟩
  exact InteractingSLE.isConformalBijection_comp
    (InteractingSLE.isConformalBijection_const_mul_ball (IGBlueprint.Lib.norm_cis a))
    (InteractingSLE.isConformalBijection_comp hC haff)

theorem realCoord_eq {a : ℝ} {u : ℂ} (hu : ‖u‖=1) :
    (realCoord a u:ℂ)=cayleyInv ((cis a)⁻¹*u) := by
  have hn : ‖(cis a)⁻¹*u‖=1 := by rw [norm_mul,norm_inv,IGBlueprint.Lib.norm_cis,inv_one,hu,one_mul]
  have hi : (cayleyInv ((cis a)⁻¹*u)).im=0 := by
    rw [im_cayleyInv,hn]
    norm_num
  apply Complex.ext <;> simp [realCoord,hi]

theorem diskChart_endpoints {a : ℝ} {u v : ℂ} (hu : ‖u‖=1) (hv : ‖v‖=1)
    (hU : (cis a)⁻¹*u≠1) (hV : (cis a)⁻¹*v≠1) :
    diskChart a u v 0=u ∧ diskChart a u v 1=v := by
  have hcis : cis a≠0 := exp_ne_zero _
  constructor
  · rw [diskChart,mul_zero,zero_add,realCoord_eq hu,cayley_cayleyInv hU,←mul_assoc,
      mul_inv_cancel₀ hcis,one_mul]
  · rw [diskChart,mul_one,show (width a u v:ℂ)+(realCoord a u:ℂ)=(realCoord a v:ℂ) by
      push_cast;unfold width;ring,realCoord_eq hv,cayley_cayleyInv hV,←mul_assoc,
      mul_inv_cancel₀ hcis,one_mul]

theorem diskRead_mem {a : ℝ} {u v w : ℂ} (ho : realCoord a u<realCoord a v) (hw : w∈D) :
    diskRead a u v w∈H := by
  have hrot : (cis a)⁻¹*w∈D := by
    rw [mem_ball_zero_iff,norm_mul,norm_inv,IGBlueprint.Lib.norm_cis,inv_one,one_mul]
    exact mem_ball_zero_iff.1 hw
  have hC := cayleyInv_mem_H hrot
  change 0<(diskRead a u v w).im
  rw [diskRead,div_ofReal_im,sub_im,ofReal_im,sub_zero]
  exact div_pos hC (sub_pos.2 ho)

theorem diskChart_diskRead {a : ℝ} {u v w : ℂ} (ho : realCoord a u<realCoord a v) (hw : w∈D) :
    diskChart a u v (diskRead a u v w)=w := by
  have hW : (width a u v:ℂ)≠0 := ofReal_ne_zero.2 (sub_pos.2 ho).ne'
  have hcis : cis a≠0 := exp_ne_zero _
  have hrot : (cis a)⁻¹*w∈D := by
    rw [mem_ball_zero_iff,norm_mul,norm_inv,IGBlueprint.Lib.norm_cis,inv_one,one_mul]
    exact mem_ball_zero_iff.1 hw
  have hn : (cis a)⁻¹*w≠1 := by intro e;rw [e] at hrot;simp [D] at hrot
  rw [diskChart,diskRead,mul_div_cancel₀ _ hW,sub_add_cancel,cayley_cayleyInv hn,
    ←mul_assoc,mul_inv_cancel₀ hcis,one_mul]

/-- On every good record the Borel disk chart, inverse and actual
closed boundary access normalize the common component. -/
theorem normalized_chart {F : ℂ→ℂ} {U : Set ℂ} {a : ℝ} {u v : ℂ}
    (hF : IsConformalBijection F D U) (ho : realCoord a u<realCoord a v) :
    IsConformalBijection (F∘diskChart a u v) H U :=
  InteractingSLE.isConformalBijection_comp hF (diskChart_bij ho)

/-- Measurability of the normalized chart evaluations for a fixed
rational pole. The chart formula is total on ambient records and
its geometric properties are used only on the eligible events. -/
theorem chart_joint {Ω : Type} [MeasurableSpace Ω] {F : Ω→ℂ→ℂ} {u v : Ω→ℂ}
    (hF : Measurable (fun p : Ω×ℂ=>F p.1 p.2)) (hu : Measurable u) (hv : Measurable v)
    (a : ℝ) :
    Measurable (fun p : Ω×ℂ=>F p.1 (diskChart a (u p.1) (v p.1) p.2)) := by
  have hm (w : Ω→ℂ) (hw : Measurable w) :
      Measurable (fun x=>realCoord a (w x)) := by
    unfold realCoord cayleyInv
    exact measurable_re.comp ((measurable_const.mul (measurable_const.add (hw.const_mul _))).div
      (measurable_const.sub (hw.const_mul _)))
  have hX := continuous_ofReal.measurable.comp ((hm u hu).comp measurable_fst)
  have hSpan := continuous_ofReal.measurable.comp (((hm v hv).sub (hm u hu)).comp measurable_fst)
  have hP := (hSpan.mul (measurable_snd : Measurable (Prod.snd : Ω×ℂ→ℂ))).add hX
  exact hF.comp (measurable_fst.prodMk
    (((hP.sub_const I).div (hP.add_const I)).const_mul (cis a)))

/-- The same normalizing formula gives a Borel joint inverse
coordinate, including evaluation at an actual sample-dependent
physical point through the disk inverse reader. -/
theorem read_joint {Ω : Type} [MeasurableSpace Ω] {g : Ω→ℂ→ℂ} {u v : Ω→ℂ}
    (hg : Measurable (fun p : Ω×ℂ=>g p.1 p.2)) (hu : Measurable u) (hv : Measurable v)
    (a : ℝ) :
    Measurable (fun p : Ω×ℂ=>diskRead a (u p.1) (v p.1) (g p.1 p.2)) := by
  have hm (w : Ω→ℂ) (hw : Measurable w) :
      Measurable (fun x=>realCoord a (w x)) := by
    unfold realCoord cayleyInv
    exact measurable_re.comp ((measurable_const.mul (measurable_const.add (hw.const_mul _))).div
      (measurable_const.sub (hw.const_mul _)))
  have hX : Measurable (fun p : Ω×ℂ=>(realCoord a (u p.1):ℂ)) :=
    continuous_ofReal.measurable.comp ((hm u hu).comp measurable_fst)
  have hW : Measurable (fun p : Ω×ℂ=>(width a (u p.1) (v p.1):ℂ)) :=
    continuous_ofReal.measurable.comp (((hm v hv).sub (hm u hu)).comp measurable_fst)
  have hY := hg.const_mul ((cis a)⁻¹)
  have hC : Measurable (fun p : Ω×ℂ=>cayleyInv ((cis a)⁻¹*g p.1 p.2)) :=
    (measurable_const.mul (measurable_const.add hY)).div (measurable_const.sub hY)
  exact (hC.sub hX).div hW

/-- A good inverse reader evaluated at the physical point of a
protected individual chart yields the unique common normalized
coordinate of that point. This identifies the actual field chart
before comparing the grounded derivative arguments. -/
theorem normalized_read_eq {F g f : ℂ→ℂ} {U : Set ℂ} {r a : ℝ} {u v : ℂ}
    (hF : IsConformalBijection F D U) (hg : LeftInvOn g F D)
    (hf : MapsTo f (halfDisk r) U) (ho : realCoord a u<realCoord a v) :
    MapsTo (diskRead a u v∘g∘f) (halfDisk r) H ∧
      EqOn ((F∘diskChart a u v)∘diskRead a u v∘g∘f) f (halfDisk r) := by
  have hInv := InteractingSLE.isConformalBijection_invFunOn isOpen_ball hF
  have he := N27_5CommonInverseRead.inverse_eq hF hg
  have hMem (z : ℂ) (hz : z∈halfDisk r) : g (f z)∈D := by
    rw [he (hf hz)]
    exact hInv.2.mapsTo (hf hz)
  refine ⟨fun z hz=>diskRead_mem ho (hMem z hz),?_⟩
  intro z hz
  change F (diskChart a u v (diskRead a u v (g (f z))))=f z
  rw [diskChart_diskRead ho (hMem z hz),he (hf hz)]
  exact Function.invFunOn_eq (hF.2.image_eq.symm ▸ hf hz)

/-- On a regular access avoiding the selected pole, the normalized
coordinate extends as a real analytic map with positive
derivative. Its pointwise identification with the actual common
field chart is retained on the whole upper collar. -/
theorem normalized_access {F g f : ℂ→ℂ} {S : Window} {r a : ℝ} {u v : ℂ}
    (hr : 0<r) (hF : IsConformalBijection F D (points S)) (hg : LeftInvOn g F D)
    (hf : DifferentiableOn ℂ f (halfDisk r)) (hi : InjOn f (halfDisk r))
    (hMap : MapsTo f (halfDisk r) (points S))
    (hLim : ∀ x : ℝ,(x:ℂ)∈ball (0:ℂ) r→∃ y∉points S,Tendsto f (𝓝[H] (x:ℂ)) (𝓝 y))
    (ho : realCoord a u<realCoord a v)
    (hpole : N27_5CommonInverseRead.accessRead (g∘f) 0≠cis a) :
    ∃ s>0,s<r ∧ ∃ T : ℂ→ℂ,
      DifferentiableOn ℂ T (ball (0:ℂ) s) ∧
      EqOn T (diskRead a u v∘g∘f) (halfDisk s) ∧
      EqOn ((F∘diskChart a u v)∘T) f (halfDisk s) ∧
      MapsTo T (halfDisk s) H ∧
      (∀ z∈ball (0:ℂ) s,z.im=0→(T z).im=0) ∧
      0<(deriv T 0).re := by
  obtain ⟨δ,hδ,hδr,A,hA,hAgree,hUnit,hAccess⟩ :=
    N27_5CommonInverseRead.protected_accessRead hr hF hg hf hi hMap hLim
  have hInv := InteractingSLE.isConformalBijection_invFunOn isOpen_ball hF
  have he := N27_5CommonInverseRead.inverse_eq hF hg
  have hSub : halfDisk δ⊆halfDisk r := fun z hz=>⟨hz.1,ball_subset_ball hδr.le hz.2⟩
  have hGM : MapsTo (g∘f) (halfDisk δ) D := by
    intro z hz
    change g (f z)∈D
    rw [he (hMap (hSub hz))]
    exact hInv.2.mapsTo (hMap (hSub hz))
  have hGI : InjOn (g∘f) (halfDisk δ) := by
    intro z hz w hw h
    change g (f z)=g (f w) at h
    rw [he (hMap (hSub hz)),he (hMap (hSub hw))] at h
    exact hi (hSub hz) (hSub hw) (hInv.2.injOn (hMap (hSub hz)) (hMap (hSub hw)) h)
  obtain ⟨s,hs,hsδ,B,hB,hBcut,hReal,hBH,_,d,hd,hDeriv⟩ :=
    N27_5DiskAccess.positive_transition hδ hA hAgree hUnit hGM hGI
      (IGBlueprint.Lib.norm_cis a) (by rwa [←hAccess])
  let T (z : ℂ) := (B z-(realCoord a u:ℂ))/(width a u v:ℂ)
  have hsR : s<r := hsδ.trans hδr
  have hSub' : halfDisk s⊆halfDisk r := fun z hz=>⟨hz.1,ball_subset_ball hsR.le hz.2⟩
  have hMatch : EqOn T (diskRead a u v∘g∘f) (halfDisk s) := by
    intro z hz
    simp [T,diskRead,hBcut hz,Function.comp_def]
  obtain ⟨hM,hEq⟩ := normalized_read_eq hF hg hMap ho
  have hW : 0<width a u v := sub_pos.2 ho
  refine ⟨s,hs,hsR,T,(hB.sub_const _).div_const _,hMatch,?_,?_,?_,?_⟩
  · intro z hz
    change F (diskChart a u v (T z))=f z
    rw [hMatch hz]
    exact hEq (hSub' hz)
  · exact (hM.mono_left hSub').congr hMatch.symm
  · intro z hz hzI
    rw [T,div_ofReal_im,sub_im,ofReal_im,sub_zero,hReal z hz hzI,zero_div]
  · have hT := (((hB.differentiableAt (ball_mem_nhds _ hs)).hasDerivAt.sub_const _).div_const
      (width a u v:ℂ)).deriv
    change 0<(deriv T 0).re
    rw [hT,hDeriv,div_ofReal_re,ofReal_re]
    exact div_pos hd hW

end IGBlueprint.Lib.N27_5GateNormalization

#print axioms IGBlueprint.Lib.N27_5GateNormalization.diskChart_bij
#print axioms IGBlueprint.Lib.N27_5GateNormalization.diskChart_endpoints
#print axioms IGBlueprint.Lib.N27_5GateNormalization.diskChart_diskRead
#print axioms IGBlueprint.Lib.N27_5GateNormalization.chart_joint

#print axioms IGBlueprint.Lib.N27_5GateNormalization.read_joint
#print axioms IGBlueprint.Lib.N27_5GateNormalization.normalized_access
