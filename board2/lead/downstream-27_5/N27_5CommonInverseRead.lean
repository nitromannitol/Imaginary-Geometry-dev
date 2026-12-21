import IGBlueprint.Lib.N27_5CommonAccess
import IGBlueprint.Lib.N29_2ChartInverse
import Mathlib.MeasureTheory.Function.FactorsThrough

/-! Joint Borel read of the inverse uniformization and of the
actual protected prime-end access. Only the good-record subtype
needs an injective conformal chart. The resulting reads are
measurable on the whole record space. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Complex Metric
open scoped Classical

namespace IGBlueprint.Lib.N27_5CommonInverseRead

def diskWindow : Window := ⟨D,Metric.isOpen_ball⟩

/-- The inverse of a jointly measurable family of disk charts admits
a jointly Borel version on ambient records. On every good record
it recovers all points of the actual disk, including queries at
sample-dependent image points. -/
theorem exists_inverse_reader {Ω : Type} [MeasurableSpace Ω]
    {F : Ω→ℂ→ℂ} (hF : Measurable (fun p : Ω×ℂ=>F p.1 p.2))
    (S : Set Ω) (hC : ∀ x∈S,ContinuousOn (F x) D)
    (hI : ∀ x∈S,InjOn (F x) D) :
    ∃ G : Ω→ℂ→ℂ,Measurable (fun p : Ω×ℂ=>G p.1 p.2) ∧
      ∀ x∈S,LeftInvOn (G x) (F x) D := by
  let f (p : S×ℂ) (z : ℂ) := F p.1 z-p.2
  have hc (p : S×ℂ) : ContinuousOn (f p) (points diskWindow) :=
    (hC p.1 p.1.2).sub continuousOn_const
  have hi (p : S×ℂ) : InjOn (f p) (points diskWindow) := by
    intro z hz w hw he
    apply hI p.1 p.1.2 hz hw
    exact sub_left_inj.mp he
  have hm (z : ℂ) (_ : z∈points diskWindow) : Measurable (fun p : S×ℂ=>f p z) :=
    (hF.comp ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_const)).sub measurable_snd
  let g (p : S×ℂ) := Function.invFunOn (f p) (points diskWindow) 0
  have hg : Measurable g := N29_2.measurable_invFunOn_chart hc hi hm 0
  let E : S×ℂ→Ω×ℂ := Prod.map Subtype.val id
  have hg' : Measurable[(inferInstance : MeasurableSpace (Ω×ℂ)).comap E] g := by
    unfold E
    rw [MeasurableSpace.comap_prodMap,MeasurableSpace.comap_id]
    exact hg
  obtain ⟨G,hG,he⟩ := hg'.exists_eq_measurable_comp
  refine ⟨fun x z=>G (x,z),hG,?_⟩
  intro x hx z hz
  let p : S×ℂ := (⟨x,hx⟩,F x z)
  have hzero : f p z=0 := sub_self _
  have hInv := (hi p).leftInvOn_invFunOn hz
  have hRead : G (x,F x z)=g p := (congrFun he p).symm
  rw [hRead,g,←hzero]
  exact hInv

/-- A conformal disk chart and its good-record inverse reader agree
with the actual inverse on every point of its image. -/
theorem inverse_eq {f g : ℂ→ℂ} {U : Set ℂ}
    (hf : IsConformalBijection f D U) (hg : LeftInvOn g f D) :
    EqOn g (Function.invFunOn f D) U := by
  intro w hw
  obtain ⟨z,hz,rfl⟩ := hf.2.surjOn hw
  exact (hg hz).trans (hf.2.injOn.leftInvOn_invFunOn hz).symm

def vertical (x : ℝ) (n : ℕ) : ℂ :=
  (x:ℂ)+(1/((n:ℝ)+1):ℝ)*I

theorem tendsto_vertical (x : ℝ) :
    Tendsto (vertical x) atTop (𝓝[H] (x:ℂ)) := by
  have hz : Tendsto (vertical x) atTop (𝓝 (x:ℂ)) := by
    have h := continuous_ofReal.tendsto (0:ℝ) |>.comp tendsto_one_div_add_atTop_nhds_zero_nat
    simpa [vertical] using (h.mul_const I).const_add (x:ℂ)
  refine tendsto_nhdsWithin_iff.2 ⟨hz,Eventually.of_forall fun n=>?_⟩
  change 0<(vertical x n).im
  simp only [vertical,add_im,ofReal_im,mul_im,ofReal_re,I_im,I_re,mul_one,zero_mul,add_zero,zero_add]
  positivity

/-- Literal boundary coordinate read from interior points. The
definition is total and Borel even if a particular record has no
regular protected collar. -/
def accessRead (g : ℂ→ℂ) (x : ℝ) : ℂ :=
  limUnder atTop fun n : ℕ=>g (vertical x n)

theorem accessRead_joint {Ω : Type} [MeasurableSpace Ω]
    {g : Ω→ℂ→ℂ} (hg : Measurable (fun p : Ω×ℂ=>g p.1 p.2)) :
    Measurable (fun p : Ω×ℝ=>accessRead (g p.1) p.2) := by
  have hm (n : ℕ) : Measurable (fun p : Ω×ℝ=>g p.1 (vertical p.2 n)) := by
    apply hg.comp
    exact measurable_fst.prodMk ((continuous_ofReal.measurable.comp measurable_snd).add measurable_const)
  exact (StronglyMeasurable.limUnder fun n=>(hm n).stronglyMeasurable).measurable

/-- On an actual analytic continuation the Borel read equals the
literal boundary value. The argument only needs agreement on a
smaller upper half-ball and therefore applies to each selected
protected access. -/
theorem accessRead_eq {g G : ℂ→ℂ} {x r : ℝ} (hr : 0<r)
    (hc : ContinuousAt G (x:ℂ)) (he : EqOn G g (H∩ball (x:ℂ) r)) :
    accessRead g x=G x := by
  have hz := tendsto_vertical x
  have h : Tendsto (fun n=>G (vertical x n)) atTop (𝓝 (G x)) :=
    hc.tendsto.comp (hz.mono_right nhdsWithin_le_nhds)
  refine (h.congr' ?_).limUnder_eq
  have hMem : H∩ball (x:ℂ) r∈𝓝[H] (x:ℂ) :=
    inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hr))
  filter_upwards [hz.eventually hMem] with n hn
  exact he hn

/-- The boundary reader applied to an actual inverse common chart
and a protected individual collar lands on the unit circle, with
the exact analytic continuation provided by CommonAccess. -/
theorem protected_accessRead {S : Window} {F g f : ℂ→ℂ} {r : ℝ}
    (hr : 0<r) (hF : IsConformalBijection F D (points S))
    (hg : LeftInvOn g F D)
    (hf : DifferentiableOn ℂ f (halfDisk r))
    (hi : InjOn f (halfDisk r))
    (hMap : MapsTo f (halfDisk r) (points S))
    (hLim : ∀ x : ℝ,(x:ℂ)∈ball (0:ℂ) r→∃ y∉points S,Tendsto f (𝓝[H] (x:ℂ)) (𝓝 y)) :
    ∃ s>0,s<r ∧ ∃ A : ℂ→ℂ,
      DifferentiableOn ℂ A (ball 0 s) ∧
      EqOn A (g∘f) (halfDisk s) ∧
      (∀ z∈ball (0:ℂ) s,z.im=0→‖A z‖=1) ∧
      accessRead (g∘f) 0=A 0 := by
  obtain ⟨s,hs,hsr,A,hA,he,hUnit,_,_⟩ :=
    N27_5CommonAccess.exists_lifted_access hr hF hf hi hMap hLim
  have hEq : EqOn A (g∘f) (halfDisk s) := by
    intro z hz
    rw [he hz]
    exact (inverse_eq hF hg (hMap ⟨hz.1,ball_subset_ball hsr.le hz.2⟩)).symm
  refine ⟨s,hs,hsr,A,hA,hEq,hUnit,?_⟩
  exact accessRead_eq hs ((hA.differentiableAt (ball_mem_nhds _ hs)).continuousAt) hEq

end IGBlueprint.Lib.N27_5CommonInverseRead

#print axioms IGBlueprint.Lib.N27_5CommonInverseRead.exists_inverse_reader
#print axioms IGBlueprint.Lib.N27_5CommonInverseRead.accessRead_joint
#print axioms IGBlueprint.Lib.N27_5CommonInverseRead.protected_accessRead
