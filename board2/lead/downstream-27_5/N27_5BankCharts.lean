import IGBlueprint.Lib.N22_1AbsoluteChartRead
import IGBlueprint.Lib.N21_3Stop
import IGBlueprint.Lib.ArcNonconstancy
import IGBlueprint.Lib.N25_5BankHyp

/-! Countable fixed-angle exterior-bank charts of the original
marked ordinary compact record. The Borel reader is joint in the
exterior map and disk argument, with a pointwise exact certificate
on each actual continuous geometrically valid prefix. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped Classical N25Bank
open QuantumZipper
open TopologicalSpace (NonemptyCompacts)

namespace IGBlueprint.Lib.N27_5BankCharts
open N21_3 N22_1
attribute [local instance] ncSigma ncBorel

def diskBank (α : ℝ) (w : ℂ) := cis α * CA.cayley w

def actual (e : PlaneRay) (q : ℝ) (z : ℂ) (α : ℝ) (w : ℂ) :=
  chart (e.inv q) (diskBank α w)+z

theorem diskBank_mem {α r : ℝ} (hr : r≤1) {w : ℂ} (hw : w∈halfDisk r) :
    diskBank α w∈(puncDisc:Set ℂ) := by
  have hH : w∈H := hw.1
  have hC := CA.bijOn_cayley_H.mapsTo hH
  refine ⟨?_,?_⟩
  · change diskBank α w∈ball (0:ℂ) 1
    rw [mem_ball_zero_iff,diskBank,norm_mul,IGBlueprint.Lib.norm_cis,one_mul]
    exact mem_ball_zero_iff.1 hC
  · have hwI : w≠Complex.I := by
      intro he
      subst w
      have h := mem_ball_zero_iff.1 hw.2
      rw [Complex.norm_I] at h
      linarith
    exact mul_ne_zero (Complex.exp_ne_zero _) (div_ne_zero (sub_ne_zero.2 hwI)
      (CA.add_I_ne_zero_of_im_nonneg (show 0<w.im from hH).le))

theorem diskBank_diff (α r : ℝ) : DifferentiableOn ℂ (diskBank α) (halfDisk r) :=
  (CA.differentiableOn_cayley_Hbar.mono fun w hw=>(show 0<w.im from hw.1).le).const_mul _

theorem diskBank_inj (α r : ℝ) : InjOn (diskBank α) (halfDisk r) := by
  intro w hw v hv he
  exact CA.bijOn_cayley_H.injOn hw.1 hv.1 (mul_left_cancel₀ (Complex.exp_ne_zero _) he)

/-- The actual exterior chart is conformal on each sufficiently small
fixed half-disk and its values avoid the complete earlier trace. -/
theorem actual_geometry {e : PlaneRay} {q r α : ℝ} (z : ℂ)
    (hf : reciprocalDisk (e.trace q) q (e.inv q)) (hr : r≤1) :
    DifferentiableOn ℂ (actual e q z α) (halfDisk r) ∧
      InjOn (actual e q z α) (halfDisk r) ∧
      MapsTo (actual e q z α) (halfDisk r) ((fun w=>w+z) '' e.trace q)ᶜ := by
  have h := isConformalBijection_chart hf
  have hmap : MapsTo (diskBank α) (halfDisk r) (puncDisc:Set ℂ) :=
    fun w hw=>diskBank_mem hr hw
  refine ⟨(h.1.comp (diskBank_diff α r) hmap).add_const z,?_,?_⟩
  · intro a ha b hb he
    exact diskBank_inj α r ha hb (h.2.injOn (hmap ha) (hmap hb) (add_right_cancel he))
  · intro w hw hwK
    obtain ⟨v,hv,he⟩ := hwK
    have hE := h.2.mapsTo (hmap hw)
    exact connectedComponentIn_subset _ _ hE ⟨v,hv,congrArg pt (add_right_cancel he)⟩

/-- Every finite real base point of this chart approaches the true
earlier trace. This uses the continuous extended uniformization and
its actual boundary image. -/
theorem real_limit {e : PlaneRay} {q α : ℝ} (z : ℂ)
    (hf : reciprocalDisk (e.trace q) q (e.inv q)) (hK : IsCompact (e.trace q))
    (x : ℝ) :
    ∃ y∈(fun w=>w+z) '' e.trace q,Tendsto (actual e q z α) (𝓝[H] (x:ℂ)) (𝓝 y) := by
  let u := diskBank α (x:ℂ)
  have hu1 : ‖u‖=1 := by
    have hden : (x:ℂ)+Complex.I≠0 := CA.add_I_ne_zero_of_im_nonneg (by simp)
    have hsq := CA.one_sub_sq_norm_cayley (x:ℂ) hden
    simp at hsq
    have he : ‖CA.cayley (x:ℂ)‖=1 := by nlinarith [norm_nonneg (CA.cayley (x:ℂ))]
    rw [show u=cis α*CA.cayley (x:ℂ) from rfl,norm_mul,IGBlueprint.Lib.norm_cis,one_mul,he]
  have hu : pt u∈unitCircle := ⟨u,mem_sphere_zero_iff_norm.2 hu1,rfl⟩
  have hComp : IsComp (pt '' e.trace q)ᶜ (unboundedComp (e.trace q)) :=
    ⟨pole,fun ⟨v,_,hv⟩=>OnePoint.coe_ne_infty v hv,rfl⟩
  obtain ⟨y,hy,hY⟩ := ArcNonconstancy.mapsTo_of_isComp
    ((hK.image OnePoint.continuous_coe).isClosed) hComp hf.1 hu
  have hUC : pt u∈closure disc := ArcNonconstancy.unitCircle_subset hu
  have hmap : MapsTo (fun w=>pt (diskBank α w)) H (closure disc) := by
    intro w hw
    apply subset_closure
    refine ⟨diskBank α w,?_,rfl⟩
    rw [mem_ball_zero_iff,diskBank,norm_mul,IGBlueprint.Lib.norm_cis,one_mul]
    exact mem_ball_zero_iff.1 (CA.bijOn_cayley_H.mapsTo hw)
  have hCont : ContinuousAt (fun w=>pt (diskBank α w)) (x:ℂ) :=
    OnePoint.continuous_coe.continuousAt.comp
      ((CA.differentiableAt_cayley (CA.add_I_ne_zero_of_im_nonneg (by simp))).continuousAt.const_mul _)
  have hLim := (hf.1.2 _ hUC).comp hCont.continuousWithinAt hmap
  have hVal : ContinuousAt value ((e.inv q) (pt u)) := hY ▸ SphereRiemann.continuousAt_value y
  refine ⟨y+z,⟨y,hy,rfl⟩,?_⟩
  have h := (hVal.comp_continuousWithinAt hLim).add continuousWithinAt_const
  change Tendsto (actual e q z α) (𝓝[H] (x:ℂ)) (𝓝 (value ((e.inv q) (pt u))+z)) at h
  rwa [←hY,N21_3.value_pt] at h

/-- On any chart whose interior is contained in the proper domain,
the boundary collar escapes every compact subset of the actual
individual survivor. -/
theorem actual_bank {e : PlaneRay} {q r α : ℝ} {U : Window} (z : ℂ)
    (hf : reciprocalDisk (e.trace q) q (e.inv q)) (hK : IsCompact (e.trace q))
    (hr : 0<r) (hr1 : r≤1)
    (hU : MapsTo (actual e q z α) (halfDisk r) (points U)) :
    BankChartHyp[points U\(fun w=>w+z) '' e.trace q,r,actual e q z α] := by
  obtain ⟨hd,hi,havoid⟩ := actual_geometry z hf hr1
  refine ⟨hr,hd,hi,fun w hw=>⟨hU hw,havoid hw⟩,?_⟩
  intro x hx L hL hLc
  obtain ⟨y,hy,hLim⟩ := real_limit z hf hK x
  have hNot : y∉L := fun h=>(hL h).2 hy
  exact (hLim.eventually (hLc.isClosed.isOpen_compl.mem_nhds hNot)).filter_mono
    (nhdsWithin_mono _ inter_subset_left)

/-- A joint Borel chart read for geometrically valid prefixes at the
fixed rational comparison cut, without requiring a generated
continuation past that cut. -/
theorem exists_read (q : ℝ) (z : ℂ) (α : ℝ) :
    ∃ F : PlaneRay→ℂ→ℂ,Measurable F ∧
      ∀ e,e∈PrefixRegular→e.geometricTo q→
        EqOn (F e) (actual e q z α) (halfDisk 1) := by
  obtain ⟨ψ,hψ,hEq⟩ := exists_measurable_eqOn
    (S:=chartSet q ×ˢ ball (0:ℂ) 1) (φ:=chartFn2 q)
    fun w hw L hL hLt=>tendsto_chartFn2 q hw L hL hLt
  let F (e : PlaneRay) (w : ℂ) := (ψ (absoluteHullRead q e,diskBank α w))⁻¹+z
  have hF : Measurable F := Measurable.of_eval fun w=>
    ((hψ.comp ((measurable_absoluteHullRead q).prodMk measurable_const)).inv).add_const z
  refine ⟨F,hF,?_⟩
  intro e he hg w hw
  have hHull := absoluteHullRead_eq he hg
  have hf := (hg.2.2.2 _ le_rfl).2.1.1
  have hmem : absoluteHullRead q e∈chartSet q := by
    change (0:ℂ)∈(absoluteHullRead q e:Set ℂ) ∧
      reciprocalDisk (absoluteHullRead q e:Set ℂ) q (exteriorInverse (absoluteHullRead q e:Set ℂ) q)
    rw [hHull]
    exact ⟨mem_insert _ _,hf⟩
  have hw' := diskBank_mem le_rfl hw
  change (ψ (absoluteHullRead q e,diskBank α w))⁻¹+z=_
  rw [hEq _ ⟨hmem,hw'.1⟩,chartFn2,hHull,recipChart_eq hf hw',inv_inv]
  rfl

end IGBlueprint.Lib.N27_5BankCharts

#print axioms IGBlueprint.Lib.N27_5BankCharts.actual_geometry
#print axioms IGBlueprint.Lib.N27_5BankCharts.real_limit
#print axioms IGBlueprint.Lib.N27_5BankCharts.actual_bank
#print axioms IGBlueprint.Lib.N27_5BankCharts.exists_read
