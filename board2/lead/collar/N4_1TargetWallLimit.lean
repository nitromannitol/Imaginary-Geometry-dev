import IGBlueprint.Lib.N4_1TargetInterval
import IGBlueprint.Lib.N4_1CanonicalReflection

/-! Interior common-chart equalities pass to the real collar
by the canonical reflected map, even at initial force marks. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric
open InteractingSLE QuantumZipper ConformalImage
namespace IGBlueprint.Lib.N4_1

theorem target_wall_limit {N : Nest} {A : Launch} (hN : N.valid) (hA : A.valid N)
    {x L R : ℝ} (hx : x∈Ioo N.inner.r N.middle.r)
    (hL : N.middle.l ≤ L) (hLi : L<N.inner.l) (hRi : N.inner.r<R) (hRx : R<x)
    {φ : ℂ → ℂ}
    (hK : IsHPHull (H \ Sec7.targetChange (A.wall x) '' (localCoord A.embed '' points N.outer.inside)))
    (hφ : IsMapOut (H \ Sec7.targetChange (A.wall x) '' (localCoord A.embed '' points N.outer.inside)) φ)
    {y : ℝ} (hy : y∈Icc L R) :
    Tendsto (φ ∘ Sec7.targetChange (A.wall x) ∘ localCoord A.embed)
      (𝓝[points N.outer.inside] (y:ℂ))
      (𝓝 (reflectMapOut φ (Sec7.targetChangeReal (A.wall x) (A.wall y):ℂ))) := by
  let a := A.wall x
  let U := points N.outer.inside
  let K := H \ Sec7.targetChange a '' (localCoord A.embed '' U)
  let l := Sec7.targetChangeReal a (A.wall L)
  let r := Sec7.targetChangeReal a (A.wall R)
  let f := fun z : ℝ => Sec7.targetChangeReal a (A.wall z)
  have hLR : L<R := hLi.trans (hN.1.1.trans (hN.1.2.1.trans hRi))
  have hmid : Icc L R ⊆ N.middle.flat := fun z hz =>
    ⟨hL.trans hz.1,hz.2.trans (hRx.trans hx.2).le⟩
  have hout : ∀ z∈N.middle.flat, z∈N.outer.flat := fun z hz =>
    Ioo_subset_Icc_self (contact_strict hN (cap_real_mem_closure hN.2.1 hz)).1
  have hxmid : x∈N.middle.flat := ⟨hL.trans (hLR.trans hRx).le,hx.2.le⟩
  have hlt : ∀ z∈Icc L R, A.wall z<a := fun z hz =>
    hA.2.2.2.2.2.2.2.2.1 (hout _ (hmid hz)) (hout _ hxmid) (hz.2.trans_lt hRx)
  have ha := right_anchor_wall_pos hN hA hx
  have hmono : StrictMonoOn f (Icc L R) := fun z hz w hw hzw =>
    Sec7.strictMonoOn_targetChangeReal_Iio ha (hlt z hz) (hlt w hw)
      (hA.2.2.2.2.2.2.2.2.1 (hout _ (hmid hz)) (hout _ (hmid hw)) hzw)
  have hfy : f y∈Icc l r := ⟨hmono.monotoneOn ⟨le_rfl,hLR.le⟩ hy hy.1,
    hmono.monotoneOn hy ⟨hLR.le,le_rfl⟩ hy.2⟩
  have hclear := (target_wall_interval_clear hN hA hx hL hLi hRi hRx).2.2 _ hfy
  obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.1 isClosed_closure.isOpen_compl _ hclear
  have hd : Disjoint (ball (f y:ℂ) δ) K :=
    Set.disjoint_left.2 fun z hz hk => hball hz (subset_closure hk)
  have hRef := (reflectMapOut_protected hK hφ hδ hd).1.differentiableAt
    (ball_mem_nhds _ (by positivity : 0<δ/2))
  have hyout := hout y (hmid hy)
  have hycl : (y:ℂ)∈closure U := cap_real_mem_closure hN.2.2.1 hyout
  have hAreal : localCoord A.embed (y:ℂ) = (A.wall y:ℂ) := localCoord_real hA hyout
  have hAcont : Tendsto (localCoord A.embed) (𝓝[U] (y:ℂ)) (𝓝 (A.wall y:ℂ)) := by
    rw [←hAreal]
    exact ((launch_closed_outer_coordinate hA).1 _ hycl).mono subset_closure
  have ht : ContinuousAt (Sec7.targetChange a) (A.wall y:ℂ) := by
    unfold Sec7.targetChange
    fun_prop (disch := exact sub_ne_zero.mpr (fun h => (hlt _ hy).ne' (Complex.ofReal_injective h)))
  have hAt := ht.tendsto.comp hAcont
  rw [Sec7.targetChange_ofReal] at hAt
  have hres := hRef.continuousAt.tendsto.comp hAt
  apply hres.congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  change reflectMapOut φ (Sec7.targetChange a (localCoord A.embed z)) =
    φ (Sec7.targetChange a (localCoord A.embed z))
  exact reflectMapOut_of_pos φ (Sec7.targetChange_mem_H ha (embed_pt hA hz).2)

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.target_wall_limit
