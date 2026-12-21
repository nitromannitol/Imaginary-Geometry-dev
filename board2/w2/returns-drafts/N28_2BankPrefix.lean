import IGBlueprint.Lib.N28_2CommonPrefix
import IGBlueprint.Lib.N1_1LiftCut
import IGBlueprint.Lib.N4_6FieldCompose
import IGBlueprint.Lib.N4_6PullCongr
import IGBlueprint.Lib.N21_2PullRestrict

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- Any directed part of a canonical prefix uses the same directed
part of the full curve with its two scaled canonical parameters. -/
theorem part_of_prefix_scale (c : Curve) {τ u t : ℝ} (hτ : τ∈unitInterval)
    (hu : u∈unitInterval) (ht : t∈unitInterval) (hut : u≤t) :
    (c.part 0 τ).part u t=c.part (τ*u) (τ*t) := by
  unfold Curve.part
  apply N17_2Chart.ofFun_eq
  intro q
  have hq : u+(t-u)*(q:ℝ)∈unitInterval := ⟨by nlinarith [hu.1,hut,q.2.1],
    by nlinarith [ht.2,hut,q.2.2]⟩
  rw [N1_1.part_run c hτ hq]
  congr 1
  ring

/-- Receiving-bank clearance and matched incoming pieces measured
in the stopped reference prefix are also the corresponding tests
of any full reference completion. -/
theorem bank_clear_prefix_up {A : BankView} {C : Cap} {c : Curve} {τ u t x : ℝ}
    (hτ : τ∈Ioc (0:ℝ) 1) (h : A.clear C (c.part 0 τ) u t x) :
    A.clear C c (τ*u) (τ*t) x ∧
      A.piece C (c.part 0 τ) u t=A.piece C c (τ*u) (τ*t) := by
  obtain ⟨hu,hut,ht,hpoint,hsub,hbefore,hSimple⟩ := h
  have htI : t∈unitInterval := ⟨hu.trans hut.le,ht.le⟩
  have huI : u∈unitInterval := ⟨hu,hut.le.trans ht.le⟩
  have hτI : τ∈unitInterval := ⟨hτ.1.le,hτ.2⟩
  have hscale := part_of_prefix_scale c hτI huI htI hut.le
  refine ⟨⟨mul_nonneg hτ.1.le hu,mul_lt_mul_of_pos_left hut hτ.1,
    (mul_le_of_le_one_left htI.1 hτ.2).trans_lt ht,?_,?_,?_,hscale ▸ hSimple⟩,?_⟩
  · rwa [N1_1.part_run c hτI htI] at hpoint
  · rintro _ ⟨q,hq,rfl⟩
    let v := q/τ
    have hv : v∈Icc u t := ⟨(le_div_iff₀ hτ.1).2 (by simpa [mul_comm] using hq.1),
      (div_le_iff₀ hτ.1).2 (by simpa [mul_comm] using hq.2)⟩
    have h := hsub (mem_image_of_mem _ hv)
    rw [N1_1.part_run c hτI ⟨hu.trans hv.1,hv.2.trans ht.le⟩] at h
    have he : τ*v=q := by dsimp [v];field_simp [hτ.1.ne']
    rwa [he] at h
  · rintro ⟨q,hq,he⟩
    let v := q/τ
    have hv : v∈Icc 0 u := ⟨div_nonneg hq.1 hτ.1.le,(div_le_iff₀ hτ.1).2 (by simpa [mul_comm] using hq.2)⟩
    apply hbefore
    refine ⟨v,hv,?_⟩
    rw [N1_1.part_run c hτI ⟨hv.1,hv.2.trans huI.2⟩]
    have hq' : τ*v=q := by dsimp [v];field_simp [hτ.1.ne']
    rwa [hq']
  · unfold BankView.piece
    rw [hscale]

/-- A bank chart read supported in the retained field window can
be calculated from that restriction alone. -/
theorem bank_read_restrict {A : BankView} {C : Cap} {O : Window} (hOH : O≤hWin)
    {k v : ℝ} {e : Side} (hA : A.good C v e)
    (hAO : MapsTo (localCoord A.f) (points C.inside) (points O)) (h : HField) :
    coordField C.inside (localCoord A.f) A.a (chi k) (restrictField O h)=A.read C k h := by
  obtain ⟨_,_,hInj,hMaps,_,hD,hL,_,_⟩ := hA
  have hI : InjOn (localCoord A.f) (points C.inside) := by
    intro z hz w hw he
    have hp (u : ℂ) (hu : u∈points C.inside) : pt (localCoord A.f u)=A.f (pt u) := by
      have hhalf := hMaps (mem_image_of_mem pt hu)
      exact N4_5.pt_value' (by exact fun h=> (N1_1.pole_not_mem_half (h ▸ hhalf)))
    exact OnePoint.coe_injective (hInj (subset_closure (mem_image_of_mem pt hz))
      (subset_closure (mem_image_of_mem pt hw)) ((hp z hz).symm.trans ((congrArg pt he).trans (hp w hw))))
  unfold coordField BankView.read
  rw [←N21_2.pullAdd_id_restrict hOH,N4_6FieldCompose.pullAdd_comp differentiableOn_id (injOn_id _)
    hOH continuousOn_const hD hI hAO (hL.1.const_mul (-chi k))]
  apply N4_6FieldRead.pullAdd_congr_on h
  · intro _ _;rfl
  · intro _ _;simp

end IGBlueprint.Lib.N28_2
