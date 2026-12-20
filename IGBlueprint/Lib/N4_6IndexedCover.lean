import IGBlueprint.Lib.N4_6ReceiverIndex
import IGBlueprint.Lib.N4_1Seg

/-! A compact observed normalized trace is contained strictly before the
inner edge of a countable rational flared receiving nest. -/

set_option autoImplicit false
noncomputable section

open Set Topology Metric Complex

namespace IGBlueprint.Lib.N4_6IndexedCover

open IGBlueprint IGBlueprint.Lib.N4_6ReceiverIndex IGBlueprint.Lib.N4_6FlaredChoice
open IGBlueprint.Lib.N4_6Flare IGBlueprint.Lib.N4_6FlaredCap IGBlueprint.Lib.N4_6FlaredNest
open IGBlueprint.Lib.N6_3Nest
open QuantumZipper (Hbar)

theorem exists_indexed_cover {K : Set ℂ} (hK : IsCompact K) (hKH : K ⊆ Hbar)
    {l r : ℝ} (hl : l < 0) (hr : 0 < r)
    (hbase : ∀ z ∈ K, z.im = 0 → z.re ∈ Ioo l r) :
    ∃ j : FlaredIndex, (nest j).outer.flat ⊆ Ioo l r ∧
      ∀ z ∈ K, pt z ∈ closure (onSphere (nest j).inner.inside) ∧ pt z ∉ (nest j).inner.edge.trace := by
  obtain ⟨c,m,h,ρ,R,S,hm,hh,hN,hNbase,hinside⟩ := exists_rational_flared_nest hK hKH hl hr hbase
  let N := flaredNest (c : ℝ) (m : ℝ) (h : ℝ) (ρ : ℝ) (R : ℝ) (S : ℝ) hm hh
  have hleft : (c : ℝ)-(ρ : ℝ) < 0 := hN.1.1
  have hright : 0 < (c : ℝ)+(ρ : ℝ) := hN.1.2.1
  have hR : (ρ : ℝ) < (R : ℝ) := by
    have h := hN.2.2.2.1.1
    change (c : ℝ)-(R : ℝ) < (c : ℝ)-(ρ : ℝ) at h
    linarith
  have hS : (R : ℝ) < (S : ℝ) := by
    have h := hN.2.2.2.2.1
    change (c : ℝ)-(S : ℝ) < (c : ℝ)-(R : ℝ) at h
    linarith
  let j : FlaredIndex := ⟨(c,m,h,ρ,R,S),hm,hh,hleft,hright,hR,hS⟩
  have he : nest j = N := rfl
  refine ⟨j,he.symm ▸ hNbase,?_⟩
  rw [he]
  have hρ : 0 < (ρ : ℝ) := by linarith
  let M := (flareHomeo (c : ℝ) (m : ℝ) (h : ℝ) hm hh).onePointCongr
  intro z hz
  obtain ⟨u,hu,rfl⟩ := hinside hz
  have hu' : pt u ∈ closure (onSphere (hCap (ρ : ℝ))) := by
    rw [onSphere_hCap,closure_semi hρ]
    exact ⟨u,⟨hu.2,(mem_ball_zero_iff.1 hu.1).le⟩,rfl⟩
  have hpt : pt (flareHomeo (c : ℝ) (m : ℝ) (h : ℝ) hm hh u) = M (pt u) := rfl
  rw [hpt]
  change M (pt u) ∈ closure (onSphere (flaredWindow _ _ _ _ hm hh)) ∧
    M (pt u) ∉ (flaredArc (c : ℝ) (m : ℝ) (h : ℝ) (ρ : ℝ)).trace
  rw [flaredWindow_sphere,← M.image_closure,flaredArc_trace hm hh hρ]
  refine ⟨⟨_,hu',rfl⟩,?_⟩
  rintro ⟨w,hw,he⟩
  have hw' : w = pt u := M.injective he
  rw [hw'] at hw
  obtain ⟨t,ht,hte⟩ := mem_arc_trace hw
  have huEq := OnePoint.coe_injective hte
  have hnorm : ‖u‖ = (ρ : ℝ) := huEq.symm ▸ norm_arcF hρ.le t
  exact (mem_ball_zero_iff.1 hu.1).ne hnorm

end IGBlueprint.Lib.N4_6IndexedCover
