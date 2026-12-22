import IGBlueprint.Pockets
import IGBlueprint.Lib.N30_1Subparts
import IGBlueprint.Lib.N34_3_ChordClear
import IGBlueprint.Lib.N34_3_LensShift

/-! Node 34.4: the left and right pockets of one chord are different
components. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N34_4

/-- Pockets on opposite sides of one chord are different components. -/
theorem sides_dom (c : Curve) (p p' : Pocket) (h : p.ofChord c) (h' : p'.ofChord c)
    (hs : p.side = .left) (hs' : p'.side = .right) : p.dom ≠ p'.dom := by
  intro hD
  obtain ⟨hf0, hfl, hl1, -, hst, hbase, -, hbank, -⟩ := h
  obtain ⟨-, -, -, -, hst', hbase', hdis', -, -⟩ := h'
  have hbij : BijOn p.chart half (onSphere p.dom) := hst.1.1.1.2.2.1
  have hbij' : BijOn p'.chart half (onSphere p.dom) := by
    rw [hD]
    exact hst'.1.1.1.2.2.1
  have hc : ContinuousOn p.chart (closure half) := hst.1.1.2
  have hc' : ContinuousOn p'.chart (closure half) := hst'.1.1.2
  have hi : InjOn p.chart (closure half) := hst.2
  have hi' : InjOn p'.chart (closure half) := hst'.2
  have himg : ∀ {f : SphereMap}, BijOn f half (onSphere p.dom) → ContinuousOn f (closure half) →
      f '' closure half = closure (onSphere p.dom) := fun {f} hb hcf => by
    refine Subset.antisymm ?_ ?_
    · rw [← hb.image_eq]
      exact ContinuousOn.image_closure hcf
    · have hK : IsClosed (f '' closure half) :=
        (isClosed_closure.isCompact.image_of_continuousOn hcf).isClosed
      refine closure_minimal ?_ hK
      rw [← hb.image_eq]
      exact image_mono subset_closure
  -- a point of the right base of the second pocket
  set y : Sph := realPt 1 with hy
  have hyr : y ∈ Side.right.physicalRay := ⟨1, by
    show 0 < Side.right.sign * 1
    norm_num [Side.sign], rfl⟩
  have hyc : y ∈ closure half := N4_5.pt_mem_closure_half (by simp)
  have hyn : y ∉ half := by
    rintro ⟨w, hw, e⟩
    have : w = 1 := by
      have := OnePoint.coe_injective e
      simpa using this
    rw [this] at hw
    have hw' : (0:ℝ) < (1:ℂ).im := hw
    simp at hw'
  set b : Sph := p'.chart y with hb
  have hbb : b ∈ p'.base := by
    unfold Pocket.base bank
    rw [hs']
    exact mem_image_of_mem _ hyr
  have hbD : b ∈ closure (onSphere p.dom) := by
    rw [← himg hbij' hc']
    exact mem_image_of_mem _ hyc
  have hbn : b ∉ onSphere p.dom := by
    rw [← hbij'.image_eq]
    rintro ⟨w, hw, e⟩
    exact hyn (hi' (subset_closure hw) hyc e ▸ hw)
  rw [← himg hbij hc] at hbD
  obtain ⟨x, hx, hxb⟩ := hbD
  have hxn : x ∉ half := fun hxh => hbn (hxb ▸ hbij.mapsTo hxh)
  have hbt : b ∉ c.trace := fun ht => disjoint_left.1 hdis' hbb ht
  have hmemf : p.first ∈ unitInterval := ⟨hf0, le_of_lt (lt_of_lt_of_le hfl hl1)⟩
  have hmeml : p.last ∈ unitInterval := ⟨le_of_lt (lt_of_le_of_lt hf0 hfl), hl1⟩
  have hxp : x ≠ pole := fun e => by
    have h2 : p.chart pole = c.run p.last := hst.1.2.2
    rw [e, h2] at hxb
    exact hbt ⟨_, hmeml, hxb⟩
  obtain ⟨r, hr⟩ := N34_3.real_of_mem_closure_half hx hxp hxn
  rcases lt_trichotomy r 0 with h0 | h0 | h0
  · -- the point lies on the left base, which is on the left ray
    have hbl : b ∈ p.base := by
      unfold Pocket.base bank
      rw [hs, ← hxb, hr]
      refine mem_image_of_mem _ ⟨r, ?_, rfl⟩
      show 0 < Side.left.sign * r
      simp [Side.sign, h0]
    have h1 := hbase hbl
    have h2 := hbase' hbb
    rw [hs] at h1
    rw [hs'] at h2
    obtain ⟨u, hu, e1⟩ := h1
    obtain ⟨v, hv, e2⟩ := h2
    have huv : u = v := by
      have := OnePoint.coe_injective (e1.trans e2.symm)
      exact_mod_cast this
    have hu' : 0 < Side.left.sign * u := hu
    have hv' : 0 < Side.right.sign * v := hv
    simp only [Side.sign] at hu' hv'
    rw [huv] at hu'
    linarith
  · have h2 : p.chart (pt 0) = c.run p.first := hst.1.2.1
    have : x = pt 0 := by
      rw [hr, h0]
      rfl
    rw [this, h2] at hxb
    exact hbt ⟨_, hmemf, hxb⟩
  · have harc : b ∈ bank p.chart p.side.opp := by
      rw [hs, ← hxb, hr]
      refine mem_image_of_mem _ ⟨r, ?_, rfl⟩
      show 0 < Side.right.sign * r
      simp [Side.sign, h0]
    rw [hbank] at harc
    exact hbt (N30_1Subparts.trace_part_subset hf0 hfl.le hl1
      (image_mono Ioo_subset_Icc_self harc))

end IGBlueprint.Lib.N34_4

end
