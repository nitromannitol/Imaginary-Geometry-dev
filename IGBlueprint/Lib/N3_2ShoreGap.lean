import IGBlueprint.Lib.N3_2ShoreBase
import IGBlueprint.Lib.N6_6Pocket
import IGBlueprint.Lib.N6_6Region

/-! Existence and uniqueness of the incident domain for each missing interval. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace IGBlueprint.Lib.N3_2

variable {c : Curve} {t a b : ℝ}

theorem gap_ends (hc : Free c) (ht : t ∈ unitInterval) (hn : t ∉ contacts c) :
    ∃ a ∈ contacts c, ∃ b ∈ contacts c, t ∈ Ioo a b ∧ Disjoint (Ioo a b) (contacts c) := by
  obtain ⟨h0,h1⟩ := end_contacts hc.2.1
  obtain ⟨a,⟨ha,hat⟩,hma⟩ := ((contacts_compact c).inter_right (isClosed_Iic (a := t))).exists_isMaxOn
    ⟨0,h0,ht.1⟩ continuous_id.continuousOn
  obtain ⟨b,⟨hb,hbt⟩,hmb⟩ := ((contacts_compact c).inter_right (isClosed_Ici (a := t))).exists_isMinOn
    ⟨1,h1,ht.2⟩ continuous_id.continuousOn
  refine ⟨a,ha,b,hb,⟨lt_of_le_of_ne hat (fun h => hn (h ▸ ha)),
    lt_of_le_of_ne hbt (fun h => hn (h.symm ▸ hb))⟩,disjoint_left.2 ?_⟩
  intro u hu huc
  rcases le_total u t with h|h
  · exact hu.1.not_ge (hma ⟨huc,h⟩)
  · exact hu.2.not_ge (hmb ⟨huc,h⟩)

theorem between_contacts (hc : Free c) (ha : a ∈ contacts c) (hb : b ∈ contacts c)
    (hab : a < b) (hd : Disjoint (Ioo a b) (contacts c)) :
    ∃ p : Pocket, p.ofChord c ∧ p.side = .left ∧ p.first = a ∧ p.last = b := by
  have hm := contact_order hc
  obtain ⟨r,har,hrb⟩ := exists_between (hm ha hb hab)
  have hr : r ∈ heightOf '' negativeShore := by
    have hconn : IsPreconnected negativeShore := by
      have h : Side.left.ray = Iio 0 := by ext x; simp [Side.ray,Side.sign]
      unfold negativeShore Side.physicalRay
      rw [h]
      exact (isPreconnected_Iio.image _ (OnePoint.continuous_coe.comp Complex.continuous_ofReal).continuousOn).closure
    exact (hconn.image _ (height_cont.mono negative_subset)).ordConnected.out
      (mem_image_of_mem _ ha.2) (mem_image_of_mem _ hb.2) ⟨har.le,hrb.le⟩
  obtain ⟨z,hz,rfl⟩ := hr
  have hmiss : z ∉ c.trace := by
    rintro ⟨u,hu,rfl⟩
    have huc : u ∈ contacts c := ⟨hu,hz⟩
    exact disjoint_left.1 hd ⟨(hm.lt_iff_lt ha huc).1 har,(hm.lt_iff_lt huc hb).1 hrb⟩ huc
  rcases negative_cases hz with rfl|⟨x,hx,rfl⟩
  · exact (hmiss (hc.2.1.2.1 ▸ N9_8.run_mem_trace c 1)).elim
  obtain ⟨p,hp,hxp,-⟩ := N6_6Pocket.exists_ispec hc.1 hc.2.1.1 hc.2.1.2.1 hc.2.1.2.2 hmiss
  have hs : p.side = .left := by
    obtain ⟨y,hy,he⟩ := hp.2.2.2.2.2.1 hxp
    have e := N4_5D.realPt_inj he
    subst y
    cases h : p.side with
    | left => rfl
    | right => exact (hx.not_gt (by simpa [h,Side.ray,Side.sign] using hy)).elim
  have hmem := mem_image_of_mem heightOf hxp
  rw [height_base hc hp hs] at hmem
  obtain ⟨hf,hl⟩ := left_contacts hp hs
  have hd' := disjoint_left.1 (gap_left hc hp hs)
  have hfb := (hm.lt_iff_lt hf hb).1 (hmem.1.trans hrb)
  have hal := (hm.lt_iff_lt ha hl).1 (har.trans hmem.2)
  refine ⟨p,hp,hs,le_antisymm (le_of_not_gt fun h => disjoint_left.1 hd ⟨h,hfb⟩ hf)
    (le_of_not_gt fun h => hd' ⟨h,hal⟩ ha),le_antisymm (le_of_not_gt fun h => hd' ⟨hfb,h⟩ hb)
    (le_of_not_gt fun h => disjoint_left.1 hd ⟨hal,h⟩ hl)⟩

end IGBlueprint.Lib.N3_2
