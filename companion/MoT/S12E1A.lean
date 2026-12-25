import IGBlueprint.Lib.N79_1RingUnique
import MoT.S13C0E
import MoT.Anc12Weld
import MoT.S12GA

/-!
# 12-E1, part A: the pieces of a configuration are the gaps between the contacts of the chord with a ray

For a piece `p` on the side `s`: `p.a s.opp, p.b s.opp` are its times on the chord, `p.a s, p.b s` those on the ray.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint MoT.Anc MoT.S13C0
open IGBlueprint.Lib.N5_3Fin (shore contacts contact_order height_inj shore_cases)
open IGBlueprint.Lib.N3_2 (heightOf)

namespace MoT.S12E1

variable {γ : ℝ} {R : Measure ℂ → HField} {x : Weld} {s : Side} {p p' : Piece}

theorem good (hx : Weldable γ R x) : Lib.N5_3Fin.Good x.c := ⟨hx.simple, hx.chord⟩

theorem wall_out (s : Side) (c : Curve) : walls (sideOf s) (fun _ : Fin 1 => c) s = rayCurve s := by
  cases s <;> simp [walls, sideOf, Side.select]

theorem wall_in (s : Side) (c : Curve) : walls (sideOf s) (fun _ : Fin 1 => c) s.opp = c := by
  cases s <;> simp [walls, sideOf, Side.select, Side.opp]

/-! ## The ray as a curve -/

theorem ray_eq (s : Side) : rayCurve s = alongRay s := by
  rw [rayCurve_ofFun]; rfl

theorem ray_zero (s : Side) : (rayCurve s).run 0 = pt 0 := by
  rw [ray_eq]; exact Lib.N14_1.alongRay_start s

theorem ray_one (s : Side) : (rayCurve s).run 1 = pole := by
  rw [ray_eq]; exact Lib.N14_1.alongRay_finish s

theorem ray_open (s : Side) : (rayCurve s).run '' Ioo 0 1 = s.physicalRay := by
  have := Lib.N14_1.alongRay_openTrace s
  rw [← ray_eq] at this; exact this

theorem ray_mem_shore (s : Side) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) : (rayCurve s).run v ∈ shore s := by
  rcases hv.1.eq_or_lt with rfl | h0
  · rw [ray_zero, show pt 0 = realPt 0 by simp [realPt]]; exact Lib.N14_1.zero_mem_closure_ray s
  rcases hv.2.eq_or_lt with rfl | h1
  · rw [ray_one]; exact Lib.N14_1.pole_mem_closure_ray s
  · exact subset_closure (ray_open s ▸ mem_image_of_mem _ ⟨h0, h1⟩)

/-- Every point of the closed ray has its time. -/
theorem ray_time {z : Sph} (hz : z ∈ shore s) : ∃ v ∈ Icc (0 : ℝ) 1, (rayCurve s).run v = z := by
  rcases shore_cases hz with rfl | ⟨a, ha, rfl⟩
  · exact ⟨1, ⟨zero_le_one, le_rfl⟩, ray_one s⟩
  rcases ha.eq_or_lt with h | h
  · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
    have : a = 0 := (mul_eq_zero.1 h.symm).resolve_left (Lib.N4_5G.sign_ne s)
    rw [ray_zero, this]; simp [realPt]
  · obtain ⟨v, hv, e⟩ : realPt a ∈ (rayCurve s).run '' Ioo 0 1 := by rw [ray_open]; exact ⟨a, h, rfl⟩
    exact ⟨v, Ioo_subset_Icc_self hv, e⟩

/-- The ray is run outwards, ends included. -/
theorem ray_height (s : Side) : StrictMonoOn (heightOf ∘ (rayCurve s).run) (Icc 0 1) := by
  obtain ⟨y, my, hy⟩ := ray_run s
  have hs : ∀ {a : ℝ}, |s.sign * a| = |a| := fun {a} => by rw [abs_mul, Lib.N14_1.abs_sign, one_mul]
  intro u hu v hv huv
  show heightOf ((rayCurve s).run u) < heightOf ((rayCurve s).run v)
  have hu1 : u < 1 := huv.trans_le hv.2
  have hv0 : 0 < v := hu.1.trans_lt huv
  have e0 : (rayCurve s).run 0 = realPt 0 := by rw [ray_zero]; simp [realPt]
  rcases hv.2.eq_or_lt with rfl | hv1
  · rw [ray_one, Lib.N3_2.height_infty]
    rcases hu.1.eq_or_lt with rfl | hu0
    · rw [e0]; exact Lib.N3_2.real_height_lt _
    · rw [(hy u ⟨hu0, hu1⟩).2]; exact Lib.N3_2.real_height_lt _
  · rw [(hy v ⟨hv0, hv1⟩).2]
    have hp := (hy v ⟨hv0, hv1⟩).1
    rcases hu.1.eq_or_lt with rfl | hu0
    · rw [e0]; refine Lib.N5_3Fin.height_abs ?_
      rw [hs, abs_zero]; exact abs_pos.2 hp.ne'
    · rw [(hy u ⟨hu0, hu1⟩).2]; refine Lib.N5_3Fin.height_abs ?_
      rw [hs, hs, abs_of_pos hp, abs_of_pos (hy u ⟨hu0, hu1⟩).1]
      exact my ⟨hu0, hu1⟩ ⟨hv0, hv1⟩ huv

/-- **Contacts have the same order on the chord and on the ray.** -/
theorem contact_lt (hx : Weldable γ R x) {t t' v v' : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (ht' : t' ∈ Icc (0 : ℝ) 1)
    (hv : v ∈ Icc (0 : ℝ) 1) (hv' : v' ∈ Icc (0 : ℝ) 1) (e : x.c.run t = (rayCurve s).run v)
    (e' : x.c.run t' = (rayCurve s).run v') : t < t' ↔ v < v' := by
  have h1 : t ∈ contacts s x.c := ⟨ht, by show _ ∈ shore s; rw [e]; exact ray_mem_shore s hv⟩
  have h2 : t' ∈ contacts s x.c := ⟨ht', by show _ ∈ shore s; rw [e']; exact ray_mem_shore s hv'⟩
  rw [← (contact_order (good hx)).lt_iff_lt h1 h2, ← (ray_height s).lt_iff_lt hv hv']
  simp only [Function.comp_apply, e, e']

/-! ## Components in the sphere and in the plane -/

theorem pt_comp {A : Set ℂ} {z : ℂ} (hz : z ∈ A) :
    pt '' connectedComponentIn A z = connectedComponentIn (pt '' A) (pt z) := by
  refine Subset.antisymm ?_ ?_
  · exact (isPreconnected_connectedComponentIn.image _ OnePoint.continuous_coe.continuousOn)
      |>.subset_connectedComponentIn (mem_image_of_mem _ (mem_connectedComponentIn hz))
        (image_mono (connectedComponentIn_subset _ _))
  · have hr : connectedComponentIn (pt '' A) (pt z) ⊆ range pt :=
      (connectedComponentIn_subset _ _).trans (image_subset_range _ _)
    have h1 : IsPreconnected (pt ⁻¹' connectedComponentIn (pt '' A) (pt z)) :=
      isPreconnected_connectedComponentIn.preimage_of_isOpenMap OnePoint.coe_injective
        OnePoint.isOpenEmbedding_coe.isOpenMap hr
    have h2 : pt ⁻¹' connectedComponentIn (pt '' A) (pt z) ⊆ A := fun w hw => by
      obtain ⟨w', h, e⟩ := connectedComponentIn_subset _ _ hw
      exact OnePoint.coe_injective e ▸ h
    have h3 := h1.subset_connectedComponentIn
      (show z ∈ _ from mem_connectedComponentIn (mem_image_of_mem _ hz)) h2
    intro w hw
    obtain ⟨w', rfl⟩ := hr hw
    exact mem_image_of_mem _ (h3 hw)

theorem half_sdiff (c : Curve) : half \ c.trace = pt '' (H \ c.finiteTrace) := by
  ext w
  constructor
  · rintro ⟨⟨z, hz, rfl⟩, hn⟩; exact ⟨z, ⟨hz, hn⟩, rfl⟩
  · rintro ⟨z, ⟨hz, hn⟩, rfl⟩; exact ⟨⟨z, hz, rfl⟩, hn⟩

theorem half_walls (s : Side) (c : Curve) :
    half \ ((walls (sideOf s) (fun _ : Fin 1 => c) .left).trace ∪
      (walls (sideOf s) (fun _ : Fin 1 => c) .right).trace) = half \ c.trace := by
  have h : ∀ s : Side, Disjoint half (rayCurve s).trace := fun s => by
    refine disjoint_left.2 ?_
    rintro z hz ⟨v, hv, rfl⟩
    exact S12G.shore_not_half (ray_mem_shore s hv) hz
  have h1 := wall_out s c
  have h2 := wall_in s c
  cases s
  · rw [h1, show walls (sideOf .left) (fun _ : Fin 1 => c) .right = c from h2, ← sdiff_sdiff, (h .left).sdiff_eq_left]
  · rw [h1, show walls (sideOf .right) (fun _ : Fin 1 => c) .left = c from h2, union_comm, ← sdiff_sdiff,
      (h .right).sdiff_eq_left]

/-- Every component is a pocket of the library. -/
theorem exists_pocket (hx : Weldable γ R x) {U : Region} (hU : IsComp (half \ x.c.trace) U) :
    ∃ q : Pocket, q.ofChord x.c ∧ onSphere q.dom = U := by
  obtain ⟨z, hz, rfl⟩ := hU
  rw [half_sdiff] at hz ⊢
  obtain ⟨w, hw, rfl⟩ := hz
  have hc := good hx
  obtain ⟨q, hq, e⟩ := Lib.N4_5H.all_pocket hc.1 hc.2.1 hc.2.2.1 hc.2.2.2
    (Lib.N6_6Rec.rec_of_simple hc.1 hc.2.1 hc.2.2.1 hc.2.2.2) ⟨w, hw, rfl⟩
  exact ⟨q, hq, by rw [← pt_comp hw, e]; rfl⟩

theorem pocket_comp {c : Curve} {q : Pocket} (hq : q.ofChord c) : IsComp (half \ c.trace) (onSphere q.dom) := by
  obtain ⟨z, hz, e⟩ := hq.2.2.2.1
  refine ⟨pt z, half_sdiff c ▸ mem_image_of_mem _ hz, ?_⟩
  rw [half_sdiff, ← pt_comp hz, ← e]; rfl

end MoT.S12E1
