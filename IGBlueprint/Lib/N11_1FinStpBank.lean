import IGBlueprint.Lib.N11_1FinStpLeg
import IGBlueprint.Lib.N11_1FinOneLau

/-! # Node 11.1, `Step`: the boundary values after a common trace

The maps `F t` have increasing real boundary values on the open set `J`: at the image of a genuine point `y`
outside `[l, r]` it is the image of `b t y`, and the edges are mapped to the edges. -/

set_option autoImplicit false
noncomputable section

open Set Metric Filter Topology Complex
open InteractingSLE hiding isMapOut_mapOut
open InteractingSLE.ConformalImage InteractingSLE.Sec7 InteractingSLE.HalfPlaneSep
open QuantumZipper (H Hbar)
open IGBlueprint.Lib.N4_1Chain

namespace IGBlueprint.Lib.N11_1FinStpLeg

open IGBlueprint.Lib.N11_1FinDefs IGBlueprint.Lib.N11_1FinOne IGBlueprint.Lib.N11_1FinStpBase
open IGBlueprint.Lib.N11_1FinStpHull IGBlueprint.Lib.N11_1FinStpRim

variable {k : ℝ} {s : Twin} {P : Set ℂ} {l r : ℝ}

theorem bd_eq {f : ℂ → ℂ} {v q : ℝ} (h : Tendsto f (𝓝[H] (v : ℂ)) (𝓝 (q : ℂ))) : bd f v = q := by
  have hne : (𝓝[H] (v : ℂ)).NeBot := neBot v
  have e : limUnder (𝓝[H] (v : ℂ)) f = (q : ℂ) := h.limUnder_eq
  rw [bd, e, ofReal_re]

theorem ext_in (h : s.Ok k) (t : Bool) {y : ℝ} (hy : y ∈ s.G) : Tendsto (s.f t) (𝓝[H] (y : ℂ)) (𝓝[H] ((s.b t y : ℝ) : ℂ)) :=
  tendsto_nhdsWithin_iff.2 ⟨h.ext t y hy, eventually_nhdsWithin_of_forall fun _ hz => h.maps t hz⟩

theorem mem_J_iff (hB : Blob P l r) {y : ℝ} (ho : Out l r y) : bv (Kc P) y ∈ J s P l r ↔ y ∈ s.G := by
  have hE := hB.edge
  refine ⟨?_, fun hy => Or.inr ⟨y, ⟨hy, ho⟩, rfl⟩⟩
  rintro (⟨h1, h2⟩ | ⟨u, ⟨hu, hu'⟩, e⟩)
  · rcases ho with ho | ho
    · have := hE.lt_lo ho; linarith
    · have := hE.hi_lt ho; linarith
  · by_contra hne
    exact bv_ne_bv hE.hull (hE.free u hu') (hE.free y ho) (fun e' => hne (e' ▸ hu)) e

section Leg

variable (h : s.Ok k) (hB : Blob P l r) (hP : P ⊆ s.dom)
include h hB hP

theorem F_out (t : Bool) {y : ℝ} (hy : y ∈ s.G) (ho : Out l r y) :
    Tendsto (F s P t) (𝓝[H] ((bv (Kc P) y : ℝ) : ℂ)) (𝓝 ((bv (Kt s P t) (s.b t y) : ℝ) : ℂ)) := by
  have hE' := (blob h hB hP t).edge
  exact (tendsto_bv hE'.hull (hE'.free _ ((out_iff h hB hP t hy).2 ho))).comp
    ((ext_in h t hy).comp (hB.edge.inv_tend (hB.edge.free y ho)))

theorem bd_out (t : Bool) {y : ℝ} (hy : y ∈ s.G) (ho : Out l r y) :
    bd (F s P t) (bv (Kc P) y) = bv (Kt s P t) (s.b t y) := bd_eq (F_out h hB hP t hy ho)

/-- The set `J` contains a neighborhood of the closed interval of `P`. -/
theorem exists_around : ∃ u v, u < lo (Kc P) l ∧ hi (Kc P) r < v ∧ Ioo u v ⊆ J s P l r := by
  obtain ⟨l', r', hl, hr, hGl, hGr⟩ := exists_beyond h hB hP
  have hE := hB.edge
  refine ⟨_, _, hE.lt_lo hl, hE.hi_lt hr, fun v hv => ?_⟩
  rcases lt_or_ge v (lo (Kc P) l) with h1 | h1
  · obtain ⟨y, hy, rfl⟩ := hE.exists_lo h1
    exact Or.inr ⟨y, ⟨hGl ⟨((hE.monoL.lt_iff_lt hl hy).1 hv.1).le, hy.le⟩, Or.inl hy⟩, rfl⟩
  rcases lt_or_ge (hi (Kc P) r) v with h2 | h2
  · obtain ⟨y, hy, rfl⟩ := hE.exists_hi h2
    exact Or.inr ⟨y, ⟨hGr ⟨hy.le, ((hE.monoR.lt_iff_lt hy hr).1 hv.2).le⟩, Or.inr hy⟩, rfl⟩
  · exact Or.inl ⟨h1, h2⟩

theorem isOpen_J : IsOpen (J s P l r) := by
  have hE := hB.edge
  obtain ⟨u, v, hu, hv, huv⟩ := exists_around h hB hP
  refine isOpen_iff_mem_nhds.2 fun q hq => ?_
  rcases hq with hq | ⟨y, ⟨hy, ho⟩, rfl⟩
  · exact mem_of_superset (Ioo_mem_nhds (hu.trans_le hq.1) (hq.2.trans_lt hv)) huv
  · obtain ⟨ε, hε, hG⟩ := Metric.isOpen_iff.1 h.op y hy
    rcases ho with ho | ho
    · set y₁ := y - ε / 2 with hy₁
      set y₂ := min (y + ε / 2) ((y + l) / 2) with hy₂
      have h1 : y₁ < y := by linarith
      have h2 : y < y₂ := lt_min (by linarith) (by linarith)
      have h3 : y₂ < l := (min_le_right _ _).trans_lt (by linarith)
      refine mem_of_superset (Ioo_mem_nhds (hE.monoL (h1.trans ho) ho h1) (hE.monoL ho h3 h2)) fun q hq => ?_
      obtain ⟨z, hz, rfl⟩ := hE.exists_lo (hq.2.trans (hE.lt_lo h3))
      have h4 := (hE.monoL.lt_iff_lt (h1.trans ho) hz).1 hq.1
      have h5 := (hE.monoL.lt_iff_lt hz h3).1 hq.2
      refine Or.inr ⟨z, ⟨hG ?_, Or.inl hz⟩, rfl⟩
      rw [mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [min_le_left (y + ε / 2) ((y + l) / 2)]
    · set y₁ := max (y - ε / 2) ((y + r) / 2) with hy₁
      set y₂ := y + ε / 2 with hy₂
      have h1 : y₁ < y := max_lt (by linarith) (by linarith)
      have h2 : y < y₂ := by linarith
      have h3 : r < y₁ := lt_of_lt_of_le (by linarith) (le_max_right _ _)
      refine mem_of_superset (Ioo_mem_nhds (hE.monoR h3 ho h1) (hE.monoR ho (ho.trans h2) h2)) fun q hq => ?_
      obtain ⟨z, hz, rfl⟩ := hE.exists_hi ((hE.hi_lt h3).trans hq.1)
      have h4 := (hE.monoR.lt_iff_lt h3 hz).1 hq.1
      have h5 := (hE.monoR.lt_iff_lt hz (ho.trans h2)).1 hq.2
      refine Or.inr ⟨z, ⟨hG ?_, Or.inr hz⟩, rfl⟩
      rw [mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [le_max_left (y - ε / 2) ((y + r) / 2)]

variable (hM : Mid s P l r)
include hM

theorem rim (t : Bool) : Rim (F s P t) (J s P l r) where
  diff := F_diff h hB hP t
  inj := F_inj h hB hP t
  maps := F_maps h hB hP t
  op := isOpen_J h hB hP
  im := fun _ hv => F_im h hB hP hM t hv

/-- The right edge is mapped to the right edge. -/
theorem bd_hi (t : Bool) : bd (F s P t) (hi (Kc P) r) = hi (Kt s P t) (s.b t r) := by
  have hE := hB.edge
  have hE' := (blob h hB hP t).edge
  have hr : r ∈ s.G := rG hB hP
  have h1 : hi (Kc P) r ∈ J s P l r := Or.inl ⟨hE.lo_le_hi, le_rfl⟩
  have h2 : Tendsto (fun y => bd (F s P t) (bv (Kc P) y)) (𝓝[>] r) (𝓝 (bd (F s P t) (hi (Kc P) r))) :=
    (((rim h hB hP hM t).cont.continuousAt ((isOpen_J h hB hP).mem_nhds h1)).tendsto.mono_left
      nhdsWithin_le_nhds).comp hE.tendR
  have hb : Tendsto (s.b t) (𝓝[>] r) (𝓝[>] s.b t r) :=
    tendsto_nhdsWithin_iff.2 ⟨((b_continuousAt (t := t) h hr).tendsto.mono_left nhdsWithin_le_nhds), by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (h.op.mem_nhds hr)] with y hy hyG
      exact h.mono t hr hyG hy⟩
  have h3 := (tendsto_nhdsWithin_iff.1 hE'.tendR).1.comp hb
  refine tendsto_nhds_unique h2 (h3.congr' ?_)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (h.op.mem_nhds hr)] with y hy hyG
  exact (bd_out h hB hP t hyG (Or.inr hy)).symm

/-- The left edge is mapped to the left edge. -/
theorem bd_lo (t : Bool) : bd (F s P t) (lo (Kc P) l) = lo (Kt s P t) (s.b t l) := by
  have hE := hB.edge
  have hE' := (blob h hB hP t).edge
  have hr : l ∈ s.G := lG hB hP
  have h1 : lo (Kc P) l ∈ J s P l r := Or.inl ⟨le_rfl, hE.lo_le_hi⟩
  have h2 : Tendsto (fun y => bd (F s P t) (bv (Kc P) y)) (𝓝[<] l) (𝓝 (bd (F s P t) (lo (Kc P) l))) :=
    (((rim h hB hP hM t).cont.continuousAt ((isOpen_J h hB hP).mem_nhds h1)).tendsto.mono_left
      nhdsWithin_le_nhds).comp hE.tendL
  have hb : Tendsto (s.b t) (𝓝[<] l) (𝓝[<] s.b t l) :=
    tendsto_nhdsWithin_iff.2 ⟨((b_continuousAt (t := t) h hr).tendsto.mono_left nhdsWithin_le_nhds), by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (h.op.mem_nhds hr)] with y hy hyG
      exact h.mono t hyG hr hy⟩
  have h3 := (tendsto_nhdsWithin_iff.1 hE'.tendL).1.comp hb
  refine tendsto_nhds_unique h2 (h3.congr' ?_)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (h.op.mem_nhds hr)] with y hy hyG
  exact (bd_out h hB hP t hyG (Or.inl hy)).symm

/-- On the interval of `P` the values lie between the edges. -/
theorem bd_mid (t : Bool) {v : ℝ} (hv : v ∈ Icc (lo (Kc P) l) (hi (Kc P) r)) :
    lo (Kt s P t) (s.b t l) ≤ bd (F s P t) v ∧ bd (F s P t) v ≤ hi (Kt s P t) (s.b t r) := by
  have hm := ((rim h hB hP hM t).mono (S := Icc (lo (Kc P) l) (hi (Kc P) r)) ordConnected_Icc
    subset_union_left).monotoneOn
  have hle := hB.edge.lo_le_hi
  rw [← bd_hi h hB hP hM t, ← bd_lo h hB hP hM t]
  exact ⟨hm ⟨le_rfl, hle⟩ hv hv.1, hm hv ⟨hle, le_rfl⟩ hv.2⟩

theorem bd_mono (t : Bool) : StrictMonoOn (bd (F s P t)) (J s P l r) := by
  have hE := hB.edge
  have hE' := (blob h hB hP t).edge
  have hoi := fun {y : ℝ} (hy : y ∈ s.G) => out_iff h hB hP t hy
  have hL : ∀ {y : ℝ}, y ∈ s.G → y < l → s.b t y < s.b t l := fun hy hyl => h.mono t hy (lG hB hP) hyl
  have hR : ∀ {y : ℝ}, y ∈ s.G → r < y → s.b t r < s.b t y := fun hy hyl => h.mono t (rG hB hP) hy hyl
  rintro _ (hu | ⟨u, ⟨hu, ho⟩, rfl⟩) _ (hv | ⟨v, ⟨hv, ho'⟩, rfl⟩) huv
  · exact (rim h hB hP hM t).mono (S := Icc (lo (Kc P) l) (hi (Kc P) r)) ordConnected_Icc
      subset_union_left hu hv huv
  · rw [bd_out h hB hP t hv ho']
    rcases ho' with ho' | ho'
    · exact absurd (huv.trans (hE.lt_lo ho')) (not_lt.2 hu.1)
    · exact (bd_mid h hB hP hM t hu).2.trans_lt (hE'.hi_lt (hR hv ho'))
  · rw [bd_out h hB hP t hu ho]
    rcases ho with ho | ho
    · exact (hE'.lt_lo (hL hu ho)).trans_le (bd_mid h hB hP hM t hv).1
    · exact absurd ((hE.hi_lt ho).trans huv) (not_lt.2 hv.2)
  · rw [bd_out h hB hP t hu ho, bd_out h hB hP t hv ho']
    rcases ho with ho | ho <;> rcases ho' with ho' | ho'
    · exact hE'.monoL (hL hu ho) (hL hv ho') (h.mono t hu hv ((hE.monoL.lt_iff_lt ho ho').1 huv))
    · exact hE'.across (hL hu ho) (hR hv ho')
    · exact absurd (hE.across ho' ho) huv.not_gt
    · exact hE'.monoR (hR hu ho) (hR hv ho') (h.mono t hu hv ((hE.monoR.lt_iff_lt ho ho').1 huv))

end Leg

end IGBlueprint.Lib.N11_1FinStpLeg
