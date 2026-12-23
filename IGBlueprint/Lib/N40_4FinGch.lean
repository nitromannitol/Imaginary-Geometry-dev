import IGBlueprint.Lib.N40_4FinMob
import IGBlueprint.Lib.N5_3FinMatch

/-!
# Node 40.4: the chart of a gap is the chart of a lens after the chart of a pocket

`pocket_maps`: the coordinate of the chart of a right pocket. `gap_chart`: every lens between two rays is, in a lens of the lower
ray, a right pocket of the crossing of the upper ray, with the same chart.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N29_8Geo IGBlueprint.Lib.N48_1Fin
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N29_5Fin hiding exists_incident cell_of_incident

variable {c : Curve} {v : Pocket}

/-- The coordinate of the chart of a right pocket. -/
structure PMaps (c : Curve) (v : Pocket) : Prop where
  diff : DifferentiableOn ℂ (localCoord v.chart) H
  bij : BijOn (localCoord v.chart) H (points v.dom)
  cont : ContinuousOn (localCoord v.chart) (closure H \ {0})
  maps : MapsTo (localCoord v.chart) (closure H \ {0}) (closure H \ {0})
  eq : ∀ z ∈ closure H \ {0}, v.chart (pt z) = pt (localCoord v.chart z)
  right : ∀ x : ℝ, 0 < x → localCoord v.chart x = (v.atReal x : ℂ) ∧ 0 < v.atReal x ∧ realPt (v.atReal x) ∉ c.trace
  left : ∀ x : ℝ, x < 0 → pt (localCoord v.chart x) ∈ c.trace

theorem pocket_maps (hG : N5_3Fin.Good c) (hv : v.ofChord c) (hs : v.side = .right) : PMaps c v := by
  have hS := hv.2.2.2.2.1
  have hU := hS.1.1.1
  have hsub := N9_8.dom_subset hv
  have hcc : ContinuousOn v.chart (closure half) := hS.1.1.2
  have hin : ∀ z ∈ H, v.chart (pt z) ∈ onSphere v.dom := fun z hz => hU.2.2.1.mapsTo (N4_5.pt_mem_half hz)
  have hval : ∀ {q : Sph} {w : ℂ}, q = pt w → pt (value q) = q := fun h => by rw [h]; rfl
  have hH : ∀ z ∈ H, v.chart (pt z) = pt (localCoord v.chart z) ∧ localCoord v.chart z ∈ points v.dom := fun z hz => by
    obtain ⟨w, hw, he⟩ := hin z hz
    have : localCoord v.chart z = w := by show value (v.chart (pt z)) = w; rw [← he]; rfl
    rw [this]; exact ⟨he.symm, hw⟩
  have hR : ∀ x : ℝ, 0 < x → localCoord v.chart x = (v.atReal x : ℂ) ∧ 0 < v.atReal x ∧ realPt (v.atReal x) ∉ c.trace ∧
      v.chart (pt x) = pt (localCoord v.chart x) := fun x hx => by
    have hray : x ∈ v.side.ray := hs ▸ mem_ray.1.2 hx
    obtain ⟨h1, h2, h3⟩ := N5_3Fin.coord_base hv hray
    exact ⟨h2, mem_ray.1.1 (hs ▸ h3), fun h => disjoint_left.1 hv.2.2.2.2.2.2.1 (N5_3Fin.base_coord hv hray) h, by rw [h2]; exact h1⟩
  have hL : ∀ x : ℝ, x < 0 → ∃ w : ℂ, w ≠ 0 ∧ v.chart (pt x) = pt w ∧ pt w ∈ c.trace := fun x hx => by
    have h1 : v.chart (realPt x) ∈ bank v.chart v.side.opp := by
      refine ⟨_, ⟨x, ?_, rfl⟩, rfl⟩
      rw [hs]; exact mem_ray.2.2 hx
    rw [hv.2.2.2.2.2.2.2.1] at h1
    change _ ∈ (c.part v.first v.last).openTrace at h1
    rw [N4_5B.openTrace_part hG.1 hv.1 hv.2.1 hv.2.2.1] at h1
    obtain ⟨u, hu, e⟩ := h1
    set t := v.first + (v.last - v.first) * u
    have hlt := sub_pos.2 hv.2.1
    have ht : t ∈ Ioo (0 : ℝ) 1 := by
      constructor
      · have := mul_pos hlt hu.1; have := hv.1; show 0 < v.first + (v.last - v.first) * u; linarith
      · have := mul_lt_mul_of_pos_left hu.2 hlt; have := hv.2.2.1; show v.first + (v.last - v.first) * u < 1; linarith
    have n1 : c.run t ≠ pole := fun h => by
      have h2 : c.run 1 = pole := hG.2.2.1
      exact ht.2.ne (hG.1 (Ioo_subset_Icc_self ht) ⟨zero_le_one, le_rfl⟩ (h.trans h2.symm))
    have n0 : c.run t ≠ pt 0 := fun h => by
      have h2 : c.run 0 = pt 0 := hG.2.1
      exact ht.1.ne' (hG.1 (Ioo_subset_Icc_self ht) ⟨le_rfl, zero_le_one⟩ (h.trans h2.symm))
    have e1 := N4_5.pt_value' n1
    refine ⟨value (c.run t), fun h => n0 (by rw [← e1, h]), ?_, ?_⟩
    · rw [e1]; exact e.symm
    · rw [e1]; exact N9_8.run_mem_trace c t
  have hL' : ∀ x : ℝ, x < 0 → localCoord v.chart x ≠ 0 ∧ v.chart (pt x) = pt (localCoord v.chart x) ∧
      pt (localCoord v.chart x) ∈ c.trace := fun x hx => by
    obtain ⟨w, h1, h2, h3⟩ := hL x hx
    have : localCoord v.chart x = w := by show value (v.chart (pt x)) = w; rw [h2]; rfl
    rw [this]; exact ⟨h1, h2, h3⟩
  have heq : ∀ z ∈ closure H \ {0}, v.chart (pt z) = pt (localCoord v.chart z) := fun z hz => by
    rcases real_cases hz with h | ⟨x, rfl, h | h⟩
    · exact (hH z h).1
    · exact (hR x h).2.2.2
    · exact (hL' x h).2.1
  have hbij : BijOn (localCoord v.chart) H (points v.dom) := by
    refine ⟨fun z hz => (hH z hz).2, fun z hz w hw he => ?_, fun w hw => ?_⟩
    · have h1 : v.chart (pt z) = v.chart (pt w) := by rw [(hH z hz).1, (hH w hw).1, he]
      exact OnePoint.coe_injective (hU.2.2.1.injOn (N4_5.pt_mem_half hz) (N4_5.pt_mem_half hw) h1)
    · obtain ⟨_, ⟨z, hz, rfl⟩, he⟩ := hU.2.2.1.surjOn (show pt w ∈ onSphere v.dom from ⟨w, hw, rfl⟩)
      have hz : z ∈ H := hz
      exact ⟨z, hz, OnePoint.coe_injective ((hH z hz).1.symm.trans he)⟩
  refine ⟨fun z hz => ?_, hbij, fun z hz => ?_, fun z hz => ?_, heq, fun x hx => ⟨(hR x hx).1, (hR x hx).2.1, (hR x hx).2.2.1⟩,
    fun x hx => (hL' x hx).2.2⟩
  · refine (hU.2.2.2.2 z (N4_5.pt_mem_half hz) ?_).differentiableWithinAt
    rw [(hH z hz).1]; exact OnePoint.coe_ne_infty _
  · have h1 : ContinuousWithinAt v.chart (closure half) (pt z) := hcc _ (N4_5.pt_mem_closure_half (mem_clH.1 hz.1))
    have h2 : ContinuousWithinAt (v.chart ∘ pt) (closure H \ {0}) z :=
      h1.comp OnePoint.continuous_coe.continuousWithinAt fun w hw => N4_5.pt_mem_closure_half (mem_clH.1 hw.1)
    exact (N4_5.continuousAt_value (by rw [Function.comp_apply, heq z hz]; exact OnePoint.coe_ne_infty _)).comp_continuousWithinAt h2
  · rcases real_cases hz with h | ⟨x, rfl, h | h⟩
    · exact H_sub (hsub (hH z h).2).1
    · rw [(hR x h).1]; exact real_mem (hR x h).2.1.ne'
    · obtain ⟨h1, h2, h3⟩ := hL' x h
      refine ⟨?_, h1⟩
      have h4 := hG.2.2.2 h3
      rcases N5_3Fin.half_cases h4 with ⟨w, hw, e⟩ | e | ⟨y, e⟩
      · have : localCoord v.chart x = w := (OnePoint.coe_injective e).symm
        rw [this]; exact subset_closure hw
      · exact absurd e (OnePoint.coe_ne_infty _)
      · have : localCoord v.chart x = (y : ℂ) := OnePoint.coe_injective e
        rw [this]; exact mem_clH.2 (by simp)

variable {p : Seed} {θ ψ : ℝ} {a c : PlaneRay} {l m : Lens}

/-- A point of the right wall of a lens between two lines is off the upper line. -/
theorem right_free {A B : Passage} (ha : ProperLine A.pos) (hC : ProperLine B.pos) (hac : Below A.pos B.pos) (hm : m.incident A B)
    {x : ℝ} (hx : 0 < x) : m.liftMap x ∉ range B.pos := by
  rintro ⟨u, hu⟩
  obtain ⟨s₀, s₁, t₀, t₁, C, hen, hex, -⟩ := cell_of_incident ha hC hac hm
  obtain ⟨hL, -⟩ := exists_walls (l := m) ha hC hm.1 hm.2.2
  have h1 : m.chart (realPt x) ∈ bank m.chart .right := ⟨_, ⟨x, mem_ray.1.2 hx, rfl⟩, rfl⟩
  rw [← hm.2.2.2.2.1, hen, hex, (between_eq ha C.s0I C.s1I C.slt).2] at h1
  obtain ⟨_, ⟨s, hs, rfl⟩, h2⟩ := h1
  have h3 := hL.chart x (real_mem hx.ne')
  obtain ⟨t, ht, rfl⟩ := N29_5Fin.exists_lt u
  refine C.free s hs t (Ioo_subset_Icc_self ht) ?_
  rw [lineArc_mid ht, hu]
  exact OnePoint.coe_injective (h2.trans h3)

/-- **Every lens between two rays is a right pocket in a lens of the lower ray, with the same chart.** -/
theorem gap_chart (hP : Pair p θ ψ a c) (hl : l.incident (sheets p θ a.sequence 0) (sheets p θ a.sequence 1))
    (hm : m.incident (sheets p θ a.sequence 0) (sheets p ψ c.sequence 0)) (hd : (points m.dom ∩ points l.dom).Nonempty) :
    ∃ v : Pocket, v.ofChord (l.transit p ψ c.sequence) ∧ v.side = .right ∧ l.liftMap '' points v.dom = points m.dom ∧
      ∀ z ∈ closure H \ {0}, m.liftMap z = l.liftMap (localCoord v.chart z) := by
  have ea := sheet_zero hP.old p θ
  have ec := sheet_zero hP.new p ψ
  have hA : ProperLine (sheets p θ a.sequence 0).pos := ea ▸ hP.old.line
  have hC : ProperLine (sheets p ψ c.sequence 0).pos := ec ▸ hP.new.line
  have hac : Below (sheets p θ a.sequence 0).pos (sheets p ψ c.sequence 0).pos := by rw [ea, ec]; exact hP.below.1
  obtain ⟨z₀, h1, h2⟩ := hd
  have hU : points m.dom = connectedComponentIn (Gap a.tipLog c.tipLog) z₀ := by
    obtain ⟨x, -, hx⟩ := hm.2.1
    have e : (sheets p θ a.sequence 0).gapRegion (sheets p ψ c.sequence 0) = Gap a.tipLog c.tipLog := by
      show Gap (sheets p θ a.sequence 0).pos (sheets p ψ c.sequence 0).pos = _; rw [ea, ec]
    rw [e] at hx
    rw [hx] at h1 ⊢
    exact connectedComponentIn_eq h1
  have hz : z₀ ∈ Gap a.tipLog c.tipLog := connectedComponentIn_subset _ _ (hU ▸ h1)
  obtain ⟨v, hv, hs, hV⟩ := pocket_over hP hl hz h2
  have hG := crossing_good hP hl
  obtain ⟨hL, -⟩ := exists_cellmap hP.old p θ hl
  obtain ⟨hM, τ, σ, W⟩ := exists_walls (l := m) hA hC hm.1 hm.2.2
  have B := pocket_maps hG hv hs
  have hsub := N9_8.dom_subset hv
  have hbl : BijOn l.liftMap (points v.dom) (points m.dom) := by
    rw [hU, ← hV]
    exact (hL.inj.mono fun z hz => H_sub (hsub hz).1).bijOn_image
  obtain ⟨r, hr, he⟩ := chart_dil (F := m.liftMap) (G := l.liftMap ∘ localCoord v.chart) (V := points m.dom)
    (S := range c.tipLog) hM.diff ⟨hM.maps, hM.inj.mono H_sub, hM.surj⟩
    (hL.diff.comp B.diff fun z hz => (hsub (B.bij.mapsTo hz)).1) (hbl.comp B.bij) hM.cont (hL.cont.comp B.cont B.maps)
    (fun x hx => ec ▸ right_free hA hC hac hm hx)
    (fun x hx => by rw [W.left x hx, ec]; exact ⟨_, rfl⟩)
    (fun x hx => by
      rintro ⟨u, hu⟩
      obtain ⟨b1, b2, b3⟩ := B.right x hx
      rw [Function.comp_apply, b1] at hu
      exact b3 (of_line hP hl (real_mem b2.ne') hu))
    (fun x hx => by
      obtain ⟨u, hu⟩ := to_line hP hl (B.maps (real_mem hx.ne)).2 (B.left x hx)
      exact ⟨u, hu⟩)
  obtain ⟨q, q1, q2, q3, q4⟩ := N5_3Fin.exists_dil hv hr
  refine ⟨q, q1, q2.trans hs, by rw [q3, hV, hU], fun z hz => ?_⟩
  rw [he z hz, Function.comp_apply]
  congr 1
  show value (v.chart (pt (r * z))) = value (q.chart (pt z))
  rw [q4 (N4_5.pt_mem_closure_half (mem_clH.1 hz.1))]; rfl

end IGBlueprint.Lib.N40_4Fin
