import IGBlueprint.Lib.N37_4FinOut

/-!
# Node 37.4: all valid faces

`lens_reg`: a valid lens with the walls of a closed pocket, which misses the trace, is the lens of this pocket. `Rays.of_valid`: every valid
face with a closing is a closed pocket. `Rays.of_valid_none`: every other valid face is the last one, with the last pinch as opening.
`Rays.order`: two valid faces are ordered. `Rays.exists_valid`: each component is a valid face. `Rays.decomposition`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped NNReal Real
open InteractingSLE.WangWu (jordanIn)

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N29_8Lens
  IGBlueprint.Lib.N29_8Prop IGBlueprint.Lib.N28_1Fin IGBlueprint.Lib.N25_6Fin

variable {e : PlaneRay} {T T' s₀ s₁ t₀ t₁ : ℝ} {z : ℂ} {U : Window} {a : Ray}

/-- Two pockets with a common point coincide. -/
theorem reg_inj (h : Ln e) {s₀' s₁' t₀' t₁' : ℝ} (P : Pck e T s₀ s₁ t₀ t₁) (P' : Pck e T' s₀' s₁' t₀' t₁')
    (hz : z ∈ reg e s₀ s₁ t₀ t₁) (hz' : z ∈ reg e s₀' s₁' t₀' t₁') : s₀ = s₀' ∧ s₁ = s₁' ∧ t₀ = t₀' ∧ t₁ = t₁' := by
  obtain ⟨w, hw, rfl⟩ := hz
  obtain ⟨w', hw', he⟩ := hz'
  obtain ⟨y, hy, h1⟩ := P.cell.inside_gap h.fine.line h.line' h.below hw
  obtain ⟨y', hy', h1'⟩ := P'.cell.inside_gap h.fine.line h.line' h.below hw'
  obtain rfl := pk_injective h1
  obtain rfl := pk_injective h1'
  obtain rfl := (bijOn_gap h.fine.line h.below).injOn hy' hy he
  exact cell_eq h.fine.line h.line' h.below P.cell P'.cell hw hw'

/-- **A lens with the walls of a pocket.** -/
theorem lens_reg (h : Ln e) (P : Pck e T s₀ s₁ t₀ t₁) {l : Lens} (hv : l.valid) (hen : l.entry = pt (lineArc e.tipLog s₀))
    (hex : l.exit = pt (lineArc e.tipLog s₁)) (hr : bank l.chart .right = pt '' (lineArc e.tipLog '' Ioo s₀ s₁))
    (hl : bank l.chart .left = pt '' (lineArc (deck 1 ∘ e.tipLog) '' Ioo t₀ t₁)) (hd : Disjoint l.physical (e.trace T)) :
    l.physical = reg e s₀ s₁ t₀ t₁ := by
  set J := loop e.tipLog (deck 1 ∘ e.tipLog) s₀ s₁ t₀ t₁ with hJ
  have hjc : LQGMetric.JordanMap.IsJordanCurve J := P.jordan' h
  set D := pk '' points l.dom with hD
  have hDo : IsOpen D := isOpenMap_pk _ l.dom.isOpen
  have hDc : IsConnected D := (dom_connected hv).image _ continuous_pk.continuousOn
  have hDJ : Disjoint D J := disjoint_left.2 fun y ⟨w, hw, he⟩ hy =>
    disjoint_left.1 hd ⟨w, hw, rfl⟩ (P.loop_trace h (he ▸ hy))
  have hroom : l.room = pt '' D := by rw [hD, image_image]; rfl
  have hfr : frontier D ⊆ J := by
    intro y hy
    have hnot : y ∉ D := by rw [hDo.frontier_eq] at hy; exact hy.2
    have h1 : pt y ∈ closure l.room := by
      rw [hroom]; exact image_closure_subset_closure_image OnePoint.continuous_coe (mem_image_of_mem _ hy.1)
    have hbr : ∀ x ∈ Side.right.ray, l.chart (realPt x) = pt y → y ∈ J := fun x hx he => by
      have : pt y ∈ bank l.chart .right := ⟨_, ⟨x, hx, rfl⟩, he⟩
      rw [hr] at this
      obtain ⟨_, ⟨s, hs, rfl⟩, he⟩ := this
      exact Or.inl ⟨s, Ioo_subset_Icc_self hs, OnePoint.coe_injective he⟩
    have hbl : ∀ x ∈ Side.left.ray, l.chart (realPt x) = pt y → y ∈ J := fun x hx he => by
      have : pt y ∈ bank l.chart .left := ⟨_, ⟨x, hx, rfl⟩, he⟩
      rw [hl] at this
      obtain ⟨_, ⟨s, hs, rfl⟩, he⟩ := this
      exact Or.inr ⟨s, Ioo_subset_Icc_self hs, OnePoint.coe_injective he⟩
    obtain ⟨x, hx, he⟩ := hv.2.2.2.1.surjOn h1
    rcases x with _ | x
    · have h2 : l.exit = pt y := he
      rw [hex] at h2
      exact Or.inl ⟨s₁, right_mem_Icc.2 P.cell.slt.le, OnePoint.coe_injective h2⟩
    · have hx' : 0 ≤ x.im := N1_1.mem_closure_half hx
      rcases hx'.eq_or_lt with h0 | h0
      · have hre : x = ((x.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [← h0])
        have he' : l.chart (pt x) = pt y := he
        rcases lt_trichotomy x.re 0 with h3 | h3 | h3
        · exact hbl x.re (mem_ray.2.2 h3) (by show l.chart (pt _) = _; rw [← hre]; exact he')
        · have h2 : l.entry = pt y := by
            show l.chart (pt 0) = _
            rw [← he', hre, h3, Complex.ofReal_zero]
          rw [hen] at h2
          exact Or.inl ⟨s₀, left_mem_Icc.2 P.cell.slt.le, OnePoint.coe_injective h2⟩
        · exact hbr x.re (mem_ray.1.2 h3) (by show l.chart (pt _) = _; rw [← hre]; exact he')
      · exfalso
        obtain ⟨h2, h3⟩ := lift_open hv (show x ∈ H from h0)
        have h4 : y = pk (l.liftMap x) := OnePoint.coe_injective (he.symm.trans h3)
        exact hnot (h4 ▸ mem_image_of_mem _ h2)
  have h1 : D ⊆ jordanIn J := fun y hy => by
    have hyJ : y ∈ Jᶜ := disjoint_left.1 hDJ hy
    refine ⟨hyJ, ?_⟩
    have h2 : connectedComponentIn Jᶜ y ⊆ D := sub_of_frontier isPreconnected_connectedComponentIn ⟨y, mem_connectedComponentIn hyJ, hy⟩
      (disjoint_left.2 fun w hw hwf => connectedComponentIn_subset _ _ hw (hfr hwf))
    refine Metric.isBounded_ball.subset (h2.trans (Subset.trans ?_ Diam_subset_ball))
    rintro _ ⟨w, -, rfl⟩; exact pk_mem w
  have h2 : jordanIn J ⊆ D := by
    obtain ⟨y, hy⟩ := hDc.nonempty
    exact sub_of_frontier (InteractingSLE.WangWu.isPreconnected_jordanIn hjc) ⟨y, h1 hy, hy⟩
      (disjoint_left.2 fun w hw hwf => hw.1 (hfr hwf))
  have h3 : points l.dom = pk ⁻¹' jordanIn J := by
    rw [← h1.antisymm h2, hD, preimage_image_eq _ pk_injective]
  unfold Lens.physical reg
  rw [h3]

namespace Rays
variable (r : Rays U a)
include r

/-- **A valid face with a closing is a closed pocket.** -/
theorem of_valid {p : Seed} {d : SlitFace} (hd : d.valid p U a) {v : ℝ × ℝ} (hv : d.closes = some v) (m : Mate U a T e) (h1 : v.1 ≤ T)
    (h2 : v.2 ≤ T) : ∃ s₀ s₁ t₀ t₁, Pck e T s₀ s₁ t₀ t₁ ∧ d.opens = opn s₀ t₀ ∧ v = (lt s₁, lt t₁) ∧
      points d.C = reg e s₀ s₁ t₀ t₁ ∩ points U := by
  obtain ⟨-, k1, k2, k3, -⟩ := hd
  obtain ⟨hpv, hov, l, hs⟩ := k2 v hv
  obtain ⟨v1, v2⟩ := v
  obtain ⟨s₁, hs1, rfl⟩ := N29_5Fin.exists_lt v1
  obtain ⟨t₁, ht1, rfl⟩ := N29_5Fin.exists_lt v2
  have hc1 := (m.pinch_iff hs1 ht1 h1 h2).1 hpv
  have hfl := m.ln.fine.line
  have hgl := m.ln.line'
  obtain ⟨s₀, t₀, ho, h0s, h0t, hs01, ht01, hc0⟩ : ∃ s₀ t₀, d.opens = opn s₀ t₀ ∧ 0 ≤ s₀ ∧ 0 ≤ t₀ ∧ s₀ < s₁ ∧ t₀ < t₁ ∧
      lineArc e.tipLog s₀ = lineArc (deck 1 ∘ e.tipLog) t₀ := by
    rcases ho : d.opens with _ | ⟨u1, u2⟩
    · exact ⟨0, 0, (ite_eq_left rfl).symm, le_rfl, le_rfl, hs1.1, ht1.1, by rw [lineArc_zero, lineArc_zero]⟩
    · obtain ⟨s₀, hs0, rfl⟩ := N29_5Fin.exists_lt u1
      obtain ⟨t₀, ht0, rfl⟩ := N29_5Fin.exists_lt u2
      obtain ⟨h3, h4⟩ := hov _ ho
      have h3 : lt s₀ < lt s₁ := h3
      have h4 : lt t₀ < lt t₁ := h4
      exact ⟨s₀, t₀, (ite_eq_right hs0.1.ne').symm, hs0.1.le, ht0.1.le, (lt_lt_iff hs0 hs1).1 h3, (lt_lt_iff ht0 ht1).1 h4,
        (m.pinch_iff hs0 ht0 (h3.le.trans h1) (h4.le.trans h2)).1 (k1 _ ho)⟩
  have P : Pck e T s₀ s₁ t₀ t₁ := by
    refine ⟨⟨h0s, hs01, hs1.2.le, h0t, ht01, ht1.2.le, hc0, hc1, fun s hs t ht he => ?_⟩, hs1.2, ht1.2, h1, h2⟩
    have hsI : s ∈ Ioo (0 : ℝ) 1 := ⟨h0s.trans_lt hs.1, hs.2.trans hs1.2⟩
    have htI : t ∈ Ioo (0 : ℝ) 1 := mem_Ioo_of_Diam ht (he ▸ lineArc_mem hsI)
    have h5 : t < t₁ := contact_lt hfl hgl m.ln.below (Ioo_subset_Icc_self hsI) ht (Ioo_subset_Icc_self hs1) (Ioo_subset_Icc_self ht1)
      he hc1 hs.2
    have h6 : t₀ < t := contact_lt hfl hgl m.ln.below ⟨h0s, (hs01.trans hs1.2).le⟩ ⟨h0t, (ht01.trans ht1.2).le⟩
      (Ioo_subset_Icc_self hsI) ht hc0 he hs.1
    have h7 : lt s < lt s₁ := (lt_lt_iff hsI hs1).2 hs.2
    have h8 : lt t < lt t₁ := (lt_lt_iff htI ht1).2 h5
    refine k3 ⟨(lt s, lt t), (m.pinch_iff hsI htI (h7.le.trans h1) (h8.le.trans h2)).2 he, ⟨fun u hu => ?_, fun w hw => ?_⟩,
      ⟨fun u hu => ?_, fun w hw => ?_⟩⟩
    · rw [ho] at hu; obtain ⟨h0, rfl⟩ := opn_some hu
      simpa [SlitFace.time, Side.select] using (lt_lt_iff ⟨h0s.lt_of_ne' h0, hs01.trans hs1.2⟩ hsI).2 hs.1
    · obtain rfl := Option.some.inj (hv.symm.trans hw)
      simpa [SlitFace.time, Side.select] using h7
    · rw [ho] at hu; obtain ⟨h0, rfl⟩ := opn_some hu
      have h9 : t₀ ≠ 0 := by
        rintro rfl
        refine h0 (lineArc_injOn hfl ⟨h0s, (hs01.trans hs1.2).le⟩ ⟨le_rfl, zero_le_one⟩ ?_)
        rw [hc0, lineArc_zero, lineArc_zero]
      simpa [SlitFace.time, Side.select] using (lt_lt_iff ⟨h0t.lt_of_ne' h9, ht01.trans ht1.2⟩ htI).2 h6
    · obtain rfl := Option.some.inj (hv.symm.trans hw)
      simpa [SlitFace.time, Side.select] using h8
  refine ⟨s₀, s₁, t₀, t₁, P, ho, rfl, ?_⟩
  obtain ⟨hlv, -, -, hw, hen, hen', hex, -, hbf, hC⟩ := hs
  have hen1 : l.entry = pt (lineArc e.tipLog s₀) := by
    by_cases h0 : s₀ = 0
    · rw [hen' (by rw [ho, h0]; exact ite_eq_left rfl), h0, lineArc_zero]
    · have hs0 : s₀ ∈ Ioo (0 : ℝ) 1 := ⟨h0s.lt_of_ne' h0, hs01.trans hs1.2⟩
      rw [hen (lt s₀, lt t₀) (by rw [ho]; exact ite_eq_right h0), lineArc_mid hs0, packed_eq,
        m.pos _ (((lt_lt_iff hs0 hs1).2 hs01).le.trans h1)]
  have hex1 : l.exit = pt (lineArc e.tipLog s₁) := by rw [hex, lineArc_mid hs1, packed_eq, m.pos _ h1]
  have hpk : ∀ (j : ℤ) {t : ℝ}, t ≤ T → (Passage.logLine U a p 0 j).packedTo t = (sheets p 0 e.sequence j).packedTo t := fun j t ht =>
    packedTo_congr fun u hu => by
      rw [(sheet_line m.ln.fine p 0 j).2.1]; show deck j (Ray.logPath U a u) = deck j (e.tipLog u); rw [m.pos u (hu.trans ht)]
  have hz0 : (sheets p 0 e.sequence 0).pos = e.tipLog := sheet_zero m.ln.fine p 0
  have hz1 : (sheets p 0 e.sequence 1).pos = deck 1 ∘ e.tipLog := (sheet_line m.ln.fine p 0 1).2.1
  have w0 := (wall_to (a := sheets p 0 e.sequence 0) (by rw [hz0]; exact hfl) h0s hs01 hs1.2).2
  have w1 := (wall_to (a := sheets p 0 e.sequence 1) (by rw [hz1]; exact hgl) h0t ht01 ht1.2).2
  rw [hz0] at w0
  rw [hz1] at w1
  rw [hC, lens_reg m.ln P hlv hen1 hex1 ?_ ?_ (Disjoint.mono_right (r.trace_range m) hbf)]
  · rw [← hw.2.2.1, hpk 0 h1, hen1, hex1]; exact w0
  · rw [← hw.2.2.2, hpk 1 h2, hen1, hex1, hc0, hc1]; exact w1

end Rays
end IGBlueprint.Lib.N37_4Fin
