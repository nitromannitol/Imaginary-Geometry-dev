import IGBlueprint.Lib.N37_4FinPsD

/-!
# Node 37.4, `LensStep` and `ChordStep`: the lens of a closed face is a lens of the plane ray

`lens_dom`: the domain of a lens with the walls of a pocket. `Rays.sealed_based`: the sealed lens of a closed face is an incident calibrated lens
of each ray of the plane which is the first ray up to the closing times. This includes a face which opens at the seed.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped NNReal Real
open InteractingSLE.WangWu (jordanIn)

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N29_8Lens
  IGBlueprint.Lib.N29_8Prop IGBlueprint.Lib.N28_1Fin IGBlueprint.Lib.N25_6Fin

variable {e : PlaneRay} {T s₀ s₁ t₀ t₁ : ℝ} {U : Window} {a : Ray}

/-- **The domain of a lens with the walls of a pocket.** -/
theorem lens_dom (h : Ln e) (P : Pck e T s₀ s₁ t₀ t₁) {l : Lens} (hv : l.valid) (hen : l.entry = pt (lineArc e.tipLog s₀))
    (hex : l.exit = pt (lineArc e.tipLog s₁)) (hr : bank l.chart .right = pt '' (lineArc e.tipLog '' Ioo s₀ s₁))
    (hl : bank l.chart .left = pt '' (lineArc (deck 1 ∘ e.tipLog) '' Ioo t₀ t₁)) (hd : Disjoint l.physical (e.trace T)) :
    points l.dom = pk ⁻¹' jordanIn (loop e.tipLog (deck 1 ∘ e.tipLog) s₀ s₁ t₀ t₁) := by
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
  rw [← h1.antisymm h2, hD, preimage_image_eq _ pk_injective]

theorem deck_zero' (z : ℂ) : deck 0 z = z := by simp [deck]

namespace Rays
variable (r : Rays U a)
include r

/-- **The sealed lens of a closed face is a lens of the plane ray.** -/
theorem sealed_based {p : Seed} {d : SlitFace} (hd : d.valid p U a) {v : ℝ × ℝ} (hv : d.closes = some v) (m : Mate U a T e) (h1 : v.1 ≤ T)
    (h2 : v.2 ≤ T) {l : Lens} (hs : d.sealed p U a v l) : ∃ s₀ s₁ t₀ t₁, Pck e T s₀ s₁ t₀ t₁ ∧ d.opens = opn s₀ t₀ ∧ v = (lt s₁, lt t₁) ∧
      l.entry = pt (lineArc e.tipLog s₀) ∧ l.exit = pt (lineArc e.tipLog s₁) ∧ bank l.chart .right = pt '' (lineArc e.tipLog '' Ioo s₀ s₁) ∧
      bank l.chart .left = pt '' (lineArc (deck 1 ∘ e.tipLog) '' Ioo t₀ t₁) ∧ ∀ θ, l.based p θ e.sequence := by
  obtain ⟨s₀, s₁, t₀, t₁, P, ho, rfl, -⟩ := r.of_valid hd hv m h1 h2
  obtain ⟨hlv, hcal, -, hw, hen, hen', hex, -, hbf, -⟩ := hs
  have hfl := m.ln.fine.line
  have hgl := m.ln.line'
  have hc0 := P.cell.opening
  have hc1 := P.cell.closing
  have hs1 : s₁ ∈ Ioo (0 : ℝ) 1 := ⟨P.cell.s0.trans_lt P.cell.slt, P.s1⟩
  have hen1 : l.entry = pt (lineArc e.tipLog s₀) := by
    by_cases h0 : s₀ = 0
    · rw [hen' (by rw [ho, h0]; exact ite_eq_left rfl), h0, lineArc_zero]
    · have hs0 : s₀ ∈ Ioo (0 : ℝ) 1 := ⟨P.cell.s0.lt_of_ne' h0, P.cell.slt.trans P.s1⟩
      rw [hen (lt s₀, lt t₀) (by rw [ho]; exact ite_eq_right h0), lineArc_mid hs0, packed_eq,
        m.pos _ (((lt_lt_iff hs0 hs1).2 P.cell.slt).le.trans P.st)]
  have hex1 : l.exit = pt (lineArc e.tipLog s₁) := by rw [hex, lineArc_mid hs1, packed_eq, m.pos _ P.st]
  have hpk : ∀ (θ : ℝ) (j : ℤ) {t : ℝ}, t ≤ T → (Passage.logLine U a p 0 j).packedTo t = (sheets p θ e.sequence j).packedTo t :=
    fun θ j t ht => packedTo_congr fun u hu => by
      rw [(sheet_line m.ln.fine p θ j).2.1]; show deck j (Ray.logPath U a u) = deck j (e.tipLog u); rw [m.pos u (hu.trans ht)]
  have hz0 : ∀ θ, (sheets p θ e.sequence 0).pos = e.tipLog := sheet_zero m.ln.fine p
  have hz1 : ∀ θ, (sheets p θ e.sequence 1).pos = deck 1 ∘ e.tipLog := fun θ => (sheet_line m.ln.fine p θ 1).2.1
  have hr : bank l.chart .right = pt '' (lineArc e.tipLog '' Ioo s₀ s₁) := by
    have w0 := (wall_to (a := sheets p 0 e.sequence 0) (by rw [hz0]; exact hfl) P.cell.s0 P.cell.slt P.s1).2
    rw [hz0] at w0
    rw [← hw.2.2.1, hpk 0 0 h1, hen1, hex1]; exact w0
  have hl : bank l.chart .left = pt '' (lineArc (deck 1 ∘ e.tipLog) '' Ioo t₀ t₁) := by
    have w1 := (wall_to (a := sheets p 0 e.sequence 1) (by rw [hz1]; exact hgl) P.cell.t0 P.cell.tlt P.t1).2
    rw [hz1] at w1
    rw [← hw.2.2.2, hpk 0 1 h2, hen1, hex1, hc0, hc1]; exact w1
  have hdom := lens_dom m.ln P hlv hen1 hex1 hr hl (Disjoint.mono_right (r.trace_range m) hbf)
  refine ⟨s₀, s₁, t₀, t₁, P, ho, rfl, hen1, hex1, hr, hl, fun θ => ⟨⟨hlv, ?_, ?_⟩, ?_, ?_⟩⟩
  · obtain ⟨_, w, hw, -⟩ := P.reg_ne m.ln
    rw [gap_sheets m.ln.fine, hdom, ← P.cell.comp_eq hfl hgl m.ln.below hw]
    obtain ⟨y, hy, he⟩ := P.cell.inside_gap hfl hgl m.ln.below hw
    exact ⟨w, pk_injective he ▸ hy, rfl⟩
  · have b0 := between_eq (a := sheets p θ e.sequence 0) (by rw [hz0]; exact hfl) P.cell.s0I P.cell.s1I P.cell.slt
    have b1 := between_eq (a := sheets p θ e.sequence 1) (by rw [hz1]; exact hgl) P.cell.t0I P.cell.t1I P.cell.tlt
    have c0 := (precedes_iff (a := sheets p θ e.sequence 0) (by rw [hz0]; exact hfl) P.cell.s0I P.cell.s1I).2 P.cell.slt.le
    have c1 := (precedes_iff (a := sheets p θ e.sequence 1) (by rw [hz1]; exact hgl) P.cell.t0I P.cell.t1I).2 P.cell.tlt.le
    rw [hz0] at b0 c0
    rw [hz1] at b1 c1
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hen1, hex1]; exact c0
    · rw [hen1, hex1, hc0, hc1]; exact c1
    · rw [hen1, hex1, hr]; exact b0.2
    · rw [hen1, hex1, hl, hc0, hc1]; exact b1.2
  · intro s _ t _ hst x hx y hy hxs hyt
    rw [hz0] at hxs hyt
    obtain ⟨w, -, a2, x', hx', a3⟩ := lift_wall P.cell.s0 P.s1.le hr hy
    have ht : t ≤ T := by
      have hx'' : x' ∈ Ioo (0 : ℝ) 1 := ⟨P.cell.s0.trans_lt hx'.1, hx'.2.trans P.s1⟩
      rw [← a2, hyt, lineArc_mid hx''] at a3
      rw [← hfl.inj (pk_injective a3)]
      exact ((lt_lt_iff hx'' hs1).2 hx'.2).le.trans P.st
    have h3 := hcal.1 s (N28_2Fin.low_alive m.live (hst.le.trans ht)) t (N28_2Fin.low_alive m.live ht) hst x hx y hy
      (by rw [hxs, ← m.pos s (hst.le.trans ht)]; exact (deck_zero' _).symm) (by rw [hyt, ← m.pos t ht]; exact (deck_zero' _).symm)
    rw [← h3, (sheet_line m.ln.fine p θ 0).2.2]; exact (m.arg 0 s t hst ht).symm
  · intro s _ t _ hst x hx y hy hxs hyt
    rw [hz1] at hxs hyt
    obtain ⟨w, -, a2, x', hx', a3⟩ := lift_wall P.cell.t0 P.t1.le hl hy
    have ht : t ≤ T := by
      have hx'' : x' ∈ Ioo (0 : ℝ) 1 := ⟨P.cell.t0.trans_lt hx'.1, hx'.2.trans P.t1⟩
      rw [← a2, hyt, lineArc_mid hx''] at a3
      rw [← hgl.inj (pk_injective a3)]
      exact ((lt_lt_iff hx'' ⟨P.cell.t0.trans_lt P.cell.tlt, P.t1⟩).2 hx'.2).le.trans P.tt
    have h3 := hcal.2 s (N28_2Fin.low_alive m.live (hst.le.trans ht)) t (N28_2Fin.low_alive m.live ht) hst x hx y hy
      (by rw [hxs, Function.comp_apply, ← m.pos s (hst.le.trans ht)]; rfl) (by rw [hyt, Function.comp_apply, ← m.pos t ht]; rfl)
    rw [← h3, (sheet_line m.ln.fine p θ 1).2.2]; exact (m.arg 1 s t hst ht).symm

end Rays

end IGBlueprint.Lib.N37_4Fin
