import IGBlueprint.Lib.N64_7FinBdy
import IGBlueprint.Lib.N19_4FinRim
import IGBlueprint.Lib.N56_3FinStrand
import IGBlueprint.Lib.N69_3FinJhl
import IGBlueprint.Lib.N77_3FinSecond
import IGBlueprint.Lib.N79_1FstGen
import IGBlueprint.Lib.N80_4FinChn
import MoT.S11C3C
import MoT.S12E1A
import MoT.S11JF

/-!
# 11.C3, part D: the charts of the two pieces of a chord

`c` is a curve which runs through a simple chord `η`. The piece on the side `s` is the component of the complement of `η` on that side;
its chart, read in the plane, is a chart in the sense of 11.J (`chart_of_piece`), and it runs along the whole curve (`piece_wall`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Bornology IGBlueprint
open QuantumZipper (IsSimpleChord)
open QuantumZipper.CA.Uniformizer (slitH chordSet leftComponent_eq)
open IGBlueprint.Lib
open scoped Classical

namespace MoT.S11C3

open Anc Sk11

variable {η : ℝ → ℂ} {c : Curve} {s : Side} {p : Piece}

theorem sign_sq (s : Side) : s.sign * s.sign = 1 := by cases s <;> simp [Side.sign]
theorem sign_opp (s : Side) : s.opp.sign = -s.sign := by cases s <;> simp [Side.sign, Side.opp]

/-! ## The curve -/

theorem Par.simple (hη : IsSimpleChord η) (h : Par η c) : c.Simple := by
  obtain ⟨θ, h1, h2, h3, h4⟩ := h
  have key : ∀ u ∈ Ico (0 : ℝ) 1, ∃ t, 0 ≤ t ∧ θ t = u ∧ c.run u = pt (η t) := fun u hu => by
    obtain ⟨t, ht, rfl⟩ := h2.symm.subset hu
    exact ⟨t, ht, rfl, h3 t ht⟩
  intro u hu v hv e
  rcases eq_or_lt_of_le hu.2 with rfl | hu1 <;> rcases eq_or_lt_of_le hv.2 with rfl | hv1
  · rfl
  · obtain ⟨t, -, -, h5⟩ := key v ⟨hv.1, hv1⟩
    rw [h4, h5] at e; exact absurd e (OnePoint.infty_ne_coe _)
  · obtain ⟨t, -, -, h5⟩ := key u ⟨hu.1, hu1⟩
    rw [h4, h5] at e; exact absurd e (OnePoint.coe_ne_infty _)
  · obtain ⟨t, h0, h5, h6⟩ := key u ⟨hu.1, hu1⟩
    obtain ⟨t', h0', h5', h6'⟩ := key v ⟨hv.1, hv1⟩
    rw [h6, h6'] at e
    rw [← h5, ← h5', hη.2.2.1 h0 h0' (OnePoint.coe_injective e)]

theorem Par.trace (h : Par η c) : c.trace = insert pole (pt '' chordSet η) := by
  obtain ⟨θ, h1, h2, h3, h4⟩ := h
  ext x; constructor
  · rintro ⟨u, hu, rfl⟩
    rcases eq_or_lt_of_le hu.2 with rfl | hu1
    · exact Or.inl h4
    · obtain ⟨t, ht, rfl⟩ := h2.symm.subset ⟨hu.1, hu1⟩
      exact Or.inr ⟨η t, ⟨t, ht, rfl⟩, (h3 t ht).symm⟩
  · rintro (rfl | ⟨_, ⟨t, ht, rfl⟩, rfl⟩)
    · exact ⟨1, ⟨zero_le_one, le_rfl⟩, h4⟩
    · exact ⟨θ t, Ico_subset_Icc_self (h2.subset ⟨t, ht, rfl⟩), h3 t ht⟩

theorem Par.half (h : Par η c) : half \ c.trace = pt '' slitH η := by
  rw [h.trace]
  ext x; constructor
  · rintro ⟨⟨z, hz, rfl⟩, h1⟩
    exact ⟨z, ⟨hz, fun h2 => h1 (Or.inr ⟨z, h2, rfl⟩)⟩, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    refine ⟨⟨z, hz.1, rfl⟩, ?_⟩
    rintro (h1 | ⟨w, hw, e⟩)
    · exact OnePoint.coe_ne_infty _ h1
    · exact hz.2 (OnePoint.coe_injective e ▸ hw)

/-- The curve meets the real line only at `0`. -/
theorem Par.real (hη : IsSimpleChord η) (h : Par η c) {x : ℝ} (hx : realPt x ∈ c.trace) : x = 0 := by
  rw [h.trace] at hx
  rcases hx with h1 | ⟨_, ⟨t, ht, rfl⟩, e⟩
  · exact absurd h1 (OnePoint.coe_ne_infty _)
  · have e : η t = (x : ℂ) := OnePoint.coe_injective e
    rcases eq_or_lt_of_le (show 0 ≤ t from ht) with rfl | h1
    · rw [hη.1] at e; exact (Complex.ofReal_eq_zero.1 e.symm)
    · have : 0 < (η t).im := hη.2.2.2.1 t h1
      rw [e] at this; simp at this

theorem Par.zero (h : Par η c) (hη : IsSimpleChord η) : c.run 0 = pt 0 := by
  obtain ⟨θ, h1, h2, h3, h4⟩ := h
  obtain ⟨t, ht, e⟩ := h2.symm.subset (show (0 : ℝ) ∈ Ico (0 : ℝ) 1 from ⟨le_rfl, one_pos⟩)
  have h5 : θ 0 ∈ Ico (0 : ℝ) 1 := h2.subset ⟨0, self_mem_Ici, rfl⟩
  have h6 : t = 0 := le_antisymm (not_lt.1 fun h7 => by
    have := h1 self_mem_Ici ht h7
    linarith [h5.1]) ht
  rw [← e, h6, h3 0 le_rfl, hη.1]

/-! ## The components -/

theorem slit_refl (η : ℝ → ℂ) : QuantumZipper.CA.Uniformizer.refl ⁻¹' slitH η = slitH (QuantumZipper.CA.Uniformizer.refl ∘ η) := by
  ext z
  show _ ∧ _ ↔ _ ∧ _
  rw [QuantumZipper.CA.Uniformizer.refl_mem_H_iff]
  refine and_congr Iff.rfl (not_congr ⟨?_, ?_⟩)
  · rintro ⟨t, ht, e⟩
    exact ⟨t, ht, by show QuantumZipper.CA.Uniformizer.refl (η t) = z; rw [e, QuantumZipper.CA.Uniformizer.refl_refl]⟩
  · rintro ⟨t, ht, e⟩
    exact ⟨t, ht, by rw [← e]; exact (QuantumZipper.CA.Uniformizer.refl_refl _).symm⟩

/-- Near a point of the open ray on the side `s` one is in the component on this side. -/
theorem near_ray (hη : IsSimpleChord η) (s : Side) {x : ℝ} (hx : 0 < s.sign * x) :
    ∃ δ > 0, ∀ w ∈ H, dist w (x : ℂ) < δ → w ∈ slitH η ∧ connectedComponentIn (slitH η) w = S11J.sideComp η s := by
  have left : ∀ {η : ℝ → ℂ}, IsSimpleChord η → ∀ {x : ℝ}, x < 0 →
      ∃ δ > 0, ∀ w ∈ H, dist w (x : ℂ) < δ → w ∈ slitH η ∧ connectedComponentIn (slitH η) w = QuantumZipper.leftComponent η := by
    intro η hη x hx
    obtain ⟨δ, hδ, h⟩ := QuantumZipper.CA.Kernel.mem_leftComponent_of_near_neg hη hx
    refine ⟨δ, hδ, fun w hw hd => ?_⟩
    have h1 := h w hw hd
    refine ⟨QuantumZipper.CA.Uniformizer.leftComponent_subset_slitH η h1, ?_⟩
    rw [leftComponent_eq hη] at h1 ⊢
    exact (connectedComponentIn_eq h1).symm
  cases s with
  | left => exact left hη (by have : 0 < (-1 : ℝ) * x := hx; linarith)
  | right =>
    obtain ⟨δ, hδ, h⟩ := left (QuantumZipper.CA.Uniformizer.isSimpleChord_refl_comp hη) (x := -x) (by have : 0 < (1 : ℝ) * x := hx; linarith)
    refine ⟨δ, hδ, fun w hw hd => ?_⟩
    let e : ℂ ≃ₜ ℂ := ⟨⟨QuantumZipper.CA.Uniformizer.refl, QuantumZipper.CA.Uniformizer.refl, QuantumZipper.CA.Uniformizer.refl_refl,
      QuantumZipper.CA.Uniformizer.refl_refl⟩, QuantumZipper.CA.Uniformizer.continuous_refl, QuantumZipper.CA.Uniformizer.continuous_refl⟩
    have h2 := h (e w) (QuantumZipper.CA.Uniformizer.refl_mem_H_iff.2 hw) (by
      rw [← QuantumZipper.CA.Uniformizer.refl_ofReal]
      have : e w - QuantumZipper.CA.Uniformizer.refl x = -(starRingEnd ℂ) (w - x) := by
        show -(starRingEnd ℂ) w - -(starRingEnd ℂ) (x : ℂ) = _
        rw [map_sub]; ring
      rw [dist_eq_norm, this, norm_neg, RCLike.norm_conj, ← dist_eq_norm]; exact hd)
    have h3 : e '' slitH η = slitH (QuantumZipper.CA.Uniformizer.refl ∘ η) := by rw [e.image_eq_preimage_symm, ← slit_refl]; rfl
    rw [← h3] at h2
    have h4 : w ∈ slitH η := by
      obtain ⟨v, hv, e1⟩ := h2.1
      rwa [← e.injective e1]
    refine ⟨h4, e.injective.image_injective ?_⟩
    rw [e.image_connectedComponentIn h4, h2.2, ← S11J.preimage_right, e.image_eq_preimage_symm]
    rfl

/-! ## The piece -/

theorem wall_ray (s : Side) (c : Curve) : walls (sideOf s) (fun _ : Fin 1 => c) s = rayCurve s := by
  cases s <;> simp [walls, sideOf, Side.select]
theorem wall_opp (s : Side) (c : Curve) : walls (sideOf s) (fun _ : Fin 1 => c) s.opp = c := by
  cases s <;> simp [walls, sideOf, Side.select, Side.opp]

theorem ray_zero (s : Side) : (rayCurve s).run 0 = pt 0 := by
  obtain ⟨ψ, hψ, h⟩ := Lib.N29_7Fin.run_ofFun (Lib.N14_1.continuousOn_rayFun s) (S13C0.rayFun_inj s)
  rw [S13C0.rayCurve_ofFun, h 0 ⟨le_rfl, zero_le_one⟩, hψ.zero, Lib.N14_1.rayFun_lt s one_pos]
  simp [realPt]
theorem ray_one (s : Side) : (rayCurve s).run 1 = pole := by
  obtain ⟨ψ, hψ, h⟩ := Lib.N29_7Fin.run_ofFun (Lib.N14_1.continuousOn_rayFun s) (S13C0.rayFun_inj s)
  rw [S13C0.rayCurve_ofFun, h 1 ⟨zero_le_one, le_rfl⟩, hψ.one]
  simp [Lib.N14_1.rayFun]

/-- The ray is run outwards, and completely. -/
theorem ray_run (s : Side) : ∃ y : ℝ → ℝ, StrictMonoOn y (Ioo 0 1) ∧ y '' Ioo 0 1 = Ioi 0 ∧
    ∀ u ∈ Ioo (0 : ℝ) 1, (rayCurve s).run u = realPt (s.sign * y u) := by
  obtain ⟨ψ, hψ, h⟩ := Lib.N29_7Fin.run_ofFun (Lib.N14_1.continuousOn_rayFun s) (S13C0.rayFun_inj s)
  have h1 : ∀ u ∈ Ioo (0 : ℝ) 1, ψ u ∈ Ioo (0 : ℝ) 1 := fun u hu => hψ.maps' hu
  refine ⟨fun u => ψ u / (1 - ψ u), fun u hu v hv huv => ?_, Subset.antisymm ?_ fun x hx => ?_, fun u hu => ?_⟩
  · have h3 := hψ.mono (Ioo_subset_Icc_self hu) (Ioo_subset_Icc_self hv) huv
    show ψ u / (1 - ψ u) < ψ v / (1 - ψ v)
    rw [div_lt_div_iff₀ (by linarith [(h1 u hu).2]) (by linarith [(h1 v hv).2])]
    linarith [mul_comm (ψ u) (ψ v)]
  · rintro _ ⟨u, hu, rfl⟩
    exact div_pos (h1 u hu).1 (by linarith [(h1 u hu).2])
  · have hx : 0 < x := hx
    obtain ⟨u, hu, e⟩ := intermediate_value_Ioo zero_le_one hψ.cont (show x / (1 + x) ∈ Ioo (ψ 0) (ψ 1) by
      rw [hψ.zero, hψ.one]; exact ⟨by positivity, by rw [div_lt_one (by positivity)]; linarith⟩)
    refine ⟨u, hu, ?_⟩
    show ψ u / (1 - ψ u) = x
    rw [e]; field_simp; ring
  · rw [S13C0.rayCurve_ofFun, h u (Ioo_subset_Icc_self hu), Lib.N14_1.rayFun_lt s (h1 u hu).2, mul_div_assoc]

/-- **The piece on the side `s` runs along the whole curve.** -/
structure Whole (η : ℝ → ℂ) (c : Curve) (s : Side) (p : Piece) : Prop where
  dom : p.U = pt '' S11J.sideComp η s
  cont : ContinuousOn p.F (closure half)
  bij : BijOn p.F half p.U
  diff : DifferentiableOn ℂ (localCoord p.F) H
  zero : p.F (pt 0) = pt 0
  pole : p.F pole = pole
  /-- the real ray is mapped onto itself -/
  ray : ∃ r : ℝ → ℝ, StrictMonoOn r (Ioi 0) ∧ r '' Ioi 0 = Ioi 0 ∧ ∀ x : ℝ, 0 < x → p.F (realPt (s.sign * x)) = realPt (s.sign * r x)
  /-- the other ray runs through the curve -/
  wall : ∀ x : ℝ, 0 < x → p.F (realPt (-(s.sign * x))) = c.run (p.u s.opp x)
  mono : StrictMonoOn (p.u s.opp) (Ioi 0)
  image : p.u s.opp '' Ioi 0 = Ioo 0 1

theorem whole (hη : IsSimpleChord η) (h : Par η c) (hp : IsPiece half (walls (sideOf s) fun _ : Fin 1 => c) p) : Whole η c s p := by
  have h0 := hp.1
  rw [S12E1.half_walls, h.half] at h0
  obtain ⟨⟨hE, e0, e1⟩, a0, ab, b1, uc, um, ui, uw⟩ := hp.2 s
  obtain ⟨⟨hE', e0', e1'⟩, a0', ab', b1', uc', um', ui', uw'⟩ := hp.2 s.opp
  rw [wall_ray] at e0 e1 uw
  rw [wall_opp] at e0' e1' uw'
  obtain ⟨y, my, iy, hy'⟩ := ray_run s
  have hy : ∀ u ∈ Ioo (0 : ℝ) 1, 0 < y u ∧ (rayCurve s).run u = realPt (s.sign * y u) := fun u hu => ⟨iy.subset ⟨u, hu, rfl⟩, hy' u hu⟩
  have hs := h.simple hη
  have hmem : ∀ u, c.run u ∈ c.trace := fun u => Lib.N9_8.run_mem_trace c u
  have h2 : p.a s = 0 := by
    by_contra h3
    have h4 := hy (p.a s) ⟨lt_of_le_of_ne a0 (Ne.symm h3), ab.trans_le b1⟩
    have h5 := h.real hη (x := s.sign * y (p.a s)) (by rw [← h4.2, ← e0, e0']; exact hmem _)
    have h6 : s.sign * (s.sign * y (p.a s)) = 0 := by rw [h5, mul_zero]
    rw [← mul_assoc, sign_sq, one_mul] at h6
    exact h4.1.ne' h6
  have h3 : p.b s = 1 := by
    by_contra h3
    have h4 := hy (p.b s) ⟨a0.trans_lt ab, lt_of_le_of_ne b1 h3⟩
    have h5 := h.real hη (x := s.sign * y (p.b s)) (by rw [← h4.2, ← e1, e1']; exact hmem _)
    have h6 : s.sign * (s.sign * y (p.b s)) = 0 := by rw [h5, mul_zero]
    rw [← mul_assoc, sign_sq, one_mul] at h6
    exact h4.1.ne' h6
  rw [h2, ray_zero] at e0
  rw [h3, ray_one] at e1
  have c1 : c.run 1 = IGBlueprint.pole := h.choose_spec.2.2.2
  have h4 : p.a s.opp = 0 := hs ⟨a0', (ab'.trans_le b1').le⟩ ⟨le_rfl, zero_le_one⟩ (by rw [← e0', e0, h.zero hη])
  have h5 : p.b s.opp = 1 := hs ⟨a0'.trans ab'.le, b1'⟩ ⟨zero_le_one, le_rfl⟩ (by rw [← e1', e1, c1])
  rw [h2, h3] at ui
  have hray : ∃ r : ℝ → ℝ, StrictMonoOn r (Ioi 0) ∧ r '' Ioi 0 = Ioi 0 ∧ ∀ x : ℝ, 0 < x → p.F (realPt (s.sign * x)) = realPt (s.sign * r x) :=
    ⟨fun x => y (p.u s x), fun x hx x' hx' hxx => my (ui.subset ⟨x, hx, rfl⟩) (ui.subset ⟨x', hx', rfl⟩) (um hx hx' hxx),
      (image_image y (p.u s) _).symm.trans (by rw [ui, iy]), fun x hx => (uw x hx).trans (hy _ (ui.subset ⟨x, hx, rfl⟩)).2⟩
  have hbij : BijOn p.F half p.U := hE.1.2.2.1
  refine ⟨?_, hE.2, hbij, fun z hz => (hE.1.2.2.2.2 z ⟨z, hz, rfl⟩ ?_).differentiableWithinAt, e0, e1, hray, fun x hx => ?_, um', by rw [ui', h4, h5]⟩
  · obtain ⟨r, -, ir, hr⟩ := hray
    have hx0 : 0 < r 1 := ir.subset ⟨1, mem_Ioi.2 one_pos, rfl⟩
    have hF := hr 1 one_pos
    set x0 := r 1
    obtain ⟨δ, hδ, hn⟩ := near_ray hη s (x := s.sign * x0) (by rw [← mul_assoc, sign_sq, one_mul]; exact hx0)
    -- a point of the piece near the ray
    have hcl : pt ((s.sign * 1 : ℝ) : ℂ) ∈ closure half := Lib.N34_4.OfChordMeas.real_mem_cl _
    have hnb : (𝓝[half] pt ((s.sign * 1 : ℝ) : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
    have ht : Tendsto p.F (𝓝[half] pt ((s.sign * 1 : ℝ) : ℂ)) (𝓝 (pt ((s.sign * x0 : ℝ) : ℂ))) := by
      have := (hE.2 _ hcl).tendsto.mono_left (nhdsWithin_mono _ subset_closure)
      rwa [show p.F (pt ((s.sign * 1 : ℝ) : ℂ)) = pt ((s.sign * x0 : ℝ) : ℂ) from hF] at this
    have hO : pt '' Metric.ball ((s.sign * x0 : ℝ) : ℂ) δ ∈ 𝓝 (pt ((s.sign * x0 : ℝ) : ℂ)) :=
      (OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball).mem_nhds ⟨_, Metric.mem_ball_self hδ, rfl⟩
    obtain ⟨v, ⟨w, hw, hwv⟩, hv⟩ := ((ht.eventually hO).and (self_mem_nhdsWithin : ∀ᶠ v in 𝓝[half] pt ((s.sign * 1 : ℝ) : ℂ), v ∈ half)).exists
    have hvU : p.F v ∈ p.U := hbij.mapsTo hv
    obtain ⟨z0, ⟨w0, hw0, rfl⟩, hU⟩ := h0
    rw [← hwv, hU, ← Lib.HydroTrack.pt_image_connectedComponentIn] at hvU
    obtain ⟨w', hw', e⟩ := hvU
    obtain rfl : w' = w := OnePoint.coe_injective e
    have h6 := hn w' (connectedComponentIn_subset _ _ hw').1 hw
    rw [hU, ← Lib.HydroTrack.pt_image_connectedComponentIn, connectedComponentIn_eq hw', h6.2]
  · intro e
    have h6 := h0.choose_spec.2 ▸ hbij.mapsTo ⟨z, hz, rfl⟩
    obtain ⟨w, -, h7⟩ := connectedComponentIn_subset _ _ h6
    rw [e] at h7; exact OnePoint.coe_ne_infty _ h7
  · rw [← uw' x hx, sign_opp]
    congr 2; ring

/-! ## The normalized chart -/

theorem hbar_cases (s : Side) {z : ℂ} (hz : z ∈ QuantumZipper.Hbar) :
    z ∈ H ∨ z = 0 ∨ (∃ x : ℝ, 0 < x ∧ z = ((s.sign * x : ℝ) : ℂ)) ∨ ∃ x : ℝ, 0 < x ∧ z = ((-(s.sign * x) : ℝ) : ℂ) := by
  have hz : 0 ≤ z.im := hz
  rcases eq_or_lt_of_le hz with h | h
  · right
    have e : z = ((z.re : ℝ) : ℂ) := Complex.ext rfl h.symm
    have k : ∀ r : ℝ, s.sign * (s.sign * r) = r := fun r => by rw [← mul_assoc, sign_sq, one_mul]
    rcases lt_trichotomy (s.sign * z.re) 0 with h1 | h1 | h1
    · exact Or.inr (Or.inr ⟨-(s.sign * z.re), by linarith, by rw [mul_neg, k, neg_neg]; exact e⟩)
    · left; have := k z.re; rw [h1, mul_zero] at this; rw [e, ← this]; simp
    · exact Or.inr (Or.inl ⟨s.sign * z.re, h1, by rw [k]; exact e⟩)
  · exact Or.inl h

variable {l q : ℝ}

theorem Whole.finite (hw : Whole η c s p) (hη : IsSimpleChord η) (h : Par η c) {z : ℂ} (hz : z ∈ QuantumZipper.Hbar) : p.F (pt z) ≠ IGBlueprint.pole := by
  rcases hbar_cases s hz with h1 | rfl | ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
  · have h2 := hw.bij.mapsTo ⟨z, h1, rfl⟩
    rw [hw.dom] at h2
    obtain ⟨w, -, e⟩ := h2
    rw [← e]; exact OnePoint.coe_ne_infty _
  · rw [hw.zero]; exact OnePoint.coe_ne_infty _
  · obtain ⟨r, -, -, e⟩ := hw.ray
    rw [show p.F (pt ((s.sign * x : ℝ) : ℂ)) = _ from e x hx]; exact OnePoint.coe_ne_infty _
  · rw [show p.F (pt ((-(s.sign * x) : ℝ) : ℂ)) = _ from hw.wall x hx]
    have h2 := hw.image.subset ⟨x, hx, rfl⟩
    intro e
    exact h2.2.ne (h.simple hη (Ioo_subset_Icc_self h2) ⟨zero_le_one, le_rfl⟩ (e.trans h.choose_spec.2.2.2.symm))

theorem Whole.pt_coord (hw : Whole η c s p) (hη : IsSimpleChord η) (h : Par η c) {z : ℂ} (hz : z ∈ QuantumZipper.Hbar) :
    pt (localCoord p.F z) = p.F (pt z) := by
  have h1 := hw.finite hη h hz
  show pt (value (p.F (pt z))) = _
  generalize p.F (pt z) = x at h1
  induction x using OnePoint.rec with
  | infty => exact absurd rfl h1
  | coe z => rfl

theorem scale_hbar (hl : 0 < l) {z : ℂ} (hz : z ∈ QuantumZipper.Hbar) : (l : ℂ) * z ∈ QuantumZipper.Hbar := by
  show 0 ≤ ((l : ℂ) * z).im
  rw [Complex.im_ofReal_mul]; exact mul_nonneg hl.le hz

theorem H_hbar {z : ℂ} (hz : z ∈ H) : z ∈ QuantumZipper.Hbar := le_of_lt (show 0 < z.im from hz)

theorem scale_H (hl : 0 < l) {z : ℂ} (hz : z ∈ H) : (l : ℂ) * z ∈ H := by
  show 0 < ((l : ℂ) * z).im
  rw [Complex.im_ofReal_mul]; exact mul_pos hl hz

/-- The chart extends continuously to the closed half-plane, with the values of `p.F`. -/
theorem Whole.tendsto (hw : Whole η c s p) (hη : IsSimpleChord η) (h : Par η c) (hl : 0 < l) {z : ℂ} (hz : z ∈ QuantumZipper.Hbar) :
    Tendsto (fun z => localCoord p.F (l * z)) (𝓝[H] z) (𝓝 (localCoord p.F (l * z))) := by
  have h1 : Tendsto (fun z : ℂ => pt ((l : ℂ) * z)) (𝓝[H] z) (𝓝[closure half] pt ((l : ℂ) * z)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨((OnePoint.continuous_coe.comp (continuous_const.mul continuous_id)).tendsto z).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with v hv using subset_closure ⟨_, scale_H hl hv, rfl⟩
  have h2 := (hw.cont _ (N1_1.pt_mem_cl (scale_hbar hl hz))).tendsto.comp h1
  exact (N64_7Fin.cont_value (hw.finite hη h (scale_hbar hl hz))).tendsto.comp h2

theorem Whole.ext_eq (hw : Whole η c s p) (hη : IsSimpleChord η) (h : Par η c) (hl : 0 < l) {z : ℂ} (hz : z ∈ QuantumZipper.Hbar) :
    extendFrom H (fun z => localCoord p.F (l * z)) z = localCoord p.F (l * z) :=
  S11J.extendFrom_eqOn (fun _ hz => hw.tendsto hη h hl hz) hz

/-- **The normalized chart of the piece is a chart in the sense of 11.J.** -/
theorem Whole.chart (hw : Whole η c s p) (hη : IsSimpleChord η) (h : Par η c) (hl : 0 < l)
    (hq : p.F (realPt (s.sign * l)) = realPt (s.sign * q)) :
    S11J.Chart (S11J.sideComp η s) s.sign (s.sign * q) (fun z => localCoord p.F (l * z)) where
  diff := hw.diff.comp (by fun_prop) fun z hz => scale_H hl hz
  bij := by
    have hl' : (l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hl.ne'
    refine ⟨fun z hz => ?_, fun z hz z' hz' e => ?_, fun w hw' => ?_⟩
    · have h1 := hw.bij.mapsTo ⟨_, scale_H hl hz, rfl⟩
      rw [hw.dom] at h1
      obtain ⟨w, hw', e⟩ := h1
      show value (p.F (pt (l * z))) ∈ _
      rw [← e]; exact hw'
    · have h1 : p.F (pt (l * z)) = p.F (pt (l * z')) := by
        rw [← hw.pt_coord hη h (scale_hbar hl (H_hbar hz)), ← hw.pt_coord hη h (scale_hbar hl (H_hbar hz'))]; exact congrArg pt e
      exact mul_left_cancel₀ hl' (OnePoint.coe_injective (hw.bij.injOn ⟨_, scale_H hl hz, rfl⟩ ⟨_, scale_H hl hz', rfl⟩ h1))
    · have h1 : pt w ∈ p.U := by rw [hw.dom]; exact ⟨w, hw', rfl⟩
      obtain ⟨_, ⟨v, hv, rfl⟩, e⟩ := hw.bij.surjOn h1
      refine ⟨((l⁻¹ : ℝ) : ℂ) * v, scale_H (inv_pos.2 hl) hv, ?_⟩
      show value (p.F (pt (l * (((l⁻¹ : ℝ) : ℂ) * v)))) = w
      rw [Complex.ofReal_inv, mul_inv_cancel_left₀ hl', e]; rfl
  zero := by
    have := hw.tendsto hη h hl (z := 0) (by show (0 : ℝ) ≤ (0 : ℂ).im; simp)
    rwa [mul_zero, show localCoord p.F 0 = 0 by show value (p.F (pt 0)) = 0; rw [hw.zero]; rfl] at this
  infty := by
    have hco : cobounded ℂ = Filter.comap pt (𝓝 IGBlueprint.pole) := by
      rw [Metric.cobounded_eq_cocompact, ← Filter.coclosedCompact_eq_cocompact]; exact OnePoint.comap_coe_nhds_infty.symm
    have hl' : (l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hl.ne'
    have h1 : Tendsto (fun z : ℂ => (l : ℂ) * z) (cobounded ℂ) (cobounded ℂ) := by
      rw [← tendsto_norm_atTop_iff_cobounded]
      have : Tendsto (fun z : ℂ => |l| * ‖z‖) (cobounded ℂ) atTop := tendsto_norm_cobounded_atTop.const_mul_atTop (abs_pos.2 hl.ne')
      refine this.congr fun z => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h2 : Tendsto (fun z : ℂ => pt ((l : ℂ) * z)) (cobounded ℂ ⊓ 𝓟 H) (𝓝[closure half] IGBlueprint.pole) := by
      refine tendsto_inf.2 ⟨(tendsto_comap_iff.1 (hco ▸ h1)).mono_left inf_le_left, tendsto_principal.2 ?_⟩
      filter_upwards [mem_inf_of_right (mem_principal_self H)] with v hv using subset_closure ⟨_, scale_H hl hv, rfl⟩
    have h3 := (hw.cont _ Lib.N34_4.OfChordMeas.pole_mem_cl).tendsto.comp h2
    rw [hw.pole] at h3
    rw [hco]
    refine tendsto_comap_iff.2 ((hco ▸ h3).congr' ?_)
    filter_upwards [mem_inf_of_right (mem_principal_self H)] with v hv using (hw.pt_coord hη h (scale_hbar hl (H_hbar hv))).symm
  unit := by
    have h1 : ((s.sign : ℝ) : ℂ) ∈ QuantumZipper.Hbar := by show (0 : ℝ) ≤ ((s.sign : ℝ) : ℂ).im; simp
    have := hw.tendsto hη h hl h1
    rwa [show localCoord p.F (l * ((s.sign : ℝ) : ℂ)) = ((s.sign * q : ℝ) : ℂ) by
      rw [← Complex.ofReal_mul, mul_comm l]
      show value (p.F (realPt (s.sign * l))) = _
      rw [hq]; rfl] at this

/-- The clock of the wall and the clock of the chart. -/
theorem Whole.time (hw : Whole η c s p) (hη : IsSimpleChord η) (h : Par η c) (hl : 0 < l) {θ : ℝ → ℝ} (h2 : θ '' Ici 0 = Ico 0 1)
    (h3 : ∀ t, 0 ≤ t → c.run (θ t) = pt (η t)) {u t : ℝ} (hu : 0 < u) (ht : 0 < t)
    (e : extendFrom H (fun z => localCoord p.F (l * z)) ((-(s.sign * u) : ℝ) : ℂ) = η t) : p.u s.opp (l * u) = θ t := by
  have hr : ∀ r : ℝ, (r : ℂ) ∈ QuantumZipper.Hbar := fun r => by show (0 : ℝ) ≤ (r : ℂ).im; simp
  rw [hw.ext_eq hη h hl (hr _), ← Complex.ofReal_mul, show l * -(s.sign * u) = -(s.sign * (l * u)) by ring] at e
  have h4 : c.run (p.u s.opp (l * u)) = c.run (θ t) := by
    rw [← hw.wall _ (mul_pos hl hu), h3 t ht.le, ← e]
    exact (hw.pt_coord hη h (hr _)).symm
  exact h.simple hη (Ioo_subset_Icc_self (hw.image.subset ⟨_, mul_pos hl hu, rfl⟩)) (Ico_subset_Icc_self (h2.subset ⟨t, ht.le, rfl⟩)) h4

end MoT.S11C3
