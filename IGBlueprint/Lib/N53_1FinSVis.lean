import IGBlueprint.Lib.N53_1FinSPst

/-!
# Node 53.1, `SideStep`: a half disk in the band at a visited point of a wall

**`Loc.vis`**: a half disk in the band with its flat side on a wall, at a point of the past, has points of the past: the path comes to this point through the half disk,
since it is not on the wall for an interval of time.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N53_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N48_4Fin
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N29_5Fin hiding exists_incident cell_of_incident Below.refl
open IGBlueprint.Lib.N29_7Fin (LiftOK mem_clH)

variable {p : Seed} {d : Walls} {T : Set Lens} {B : Lens → Curve} {φ : Lens → ℝ → ℝ} {S : ℝ → ℂ} {l l' : Lens} {s₀ : ℝ}

/-- Two closed cells with a common point which is not on both walls are equal. -/
theorem cell_eq (R : Run (wallLines p d).1 (wallLines p d).2 T B φ S) (hl : l ∈ T) (hl' : l' ∈ T) {z : ℂ} (hz : z ∈ closure (points l.dom)) (hz' : z ∈ closure (points l'.dom))
    (hn : ¬ (z ∈ range (wallLines p d).1.pos ∧ z ∈ range (wallLines p d).2.pos)) : l = l' := by
  have hpk : Continuous fun z : ℂ => packed z := OnePoint.continuous_coe.comp continuous_pk
  have key : ∀ {a : Passage}, ProperLine a.pos → packed z ∈ a.packedLine.trace → z ∈ range a.pos := fun {a} ha h => by
    obtain ⟨s, hs, e⟩ := packed_point ha h
    have e : pk z = lineArc a.pos s := OnePoint.coe_injective e
    have h5 : pk z ∈ Diam := pk_mem _
    rcases Icc_cases hs with rfl | rfl | h4
    · rw [e, lineArc_zero] at h5; exact absurd h5 neg_one_notMem_Diam
    · rw [e, lineArc_one] at h5; exact absurd h5 one_notMem_Diam
    · rw [lineArc_mid h4] at e; exact ⟨_, (pk_injective e).symm⟩
  exact R.one l hl l' hl' (R.str.meet (R.inc l hl) (R.inc l' hl') (image_closure_subset_closure_image hpk (mem_image_of_mem _ hz))
    (image_closure_subset_closure_image hpk (mem_image_of_mem _ hz')) fun h => hn ⟨key R.str.la h.1, key R.str.lc h.2⟩)

/-- The real germ of a half disk covers the points of the half-plane near its base point. -/
theorem Seen.near {F : ℂ → ℂ} {y₀ R : ℝ} {G : ℂ → ℂ} (h : Seen l F y₀ G R) :
    ∃ N : Set ℂ, IsOpen N ∧ (y₀ : ℂ) ∈ N ∧ ∀ w ∈ N, w ∈ H → ∃ z ∈ halfDisk R, w = y₀ + G z := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) R := mem_ball_self h.gm.pos
  refine ⟨(fun z => (y₀ : ℂ) + G z) '' ball 0 R, QuantumZipper.CA.isOpen_image_of_injOn' isOpen_ball (h.gm.diff.const_add _)
    (fun z hz w hw e => h.gm.inj hz hw (add_left_cancel e)), ⟨0, h0, by simp [h.gm.zero]⟩, ?_⟩
  rintro _ ⟨z, hz, rfl⟩ hw
  have hw : 0 < ((y₀ : ℂ) + G z).im := hw
  have h1 : 0 < (G z).im := by simpa using hw
  refine ⟨z, ⟨?_, hz⟩, rfl⟩
  show 0 < z.im
  rcases lt_trichotomy z.im 0 with h2 | h2 | h2
  · have := h.gm.low z hz h2; linarith
  · have h3 : z = ((z.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [h2])
    have h4 : |z.re| < R := by rwa [h3, mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs] at hz
    have := (h.gm.real z.re h4).1
    rw [← h3] at this; linarith
  · exact h2

/-- **The path comes to a point of a wall through each half disk.** -/
theorem Loc.vis (L : Loc p d T B φ S l s₀) {F : ℂ → ℂ} {δ : ℝ} (hδ : 0 < δ) (hFc : ContinuousOn F (Hd δ)) (hFd : DifferentiableOn ℂ F (halfDisk δ)) (hFi : InjOn F (halfDisk δ))
    (hm : MapsTo F (halfDisk δ) (sectorInterior p d))
    (hw : ∀ x : ℝ, |x| < δ → (F x ∈ range (wallLines p d).1.pos ∨ F x ∈ range (wallLines p d).2.pos) ∧ ¬ (F x ∈ range (wallLines p d).1.pos ∧ F x ∈ range (wallLines p d).2.pos))
    (hP : F 0 ∈ ps S (φ l s₀)) : ∃ z ∈ halfDisk δ, F z ∈ ps S (φ l s₀) := by
  have R := L.R
  have hw0 := (hw 0 (by simpa using hδ)).2
  rw [Complex.ofReal_zero] at hw0
  obtain ⟨s, hs, es⟩ := hP
  obtain ⟨l', hl', r₀, hr₀, rfl⟩ : ∃ l' ∈ T, ∃ r ∈ Ioo (0:ℝ) 1, φ l' r = s := by
    rcases R.cov s with h | h
    · exact h
    · rw [es] at h; exact absurd h hw0
  have hrI := Ioo_subset_Icc_self hr₀
  -- the half disk is in the same cell
  obtain ⟨l₁, h1, h2⟩ := in_lens R.str.la R.str.lc R.str.h1 R.str.h2 hδ hFd.continuousOn hm
  obtain ⟨l₂, hl₂, e2⟩ := R.all l₁ h1
  rw [← e2] at h2
  have h3 : F 0 ∈ closure (points l₂.dom) := by
    have h4 : (0 : ℂ) ∈ closure (halfDisk δ) := mem_hdcl (by simp) (by simpa using hδ)
    exact closure_mono (image_subset_iff.2 h2) (((hFc 0 ⟨mem_ball_self hδ, by simp⟩).mono fun z hz => hd_sub hz).mem_closure_image h4)
  have h5 := Run.mem_cl R hl' hrI
  rw [es] at h5
  obtain rfl := cell_eq R hl' hl₂ h5 h3 hw0
  obtain ⟨y₀, G, ρ, hρ, Sn, -, -⟩ := lens_germ R.str.la R.str.lc R.str.h1 (R.inc l' hl') hδ hFc hFd hFi h2 hw
  have hf0 : l'.liftMap y₀ = F 0 := by
    have := Sn.eq 0 ⟨mem_ball_self Sn.gm.pos, by simp⟩
    rwa [Sn.gm.zero, add_zero] at this
  -- the time of the point
  have ey : exchange ((B l').run r₀) = pt y₀ := by
    have hc : exchange (pt ((y₀ : ℝ) : ℂ)) ∈ closure half := exch_closure (N4_5.pt_mem_closure_half (by simp))
    have h6 : (B l').run r₀ = exchange (pt ((y₀ : ℝ) : ℂ)) := by
      refine lens_inj R hl' ((R.ch l' hl').sub ⟨r₀, hrI, rfl⟩) hc ?_
      show unpack (l'.chart (exchange ((B l').run r₀))) = unpack (l'.chart (exchange (exchange (pt ((y₀ : ℝ) : ℂ)))))
      rw [N3_2.exchange_exchange]
      have h7 := R.path l' hl' r₀ hrI
      exact h7.symm.trans (es.trans hf0.symm)
    rw [h6, N3_2.exchange_exchange]
  obtain ⟨N, oN, yN, hN⟩ := Sn.near
  have hc : ContinuousAt (fun r => exchange ((B l').run r)) r₀ := (N17_2Rev.continuous_exchange.comp (N17_2Window.continuous_run (B l'))).continuousAt
  have h8 : ∀ᶠ r in 𝓝 r₀, exchange ((B l').run r) ∈ pt '' N :=
    hc ((OnePoint.isOpenEmbedding_coe.isOpenMap _ oN).mem_nhds (by show exchange ((B l').run r₀) ∈ _; rw [ey]; exact ⟨_, yN, rfl⟩))
  obtain ⟨ε, hε, h9⟩ := Metric.eventually_nhds_iff_ball.1 h8
  have ha : max 0 (r₀ - ε / 2) ∈ Icc (0:ℝ) 1 := ⟨le_max_left _ _, max_le zero_le_one (by linarith [hr₀.2])⟩
  obtain ⟨t, t1, t2, ⟨w, hw, e3⟩⟩ := L.hits l' hl' ⟨_, ha⟩ ⟨r₀, hrI⟩ (Subtype.mk_lt_mk.2 (max_lt hr₀.1 (by linarith)))
  have t1 : max 0 (r₀ - ε / 2) < (t : ℝ) := t1
  have t2 : (t : ℝ) < r₀ := t2
  have h10 := h9 t (by rw [Real.ball_eq_Ioo]; exact ⟨by linarith [le_max_right 0 (r₀ - ε / 2)], by linarith⟩)
  obtain ⟨w', hw', e4⟩ := h10
  obtain ⟨g1, g2⟩ := exch_H hw
  rw [← e3, g2] at e4
  obtain rfl : w' = -w⁻¹ := OnePoint.coe_injective e4
  obtain ⟨z, hz, e5⟩ := hN _ hw' g1
  refine ⟨z, hdsub'' hρ hz, φ l' t, ((R.mono l' hl' t.2 hrI t2).le.trans hs : _ ≤ _), ?_⟩
  rw [run_lift R hl' t.2 (w := -w⁻¹) (by rw [← e3, ← g2, N3_2.exchange_exchange]), e5]
  exact Sn.eq z (hd_sub hz)

end IGBlueprint.Lib.N53_1Fin
