import IGBlueprint.Lib.N11_4TfsCut
import IGBlueprint.Lib.N16_1FinMob

/-! # Node 11.4, the two sides of a chord: the order on the circle

`ends`: a chart of a domain with the far points has points of its line which go to real points far to the left.
`order`: the finish of the left near arc lies to the left of the finish of the right one. -/

set_option autoImplicit false
open Set Filter Topology Metric Complex

noncomputable section

namespace IGBlueprint.Lib.N11_4Tfs
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4
open IGBlueprint.Lib.N11_4Rba (Jnd Rim Mid)
open IGBlueprint.Lib.N11_4Awc (Low jnd_piece)
open IGBlueprint.Lib.N11_4Rch (pt_half)

theorem ex_zero : exchange (pt 0) = pole := N17_2Ends.exchange_pt_zero

theorem ex_pole : exchange pole = pt 0 := by rw [← ex_zero, N3_2.exchange_exchange]

theorem ex_real {x : ℝ} (hx : x ≠ 0) : exchange (realPt x) = realPt (-x⁻¹) := by
  show exchange (pt (x : ℂ)) = pt ((-x⁻¹ : ℝ) : ℂ)
  rw [N17_2Raw.exchange_pt (Complex.ofReal_ne_zero.2 hx)]
  congr 1
  push_cast
  ring

theorem real_zero : realPt 0 = pt 0 := by simp [realPt]

theorem mob_ext {S : SphereMap} (h : N16_1Fin.Mob S) : Extended S half half :=
  ⟨⟨N1_2.isRegion_half, N1_2.isRegion_half, h.half, h.cont.continuousOn, fun z hz _ => h.hol z (N6_6.mem_of_pt_mem_half hz)⟩, h.cont.continuousOn⟩

/-- Near `0` the exchange goes to the far points. -/
theorem ex_far (R : ℝ) : ∀ᶠ p in 𝓝[half] (pt 0), exchange p ∈ Far R := by
  have h1 : Dsk (|R| + 1)⁻¹ ∈ 𝓝 (pt 0) := dsk_nhds (by positivity)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds h1] with p hp hd
  obtain ⟨z, hz, rfl⟩ := hd
  have hi : 0 < z.im := pt_half.1 hp
  have h0 : z ≠ 0 := fun e => by rw [e] at hi; exact lt_irrefl _ hi
  have h2 := (N16_1Fin.mob_exchange.half.mapsTo hp)
  rw [N17_2Raw.exchange_pt h0] at h2 ⊢
  refine ⟨_, ⟨pt_half.1 h2, ?_⟩, rfl⟩
  have hn : ‖z‖ < (|R| + 1)⁻¹ := mem_ball_zero_iff.1 hz
  have h3 : |R| + 1 < ‖z‖⁻¹ := (lt_inv_comm₀ (norm_pos_iff.2 h0) (by positivity)).1 hn
  have h4 := le_abs_self R
  have h5 : ‖((-1 : ℝ) : ℂ) * z⁻¹‖ = ‖z‖⁻¹ := by rw [norm_mul, norm_real, norm_inv]; simp
  show R < ‖((-1 : ℝ) : ℂ) * z⁻¹‖
  linarith

/-- **A chart of a domain with the far points**, infinity at infinity, and points of its line far to the left which go far to the left. -/
theorem Off.ends {R : ℝ} {K V : Set Sph} (D : Off R K V) :
    ∃ g, Extended g half V ∧ g pole = pole ∧ ∀ M : ℝ, ∃ x < -M, ∃ v < -M, g (realPt x) = realPt v := by
  obtain ⟨g₀, h1, -, h3⟩ := D.chart
  set g₁ := g₀ ∘ exchange with hg₁
  have k1 : Extended g₁ half V := N16_1Fin.mob_exchange.pre h1
  have kp : g₁ pole ≠ exchange (pt 0) := by rw [hg₁, Function.comp_apply, ex_pole, ex_zero]; exact h3
  have hE : Extended exchange half half := mob_ext N16_1Fin.mob_exchange
  obtain ⟨y₁, e1, δ, hδ, h, h0, hc, he, hs⟩ := keep k1 D.sub hE Subset.rfl kp ((ex_far R).mono fun p hp => D.far hp)
    (Eventually.of_forall fun x hx => by
      rcases eq_or_ne x 0 with rfl | hx0
      · rw [real_zero, ex_zero] at hx; exact N15_3Acc.pole_mem_compl_half (D.sub hx)
      · rw [ex_real hx0] at hx; exact real_off _ (D.sub hx))
  have k2 := N16_1Fin.mob_exchange.pre ((N16_1Fin.mob_translate y₁).pre k1)
  refine ⟨_, k2, ?_, fun M => ?_⟩
  · show g₁ (translate y₁ (exchange pole)) = pole
    rw [ex_pole, N16_1Fin.translate_pt, zero_add]
    exact e1.trans ex_zero
  · have c0 : ContinuousAt h 0 := hc.continuousAt (Ioo_mem_nhds (neg_lt_zero.2 hδ) hδ)
    set ε := (|M| + 1)⁻¹ with hε
    have hε0 : 0 < ε := by positivity
    have ev : ∀ᶠ w in 𝓝[>] (0 : ℝ), w < ε ∧ w < δ ∧ h w < y₁ + ε :=
      nhdsWithin_le_nhds ((eventually_lt_nhds hε0).and ((eventually_lt_nhds hδ).and (c0.eventually (eventually_lt_nhds (by rw [h0]; linarith)))))
    obtain ⟨w, ⟨w1, w2, w3⟩, w0⟩ := (ev.and self_mem_nhdsWithin).exists
    have w0 : 0 < w := w0
    have hw : w ∈ Ioo (-δ) δ := ⟨by linarith, w2⟩
    have t0 : 0 < h w - y₁ := sub_pos.2 ((hs w hw).1 w0)
    have big : ∀ t : ℝ, 0 < t → t < ε → -t⁻¹ < -M := fun t ht hte => by
      have := (lt_inv_comm₀ ht (by positivity)).1 hte
      have := le_abs_self M
      linarith
    refine ⟨-(h w - y₁)⁻¹, big _ t0 (by linarith), -w⁻¹, big _ w0 w1, ?_⟩
    show g₁ (translate y₁ (exchange (realPt (-(h w - y₁)⁻¹)))) = _
    have e2 : exchange (realPt (-(h w - y₁)⁻¹)) = realPt (h w - y₁) := by rw [← ex_real t0.ne', N3_2.exchange_exchange]
    have e3 : translate y₁ (realPt (h w - y₁)) = realPt (h w) := by
      show pt (((h w - y₁ : ℝ) : ℂ) + (y₁ : ℂ)) = pt ((h w : ℝ) : ℂ)
      congr 1; push_cast; ring
    rw [e2, e3, he w hw, ex_real w0.ne']

variable {R r : ℝ} {c : Side → ℝ → Sph} {u : Side → ℝ} {φ : SphereMap} {U : Set Sph}

namespace Pln
variable (P : Pln R r c u φ U)
include P

/-- **The order of the finishes**: angles `A < B` of the right and of the left finish. -/
theorem order : ∃ A B : ℝ, 0 ≤ A ∧ A < B ∧ B ≤ Real.pi ∧ c .right (u .right) = cr R A ∧ c .left (u .left) = cr R B := by
  have hR := P.Rpos
  obtain ⟨a, ha, ea⟩ := P.angle .left
  obtain ⟨b, hb, eb⟩ := P.angle .right
  rcases lt_or_ge b a with h | h
  · exact ⟨b, a, hb.1, h, ha.2, eb, ea⟩
  exfalso
  have hlt : a < b := h.lt_of_ne fun e => P.end_ne .left (P.only ⟨P.end_na .left, by rw [ea, e, ← eb]; exact P.end_na .right⟩)
  obtain ⟨X, x1, x2, x3, x4⟩ := P.germ
  have hrR : Dsk r ⊆ Dsk R := image_mono (ball_subset_ball P.rR.le)
  obtain ⟨pf, hX⟩ := P.germ_in (i := .left) ha.1 hlt hb.2 ea eb x1 (fun p hp => ⟨(x2 hp).1, hrR (x2 hp).2⟩) x4 x3
  have D := pf.off hR
  have hK : ∀ s, NA c u s ⊆ full R c u a b := fun s p hp => Or.inl (Or.inl (na_base s hp))
  obtain ⟨g, hg, gp, hend⟩ := D.ends
  obtain ⟨y₀, e0, hy⟩ := P.sides D hK (x4.mono fun z hz => hX hz) hg gp
  obtain ⟨-, y, y1, -, y3, y4⟩ := hy univ univ_mem
  obtain ⟨x, hx, v, hv, exv⟩ := hend (max R (-y₀))
  have hxy : x < y₀ := by have := le_max_right R (-y₀); linarith
  have hvR : v < -R := by have := le_max_left R (-y₀); linarith
  obtain ⟨my, -, j1⟩ := P.along (disjoint_left.2 fun p h1 h2 => D.off h2 (hK .right h1)) y4 (P.end_na .right) y3 (P.end_ne .right)
  have j2 : Jnd (Cm R (full R c u a b)) (value (cr R b)) (value (cr R Real.pi)) :=
    arc_jnd hR hb.1 hb.2 le_rfl (disjoint_left.2 fun p h1 h2 => D.off h2 (Or.inr h1))
  have e4 : cr R Real.pi = realPt (-R) := congrArg pt (Complex.ext (by simp) (by simp))
  have rinj : ∀ {s t : ℝ}, realPt s = realPt t → s = t := fun h => Complex.ofReal_injective (OnePoint.coe_injective h)
  have mr : ∀ t ∈ Icc v (-R), Mid (realPt t) := fun t ht =>
    ⟨fun e => by have := rinj (e.trans real_zero.symm); linarith [ht.2], OnePoint.coe_ne_infty _⟩
  have j3 : Jnd (Cm R (full R c u a b)) (value (realPt v)) (value (realPt (-R))) :=
    jnd_piece hvR.le (OnePoint.continuous_coe.comp Complex.continuous_ofReal).continuousOn (fun _ _ _ _ h => rinj h) mr
      fun t _ => ⟨real_cl t, fun h => real_off t (D.sub h)⟩
  have hne : g (realPt x) ≠ g (realPt y) := fun e => by
    have h1 := P.na_norm y4
    rw [← e, exv] at h1
    have h2 : ‖(v : ℂ)‖ ≤ R := h1
    rw [norm_real, Real.norm_eq_abs] at h2
    linarith [neg_abs_le v]
  refine D.no_join hg gp e0 hxy y1 (exv ▸ mr v ⟨le_rfl, hvR.le⟩) my hne ?_
  rw [exv]
  rw [eb] at j1
  rw [e4] at j2
  exact j3.trans (j2.symm.trans j1.symm)

end Pln
end IGBlueprint.Lib.N11_4Tfs
