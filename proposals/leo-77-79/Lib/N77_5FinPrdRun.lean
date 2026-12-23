import IGBlueprint.Lib.N77_5FinPrdPul

/-!
# 77.5, the product clause: a path which leaves a closed set runs for a while

`run_part`: a part of a path which starts in a closed set and has a point off it has a whole nonconstant piece off it.
`run_lift`: on the lift this piece is an interval of times.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Classical Real

namespace IGBlueprint.Lib.N77_5FinPrd

open IGBlueprint IGBlueprint.Lib

local notation "𝕀" => unitInterval

theorem run_part {c : Curve} {a b : ℝ} (ha : a ∈ 𝕀) (hb : b ∈ 𝕀) {C R : Set Sph} (hC : IsClosed C)
    (h0 : (c.part a b).start ∈ C) (hR : ∀ u ∈ Ioo (0:ℝ) 1, (c.part a b).run u ∉ C → (c.part a b).run u ∈ R)
    {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (h : (c.part a b).run t ∉ C) :
    ∃ x y, x < y ∧ x ∈ Icc (min a b) (max a b) ∧ y ∈ Icc (min a b) (max a b) ∧ c.run x ≠ c.run y ∧ c.run '' Icc x y ⊆ R := by
  set P := c.part a b with hP
  have hc : Continuous P.run := N17_2Window.continuous_run P
  have hS : IsCompact (Icc 0 t ∩ P.run ⁻¹' C) := isCompact_Icc.inter_right (hC.preimage hc)
  obtain ⟨m, ⟨hm1, hm2⟩, hm⟩ := hS.exists_isGreatest ⟨0, ⟨le_rfl, ht.1.le⟩, h0⟩
  have hmt : m < t := hm1.2.lt_of_ne fun e => h (e ▸ hm2)
  have hne : P.run m ≠ P.run t := fun e => h (e ▸ hm2)
  have h1 : ∀ᶠ s in 𝓝[>] m, P.run s ≠ P.run t :=
    nhdsWithin_le_nhds ((isOpen_compl_singleton.preimage hc).mem_nhds hne)
  obtain ⟨s, h2, h3⟩ := (h1.and (Ioo_mem_nhdsGT hmt)).exists
  have hs : s ∈ 𝕀 := ⟨hm1.1.trans h3.1.le, (h3.2.trans ht.2).le⟩
  have ht' : t ∈ 𝕀 := ⟨ht.1.le, ht.2.le⟩
  have hsub : P.rep '' Icc ⟨s, hs⟩ ⟨t, ht'⟩ ⊆ R := by
    rintro _ ⟨u, hu, rfl⟩
    have h4 : s ≤ u := hu.1
    have h5 : (u:ℝ) ≤ t := hu.2
    have h6 : m < u := h3.1.trans_le h4
    rw [← N17_2Chart.run_coe]
    refine hR u ⟨hm1.1.trans_lt h6, h5.trans_lt ht.2⟩ fun h7 => ?_
    exact absurd (hm ⟨⟨u.2.1, h5⟩, h7⟩) (not_le.2 h6)
  obtain ⟨u, v, huv, g1, g2, g3, -, -⟩ :=
    pull (c := P) (g := N17_2Glue.partRaw c a b) rfl (show (⟨s, hs⟩ : 𝕀) ≤ ⟨t, ht'⟩ from h3.2.le)
  have hall : ∀ w ∈ Icc u v, c.run (a + (b - a) * w) ∈ R := by
    intro w hw
    rw [← N17_2Glue.partRaw_apply]
    apply hsub
    rcases hw.1.eq_or_lt with e | e
    · rw [← e, g1]; exact ⟨_, ⟨le_rfl, h3.2.le⟩, rfl⟩
    rcases hw.2.eq_or_lt with e' | e'
    · rw [e', g2]; exact ⟨_, ⟨h3.2.le, le_rfl⟩, rfl⟩
    exact g3 w e e'
  have hd : c.run (a + (b - a) * u) ≠ c.run (a + (b - a) * v) := by
    rw [← N17_2Glue.partRaw_apply, ← N17_2Glue.partRaw_apply, g1, g2, ← N17_2Chart.run_coe, ← N17_2Chart.run_coe]
    exact h2
  have huv' : (u:ℝ) ≤ v := huv
  have hlt : (u:ℝ) < v := huv'.lt_of_ne fun e => hd (by rw [e])
  have u0 := u.2.1; have u1 := u.2.2; have v0 := v.2.1; have v1 := v.2.2
  rcases lt_trichotomy a b with hab | hab | hab
  · rw [min_eq_left hab.le, max_eq_right hab.le]
    have hp : 0 < b - a := sub_pos.2 hab
    refine ⟨_, _, by nlinarith, ⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩, hd, ?_⟩
    rintro _ ⟨r, hr, rfl⟩
    have e : a + (b - a) * ((r - a) / (b - a)) = r := by field_simp; ring
    have l1 : (u:ℝ) ≤ (r - a) / (b - a) := by rw [le_div_iff₀ hp]; linarith [hr.1]
    have l2 : (r - a) / (b - a) ≤ v := by rw [div_le_iff₀ hp]; linarith [hr.2]
    have := hall ⟨_, u0.trans l1, l2.trans v1⟩ ⟨l1, l2⟩
    rwa [e] at this
  · exact absurd (by rw [hab]; simp) hd
  · rw [min_eq_right hab.le, max_eq_left hab.le]
    have hp : 0 < a - b := sub_pos.2 hab
    refine ⟨_, _, by nlinarith, ⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩, hd.symm, ?_⟩
    rintro _ ⟨r, hr, rfl⟩
    have e : a + (b - a) * ((a - r) / (a - b)) = r := by field_simp; ring
    have l1 : (u:ℝ) ≤ (a - r) / (a - b) := by rw [le_div_iff₀ hp]; linarith [hr.2]
    have l2 : (a - r) / (a - b) ≤ v := by rw [div_le_iff₀ hp]; linarith [hr.1]
    have := hall ⟨_, u0.trans l1, l2.trans v1⟩ ⟨l1, l2⟩
    rwa [e] at this

theorem logit_lt {s t : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) (ht : t ∈ Ioo (0:ℝ) 1) (h : s < t) : N34_3.logit s < N34_3.logit t := by
  have h1 : 0 < 1 - s := by linarith [hs.2]
  have h2 : 0 < 1 - t := by linarith [ht.2]
  refine Real.log_lt_log (div_pos hs.1 h1) ?_
  rw [div_lt_div_iff₀ h1 h2]; nlinarith

/-- **The piece on the lift.** Points which the path visits before or after the piece are read at another time too. -/
theorem run_lift {a : Passage} (ha : N34_3.ProperLine a) {c : Curve} (hc : a.packedLine.map expPacked = c) {x y : ℝ}
    (hx : x ∈ 𝕀) (hy : y ∈ 𝕀) (hxy : x < y) (hne : c.run x ≠ c.run y) :
    ∃ s t : ℝ, s < t ∧ ∀ r ∈ Icc s t, pt (Complex.exp (a.pos r)) ∈ c.run '' Icc x y ∧
      (pt (Complex.exp (a.pos r)) ∈ c.run '' Icc 0 x ∪ c.run '' Icc y 1 → ∃ r' ≠ r, Complex.exp (a.pos r') = Complex.exp (a.pos r)) := by
  obtain ⟨g, hg, hgv⟩ := N77_5Tips.lift_raw ha hc
  obtain ⟨u, v, huv, g1, g2, g3, g4, g5⟩ := pull hg (show (⟨x, hx⟩ : 𝕀) ≤ ⟨y, hy⟩ from hxy.le)
  rw [← N17_2Chart.run_coe] at g1 g2
  have hlt : (u:ℝ) < v := (show (u:ℝ) ≤ v from huv).lt_of_ne fun e => hne (by rw [← g1, ← g2, Subtype.ext e])
  obtain ⟨u', hu1, hu2⟩ := exists_between hlt
  obtain ⟨v', hv1, hv2⟩ := exists_between hu2
  have hu' : u' ∈ Ioo (0:ℝ) 1 := ⟨u.2.1.trans_lt hu1, hu2.trans_le v.2.2⟩
  have hv' : v' ∈ Ioo (0:ℝ) 1 := ⟨hu'.1.trans hv1, hv2.trans_le v.2.2⟩
  refine ⟨N34_3.logit u', N34_3.logit v', logit_lt hu' hv' hv1, fun r hr => ?_⟩
  obtain ⟨w, hw, rfl⟩ := N34_3.logit_surj r
  have w1 : u' ≤ w := not_lt.1 fun h => absurd hr.1 (not_le.2 (logit_lt hw hu' h))
  have w2 : w ≤ v' := not_lt.1 fun h => absurd hr.2 (not_le.2 (logit_lt hv' hw h))
  have hwI : w ∈ 𝕀 := ⟨hw.1.le, hw.2.le⟩
  have e : g ⟨w, hwI⟩ = pt (Complex.exp (a.pos (N34_3.logit w))) := by
    rw [hgv]
    show expPacked (N34_3.lineFun a w) = _
    rw [N34_3.lineFun_mid a hw, N34_3.expPacked_packed_gap]
  constructor
  · rw [← e]
    obtain ⟨q, hq, eq⟩ := g3 ⟨w, hwI⟩ (hu1.trans_le w1) (w2.trans_lt hv2)
    rw [← eq]
    exact ⟨q, hq, N17_2Chart.run_coe c q⟩
  · intro h
    have : ∃ w' : 𝕀, (w':ℝ) ≠ w ∧ g w' = pt (Complex.exp (a.pos (N34_3.logit w))) := by
      rcases h with ⟨q, hq, eq⟩ | ⟨q, hq, eq⟩
      · obtain ⟨w', h1, h2⟩ := g4 ⟨q, hq.1, hq.2.trans hx.2⟩ hq.2
        refine ⟨w', ((show (w':ℝ) ≤ u from h1).trans_lt (hu1.trans_le w1)).ne, ?_⟩
        rw [h2, ← N17_2Chart.run_coe]; exact eq
      · obtain ⟨w', h1, h2⟩ := g5 ⟨q, hy.1.trans hq.1, hq.2⟩ hq.1
        refine ⟨w', ((w2.trans_lt hv2).trans_le (show (v:ℝ) ≤ w' from h1)).ne', ?_⟩
        rw [h2, ← N17_2Chart.run_coe]; exact eq
    obtain ⟨w', h1, h2⟩ := this
    obtain ⟨h3, h4⟩ := N77_5Tips.raw_value (Complex.exp_ne_zero _) ((hgv w').symm.trans h2)
    exact ⟨_, fun h => h1 (N34_3.logit_injOn h3 hw h), h4⟩

end IGBlueprint.Lib.N77_5FinPrd
