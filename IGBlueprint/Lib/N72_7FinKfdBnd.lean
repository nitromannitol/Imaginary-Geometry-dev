import IGBlueprint.Lib.N72_7FinKfdTst
import IGBlueprint.Lib.N72_7FinKfdRea
import IGBlueprint.Lib.N72_7FinFldBnd
import IGBlueprint.Lib.N72_5FinWlk

/-!
# Node 72.7, `Flo.Cut`: the left side of the band misses the line to the left of the root

`left_off`: if the walks passed the test `Mt`, the left side of the band of the lifted past contains no point `F y`, `y < 0`, of the line.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N72_7Fin.Kfd

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N72_5Fin
open IGBlueprint.Lib.N72_7Fin.Fld (F)

variable {p : ConeProfile} {S : WalkTests} {x : DiskPair} {t : ℝ≥0} {e : ℝ} {l : List ℂ} {M c : ℝ} {n : ℕ} {a b : ℂ → ℝ}
  {g : HField} {d : Candidate} {σ : ℝ}

/-- The points of the closed half-plane. -/
theorem cl_cases {q : Sph} (h : q ∈ closure half) : q ∈ half ∨ q = pole ∨ ∃ y : ℝ, q = realPt y := by
  induction q using OnePoint.rec with
  | infty => exact Or.inr (Or.inl rfl)
  | coe z =>
    rcases (N59_2Fin.closure_half_im h).lt_or_eq with h1 | h1
    · exact Or.inl (N59_2Fin.mem_half.2 h1)
    · exact Or.inr (Or.inr ⟨z.re, congrArg pt (Complex.ext (by simp) (by simp [← h1]))⟩)

/-- A point of the line of the cover. -/
theorem F_real {y : ℝ} (hy : y ≠ 0) : F y = realPt (-(2 * π * y)⁻¹) := by
  have h : (2 * π * y : ℂ) ≠ 0 := by
    have := Real.pi_pos.ne'
    exact_mod_cast mul_ne_zero (mul_ne_zero two_ne_zero this) hy
  show exchange (pt (2 * π * y)) = _
  rw [N59_2Fin.exchange_of_ne h]
  show pt _ = pt _
  congr 1; push_cast; rfl

/-- The points of a side of the band. -/
theorem side_pts (h : Pic p S x t e l M c n a b g d σ) (s : Side) {q : Sph} (hq : q ∈ (upW p e l M c n g d s).trace) :
    ∃ w ∈ (d.walks p.K (vw p e l M c n) g s).trace, fc (el e l n) d.x ((d.slit p.K (vw p e l M c n) g).state.chart w) = q ∧
      ‖mE (fr d.x ((d.slit p.K (vw p e l M c n) g).state.chart w))‖ < 1 := by
  have hs := h.frm.slt
  have hd := h.chd
  obtain ⟨q₀, γ, hT, -, a2⟩ := h.side s
  have hst := h.stay s hT.mem a2
  set v := vw p e l M c n
  have hcl : ∀ w ∈ (d.walks p.K v g s).trace, (d.slit p.K v g).state.chart w ∈ closure half := fun w hw => by
    have h1 : (d.slit p.K v g).state.chart w ∈ ((lc d p.K v g s).part q₀ 1).trace := by
      rw [a2, (N7_4Fin.map_facts' (hd.slt.geo.cont.mono (hd.walk_sub s))).2.2]; exact ⟨w, hw, rfl⟩
    exact hd.sub s (N30_1Subparts.trace_part_subset hT.mem.1 hT.mem.2.le le_rfl h1)
  have e1 := (N7_4Fin.map_facts' (hd.slt.geo.cont.mono (hd.walk_sub s))).2.2
  have e2 := (N7_4Fin.map_facts' (c := (d.walks p.K v g s).map (d.slit p.K v g).state.chart) (f := fr d.x) (turn_fr d.x).cont.continuousOn).2.2
  have h3 : ContinuousOn (Lc (el e l n)) (((d.walks p.K v g s).map (d.slit p.K v g).state.chart).map (fr d.x)).trace := by
    refine hs.cont.mono ?_
    rw [e2, e1]
    rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    exact (turn_fr d.x).maps' (hcl w hw)
  have hq' : q ∈ ((((d.walks p.K v g s).map (d.slit p.K v g).state.chart).map (fr d.x)).map (Lc (el e l n))).trace := hq
  rw [(N7_4Fin.map_facts' h3).2.2, e2, e1] at hq'
  obtain ⟨_, ⟨_, ⟨w, hw, rfl⟩, rfl⟩, rfl⟩ := hq'
  refine ⟨w, hw, rfl, ?_⟩
  have h1 : (d.slit p.K v g).state.chart w ∈ ((lc d p.K v g s).part q₀ 1).trace := by rw [a2, e1]; exact ⟨w, hw, rfl⟩
  rw [N15_1.trace_part _ hT.mem.1 hT.mem.2.le le_rfl] at h1
  obtain ⟨o, ho, e3⟩ := h1
  rw [← e3]
  exact (hst o ho).trans (rn_mem n).2

/-- **The left side misses the line to the left of the root.** -/
theorem left_off (hp : Mono p) (h : Pic p (Mt (dual p.K)) x t e l M c n a b g d σ) {y : ℝ} (hy : y < 0) :
    F y ∉ (upW p e l M c n g d .left).trace := by
  intro hq
  have hs := h.frm.slt
  have hd := h.chd
  obtain ⟨w, hw, hf, hn⟩ := side_pts h .left hq
  have hmis := hd.tst .left d.plan (foreverTurn Side.left.θ .left) rfl hd.val.2.2.1.1 hd.dn _
    (isOpen_lt continuous_const (continuous_id.add continuous_const)) (left_big h.frm hp hd.e hd.val)
  have hg := hd.slt.geo
  set f := (d.slit p.K (vw p e l M c n) g).state.chart with hfd
  have hpi := Real.pi_pos
  rw [F_real hy.ne] at hf
  have ht0 : 0 < -(2 * π * y)⁻¹ := neg_pos.2 (inv_lt_zero.2 (by nlinarith))
  -- the point is not inside, nor at infinity
  have hin : f w ∉ half := fun h1 => by
    have h2 : fc (el e l n) d.x (f w) ∈ Lc (el e l n) '' half := by rw [← Slt.fc_img (ℓ := el e l n) (x := d.x)]; exact ⟨_, h1, rfl⟩
    rw [hf] at h2
    obtain ⟨z, hz, e1⟩ := h2
    exact N7_3Fin.realPt_not_half _ (e1 ▸ hs.mapsO hz)
  have hpo : f w ≠ pole := fun h1 => by
    rw [h1] at hf
    have h2 : fc (el e l n) d.x pole = pole := by
      show Lc (el e l n) (exchange (translate (d.x : ℂ) pole)) = pole
      rw [N59_2Fin.translate_pole, N59_2Fin.exchange_pole]; exact hs.root
    exact N42_1Fin.realPt_ne_pole _ (hf.symm.trans h2)
  rcases cl_cases (hd.walk_sub .left hw) with h1 | h1 | ⟨u, rfl⟩
  · exact hin (hg.up h1).1
  · exact hpo (by rw [h1]; exact hg.inf)
  have hu : u ≠ 0 := by
    rintro rfl
    refine hin ?_
    rw [show realPt 0 = pt 0 from N7_3Fin.realPt_zero, hg.tip]; exact hd.slt.tip
  have hcl : f (realPt u) ∈ closure half := by
    obtain ⟨s, hs'⟩ := N42_1Fin.exists_side hu
    rcases hg.bd s u hs' with h1 | ⟨z, -, h1⟩
    · exact hg.sub h1
    · rw [h1]; exact N7_3Fin.realPt_mem z
  obtain h1 | h1 | ⟨y', h1⟩ := cl_cases hcl
  · exact hin h1
  · exact hpo h1
  refine hmis u hu hw ⟨y', ?_, h1.symm⟩
  rw [h1] at hf hn
  show 2 < y' + d.x
  have h0 : y' + d.x ≠ 0 := fun h2 => by
    have h3 : fr d.x (realPt y') = pole := by
      show exchange (pt ((y' : ℂ) + (d.x : ℂ))) = pole
      rw [show (y' : ℂ) + (d.x : ℂ) = 0 by exact_mod_cast h2, N59_2Fin.exchange_zero]
    have hI : Complex.I ∈ N6_3Nest.cdisk 1 := ⟨by simp, by simp⟩
    have h4 : mE pole = Complex.I := by
      have h5 := mE_kE hI
      rwa [show kE Complex.I = pole by unfold kE; exact ite_eq_left rfl] at h5
    rw [h3, h4, Complex.norm_I] at hn
    exact lt_irrefl _ hn
  obtain ⟨s, hz, hee, hs0, h2⟩ := h.frm.real_pt h0 hf
  have hs1 : |s| < 1 := by
    have h3 : zt d.x y' = mE (fr d.x (realPt y')) := rfl
    rw [← h3, hz, Complex.norm_real] at hn; exact hn
  have hb : |ee s| < 1 / 2 := by rw [ee_abs]; exact ee_lt hs1
  rcases h2 with ⟨-, h2⟩ | ⟨i, h2⟩
  · have hneg : s < 0 := by
      by_contra hc
      have h3 := (el_pos h.frm hs1 (lt_of_le_of_ne (not_lt.1 hc) hs0.symm)).1
      rw [h2] at ht0
      exact absurd ht0 (not_lt.2 (div_nonpos_of_nonpos_of_nonneg (by norm_num) h3.le))
    have h4 : ee s < 0 := div_neg_of_neg_of_pos hneg (by positivity)
    rw [hee] at h4 hb
    have h5 : 0 < y' + d.x := inv_pos.1 (by linarith)
    rw [abs_neg, abs_of_pos (inv_pos.2 h5)] at hb
    rw [one_div] at hb
    exact (inv_lt_inv₀ h5 (by norm_num)).1 hb
  · rw [hee, h2] at hb
    cases i <;> norm_num [Side.sign, abs_of_pos, abs_div] at hb

end IGBlueprint.Lib.N72_7Fin.Kfd
