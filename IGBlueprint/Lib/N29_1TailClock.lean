import IGBlueprint.Lib.N29_1Continue
import IGBlueprint.Lib.N24_5I

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N29_1

open IGBlueprint N24_5 N4_3Rep

local notation "I" => unitInterval

/-- A cut in any raw representative corresponds to the cut in the constant-clock
representative at the normalized clock value. The entire remaining pieces agree. -/
theorem raw_tail_eq_part {p : RawCurve} (hL : 0 < Curve.clock p 1) (s : I)
    (hs : (Phi p s : ℝ) < 1) :
    Curve.ofRaw (p.comp (tailMap s)) = (Curve.ofRaw p).part (Phi p s) 1 := by
  rw [part_eq_tail]
  let ψ₀ := Phi p ∘ tailMap s
  have hψ₀c : Continuous ψ₀ := (Phi_continuous p).comp (tailMap s).continuous
  have htm : Monotone (tailMap s) := fun u v huv => by
    change (s : ℝ) + (1-(s : ℝ))*(u : ℝ) ≤ (s : ℝ) + (1-(s : ℝ))*(v : ℝ)
    have huv' : (u : ℝ) ≤ (v : ℝ) := huv
    have hs' : 0 ≤ 1-(s : ℝ) := sub_nonneg.2 s.2.2
    exact add_le_add_right (mul_le_mul_of_nonneg_left huv' hs') _
  have hψ₀m : Monotone ψ₀ := (Phi_mono p).comp htm
  have hψ₀0 : ψ₀ 0 = Phi p s := by
    change Phi p (tailMap s 0) = _
    congr 1
    apply Subtype.ext
    change (s : ℝ) + (1-(s : ℝ))*0 = s
    ring
  have hψ₀1 : ψ₀ 1 = 1 := by
    change Phi p (tailMap s 1) = 1
    have ht : tailMap s 1 = 1 := by
      apply Subtype.ext
      change (s : ℝ) + (1-(s : ℝ))*1 = 1
      ring
    rw [ht, Phi_one p hL]
  let c := (Phi p s : ℝ)
  let ψ : I → I := fun u => ⟨((ψ₀ u : ℝ)-c)/(1-c), by
    have h1 : c ≤ (ψ₀ u : ℝ) := by
      have h := hψ₀m (show (0 : I) ≤ u from u.2.1)
      rw [hψ₀0] at h
      exact h
    exact ⟨div_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hs.le),
      (div_le_one (sub_pos.2 hs)).2 (by linarith [(ψ₀ u).2.2])⟩⟩
  have hψc : Continuous ψ := ((continuous_subtype_val.comp hψ₀c).sub continuous_const).div_const _ |>.subtype_mk _
  have hψm : Monotone ψ := by
    intro u v huv
    change ((ψ₀ u : ℝ)-c)/(1-c) ≤ ((ψ₀ v : ℝ)-c)/(1-c)
    exact div_le_div_of_nonneg_right
      (sub_le_sub_right (show (ψ₀ u : ℝ) ≤ (ψ₀ v : ℝ) from hψ₀m huv) _) (sub_nonneg.2 hs.le)
  have hψ0 : ψ 0 = 0 := by
    apply Subtype.ext
    change ((ψ₀ 0 : ℝ)-c)/(1-c) = 0
    rw [hψ₀0]
    simp [c]
  have hψ1 : ψ 1 = 1 := by
    apply Subtype.ext
    change ((ψ₀ 1 : ℝ)-c)/(1-c) = 1
    rw [hψ₀1]
    exact div_self (sub_ne_zero.2 hs.ne')
  refine N6_3.ofRaw_comp_mono hψc hψm hψ0 hψ1 fun u => ?_
  change p (tailMap s u) = (Curve.ofRaw p).rep (tailMap (Phi p s) (ψ u))
  rw [← N1_1.rep_ofRaw_Phi hL (tailMap s u)]
  congr 1
  apply Subtype.ext
  change (ψ₀ u : ℝ) = c+(1-c)*(((ψ₀ u : ℝ)-c)/(1-c))
  have hden : 1-c ≠ 0 := sub_ne_zero.2 hs.ne'
  field_simp [hden]
  ring

/-- The forward proper-line correspondence is onto the whole forward tail. -/
theorem surjOn_forward_match {a b : ℝ → ℂ} (ha : ProperLine a) (hb : ProperLine b)
    {s t : ℝ} {R : ℝ → ℝ} (hc : ContinuousOn R (Ici s)) (hm : StrictMonoOn R (Ici s))
    (h0 : R s = t) (he : ∀ u ∈ Ici s, b (R u) = a u) :
    SurjOn R (Ici s) (Ici t) := by
  intro y hy
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image
    ((Complex.continuous_re.comp hb.cont).continuousOn : ContinuousOn (Complex.re ∘ b) (Icc t y))
  obtain ⟨u, hu, hMu⟩ := ((eventually_ge_atTop s).and (ha.hi.eventually (eventually_gt_atTop M))).exists
  have hRu : t ≤ R u := by rw [← h0]; exact hm.monotoneOn (mem_Ici.2 le_rfl) hu hu
  have hgt : y < R u := by
    by_contra hh
    have h := hM (mem_image_of_mem (Complex.re ∘ b) ⟨hRu, le_of_not_gt hh⟩)
    change (b (R u)).re ≤ M at h
    rw [he u hu] at h
    exact (not_lt_of_ge h) hMu
  have hI : y ∈ Icc (R s) (R u) := ⟨h0.symm ▸ hy, hgt.le⟩
  obtain ⟨r, hr, hr'⟩ := intermediate_value_Icc hu (hc.mono Icc_subset_Ici_self) hI
  exact ⟨r, hr.1, hr'⟩

end IGBlueprint.Lib.N29_1
