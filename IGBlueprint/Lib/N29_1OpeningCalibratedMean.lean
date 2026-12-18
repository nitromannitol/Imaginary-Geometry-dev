import IGBlueprint.Lib.N29_1OpeningGap
import IGBlueprint.Lib.N29_1BankIntegral

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N29_1
open IGBlueprint N29_2

/-- Points of the anchoring interval lie on the same side of zero as the anchor,
and their absolute values lie in the prescribed open annulus. -/
theorem anchor_interval_sign {o : Opening} (hv : o.valid) {u : ℝ} (hu : u ∈ o.interval) :
    |u| ∈ Ioo (3*o.R/2) (2*o.R) ∧ (u < 0 ↔ o.x < 0) := by
  obtain ⟨hI,hδ,-⟩ := BankTest.bump_spec hv
  rw [hI] at hu
  have hu' := hδ.2 u ⟨hu.1.le,hu.2.le⟩
  have hno : (0 : ℝ) ∉ o.interval := by
    intro h
    rw [hI] at h
    have hzero := (hδ.2 0 ⟨h.1.le,h.2.le⟩).1.1
    rw [abs_zero] at hzero
    linarith [hv.2.1]
  have hx : o.x ∈ o.interval := by rw [hI]; exact ⟨by linarith [hδ.1],by linarith [hδ.1]⟩
  refine ⟨hu'.1,⟨fun hh => ?_,fun hh => ?_⟩⟩
  · by_contra! h
    apply hno
    rw [hI] at hx ⊢
    exact ⟨hu.1.trans_le hh.le,lt_of_le_of_lt h hx.2⟩
  · by_contra! h
    apply hno
    rw [hI] at hx ⊢
    exact ⟨hx.1.trans_le hh.le,lt_of_le_of_lt h hu.2⟩

/-- At an unforced anchor the regular reciprocal disk mean, with the two
normalized opening logarithms, has exactly the bare chordal bank height. -/
theorem opening_real_mean_eq {p : Seed} (hp : p.good) (U X : ℝ) (hX : X ∈ Icc 0 fullTurn)
    (z : ℂ) (R x : ℝ) {u : ℝ}
    (hv : (PlaneTurn.before (-U) (-(U+X)) p.ρ z R x).valid)
    (hu : (PlaneTurn.before (-U) (-(U+X)) p.ρ z R x).unforced)
    (hmem : u ∈ (PlaneTurn.before (-U) (-(U+X)) p.ρ z R x).interval) :
    let o := PlaneTurn.before (-U) (-(U+X)) p.ρ z R x
    o.a.harmonic p.q p.C (o.f (u : ℂ)) + o.correction p.q p.b (u : ℂ) = o.word.heights p.q o.x := by
  intro o
  have hR := hv.2.1
  have hz := hv.2.2.1
  have hx := hv.2.2.2.2.1
  obtain ⟨ha,hsign⟩ := anchor_interval_sign hv hmem
  have huI : u ∈ Ioo (-(3*R)) (3*R) := by
    have h : |u| < 3*R := ha.2.trans (by change 2*R < 3*R; linarith)
    exact abs_lt.1 h
  let θ := (o.lift (u : ℂ)).im+U
  obtain ⟨hmono,h0,hgap⟩ := opening_real_gap (-U) (-(U+X)) p.ρ z R x hR hz
  obtain ⟨hreal,hcis,hder⟩ := opening_real_arguments (-U) (-(U+X)) p.ρ z R x hR hz u huI
  obtain ⟨hpiv,hpiv'⟩ := opening_pivot_spec (-U) (-(U+X)) p.ρ z R x (by linarith)
  have hθgap : θ ∈ Ioo (o.pivot-fullTurn) o.pivot := by simpa only [θ,sub_neg_eq_add] using hgap u huI
  have h0I : (0 : ℝ) ∈ Ioo (-(3*R)) (3*R) := ⟨by linarith,by linarith⟩
  have hθpos : 0 < u → 0 < θ := by
    intro hh
    have h := hmono h0I huI hh
    rw [h0] at h
    simpa only [θ,sub_neg_eq_add] using h
  have hθneg : u < 0 → θ < 0 := by
    intro hh
    have h := hmono huI h0I hh
    rw [h0] at h
    simpa only [θ,sub_neg_eq_add] using h
  have hcut : o.a.gap (0 : Fin 1) = fullTurn-X := by
    change -(U+X)+2*π*((1 : ℤ) : ℝ)-(-U) = _
    unfold fullTurn
    push_cast
    ring
  have hcutne : fullTurn-X ≠ o.pivot := by
    intro he
    have hmark := hv.2.2.2.1 (0 : Fin 1)
    change cis (-(U+X)) ≠ o.poleImage at hmark
    apply hmark
    rw [← hpiv',← he,show -U+(fullTurn-X) = -(U+X)+fullTurn by ring]
    unfold fullTurn
    rw [N21_2.cis_add,show cis (2*π) = 1 by simpa using N21_2.cis_int 1,mul_one]
  have hcoef : o.a.strength p.q-chi p.q = p.r/fullTurn := by
    unfold CircleWord.strength CircleWord.total
    change chi p.q + (2 + (∑ i : Fin 1, p.ρ))/(2*Real.sqrt p.q)-chi p.q = _
    simp only [Fin.sum_univ_one]
    rw [PlaneTurn.r_eq]
    unfold fullTurn
    field_simp [Real.pi_ne_zero,(Real.sqrt_pos.2 hp.1).ne']
    ring
  have ho : o.a = CircleWord.reciprocal (-U) (-(U+X)) p.ρ := rfl
  have hcorr : o.correction p.q p.b (u : ℂ) = p.r/fullTurn*(o.lift (u : ℂ)).im-chi p.q*(π/2) := by
    unfold Opening.correction
    rw [hreal,hder]
    linear_combination ((o.lift (u : ℂ)).im)*hcoef
  rw [hcorr,heights_at_unforced hu]
  have hq := Real.sqrt_pos.2 hp.1
  by_cases hxneg : x < 0
  · have huneg : u < 0 := hsign.mpr hxneg
    have hθn := hθneg huneg
    have hcutlt : fullTurn-X < o.pivot := by
      refine lt_of_le_of_ne (le_of_not_gt fun hh => (not_lt_of_ge hxneg.le) ((hu (0 : Fin 1)).2 (by rwa [hcut]))) hcutne
    have hgap' : θ+fullTurn ∈ Ioo 0 fullTurn := ⟨by linarith [hθgap.1,hpiv.1],by linarith⟩
    have hside : fullTurn-X < θ+fullTurn := by linarith [hθgap.1]
    have hf : o.f (u : ℂ) = cis (θ+fullTurn-U) := by
      rw [hcis,show θ+fullTurn-U = (o.lift (u : ℂ)).im+fullTurn by dsimp [θ]; ring]
      unfold fullTurn
      rw [N21_2.cis_add,show cis (2*π) = 1 by simpa using N21_2.cis_int 1,mul_one]
    rw [ho,hf,reciprocal_boundary_mean hp U X hX hgap' (ne_of_gt hside),if_neg (not_lt_of_gt hside),if_pos hxneg]
    rw [show lam p.q = π/Real.sqrt p.q from rfl]
    unfold Seed.C Seed.σ
    rw [PlaneTurn.r_eq]
    unfold fullTurn at *
    dsimp only [θ]
    field_simp [hq.ne',Real.pi_ne_zero]
    ring
  · have hup : 0 < u := by
      have h := ha.1
      have hn : ¬u < 0 := fun hu' => hxneg (hsign.mp hu')
      rw [abs_of_nonneg (le_of_not_gt hn)] at h
      linarith
    have hθp := hθpos hup
    have hcutgt : o.pivot < fullTurn-X := by
      refine lt_of_le_of_ne (le_of_not_gt fun hh => hxneg ((hu (0 : Fin 1)).1 (by rwa [hcut]))) hcutne.symm
    have hgap' : θ ∈ Ioo 0 fullTurn := ⟨hθp,hθgap.2.trans hpiv.2⟩
    have hside : θ < fullTurn-X := hθgap.2.trans hcutgt
    have hf : o.f (u : ℂ) = cis (θ-U) := by rw [hcis]; congr 1; dsimp [θ]; ring
    rw [ho,hf,reciprocal_boundary_mean hp U X hX hgap' hside.ne,if_pos hside,if_neg hxneg]
    rw [show lam p.q = π/Real.sqrt p.q from rfl]
    unfold Seed.C Seed.σ
    rw [PlaneTurn.r_eq]
    unfold fullTurn at *
    dsimp only [θ]
    field_simp [hq.ne',Real.pi_ne_zero]
    ring

end IGBlueprint.Lib.N29_1
