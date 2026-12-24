import IGBlueprint.Lib.N11_4LrsWay
import IGBlueprint.Lib.N11_4LabelRoom
import IGBlueprint.Lib.N11_4GeoSep

/-!
# Node 11.4, the room clause for the labels: the curve of the clause from a connecting set

`room_curve`: a path which starts at a face of the box gives a curve as `LabelRoom` asks it.  `to_box`, `to_ray`: such a path from a connecting set, to a point of
it, or to the wall beyond the level `32L`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex

namespace IGBlueprint.Lib.N11_4Lrs
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4GeoA

theorem dil_open_half {t : ℝ} {p : Sph} (hp : p ∈ half) : dilation (Real.exp t) p ∈ half := by
  obtain ⟨z, hz, rfl⟩ := hp
  refine pt_half.2 ?_
  change 0 < ((Real.exp t : ℂ) * z).im
  rw [Complex.im_ofReal_mul]
  exact mul_pos (Real.exp_pos t) hz

theorem room_curve {B : EndBox} (hB : B.valid) (t : ℝ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {g : ℝ → Sph} (hg : ContinuousOn g (Icc 0 1))
    (g0 : g 0 = dilation (Real.exp t) (B.F (door σ))) (gh : ∀ u ∈ Ico (0 : ℝ) 1, g u ∈ half) {O G : Set Sph}
    (gO : ∀ u ∈ Icc (0 : ℝ) 1, g u ∉ O) (g1 : g 1 ∈ G) :
    ∃ γ : ℝ → Sph, ∃ t₀ ∈ Ioo (0 : ℝ) 1, ContinuousOn γ (Icc 0 1) ∧ (∀ u ∈ Ico (0 : ℝ) 1, γ u ∈ half) ∧
      (∀ u ∈ Icc 0 t₀, γ u ∈ dilation (Real.exp t) '' (B.F '' roomStart)) ∧
      γ t₀ ∈ dilation (Real.exp t) '' (B.F '' {z | z ∈ roomStart ∧ z.im = σ * 2}) ∧ Disjoint (γ '' Icc t₀ 1) O ∧ γ 1 ∈ G := by
  let z : ℝ → ℂ := fun u => ⟨1, 2 * σ * u⟩
  have hz : ∀ u ∈ Icc (0 : ℝ) 1, z u ∈ roomStart := by
    intro u hu
    refine ⟨by norm_num [z], by norm_num [z], ?_⟩
    change |2 * σ * u| ≤ 2
    rw [abs_mul, abs_mul, abs_of_nonneg hu.1]
    have : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
    rw [this]; norm_num; exact hu.2
  have hsub : roomStart ⊆ EndBox.frame := by
    rintro w ⟨a, b, c⟩
    exact ⟨⟨by linarith, by linarith⟩, c.trans (by norm_num)⟩
  have cz : Continuous z := by
    have : z = fun u : ℝ => (1 : ℂ) + ((2 * σ * u : ℝ) : ℂ) * Complex.I := by
      funext u
      apply Complex.ext <;> simp [z]
    rw [this]; fun_prop
  let h : ℝ → Sph := fun u => dilation (Real.exp t) (B.F (z u))
  have ch : ContinuousOn h (Icc 0 1) :=
    (dil_cont t).comp_continuousOn (hB.1.comp cz.continuousOn fun u hu => hsub (hz u hu))
  have h1 : h 1 = g 0 := by
    rw [g0]
    change dilation (Real.exp t) (B.F ⟨1, 2 * σ * 1⟩) = _
    rw [mul_one]; rfl
  have hh : ∀ u ∈ Icc (0 : ℝ) 1, h u ∈ half := fun u hu => dil_open_half (hB.2.2 ⟨_, hsub (hz u hu), rfl⟩)
  have h2 : (1 / 2 : ℝ) ∈ Icc (1 / 2 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
  refine ⟨glue h g, 1 / 2, ⟨by norm_num, by norm_num⟩, glue_cont ch hg h1, ?_, ?_, ?_, ?_, ?_⟩
  · intro u hu
    rcases le_total u (1 / 2) with h3 | h3
    · rw [glue_left h3]; exact hh _ ⟨by linarith [hu.1], by linarith⟩
    · rw [glue_right h1 h3]; exact gh _ ⟨by linarith, by linarith [hu.2]⟩
  · intro u hu
    rw [glue_left hu.2]
    exact ⟨_, ⟨_, hz (2 * u) ⟨by linarith [hu.1], by linarith [hu.2]⟩, rfl⟩, rfl⟩
  · rw [glue_left le_rfl]
    refine ⟨_, ⟨z (2 * (1 / 2)), ⟨hz _ ⟨by norm_num, by norm_num⟩, ?_⟩, rfl⟩, rfl⟩
    change 2 * σ * (2 * (1 / 2)) = σ * 2
    ring
  · rw [disjoint_left]
    rintro _ ⟨u, hu, rfl⟩ hO
    rw [glue_right h1 hu.1] at hO
    exact gO _ ⟨by linarith [hu.1], by linarith [hu.2]⟩ hO
  · rw [glue_right h1 (by norm_num)]
    norm_num
    exact g1

/-- To a point of the connecting set. -/
theorem to_box {O E : Set Sph} (hO : IsClosed O) (hE : IsPreconnected E) (hEh : E ⊆ half) (hd : Disjoint E O) {p f : Sph} (hp : p ∈ E)
    (hf : f ∈ E) : ∃ g : ℝ → Sph, ContinuousOn g (Icc 0 1) ∧ g 0 = p ∧ (∀ u ∈ Ico (0 : ℝ) 1, g u ∈ half) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, g u ∉ O) ∧ g 1 = f := by
  obtain ⟨g, h1, h2, h3, h4⟩ := path_of_conn hO hE hEh hd hp hf
  exact ⟨g, h1, h2, fun u hu => (h4 u ⟨hu.1, hu.2.le⟩).1, fun u hu => (h4 u hu).2, h3⟩

/-- The half plane beyond a level of the other end. -/
def farOut (e : End) (c : ℝ) : Set Sph := half ∩ {q | high c (e.turn q)}

theorem farOut_conn (e : End) (c : ℝ) : IsPreconnected (farOut e c) := by
  have h : farOut e c = e.turn '' (half ∩ {q | high c q}) := by
    ext q
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, h2⟩
      exact ⟨e.turn (pt z), ⟨N11_4Md.turn_half e hz, h2⟩, N11_4Md.turn_turn e _⟩
    · rintro ⟨_, ⟨⟨z, hz, rfl⟩, h2⟩, rfl⟩
      refine ⟨N11_4Md.turn_half e hz, ?_⟩
      change high c (e.turn (e.turn (pt z)))
      rwa [N11_4Md.turn_turn]
  rw [h]
  exact (half_high_conn c).image _ (N11_4Md.turn_cont e).continuousOn

/-- To the wall. -/
theorem to_ray {e : End} {L : ℝ} (hL : 1 ≤ L) (s : Side) {O E : Set Sph} (hO : IsClosed O) (hE : IsPreconnected E) (hEh : E ⊆ half)
    (hd : Disjoint E O) {p f : Sph} (hp : p ∈ E) (hf : f ∈ E) (hff : high (32 * L) (e.turn f)) (hlev : ∀ q, high (32 * L) (e.turn q) → q ∉ O) :
    ∃ g : ℝ → Sph, ContinuousOn g (Icc 0 1) ∧ g 0 = p ∧ (∀ u ∈ Ico (0 : ℝ) 1, g u ∈ half) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, g u ∉ O) ∧ g 1 ∈ s.physicalRay := by
  set R : ℝ := Real.exp (-e.sign * (34 * L)) with hR
  have hR0 : 0 < R := Real.exp_pos _
  let z : ℝ → ℂ := fun u => ((s.sign * R : ℝ) : ℂ) + ((R * (1 - u) : ℝ) : ℂ) * Complex.I
  have cz : Continuous z := by fun_prop
  have s1 : |s.sign| = 1 := by cases s <;> norm_num [Side.sign]
  have zre : ∀ u, (z u).re = s.sign * R := fun u => by simp [z]
  have zim : ∀ u, (z u).im = R * (1 - u) := fun u => by simp [z]
  have lo : ∀ u, R ≤ ‖z u‖ := fun u => by
    have h1 := Complex.abs_re_le_norm (z u)
    rwa [zre, abs_mul, s1, one_mul, abs_of_pos hR0] at h1
  have up : ∀ u ∈ Icc (0 : ℝ) 1, ‖z u‖ ≤ 2 * R := fun u hu => by
    have h1 := Complex.norm_le_abs_re_add_abs_im (z u)
    rw [zre, zim, abs_mul, s1, one_mul, abs_of_pos hR0, abs_of_nonneg (mul_nonneg hR0.le (by linarith [hu.2]))] at h1
    nlinarith [hu.1]
  have lev : ∀ u ∈ Icc (0 : ℝ) 1, high (32 * L) (e.turn (pt (z u))) := by
    intro u hu
    have h0 : 0 < ‖z u‖ := hR0.trans_le (lo u)
    have z0 : z u ≠ 0 := norm_pos_iff.1 h0
    have p0 : pt (z u) ≠ pt 0 := fun h => z0 (OnePoint.coe_injective h)
    have h1 : -e.sign * (34 * L) ≤ Real.log ‖z u‖ := (Real.le_log_iff_exp_le h0).2 (lo u)
    have h2 : Real.log ‖z u‖ ≤ 1 + -e.sign * (34 * L) := by
      rw [Real.log_le_iff_le_exp h0, Real.exp_add]
      refine (up u hu).trans (mul_le_mul_of_nonneg_right ?_ hR0.le)
      have := Real.add_one_le_exp (1 : ℝ); linarith
    cases e
    · refine Or.inr ⟨p0, ?_⟩
      change 32 * L < Real.log ‖z u‖
      simp only [End.sign] at h1; linarith
    · refine N10_8Fin.high_exch.2 (Or.inr ⟨OnePoint.coe_ne_infty _, ?_⟩)
      change Real.log ‖z u‖ < -(32 * L)
      simp only [End.sign] at h2; linarith
  have h0 : pt (z 0) ∈ farOut e (32 * L) := ⟨pt_half.2 (by rw [zim]; linarith), lev 0 ⟨le_rfl, zero_le_one⟩⟩
  have hF : farOut e (32 * L) ⊆ half := inter_subset_left
  obtain ⟨g, g1, g2, g3, g4⟩ := path_of_conn hO (hE.union f hf (show f ∈ farOut e (32 * L) from ⟨hEh hf, hff⟩) (farOut_conn e (32 * L))) (union_subset hEh hF)
    (hd.union_left (disjoint_left.2 fun q hq => hlev q hq.2)) (Or.inl hp) (Or.inr h0)
  have ch : ContinuousOn (fun u => pt (z u)) (Icc 0 1) := (OnePoint.continuous_coe.comp cz).continuousOn
  refine ⟨glue g fun u => pt (z u), glue_cont g1 ch g3, ?_, ?_, ?_, ?_⟩
  · rw [glue_left (by norm_num), mul_zero, g2]
  · intro u hu
    rcases le_total u (1 / 2) with h3 | h3
    · rw [glue_left h3]; exact (g4 _ ⟨by linarith [hu.1], by linarith⟩).1
    · rw [glue_right g3 h3]
      refine pt_half.2 ?_
      rw [zim]
      exact mul_pos hR0 (by linarith [hu.2])
  · intro u hu
    rcases le_total u (1 / 2) with h3 | h3
    · rw [glue_left h3]; exact (g4 _ ⟨by linarith [hu.1], by linarith⟩).2
    · rw [glue_right g3 h3]; exact hlev _ (lev _ ⟨by linarith, by linarith [hu.2]⟩)
  · rw [glue_right g3 (by norm_num)]
    have e1 : z (2 * 1 - 1) = ((s.sign * R : ℝ) : ℂ) := by simp only [z]; norm_num
    refine ⟨s.sign * R, ?_, ?_⟩
    · cases s
      · change 0 < -1 * (-1 * R); linarith
      · change 0 < 1 * (1 * R); linarith
    · rw [e1]; rfl

end IGBlueprint.Lib.N11_4Lrs
