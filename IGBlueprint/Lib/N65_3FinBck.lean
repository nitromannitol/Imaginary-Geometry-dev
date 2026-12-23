import IGBlueprint.Lib.N65_3FinFlp
import IGBlueprint.Lib.N62_8FinDetHgt

/-!
# Node 65.3: the height gap at a wall which runs towards the root

`back_height`: a stage which comes to a wall of the weight `q`, and the wall runs towards the root of the stage. Then the height gap of the stage on
the wall is `-(period k + lam k * q)`, up to the sign of the side. It is zero for `q = k - 4` (`back_zero`): the stage and the wall merge.
The proof is the one of `HeightStep` of 62.8, with the wall on its other side.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real

namespace IGBlueprint.Lib.N65_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N27_3Fin (pairLift_mono pairLift_comp)
open IGBlueprint.Lib.N28_2Fin (IsPath)
open IGBlueprint.Lib.N62_8Fin

variable {k θ q t x₀ s' t' : ℝ} {U : Window} {h : Fld U} {w : Word} {X : Stage} {g : HField} {d : Receiver} {A C : Passage}
  {S : Set Sample} {r₁ δ : ℝ} {L : ℂ → ℂ → ℝ} {ρ : ℝ → ℝ}

/-- The chart of the wall itself. -/
theorem side_back (hI : Icc (s' - δ) (s' + δ) ⊆ A.I) (hS : Seat d (flp A s' δ) U x₀ (-s') r₁ L ρ) :
    SideChart A d.s s' r₁ (seat d x₀) L (fun z => d.arg ((x₀ : ℂ) + z)) (fun x => -ρ x) := by
  have hc := hS.chart
  refine ⟨hc.pos, hc.cont, hc.inj, hc.diff, hc.pair, hc.diag, ?_, hc.time.neg, fun x hx y hy hxy => ?_, fun x hx => ?_⟩
  · show -ρ 0 = s'
    rw [hc.at_, neg_neg]
  · have h1 := hc.mono hx hy hxy
    cases hs : d.s <;> rw [hs] at h1 <;> simp only [Side.opp, Side.sign] at h1 ⊢ <;> linarith
  · obtain ⟨h1, h2⟩ := hc.mem x hx
    exact ⟨hI (flp_mem h1), h2⟩

/-- **The height of the wall**, on its side `d.s`. -/
theorem wall_back (hk : flowing k) (hw : Reads k w g) (hP : Pic k θ h w X g d q A C t x₀ s' t') (hI : Icc (s' - δ) (s' + δ) ⊆ A.I)
    (hS : Seat d (flp A s' δ) U x₀ (-s') r₁ L ρ) (hb : Banked k h A s') : ∃ c : ℝ,
      A.offset + θ * chi k + chi k * (c - d.s.select 0 π) = d.s.sign * lam k * q ∧
      ∃ r ∈ Ioc 0 r₁, ∀ x ∈ Ioo (-r) r, ∀ y ∈ Ioo (-r) r, x < y →
        A.arg (min (-ρ x) (-ρ y)) (max (-ρ x) (-ρ y)) = L (x : ℝ) (y : ℝ) + c := by
  have hχ := chi_pos hk
  refine ⟨(d.s.sign * lam k * q - A.offset - θ * chi k) / chi k + d.s.select 0 π, by field_simp; ring, ?_⟩
  obtain ⟨r, hr, h1⟩ := hb d.s r₁ _ L _ _ (side_back hI hS) fun z hz => hS.maps (half_sub_base hz)
  refine ⟨r, hr, fun x hx y hy hxy => ?_⟩
  have hsub : halfDisk r ⊆ halfDisk r₁ := fun z hz => ⟨hz.1, ball_subset_ball hr.2 hz.2⟩
  have hrI : Ioo (x₀ - r) (x₀ + r) ⊆ d.base := fun y hy => by
    have := hS.real (y - x₀) ⟨by linarith [hy.1, hr.2], by linarith [hy.2, hr.2]⟩
    simpa using this
  have h2 := bv_move (chi k) (hw d.s d.base q hP.read) d.s hrI
  have hT : MapsTo (fun z => (x₀ : ℂ) + z) (points (hCap r)) (points d.cap) := by
    rw [cap_pts]; exact hS.cap.mono_left hsub
  rw [coord_change hP.diff ((coord_inj hP.maps hP.inj).mono (cap_rim hP.pos))
    (fun z hz => value_mem hP.maps (cap_rim hP.pos hz)) hP.lift hP.field (V := hCap r) (by fun_prop)
    (fun z _ v _ he => add_left_cancel he) hT continuousOn_const] at h2
  have h3 := bv_shift (c := θ * chi k) (bv_mono (h1 x hx y hy hxy) (I := {y | d.s.sign * y ∈ Ioo 0 r}) fun y hy => by
    have : d.s.sign * y ∈ Ioo 0 r := hy
    cases hs : d.s <;> rw [hs] at this <;> simp only [Side.sign] at this <;> constructor <;> linarith [this.1, this.2, hr.1])
  have h4 : (fun z => (0 : ℝ) + d.arg ((x₀ : ℂ) + z)) = fun z => d.arg ((x₀ : ℂ) + z) := funext fun z => zero_add _
  rw [h4] at h2
  have h5 := N59_2Fin.boundaryValue_unique (isOpen_Ioo.preimage (by fun_prop))
    ⟨d.s.sign * (r / 2), by show _ ∈ Ioo 0 r; rw [← mul_assoc, sign_sq, one_mul]; exact ⟨half_pos hr.1, half_lt_self hr.1⟩⟩ h2 h3
  unfold bankHeight at h5
  field_simp
  linarith

/-- A flattening of the wall in the half disc. -/
def flatB (d : Receiver) (x₀ : ℝ) (f : Flattening) (z : ℂ) : ℂ := (d.s.opp.sign : ℂ) * f.F (seat d x₀ z)

theorem flatB_im (f : Flattening) (z : ℂ) : (flatB d x₀ f z).im = d.s.opp.sign * (f.F (seat d x₀ z)).im := by
  rw [flatB, Complex.im_ofReal_mul]

theorem flatB_re (f : Flattening) (z : ℂ) : (flatB d x₀ f z).re = d.s.opp.sign * (f.F (seat d x₀ z)).re := by
  rw [flatB, Complex.re_ofReal_mul]

/-- **The number of turns of a flattening in the half disc.** -/
theorem flatB_turn (hI : Icc (s' - δ) (s' + δ) ⊆ A.I) (hS : Seat d (flp A s' δ) U x₀ (-s') r₁ L ρ) {f : Flattening} (hf : f.straight A s') :
    ∃ r ∈ Ioc 0 r₁, ∃ m : ℤ, (∀ x ∈ Ioo (-r) r, (flatB d x₀ f (x : ℝ)).im = 0) ∧
      (∀ x ∈ Ioo (-r) r, x ≠ 0 → L 0 (x : ℝ) + f.L (A.pos s') (A.pos (-ρ x)) + d.s.opp.select π 0 = m * fullTurn) ∧
      ∀ z ∈ base r, (0 < z.im → 0 < (flatB d x₀ f z).im) ∧
        (z ≠ 0 → L 0 z + f.L (A.pos s') (seat d x₀ z) + d.s.opp.select π 0 + z.arg = (flatB d x₀ f z).arg + m * fullTurn) := by
  obtain ⟨h1, h2, N, hN, h3, h4⟩ := hf
  have hT := side_back hI hS
  have h0I : (0 : ℝ) ∈ Ioo (-r₁) r₁ := ⟨by linarith [hT.pos], hT.pos⟩
  have hs0 : seat d x₀ 0 = A.pos s' := by
    have := (hT.mem 0 h0I).2
    rwa [Complex.ofReal_zero, hT.at_] at this
  obtain ⟨r, hr, hr1, hrN⟩ : ∃ r > 0, r ≤ r₁ ∧ ∀ x ∈ Ioo (-r) r, -ρ x ∈ N := by
    have h5 := hT.time.continuousAt (Ioo_mem_nhds h0I.1 h0I.2)
    rw [ContinuousAt, hT.at_] at h5
    obtain ⟨e, he, h6⟩ := Metric.eventually_nhds_iff.1 (h5.eventually hN)
    refine ⟨min e r₁, lt_min he hT.pos, min_le_right _ _, fun x hx => h6 ?_⟩
    rw [Real.dist_eq, sub_zero, abs_lt]
    exact ⟨by linarith [hx.1, min_le_left e r₁], hx.2.trans_le (min_le_left _ _)⟩
  have hsub : Ioo (-r) r ⊆ Ioo (-r₁) r₁ := Ioo_subset_Ioo (by linarith) hr1
  have hseat : ∀ x ∈ Ioo (-r) r, seat d x₀ (x : ℝ) = A.pos (-ρ x) := fun x hx => (hT.mem x (hsub hx)).2
  have hP := pairLift_sign (pairLift_mono (pairLift_comp hT.pair hT.cont h1 (mapsTo_univ _ _)) (base_mono hr1)) d.s.opp
  have hre : ∀ x ∈ Ioo (-r) r, (flatB d x₀ f (x : ℝ)).im = 0 := fun x hx => by
    rw [flatB_im, hseat x hx, h4 _ (hrN x hx), mul_zero]
  have hc : ContinuousOn (flatB d x₀ f) (base r) :=
    continuousOn_const.mul (f.F.continuous.comp_continuousOn (hT.cont.mono (base_mono hr1)))
  have hm : StrictMonoOn (fun x : ℝ => (flatB d x₀ f x).re) (Ioo (-r) r) := fun x hx y hy hxy => by
    have h5 := hT.mono (hsub hx) (hsub hy) hxy
    simp only [flatB_re, hseat x hx, hseat y hy]
    cases hs : d.s <;> rw [hs] at h5 <;> simp only [Side.opp, Side.sign] at h5 ⊢
    · have := h3 (hrN x hx) (hrN y hy) (by linarith)
      simp only at this; linarith
    · have := h3 (hrN y hy) (hrN x hx) (by linarith)
      simp only at this; linarith
  obtain ⟨m, hm1, r', hr', hm2⟩ := half_turn hr hP hc (by simp [hs0, h2]) hre hm
  refine ⟨r', ⟨hr'.1, hr'.2.trans hr1⟩, m, fun x hx => hre x (Ioo_subset_Ioo (neg_le_neg hr'.2) hr'.2 hx),
    fun x hx hx0 => ?_, fun z hz => ⟨(hm2 z hz).1, fun hz0 => ?_⟩⟩
  · have hx' := Ioo_subset_Ioo (neg_le_neg hr'.2) hr'.2 hx
    have h5 := hm1 0 ⟨by linarith, hr⟩ x hx' (Ne.symm hx0)
    rwa [Complex.ofReal_zero, hs0, hseat x hx'] at h5
  · have h5 := (hm2 z hz).2 hz0
    rwa [hs0] at h5

end IGBlueprint.Lib.N65_3Fin
