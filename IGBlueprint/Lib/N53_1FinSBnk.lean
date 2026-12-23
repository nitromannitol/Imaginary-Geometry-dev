import IGBlueprint.Lib.N53_1FinSFro
import IGBlueprint.Lib.N53_1FinSVis
import IGBlueprint.Lib.N53_1FinSClm

/-!
# Node 53.1, `SideStep`: the banks of the arms

**`Arr.bank`**: a half disk at a bank of a simple piece of the arm of the side `e`, off both arms, is in the past exactly if the bank has the sign of `e`. Before the arm
comes to its wall this is `InSide`, seen through the chart of the cell. On the wall the half disk is in the band exactly if the bank has the sign of `e` (`run_gap`,
`gap_run`), and in the band it has points of the past (`Loc.vis`).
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
open IGBlueprint.Lib.N46_2Fin (slit_spec pt_val)

variable {p : Seed} {d : Walls} {Λ : Set Lens} {B : Lens → Curve} {φ : Lens → ℝ → ℝ} {S : ℝ → ℂ} {l l' : Lens} {s₀ : ℝ} {A : Curve} {b : Side → ℝ → ℂ} {T : Side → ℝ}

/-- The way back to the half-plane is holomorphic. -/
theorem bk_diff (hL : LiftOK l) : DifferentiableOn ℂ (bk l) (points l.dom) := fun z hz => by
  have hHo : IsOpen H := QuantumZipper.isOpen_H
  have hi : InjOn l.liftMap H := hL.inj.mono fun w hw => H_cl hw
  have hw : bk l z ∈ H := (dom_iff hL (dom_cl hL hz)).2 hz
  have hbl : ∀ w ∈ H, bk l (l.liftMap w) = w := fun w hw => bk_lift hL (H_cl hw)
  have hlb : ∀ y ∈ points l.dom, l.liftMap (bk l y) = y := fun y hy => (bk_mem (dom_cl hL hy)).2
  have hc : ContinuousAt (bk l) z := by
    intro N hN
    obtain ⟨N', h1, h2, h3⟩ := _root_.mem_nhds_iff.1 hN
    have h4 : IsOpen (l.liftMap '' (N' ∩ H)) := QuantumZipper.CA.isOpen_image_of_injOn' (h2.inter hHo) (hL.diff.mono inter_subset_right) (hi.mono inter_subset_right)
    refine mem_map.2 (Filter.mem_of_superset (h4.mem_nhds ⟨bk l z, ⟨h3, hw⟩, hlb z hz⟩) ?_)
    rintro _ ⟨w, hw, rfl⟩
    show bk l (l.liftMap w) ∈ N
    rw [hbl w hw.2]; exact h1 hw.1
  refine DifferentiableAt.differentiableWithinAt ?_
  have h1 : HasDerivAt l.liftMap (deriv l.liftMap (bk l z)) (bk l z) := (hL.diff.differentiableAt (hHo.mem_nhds hw)).hasDerivAt
  refine inv_diff (F' := 1) hc h1 (QuantumZipper.CA.deriv_ne_zero_of_injOn hHo hL.diff hi hw) ?_
  refine (hasDerivAt_id z).congr_of_eventuallyEq ?_
  filter_upwards [l.dom.isOpen.mem_nhds hz] with y hy using hlb y hy

theorem near_of {F : ℂ → ℂ} {δ : ℝ} (hδ : 0 < δ) (hFc : ContinuousOn F (Hd δ)) {O : Set ℂ} (hO : IsOpen O) (h : F 0 ∈ O) : ∃ δ₁ > 0, δ₁ ≤ δ ∧ ∀ z ∈ Hd δ₁, F z ∈ O := by
  obtain ⟨r, hr0, h3⟩ := Metric.mem_nhdsWithin_iff.1 ((hFc 0 ⟨mem_ball_self hδ, by simp⟩) (hO.mem_nhds h))
  exact ⟨min r δ, lt_min hr0 hδ, min_le_right _ _, fun z hz => h3 ⟨ball_subset_ball (min_le_left _ _) hz.1, ball_subset_ball (min_le_right _ _) hz.1, hz.2⟩⟩

/-- A half disk on a bank with the clock `k` of its flat side. -/
structure Sm (F : ℂ → ℂ) (δ : ℝ) (β : ℝ → ℂ) (k : ℝ → ℝ) (y₀ : ℝ) (D : Set Sph) : Prop where
  pos : 0 < δ
  cont : ContinuousOn F (Hd δ)
  diff : DifferentiableOn ℂ F (halfDisk δ)
  inj : InjOn F (halfDisk δ)
  mem : ∀ z ∈ halfDisk δ, pt (F z) ∈ D
  real : ∀ x : ℝ, F x = β (k (y₀ + x))

theorem Sm.mono {F : ℂ → ℂ} {δ δ' : ℝ} {β : ℝ → ℂ} {k : ℝ → ℝ} {y₀ : ℝ} {D : Set Sph} (h : Sm F δ β k y₀ D) (h0 : 0 < δ') (hd : δ' ≤ δ) : Sm F δ' β k y₀ D :=
  ⟨h0, h.cont.mono (hdsub' hd), h.diff.mono (hdsub'' hd), h.inj.mono (hdsub'' hd), fun z hz => h.mem z (hdsub'' hd hz), h.real⟩

/-- A small half disk of the bank at each point of the flat side. -/
theorem exists_sm {c : Curve} {β : ℝ → ℂ} {t₁ t₂ : ℝ} (A : Arc c β t₁ t₂) {k : ℝ → ℝ} (hk : ∀ x : ℝ, k x ∈ Icc t₁ t₂ ∧ c.slitChart (pt x) = pt (β (k x))) {x r y₀ : ℝ}
    (hy : y₀ ∈ Ioo (x - r) (x + r)) : ∃ δ, Sm (sm c y₀) δ β k y₀ (bankDisk c x r) ∧ ∀ x' : ℝ, |x'| < δ → y₀ + x' ∈ Ioo (x - r) (x + r) := by
  obtain ⟨δ₁, hδ₁, c1, c2, c3, c4, -⟩ := sm_near A hk y₀
  have hr : 0 < r - |y₀ - x| := by
    have : |y₀ - x| < r := abs_lt.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩
    linarith
  set δ := min δ₁ (r - |y₀ - x|) with hδ
  have h1 : δ ≤ δ₁ := min_le_left _ _
  have h2 : δ ≤ r - |y₀ - x| := min_le_right _ _
  refine ⟨δ, ⟨lt_min hδ₁ hr, c1.mono (hdsub' h1), c2.mono (hdsub'' h1), c3.mono (hdsub'' h1), fun z hz => ?_, fun x' => ?_⟩, fun x' hx' => ?_⟩
  · refine ⟨z + ((y₀ - x : ℝ) : ℂ), ⟨?_, ?_⟩, ?_⟩
    · have : 0 < z.im := hz.1
      show 0 < (z + ((y₀ - x : ℝ) : ℂ)).im
      simpa using this
    · rw [mem_ball_zero_iff]
      have h3 := norm_add_le z ((y₀ - x : ℝ) : ℂ)
      have h4 := mem_ball_zero_iff.1 hz.2
      rw [Complex.norm_real, Real.norm_eq_abs] at h3
      linarith
    · show c.slitChart (pt (z + ((y₀ - x : ℝ) : ℂ) + x)) = _
      rw [show z + ((y₀ - x : ℝ) : ℂ) + (x : ℂ) = z + (y₀ : ℂ) by push_cast; ring]
      exact (pt_val (c4 z (hd_sub (hdsub'' h1 hz)))).symm
  · show value (c.slitChart (pt ((x' : ℂ) + y₀))) = _
    rw [show ((x' : ℂ) + y₀) = ((y₀ + x' : ℝ) : ℂ) by push_cast; ring, (hk _).2]; rfl
  · have h3 := abs_lt.1 (hx'.trans_le h2)
    have h4 := abs_le.1 (le_refl |y₀ - x|)
    constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]

/-- A clock which is injective on an interval has all values between two of its values. -/
theorem clock_ivt {g : ℝ → ℝ} {α β y y' : ℝ} (hg : ContinuousOn g (Ioo α β)) (hy : y ∈ Ioo α β) (hy' : y' ∈ Ioo α β) {t : ℝ} (ht : t ∈ Ioo (min (g y) (g y')) (max (g y) (g y'))) :
    ∃ y₀ ∈ Ioo α β, g y₀ = t := by
  have hs : uIcc y y' ⊆ Ioo α β := (convex_Ioo α β).ordConnected.uIcc_subset hy hy'
  obtain ⟨y₀, h1, h2⟩ := intermediate_value_uIcc (hg.mono hs) (Ioo_subset_Icc_self ht : t ∈ uIcc (g y) (g y'))
  exact ⟨y₀, hs h1, h2⟩

theorem Ori.injOn {s : Side} {κ : ℝ → ℝ} {I : Set ℝ} (h : Ori s κ I) : InjOn κ I := by
  cases s
  exacts [StrictAntiOn.injOn h, StrictMonoOn.injOn h]

/-- The clock on a small half disk, after an increasing change of time. -/
theorem Ori.comp {s : Side} {k σ : ℝ → ℝ} {I J : Set ℝ} (h : Ori s k I) (hσ : StrictMonoOn σ J) (hm : MapsTo k I J) {y₀ δ : ℝ} (hd : ∀ x' : ℝ, |x'| < δ → y₀ + x' ∈ I) :
    Ori s (fun x => σ (k (y₀ + x))) (Ioo (-δ) δ) := by
  cases s
  · intro x hx y hy hxy
    have hx := hd x (abs_lt.2 hx)
    have hy := hd y (abs_lt.2 hy)
    exact hσ (hm hy) (hm hx) (StrictAntiOn.lt_iff_gt h hy hx |>.2 (by linarith))
  · intro x hx y hy hxy
    have hx := hd x (abs_lt.2 hx)
    have hy := hd y (abs_lt.2 hy)
    exact hσ (hm hx) (hm hy) (StrictMonoOn.lt_iff_lt h hx hy |>.2 (by linarith))

end IGBlueprint.Lib.N53_1Fin
