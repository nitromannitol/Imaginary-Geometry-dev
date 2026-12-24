import IGBlueprint.Lib.N69_2FinStaGrm
import IGBlueprint.Lib.N29_9FinDet

/-!
# Node 69.2, `StartStep`: a half disc in a lens, with its tip at the entry

`A` is a line of the logarithmic plane and `l` a lens between `A` and its next sheet. `E` maps a half disc into the domain of `l`, its real points to the two lines, and the
point `0` (in the compact plane) to a common point of the lines, after which `A` is still at the lens. **`lens_germ`**: then this point is the entry, and `E` is `l.liftMap ∘ P` for a map
`P` as in `germ_go`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N69_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 (ProperLine)
open IGBlueprint.Lib.N29_5Fin (Cell loop lineArc pk Below cell_of_incident closure_pt_image)
open IGBlueprint.Lib.N29_7Fin (LiftOK mem_clH)
open InteractingSLE.R16 (IsRealBoundaryConformal)
open InteractingSLE.WangWu (jordanIn)

variable {a c : Passage} {l : Lens}

/-- **A common point of the two lines at the lens, with later points of the line at the lens, is the entry.** -/
theorem entry_of (ha : ProperLine a.pos) (hc : c.pos = deck 1 ∘ a.pos) (hac : Below a.pos c.pos) (hl : l.incident a c) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) (he : lineArc a.pos s = lineArc c.pos t) (h1 : pt (lineArc a.pos s) ∈ closure l.room)
    (h2 : ∃ s' ∈ Icc (0 : ℝ) 1, s < s' ∧ pt (lineArc a.pos s') ∈ closure l.room) : l.entry = pt (lineArc a.pos s) := by
  have hC : ProperLine c.pos := hc ▸ N29_2.properLine_deck ha 1
  obtain ⟨s₀, s₁, t₀, t₁, h, hen, -, hroom⟩ := cell_of_incident ha hc hac hl
  have hcl : closure l.room = pt '' closure (jordanIn (loop a.pos c.pos s₀ s₁ t₀ t₁)) := by
    rw [hroom, closure_pt_image (InteractingSLE.WangWu.isBounded_jordanIn (h.jordan ha hC))]
  have key : ∀ {r : ℝ}, r ∈ Icc (0 : ℝ) 1 → pt (lineArc a.pos r) ∈ closure l.room → r ∈ Icc s₀ s₁ := fun {r} hr hp => by
    rw [hcl] at hp
    obtain ⟨w, hw, hwe⟩ := hp
    rw [OnePoint.coe_injective hwe] at hw
    exact h.mem_times ha ha hC (Below.refl _) hac h.s0I h.s1I h.slt rfl rfl hr hw
  obtain ⟨s', hs', hlt, h3⟩ := h2
  have k1 := key hs h1
  have k2 := key hs' h3
  rcases k1.1.eq_or_lt with h4 | h4
  · rw [hen, h4]
  · exact absurd he (h.free s ⟨h4, hlt.trans_le k2.2⟩ t ht)

/-- **The half disc in the chart of the lens.** -/
theorem lens_germ (hv : l.valid) (hL : LiftOK l) {E : ℂ → ℂ} {p : ℂ} {δ : ℝ} (hδ : 0 < δ) (hc : ContinuousOn E ({z | 0 ≤ z.im ∧ ‖z‖ < δ} \ {0}))
    (hd : DifferentiableOn ℂ E (halfDisk δ)) (hi : InjOn E (halfDisk δ)) (hm : MapsTo E (halfDisk δ) (points l.dom))
    (hr : ∀ x : ℝ, x ≠ 0 → |x| < δ → E x ∉ points l.dom ∧ pk (E x) ≠ p) (h0 : Tendsto (pk ∘ E) (𝓝[{z | 0 ≤ z.im ∧ ‖z‖ < δ} \ {0}] 0) (𝓝 p))
    (hp : l.entry = pt p) : ∃ P : ℂ → ℂ, ∃ r, 0 < r ∧ r ≤ δ ∧ IsRealBoundaryConformal P 0 r ∧ P 0 = 0 ∧
      ∀ z : ℂ, 0 ≤ z.im → ‖z‖ < r → z ≠ 0 → P z ∈ closure H \ {0} ∧ l.liftMap (P z) = E z := by
  classical
  set S : Set ℂ := {z | 0 ≤ z.im ∧ ‖z‖ < δ} with hS
  have hSH : ∀ z ∈ S, z.im ≠ 0 → z ∈ halfDisk δ := fun z hz h => ⟨lt_of_le_of_ne hz.1 (Ne.symm h), mem_ball_zero_iff.2 hz.2⟩
  have hSR : ∀ z ∈ S, z.im = 0 → ((z.re : ℝ) : ℂ) = z ∧ |z.re| < δ := fun z hz h =>
    ⟨Complex.ext rfl (by simp [h]), (Complex.abs_re_le_norm z).trans_lt hz.2⟩
  set M : ℂ → ℂ := fun z => if z = 0 then p else pk (E z) with hM
  have M0 : M 0 = p := ite_eq_left rfl
  have M1 : ∀ {z}, z ≠ 0 → M z = pk (E z) := fun h => ite_eq_right h
  have h0S : (0 : ℂ) ∈ S := ⟨by simp, by simpa using hδ⟩
  have hMc : ContinuousOn M S := fun z hz => by
    by_cases h : z = 0
    · subst h
      rw [← insert_sdiff_self_of_mem h0S, continuousWithinAt_insert_self]
      show Tendsto M _ (𝓝 (M 0))
      rw [M0]
      exact h0.congr' (by filter_upwards [self_mem_nhdsWithin] with v hv using (M1 hv.2).symm)
    · have h1 : ContinuousWithinAt (pk ∘ E) (S \ {0}) z := (N29_5Fin.continuous_pk.continuousAt).comp_continuousWithinAt (hc z ⟨hz, h⟩)
      have h2 : ContinuousWithinAt M (S \ {0}) z := h1.congr (fun v hv => M1 hv.2) (M1 h)
      exact h2.mono_of_mem_nhdsWithin (by
        rw [sdiff_eq]; exact inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (isOpen_compl_singleton.mem_nhds h)))
  have hSD : S ⊆ closure (halfDisk δ) := fun z hz => by
    have h1 : closure (halfDisk δ) = closure (interior {z : ℂ | 0 ≤ z.im} ∩ ball 0 δ) := by
      rw [Complex.interior_setOfPred_le_im]; rfl
    have h2 : ball (0 : ℂ) δ ∩ closure H ⊆ closure (ball 0 δ ∩ H) := isOpen_ball.inter_closure
    have h3 := h2 ⟨mem_ball_zero_iff.2 hz.2, mem_clH.2 hz.1⟩
    rwa [inter_comm] at h3
  have hMr : ∀ z ∈ S, pt (M z) ∈ closure l.room := fun z hz => by
    have h1 : ContinuousWithinAt (fun v => pt (M v)) (halfDisk δ) z := (OnePoint.continuous_coe.continuousAt).comp_continuousWithinAt
      ((hMc z hz).mono fun v hv => ⟨le_of_lt hv.1, mem_ball_zero_iff.1 hv.2⟩)
    refine closure_mono ?_ (h1.mem_closure_image (hSD hz))
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨E v, hm hv, by
      show pt (pk (E v)) = pt (M v)
      rw [M1 fun h => by rw [h] at hv; exact lt_irrefl (0 : ℝ) hv.1]⟩
  have hb := hv.2.2.2.1
  set J : Sph → Sph := Function.invFunOn l.chart (closure half) with hJ
  have hJc : ContinuousOn J (closure l.room) := by
    have := LiftedFuture.continuousOn_invFunOn (K := closure half) isClosed_closure.isCompact hv.2.2.1 hb.injOn
    rwa [hb.image_eq] at this
  have hJm : ∀ y ∈ closure l.room, J y ∈ closure half ∧ l.chart (J y) = y := fun y hy => by
    have h1 : y ∈ l.chart '' closure half := by rwa [hb.image_eq]
    exact ⟨Function.invFunOn_mem h1, Function.invFunOn_eq h1⟩
  have hJi : ∀ x ∈ closure half, J (l.chart x) = x := fun x hx => hb.injOn.leftInvOn_invFunOn hx
  have h00 : pt 0 ∈ closure half := N4_5.pt_mem_closure_half (by simp)
  have hT : ContinuousOn (fun z => J (pt (M z))) S := hJc.comp (OnePoint.continuous_coe.comp_continuousOn hMc) hMr
  have hT0 : J (pt (M 0)) = pt 0 := by rw [M0, ← hp]; exact hJi _ h00
  have hfin : ∀ᶠ z in 𝓝[S] (0 : ℂ), J (pt (M z)) ≠ pole := by
    have h1 := hT 0 h0S
    exact h1.eventually_ne (by show J (pt (M 0)) ≠ pole; rw [hT0]; exact OnePoint.coe_ne_infty _)
  obtain ⟨r₀, hr₀, hf⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hfin)
  set r := min r₀ δ with hrd
  have hr0 : 0 < r := lt_min hr₀ hδ
  have hrS : ∀ z : ℂ, 0 ≤ z.im → ‖z‖ < r → z ∈ S ∧ J (pt (M z)) ≠ pole := fun z hz h =>
    have h1 : z ∈ S := ⟨hz, h.trans_le (min_le_right _ _)⟩
    ⟨h1, hf (by rw [dist_zero_right]; exact h.trans_le (min_le_left _ _)) h1⟩
  set P : ℂ → ℂ := fun z => value (J (pt (M z))) with hP
  have hPe : ∀ z : ℂ, 0 ≤ z.im → ‖z‖ < r → J (pt (M z)) = pt (P z) := fun z hz h => (N59_2Fin.pt_value (hrS z hz h).2).symm
  have hP0 : P 0 = 0 := by rw [hP]; beta_reduce; rw [hT0]; rfl
  have hPm : ∀ z : ℂ, 0 ≤ z.im → ‖z‖ < r → z ≠ 0 → P z ∈ closure H \ {0} ∧ l.liftMap (P z) = E z := fun z hz h hz0 => by
    obtain ⟨h1, h2⟩ := hJm _ (hMr z (hrS z hz h).1)
    rw [hPe z hz h] at h1 h2
    have h3 : P z ∈ closure H := mem_clH.2 (N47_2Fin.mem_chalf.1 h1)
    have h4 : P z ≠ 0 := fun e => by
      rw [e, M1 hz0] at h2
      have h5 : pk (E z) = p := OnePoint.coe_injective (h2.symm.trans hp)
      by_cases h6 : z.im = 0
      · obtain ⟨g1, g2⟩ := hSR z (hrS z hz h).1 h6
        exact (hr z.re (fun h7 => hz0 (by rw [← g1, h7]; simp)) g2).2 (by rw [g1]; exact h5)
      · obtain ⟨w, hw, hwe⟩ := hL.surj (hm (hSH z (hrS z hz h).1 h6))
        have hw' : w ∈ closure H \ {0} := ⟨subset_closure hw, fun h => by rw [mem_singleton_iff.1 h] at hw; exact lt_irrefl (0 : ℝ) hw⟩
        have h7 := hL.chart w hw'
        rw [hwe, ← h2] at h7
        exact hw'.2 (OnePoint.coe_injective (hb.injOn (N4_5.pt_mem_closure_half (mem_clH.1 hw'.1)) h00 h7))
    refine ⟨⟨h3, h4⟩, ?_⟩
    have h5 := hL.chart (P z) ⟨h3, h4⟩
    rw [h2, M1 hz0] at h5
    exact (N29_5Fin.pk_injective (OnePoint.coe_injective h5)).symm
  have hPH : ∀ z ∈ halfDisk r, P z ∈ H := fun z hz => by
    have hzr := mem_ball_zero_iff.1 hz.2
    have hz0 : z ≠ 0 := fun h => by rw [h] at hz; exact lt_irrefl (0 : ℝ) hz.1
    obtain ⟨h1, h2⟩ := hPm z (le_of_lt hz.1) hzr hz0
    obtain ⟨w, hw, hwe⟩ := hL.surj (hm ⟨hz.1, mem_ball_zero_iff.2 (hzr.trans_le (min_le_right _ _))⟩)
    have hw' : w ∈ closure H \ {0} := ⟨subset_closure hw, fun h => by rw [mem_singleton_iff.1 h] at hw; exact lt_irrefl (0 : ℝ) hw⟩
    rw [hL.inj h1 hw' (h2.trans hwe.symm)]; exact hw
  have hPc : ContinuousOn P {z | 0 ≤ z.im ∧ ‖z‖ < r} := fun z hz => by
    have h1 := (hT z (hrS z hz.1 hz.2).1).mono (fun v (hv : 0 ≤ v.im ∧ ‖v‖ < r) => (hrS v hv.1 hv.2).1)
    exact ContinuousAt.comp_continuousWithinAt (g := value) (f := fun z => J (pt (M z))) (N59_2Fin.continuousAt_value' (hrS z hz.1 hz.2).2) h1
  have hsub : halfDisk r ⊆ halfDisk δ := inter_subset_inter_right _ (ball_subset_ball (min_le_right _ _))
  have hball : ∀ {z : ℂ}, z ∈ ball ((0 : ℝ) : ℂ) r → ‖z‖ < r := fun {z} hz => by rwa [Complex.ofReal_zero, mem_ball_zero_iff] at hz
  have hPi : InjOn P (halfDisk r) := fun z hz w hw e => by
    have h0' : ∀ v ∈ halfDisk r, v ≠ 0 := fun v hv h => by rw [h] at hv; exact lt_irrefl (0 : ℝ) hv.1
    have h1 := (hPm z (le_of_lt hz.1) (mem_ball_zero_iff.1 hz.2) (h0' z hz)).2
    have h2 := (hPm w (le_of_lt hw.1) (mem_ball_zero_iff.1 hw.2) (h0' w hw)).2
    exact hi (hsub hz) (hsub hw) (by rw [← h1, ← h2, e])
  have hho : IsOpen H := isOpen_lt continuous_const Complex.continuous_im
  have hHc : ∀ z ∈ H, z ∈ closure H \ {0} := fun z hz => ⟨subset_closure hz, fun h => by rw [mem_singleton_iff.1 h] at hz; exact lt_irrefl (0 : ℝ) hz⟩
  have hcb : SupercriticalConformalCovariance.IsConformalBijection l.liftMap H (points l.dom) :=
    ⟨hL.diff, hL.maps, hL.inj.mono hHc, hL.surj⟩
  have hinv := (InteractingSLE.isConformalBijection_invFunOn N1_1.isOpen_H hcb).1
  have hPd : DifferentiableOn ℂ P (halfDisk r) := by
    refine (hinv.comp (hd.mono hsub) (hm.mono_left hsub)).congr fun z hz => ?_
    have hz0 : z ≠ 0 := fun h => by rw [h] at hz; exact lt_irrefl (0 : ℝ) hz.1
    show P z = Function.invFunOn l.liftMap H (E z)
    rw [← (hPm z (le_of_lt hz.1) (mem_ball_zero_iff.1 hz.2) hz0).2]
    exact (hcb.2.2.1.leftInvOn_invFunOn (hPH z hz)).symm
  have hcast : H ∩ ball ((0 : ℝ) : ℂ) r = halfDisk r := by rw [Complex.ofReal_zero]; rfl
  have hBC : IsRealBoundaryConformal P 0 r := by
    unfold IsRealBoundaryConformal
    rw [show QuantumZipper.H = H from rfl, hcast]
    refine ⟨hPd, hPc.mono fun z hz => ⟨hz.1, hball hz.2⟩, fun z hz h => ?_, hPH, hPi⟩
    by_cases hz0 : z = 0
    · rw [hz0, hP0]; rfl
    obtain ⟨h1, h2⟩ := hPm z h.ge (hball hz) hz0
    by_contra hn
    obtain ⟨g1, g2⟩ := hSR z ⟨h.ge, (hball hz).trans_le (min_le_right _ _)⟩ h
    refine (hr z.re (fun h7 => hz0 (by rw [← g1, h7]; simp)) g2).1 ?_
    rw [g1, ← h2]
    exact hL.maps (lt_of_le_of_ne (mem_clH.1 h1.1) (Ne.symm hn))
  exact ⟨P, r, hr0, min_le_right _ _, hBC, hP0, hPm⟩

end IGBlueprint.Lib.N69_2Fin
