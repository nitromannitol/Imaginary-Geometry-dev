import IGBlueprint.Lib.N50_2FinTld

/-!
# Node 50.2: the late band lies over the upper disk

`late_in`: a lens which is visited after the lens of the lower disk projects into the window of the upper disk. `late_over`: the late walls and
the late lenses lie over the closed upper disk, so the map `lamMap` is a chart of the late band.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N50_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_5Fin (lt pk Icc_cases)
open IGBlueprint.Lib.N49_1Fin (RT)
open IGBlueprint.Lib.N36_2Fin (rm)
open IGBlueprint.Lib.N48_4Fin (stp stp_mid stp_one)

local notation "I" => unitInterval

variable {d : Host} {i : Inward} {x : PlaneRay} {n : ℤ} {T : Set Lens} {θ : Lens → I → ℝ} {Q : Lens → ℝ → ℝ} {φ : Lens → ℝ → ℝ} {l : Lens}

/-- After the level of `z` the strip path is over the closed upper disk. -/
theorem path_over (hc : d.clean) (S : Site d) (R : Rz d i x) (Rr : Rgd d.q (RT d.K d.q d.g)) {y : ℝ} (hy : i.A (d.c.through d.z) ≤ y) :
    Complex.exp (Sx x n y) ∈ Mh d '' closedBall 0 1 := by
  have h := tail_exp (n := n) hc S R Rr ⟨_, sub_nonneg.2 hy⟩
  have e3 : i.A (d.c.through d.z) + ((⟨y - i.A (d.c.through d.z), sub_nonneg.2 hy⟩ : ℝ≥0) : ℝ) = y := by
    show i.A (d.c.through d.z) + (y - i.A (d.c.through d.z)) = _; ring
  have h := (congrArg (fun y => Complex.exp (Sx x n y)) e3).symm.trans h
  refine ⟨_, ?_, h.symm⟩
  rw [mem_closedBall_zero_iff, Complex.norm_exp]
  exact Real.exp_le_one_iff.2 (by have := N57_2Fin.lc_im Rr.gen ⟨_, sub_nonneg.2 hy⟩; simpa using this)

/-- **A late lens is over the upper disk.** -/
theorem late_in (hc : d.clean) (S : Site d) (R : Rz d i x) (Rr : Rgd d.q (RT d.K d.q d.g)) (L : Lns d T θ Q) {Q₀ : ℝ → ℝ} {θ₀ : I → ℝ} {s : I}
    (Cg : Cfg d Q₀ θ₀ s) (H : N48_4Fin.Run (wA d) (wP d) T (chdL d) φ (Sx x n)) (h0 : ∀ l ∈ T, φ l 0 = i.A (θ l 0))
    (hl : l ∈ T) (hs : i.A (d.c.through d.z) < φ l 0) {w : ℂ} (hw : w ∈ points l.dom) : Complex.exp w ∈ Mh d '' ball 0 1 := by
  obtain ⟨E, E', D, U⟩ := R.rlu
  have Bk := L.lnu.blk l hl
  have hv := (L.lnu.inc l hl).1
  have hcl := (L.lnu.cpt l hl)
  have eT := trc_through d.c d.u
  -- the past of `z` is before the lens
  have ht : d.c.through d.z ≤ θ l 0 := by
    by_contra hn
    push Not at hn
    have h1 := U.lev.mono (mem_Iio.2 (Bk.lt 0)) (mem_Iio.2 (by rw [eT]; exact hc.1)) hn.le
    rw [← h0 l hl] at h1
    exact absurd hs (not_lt.2 h1)
  have hoff : ∀ v ∈ points l.dom, Complex.exp v + d.u ∈ (d.c.η '' Iic (d.c.through d.z))ᶜ := fun v hv ⟨t, ht', e⟩ =>
    Bk.past_off ⟨v, hv, rfl⟩ ⟨t, (mem_Iic.1 ht').trans ht, by show d.c.η t - d.u = _; rw [e, add_sub_cancel_right]⟩
  -- a point of the path in the lens
  obtain ⟨v, hv1, hv2⟩ := (L.lnu.chd l hl).hit
  have hvI := Ioo_subset_Icc_self hv1
  have e1 := H.path l hl v hvI
  have hm := exch_half hv2
  obtain ⟨p, hp, ep⟩ : l.chart (exchange ((chdL d l).run v)) ∈ l.room := hv.2.1 hm
  have hp1 : Sx x n (φ l v) = p := by
    rw [e1]; unfold N48_4Fin.lp; rw [← ep, N29_5Fin.packed_eq, N29_5Fin.unpack_pk]
  have hlt : φ l 0 < φ l v := H.mono l hl ⟨le_rfl, zero_le_one⟩ hvI hv1.1
  obtain ⟨m, hm1, hm2⟩ := path_over (n := n) hc S R Rr (hs.le.trans hlt.le)
  rw [hp1] at hm2
  obtain ⟨m', hm', hm3⟩ : ∃ m' ∈ ball (0:ℂ) 1, Mh d m' ∈ Complex.exp '' points l.dom := by
    have hO : IsOpen (Complex.exp '' points l.dom) := Bk.opn
    have h1 : m ∈ closure (ball (0:ℂ) 1) := by rw [closure_ball _ one_ne_zero]; exact hm1
    have h2 := (Mh_cont hc S m hm1).mono ball_subset_closedBall
    have := mem_closure_iff_nhdsWithin_neBot.1 h1
    have h5 : ∀ᶠ m' in 𝓝[ball (0:ℂ) 1] m, Mh d m' ∈ Complex.exp '' points l.dom := h2.eventually (hO.mem_nhds (by rw [hm2]; exact ⟨p, hp, rfl⟩))
    obtain ⟨m', h3, h4⟩ := (h5.and self_mem_nhdsWithin).exists
    exact ⟨m', h4, h3⟩
  obtain ⟨w₁, hw₁, ew⟩ := hm3
  have h1 : Complex.exp w₁ + d.u ∈ rm d.c d.u (d.c.through d.z) := by
    rw [← Cg.win]
    have : Mh d m' ∈ {w | w + d.u ∈ points (d.C.window d.z)} := Mh_img hc S ▸ mem_image_of_mem _ hm'
    rw [ew]; exact this
  have hpre : IsPreconnected ((fun v => Complex.exp v + d.u) '' points l.dom) := by
    obtain ⟨z, -, e⟩ := (L.lnu.inc l hl).2.1
    rw [e]
    exact isPreconnected_connectedComponentIn.image _ (Complex.continuous_exp.add continuous_const).continuousOn
  have h2 : Complex.exp w + d.u ∈ rm d.c d.u (d.c.through d.z) := by
    have h3 := hpre.subset_connectedComponentIn ⟨w₁, hw₁, rfl⟩ (F := (d.c.η '' Iic (d.c.through d.z))ᶜ) (by rintro _ ⟨v, hv, rfl⟩; exact hoff v hv)
    show _ ∈ connectedComponentIn _ _
    rw [connectedComponentIn_eq h1]
    exact h3 ⟨w, hw, rfl⟩
  rw [Mh_img hc S]
  show Complex.exp w + d.u ∈ points (d.C.window d.z)
  rw [Cg.win]; exact h2

variable {Z : Side → Set ℝ} {u w : Side → Lens → ℝ} {P : Side → ℝ → ℝ}

/-- **The late band is over the closed upper disk.** -/
theorem late_over (hc : d.clean) (S : Site d) (R : Rz d i x) (Rr : Rgd d.q (RT d.K d.q d.g)) (H : Wls (wA d) (wP d) T (chdL d) φ (Sx x n) Z u w P)
    (hV : d.V ∈ T) (hs : i.A (d.c.through d.z) < φ d.V 1) (hin : ∀ l ∈ lateT T φ d.V, ∀ w ∈ points l.dom, Complex.exp w ∈ Mh d '' ball 0 1) :
    OverD (Mh d) (H.lateK d.V) := by
  rintro p (hp | hp)
  · obtain ⟨s, y, hy, rfl⟩ := mem_iUnion.1 hp
    obtain ⟨r, hr, e⟩ := H.cov_late hV hy
    rcases hr.2.lt_or_eq with h1 | rfl
    · right
      have h2 : r ∈ Ioo (0:ℝ) 1 := ⟨(N48_4Fin.sig_mem _).1.trans_le hr.1, h1⟩
      refine ⟨Sx x n (lt r), ?_, path_over hc S R Rr (hs.le.trans (Real.sigmoid_le_iff.1 ?_))⟩
      · show pt _ = _; rw [← e, stp_mid _ h2]
      · rw [N48_4Fin.sig_lt h2]; exact hr.1
    · left; show pt _ = _; rw [← e, stp_one]
  · obtain ⟨l, hl, v, hv, rfl⟩ := mem_iUnion₂.1 hp
    exact .inr ⟨v, N29_5Fin.packed_eq v, image_mono ball_subset_closedBall (hin l hl v hv)⟩

end IGBlueprint.Lib.N50_2Fin
