import IGBlueprint.Lib.PrintedP8bZeroB

/-!
The interaction rule for `A = 0`: identification of the walk with a plane ray.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.PrintedIV.Zero

open IGBlueprint IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N29_12Fin
  IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N28_2Fin

variable {p : Seed} {hk : flowing p.q} {hG : PlaneGraph (sd p.q)}
  {F : WPField (sd p.q).r → PlaneRay} {φ : ℝ} {u : ℂ} {U : Window}

set_option maxHeartbeats 2000000 in
/-- The plane ray and the walk follow each other while the plane ray stays in the window where
the fields are matched. -/
theorem walk_fol (hq : 0 < p.q) (hA : p.A = 0) {h : Fld U} {g : PlaneField} {a : OffRay}
    (ha : a.continuation p u (φ * (sd p.q).σ) h) (hh : Gh hk hG F φ (Complex.exp u) h)
    (hg : Gd hk hG F φ (Complex.exp u) g) (hgr : Gr F φ (Complex.exp u) g)
    (h0g : ∀ s, ln F φ (Complex.exp u) g s ≠ 0) {W : Window} (hWU : W ≤ U)
    (hW0 : (0 : ℂ) ∉ points W) (hwW : Complex.exp u ∈ points W) (M : Match p W h g)
    {x : ℝ → ℂ} (hx : Continuous x) (hx0 : ∀ t ≤ 0, x t = u)
    (he : ∀ t, Complex.exp (x t) = ini (Complex.exp u) (ln F φ (Complex.exp u) g) 0 t)
    {B : ℝ} (hcW : ∀ r ∈ Icc 0 B, Complex.exp (x r) ∈ points W) :
    ∃ σ, σ 0 = 0 ∧
      Fol (fun r => Complex.exp (x r)) (fun r => Complex.exp (a.u r)) 0 B σ := by
  have ry : Reg hk hG F φ (Complex.exp u) h u a.u := reg_of_cont rfl hh ha
  obtain ⟨rx, bx, gx⟩ := plane_reg (hk := hk) (hG := hG) hq hg hgr h0g hx hx0 he
  obtain ⟨d, l, hd, hin, hl0, hl, hlog, -⟩ := exists_travel (U := W) hwW rfl
  obtain ⟨t', ht', hr'⟩ := front_read (p := sd p.q) (v := φ * (sd p.q).σ) rfl gx rx rfl bx
    (allowed_mono hd (le_top : W ≤ ⊤)) hin hl0 hl hlog
  obtain ⟨s', hs', hr⟩ := ha.2.1 d (allowed_mono hd hWU) hin l hl0 hl hlog
  rw [read_match hq hA M hW0 hWU d (collar_le hd) hl0 hl] at hr
  have harc : arc (fun r => Complex.exp (x r)) 0 t' = arc (fun r => Complex.exp (a.u r)) 0 s' :=
    hr'.trans hr.symm
  obtain ⟨ς, hς0, hς1, hς⟩ := fol_of_arcs (α := fun r => Complex.exp (x r))
    (β := fun r => Complex.exp (a.u r)) ht' hs' rx.pos_cont.continuousOn
    (fun q hq' => Fl.locArc (p := sd p.q) (rx.fl q hq'.1)) ry.pos_cont.continuousOn
    (fun q hq' => (ry.fl q hq'.1).locArc) harc
  rcases le_or_gt B t' with h1 | h1
  · exact ⟨ς, hς0, hς.mono' le_rfl h1⟩
  refine follow_all (p := p) (hk := hk) (hG := hG) (F := F) (φ := φ) (w := Complex.exp u)
    (h := h) (x := x) (y := a.u) (B := B) hx.continuousOn ry.cont
    (by rw [hx0 0 le_rfl, ry.zero 0 le_rfl]) (fun t ht => ?_) ry.fl (fun r hr1 => ?_) ht' h1.le
    hς0 hς
  · have htW : Complex.exp (x t) ∈ points W := hcW t (Ioo_subset_Icc_self ht)
    obtain ⟨L, hL, hxL, hlogL, hLW⟩ := exists_lab_at htW (rfl : Complex.exp (x t) = Complex.exp (x t))
    have hf : Fits p.q p h L g := by
      have hL0 : (0 : ℂ) ∉ points L.win := fun h0 => hW0 (hLW h0)
      have M' := M.mono hLW hWU hW0
      unfold Match at M'
      rw [← sd_r hq hA] at M'
      have hsub : L.win ≤ U := hLW.trans hWU
      have hl0' : L.sh.z = 0 := rfl
      have hlo : L.sh.over L.win := hL.over
      unfold Fits
      rw [sheet_field hA hl0' hlo]
      exact M'
    refine fl_first (p := p) (s := 0 + Real.log t) hg (lab_mono hL hWU) hf hxL
      hlogL ?_
    have ef : (fun r => Complex.exp (x r)) =
        ini (Complex.exp u) (ln F φ (Complex.exp u) g) 0 := funext he
    rw [ef]
    exact germ_ini ht.1
  · exact ry.nolim _ ⟨hWU (hcW r hr1), Complex.exp_ne_zero _⟩

/-- While the walk is in the window where the fields are matched, it follows the plane ray. -/
theorem follows (hq : 0 < p.q) (hA : p.A = 0) {h : Fld U} {g : PlaneField} {a : OffRay}
    (ha : a.continuation p u (φ * (sd p.q).σ) h) (hh : Gh hk hG F φ (Complex.exp u) h)
    (hg : Gd hk hG F φ (Complex.exp u) g) (hgr : Gr F φ (Complex.exp u) g)
    (h0g : ∀ s, ln F φ (Complex.exp u) g s ≠ 0) {W : Window} (hWU : W ≤ U)
    (hW0 : (0 : ℂ) ∉ points W) (hwW : Complex.exp u ∈ points W) (M : Match p W h g)
    {X : ℝ} (hX : 0 ≤ X) (haW : ∀ r ∈ Icc 0 X, Complex.exp (a.u r) ∈ points W) :
    ∃ τ : ℝ → ℝ, StrictMonoOn τ (Ioc 0 X) ∧ ∀ s ∈ Ioc 0 X,
      Germ (fun r => Complex.exp (a.u r)) (ln F φ (Complex.exp u) g) s (τ s) := by
  have ry : Reg hk hG F φ (Complex.exp u) h u a.u := reg_of_cont rfl hh ha
  have hR : Ridge (ln F φ (Complex.exp u) g) (Complex.exp u) := (hg.rd 0).ridge
  obtain ⟨x, hx, hx0, he⟩ := exists_lift hR h0g
  have rx : Continuous fun r => Complex.exp (x r) := Complex.continuous_exp.comp hx
  -- the first time the plane ray leaves a neighbourhood of the walk
  set K := (fun r => Complex.exp (a.u r)) '' Icc 0 X with hKdef
  have hK : IsCompact K := isCompact_Icc.image ry.pos_cont
  obtain ⟨δ, hδ, hcth⟩ := hK.exists_cthickening_subset_open W.isOpen
    (by rintro _ ⟨r, hr1, rfl⟩; exact haW r hr1)
  set c := fun r => Complex.exp (x r) with hcdef
  have hcc : Continuous c := rx
  set E := Ici (0 : ℝ) ∩ c ⁻¹' (Metric.thickening δ K)ᶜ with hEdef
  have hEc : IsClosed E :=
    isClosed_Ici.inter (Metric.isOpen_thickening.isClosed_compl.preimage hcc)
  have hEb : BddBelow E := ⟨0, fun r hr1 => hr1.1⟩
  have hEne : E.Nonempty := by
    have h1 : Tendsto c atTop (Bornology.cobounded ℂ) := by
      have h2 : Tendsto (fun r => ln F φ (Complex.exp u) g (0 + Real.log r)) atTop
          (Bornology.cobounded ℂ) := by
        simp only [zero_add]
        exact hR.top.comp Real.tendsto_log_atTop
      refine h2.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr1
      rw [hcdef]
      simp only [he, ini_pos hr1]
    have h3 : ∀ᶠ r in atTop, c r ∈ (Metric.thickening δ K)ᶜ :=
      h1.eventually (Bornology.isBounded_def.1 (hK.isBounded.thickening))
    obtain ⟨r, h4, h5⟩ := (h3.and (eventually_ge_atTop (0 : ℝ))).exists
    exact ⟨r, h5, h4⟩
  set T := sInf E with hTdef
  have hTE : T ∈ E := hEc.csInf_mem hEne hEb
  have hc0 : c 0 = Complex.exp (a.u 0) := by
    show Complex.exp (x 0) = _
    rw [hx0 0 le_rfl, ry.zero 0 le_rfl]
  have hc0K : c 0 ∈ K := hc0 ▸ ⟨0, ⟨le_rfl, hX⟩, rfl⟩
  have hT0 : 0 < T := by
    refine lt_of_le_of_ne hTE.1 fun h1 => hTE.2 ?_
    rw [← h1]
    exact Metric.self_subset_thickening hδ K hc0K
  have hTK : c T ∉ K := fun h1 => hTE.2 (Metric.self_subset_thickening hδ K h1)
  have hbefore : ∀ r ∈ Ico 0 T, c r ∈ Metric.thickening δ K := fun r hr1 => by
    by_contra h1
    exact absurd (csInf_le hEb ⟨hr1.1, h1⟩) (not_le.2 hr1.2)
  have hcW : ∀ r ∈ Icc 0 T, c r ∈ points W := fun r hr1 => by
    have h1 : c '' closure (Ico 0 T) ⊆ Metric.cthickening δ K := by
      refine (image_closure_subset_closure_image hcc).trans
        (closure_minimal ?_ Metric.isClosed_cthickening)
      rintro _ ⟨s, hs1, rfl⟩
      exact Metric.thickening_subset_cthickening δ K (hbefore s hs1)
    rw [closure_Ico hT0.ne] at h1
    exact hcth (h1 ⟨r, hr1, rfl⟩)
  have hfol : ∃ σ, σ 0 = 0 ∧ Fol c (fun r => Complex.exp (a.u r)) 0 T σ :=
    walk_fol hq hA ha hh hg hgr h0g hWU hW0 hwW M hx hx0 he hcW
  obtain ⟨σ, hσ0, hσ⟩ := hfol
  have hσT : X < σ T := by
    by_contra h1
    have h2 : σ 0 ≤ σ T := hσ.mono.monotoneOn ⟨le_rfl, hT0.le⟩ ⟨hT0.le, le_rfl⟩ hT0.le
    exact hTK ⟨σ T, ⟨hσ0 ▸ h2, not_lt.1 h1⟩, hσ.pos T ⟨hT0.le, le_rfl⟩⟩
  have hex : ∀ s ∈ Ioc 0 X, ∃ r ∈ Ioo 0 T, σ r = s := fun s hs => by
    have h1 : s ∈ Ioo (σ 0) (σ T) := ⟨by rw [hσ0]; exact hs.1, hs.2.trans_lt hσT⟩
    exact intermediate_value_Ioo hT0.le hσ.cont h1
  choose! r hr1 hr2 using hex
  have hrmono : StrictMonoOn r (Ioc 0 X) := fun s hs s2 hs2 hlt => by
    by_contra h1
    have := hσ.mono.monotoneOn (Ioo_subset_Icc_self (hr1 s2 hs2))
      (Ioo_subset_Icc_self (hr1 s hs)) (not_lt.1 h1)
    rw [hr2 s hs, hr2 s2 hs2] at this
    exact absurd this (not_le.2 hlt)
  refine ⟨fun s => Real.log (r s), fun s hs s2 hs2 hlt => ?_, fun s hs => ?_⟩
  · exact Real.log_lt_log (hr1 s hs).1 (hrmono hs hs2 hlt)
  · have g1 : Germ c (fun r => Complex.exp (a.u r)) (r s) s := by
      have := germ_of_fol hσ (hr1 s hs)
      rwa [hr2 s hs] at this
    have g2 : Germ c (ln F φ (Complex.exp u) g) (r s) (Real.log (r s)) := by
      have ef : c = ini (Complex.exp u) (ln F φ (Complex.exp u) g) 0 := funext he
      rw [ef]
      have := germ_ini (z := Complex.exp u) (x := ln F φ (Complex.exp u) g) (T := 0) (hr1 s hs).1
      rwa [zero_add] at this
    exact Germ.trans (Germ.symm g1) g2

end IGBlueprint.PrintedIV.Zero
