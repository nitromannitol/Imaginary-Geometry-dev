import IGBlueprint.Lib.N72_8FinRayDefs
import IGBlueprint.Lib.N72_8FinLstGeo
import IGBlueprint.Lib.N72_8FinLstWal
import IGBlueprint.Lib.N3_2Orders
import IGBlueprint.Lib.N5_2FinT

/-!
# Node 72.8, `LandStage`: the held stage runs through a landing

`cell_of`: the cell of a landing before the seam. `stage_on`: for one pair with its probes, near each landing before the seam there are a rational point `q` and a sample whose field near
zero is the field of the pair at `q`; each stage of the good set with this field runs through the landing.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_8Fin.Lst

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit Good shape banks T)
open IGBlueprint.Lib.N72_5Fin (WalkTests)
open IGBlueprint.Lib.N72_7Fin (seam Cur)
open IGBlueprint.Lib.N72_4Fin (rad fut gap TestFamily)
open IGBlueprint.Lib.N62_8Fin (Sample Rigid)
open Goi (plane)

variable {p : ConeProfile} {S : WalkTests} {x : DiskPair} {d : IGBlueprint.ConeCollision}

/-- The weight and the word of a wall and a cell. -/
def wgt (p : ConeProfile) (s : Side) (j : ℕ) : ℝ := gap p s j / lam (dual p.K) - 2
def wrd (p : ConeProfile) (s : Side) (j : ℕ) : Word := Word.adjacent (wgt p s j) (-2 - wgt p s j)

/-- **The cell of a landing.** -/
theorem cell_of (hp : Fit p) (hd : d.record p x) {s : Side} {τ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1) {y : ℝ} (hy : (d.walls s).run τ = realPt y)
    (hne : ¬(p.c = crit p.K ∧ s = .left ∧ y ∈ Icc 0 (1 + d.foot))) : ∃ j : ℕ, 1 ≤ j ∧ 0 < gap p s j ∧ τ ∈ d.trueVisits s j ∧ d.reading s τ = y ∧ y ∈ Ioo ((j : ℝ) - 1) (j + d.foot) := by
  have hr : d.reading s τ = y := by
    show (value ((d.walls s).run τ)).re = y
    rw [hy]; exact Complex.ofReal_re y
  have h1 := hd.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2 s τ hτ ⟨y, hy.symm⟩
  rw [N72_3Fin.crit_iff hp] at hne
  rcases h1 with ⟨j, hj, h2⟩ | ⟨h2, h3, h4⟩
  · obtain ⟨y', hy', e⟩ := h2.2
    rw [hy] at e
    obtain rfl := N43_3Fin.realPt_injective e
    refine ⟨j, hj, N72_4Fin.gap_pos hp hj fun h h' hj1 => hne ⟨h, h', ?_⟩, h2, hr, hy'⟩
    subst hj1
    norm_num at hy'
    exact ⟨hy'.1.le, hy'.2.le⟩
  · rw [hr] at h4; exact absurd ⟨h2, h3, h4⟩ hne

/-- **The stage at a landing.** -/
theorem stage_on (hg : Good p x.1) (hp : Fit p) (hs : shape p x (banks p x)) (hd : Cur p S x d) {Q : Set Sample} (hQ : Rigid (dual p.K) Q) {c' : ℝ} (hc' : 1 < c')
    {𝒯 : Side → ℕ → TestFamily} {B : (s : Side) → (j : ℕ) → (q : ℚ) → Set (Fld (hCap (rad q)))} (hT : Tok Q p c' 𝒯 B)
    (hP : Prs p 𝒯 (x.1.W (T p x.1)) (fut p x).2 d) (s : Side) {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) (e : (banks p x s).run c = seam d s) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) c) {y : ℝ}
    (hy : (banks p x s).run t = d.embed (realPt y)) (hh : (banks p x s).run t ∈ half) (hne : ¬(p.c = crit p.K ∧ s = .left ∧ y ∈ Icc 0 (1 + d.foot))) :
    ∃ (j : ℕ) (q : ℚ) (C : Curve) (G : HField), 0 < rad q ∧ (wrd p s j).ready ∧ (wrd p s j, (C, G)) ∈ 𝒯 s j ∧
      restrictField (hCap (rad q)) G = coordField (hCap (rad q)) (fun y => y + ((q : ℝ) : ℂ)) (fun _ => 0) (chi (dual p.K)) (pfl p (x.1.W (T p x.1)) (fut p x).2 s q) ∧
      ∀ (Y : HeldStage), Y.w = wrd p s j → (wrd p s j, (Y.X.path, Y.h)) ∈ Q → restrictField (hCap (rad q)) Y.h = restrictField (hCap (rad q)) G → StageAt p x d s (banks p x s) t Y := by
  obtain ⟨φ, φc, φm, φmap, φrun⟩ := bank_clock hg hp hs hd hc e
  have tI : t ∈ Icc (0 : ℝ) c := Ioo_subset_Icc_self ht
  have hτ := φmap ht
  have eτ : (d.walls s).run (φ t) = realPt y := N72_6Fin.emb_inj hg hd.rcd ((hd.root.walls s).2.2.1.trans hd.root.sub ⟨φ t, Ioo_subset_Icc_self hτ, rfl⟩) (N72_3Fin.real_cl y)
    ((φrun t tI).trans hy)
  obtain ⟨j, hj, hgap, hvis, hrd, hyj⟩ := cell_of hp hd.rcd hτ eτ hne
  have hF := N72_4Fin.fut_of_record hd.rcd hd.root (u := fut p x) rfl rfl rfl
  obtain ⟨hn, ρ, hρ, hq⟩ := probe_at hc' hT hF hj hgap (hP s j · hj hgap) hvis
  rw [hrd] at hq
  obtain ⟨c₀, hc₀, hc₀0, hwin⟩ := N72_4Fin.Prb.window hF hj hgap hvis
  obtain ⟨V, hV, hVi, ρ₀, hρ₀, hVm⟩ := emb_ball hd.rcd (y := y) (by rw [← hy]; exact hh)
  have hf := hd.root.foot
  set δ := min (min (ρ / 2) ρ₀) (min (y - (j - 1)) (j - y)) with hδd
  have hδ : 0 < δ := lt_min (lt_min (half_pos hρ) hρ₀) (lt_min (by linarith [hyj.1]) (by linarith [hyj.2, hf.2]))
  obtain ⟨q, hqm, hqr, C, G, Z, v, b, c₁, c₂, θ, hJ, hrdy, hmem⟩ := hq δ hδ
  have d1 : δ ≤ ρ / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have d2 : δ ≤ ρ₀ := (min_le_left _ _).trans (min_le_right _ _)
  have d3 : δ ≤ y - (j - 1) := (min_le_right _ _).trans (min_le_left _ _)
  have d4 : δ ≤ j - y := (min_le_right _ _).trans (min_le_right _ _)
  have hRq : 0 < rad q := hρ.trans_le hqr
  refine ⟨j, q, C, G, hRq, hrdy, hmem, hJ.field, fun Y hYw hYQ hYG => ?_⟩
  obtain ⟨ω, hω⟩ := follow hQ hc' hRq hJ (hT s j _ hrdy hmem).2.1 hYQ hYG
  set a : ℝ := y - q with ha
  set r₀ : ℝ := (q - y) / 2 with hr₀
  have hr0 : 0 < r₀ := by rw [hr₀]; linarith [hqm.1]
  have hra : r₀ = -a / 2 := by rw [hr₀, ha]; ring
  have haδ : -a < δ := by rw [ha]; linarith [hqm.2]
  set R := recv x (T p x.1) d q a r₀ with hR
  have eay : a + (q : ℝ) = y := by rw [ha]; ring
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := recv_facts (z := q) (a := a) (r := r₀) (ρ := ρ₀) hg hp hd.rcd s (by rw [abs_of_neg (by linarith)]; linarith) hV hVi (by linarith)
    (fun w h1 h2 => hVm w h1 (by rwa [eay] at h2)) (hYG.trans hJ.field)
  -- the clock
  have hvb : φ t ∈ Ioo v b := ⟨hJ.vt, hJ.tb⟩
  have φct : ContinuousAt φ t := (φc t tI).continuousAt (Icc_mem_nhds ht.1 ht.2)
  have ωct : ContinuousAt (fun u => ω (φ u)) t :=
    ContinuousAt.comp (f := φ) (g := ω) ((hω.cont _ (Ioo_subset_Icc_self hvb)).continuousAt (Icc_mem_nhds hvb.1 hvb.2)) φct
  have Xat : Y.X.path.run (ω (φ t)) = realPt a := N5_2L.translate_injective ((q : ℝ) : ℂ) (by
    rw [hω.run _ (Ioo_subset_Icc_self hvb), eτ, N5_2Fin.translate_realPt, eay])
  have Xct : ContinuousAt (fun u => Y.X.path.run (ω (φ u))) t := ((N17_2Window.continuous_run _).continuousAt).comp ωct
  have ab : a ∈ R.base := ⟨by show a - r₀ < a; linarith, by show a < a + r₀; linarith⟩
  have ho : IsOpen (pt '' ball (a : ℂ) r₀) := OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball
  have ev : ∀ᶠ u in 𝓝 t, (u ∈ Ioo 0 c ∧ φ u ∈ Ioo (max v c₀) b) ∧ (Y.X.path.run (ω (φ u)) ∈ closure half → Y.X.path.run (ω (φ u)) ∈ R.rim) ∧ Y.X.path.run (ω (φ u)) ∈ pt '' ball (a : ℂ) r₀ := by
    have g1 : ∀ᶠ q' in 𝓝 (Y.X.path.run (ω (φ t))), (q' ∈ closure half → q' ∈ R.rim) ∧ q' ∈ pt '' ball (a : ℂ) r₀ := by
      rw [Xat]; exact (N62_8Fin.rim_nhds (d := R) hr0 ab).and (ho.mem_nhds ⟨a, mem_ball_self hr0, rfl⟩)
    exact ((eventually_mem_set.2 (Ioo_mem_nhds ht.1 ht.2)).and (φct.eventually (Ioo_mem_nhds (max_lt hvb.1 hc₀) hvb.2))).and (Xct.eventually g1)
  obtain ⟨η, hη, hev⟩ := Metric.eventually_nhds_iff_ball.1 ev
  have hI : ∀ u ∈ Icc (t - η / 2) (t + η / 2), u ∈ ball t η := fun u hu => by
    rw [mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  set l := t - η / 2 with hl
  set r := t + η / 2 with hr
  have hlt : l < t := by rw [hl]; linarith
  have htr : t < r := by rw [hr]; linarith
  have k1 : ∀ u ∈ Icc l r, u ∈ Ioo 0 c := fun u hu => (hev u (hI u hu)).1.1
  have k1' : ∀ u ∈ Icc l r, u ∈ Icc 0 c := fun u hu => Ioo_subset_Icc_self (k1 u hu)
  have k2 : ∀ u ∈ Icc l r, φ u ∈ Icc v b := fun u hu => ⟨(le_max_left _ _).trans (hev u (hI u hu)).1.2.1.le, (hev u (hI u hu)).1.2.2.le⟩
  have k3 : ∀ u ∈ Icc l r, translate ((q : ℝ) : ℂ) (Y.X.path.run (ω (φ u))) = (d.walls s).run (φ u) := fun u hu => hω.run _ (k2 u hu)
  have wcl : ∀ u ∈ Icc l r, (d.walls s).run (φ u) ∈ closure half := fun u hu =>
    (hd.root.walls s).2.2.1.trans hd.root.sub ⟨φ u, Ioo_subset_Icc_self (φmap (k1 u hu)), rfl⟩
  have k4 : ∀ u ∈ Icc l r, Y.X.path.run (ω (φ u)) ∈ closure half := fun u hu => by
    obtain ⟨w, -, ew⟩ := (hev u (hI u hu)).2.2
    have h1 := wcl u hu
    rw [← k3 u hu, ← ew] at h1
    have h2 : 0 ≤ (w + ((q : ℝ) : ℂ)).im := N1_1.mem_closure_half h1
    rw [← ew]; exact N4_5.pt_mem_closure_half (by simpa using h2)
  -- the parts of the wall before the contact
  have hor : ∀ u ∈ Icc l t, φ u ∈ d.trueVisits s j ∨ (d.walls s).run (φ u) ∈ half := fun u hu =>
    hwin _ ⟨(le_max_right _ _).trans (hev u (hI u ⟨hu.1, hu.2.trans htr.le⟩)).1.2.1.le, φm.monotoneOn (k1' u ⟨hu.1, hu.2.trans htr.le⟩) tI hu.2⟩
  have hup : ∀ u ∈ Icc l t, (d.walls s).run (φ u) ∈ half → (banks p x s).run u ∈ d.embed '' half := fun u hu h =>
    ⟨_, h, φrun u (k1' u ⟨hu.1, hu.2.trans htr.le⟩)⟩
  obtain ⟨ν, ν1, ν2, ν3, ν4⟩ := old_clock hg hd.rcd
  have bm : ∀ w ∈ R.base, w + q - j ∈ Ioo (-1 : ℝ) 0 := fun w hw => by
    have h1 : a - r₀ < w := hw.1
    have h2 : w < a + r₀ := hw.2
    constructor <;> linarith
  refine ⟨R, wgt p s j, V, l, r, fun u => ω (φ u), fun w => ν (w + q - j), ?_⟩
  refine
    { rad := hr0
      low := ?_
      read := ?_
      cont := f1
      inj := f2
      diff := f3
      lift := f4
      up := hV
      proj := hVi
      fld := ⟨f5, f6⟩
      time := ⟨(k1 l ⟨le_rfl, (hlt.trans htr).le⟩).1, hlt, htr, (k1 r ⟨(hlt.trans htr).le, le_rfl⟩).2.trans hc.2⟩
      clk := hω.cont.comp (φc.mono k1') k2
      mono := fun u hu u' hu' h => hω.mono (k2 u hu) (k2 u' hu') (φm (k1' u hu) (k1' u' hu') h)
      maps := fun u hu => hω.maps (k2 u hu)
      at_ := Xat
      run := fun u hu => ⟨(hev u (hI u hu)).2.1 (k4 u hu), ?_⟩
      base := fun u hu => ?_
      near := fun l' hl' => ?_
      oldc := ν1.comp (by fun_prop) bm
      oldm := fun w hw w' hw' h => ν2 (bm w' hw') (bm w hw) ?_
      oldi := fun w hw => ν3 (bm w hw)
      old := fun w hw => ?_ }
  · show -2 < gap p s j / lam (dual p.K) - 2
    have := div_pos hgap (N17_1Fin.lam_pos (N72_4Fin.flow hp).1)
    linarith
  · rw [hYw]
    refine ⟨isOpen_Ioo, isConnected_Ioo (by show a - r₀ < a + r₀; linarith), fun w hw => ?_, fun w hw => ?_⟩
    · have h2 : w < a + r₀ := hw.2
      show 0 < (-1 : ℝ) * w
      linarith
    · exact N3_2.cum_adjacent_side _ _ _ (abs_nonneg _)
  · show d.embed (translate _ _) = _
    rw [k3 u hu, φrun u (k1' u hu)]
  · rcases hor u hu with h | h
    · left
      have hu' : u ∈ Icc l r := ⟨hu.1, hu.2.trans htr.le⟩
      obtain ⟨w, hw, ew⟩ := (hev u (hI u hu')).2.2
      obtain ⟨y', -, ey⟩ := h.2
      have h1 := k3 u hu'
      rw [← ew, ← ey] at h1
      have h2 : w + ((q : ℝ) : ℂ) = (y' : ℂ) := OnePoint.coe_injective h1
      have h3 : w = ((y' - q : ℝ) : ℂ) := by rw [Complex.ofReal_sub, ← h2, add_sub_cancel_right]
      refine ⟨y' - q, ?_, by rw [← ew, h3]; rfl⟩
      rw [h3, mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt] at hw
      exact ⟨by show a - r₀ < _; linarith [hw.1], by show _ < a + r₀; linarith [hw.2]⟩
    · exact Or.inr (hup u hu h)
  · have hl1 : l' ∈ Icc l r := ⟨hl'.1, (hl'.2.trans htr).le⟩
    obtain ⟨z, hz, hz2⟩ := hn (φ l') (φm (k1' l' hl1) tI hl'.2)
    obtain ⟨u, hu, rfl⟩ := intermediate_value_Ioo hl'.2.le (φc.mono fun u hu => ⟨(k1 l' hl1).1.le.trans hu.1, hu.2.trans tI.2⟩) hz
    have hu' : u ∈ Icc l t := ⟨hl'.1.trans hu.1.le, hu.2.le⟩
    exact ⟨u, hu, hup u hu' ((hor u hu').resolve_left hz2)⟩
  · have h1 : (-1 : ℝ) * w < -1 * w' := h
    linarith
  · have h1 : d.embed (translate ((q : ℝ) : ℂ) (realPt w)) = d.embed (realPt ((w + q - j) + (j : ℕ))) := by
      rw [N5_2Fin.translate_realPt, sub_add_cancel]
    show coneProjection (d.embed (translate _ (realPt w))) = _
    rw [h1, cone_int hd.rcd, ν4 _ (bm w hw)]

end IGBlueprint.Lib.N72_8Fin.Lst
