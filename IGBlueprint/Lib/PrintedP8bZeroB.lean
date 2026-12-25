import IGBlueprint.Lib.PrintedP8bZeroA

/-!
The interaction rule for `A = 0`: the walk follows the plane ray while it stays where the
two fields are matched.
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

theorem exists_lift {x : ℝ → ℂ} (hx : Ridge x (Complex.exp u)) (h0 : ∀ s, x s ≠ 0) :
    ∃ y : ℝ → ℂ, Continuous y ∧ (∀ t ≤ 0, y t = u) ∧
      ∀ t, Complex.exp (y t) = ini (Complex.exp u) x 0 t := by
  have hc : Continuous (ini (Complex.exp u) x 0) := ini_continuous hx 0
  have hn : ∀ t, ini (Complex.exp u) x 0 t ≠ 0 := fun t => by
    by_cases ht : t ≤ 0
    · rw [ini_nonpos ht]; exact Complex.exp_ne_zero _
    · rw [ini_pos (not_le.1 ht)]; exact h0 _
  obtain ⟨b, hb, he⟩ := exists_log hc hn
  have he' : ∀ t, Complex.exp (b t) = ini (Complex.exp u) x 0 t := fun t => by
    have := congrFun he t
    simpa [prj] using this
  have hb0 : Complex.exp (b 0) = Complex.exp u := by rw [he', ini_nonpos le_rfl]
  have hconst : EqOn b (fun _ => b 0) (Iic (0 : ℝ)) :=
    log_eqOn isPreconnected_Iic hb.continuousOn continuousOn_const
      (fun r hr => by rw [he', ini_nonpos hr, hb0]) self_mem_Iic rfl
  refine ⟨fun t => b t - (b 0 - u), hb.sub continuous_const, fun t ht => ?_, fun t => ?_⟩
  · show b t - (b 0 - u) = u
    rw [hconst ht]; ring
  · show Complex.exp (b t - (b 0 - u)) = _
    rw [Complex.exp_sub, Complex.exp_sub, hb0, div_self (Complex.exp_ne_zero _), div_one, he']

theorem allowed_mono {d : TravelDisk} {V V' : Window} (hd : d.allowed V) (hV : V ≤ V') :
    d.allowed V' :=
  ⟨hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.trans (diff_subset_diff_left hV)⟩

theorem collar_le {d : TravelDisk} {V : Window} (hd : d.allowed V) : d.collar ≤ V := by
  intro z hz
  have h3 : z ∈ points d.outer := by
    change z ∈ points (ballWin d.z (2 * d.r)) at hz
    change z ∈ points (ballWin d.z (3 * d.r))
    rw [points_ball] at hz ⊢
    exact Metric.ball_subset_ball (by linarith [hd.1]) hz
  exact (hd.2.2.2 (subset_closure h3)).1

theorem lab_mono {L : Lab} {V V' : Window} (hL : L.ok V) (hV : V ≤ V') : L.ok V' :=
  ⟨hL.1, hL.2.trans (diff_subset_diff_left hV)⟩

/-- A window label around a nonzero point of a window, with a given logarithm. -/
theorem exists_lab_at {V : Window} {x c : ℂ} (hx : x ∈ points V) (hc : Complex.exp c = x) :
    ∃ L : Lab, L.ok V ∧ x ∈ points L.win ∧ L.sh.log x = c ∧ L.win ≤ V := by
  obtain ⟨d, l, hd, hin, hl0, hl, hlog, -⟩ := exists_travel hx hc
  have hxc : x ∈ points d.collar := inside_sub_collar d hd.1 (subset_closure hin)
  have hx0 : x ≠ 0 := hc ▸ Complex.exp_ne_zero c
  obtain ⟨L, hL, hxL, he⟩ := exists_lab hl0 hl hxc hx0
  exact ⟨L, lab_mono hL (collar_le hd), hxL, (he hxL).symm.trans hlog,
    (lab_mono hL (collar_le hd)).le⟩

theorem read_match (hq : 0 < p.q) (hA : p.A = 0) {W : Window} {h : Fld U} {g : PlaneField}
    (M : Match p W h g) (h0 : (0 : ℂ) ∉ points W) (hWU : W ≤ U) (d : TravelDisk)
    (hd : d.collar ≤ W) {l : Sheet} (hz : l.z = 0) (hl : l.over d.collar) (w : ℂ) (v : ℝ) :
    d.read p w v l h = d.read (sd p.q) w v l g := by
  have M' := M.mono hd hWU h0
  unfold Match at M'
  rw [← sd_r hq hA] at M'
  have e : reduceField (sd p.q).r (moveField (around d.collar w) w v (l.field d.collar p h)) =
      reduceField (sd p.q).r (moveField (around d.collar w) w v (l.field d.collar (sd p.q) g)) := by
    rw [sheet_field hA hz hl h, sheet_field_sd hq l g]
    exact fc_move Lib.N28_2Fin.around_maps M'
  unfold TravelDisk.read
  exact congrArg (fun G => (d.graph p.q w G).map (translate w)) e

/-- The plane ray, reparametrised by the exponential, follows ordinary rays. -/
theorem plane_reg (hq : 0 < p.q) {g : PlaneField} (hg : Gd hk hG F φ (Complex.exp u) g)
    (hgr : Gr F φ (Complex.exp u) g)
    (h0 : ∀ s, ln F φ (Complex.exp u) g s ≠ 0) {y : ℝ → ℂ} (hy : Continuous y)
    (hy0 : ∀ t ≤ 0, y t = u)
    (he : ∀ t, Complex.exp (y t) = ini (Complex.exp u) (ln F φ (Complex.exp u) g) 0 t) :
    Reg (p := sd p.q) (U := ⊤) hk hG F φ (Complex.exp u) g u y ∧
      Beg (p := sd p.q) (U := ⊤) hk hG F φ (Complex.exp u) g u y ∧
      Gh (p := sd p.q) (U := ⊤) hk hG F φ (Complex.exp u) g := by
  have hR : Ridge (ln F φ (Complex.exp u) g) (Complex.exp u) := (hg.rd 0).ridge
  have ef : (fun r => Complex.exp (y r)) =
      ini (Complex.exp u) (ln F φ (Complex.exp u) g) 0 := funext he
  refine ⟨⟨hy, hy0, fun _ => trivial, fun t ht => ?_, fun z _ hT => ?_⟩, ?_, ?_⟩
  · have hne : Complex.exp (y t) ∈ points (⊤ : Window) := trivial
    obtain ⟨L, hL, hxL, hlog, -⟩ := exists_lab_at hne rfl
    refine fl_first (p := sd p.q) (s := 0 + Real.log t) hg hL (fits_sd hq g L) hxL hlog ?_
    rw [ef]
    exact germ_ini ht
  · have h1 : Tendsto (fun r => ln F φ (Complex.exp u) g (0 + Real.log r)) atTop
        (Bornology.cobounded ℂ) := by
      simp only [zero_add]
      exact hR.top.comp Real.tendsto_log_atTop
    have h2 : Tendsto (fun r => Complex.exp (y r)) atTop (Bornology.cobounded ℂ) := by
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      rw [he, ini_pos hr]
    exact h2.not_tendsto (Metric.disjoint_cobounded_nhds z) hT
  · have hw : Complex.exp u ∈ points (⊤ : Window) := trivial
    obtain ⟨L, hL, hxL, hlog, -⟩ := exists_lab_at hw rfl
    refine ⟨L, g, 0, hL, hg, fits_sd hq g L, hxL, hlog, 1, one_pos, id, rfl, ?_⟩
    exact ⟨continuousOn_id, strictMono_id.strictMonoOn _,
      fun r _ => by simp only [id]; exact he r⟩
  · exact fun L _ => ⟨g, ⟨hg, hgr⟩, fits_sd hq g L⟩

end IGBlueprint.PrintedIV.Zero
