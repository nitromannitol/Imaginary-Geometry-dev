import IGBlueprint.Lib.N29_12FinGood

/-!
# Node 29.12: paths which are locally ordinary rays of a conic field

`Fl … h u t`: near time `t` the path `exp ∘ u` follows an ordinary ray of angle `φ` from a rational
seed in a disc where the conic field `h` on the sheet selected by `u` is the good plane field `g`.
`Fl.chart`: any other disc and any other good plane field may be used, with a seed as near as one
likes. `Fl.cr`: hence the contact rule at any two visits with the same logarithm.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N29_12Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin

/-! ### Sheets -/

/-- Two logarithms on a connected window which agree at one point agree. -/
theorem sheet_eqOn {l l' : Sheet} (h0 : l.z = l'.z) {N : Window} (hl : l.over N) (hl' : l'.over N)
    (hc : IsPreconnected (points N)) {x : ℂ} (hx : x ∈ points N) (he : l.log x = l'.log x) :
    EqOn l.log l'.log (points N) := by
  have key : ∀ y ∈ points N, ∃ n : ℤ, l.log y - l'.log y = n * (2 * π * Complex.I) := fun y hy => by
    have h1 : Complex.exp (l.log y) = Complex.exp (l'.log y) := by
      rw [hl.2 y hy, hl'.2 y hy, h0]
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
    exact ⟨n, by rw [hn]; ring⟩
  have hd : ContinuousOn (fun y => (l.log y - l'.log y).im) (points N) :=
    Complex.continuous_im.comp_continuousOn (hl.1.continuousOn.sub hl'.1.continuousOn)
  intro y hy
  have h2 : (l.log x - l'.log x).im = (l.log y - l'.log y).im :=
    N29_1.connected_turn_constant hc hd (fun z hz => by
      obtain ⟨n, hn⟩ := key z hz
      exact ⟨n, by rw [hn]; simp [fullTurn]⟩) hx hy
  rw [he, sub_self] at h2
  obtain ⟨n, hn⟩ := key y hy
  have h3 : l.log y - l'.log y = 0 := by
    refine Complex.ext ?_ ?_
    · rw [hn]; simp
    · rw [← h2]
  exact sub_eq_zero.1 h3

theorem regular_congr {N : Window} {f f' : ℂ → ℝ} (h : EqOn f f' (points N)) :
    regular N f = regular N f' := by
  have h1 : ∀ φ : Test N, (∫ z, f z * φ z) = ∫ z, f' z * φ z := fun φ => by
    congr 1; funext z
    by_cases hz : z ∈ points N
    · rw [h hz]
    · rw [image_eq_zero_of_notMem_tsupport fun h2 => hz (φ.tsupport_subset h2), mul_zero, mul_zero]
  unfold regular
  congr 1; funext k
  simp only [h1]

theorem field_eq {l l' : Sheet} {N U : Window} (h : EqOn l.log l'.log (points N)) (p : Seed)
    (f : Fld U) : l.field N p f = l'.field N p f := by
  unfold Sheet.field
  congr 1
  refine regular_congr fun z hz => ?_
  unfold Sheet.insertion
  rw [h hz]

/-- Every logarithm about the origin on a disc is one of the list. -/
theorem exists_label {l : Sheet} {q : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (h0 : (0 : ℂ) ∉ Metric.ball q ρ)
    (hz : l.z = 0) (hl : l.over (ballWin q ρ)) :
    ∃ N : ℤ, EqOn l.log (discSheet 0 q N).log (points (ballWin q ρ)) := by
  have hq : q ∈ points (ballWin q ρ) := by rw [points_ball]; exact Metric.mem_ball_self hρ
  have h1 := (discSheet_over hρ h0 0)
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1
    ((hl.2 q hq).trans ((congrArg (q - ·) hz).trans (h1.2 q hq).symm))
  refine ⟨n, sheet_eqOn (l' := discSheet 0 q n) hz hl (discSheet_over hρ h0 n) ?_ hq ?_⟩
  · rw [points_ball]; exact (convex_ball q ρ).isPreconnected
  · rw [hn]
    show Complex.log (q - 0) + Complex.log ((q - 0) / (q - 0)) + fullTurn * (0 : ℤ) * Complex.I + _ =
      Complex.log (q - 0) + Complex.log ((q - 0) / (q - 0)) + fullTurn * n * Complex.I
    unfold fullTurn; push_cast; ring

/-! ### Local rays -/

variable {k : ℝ} {F : WPField (sd k).r → PlaneRay} {φ : ℝ} {w : ℂ} {p : Seed} {U : Window}

/-- The field of the disc, seen in a smaller window. -/
theorem Fits.restrict {h : Fld U} {L : Lab} {g : PlaneField} (H : Fits k p h L g) (hL : L.ok U)
    {N : Window} (hN : N ≤ L.win) :
    fieldCongr (sd k).r (L.sh.field N p h) (restrictField N g) := by
  have h1 := fc_restrict hN H
  rwa [restrict_field hN hL.le hL.over, restrict_restrict hN le_top] at h1

/-- The path `exp ∘ u` is near time `t` an ordinary ray of the field `h` on the sheet of `u`. -/
def Fl (hk : flowing k) (hG : PlaneGraph (sd k)) (F : WPField (sd k).r → PlaneRay) (φ : ℝ) (w : ℂ)
    (p : Seed) (h : Fld U) (u : ℝ → ℂ) (t : ℝ) : Prop :=
  ∃ (L : Lab) (g : PlaneField) (j : ℕ) (s s' : ℝ), L.ok U ∧ Gd hk hG F φ w g ∧ Fits k p h L g ∧
    Complex.exp (u t) ∈ points L.win ∧ L.sh.log (Complex.exp (u t)) = u t ∧ s < s' ∧
    (∀ q ≤ s', ln F φ (rs j) g q ∈ points L.win) ∧
    Germ (fun r => Complex.exp (u r)) (ln F φ (rs j) g) t s

variable {hk : flowing k} {hG : PlaneGraph (sd k)} {h : Fld U}

theorem seed_mem {x : ℝ → ℂ} {z : ℂ} (hx : Ridge x z) {t : ℝ} {A : Set ℂ} (hA : ∀ q ≤ t, x q ∈ A) :
    z ∈ closure A :=
  mem_closure_of_tendsto hx.bot (by filter_upwards [Iic_mem_atBot t] with q hq using hA q hq)

/-- The same seed in two good fields which agree near a point, for a ray with a past near it. -/
theorem move_field {g g' : PlaneField} (hg : Gd hk hG F φ w g) (hg' : Gd hk hG F φ w g')
    {x : ℂ} {δ : ℝ} (hN : fieldCongr (sd k).r (restrictField (ballWin x δ) g)
      (restrictField (ballWin x δ) g')) {i : ℕ} {s : ℝ} (hx : ln F φ (sk w i) g s = x) {ε : ℝ}
    (hε : 0 < ε) (hεδ : ε < δ) : ∃ j v v', v < v' ∧ Fr (ln F φ (rs j) g') v ∧
      Germ (ln F φ (sk w i) g) (ln F φ (rs j) g') s v ∧
      ∀ q ≤ v', ln F φ (rs j) g' q ∈ Metric.ball x ε := by
  obtain ⟨j, u, u', huu, hfr, hgm, him⟩ := hg.cov i s ε hε
  rw [hx] at him
  have him' : ∀ q ≤ u', ln F φ (rs j) g q ∈ Metric.ball x ε := fun q hq => him ⟨q, hq, rfl⟩
  have hsub : closure (Metric.ball x ε) ⊆ points (ballWin x δ) := by
    rw [points_ball]
    exact Metric.closure_ball_subset_closedBall.trans (Metric.closedBall_subset_ball hεδ)
  obtain ⟨T, T', hT, e, he⟩ := start_same (hg.rd (j + 1)) (hg'.rd (j + 1)) hN
    (hsub (seed_mem (hg.rd (j + 1)).ridge him')) (t := u')
    (fun q hq => hsub (subset_closure (him' q hq)))
  have he' : ∀ r : Iic T, ln F φ (rs j) g' (e r) = ln F φ (rs j) g r := he
  have huT : u ≤ T := (huu.trans hT).le
  refine ⟨j, e ⟨u, huT⟩, e ⟨u', hT.le⟩, e.lt_iff_lt.2 huu, Fr.iso e he' ⟨u, huT⟩ hfr,
    hgm.trans (germ_of_iso e he' ⟨u, huT⟩ (huu.trans hT)), fun q hq => ?_⟩
  obtain ⟨r, hr⟩ := e.surjective ⟨q, hq.trans (e ⟨u', hT.le⟩).2⟩
  have hr' : ((e r : Iic T') : ℝ) = q := congrArg Subtype.val hr
  have hru : (r : ℝ) ≤ u' := by
    have : e r ≤ e ⟨u', hT.le⟩ := by show ((e r : Iic T') : ℝ) ≤ _; rw [hr']; exact hq
    exact e.le_iff_le.1 this
  rw [← hr', he']
  exact him' _ hru

/-- Two sheets agree near a common point, and so do the good fields. -/
theorem common_ball {L L' : Lab} (hL : L.ok U) (hL' : L'.ok U) {g g' : PlaneField}
    (hg : Fits k p h L g) (hg' : Fits k p h L' g') {x : ℂ} (hx : x ∈ points L.win)
    (hx' : x ∈ points L'.win) (he : L.sh.log x = L'.sh.log x) :
    ∃ δ > 0, Metric.ball x δ ⊆ points L.win ∩ points L'.win ∧
      fieldCongr (sd k).r (restrictField (ballWin x δ) g) (restrictField (ballWin x δ) g') := by
  obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.1 (L.win.isOpen.inter L'.win.isOpen) x ⟨hx, hx'⟩
  refine ⟨δ, hδ, hsub, ?_⟩
  have h1 : ballWin x δ ≤ L.win := by
    show points (ballWin x δ) ⊆ _
    rw [points_ball]; exact fun y hy => (hsub hy).1
  have h2 : ballWin x δ ≤ L'.win := by
    show points (ballWin x δ) ⊆ _
    rw [points_ball]; exact fun y hy => (hsub hy).2
  have hxN : x ∈ points (ballWin x δ) := by rw [points_ball]; exact Metric.mem_ball_self hδ
  have h3 := sheet_eqOn (l := L.sh) (l' := L'.sh) rfl (over_mono h1 hL.over) (over_mono h2 hL'.over)
    (by rw [points_ball]; exact (convex_ball x δ).isPreconnected) hxN he
  have h4 := hg'.restrict hL' h2
  rw [← field_eq h3] at h4
  exact fc_trans (fc_symm (hg.restrict hL h1)) h4

/-- **Change of the disc and of the plane field.** -/
theorem Fl.chart {u : ℝ → ℂ} {t : ℝ} (H : Fl hk hG F φ w p h u t) {L : Lab} (hL : L.ok U)
    {g : PlaneField} (hg : Gd hk hG F φ w g) (hf : Fits k p h L g)
    (hx : Complex.exp (u t) ∈ points L.win) (hlog : L.sh.log (Complex.exp (u t)) = u t) {ε : ℝ}
    (hε : 0 < ε) : ∃ j v v', v < v' ∧ Fr (ln F φ (rs j) g) v ∧
      Germ (fun r => Complex.exp (u r)) (ln F φ (rs j) g) t v ∧
      ∀ q ≤ v', ln F φ (rs j) g q ∈ Metric.ball (Complex.exp (u t)) ε := by
  obtain ⟨L₀, g₀, i, s, s', hL₀, hg₀, hf₀, hx₀, hlog₀, -, -, hgm⟩ := H
  obtain ⟨δ, hδ, -, hN⟩ := common_ball hL₀ hL hf₀ hf hx₀ hx (hlog₀.trans hlog.symm)
  obtain ⟨j, v, v', h1, h2, h3, h4⟩ := move_field hg₀ hg hN (i := i + 1) (s := s) hgm.pos
    (ε := min ε (δ / 2)) (lt_min hε (by linarith)) ((min_le_right _ _).trans_lt (by linarith))
  exact ⟨j, v, v', h1, h2, hgm.trans h3, fun q hq =>
    Metric.ball_subset_ball (min_le_left _ _) (h4 q hq)⟩

/-- **The contact rule** at two visits with one logarithm. -/
theorem Fl.cr {u u' : ℝ → ℂ} {t t' : ℝ} (H : Fl hk hG F φ w p h u t) (H' : Fl hk hG F φ w p h u' t')
    (he : u t = u' t') :
    CR (fun r => Complex.exp (u r)) (fun r => Complex.exp (u' r)) t t' := by
  obtain ⟨L, g, i, s, s', hL, hg, hf, hx, hlog, -, -, hgm⟩ := H
  rw [he] at hx hlog
  obtain ⟨j, v, v', -, -, h3, -⟩ := H'.chart hL hg hf hx hlog one_pos
  refine CR.germ hgm h3 (hg.cr (i + 1) (j + 1) s v ?_)
  show ln F φ (rs i) g s = ln F φ (rs j) g v
  rw [hgm.pos, h3.pos, he]

end IGBlueprint.Lib.N29_12Fin
