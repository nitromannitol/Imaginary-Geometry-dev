import IGBlueprint.Lib.N29_12FinRead
import IGBlueprint.Lib.N29_12FinFollow
import IGBlueprint.Lib.N29_12FinSec

/-!
# Node 29.12: regular continuations are paths of local ordinary rays

For a field `h` with good plane fields on all discs (`Gh`): `reading` describes `TravelDisk.read`,
`fl_of_cont` shows that a continuation in the sense of the frozen definition follows an ordinary ray
at every positive time, and `piece_of_fl` is the converse.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N29_12Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin

variable {p : Seed} {F : WPField (sd p.q).r → PlaneRay} {φ v : ℝ} {w : ℂ} {U : Window}
  {hk : flowing p.q} {hG : PlaneGraph (sd p.q)} {h : Fld U}

/-- Every disc away from the cone carries a good plane field. -/
def Gh (hk : flowing p.q) (hG : PlaneGraph (sd p.q)) (F : WPField (sd p.q).r → PlaneRay) (φ : ℝ)
    (w : ℂ) (h : Fld U) : Prop :=
  ∀ L : Lab, L.ok U → ∃ g, (Gd hk hG F φ w g ∧ Gr F φ w g) ∧ Fits p.q p h L g

theorem ratPoint_iff {z : ℂ} : ratPoint z ↔ ∃ q, z = ratC q :=
  have key : ∀ x y : ℚ, ratC (x, y) = (x : ℂ) + (y : ℂ) * Complex.I := fun x y => by
    apply Complex.ext <;> simp [ratC]
  ⟨fun ⟨x, y, h⟩ => ⟨(x, y), h.trans (key x y).symm⟩, fun ⟨q, h⟩ => ⟨q.1, q.2, h.trans (key _ _)⟩⟩

theorem allowed_cases {d : TravelDisk} (hd : d.allowed U) : ∃ (q : ℚ × ℚ) (ρ : ℚ),
    d = ⟨ratC q, ρ⟩ ∧ 0 < (ρ : ℝ) ∧ ∀ N, (cl q ρ N).ok U := by
  obtain ⟨h1, h2, ⟨ρ, h3⟩, h4⟩ := hd
  obtain ⟨q, hq⟩ := ratPoint_iff.1 h2
  obtain ⟨z, r⟩ := d
  dsimp only at h1 h3 hq
  subst h3 hq
  have h5 : ((2 * ρ : ℚ) : ℝ) = 2 * (ρ : ℝ) := by push_cast; rfl
  refine ⟨q, ρ, rfl, h1, fun N => ⟨?_, ?_⟩⟩
  · show 0 < ((2 * ρ : ℚ) : ℝ); rw [h5]; linarith
  · refine Subset.trans ?_ h4
    show Metric.closedBall (ratC q) ((2 * ρ : ℚ) : ℝ) ⊆ closure (points (ballWin (ratC q) (3 * (ρ : ℝ))))
    rw [h5, points_ball]
    exact (Metric.closedBall_subset_ball (by linarith)).trans subset_closure

theorem inside_sub_collar (d : TravelDisk) (hd : 0 < d.r) :
    closure (points d.inside) ⊆ points d.collar := by
  show closure (points (ballWin _ _)) ⊆ points (ballWin _ _)
  rw [points_ball, points_ball]
  exact Metric.closure_ball_subset_closedBall.trans (Metric.closedBall_subset_ball (by linarith))

/-- The exit of a plane ray from the inner disc. -/
theorem exit_facts {e : PlaneRay} (he : Nice e) {V : Window} {z : ℂ} (hz : z ∈ points V)
    (hb : Bornology.IsBounded (points V)) :
    (∀ q < e.exitTime (around V z), pos e z q ∈ points V) ∧
      pos e z (e.exitTime (around V z)) ∉ points V := by
  have h0 : (0 : ℂ) ∈ points (around V z) := N25_1Fin.mem_around.2 (by rwa [zero_add])
  have h2 : Tendsto (pos e z) atTop (Bornology.cobounded ℂ) := (he.ridge z).top
  obtain ⟨s, hs⟩ := (h2.eventually (Bornology.isBounded_def.1 hb)).exists
  have h1 := N22_1Fin.leaves_of h0 (N22_1Fin.Starts.tendsto he.full.st) he.cont
    ⟨s, fun h => hs (N25_1Fin.mem_around.1 h)⟩
  exact ⟨fun q hq => N25_1Fin.mem_around.1 (h1.2 q hq), fun h => h1.1 (N25_1Fin.mem_around.2 h)⟩

/-- What a travel disc reads. -/
structure Rdg (hk : flowing p.q) (hG : PlaneGraph (sd p.q)) (F : WPField (sd p.q).r → PlaneRay)
    (φ : ℝ) (w : ℂ) (h : Fld U) (d : TravelDisk) (l : Sheet) (z : ℂ) (c : Curve) (L : Lab)
    (g : PlaneField) (T : ℝ) : Prop where
  ok : L.ok U
  gd : Gd hk hG F φ w g
  fits : Fits p.q p h L g
  win : L.win = d.collar
  log : EqOn l.log L.sh.log (points d.collar)
  read : c = arc (ini z (ln F φ z g) T) 0 1
  before : ∀ q < T, ln F φ z g q ∈ points d.inside
  exit : ln F φ z g T ∉ points d.inside

theorem reading (hv : φ * (sd p.q).σ = v) (hh : Gh hk hG F φ w h) {d : TravelDisk}
    (hd : d.allowed U) {l : Sheet} (hz : l.z = 0) (hl : l.over d.collar) :
    ∃ L g, L.ok U ∧ Gd hk hG F φ w g ∧ Fits p.q p h L g ∧ L.win = d.collar ∧
      EqOn l.log L.sh.log (points d.collar) ∧ ∀ i, sk w i ∈ points d.inside →
        ∃ T, Rdg hk hG F φ w h d l (sk w i) (d.read p (sk w i) v l h) L g T := by
  obtain ⟨q, ρ, rfl, hρ, hok⟩ := allowed_cases hd
  have h0 : (0 : ℂ) ∉ Metric.ball (ratC q) (2 * (ρ : ℝ)) := by
    have := (hok 0).notMem
    simpa [cl] using this
  obtain ⟨N, hN⟩ := exists_label (q := ratC q) (ρ := 2 * (ρ : ℝ)) (by linarith) h0 hz hl
  obtain ⟨g, ⟨hg, hgr⟩, hf⟩ := hh _ (hok N)
  refine ⟨cl q ρ N, g, hok N, hg, hf, cl_win q ρ N, hN, fun i hi => ?_⟩
  have hn := (hg.rd i).nice
  have he := exit_facts hn hi (by
    show Bornology.IsBounded (points (ballWin _ _))
    rw [points_ball]; exact Metric.isBounded_ball)
  exact ⟨_, hok N, hg, hf, cl_win q ρ N, hN,
    (read_eq hk hv hρ hf hgr hi hN).trans (exit_arc hn _ _), he.1, he.2⟩

/-- A logarithm on a small disc selected by its value at a point. -/
theorem exists_sheet {q x c : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (h0 : (0 : ℂ) ∉ Metric.ball q ρ)
    (hx : x ∈ Metric.ball q ρ) (hc : Complex.exp c = x) : ∃ N : ℤ, (discSheet 0 q N).log x = c := by
  have h1 := (discSheet_over hρ h0 0).2 x (by rwa [points_ball])
  have h2 : Complex.exp ((discSheet 0 q 0).log x) = Complex.exp c := by
    rw [h1, hc]; exact sub_zero x
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h2.symm
  refine ⟨n, ?_⟩
  rw [hn]
  show Complex.log (q - 0) + Complex.log ((x - 0) / (q - 0)) + fullTurn * n * Complex.I =
    Complex.log (q - 0) + Complex.log ((x - 0) / (q - 0)) + fullTurn * (0 : ℤ) * Complex.I + _
  unfold fullTurn; push_cast; ring

/-- The sheet gives back a continuous logarithm near a time. -/
theorem log_near {u : ℝ → ℂ} {t : ℝ} (hu : ContinuousAt u t) {l : Sheet} {W : Window} (hz : l.z = 0)
    (hl : l.over W) (hx : Complex.exp (u t) ∈ points W) (he : l.log (Complex.exp (u t)) = u t) :
    ∀ᶠ r in 𝓝 t, Complex.exp (u r) ∈ points W ∧ l.log (Complex.exp (u r)) = u r := by
  have h1 : ∀ᶠ r in 𝓝 t, Complex.exp (u r) ∈ points W :=
    (Complex.continuous_exp.continuousAt.comp hu) (W.isOpen.mem_nhds hx)
  have h2 : ContinuousAt (fun r => l.log (Complex.exp (u r)) - u r) t := by
    refine ContinuousAt.sub ?_ hu
    refine ContinuousAt.comp (g := l.log) ?_ (Complex.continuous_exp.continuousAt.comp hu)
    exact (hl.1.differentiableAt (W.isOpen.mem_nhds hx)).continuousAt
  have h3 : ∀ᶠ r in 𝓝 t, l.log (Complex.exp (u r)) - u r ∈ Metric.ball (0 : ℂ) 1 :=
    h2 (by show Metric.ball (0 : ℂ) 1 ∈ 𝓝 (l.log (Complex.exp (u t)) - u t)
           rw [he, sub_self]; exact Metric.ball_mem_nhds _ one_pos)
  filter_upwards [h1, h3] with r r1 r2
  refine ⟨r1, ?_⟩
  have h4 : Complex.exp (l.log (Complex.exp (u r))) = Complex.exp (u r) := by
    rw [hl.2 _ r1, hz, sub_zero]
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h4
  have h5 : l.log (Complex.exp (u r)) - u r = n * (2 * π * Complex.I) := by rw [hn]; ring
  rw [h5, mem_ball_zero_iff] at r2
  have h6 : ‖(n : ℂ) * (2 * π * Complex.I)‖ = |(n : ℝ)| * (2 * π) := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_two,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_intCast]
  rw [h6] at r2
  have hn0 : n = 0 := by
    by_contra hne
    have : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hne
    nlinarith [Real.pi_gt_three]
  rw [hn0] at h5
  simpa [sub_eq_zero] using h5

/-- **A continuation follows ordinary rays.** -/
theorem fl_of_cont (hv : φ * (sd p.q).σ = v) (hh : Gh hk hG F φ w h) {a : OffRay} {u : ℂ}
    (ha : a.continuation p u v h) {t : ℝ} (ht : 0 < t) : Fl hk hG F φ w p h a.u t := by
  obtain ⟨hmax, -, h3⟩ := ha
  obtain ⟨d, l, z, hd, hzr, hz, hl0, hl, s, r, i, j, hs, hst, htr, hin, hi, hij, hj, hpc⟩ := h3 t ht
  obtain ⟨qz, rfl⟩ := ratPoint_iff.1 hzr
  obtain ⟨n, hn⟩ := rs_range qz
  rw [← hn] at hz hpc
  obtain ⟨L, g, -, -, -, -, -, H⟩ := reading (hk := hk) (hG := hG) hv hh hd hl0 hl
  obtain ⟨T, H⟩ := H (n + 1) hz
  change Rdg hk hG F φ w h d l (rs n) (d.read p (rs n) v l h) L g T at H
  have hR : Ridge (ln F φ (rs n) g) (rs n) := (H.gd.rd (n + 1)).ridge
  obtain ⟨E, hE⟩ := part_arc (ini_continuous hR T).continuousOn fun q hq => ini_arc hR hq.1
  have hu : Continuous a.pos := Complex.continuous_exp.comp hmax.1
  let i' : unitInterval := ⟨i, hi.le, (hij.trans hj).le⟩
  let j' : unitInterval := ⟨j, (hi.trans hij).le, hj.le⟩
  have h5 := hE (E.symm i') (E.symm j') (E.symm.monotone (show i ≤ j from hij.le))
  rw [E.apply_symm_apply, E.apply_symm_apply] at h5
  have hi0 : 0 < ((E.symm i' : unitInterval) : ℝ) := by
    have : E.symm 0 < E.symm i' := E.symm.strictMono (show (0 : ℝ) < i from hi)
    rw [N1_2.orderIso_zero] at this; exact this
  have hj1 : ((E.symm j' : unitInterval) : ℝ) < 1 := by
    have : E.symm j' < E.symm 1 := E.symm.strictMono (show j < (1 : ℝ) from hj)
    rw [N1_2.orderIso_one] at this; exact this
  have hij' : ((E.symm i' : unitInterval) : ℝ) < E.symm j' :=
    E.symm.strictMono (show i < j from hij)
  have h6 : arc a.pos s r = arc (ini (rs n) (ln F φ (rs n) g) T) (E.symm i' : unitInterval)
      (E.symm j' : unitInterval) := by
    refine Eq.trans ?_ h5
    show a.piece s r = _
    rw [hpc, H.read]
  obtain ⟨ς, e1, e2, hς⟩ := fol_of_arcs (hst.trans htr) hij' hu.continuousOn
    (fun q hq => locArc_of (hmax.2.2.2.1 q (hs.trans hq.1))) (ini_continuous hR T).continuousOn
    (fun q hq => ini_arc hR (hi0.trans hq.1)) h6
  have h7 := germ_of_fol hς ⟨hst, htr⟩
  have hς1 : ((E.symm i' : unitInterval) : ℝ) < ς t := by
    rw [← e1]; exact hς.mono ⟨le_rfl, (hst.trans htr).le⟩ ⟨hst.le, htr.le⟩ hst
  have hς2 : ς t < ((E.symm j' : unitInterval) : ℝ) := by
    rw [← e2]; exact hς.mono ⟨hst.le, htr.le⟩ ⟨(hst.trans htr).le, le_rfl⟩ htr
  have hsub := inside_sub_collar d hd.1
  have hint := hin t ⟨hst.le, htr.le⟩
  have hc : a.pos t ∈ points d.collar := hsub (subset_closure hint.1)
  have hT : T + Real.log (E.symm j' : unitInterval) < T := by
    have := Real.log_neg (hi0.trans hij') hj1
    linarith
  refine ⟨L, g, n, _, T + Real.log (E.symm j' : unitInterval), H.ok, H.gd, H.fits, ?_, ?_, ?_, ?_,
    h7.trans (germ_ini (hi0.trans hς1))⟩
  · rw [H.win]; exact hc
  · exact (H.log hc).symm.trans hint.2
  · have := Real.log_lt_log (hi0.trans hς1) hς2
    linarith
  · intro q hq
    rw [H.win]
    exact hsub (subset_closure (H.before q (hq.trans_lt hT)))

end IGBlueprint.Lib.N29_12Fin
