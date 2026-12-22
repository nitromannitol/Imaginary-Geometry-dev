import IGBlueprint.Lib.N40_3FinPerFrs
import IGBlueprint.Lib.N40_3FinWall
import IGBlueprint.Lib.N29_12FinRuleC
import IGBlueprint.Lib.N27_5Closed

/-!
# Node 40.3: the origin ray is a strand at every time

`base_fl`: almost surely the origin ray of the cone follows at every time an ordinary flow line. For `ρ < avoid q` this is node
28.2. For `avoid q ≤ ρ` the origin ray is simple, hence fresh at all times, and its arcs are represented given the field
(`ConicHitsQ`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N40_3Per
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
open IGBlueprint.Lib.N29_12Fin
open IGBlueprint.Lib.N40_3Fin
open IGBlueprint.Lib.N27_5Fin (HitsK ConicHitsQ)
open IGBlueprint.Lib.N43_1Fin (Pair Basis ratW ratW_basis)
open IGBlueprint.Lib.N40_2Rep (planeVersion_spec)

variable {p : Seed} {F : WPField (sd p.q).r → PlaneRay} {hk : flowing p.q} {hG : PlaneGraph (sd p.q)}

/-- A hit for an angle is a hit for the shifted field. -/
theorem hits_shift {ι : Type} {s : Seed} {c : ℝ} {q : ℕ → ℂ} {w : ι → Window × Window} {L : Lab} {f : Fld L.win}
    {O : Set ℂ} {A : Curve} (h : HitsK s c q w f O (points L.win) A) : HitsK s 0 q w (shift f c) O (points L.win) A := by
  obtain ⟨j, l, h1, h2, h3⟩ := h
  refine ⟨j, l, h1, h2, ?_⟩
  rwa [N29_12Fin.restrict_shift (subset_closure.trans h2), cl_shift]

/-- **The origin ray is a strand.** -/
theorem base_fl (hp : p.good) (hF : PlaneVersion (sd p.q) F) (θ : ℝ) (w₀ : ℂ) :
    ∀ᵐ x ∂wpField p.r, ∀ t, Fl (U := ⊤) hk hG F θ w₀ p x.rep (wl p θ x.rep) t := by
  have hq : p.q < 4 := hk.2
  have hΦ := planeVersion_spec hp hq
  choose S hS using fun α => exists_wall hp hq α
  rcases lt_or_ge p.ρ (avoid p.q) with hav | hav
  · have h1 := of_plaw hp (ae_conic_fl frozen27_3 frozen27_5 @N28_2Proof.n28_2 hp hk hG hF hΦ (fun α => (hS α).1) hav w₀ θ 0)
    filter_upwards [h1, ae_wl hp hq hS θ] with x a1 a2 t
    have h2 := a1 t
    rw [Int.cast_zero, zero_mul, zero_div, add_zero] at h2
    rw [a2.1]; exact h2
  have hprob := isProb_plaw hp
  have hw := ratW_basis (points (⊤ : Window))
  have hc : ConicHitsQ p.q := N27_5Fin.conicHitsQ_of hk (N27_5Fin.exitHits hk (N27_5Closed.shortHelpers hk))
  have h1 := ae_all_iff.2 fun L : {L : Lab // L.ok ⊤} =>
    hc (plaw p) (.plane p.r) p θ id (S θ) L.1.win L.1.sh hprob ⟨hp, rfl, fits_conic hp, ⟨aemeasurable_id, Measure.map_id⟩,
      (hS θ).1.sample, L.2.le, L.2.over⟩ ⊤ rs (ratW (points (⊤ : Window))) le_top rs_denseList hw 0 θ (by
        show -θ * p.σ - (0 : ℤ) * p.r = -θ * p.σ
        simp)
  filter_upwards [of_plaw hp h1, ae_conic_cl hp hk hG hF θ w₀ hw, ae_wl hp hq hS θ, of_plaw hp (hS θ).1.seq,
    of_plaw hp (ae_con hp hq hΦ θ), of_plaw hp (ae_con_inj hp hq hΦ hav θ)] with x a1 a2 a3 ⟨i, a4⟩ a5 a6 t
  set u := wl p θ x.rep with hu
  set a := Passage.fromRay ⊤ 0 (S θ x.rep) p θ 0 with ha
  have hex : ex u = pos (con (planeVersion p) θ x.rep) 0 := by rw [a3.1, lf_eq a5 a4, ← prj_zero, prj_line a5]
  have hpos : a.pos = ex u := by rw [hex, ha, a4]; exact funext a5.pos_eq
  have hI : a.I = univ := by rw [ha, a4]; exact a5.dom
  have hinj : Function.Injective (ex u) := by
    rw [hex]; intro s t h
    exact a6 (by simpa [pos] using h)
  have hcu : Continuous u := a3.2.cont
  have hce : Continuous (ex u) := Complex.continuous_exp.comp hcu
  obtain ⟨L, hL, hx, hlog⟩ := lab_at (u t)
  obtain ⟨δ, hδ, h6⟩ := Metric.eventually_nhds_iff.1 (N29_12Fin.log_near hcu.continuousAt rfl hL.over hx hlog)
  have h7 : ∀ y, t - δ < y → y < t + δ → Complex.exp (u y) ∈ points L.win ∧ L.sh.log (Complex.exp (u y)) = u y := fun y y1 y2 =>
    h6 (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show t - δ / 2 < t by linarith)
  obtain ⟨v, hv1, hv2⟩ := exists_rat_btwn (show t < t + δ / 2 by linarith)
  have hrv : (r : ℝ) < v := hr2.trans hv1
  have hK : IsClosed (ex u '' Icc t v) := (isCompact_Icc.image hce).isClosed
  have hrK : ex u r ∈ (ex u '' Icc t v)ᶜ := by
    rintro ⟨y, hy, he⟩
    exact absurd (hinj he) (hr2.trans_le hy.1).ne'
  have hfr : a.freshInterval r v := ⟨hrv, by rw [hI]; exact subset_univ _, fun s _ => by
    rw [ha, a4]
    refine a5.fresh_iff.2 (fr_of_ridge (a5.ridge 0) (a5.ne_seed s) fun r hr h => hr.ne (a6 ?_))
    simpa [pos] using h⟩
  have hh := a1 ⟨L, hL⟩ (ratC L.q) L.ρ (by rw [L.points_win]) (t - δ / 2) (t + δ / 2) (by linarith)
    (by change _ ⊆ a.I; rw [hI]; exact subset_univ _) (by
      change a.pos '' _ ⊆ _
      rw [hpos, ← L.points_win]
      rintro _ ⟨y, hy, rfl⟩
      exact (h7 y (by linarith [hy.1]) (by linarith [hy.2])).1) (fun s hs => by
      show L.sh.log (Ray.atPoint ⊤ 0 (S θ x.rep) s) = deck 0 (Ray.logPath (around ⊤ 0) (S θ x.rep) s)
      have h2 : Ray.atPoint ⊤ 0 (S θ x.rep) s = Complex.exp (u s) := by
        have h3 := congrFun hex s
        rw [a4, N29_1.atPoint_sequence (logProps a5).toTipProps]
        exact (add_zero _).symm.trans h3.symm
      rw [h2, (h7 s (by linarith [hs.1]) (by linarith [hs.2])).2, a3.1, N29_1.around_top_zero]; rfl)
    r v hr1 hv2 hfr (ex u '' Icc t v)ᶜ (points L.win) hK.isOpen_compl L.win.isOpen (by change a.pos r ∈ _; rw [hpos]; exact hrK)
    (by
      change a.pos '' _ ⊆ _
      rw [hpos]
      rintro _ ⟨y, hy, rfl⟩
      exact (h7 y (by linarith [hy.1]) (by linarith [hy.2])).1) (by rw [L.points_win])
  change HitsK (sd p.q) (θ * (sd p.q).σ) rs (ratW (points (⊤ : Window))) (L.sh.field L.win p x.rep) (ex u '' Icc t v)ᶜ (points L.win)
    (arc a.pos r v) at hh
  rw [hpos] at hh
  exact fl_at_hits hw a2 ⟨hr2, hv1⟩ hL hce.continuousOn hinj.injOn
    (fun y hy => (h7 y (by linarith [hy.1]) (by linarith [hy.2])).2) Subset.rfl (O := (ex u '' Icc (t : ℝ) v)ᶜ)
    (fun y hy h => h ⟨y, hy, rfl⟩) (hits_shift hh)

end IGBlueprint.Lib.N40_3Per
