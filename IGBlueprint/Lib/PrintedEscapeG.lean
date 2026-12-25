import IGBlueprint.Lib.PrintedEscapeH
import IGBlueprint.Lib.N46_1PlaneArm
import IGBlueprint.Lib.N46_1ArmSimple

/-!
# A followed ray does not stay in a compact set

If a ray from `u` stayed for all time in a compact set, on which `exp` is injective after some
time, then on a neighbourhood of that set the field would be the restriction of one plane field.
The ray would follow a line of that field, which goes to infinity. So the ray would converge,
against its maximality.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.PrintedEscape

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
open IGBlueprint.Lib.N29_12Fin IGBlueprint.Lib.N46_1

/-- A plane seed adds nothing to the field. -/
theorem sd_insertion {k : ℝ} (hk : flowing k) (l : Sheet) : l.insertion (sd k) = fun _ => 0 := by
  have hs : 0 < Real.sqrt k := Real.sqrt_pos.2 hk.1
  have h2 := Real.sq_sqrt hk.1.le
  have hA : (sd k).A = 0 := by
    show (2 - k + fullTurn * 0 / lam k + 2) * (π / Real.sqrt k) / fullTurn
      - (2 / Real.sqrt k - Real.sqrt k / 2) = 0
    have := Real.pi_pos.ne'
    unfold fullTurn
    field_simp
    rw [h2]; ring
  have hb : (sd k).b = 0 := rfl
  funext z
  unfold Sheet.insertion
  rw [hA, hb]; ring

/-- A path with the germ of a line of a good plane field follows that field. -/
theorem fl_line {k : ℝ} {hk : flowing k} {hG : PlaneGraph (sd k)}
    {F : WPField (sd k).r → PlaneRay} {φ : ℝ} {w : ℂ} {g : PlaneField}
    (hg : Gd hk hG F φ w g) (i : ℕ) {y : ℝ → ℂ} {t s : ℝ}
    (hgm : Germ (fun r => Complex.exp (y r)) (ln F φ (sk w i) g) t s) :
    Fl hk hG F φ w (sd k) (U := ⊤) g y t := by
  set x := Complex.exp (y t) with hx
  have hx0 : x ≠ 0 := Complex.exp_ne_zero _
  set N : Window := ballWin x ‖x‖ with hN
  set l : Sheet := ⟨0, fun z => y t + Complex.log (z / x)⟩ with hl
  have hslit : ∀ z ∈ points N, z / x ∈ Complex.slitPlane := by
    intro z hz
    rw [hN, points_ball, Metric.mem_ball, dist_eq_norm] at hz
    refine Or.inl ?_
    have h1 : ‖z / x - 1‖ < 1 := by
      rw [div_sub_one hx0, norm_div, div_lt_one (norm_pos_iff.2 hx0)]; exact hz
    have h2 := (Complex.abs_re_le_norm (z / x - 1)).trans_lt h1
    rw [Complex.sub_re, Complex.one_re, abs_lt] at h2
    linarith [h2.1]
  have hover : l.over N := by
    refine ⟨fun z hz => ?_, fun z hz => ?_⟩
    · exact ((differentiableAt_const _).add
        ((differentiableAt_id.div_const _).clog (hslit z hz))).differentiableWithinAt
    · show Complex.exp (y t + Complex.log (z / x)) = z - 0
      rw [Complex.exp_add, ← hx, Complex.exp_log (Complex.slitPlane_ne_zero (hslit z hz)),
        mul_div_cancel₀ _ hx0, sub_zero]
  have hxN : x ∈ points N := by
    rw [hN, points_ball]; exact Metric.mem_ball_self (norm_pos_iff.2 hx0)
  obtain ⟨L, hL, hxL, hEq⟩ := exists_lab (N := N) (l := l) rfl hover hxN hx0
  have hLU : L.ok (⊤ : Window) := hL.mono le_top
  have hlog : L.sh.log x = y t := by
    rw [← hEq hxL]
    show y t + Complex.log (x / x) = y t
    rw [div_self hx0, Complex.log_one, add_zero]
  have hf : Fits k (sd k) (U := ⊤) g L g := by
    show fieldCongr _ (L.sh.field L.win (sd k) g) _
    unfold Sheet.field
    rw [sd_insertion hk, N25_2.regular_zero, add_zero]
    exact fc_refl _ _
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 L.win.isOpen _ hxL
  obtain ⟨j, τ, τ', hτ, -, hgm', him⟩ := hg.cov i s ε hε
  change Germ (ln F φ (sk w i) g) _ s τ at hgm'
  change _ ⊆ Metric.ball (ln F φ (sk w i) g s) ε at him
  rw [hgm.pos] at him
  exact ⟨L, g, j, τ, τ', hLU, hg, hf, hxL, hlog, hτ, fun q hq => hball (him ⟨q, hq, rfl⟩),
    hgm.trans hgm'⟩

/-- Following does not depend on the parametrisation. -/
theorem fl_comp {k : ℝ} {hk : flowing k} {hG : PlaneGraph (sd k)}
    {F : WPField (sd k).r → PlaneRay} {φ : ℝ} {w : ℂ} {p : Seed} {U : Window} {h : Fld U}
    {u : ℝ → ℂ} {c : ℝ → ℝ} {t : ℝ} (hc : Continuous c) (hm : StrictMono c)
    (H : Fl hk hG F φ w p h u (c t)) : Fl hk hG F φ w p h (fun r => u (c r)) t := by
  obtain ⟨L, g, j, s, s', hL, hg, hf, hx, hlog, hs, hpast, ε, hε, σ, hσ0, hσ⟩ := H
  have hev : ∀ᶠ r in 𝓝 t, c r ∈ Ioo (c t - ε) (c t + ε) :=
    hc.continuousAt.eventually (Ioo_mem_nhds (by linarith) (by linarith))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have hmaps : MapsTo c (Icc (t - δ / 2) (t + δ / 2)) (Icc (c t - ε) (c t + ε)) := by
    intro r hr
    have h1 : dist r t < δ := by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1, hr.2]
    exact Ioo_subset_Icc_self (hball h1)
  refine ⟨L, g, j, s, s', hL, hg, hf, hx, hlog, hs, hpast, δ / 2, by linarith, fun r => σ (c r),
    hσ0, hσ.cont.comp hc.continuousOn hmaps, hσ.mono.comp (hm.strictMonoOn _) hmaps,
    fun r hr => hσ.pos (c r) (hmaps hr)⟩

/-- Two followings of one path along a line with local arcs agree. -/
theorem fol_unique {α β : ℝ → ℂ} {b : ℝ} {σ τ : ℝ → ℝ} (hβ : ∀ s, LocArc β s)
    (h1 : Fol α β 0 b σ) (h2 : Fol α β 0 b τ) (h0 : σ 0 = τ 0) : EqOn σ τ (Icc 0 b) := by
  have hcl : IsClosed ({r | σ r = τ r} ∩ Icc 0 b) := by
    have := (h1.cont.sub h2.cont).preimage_isClosed_of_isClosed isClosed_Icc
      (isClosed_singleton (x := (0 : ℝ)))
    convert this using 1
    ext r
    simp [sub_eq_zero, and_comm]
  refine fun r hr => IsClosed.Icc_subset_of_forall_mem_nhdsWithin (s := {r | σ r = τ r})
    hcl h0 (fun x hx => ?_) hr
  obtain ⟨hxe, hxI⟩ := hx
  replace hxe : σ x = τ x := hxe
  obtain ⟨d, hd, -, hinj⟩ := hβ (σ x)
  have hsub : Icc 0 b ∈ 𝓝[>] x :=
    mem_of_superset (Ioc_mem_nhdsGT hxI.2) fun z hz => ⟨hxI.1.trans hz.1.le, hz.2⟩
  have key : ∀ ρ : ℝ → ℝ, ContinuousOn ρ (Icc 0 b) → ρ x = σ x →
      ∀ᶠ z in 𝓝[>] x, ρ z ∈ Icc (σ x - d) (σ x + d) := by
    intro ρ hρ he
    have hct : Tendsto ρ (𝓝[>] x) (𝓝 (σ x)) := by
      rw [← he]
      exact (hρ x (Ico_subset_Icc_self hxI)).mono_left
        (nhdsWithin_le_iff.2 hsub)
    exact hct.eventually (Icc_mem_nhds (by linarith) (by linarith))
  filter_upwards [hsub, key σ h1.cont rfl, key τ h2.cont hxe.symm] with z hz hz1 hz2
  exact hinj hz1 hz2 ((h1.pos z hz).trans (h2.pos z hz).symm)

/-- A continuous path which avoids `0` has a continuous logarithm with a given value at `0`. -/
theorem exists_log_path {l : ℝ → ℂ} (hl : Continuous l) (h0 : ∀ s, l s ≠ 0) {c : ℂ}
    (hc : Complex.exp c = l 0) :
    ∃ y : ℝ → ℂ, Continuous y ∧ y 0 = c ∧ ∀ s, Complex.exp (y s) = l s := by
  set f : C(ℝ, {z : ℂ // z ≠ 0}) := ⟨fun s => ⟨l s, h0 s⟩, hl.subtype_mk _⟩ with hf
  obtain ⟨Y, ⟨hY0, hY⟩, -⟩ := Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts f 0 c
    (Subtype.ext hc)
  exact ⟨Y, Y.continuous, hY0, fun s => congrArg Subtype.val (congrFun hY s)⟩



end IGBlueprint.Lib.PrintedEscape
