import IGBlueprint.Lib.N46_3FinRdXAbs
import IGBlueprint.Lib.N46_3FinRdXArm
import IGBlueprint.Lib.N46_3FinRdXPas
import IGBlueprint.Lib.N46_3FinGdXArc

/-!
# Node 46.3, `ReadStep`: one offset for the whole arm

`nrm_ex`: the secants of a simple path to the right, principal far out. **`arm_ae`**: with these secants an arm has the heights of a flow line at every
positive time, with one offset.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped Real

namespace IGBlueprint.Lib.N46_3Fin.RdX

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_12Fin
open IGBlueprint.Lib.N29_1 (connected_turn_constant)
open IGBlueprint.Lib.N66_1Fin (reoff)

/-- **The secants of a simple path to the right**, principal far out. -/
theorem nrm_ex {f : ℝ → ℂ} (hf : Continuous f) (hi : InjOn f (Ioi 0)) (hr : Tendsto (Complex.re ∘ f) atTop atTop) :
    ∃ a : ℝ → ℝ → ℝ, liftedSecants (Ioi 0) f a ∧ ∀ s > 0, ∀ᶠ r in atTop, a s r = (f r - f s).arg := by
  let D : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ p.1 < p.2}
  let B : ℝ × ℝ → ℂ := fun p => f p.2 - f p.1
  have hDo : IsOpen D := (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_fst continuous_snd)
  have hDc : Convex ℝ D := by
    have h1 : Convex ℝ {p : ℝ × ℝ | 0 < p.1} := convex_halfSpace_gt (LinearMap.fst ℝ ℝ ℝ).isLinear 0
    have h2 : Convex ℝ {p : ℝ × ℝ | 0 < p.2 - p.1} := convex_halfSpace_gt (LinearMap.snd ℝ ℝ ℝ - LinearMap.fst ℝ ℝ ℝ).isLinear 0
    have h3 := h1.inter h2
    have e : D = {p : ℝ × ℝ | 0 < p.1} ∩ {p : ℝ × ℝ | 0 < p.2 - p.1} := by
      ext p; exact and_congr Iff.rfl sub_pos.symm
    rw [e]; exact h3
  have : ContractibleSpace D := hDc.contractibleSpace ⟨(1, 2), by norm_num [D]⟩
  have hBc : Continuous B := (hf.comp continuous_snd).sub (hf.comp continuous_fst)
  have hne : ∀ p ∈ D, B p ≠ 0 := fun p hp => sub_ne_zero.2 fun e => hp.2.ne' (hi (hp.1.trans hp.2) hp.1 e)
  obtain ⟨L, hL, hLexp⟩ := Complex.exists_continuousOn_eqOn_exp_comp
    (U := D) (show SimplyConnectedSpace D from inferInstance) hDo hBc.continuousOn (by
      rintro ⟨p, hp, h⟩
      exact hne p hp h)
  let G : Set (ℝ × ℝ) := {p ∈ D | 0 < (B p).re}
  let d : ℝ × ℝ → ℝ := fun p => (L p).im - (B p).arg
  have hd : ContinuousOn d G :=
    (Complex.continuous_im.comp_continuousOn (hL.mono inter_subset_left)).sub
      (Complex.continuousOn_arg.comp hBc.continuousOn fun p hp => Complex.mem_slitPlane_iff.2 (Or.inl hp.2))
  have hint : ∀ p ∈ G, ∃ j : ℤ, d p = j * fullTurn := by
    intro p hp
    have heq : Complex.exp (L p) = Complex.exp (Complex.log (B p)) := (hLexp hp.1).trans (Complex.exp_log (hne p hp.1)).symm
    obtain ⟨j, hj⟩ := Complex.exp_eq_exp_iff_exists_int.1 heq
    refine ⟨j, ?_⟩
    have him := congrArg Complex.im hj
    simp [Complex.mul_im, Complex.log_im] at him
    simp only [d, fullTurn]
    linarith
  have low (t : ℝ) : ∃ m : ℝ, Ioc 0 t ×ˢ Ioi m ⊆ G := by
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := 0) (b := t)).image (Complex.continuous_re.comp hf) |>.bddAbove
    obtain ⟨m, hm⟩ := eventually_atTop.1 (hr.eventually (eventually_gt_atTop M))
    refine ⟨max m t, fun p hp => ?_⟩
    have h1 : m < p.2 := (le_max_left _ _).trans_lt hp.2
    have h2 : t < p.2 := (le_max_right _ _).trans_lt hp.2
    have h3 : (f p.1).re < (f p.2).re := (hM ⟨p.1, ⟨hp.1.1.le, hp.1.2⟩, rfl⟩).trans_lt (hm p.2 h1.le)
    exact ⟨⟨hp.1.1, hp.1.2.trans_lt h2⟩, by simpa [B, Complex.sub_re] using sub_pos.2 h3⟩
  obtain ⟨m₀, hm₀⟩ := low 1
  let p₀ : ℝ × ℝ := (1, m₀ + 1)
  have hp₀ : p₀ ∈ Ioc 0 1 ×ˢ Ioi m₀ := ⟨⟨one_pos, le_rfl⟩, by change m₀ < m₀ + 1; linarith⟩
  let a : ℝ → ℝ → ℝ := fun s t => (L (s, t)).im - d p₀
  have hpre : ∀ t m : ℝ, IsPreconnected (Ioc 0 t ×ˢ Ioi m : Set (ℝ × ℝ)) := fun t m => isPreconnected_Ioc.prod isPreconnected_Ioi
  have hnormalize (s : ℝ) (hs : s > 0) : ∀ᶠ r in atTop, a s r = (f r - f s).arg := by
    obtain ⟨m, hm⟩ := low (max s 1)
    filter_upwards [eventually_gt_atTop m, eventually_gt_atTop m₀] with r h1 h2
    have h3 : d (s, r) = d (1, r) := connected_turn_constant (hpre _ _) (hd.mono hm) (fun p hp => hint p (hm hp))
      ⟨⟨hs, le_max_left _ _⟩, h1⟩ ⟨⟨one_pos, le_max_right _ _⟩, h1⟩
    have h4 : d (1, r) = d p₀ := connected_turn_constant (hpre _ _) (hd.mono hm₀) (fun p hp => hint p (hm₀ hp)) ⟨⟨one_pos, le_rfl⟩, h2⟩ hp₀
    have h := h3.trans h4
    change (L (s, r)).im - (f r - f s).arg = d p₀ at h
    change (L (s, r)).im - d p₀ = (f r - f s).arg
    linarith
  obtain ⟨j, hj⟩ := hint p₀ (hm₀ hp₀)
  have hsub : ∀ p ∈ secantDomain (Ioi (0:ℝ)), p ∈ D := fun p hp => ⟨hp.1, hp.2.2⟩
  refine ⟨a, ⟨?_, fun p hp => ?_⟩, hnormalize⟩
  · exact ((Complex.continuous_im.comp_continuousOn hL).sub continuousOn_const).mono hsub
  · have h1 : ArgOf (L p).im (B p) := by
      have h2 := hLexp (hsub p hp)
      have h3 : Complex.exp (L p) = B p := h2
      rw [← h3]
      refine ⟨Complex.exp_ne_zero _, ?_⟩
      unfold cis
      rw [Complex.norm_exp, Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]
    show ArgOf ((L p).im - d p₀) (B p)
    rw [show (L p).im - d p₀ = (L p).im + (-j : ℤ) * fullTurn by rw [hj]; push_cast; ring]
    exact (N29_1.argOf_add_int_mul (-j)).2 h1

/-- The passage of an arm in the logarithmic plane. -/
def psg (a : OffRay) (α : ℝ → ℝ → ℝ) (o : ℝ) : Passage := ⟨Ioi 0, a.u, α, o⟩

theorem psg_arc {a : OffRay} {α : ℝ → ℝ → ℝ} {o : ℝ} (hc : Continuous a.u) (hα : liftedSecants (Ioi 0) a.u α) {t : ℝ} (ht : 0 < t) (h : Lnj a.u t) :
    (psg a α o).localArc t := by
  obtain ⟨d, hd, hi⟩ := h
  have hm : 0 < min d (t / 2) := lt_min hd (by linarith)
  have hs : Icc (t - min d (t / 2)) (t + min d (t / 2)) ⊆ Ioi 0 := fun x hx => by
    have h1 := hx.1; have h2 := min_le_right d (t / 2)
    show 0 < x; linarith
  have hs' : Icc (t - min d (t / 2)) (t + min d (t / 2)) ⊆ Icc (t - d) (t + d) :=
    Icc_subset_Icc (by linarith [min_le_left d (t / 2)]) (by linarith [min_le_left d (t / 2)])
  exact ⟨_, hm, hs, hc.continuousOn, hi.mono hs', hα.1.mono fun q hq => ⟨hs hq.1, hs hq.2.1, hq.2.2⟩, fun q hq => hα.2 q ⟨hs hq.1, hs hq.2.1, hq.2.2⟩⟩

/-- **The heights of an arm, with one offset.** -/
theorem arm_ae {p : Seed} (hp : p.good) (hq : p.q < 4) (u : ℂ) (v : ℝ) : ∀ᵐ g ∂wpField p.r,
    (∀ s > 0, (regularStart p g.rep u v).passage.localArc s) ∧
    ∀ α, liftedSecants (Ioi 0) (regularStart p g.rep u v).u α → ∃ n : ℤ, ∀ t > 0,
      Lbk p g.rep (psg (regularStart p g.rep u v) α (-v + n * (2 * π * chi p.q))) t := by
  have hf := flowing_of hp hq
  have hr := N21_2.seed_r_pos hp
  obtain ⟨hG, ⟨F, hF⟩, -⟩ := graph28_3 frozen27_5 IGBlueprint.Lib.N28_2Proof.n28_2 hf
  have hσ : (sd p.q).σ ≠ 0 := σ_ne (good hf) hq
  have hv : v / (sd p.q).σ * (sd p.q).σ = v := div_mul_cancel₀ v hσ
  set φ := v / (sd p.q).σ with hφ
  have h1 := ae_gh frozen27_3 frozen27_5 IGBlueprint.Lib.N28_2Proof.n28_2 hp hf (fits_conic hp) hG hF φ (Complex.exp u)
  have h2 := ae_lift hf hp (fits_conic hp) ((ae_gd frozen27_3 frozen27_5 IGBlueprint.Lib.N28_2Proof.n28_2 hf hG hF φ (Complex.exp u)).and (ae_sea hf hF φ))
  have h3 := (part_one frozen27_3 frozen27_5 IGBlueprint.Lib.N28_2Proof.n28_2 hp hq (fits_conic hp) (u := u) v trivial).2
  rw [N28_3.plane_background_law hp] at h1 h2
  simp only [N28_3.plane_background_law hp] at h3
  have m := (N21_2.measurable_rep hr).aemeasurable (μ := wpField p.r)
  filter_upwards [ae_of_ae_map m h1, ae_of_ae_map m h2, ae_of_ae_map m h3] with g g1 g2 g3'
  have g3 := g3'.1
  rw [start_rep hr]
  set a := offGraph (.plane p.r) p u v g.rep with ha
  have hl : ∀ s > 0, a.passage.localArc s := g3.1.2.2.2.1
  refine ⟨hl, fun α hα => ?_⟩
  refine off_const (b := psg a α 0) (v := -v) (P := 2 * π * chi p.q) fun t ht => ?_
  have h4 := arm_lbk (b := psg a α 0) (fl_of_cont hv g1 g3 ht) g2 (psg_arc g3.1.1 hα ht (lnj_of (hl t ht)))
  rwa [neg_mul, hv] at h4

end IGBlueprint.Lib.N46_3Fin.RdX
