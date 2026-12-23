import IGBlueprint.Lib.N53_1FinWExt
import IGBlueprint.Lib.N53_1FinWRun
import IGBlueprint.Lib.N53_1FinHEnd
import IGBlueprint.Lib.N29_13FinGrw

/-!
# Node 53.1, landing of the arms: the regular ray between its two walls

`arm_lands`: almost surely the regular ray of the height of one wall, started in the band, follows this wall from some time on.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N53_1Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
  IGBlueprint.Lib.N29_12Fin IGBlueprint.Lib.N29_13Fin
open IGBlueprint.Lib.N40_3Fin (exists_wall of_plaw)
open IGBlueprint.Lib.N40_2Rep (sector_q_lt planeVersion_spec)
open IGBlueprint.Lib.N40_4Fin (LineP ae_origin_line)

variable {p : Seed} {K : ℝ}

/-- The change of the clock. -/
theorem Tl.exp {x f : ℝ → ℂ} {t : ℝ} {σ : ℝ → ℝ} (h : Tl (x ∘ Real.exp) f t σ) : Tl x f (Real.exp t) (σ ∘ Real.log) := by
  have h0 : ∀ s ≥ Real.exp t, 0 < s := fun s hs => (Real.exp_pos t).trans_le hs
  have hm : MapsTo Real.log (Ici (Real.exp t)) (Ici t) := fun s hs => (Real.le_log_iff_exp_le (h0 s hs)).2 hs
  refine ⟨h.cont.comp (Real.continuousOn_log.mono fun s hs => (h0 s hs).ne') hm, fun x hx y hy hxy => h.mono (hm hx) (hm hy) (Real.log_lt_log (h0 x hx) hxy),
    h.top.comp Real.tendsto_log_atTop, fun s hs => ?_⟩
  have := h.eq (Real.log s) (hm hs)
  rwa [Function.comp_apply, Real.exp_log (h0 s hs)] at this

/-- The regular ray in the exponential clock. -/
theorem run_of_cont {hk : flowing p.q} {hG : PlaneGraph (sd p.q)} {F : WPField (sd p.q).r → PlaneRay} {φ v : ℝ} {w u : ℂ} {H : PlaneField}
    (hv : φ * (sd p.q).σ = v) (hh : Gh hk hG F φ w H) {a : OffRay} (ha : a.continuation p u v H) : Run hk hG F φ w H u (a.u ∘ Real.exp) := by
  have hc : Continuous a.u := ha.1.1
  refine ⟨hc.comp Real.continuous_exp, ?_, fun s => Fl.comp Real.continuous_exp Real.exp_strictMono (fl_of_cont hv hh ha (Real.exp_pos s)), fun x hx ht => ?_⟩
  · have h1 := (hc.tendsto 0).comp Real.tendsto_exp_atBot
    rwa [ha.1.2.1 0 le_rfl] at h1
  · refine ha.1.2.2.2.2 x ⟨trivial, hx⟩ ?_
    refine (ht.comp Real.tendsto_log_atTop).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    show Complex.exp (a.u (Real.exp (Real.log t))) = _
    rw [Real.exp_log ht]; rfl

/-- **The regular ray of the height of a wall lands on this wall.** -/
theorem arm_lands (hp : p.sector K) {θ θ' : ℝ} (e : Side) (hD : θ' - θ = -e.sign * π) (u : ℂ) :
    ∀ᵐ h ∂wpField p.r, Bdp (ln p θ h.rep 0).pos (ln p θ' h.rep 0).pos e →
      (∀ U, IsComp (sd1 (ln p θ h.rep 0).pos e ∩ sd1 (ln p θ' h.rep 0).pos e.opp) U → IsCompact (closure U)) →
      ∀ m : ℤ, deck m u ∈ sd1 (ln p θ h.rep 0).pos e ∩ sd1 (ln p θ' h.rep 0).pos e.opp →
        ∃ t ≥ 0, ∃ σ, Tl (offGraph (.plane p.r) p (deck m u) (θ * p.σ) h.rep).u (ln p θ h.rep 0).pos t σ := by
  have hg := hp.2.2.1
  have hq := sector_q_lt hp
  have hk : flowing p.q := flowing_of hg hq
  obtain ⟨hG, ⟨F, hF⟩, -⟩ := graph28_3 (@N27_5Closed.n27_5) N28_2Proof.n28_2 hk
  choose S hS using fun α => exists_wall hg hq α
  have hΦ := planeVersion_spec hg hq
  have hS' := fun α => (hS α).1
  have h1 := fun m : ℤ => (part_one frozen27_3 (@N27_5Closed.n27_5) N28_2Proof.n28_2 hg hq (fits_conic hg) (u := deck m u) (θ * p.σ) trivial).2
  have h2 := ae_gh frozen27_3 (@N27_5Closed.n27_5) N28_2Proof.n28_2 hg hk (fits_conic hg) hG hF θ (Complex.exp u)
  filter_upwards [of_plaw hg (ae_all_iff.2 h1), of_plaw hg h2, of_plaw hg (ae_jnt hg hk hG hΦ hS' θ (Complex.exp u) θ θ' 0 0),
    of_plaw hg (ae_rcv hk hG θ (Complex.exp u) hg hF hS'), of_plaw hg (ae_unb hk hG θ (Complex.exp u) hg hF hS'),
    (hS θ).2, (hS θ').2, ae_origin_line hp θ, ae_origin_line hp θ'] with h b1 b2 b3 b4 b5 b6 b7 b8 b9 hB hC m hm
  set X := offGraph (.plane p.r) p (deck m u) (θ * p.σ) h.rep with hX
  have R := run_of_cont (φ := θ) rfl b2 (b1 m).1
  have la : LineP (ln p θ h.rep 0) := ln_line b8.1 0
  have lb : LineP (ln p θ' h.rep 0) := ln_line b9.1 0
  have ma : Ml p S h.rep θ 0 = (ln p θ h.rep 0).project 0 := by
    show (Passage.logLine (around ⊤ 0) (S θ h.rep) p θ 0).project 0 = _
    rw [N29_1.around_top_zero, b6]; rfl
  have mb : Ml p S h.rep θ' 0 = (ln p θ' h.rep 0).project 0 := by
    show (Passage.logLine (around ⊤ 0) (S θ' h.rep) p θ' 0).project 0 = _
    rw [N29_1.around_top_zero, b7]; rfl
  have fa : lf p S h.rep θ 0 = (ln p θ h.rep 0).pos := by unfold lf; rw [b6]; rfl
  have fb : lf p S h.rep θ' 0 = (ln p θ' h.rep 0).pos := by unfold lf; rw [b7]; rfl
  have hoff : ∀ α, (ln p α h.rep 0).offset = -α * p.σ := fun α => by
    show -α * p.σ - ((0 : ℤ) : ℝ) * p.r = _
    simp
  have hP : period p.q = 2 * π * p.σ := rfl
  have W : Wlk p.q (ln p θ h.rep 0) (ln p θ' h.rep 0) e (X.u ∘ Real.exp) := by
    refine ⟨hk, la, lb, hB, R.cont, (b4 _ _ R).arc, fun t => ?_⟩
    obtain ⟨c, v, J⟩ := b3 _ t (R.fl t)
    refine ⟨c, v, J.path, by rw [J.off, hoff], ?_, J.fresh.2.1.1, J.germ, fun s hs => ?_, fun s hs => ?_⟩
    · rw [J.off, hoff, hP]
      linear_combination p.σ * hD
    · rw [← ma]; exact J.one s (by rw [fa]; exact hs)
    · rw [← mb]; exact J.two s (by rw [fb]; exact hs)
  obtain ⟨t, σ, T⟩ := W.land hm R.bot hC (b5 _ _ R)
  exact ⟨_, (Real.exp_pos t).le, _, Tl.exp T⟩

end IGBlueprint.Lib.N53_1Fin
