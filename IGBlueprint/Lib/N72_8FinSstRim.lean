import IGBlueprint.Lib.N72_8FinSstRun
import IGBlueprint.Lib.N72_8FinSstPce

/-!
# Node 72.8, `RimStep`, proved

`rimStep`: the diameter of the half disc of `Near` is the old right side near the point which goes to the start of the lap. From `run_wall`, read in the chart of `Near` by `chart_step`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N72_8Fin.Sst

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N23_1 (radialCoverInv)
open IGBlueprint.Lib.N23_1Fin (coverInv_step)
open IGBlueprint.Lib.N72_3Fin (Fit T Good markedLaw markedWord banks shape)
open IGBlueprint.Lib.N72_3Fin.Lap
open IGBlueprint.Lib.N72_5Fin (WalkTests Full mE rec_old)
open IGBlueprint.Lib.N72_7Fin IGBlueprint.Lib.N72_7Fin.Abt
open IGBlueprint.Lib.N72_7Fin.Abf (mu)

variable {p : ConeProfile} {S : WalkTests} {x : DiskPair} {d : IGBlueprint.ConeCollision}

theorem cone_turn (w : ℂ) : coneProjection (dn (w + 2 * π)) = coneProjection (dn w) := by
  rw [cone_dn, cone_dn, mul_add, Complex.exp_add, show Complex.I * (2 * π) = 2 * π * Complex.I by ring, Complex.exp_two_pi_mul_I, mul_one]

theorem dn_eq {w : ℂ} (h : w ≠ 0) : dn w = pt (-w⁻¹) := by
  exact (N59_2Fin.exchange_eq (x := pt w) (fun e => h (OnePoint.coe_injective e))).trans (congrArg pt (Fnr.val_dn w))

/-- `RimStep` at one sample. -/
theorem rim_at (hG : Good p x.1) (hd : d.record p x) : ∃ v₀ < T p x.1, ∀ (v : ℝ≥0) (y ρ : ℝ) (f : SphereMap), v₀ < v → v < T p x.1 → Near p x v y ρ f →
    ∀ s ∈ Ioo (-(1 / 2) : ℝ) 0, f (realPt s) = d.lap.start → (x.1.rest v).tip (T p x.1 - v) = Complex.exp (Complex.I * ((y : ℂ) + ρ * mE (realPt s))) →
      ∃ δ > 0, ∃ ν : ℝ → ℝ, ContinuousOn ν (Ioo (s - δ) (s + δ)) ∧ StrictAntiOn ν (Ioo (s - δ) (s + δ)) ∧ MapsTo ν (Ioo (s - δ) (s + δ)) (Ioo 0 1) ∧
        (d.old .right).run (ν s) = d.lap.finish ∧ ∀ u ∈ Ioo (s - δ) (s + δ), coneProjection (f (realPt u)) = coneProjection ((d.old .right).run (ν u)) := by
  have hg := hG.sound.gen
  have hT : (0 : ℝ) < T p x.1 := hG.sound.pos
  obtain ⟨q, L⟩ := gm_loop hG
  have hW := (rec_old hG hd).1
  obtain ⟨a, hA, e⟩ := cut_right hG hW L
  obtain ⟨t₀, ht₀, hold⟩ := late_wall hG hW L hA
  have hwd : ∀ t ∈ Icc (0 : ℝ) 1, dn (wal d.old .right t) = (d.old .right).run t := fun t ht => dn_cu (cl_ne hG hW L (wal_mem t ht))
  have hv0 : (T p x.1 : ℝ) * t₀ < T p x.1 := by nlinarith [ht₀.2]
  refine ⟨⟨T p x.1 * t₀, mul_nonneg hT.le ht₀.1⟩, hv0, fun v y ρ f h1 h2 hN s hs e1 e2 => ?_⟩
  have hρ : 0 < ρ := hN.pos
  obtain ⟨y', -, e4, hf⟩ := chart_step hG hd h2 hN e1 e2
  have hs' : s ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) := ⟨hs.1, by linarith [hs.2]⟩
  have hyy : ∀ u ∈ Ioo (-(1 / 2) : ℝ) (1 / 2), yy y' ρ u = ((y' + ρ * (mu u).re : ℝ) : ℂ) := fun u hu => by
    unfold yy; rw [(mu_re hu).1]; push_cast; simp
  set α : ℝ := y' + ρ * (mu s).re with hα
  have hα1 := e4.trans (hyy s hs')
  -- the tip
  have hF : radialCoverInv x.1.W v α = gm p x.1 1 := by
    rw [← hα1, ← coverInv_step hg h2.le (by simp), ← em_zero hG]
    unfold N72_3Fin.Lap.em; rw [mul_zero, add_zero]
  have him : 0 < (gm p x.1 1).im := by
    rw [← hF, ← hyy s hs']; exact (hf s (by simp)).1
  have ha1 : a < 1 := lt_of_le_of_ne hA.mem.2 fun h3 => by
    have h4 := hA.one
    rw [← h3, e] at h4
    rw [L.fin, h4, zero_add, show (2 * π : ℂ) = ((2 * π : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_im] at him
    exact lt_irrefl _ him
  have hF' : t₀ ≤ (v : ℝ) / T p x.1 := by
    rw [le_div_iff₀ hT, mul_comm]; exact le_of_lt (NNReal.coe_lt_coe.2 h1)
  obtain ⟨η, hη, ν, n1, n2, n3, n4, n5⟩ := run_wall hG hW L hA ha1 e hold h2 hF' hα1 hF him
  -- back to the diameter
  have hyc : ContinuousOn (fun u : ℝ => y' + ρ * (mu u).re) (Ioo (-(1 / 2) : ℝ) (1 / 2)) :=
    continuousOn_const.add (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn
      ((N72_7Fin.Abf.mu_cont).comp Complex.continuous_ofReal.continuousOn fun u _ => by simp)))
  have hev : ∀ᶠ u : ℝ in 𝓝 s, u ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) ∧ y' + ρ * (mu u).re ∈ Ioo (α - η) (α + η) :=
    Filter.Eventually.and (Ioo_mem_nhds hs'.1 hs'.2) ((hyc.continuousAt (Ioo_mem_nhds hs'.1 hs'.2)).eventually (Ioo_mem_nhds (show α - η < α by linarith) (show α < α + η by linarith)))
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff_ball.1 hev
  rw [Real.ball_eq_Ioo] at hb
  refine ⟨δ, hδ, fun u => ν (y' + ρ * (mu u).re), n1.comp (hyc.mono fun u hu => (hb u hu).1) fun u hu => (hb u hu).2, fun u hu w hw huw => ?_, fun u hu => n3 (hb u hu).2, ?_, fun u hu => ?_⟩
  · refine n2 (hb u hu).2 (hb w hw).2 ?_
    have := mu_mono (hb u hu).1 (hb w hw).1 huw
    simp only at this
    nlinarith
  · show (d.old .right).run (ν α) = _
    rw [n4, ← hwd a ⟨hA.mem.1.le, hA.mem.2⟩, e, (lap_start hd).2]
    show _ = d.embed (pt ((-1 : ℝ) : ℂ))
    rw [Fnr.emb_pt hG hd (by simp)]
    have h3 := em_int (θ := x.1.W) (T := T p x.1) hg 0 (-1)
    rw [em_zero hG, L.fin] at h3
    push_cast at h3 ⊢
    rw [zero_add] at h3
    rw [h3]; exact congrArg dn (by ring)
  · have h3 := n3 (hb u hu).2
    show coneProjection (f (pt (u : ℂ))) = _
    rw [(hf u (by simp)).2]
    rw [← dn_eq (fun h4 => by have := (hf u (by simp)).1; rw [h4] at this; exact lt_irrefl (0 : ℝ) this)]
    rw [hyy u (hb u hu).1, n5 _ (hb u hu).2, cone_turn, hwd _ ⟨h3.1.le, h3.2.le⟩]

/-- **The diameter is the old right side** near the start of the lap. -/
theorem rimStep : RimStep := by
  intro p hp hc S hS
  filter_upwards [N72_3Fin.pairStep p hp _ (N72_3Fin.ae_good N72_3Fin.used72 hp)] with x hG hf hs d hd
  obtain ⟨v₀, h1, h2⟩ := rim_at (hG hf) hd.rcd
  exact ⟨v₀, h1, fun v y ρ f hv hvT hN s hs' e1 e2 => h2 v y ρ f hv hvT hN s hs' e1 (by rw [e2]; norm_cast)⟩

end IGBlueprint.Lib.N72_8Fin.Sst
