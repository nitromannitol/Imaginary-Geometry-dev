import IGBlueprint.Lib.N72_8FinWryCor
import IGBlueprint.Lib.N72_8FinWryHgt
import IGBlueprint.Lib.N72_8FinWryPar

/-!
# Node 72.8: `ChartRay`

**A listed ray of a field `g`, seen in a random chart which is independent of `g`, is a listed ray of the field `h` of the image.** The constant of the field goes into the angle
(`Wry.ray_height`), the event of the chart into a total family of charts, and the rest is `Wry.cov_rand`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_8Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N43_2Fin (Xr Lv)
open IGBlueprint.Lib.N28_4Fin (Germ)

theorem chartRay : ChartRay := by
  intro k hk θ θ₀ b b₀ hb hb₀ z z₀ hz hz₀ Ω X _ _ P _ ρ g h hρ hg hh hi hgl hhl c r V E F A hr hc hV mE hF hE hrel
  rcases E.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact Eventually.of_forall fun ω hω => absurd hω (notMem_empty _)
  let e : X → X := fun x => if x ∈ E then x else x₀
  have he : Measurable e := Measurable.ite mE measurable_id measurable_const
  have heE : ∀ x, e x ∈ E := fun x => by
    by_cases hx : x ∈ E
    · rw [show e x = x from ite_eq_left hx]; exact hx
    · rw [show e x = x₀ from ite_eq_right hx]; exact hx₀
  set u : ℝ := (θ₀ - θ) * chi k with hu
  have hb' := N43_3Fin.valid_height hb₀ u
  have hsm : Measurable fun f : HField => shift f u := N25_2.measurable_add_fld _
  have hhl' : P.map (fun ω => shift (h ω) u) ≪ (b₀.withHeight u).law := by
    have h1 := hhl.map hsm
    rwa [N42_4Fin.law_height hb₀ u, AEMeasurable.map_map_of_aemeasurable hsm.aemeasurable hh] at h1
  have hz₀H : ∀ j, z₀ j ∈ H := fun j => hz₀.1 (mem_range_self j)
  have hzH : ∀ i, z i ∈ H := fun i => hz.1 (mem_range_self i)
  have h1 := ae_all_iff.2 fun s : ℚ => ae_all_iff.2 fun hs : (s : ℝ) < r =>
    Wry.cov_rand (F := fun x => F (e x)) (A := fun x => A (e x)) hk hb hb' θ hz hz₀ hρ hg (hsm.comp_aemeasurable hh)
      hi hgl hhl' hr hc hV (fun w hw => (hF w hw).comp he) (fun x => hE _ (heE x)) (r₁ := s) (r₂ := (s + r) / 2) (by linarith) (by linarith)
  have h2 := ae_of_ae_map hh (hhl.ae_le (ae_all_iff.2 fun j => Wry.ray_height hk hb₀ (hz₀H j) θ θ₀))
  have h3 := ae_of_ae_map hg (hgl.ae_le (ae_all_iff.2 fun i => N43_2Fin.ae_fine_half (θ := θ) hk hb (hzH i)))
  have h4 := ae_of_ae_map (hsm.comp_aemeasurable hh) (hhl'.ae_le (ae_all_iff.2 fun j => N43_2Fin.ae_fine_half (θ := θ) hk hb' (hz₀H j)))
  filter_upwards [hrel, h1, h2, h3, h4] with ω k0 k1 k2 k3 k4 hω i τ hτ hτB
  have ee : e (ρ ω) = ρ ω := ite_eq_left hω
  obtain ⟨s, s1, s2⟩ := exists_rat_btwn (mem_ball.1 hτB)
  have hp := N43_2Fin.path_of_fine (k3 i)
  have hn : ∀ᶠ t in 𝓝 τ, t ∈ Lv k θ b (z i) (g ω) ∧ Xr k θ b (z i) (g ω) t ∈ ball c s :=
    Filter.inter_mem (hp.op.mem_nhds hτ) ((hp.cont.continuousAt (hp.op.mem_nhds hτ)).preimage_mem_nhds (isOpen_ball.mem_nhds (mem_ball.2 s1)))
  obtain ⟨ε, hε, h5⟩ := Metric.eventually_nhds_iff.1 hn
  obtain ⟨p, p1, p2⟩ := exists_rat_btwn (show τ - ε < τ by linarith)
  obtain ⟨q, q1, q2⟩ := exists_rat_btwn (show τ < τ + ε by linarith)
  have h6 : ∀ t : ℝ, (p : ℝ) ≤ t → t ≤ q → t ∈ Lv k θ b (z i) (g ω) ∧ Xr k θ b (z i) (g ω) t ∈ ball c s := fun t t1 t2 =>
    h5 (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
  have hpq : p < q := by exact_mod_cast p2.trans q1
  obtain ⟨S, c1, c2⟩ := k1 s s2 (by show _ = coordField _ (F (e (ρ ω))) (A (e (ρ ω))) _ _; rw [ee]; exact k0 hω) i p q hpq (h6 q (by exact_mod_cast hpq.le) le_rfl).1
    fun t t1 t2 => ball_subset_closedBall (h6 t (by exact_mod_cast t1) (by exact_mod_cast t2)).2
  obtain ⟨d, hd, d1, d2⟩ := c1 τ ⟨p2.le, q1.le⟩
  have hK : closedBall c ((s + r) / 2) ⊆ ball c r := closedBall_subset_ball (by linarith)
  have hR := Wry.runq_of_pc (c2 d hd) d1 d2
  change Wry.Runq (F (e (ρ ω))) _ _ _ _ _ _ at hR
  rw [ee] at hR
  obtain ⟨σ, hσ, hG⟩ := Wry.germ_of_runq isClosed_closedBall ((hE _ hω).1.continuousOn.mono hK) ((hE _ hω).2.1.mono hK) Wry.lv_dn Wry.lv_dn hp.cont (N43_2Fin.path_of_fine (k4 d.1)).cont hR
  have e1 : halfRay k θ (b₀.withHeight u) (z₀ d.1) (shift (h ω) u) = halfRay k θ₀ b₀ (z₀ d.1) (h ω) := k2 d.1
  have e2 : Lv k θ (b₀.withHeight u) (z₀ d.1) (shift (h ω) u) = Lv k θ₀ b₀ (z₀ d.1) (h ω) := by unfold Lv; rw [e1]
  have e3 : Xr k θ (b₀.withHeight u) (z₀ d.1) (shift (h ω) u) = Xr k θ₀ b₀ (z₀ d.1) (h ω) := by unfold Xr; rw [e1]
  exact ⟨d.1, σ, e2 ▸ (show σ ∈ Lv k θ (b₀.withHeight u) (z₀ d.1) (shift (h ω) u) from hσ), e3 ▸ (show Germ _ (Xr k θ (b₀.withHeight u) (z₀ d.1) (shift (h ω) u)) τ σ from hG)⟩

end IGBlueprint.Lib.N72_8Fin
