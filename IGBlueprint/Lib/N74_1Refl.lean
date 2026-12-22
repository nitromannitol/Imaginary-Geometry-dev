import IGBlueprint.Lib.N74_1CollarBase
import IGBlueprint.Lib.N74_1Seed
import QuantumZipper.Proofs.Complex.KoebeBasic
import InteractingSLE.Spec.Sec7.R5LiftOrder

/-!
# Node 74.1: reflection at the seed

The qualitative part (D2) of the derivative comparison: for `s ≤ t`, the transition map
`localCoord (e.j t ∘ e.inv s)` extends analytically across the circle at the seed `seed e s`
(`exists_analytic_ext`).

* `tendsto_of_fiber`: boundary continuity. Let `F` be continuous on the closed disc and constant
  on no arc of the circle, and let `F ∘ ψ = G` near a circle point `z₀`, with `G → b` there and
  `b` taken by `F` on the circle only. Then `ψ` has a limit at `z₀`. Two cluster values would cut
  the circle into two arcs, each holding a point where `F ≠ b`; the image of a small convex
  neighbourhood is connected, lies near the circle and joins the two cluster values, so it
  crosses one of the two radii (`cross`). This is impossible.
* The extension to the circle is real after the Cayley maps `M`, `N` at both seeds, and Leo's
  `exists_reflection_extension` reflects it.
-/

noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N74_1Refl

open IGBlueprint IGBlueprint.Lib.N74_1Full IGBlueprint.Lib.N74_1Access

local notation "D" => ball (0 : ℂ) 1

/-- Patch a map analytic at `ζ` into a given map on a part of `D`. -/
theorem patch {ζ : ℂ} {ε : ℝ} (hε : 0 < ε) {φ₀ ψ : ℂ → ℂ} (ha : AnalyticAt ℂ φ₀ ζ)
    (heq : ∀ z ∈ D ∩ ball ζ ε, φ₀ z = ψ z) {S : Set ℂ} (hS : S ⊆ D) :
    ∃ φ : ℂ → ℂ, EqOn φ ψ S ∧ AnalyticAt ℂ φ ζ ∧ φ ζ = φ₀ ζ ∧ deriv φ ζ = deriv φ₀ ζ := by
  classical
  have hφeq : (fun z => if z ∈ ball ζ ε then φ₀ z else ψ z) =ᶠ[𝓝 ζ] φ₀ :=
    Filter.eventuallyEq_of_mem (ball_mem_nhds ζ hε) fun z hz => by simp only [hz, ↓reduceIte]
  refine ⟨fun z => if z ∈ ball ζ ε then φ₀ z else ψ z, fun z hz => ?_, ha.congr hφeq.symm,
    by simp only [mem_ball_self hε, ↓reduceIte], hφeq.deriv_eq⟩
  show (if z ∈ ball ζ ε then φ₀ z else ψ z) = ψ z
  split_ifs with h1
  · exact heq z ⟨hS hz, h1⟩
  · rfl

theorem trace_mono {e : PlaneRay} {s t : ℝ} (hst : s ≤ t) : e.trace s ⊆ e.trace t :=
  insert_subset_insert (image_mono (Iic_subset_Iic.2 hst))

section Ray

variable {e : PlaneRay} (hg : e.generated) (ht : Tendsto e.η atTop (Bornology.cobounded ℂ))
  (hs : e.path.Simple)
include hg ht hs

theorem dom (u : ℝ) : e.domain u = (pt '' e.trace u)ᶜ := N74_1Kernel.unboundedComp_trace hg ht hs u

theorem bij (u : ℝ) : BijOn (e.inv u) disc (pt '' e.trace u)ᶜ := by
  rw [← dom hg ht hs u]; exact (N74_1Scale.inv_spec hg u).1.1.1.2.2.1

theorem circle_mem (u : ℝ) {ζ : ℂ} (hζ : ‖ζ‖ = 1) : e.inv u (pt ζ) ∈ pt '' e.trace u :=
  N74_1Kernel.mem_of_norm_eq_one (N74_1Scale.inv_spec hg u).1 (N74_1Ray.zero_mem_trace e u)
    (N74_1Kernel.unboundedComp_trace hg ht hs u) hζ

omit ht hs in
theorem contOn (u : ℝ) : ContinuousOn (fun q : ℂ => e.inv u (pt q)) (closedBall 0 1) :=
  (N74_1Scale.inv_spec hg u).1.1.2.comp OnePoint.continuous_coe.continuousOn fun q hq =>
    image_closure_subset_closure_image OnePoint.continuous_coe ⟨q, by rw [closure_D]; exact hq, rfl⟩

theorem ne_pole (u : ℝ) {z : ℂ} (hz : ‖z‖ ≤ 1) (hz0 : z ≠ 0) : e.inv u (pt z) ≠ pole := by
  intro h
  rcases hz.lt_or_eq with hlt | heq
  · have := (bij hg ht hs u).injOn (mem_disc (mem_ball_zero_iff.2 hlt)) (mem_disc (mem_ball_self one_pos))
      (h.trans (N74_1Scale.inv_spec hg u).1.2.1.symm)
    exact hz0 (OnePoint.coe_injective this)
  · obtain ⟨w, -, hw⟩ := circle_mem hg ht hs u heq
    rw [h] at hw
    exact OnePoint.coe_ne_infty w hw

/-- The boundary values of `e.inv u` are constant on no arc. -/
theorem not_const (u : ℝ) (c : Sph) {a a' : ℝ} (haa : a < a') :
    ∃ β ∈ Ioo a a', e.inv u (pt (cis β)) ≠ c := by
  by_contra hno
  push Not at hno
  have hext := (N74_1Scale.inv_spec hg u).1.1
  have hmid : (a + a') / 2 ∈ Ioo a a' := ⟨by linarith, by linarith⟩
  obtain ⟨c', -, hc'⟩ := circle_mem hg ht hs u (norm_cis' ((a + a') / 2))
  rw [show e.inv u (pt (cis ((a + a') / 2))) = c from hno _ hmid] at hc'
  set F : ℂ → ℂ := fun z => value (e.inv u (pt z)) with hF
  have hc : ∀ β ∈ Ioo a a', F (cis β) = c' := fun β hβ => by
    simp only [F]; rw [hno β hβ, ← hc']; rfl
  have hcont : ∀ {w : ℂ}, ‖w‖ ≤ 1 → w ≠ 0 → ContinuousWithinAt F (closedBall 0 1) w := by
    intro w hw hw0
    have h0 : ContinuousAt value (e.inv u (pt w)) := by
      rw [← pt_value (ne_pole hg ht hs u hw hw0)]; exact continuousAt_value' _
    exact ContinuousAt.comp_continuousWithinAt (g := value) (f := fun w => e.inv u (pt w)) h0
      (contOn hg u w (mem_closedBall_zero_iff.2 hw))
  obtain ⟨δ, hδ, hδ2, hδθ⟩ := N74_1Seed.exists_near_angle ((a + a') / 2)
    (show 0 < (a' - a) / 2 by linarith)
  set ζ := cis ((a + a') / 2) with hζ
  have hζn : ‖ζ‖ = 1 := norm_cis' _
  have hnz : ∀ {z : ℂ}, z ∈ ball ζ δ → z ≠ 0 := fun {z} hz h => by
    rw [h, mem_ball, dist_eq_norm, zero_sub, norm_neg, hζn] at hz; linarith
  refine N74_1Bdry.not_const_on_arc (F := F) (ζ := ζ) (δ := δ) ?_ ?_ hζn hδ ?_ c' ?_
  · intro z hz
    exact (hext.1.2.2.2.2 z (mem_disc hz.1) (ne_pole hg ht hs u (mem_ball_zero_iff.1 hz.1).le
      (hnz hz.2))).differentiableWithinAt
  · intro z hz z' hz' h
    have hn := ne_pole hg ht hs u (mem_ball_zero_iff.1 hz.1).le (hnz hz.2)
    have hn' := ne_pole hg ht hs u (mem_ball_zero_iff.1 hz'.1).le (hnz hz'.2)
    have h' : e.inv u (pt z) = e.inv u (pt z') := by rw [← pt_value hn, ← pt_value hn']; exact congrArg pt h
    exact OnePoint.coe_injective ((bij hg ht hs u).injOn (mem_disc hz.1) (mem_disc hz'.1) h')
  · intro z hz
    exact (hcont (mem_closedBall_zero_iff.1 hz.1) (hnz hz.2)).mono inter_subset_left
  · intro z hz hzb
    obtain ⟨θ, hθ, rfl⟩ := hδθ z hz (by rw [← dist_eq_norm]; exact hzb)
    refine hc θ ⟨?_, ?_⟩ <;> linarith [(abs_lt.1 hθ).1, (abs_lt.1 hθ).2]

/-- The transition map at a point sent into the later domain. -/
theorem psi_spec {s t : ℝ} {z w : ℂ} (hw : e.inv s (pt z) = pt w) (hwt : pt w ∈ e.domain t) :
    localCoord (e.j t ∘ e.inv s) z ∈ D ∧
      e.inv t (pt (localCoord (e.j t ∘ e.inv s) z)) = pt w := by
  rw [dom hg ht hs t] at hwt
  obtain ⟨x, hx, hxw⟩ := (bij hg ht hs t).surjOn hwt
  have hspec : e.j t (pt w) ∈ disc ∧ e.inv t (e.j t (pt w)) = pt w :=
    Classical.epsilon_spec (p := fun x => x ∈ disc ∧ e.inv t x = pt w) ⟨x, hx, hxw⟩
  obtain ⟨q, hq, hqe⟩ := hspec.1
  have hl : localCoord (e.j t ∘ e.inv s) z = q := by
    show value (e.j t (e.inv s (pt z))) = q
    rw [hw, ← hqe]; rfl
  rw [hl]
  exact ⟨hq, hqe ▸ hspec.2⟩

theorem norm_seed (u : ℝ) : ‖N74_1Ray.seed e u‖ = 1 := by
  have h := (N74_1Ray.seed_spec hg ht hs u).1
  change _ ∈ frontier (ball (0 : ℂ) 1) at h
  rwa [frontier_ball _ one_ne_zero, mem_sphere_zero_iff_norm] at h

/-- **Clearance at the seed**, in the disc: near `seed e s`, `e.inv s` lands in the domain at `t`. -/
theorem clear {s t : ℝ} (hst : s ≤ t) : ∃ δ > 0, δ < 1 ∧ ∀ z ∈ D ∩ ball (N74_1Ray.seed e s) δ,
    ∃ w : ℂ, e.inv s (pt z) = pt w ∧ pt w ∈ e.domain t := by
  obtain ⟨r, hr, hrt⟩ := N74_1Prop.domain_eq_near_zero hg ht hs hst
  set ζ := N74_1Ray.seed e s
  have hζn := norm_seed hg ht hs s
  have hc := contOn hg s ζ (mem_closedBall_zero_iff.2 hζn.le)
  have h0 : e.inv s (pt ζ) = pt 0 := (N74_1Ray.seed_spec hg ht hs s).2
  have hO : pt '' ball (0 : ℂ) r ∈ 𝓝 (e.inv s (pt ζ)) := by
    rw [h0]; exact (OnePoint.isOpenMap_coe _ isOpen_ball).mem_nhds ⟨0, mem_ball_self hr, rfl⟩
  obtain ⟨δ₀, hδ₀, hδ₀s⟩ := Metric.mem_nhdsWithin_iff.1 (hc hO)
  refine ⟨min δ₀ (1 / 2), lt_min hδ₀ (by norm_num), (min_le_right _ _).trans_lt (by norm_num),
    fun z hz => ?_⟩
  obtain ⟨w, hw, hwz⟩ := hδ₀s ⟨mem_ball.2 ((mem_ball.1 hz.2).trans_le (min_le_left _ _)),
    ball_subset_closedBall hz.1⟩
  refine ⟨w, hwz.symm, ?_⟩
  have hds : pt w ∈ e.domain s := by
    rw [dom hg ht hs s, show pt w = e.inv s (pt z) from hwz]; exact (bij hg ht hs s).mapsTo (mem_disc hz.1)
  exact (hrt w (mem_ball_zero_iff.1 hw)).1 hds

/-- **Reflection at the seed** (D2): for `s ≤ t`, the transition map `localCoord (e.j t ∘ e.inv s)`
agrees near the seed of `s` with a map analytic at that seed. -/
theorem exists_analytic_ext {s t : ℝ} (hst : s ≤ t) :
    ∃ φ : ℂ → ℂ, EqOn φ (localCoord (e.j t ∘ e.inv s)) (pt ⁻¹' (e.inv s ⁻¹' e.domain t) ∩ D) ∧
      AnalyticAt ℂ φ (N74_1Ray.seed e s) ∧ φ (N74_1Ray.seed e s) = N74_1Ray.seed e t ∧
      deriv φ (N74_1Ray.seed e s) ≠ 0 := by
  classical
  set ζ := N74_1Ray.seed e s with hζdef
  have hζn : ‖ζ‖ = 1 := norm_seed hg ht hs s
  have hζ0 : ζ ≠ 0 := by rintro h; rw [h, norm_zero] at hζn; exact zero_ne_one hζn
  set ψ := localCoord (e.j t ∘ e.inv s) with hψdef
  obtain ⟨δ, hδ, hδ1, hclr⟩ := clear hg ht hs hst
  set U := D ∩ ball ζ δ with hU
  have hUo : IsOpen U := isOpen_ball.inter isOpen_ball
  have hz0 : ∀ z ∈ ball ζ δ, z ≠ 0 := fun z hz h => by
    rw [h, mem_ball, dist_eq_norm, zero_sub, norm_neg, hζn] at hz; linarith
  have hψU : ∀ z ∈ U, ψ z ∈ D ∧ e.inv t (pt (ψ z)) = e.inv s (pt z) := fun z hz => by
    obtain ⟨w, hw, hwt⟩ := hclr z hz
    obtain ⟨h1, h2⟩ := psi_spec hg ht hs hw hwt
    exact ⟨h1, h2.trans hw.symm⟩
  -- holomorphy of `ψ` on `U`, through the inverse of `localCoord (e.inv t)` on `D \ {0}`
  set W := D \ {(0 : ℂ)} with hW
  have hWo : IsOpen W := isOpen_ball.sdiff isClosed_singleton
  set h := localCoord (e.inv t) with hh
  have hext_t := (N74_1Scale.inv_spec hg t).1.1
  have hext_s := (N74_1Scale.inv_spec hg s).1.1
  have hWne : ∀ {q}, q ∈ W → e.inv t (pt q) ≠ pole := fun {q} hq =>
    ne_pole hg ht hs t (mem_ball_zero_iff.1 hq.1).le hq.2
  have hhd : DifferentiableOn ℂ h W := fun q hq =>
    (hext_t.1.2.2.2.2 q (mem_disc hq.1) (hWne hq)).differentiableWithinAt
  have hhi : InjOn h W := by
    intro z hz z' hz' heq
    have h' : e.inv t (pt z) = e.inv t (pt z') := by
      rw [← pt_value (hWne hz), ← pt_value (hWne hz')]; exact congrArg pt heq
    exact OnePoint.coe_injective ((bij hg ht hs t).injOn (mem_disc hz.1) (mem_disc hz'.1) h')
  have hψW : ∀ z ∈ U, ψ z ∈ W ∧ h (ψ z) = localCoord (e.inv s) z := by
    intro z hz
    obtain ⟨h1, h2⟩ := hψU z hz
    have hne : e.inv s (pt z) ≠ pole :=
      ne_pole hg ht hs s (mem_ball_zero_iff.1 hz.1).le (hz0 z hz.2)
    refine ⟨⟨h1, fun h0 => ?_⟩, ?_⟩
    · rw [mem_singleton_iff] at h0
      rw [h0, (N74_1Scale.inv_spec hg t).1.2.1] at h2
      exact hne h2.symm
    · show value (e.inv t (pt (ψ z))) = value (e.inv s (pt z))
      rw [h2]
  have hψd : DifferentiableOn ℂ ψ U := by
    intro z hz
    obtain ⟨hzW, hhz⟩ := hψW z hz
    have hk : DifferentiableAt ℂ (localCoord (e.inv s)) z := hext_s.1.2.2.2.2 z (mem_disc hz.1)
      (ne_pole hg ht hs s (mem_ball_zero_iff.1 hz.1).le (hz0 z hz.2))
    have hinv := QuantumZipper.CA.Koebe.hasDerivAt_invFunOn_of_injOn hWo hhd hhi hzW
    rw [hhz] at hinv
    have heq : (Function.invFunOn h W ∘ localCoord (e.inv s)) =ᶠ[𝓝 z] ψ := by
      filter_upwards [hUo.mem_nhds hz] with z' hz'
      obtain ⟨hW', hh'⟩ := hψW z' hz'
      show Function.invFunOn h W (localCoord (e.inv s) z') = ψ z'
      rw [← hh']; exact hhi.leftInvOn_invFunOn hW'
    exact ((hinv.comp z hk.hasDerivAt).differentiableAt.congr_of_eventuallyEq
      heq.symm).differentiableWithinAt
  -- boundary limits
  set B := closedBall (0 : ℂ) 1 ∩ ball ζ δ with hB
  have hcl : B ⊆ closure U := by
    intro z hz
    have := (isOpen_ball (x := ζ) (ε := δ)).inter_closure (t := D)
      ⟨hz.2, by rw [closure_ball _ one_ne_zero]; exact hz.1⟩
    rwa [inter_comm] at this
  have hUB : U ⊆ closedBall 0 1 := fun z hz => ball_subset_closedBall hz.1
  have hlim : ∀ z₀ ∈ B, ∃ L, Tendsto ψ (𝓝[U] z₀) (𝓝 L) ∧
      (‖z₀‖ = 1 → ‖L‖ = 1 ∧ e.inv t (pt L) = e.inv s (pt z₀)) := by
    intro z₀ hz₀
    rcases (mem_closedBall_zero_iff.1 hz₀.1).lt_or_eq with hlt | heq
    · exact ⟨ψ z₀, hψd.continuousOn z₀ ⟨mem_ball_zero_iff.2 hlt, hz₀.2⟩,
        fun h1 => absurd h1 hlt.ne⟩
    · have hb : ∀ q ∈ D, e.inv t (pt q) ≠ e.inv s (pt z₀) := by
        intro q hq hqb
        have h1 : e.inv t (pt q) ∈ (pt '' e.trace t)ᶜ := (bij hg ht hs t).mapsTo (mem_disc hq)
        apply h1
        rw [hqb]
        exact image_mono (trace_mono hst) (circle_mem hg ht hs s heq)
      obtain ⟨L, hL1, hFL, hL⟩ := tendsto_of_fiber (contOn hg t)
        (fun a a' h => not_const hg ht hs t _ h) ((convex_ball _ _).inter (convex_ball _ _))
        (hcl hz₀) hψd.continuousOn (fun z hz => (hψU z hz).1) (G := fun z => e.inv s (pt z))
        ((contOn hg s z₀ hz₀.1).mono_left (nhdsWithin_mono _ hUB)) (fun z hz => (hψU z hz).2) hb
      exact ⟨L, hL, fun _ => ⟨hL1, hFL⟩⟩
  set Ψ := extendFrom U ψ with hΨ
  have hΨc : ContinuousOn Ψ B :=
    continuousOn_extendFrom hcl fun x hx => (hlim x hx).imp fun L h => h.1
  have hΨU : ∀ z ∈ U, Ψ z = ψ z := extendFrom_extends hψd.continuousOn
  have hΨ1 : ∀ z ∈ B, ‖z‖ = 1 → ‖Ψ z‖ = 1 ∧ e.inv t (pt (Ψ z)) = e.inv s (pt z) := by
    intro z hz hz1
    obtain ⟨L, hL, hL1⟩ := hlim z hz
    rw [hΨ, extendFrom_eq (hcl hz) hL]; exact hL1 hz1
  have hζB : ζ ∈ B := ⟨mem_closedBall_zero_iff.2 hζn.le, mem_ball_self hδ⟩
  have hωs : Ψ ζ = N74_1Ray.seed e t := N74_1Seed.eq_seed hg ht hs t (hΨ1 ζ hζB hζn).1
    (by rw [(hΨ1 ζ hζB hζn).2]; exact (N74_1Ray.seed_spec hg ht hs s).2)
  obtain ⟨φ₀, ε, hεp, hφ₀a, hφ₀eq, hφ₀ζ, hφ₀d⟩ := refl_core hζn hδ hψd
    (fun z hz => (hψU z hz).1) hΨc hΨU (fun z hz hz1 => (hΨ1 z hz hz1).1)
  obtain ⟨φ, hφ1, hφ2, hφ3, hφ4⟩ := patch hεp hφ₀a hφ₀eq (S := pt ⁻¹' (e.inv s ⁻¹' e.domain t) ∩ D)
    inter_subset_right
  exact ⟨φ, hφ1, hφ2, by rw [hφ3, hφ₀ζ, hωs], by rw [hφ4]; exact hφ₀d⟩

end Ray

end IGBlueprint.Lib.N74_1Refl
