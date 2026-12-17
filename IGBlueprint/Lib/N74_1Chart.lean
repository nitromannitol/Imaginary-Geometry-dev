import IGBlueprint.Lib.N74_1Refl
import IGBlueprint.Lib.N37_3G1
import QuantumZipper.Proofs.Complex.KoebeDistortion

/-!
# Node 74.1, (D3) first step: the full chart read from the disc at a cut

(IG.tex, proof of Lemma "The derivative at the seed": "Use a full chart `h` … Reflection gives
univalence across `A_v`".) For a simple transient generated ray `e` and an extended
uniformization `G` of the complement of its whole trace:

* `mem_path_trace`, `pt_trace_subset`: the trace of `e.path` is `0`, `∞` and the values of `η`;
* `exists_far`, `clear_full`: near the seed access of a cut, `e.inv v` lands off the whole trace;
* `not_const_chart`: the boundary values of `G` are constant on no arc at a finite value;
* `exists_chart_ext`: the transition `localCoord (InverseOn G disc ∘ e.inv v)` agrees near the
  seed access with a map analytic there, of nonzero derivative, sending the seed to a circle point
  over `0`;
* `deriv_chain`: the chain rule at the seed between the transitions of two cuts and the
  transition `φ` between the cuts;
* `dv_of_unif`: the derivative clause of `n74_1` from a uniform two-sided comparison of the
  derivatives of the chart transitions at the seeds;
* `deriv_arc`, `chord_le`, `le_dist_image`: Koebe distortion along an arc of the circle, for a
  univalent map on a collar of the arc ("Koebe distortion on a bounded chain of disks").
-/

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N74_1Chart

open IGBlueprint IGBlueprint.Lib.N74_1Full IGBlueprint.Lib.N74_1Access IGBlueprint.Lib.N74_1Refl

/-! ### The trace of the path -/

section Ray

variable {e : PlaneRay} (hg : e.generated) (ht : Tendsto e.η atTop (Bornology.cobounded ℂ))
include hg ht

theorem mem_path_trace {y : Sph} (hy : y ∈ e.path.trace) :
    y = pole ∨ y = pt 0 ∨ ∃ u, y = pt (e.η u) := by
  rw [N74_1Ray.path_eq_ofRaw hg ht, N37_3.trace_ofRaw] at hy
  obtain ⟨u, rfl⟩ := hy
  have hu : (N74_1Ray.rawPath hg ht) u = N74_1Ray.pathFun e u := rfl
  rw [hu]
  unfold N74_1Ray.pathFun
  split_ifs
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr ⟨_, rfl⟩)
  · exact Or.inl rfl

theorem pt_trace_subset (v : ℝ) : pt '' e.trace v ⊆ e.path.trace := by
  rw [N74_1Ray.path_eq_ofRaw hg ht, N37_3.trace_ofRaw]
  rintro _ ⟨w, hw, rfl⟩
  rcases hw with rfl | ⟨u, -, rfl⟩
  · exact ⟨⟨0, unitInterval.zero_mem⟩, N74_1Ray.pathFun_zero e⟩
  · exact ⟨⟨N74_1Ray.sig u, N74_1Ray.sig_mem u⟩, N74_1Ray.pathFun_sig e u⟩

variable (hs : e.path.Simple)
include hs

/-- The future of a cut stays away from `0`. -/
theorem exists_far (v : ℝ) : ∃ r > 0, ∀ u, v ≤ u → r ≤ ‖e.η u‖ := by
  obtain ⟨T, hT⟩ := eventually_atTop.1
    ((tendsto_norm_cobounded_atTop.comp ht).eventually_ge_atTop (1 : ℝ))
  set K := e.η '' Icc v (max v T) with hK
  have hKc : IsCompact K := isCompact_Icc.image (N74_1Ray.continuous_eta hg)
  have h0 : (0 : ℂ) ∉ K := by
    rintro ⟨u, -, hu⟩
    exact N74_1Ray.eta_ne_zero hg ht hs u hu
  obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.1 hKc.isClosed.isOpen_compl 0 h0
  refine ⟨min r₀ 1, lt_min hr₀ one_pos, fun u hu => ?_⟩
  rcases le_or_gt u (max v T) with hu' | hu'
  · by_contra hlt
    push Not at hlt
    exact hball (mem_ball_zero_iff.2 (hlt.trans_le (min_le_left _ _))) ⟨u, ⟨hu, hu'⟩, rfl⟩
  · exact (min_le_right _ _).trans (hT u ((le_max_right _ _).trans hu'.le))

/-- **Clearance at the seed** for the whole trace. -/
theorem clear_full (v : ℝ) : ∃ δ > 0, δ < 1 ∧ ∀ z ∈ D ∩ ball (N74_1Ray.seed e v) δ,
    e.inv v (pt z) ∈ e.path.traceᶜ ∧ ∃ w, e.inv v (pt z) = pt w := by
  obtain ⟨r, hr, hfar⟩ := exists_far hg ht hs v
  set ζ := N74_1Ray.seed e v
  have hζn := norm_seed hg ht hs v
  have hc := contOn hg v ζ (mem_closedBall_zero_iff.2 hζn.le)
  have h0 : e.inv v (pt ζ) = pt 0 := (N74_1Ray.seed_spec hg ht hs v).2
  have hO : pt '' ball (0 : ℂ) r ∈ 𝓝 (e.inv v (pt ζ)) := by
    rw [h0]; exact (OnePoint.isOpenMap_coe _ isOpen_ball).mem_nhds ⟨0, mem_ball_self hr, rfl⟩
  obtain ⟨δ₀, hδ₀, hδ₀s⟩ := Metric.mem_nhdsWithin_iff.1 (hc hO)
  refine ⟨min δ₀ (1 / 2), lt_min hδ₀ (by norm_num), (min_le_right _ _).trans_lt (by norm_num),
    fun z hz => ?_⟩
  obtain ⟨w, hw, hwz⟩ := hδ₀s ⟨mem_ball.2 ((mem_ball.1 hz.2).trans_le (min_le_left _ _)),
    ball_subset_closedBall hz.1⟩
  have hwz' : e.inv v (pt z) = pt w := hwz.symm
  refine ⟨fun hmem => ?_, w, hwz'⟩
  have hnt : e.inv v (pt z) ∉ pt '' e.trace v := (bij hg ht hs v).mapsTo (mem_disc hz.1)
  rw [hwz'] at hmem hnt
  rcases mem_path_trace hg ht hmem with h | h | ⟨u, hu⟩
  · exact OnePoint.coe_ne_infty w h
  · exact hnt ⟨0, N74_1Ray.zero_mem_trace e v, h.symm⟩
  · have hwu : w = e.η u := OnePoint.coe_injective hu
    rcases le_or_gt u v with huv | huv
    · exact hnt ⟨e.η u, Or.inr ⟨u, huv, rfl⟩, hu.symm⟩
    · have := hfar u huv.le
      rw [← hwu] at this
      exact absurd (mem_ball_zero_iff.1 hw) (not_lt.2 this)

/-! ### The chart -/

variable (hA : e.path ∈ properCurves) {G : SphereMap} (hG : Extended G disc e.path.traceᶜ)
include hA hG

omit hg ht hs in
theorem chart_ne_pole {q : ℂ} (hq : q ∈ D) : G (pt q) ≠ pole := fun h =>
  hG.1.2.2.1.mapsTo (mem_disc hq) (h ▸ pole_mem_trace hA)

omit hg ht hs hA in
theorem chart_contOn : ContinuousOn (fun q : ℂ => G (pt q)) (closedBall 0 1) :=
  hG.2.comp OnePoint.continuous_coe.continuousOn fun q hq =>
    image_closure_subset_closure_image OnePoint.continuous_coe ⟨q, by rw [closure_D]; exact hq, rfl⟩

omit hg ht hs in
theorem chart_differentiableOn : DifferentiableOn ℂ (localCoord G) D := fun q hq =>
  (hG.1.2.2.2.2 q (mem_disc hq) (chart_ne_pole hA hG hq)).differentiableWithinAt

omit hg ht hs in
theorem chart_injOn : InjOn (localCoord G) D := by
  intro z hz z' hz' heq
  have hn := chart_ne_pole hA hG hz
  have hn' := chart_ne_pole hA hG hz'
  have h' : G (pt z) = G (pt z') := by
    rw [← pt_value hn, ← pt_value hn']; exact congrArg pt heq
  exact OnePoint.coe_injective (hG.1.2.2.1.injOn (mem_disc hz) (mem_disc hz') h')

omit hg ht hs in
/-- The boundary values of a chart are constant on no arc at a finite value. -/
theorem not_const_chart (c : ℂ) {a a' : ℝ} (haa : a < a') :
    ∃ β ∈ Ioo a a', G (pt (cis β)) ≠ pt c := by
  by_contra hno
  push Not at hno
  set F : ℂ → ℂ := fun z => value (G (pt z)) with hF
  obtain ⟨δ, hδ, hδ2, hδθ⟩ := N74_1Seed.exists_near_angle ((a + a') / 2)
    (show 0 < (a' - a) / 2 by linarith)
  set ζ := cis ((a + a') / 2) with hζ
  have hζn : ‖ζ‖ = 1 := norm_cis' _
  have hGζ : G (pt ζ) = pt c := hno _ ⟨by linarith, by linarith⟩
  obtain ⟨δ₁, hδ₁, hδ₁s⟩ := Metric.mem_nhdsWithin_iff.1
    ((chart_contOn hG ζ (mem_closedBall_zero_iff.2 hζn.le))
      (isOpen_compl_singleton.mem_nhds (by
        show G (pt ζ) ∈ ({pole} : Set Sph)ᶜ; rw [hGζ]; exact OnePoint.coe_ne_infty c)))
  set δ' := min δ δ₁ with hδ'
  have hδ'p : 0 < δ' := lt_min hδ hδ₁
  have hnp : ∀ z ∈ closedBall (0 : ℂ) 1 ∩ ball ζ δ', G (pt z) ≠ pole := fun z hz =>
    hδ₁s ⟨mem_ball.2 ((mem_ball.1 hz.2).trans_le (min_le_right _ _)), hz.1⟩
  refine N74_1Bdry.not_const_on_arc (F := F) (ζ := ζ) (δ := δ') ?_ ?_ hζn hδ'p ?_ c ?_
  · exact (chart_differentiableOn hA hG).mono inter_subset_left
  · exact (chart_injOn hA hG).mono inter_subset_left
  · intro z hz
    have h0 : ContinuousAt value (G (pt z)) := by
      rw [← pt_value (hnp z hz)]; exact continuousAt_value' _
    exact (ContinuousAt.comp_continuousWithinAt (g := value) (f := fun w => G (pt w)) h0
      (chart_contOn hG z hz.1)).mono inter_subset_left
  · intro z hz hzb
    obtain ⟨θ, hθ, rfl⟩ := hδθ z hz (by
      rw [← dist_eq_norm]; exact (mem_ball.1 hzb).trans_le (min_le_left _ _))
    simp only [F]
    rw [hno θ ⟨by linarith [(abs_lt.1 hθ).1], by linarith [(abs_lt.1 hθ).2]⟩]
    rfl

omit hg ht hs hA in
/-- The chart inverse at a point off the trace. -/
theorem chi_spec {y : ℂ} (hy : pt y ∈ e.path.traceᶜ) :
    ∃ q ∈ D, InverseOn G disc (pt y) = pt q ∧ G (pt q) = pt y := by
  obtain ⟨x, hx, hxy⟩ := hG.1.2.2.1.surjOn hy
  have hspec : InverseOn G disc (pt y) ∈ disc ∧ G (InverseOn G disc (pt y)) = pt y :=
    Classical.epsilon_spec (p := fun x => x ∈ disc ∧ G x = pt y) ⟨x, hx, hxy⟩
  obtain ⟨q, hq, hqe⟩ := hspec.1
  exact ⟨q, hq, hqe.symm, hqe ▸ hspec.2⟩

/-- **Reflection at the seed for the chart.** -/
theorem exists_chart_ext (v : ℝ) :
    ∃ ψ : ℂ → ℂ, EqOn ψ (localCoord (InverseOn G disc ∘ e.inv v))
        (pt ⁻¹' (e.inv v ⁻¹' e.path.traceᶜ) ∩ D) ∧
      AnalyticAt ℂ ψ (N74_1Ray.seed e v) ∧ ‖ψ (N74_1Ray.seed e v)‖ = 1 ∧
      G (pt (ψ (N74_1Ray.seed e v))) = pt 0 ∧ deriv ψ (N74_1Ray.seed e v) ≠ 0 := by
  classical
  set ζ := N74_1Ray.seed e v with hζdef
  have hζn : ‖ζ‖ = 1 := norm_seed hg ht hs v
  set ψ := localCoord (InverseOn G disc ∘ e.inv v) with hψdef
  obtain ⟨δ, hδ, hδ1, hclr⟩ := clear_full hg ht hs v
  set U := D ∩ ball ζ δ with hU
  have hUo : IsOpen U := isOpen_ball.inter isOpen_ball
  have hz0 : ∀ z ∈ ball ζ δ, z ≠ 0 := fun z hz h => by
    rw [h, mem_ball, dist_eq_norm, zero_sub, norm_neg, hζn] at hz; linarith
  have hψU : ∀ z ∈ U, ψ z ∈ D ∧ G (pt (ψ z)) = e.inv v (pt z) := fun z hz => by
    obtain ⟨hzt, w, hw⟩ := hclr z hz
    rw [hw] at hzt
    obtain ⟨q, hq, hqi, hGq⟩ := chi_spec hG hzt
    have hl : ψ z = q := by
      show value (InverseOn G disc (e.inv v (pt z))) = q
      rw [hw, hqi]; rfl
    rw [hl, hw]; exact ⟨hq, hGq⟩
  have hext_v := (N74_1Scale.inv_spec hg v).1.1
  have hhd := chart_differentiableOn hA hG
  have hhi := chart_injOn hA hG
  have hψW : ∀ z ∈ U, ψ z ∈ D ∧ localCoord G (ψ z) = localCoord (e.inv v) z := by
    intro z hz
    obtain ⟨h1, h2⟩ := hψU z hz
    refine ⟨h1, ?_⟩
    show value (G (pt (ψ z))) = value (e.inv v (pt z))
    rw [h2]
  have hψd : DifferentiableOn ℂ ψ U := by
    intro z hz
    obtain ⟨hzW, hhz⟩ := hψW z hz
    have hk : DifferentiableAt ℂ (localCoord (e.inv v)) z := hext_v.1.2.2.2.2 z (mem_disc hz.1)
      (ne_pole hg ht hs v (mem_ball_zero_iff.1 hz.1).le (hz0 z hz.2))
    have hinv := QuantumZipper.CA.Koebe.hasDerivAt_invFunOn_of_injOn isOpen_ball hhd hhi hzW
    rw [hhz] at hinv
    have heq : (Function.invFunOn (localCoord G) D ∘ localCoord (e.inv v)) =ᶠ[𝓝 z] ψ := by
      filter_upwards [hUo.mem_nhds hz] with z' hz'
      obtain ⟨hW', hh'⟩ := hψW z' hz'
      show Function.invFunOn (localCoord G) D (localCoord (e.inv v) z') = ψ z'
      rw [← hh']; exact hhi.leftInvOn_invFunOn hW'
    exact ((hinv.comp z hk.hasDerivAt).differentiableAt.congr_of_eventuallyEq
      heq.symm).differentiableWithinAt
  -- boundary limits
  set B := closedBall (0 : ℂ) 1 ∩ ball ζ δ with hB
  have hcl : B ⊆ closure U := by
    intro z hz
    have := (isOpen_ball (x := ζ) (ε := δ)).inter_closure (t := D)
      ⟨hz.2, by rw [closure_D]; exact hz.1⟩
    rwa [inter_comm] at this
  have hUB : U ⊆ closedBall 0 1 := fun z hz => ball_subset_closedBall hz.1
  have hlim : ∀ z₀ ∈ B, ∃ L, Tendsto ψ (𝓝[U] z₀) (𝓝 L) ∧
      (‖z₀‖ = 1 → ‖L‖ = 1 ∧ G (pt L) = e.inv v (pt z₀)) := by
    intro z₀ hz₀
    rcases (mem_closedBall_zero_iff.1 hz₀.1).lt_or_eq with hlt | heq
    · exact ⟨ψ z₀, hψd.continuousOn z₀ ⟨mem_ball_zero_iff.2 hlt, hz₀.2⟩,
        fun h1 => absurd h1 hlt.ne⟩
    · obtain ⟨c, hc, hcz⟩ := circle_mem hg ht hs v heq
      have hb : ∀ q ∈ D, G (pt q) ≠ e.inv v (pt z₀) := by
        intro q hq hqb
        apply hG.1.2.2.1.mapsTo (mem_disc hq)
        rw [hqb]
        exact pt_trace_subset hg ht v (circle_mem hg ht hs v heq)
      obtain ⟨L, hL1, hFL, hL⟩ := tendsto_of_fiber (chart_contOn hG)
        (fun a a' h => by
          show ∃ β ∈ Ioo a a', G (pt (cis β)) ≠ e.inv v (pt z₀)
          rw [← hcz]; exact not_const_chart hA hG c h)
        ((convex_ball _ _).inter (convex_ball _ _))
        (hcl hz₀) hψd.continuousOn (fun z hz => (hψU z hz).1) (G := fun z => e.inv v (pt z))
        ((contOn hg v z₀ hz₀.1).mono_left (nhdsWithin_mono _ hUB)) (fun z hz => (hψU z hz).2) hb
      exact ⟨L, hL, fun _ => ⟨hL1, hFL⟩⟩
  set Ψ := extendFrom U ψ with hΨ
  have hΨc : ContinuousOn Ψ B :=
    continuousOn_extendFrom hcl fun x hx => (hlim x hx).imp fun L h => h.1
  have hΨU : ∀ z ∈ U, Ψ z = ψ z := extendFrom_extends hψd.continuousOn
  have hΨ1 : ∀ z ∈ B, ‖z‖ = 1 → ‖Ψ z‖ = 1 ∧ G (pt (Ψ z)) = e.inv v (pt z) := by
    intro z hz hz1
    obtain ⟨L, hL, hL1⟩ := hlim z hz
    rw [hΨ, extendFrom_eq (hcl hz) hL]; exact hL1 hz1
  have hζB : ζ ∈ B := ⟨mem_closedBall_zero_iff.2 hζn.le, mem_ball_self hδ⟩
  obtain ⟨φ₀, ε, hεp, hφ₀a, hφ₀eq, hφ₀ζ, hφ₀d⟩ := refl_core hζn hδ hψd
    (fun z hz => (hψU z hz).1) hΨc hΨU (fun z hz hz1 => (hΨ1 z hz hz1).1)
  obtain ⟨φ, hφ1, hφ2, hφ3, hφ4⟩ := patch hεp hφ₀a hφ₀eq
    (S := pt ⁻¹' (e.inv v ⁻¹' e.path.traceᶜ) ∩ D) inter_subset_right
  refine ⟨φ, hφ1, hφ2, ?_, ?_, by rw [hφ4]; exact hφ₀d⟩
  · rw [hφ3, hφ₀ζ]; exact (hΨ1 ζ hζB hζn).1
  · rw [hφ3, hφ₀ζ, (hΨ1 ζ hζB hζn).2]; exact (N74_1Ray.seed_spec hg ht hs v).2

/-! ### The chain rule at the seed -/

omit hA hG in
/-- **Chain rule at the seed**: the chart transition at `s` is the chart transition at `t` after
the transition `φ` from `s` to `t`. -/
theorem deriv_chain {s t : ℝ} {φ ψs ψt : ℂ → ℂ}
    (hφ : EqOn φ (localCoord (e.j t ∘ e.inv s)) (pt ⁻¹' (e.inv s ⁻¹' e.domain t) ∩ D))
    (hφa : AnalyticAt ℂ φ (N74_1Ray.seed e s)) (hφs : φ (N74_1Ray.seed e s) = N74_1Ray.seed e t)
    (hψs : EqOn ψs (localCoord (InverseOn G disc ∘ e.inv s))
      (pt ⁻¹' (e.inv s ⁻¹' e.path.traceᶜ) ∩ D)) (hψsa : AnalyticAt ℂ ψs (N74_1Ray.seed e s))
    (hψt : EqOn ψt (localCoord (InverseOn G disc ∘ e.inv t))
      (pt ⁻¹' (e.inv t ⁻¹' e.path.traceᶜ) ∩ D)) (hψta : AnalyticAt ℂ ψt (N74_1Ray.seed e t)) :
    deriv ψs (N74_1Ray.seed e s) = deriv ψt (N74_1Ray.seed e t) * deriv φ (N74_1Ray.seed e s) := by
  set ζ := N74_1Ray.seed e s with hζdef
  have hζn : ‖ζ‖ = 1 := norm_seed hg ht hs s
  have hζ0 : ζ ≠ 0 := by rintro h; rw [h, norm_zero] at hζn; exact zero_ne_one hζn
  obtain ⟨δ, hδ, -, hclr⟩ := clear_full hg ht hs s
  -- agreement on the half disc
  have hagree : ∀ z ∈ D ∩ ball ζ δ, ψs z = (ψt ∘ φ) z := by
    intro z hz
    obtain ⟨hzt, w, hw⟩ := hclr z hz
    have hwt : pt w ∈ e.domain t := by
      rw [dom hg ht hs t]
      intro hmem
      rw [← hw] at hmem
      exact hzt (pt_trace_subset hg ht t hmem)
    obtain ⟨h1, h2⟩ := psi_spec hg ht hs hw hwt
    have hφz : φ z = localCoord (e.j t ∘ e.inv s) z :=
      hφ ⟨show e.inv s (pt z) ∈ e.domain t by rw [hw]; exact hwt, hz.1⟩
    have hmt : pt w ∈ e.path.traceᶜ := by rw [← hw]; exact hzt
    have h3 : ψt (φ z) = localCoord (InverseOn G disc ∘ e.inv t) (φ z) := by
      refine hψt ⟨?_, hφz ▸ h1⟩
      show e.inv t (pt (φ z)) ∈ e.path.traceᶜ
      rw [hφz, h2]; exact hmt
    rw [Function.comp_apply, h3, hψs ⟨hzt, hz.1⟩]
    show value (InverseOn G disc (e.inv s (pt z))) =
      value (InverseOn G disc (e.inv t (pt (φ z))))
    rw [hφz, h2, hw]
  -- the identity theorem
  have hga : AnalyticAt ℂ (ψt ∘ φ) ζ := by
    have : AnalyticAt ℂ ψt (φ ζ) := by rw [hφs]; exact hψta
    exact AnalyticAt.comp (g := ψt) (f := φ) this hφa
  have hpath : Tendsto (fun r : ℝ => (r : ℂ) * ζ) (𝓝[<] 1) (𝓝[≠] ζ) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun r : ℝ => (r : ℂ) * ζ) (𝓝 1) (𝓝 ((1 : ℝ) * ζ)) :=
        ((Complex.continuous_ofReal.tendsto 1).mul_const ζ)
      rw [Complex.ofReal_one, one_mul] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r hr
      intro h
      have h' : ((r : ℂ) - 1) * ζ = 0 := by rw [sub_mul, one_mul]; exact sub_eq_zero.2 h
      rcases mul_eq_zero.1 h' with h'' | h''
      · have : (r : ℂ) = ((1 : ℝ) : ℂ) := by rw [Complex.ofReal_one]; exact sub_eq_zero.1 h''
        exact (ne_of_lt (mem_Iio.1 hr)) (Complex.ofReal_injective this)
      · exact hζ0 h''
  have hin : ∀ᶠ r : ℝ in 𝓝[<] 1, (r : ℂ) * ζ ∈ D ∩ ball ζ δ := by
    filter_upwards [Ioo_mem_nhdsLT (show max 0 (1 - δ) < 1 by
      rcases le_total 0 (1 - δ) with h | h
      · rw [max_eq_right h]; linarith
      · rw [max_eq_left h]; norm_num)] with r hr
    have hr0 : 0 < r := (le_max_left _ _).trans_lt hr.1
    have hrδ : 1 - δ < r := (le_max_right _ _).trans_lt hr.1
    have hnorm : ‖(r : ℂ) * ζ‖ = r := by
      rw [norm_mul, hζn, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
    refine ⟨mem_ball_zero_iff.2 (by rw [hnorm]; exact hr.2), ?_⟩
    rw [mem_ball, dist_eq_norm]
    have : (r : ℂ) * ζ - ζ = -(((1 - r : ℝ) : ℂ) * ζ) := by push_cast; ring
    rw [this, norm_neg, norm_mul, hζn, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith [hr.2])]
    linarith
  have heq : ψs =ᶠ[𝓝 ζ] ψt ∘ φ := by
    rcases hψsa.eventually_eq_or_eventually_ne hga with h | h
    · exact h
    · exfalso
      obtain ⟨r, hr1, hr2⟩ := ((hpath.eventually h).and hin).exists
      exact hr1 (hagree _ hr2)
  rw [heq.deriv_eq, deriv_comp ζ (by rw [hφs]; exact hψta.differentiableAt) hφa.differentiableAt,
    hφs]

end Ray

/-! ### The derivative clause from a uniform comparison of chart transitions -/

/-- The data of `slitCrossRatio` for a chart `G` and the four accesses. -/
def ChartData (e : PlaneRay) (n : ℕ) (G : SphereMap) (p₁ p₂ b₁ b₂ : ℂ) : Prop :=
  let A := e.path
  let p := A.run (A.firstRadius (Real.exp (-(n : ℝ))/8))
  let b := A.run (A.lastRadius (8*Real.exp n))
  Extended G disc A.traceᶜ ∧
    (∀ z ∈ ({p₁,p₂,b₁,b₂} : Set ℂ), z ∈ frontier D) ∧
    (∃ θ₁ θ₂ θ₃ θ₄ : ℝ, p₁ = cis θ₁ ∧ p₂ = cis θ₂ ∧ b₁ = cis θ₃ ∧ b₂ = cis θ₄ ∧
      θ₁ < θ₂ ∧ θ₂ < θ₃ ∧ θ₃ < θ₄ ∧ θ₄ < θ₁ + 2 * Real.pi) ∧
    G (pt p₁) = p ∧ G (pt p₂) = p ∧ p₁ ≠ p₂ ∧
    G (pt b₁) = b ∧ G (pt b₂) = b ∧ b₁ ≠ b₂

/-- The cross ratio of `slitCrossRatio`. -/
noncomputable def crossR (p₁ p₂ b₁ b₂ : ℂ) : ℝ := ‖p₁-p₂‖*‖b₁-b₂‖/(‖p₁-b₁‖*‖p₂-b₂‖)

theorem slitCrossRatio_of {e : PlaneRay} {n : ℕ} {G : SphereMap} {p₁ p₂ b₁ b₂ : ℂ}
    (h : ChartData e n G p₁ p₂ b₁ b₂) : N74_1.slitCrossRatio e n (crossR p₁ p₂ b₁ b₂) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  exact ⟨G, p₁, p₂, b₁, b₂, h1, h2, h3, h4, h5, h6, h7, h8, h9, rfl⟩

/-- **(D3) in chart form**: uniformly, for some chart and its four accesses, the derivative of the
chart transition at the outer seed is of order one, and the cross ratio is comparable to the
derivative of the chart transition at the inner seed. -/
def UnifComparison (B : Set Curve) : Prop :=
  ∃ C > (1 : ℝ), ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ e : PlaneRay,
    e.generated → Tendsto e.η atTop (Bornology.cobounded ℂ) → e.path.Simple →
    e.path.map (dilation (Real.exp n)) ∈ B →
    e.path.map (dilation (Real.exp (-(n : ℝ)))) ∈ B →
    ∃ (G : SphereMap) (p₁ p₂ b₁ b₂ : ℂ), ChartData e n G p₁ p₂ b₁ b₂ ∧
      ∀ ψs ψt : ℂ → ℂ,
        EqOn ψs (localCoord (InverseOn G disc ∘ e.inv (-(n : ℝ))))
          (pt ⁻¹' (e.inv (-(n : ℝ)) ⁻¹' e.path.traceᶜ) ∩ D) →
        AnalyticAt ℂ ψs (N74_1Ray.seed e (-(n : ℝ))) →
        EqOn ψt (localCoord (InverseOn G disc ∘ e.inv n))
          (pt ⁻¹' (e.inv n ⁻¹' e.path.traceᶜ) ∩ D) →
        AnalyticAt ℂ ψt (N74_1Ray.seed e n) →
        C⁻¹ ≤ ‖deriv ψt (N74_1Ray.seed e n)‖ ∧ ‖deriv ψt (N74_1Ray.seed e n)‖ ≤ C ∧
        C⁻¹ * ‖deriv ψs (N74_1Ray.seed e (-(n : ℝ)))‖ ≤ crossR p₁ p₂ b₁ b₂ ∧
        crossR p₁ p₂ b₁ b₂ ≤ C * ‖deriv ψs (N74_1Ray.seed e (-(n : ℝ)))‖

/-- **The derivative clause of `n74_1`** (the `hD` of `N74_1Scale.n74_1_of_zero`) from the
uniform comparison of chart transitions. -/
theorem dv_of_unif (B : Set Curve) (hs : B ⊆ properCurves ∩ {c | c.Simple})
    (hU : UnifComparison B) :
    ∃ C > (1 : ℝ), ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ e : PlaneRay,
      e.generated → Tendsto e.η atTop (Bornology.cobounded ℂ) → e.path.Simple →
      e.path.map (dilation (Real.exp n)) ∈ B →
      e.path.map (dilation (Real.exp (-(n : ℝ)))) ∈ B →
      ∃ R : ℝ, N74_1.slitCrossRatio e n R ∧
        ∃ φ : ℂ → ℂ, EqOn φ (localCoord (e.j n ∘ e.inv (-(n : ℝ))))
            (pt ⁻¹' (e.inv (-(n : ℝ)) ⁻¹' e.domain n) ∩ D) ∧
          AnalyticAt ℂ φ (N74_1Ray.seed e (-(n : ℝ))) ∧
          C⁻¹*‖deriv φ (N74_1Ray.seed e (-(n : ℝ)))‖ ≤ R ∧
          R ≤ C*‖deriv φ (N74_1Ray.seed e (-(n : ℝ)))‖ := by
  obtain ⟨C, hC, N, hU⟩ := hU
  have hC0 : 0 < C := by linarith
  refine ⟨C ^ 2, by nlinarith, N, fun n hn e hg ht hsimp h1 h2 => ?_⟩
  obtain ⟨G, p₁, p₂, b₁, b₂, hdat, hcmp⟩ := hU n hn e hg ht hsimp h1 h2
  have hA : e.path ∈ properCurves :=
    N74_1Prop.mem_properCurves_of_map hsimp (Real.exp_pos _).ne' (hs h1).1
  have hst : -(n : ℝ) ≤ n := by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  obtain ⟨φ, hφ, hφa, hφs, -⟩ := N74_1Refl.exists_analytic_ext hg ht hsimp hst
  obtain ⟨ψs, hψs, hψsa, -⟩ := exists_chart_ext hg ht hsimp hA hdat.1 (-(n : ℝ))
  obtain ⟨ψt, hψt, hψta, -⟩ := exists_chart_ext hg ht hsimp hA hdat.1 (n : ℝ)
  have hch := deriv_chain hg ht hsimp (G := G) hφ hφa hφs hψs hψsa hψt hψta
  obtain ⟨c1, c2, c3, c4⟩ := hcmp ψs ψt hψs hψsa hψt hψta
  refine ⟨crossR p₁ p₂ b₁ b₂, slitCrossRatio_of hdat, φ, hφ, hφa, ?_, ?_⟩
  · rw [hch, norm_mul] at c3
    set a := ‖deriv ψt (N74_1Ray.seed e n)‖
    set f := ‖deriv φ (N74_1Ray.seed e (-(n : ℝ)))‖
    have hf : 0 ≤ f := norm_nonneg _
    have hCi : 0 < C⁻¹ := inv_pos.2 hC0
    calc (C ^ 2)⁻¹ * f = C⁻¹ * (C⁻¹ * f) := by rw [sq, mul_inv]; ring
      _ ≤ C⁻¹ * (a * f) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right c1 hf) hCi.le
      _ ≤ _ := c3
  · rw [hch, norm_mul] at c4
    set a := ‖deriv ψt (N74_1Ray.seed e n)‖
    set f := ‖deriv φ (N74_1Ray.seed e (-(n : ℝ)))‖
    have hf : 0 ≤ f := norm_nonneg _
    calc _ ≤ C * (a * f) := c4
      _ ≤ C * (C * f) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right c2 hf) hC0.le
      _ = C ^ 2 * f := by ring

/-! ### Koebe distortion along an arc of the circle -/

section KArc

open QuantumZipper.CA.Koebe

theorem norm_cis_sub_le (a b : ℝ) : ‖cis a - cis b‖ ≤ |a - b| := by
  have h : cis a - cis b = cis b * (Complex.exp (Complex.I * ((a - b : ℝ) : ℂ)) - 1) := by
    unfold cis
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [h, norm_mul, norm_cis', one_mul, ← Real.norm_eq_abs]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

/-- **Koebe's lower bound** at the centre of a disc of univalence, against a point outside it. -/
theorem le_dist_image {f : ℂ → ℂ} {U : Set ℂ} (hd : DifferentiableOn ℂ f U) (hinj : InjOn f U)
    {δ : ℝ} (hδ : 0 < δ) {z w : ℂ} (hz : ball z δ ⊆ U) (hw : w ∈ U) (hwz : δ ≤ dist w z) :
    koebeCovConst * δ * ‖deriv f z‖ ≤ ‖f w - f z‖ := by
  have h := koebeCovConst_mul_le_infDist_of_mem (hd.mono hz) (hinj.mono hz) (mem_ball_self hδ)
  rw [dist_self, sub_zero] at h
  have hnot : f w ∈ (f '' ball z δ)ᶜ := by
    rintro ⟨x, hx, hfx⟩
    have := hinj (hz hx) hw hfx
    rw [this] at hx
    exact absurd (mem_ball.1 hx) (not_lt.2 hwz)
  calc _ ≤ infDist (f z) (f '' ball z δ)ᶜ := h
    _ ≤ dist (f z) (f w) := infDist_le_dist_of_mem hnot
    _ = ‖f w - f z‖ := by rw [dist_comm, dist_eq_norm]

variable {f : ℂ → ℂ} {U : Set ℂ} (hd : DifferentiableOn ℂ f U) (hinj : InjOn f U)
  {α β δ : ℝ} (hδ : 0 < δ) (hU : ∀ θ ∈ Icc α β, ball (cis θ) δ ⊆ U)
include hd hinj hδ hU

theorem deriv_step {θ θ' : ℝ} (hθ : θ ∈ Icc α β) (hθθ : |θ' - θ| ≤ δ / 2) :
    ‖deriv f (cis θ')‖ ≤ 8 * koebeGrowthConst * ‖deriv f (cis θ)‖ :=
  norm_deriv_le_of_dist_le_half (hd.mono (hU θ hθ)) (hinj.mono (hU θ hθ)) hδ
    (by rw [dist_eq_norm]; exact (norm_cis_sub_le θ' θ).trans hθθ)

/-- **Distortion along an arc**, through a chain of `k` discs. -/
theorem deriv_arc (k : ℕ) {θ θ' : ℝ} (hθ : θ ∈ Icc α β) (hθ' : θ' ∈ Icc α β)
    (hk : |θ' - θ| ≤ k * (δ / 2)) :
    ‖deriv f (cis θ')‖ ≤ (8 * koebeGrowthConst) ^ k * ‖deriv f (cis θ)‖ := by
  induction k generalizing θ' with
  | zero =>
    have h0 : |θ' - θ| ≤ 0 := by simpa using hk
    have : θ' = θ := by have := abs_nonneg (θ' - θ); rw [abs_le] at h0; linarith [h0.1, h0.2]
    rw [this, pow_zero, one_mul]
  | succ k ih =>
    have hk1 : (0 : ℝ) < k + 1 := by positivity
    set l := (k : ℝ) / (k + 1) with hl
    have hl0 : 0 ≤ l := by positivity
    have hl1 : l ≤ 1 := by rw [hl, div_le_one hk1]; linarith
    set θ'' := θ + (θ' - θ) * l with h''
    have hθ''mem : θ'' ∈ Icc α β := by
      constructor
      · nlinarith [mul_nonneg (sub_nonneg.2 hθ.1) (sub_nonneg.2 hl1),
          mul_nonneg (sub_nonneg.2 hθ'.1) hl0]
      · nlinarith [mul_nonneg (sub_nonneg.2 hθ.2) (sub_nonneg.2 hl1),
          mul_nonneg (sub_nonneg.2 hθ'.2) hl0]
    have hk' : |θ' - θ| ≤ (k + 1) * (δ / 2) := by exact_mod_cast hk
    have h1 : |θ'' - θ| ≤ k * (δ / 2) := by
      rw [h'', add_sub_cancel_left, abs_mul, abs_of_nonneg hl0]
      calc |θ' - θ| * l ≤ ((k + 1) * (δ / 2)) * l := mul_le_mul_of_nonneg_right hk' hl0
        _ = k * (δ / 2) := by rw [hl]; field_simp
    have h2 : |θ' - θ''| ≤ δ / 2 := by
      have : θ' - θ'' = (θ' - θ) * (1 / (k + 1)) := by rw [h'', hl]; field_simp; ring
      rw [this, abs_mul, abs_of_pos (show (0 : ℝ) < 1 / (k + 1) by positivity)]
      calc |θ' - θ| * (1 / (k + 1)) ≤ ((k + 1) * (δ / 2)) * (1 / (k + 1)) :=
            mul_le_mul_of_nonneg_right hk' (by positivity)
        _ = δ / 2 := by field_simp
    have hK : 0 ≤ 8 * koebeGrowthConst := by have := koebeGrowthConst_pos; positivity
    calc ‖deriv f (cis θ')‖ ≤ 8 * koebeGrowthConst * ‖deriv f (cis θ'')‖ :=
          deriv_step hd hinj hδ hU hθ''mem h2
      _ ≤ 8 * koebeGrowthConst * ((8 * koebeGrowthConst) ^ k * ‖deriv f (cis θ)‖) :=
          mul_le_mul_of_nonneg_left (ih hθ''mem h1) hK
      _ = _ := by ring

/-- **The image of an arc is short**: its chord is at most the length of the arc times the
derivative at any of its points, up to the distortion of the chain. -/
theorem chord_le (k : ℕ) (hab : α ≤ β) {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Icc α β)
    (hk : β - α ≤ k * (δ / 2)) :
    ‖f (cis β) - f (cis α)‖ ≤ (8 * koebeGrowthConst) ^ k * ‖deriv f (cis θ₀)‖ * (β - α) := by
  have hder : ∀ x ∈ Icc α β, HasDerivWithinAt (fun θ : ℝ => f (cis θ))
      (deriv f (cis x) * (cis x * Complex.I)) (Icc α β) x := by
    intro x hx
    have hfx : DifferentiableAt ℂ f (cis x) :=
      hd.differentiableAt (Filter.mem_of_superset (ball_mem_nhds _ hδ) (hU x hx))
    have hcis : HasDerivAt (fun θ : ℝ => cis θ) (cis x * Complex.I) x := by
      have := ((hasDerivAt_id x).ofReal_comp.mul_const Complex.I).cexp
      simpa [cis] using this
    exact (hfx.hasDerivAt.comp x hcis).hasDerivWithinAt
  have hbd : ∀ x ∈ Ico α β, ‖deriv f (cis x) * (cis x * Complex.I)‖ ≤
      (8 * koebeGrowthConst) ^ k * ‖deriv f (cis θ₀)‖ := by
    intro x hx
    rw [norm_mul, norm_mul, norm_cis', Complex.norm_I, mul_one, mul_one]
    refine deriv_arc hd hinj hδ hU k hθ₀ (Ico_subset_Icc_self hx) ?_
    rw [abs_le]; constructor <;> linarith [hx.1, hx.2, hθ₀.1, hθ₀.2]
  exact norm_image_sub_le_of_norm_deriv_le_segment' hder hbd β ⟨hab, le_rfl⟩

end KArc

end IGBlueprint.Lib.N74_1Chart
