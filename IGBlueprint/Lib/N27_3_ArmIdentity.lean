import IGBlueprint.Lib.N27_3_OwnPhase
import IGBlueprint.Lib.N27_3_FlatDiff
import IGBlueprint.Lib.N27_3PanelDefs
import IGBlueprint.Lib.N27_3CapCover
import IGBlueprint.Lib.N27_3CapWitness
import IGBlueprint.Lib.N4_6FieldCompose
import IGBlueprint.Lib.N4_6FieldRead
import IGBlueprint.Lib.N21_3ExtLog
import IGBlueprint.Lib.N30_1SelectedCut

/-!
# The own field of the flank, read through a collar chart (node 27.3)

The own-field coordinate of an exit from an opening is the pullback of the field by the flank chart
composed with the inverse of the collar map, with correction minus `chi k` times the argument of the
composed chart.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical ComplexConjugate

namespace IGBlueprint.Lib.N27_3

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N25_6 (exteriorPhase)

/-- The inverse of a collar map tends to `0` at `0` along a set inside the image of `H`. -/
theorem collar_inverse_tendsto {q F : ℂ → ℂ} {r : ℝ} (hq : CollarMap q r) (hr : 0 < r)
    {U : Set ℂ} (hUq : U ⊆ q '' H) (hF : ∀ u ∈ H, F (q u) = u) :
    Tendsto F (𝓝[U] (0 : ℂ)) (𝓝 0) := by
  have hUH : U ⊆ H := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := hUq hw
    exact hq.mapsH hu
  refine Metric.tendsto_nhdsWithin_nhds.2 fun ε hε => ?_
  set r₁ : ℝ := min ε (r / 2) with hr₁
  have hr₁0 : 0 < r₁ := lt_min hε (half_pos hr)
  have hsub : ball (0 : ℂ) r₁ ⊆ H ∪ ball (0 : ℂ) r :=
    (ball_subset_ball ((min_le_right _ _).trans (half_le_self hr.le))).trans subset_union_right
  have han : AnalyticOnNhd ℂ q (ball (0 : ℂ) r₁) := by
    refine DifferentiableOn.analyticOnNhd (hq.diff.mono hsub) isOpen_ball
  have hopen : IsOpen (q '' ball (0 : ℂ) r₁) := by
    rcases han.is_constant_or_isOpen (convex_ball (0 : ℂ) r₁).isPreconnected with ⟨c, hc⟩ | h
    · exfalso
      have hmem : ∀ t : ℝ, 0 < t → t < r₁ → ((t : ℂ) * Complex.I) ∈ ball (0 : ℂ) r₁ ∧
          ((t : ℂ) * Complex.I) ∈ H := by
        intro t ht htr
        refine ⟨?_, ?_⟩
        · rw [mem_ball_zero_iff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
            Real.norm_eq_abs, abs_of_pos ht]
          exact htr
        · show 0 < ((t : ℂ) * Complex.I).im
          simpa using ht
      obtain ⟨b1, h1⟩ := hmem (r₁ / 2) (by linarith) (by linarith)
      obtain ⟨b2, h2⟩ := hmem (r₁ / 3) (by linarith) (by linarith)
      have h := hq.inj (Or.inl h1) (Or.inl h2) ((hc _ b1).trans (hc _ b2).symm)
      have h' := congrArg Complex.im h
      simp at h'
      linarith
    · exact h _ Subset.rfl isOpen_ball
  have h0 : (0 : ℂ) ∈ q '' ball (0 : ℂ) r₁ := ⟨0, mem_ball_self hr₁0, hq.zero⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hopen 0 h0
  refine ⟨δ, hδ, fun w hwU hwd => ?_⟩
  obtain ⟨u, hu, hqu⟩ := hball (mem_ball.2 hwd)
  have hw : 0 < w.im := hUH hwU
  have hur : ‖u‖ < r := lt_of_lt_of_le (mem_ball_zero_iff.1 hu)
    ((min_le_right _ _).trans (half_le_self hr.le))
  have huH : u ∈ H := by
    show 0 < u.im
    rcases lt_trichotomy u.im 0 with h | h | h
    · exfalso
      have hcu : conj u ∈ H := by
        show 0 < (conj u).im
        rw [Complex.conj_im]
        linarith
      have hsym := collar_conj (t := 0) (ε := r) hq hr (by simp) u
        (by rw [Complex.ofReal_zero, mem_ball_zero_iff]; exact hur)
      have h1 : 0 < (q (conj u)).im := hq.mapsH hcu
      rw [hsym, Complex.conj_im, hqu] at h1
      linarith
    · exfalso
      have hre : u = ((u.re : ℝ) : ℂ) := Complex.ext rfl (by simpa using h)
      have hmem : u.re ∈ Ioo (-r) r := abs_lt.1 ((Complex.abs_re_le_norm u).trans_lt hur)
      have h1 := (hq.real u.re hmem).1
      rw [← hre, hqu] at h1
      linarith
    · exact h
  have hFw : F w = u := by rw [← hqu]; exact hF u huH
  rw [hFw, dist_zero_right]
  exact (mem_ball_zero_iff.1 hu).trans_le (min_le_left _ _)

/-- The own-field identity of the flank: step 6 of the own-arm piece. -/
theorem arm_identity {k : ℝ} (hk : flowing k) (d : Background) (z₀ : ℂ) (θ₀ : ℝ) (h : Fld d.U)
    (V : Window) (hV : V ≤ d.U) (b : PlaneRay) (s : ℝ) (f : ℂ → ℂ) (g : ℂ → ℝ) (j : ℤ)
    (ρ : ℝ) (hflank : LaunchFlank b s k f g j ρ) (hfV : ∀ u ∈ H, f u + z₀ ∈ points V)
    (o : Opening) (ho : o.a = b.lifted (Seed.flow k 0 0).ρ s) {N : Nest} (hN : o.usable N)
    {q : ℂ → ℂ} {r : ℝ} (hq : CollarMap q r) (hqf : ∀ u ∈ H, q u = o.inv (b.jCoord s (f u)))
    (hNq : closure (points N.outer.inside) ⊆ q '' (H ∪ Complex.ofReal '' Ioo (-r) r))
    {F : ℂ → ℂ} {A : ℂ → ℝ} (hF : ∀ u ∈ H, F (q u) = u) (hA : Lift (q '' H) F A)
    (hA0 : Tendsto A (𝓝[q '' H] 0) (𝓝 0)) :
    (o.fromExit N (Seed.flow k 0 0) s
        (b, moveField (around d.U z₀) z₀ (θ₀ * (Seed.flow k 0 0).σ) h)).2 =
      pullAdd N.middle.inside (fun w => f (F w) + z₀)
        (fun w => θ₀ * chi k - chi k * (g (F w) + A w + (j : ℝ) * fullTurn))
        (restrictField V h) := by
  obtain ⟨-, -, hfd, hfi, hfm, -, -, -, -, -, hrec, -, δ, θ, hδc, hδ, hδ0, hθ0, hlift, hg, -⟩ :=
    hflank
  have hHo : IsOpen H := isOpen_halfPlane
  set U := points N.outer.inside with hU
  have hUo : IsOpen U := N.outer.inside.isOpen
  have hNv : N.valid := hN.2.1
  have hUH : U ⊆ H := points_subset_H hNv.2.2.1
  have h0U : (0 : ℂ) ∈ closure U := N27_1.zero_mem_closure_points hNv.2.2.1
  have hr : 0 < r := by
    obtain ⟨u, hu, hqu⟩ := hNq h0U
    rcases hu with hu | ⟨t, ht, -⟩
    · have h1 : 0 < (q u).im := hq.mapsH hu
      rw [hqu] at h1
      exact absurd h1 (by simp)
    · linarith [ht.1, ht.2]
  have hUq : U ⊆ q '' H := by
    intro w hw
    obtain ⟨u, hu, rfl⟩ := hNq (subset_closure hw)
    rcases hu with hu | ⟨t, ht, rfl⟩
    · exact mem_image_of_mem q hu
    · have h1 := (hq.real t ht).1
      have h2 : 0 < (q t).im := hUH hw
      linarith
  have hFq : ∀ w ∈ U, F w ∈ H ∧ q (F w) = w := by
    intro w hw
    obtain ⟨u, hu, rfl⟩ := hUq hw
    rw [hF u hu]
    exact ⟨hu, rfl⟩
  have hqd : DifferentiableOn ℂ q H := hq.diff.mono subset_union_left
  have hqi : InjOn q H := hq.inj.mono subset_union_left
  have hFd : DifferentiableOn ℂ F U := by
    have h1 : ∀ z ∈ H, Function.invFunOn q H (q z) = z := fun z hz => hqi.leftInvOn_invFunOn hz
    have h2 := SmallGammaGeodesics.CC.differentiableOn_leftInv hHo hqd hqi h1
    refine (h2.mono hUq).congr fun w hw => ?_
    obtain ⟨u, hu, rfl⟩ := hUq hw
    rw [hF u hu, h1 u hu]
  have hFm : MapsTo F U H := fun w hw => (hFq w hw).1
  have hFi : InjOn F U := fun a ha c hc hac => by
    rw [← (hFq a ha).2, ← (hFq c hc).2, hac]
  -- the opening chart on the flank
  have hz : 0 < o.z.im := by linarith [hN.1.2.1, hN.1.2.2.1]
  have hz0 : o.z ≠ 0 := fun h => by simp [h] at hz
  have hP : ‖o.poleImage‖ = 1 := by
    rw [Opening.poleImage, norm_div, norm_mul, show ‖cis o.a.w‖ = 1 from Complex.norm_exp_ofReal_mul_I _, one_mul,
      show star o.z = conj o.z from rfl, Complex.norm_conj, div_self (norm_ne_zero_iff.2 hz0)]
  have hchart : ∀ w ∈ U, f (F w) = localCoord (b.inv s) (o.f w) ∧
      b.jCoord s (f (F w)) = o.f w := by
    intro w hw
    have huH := (hFq w hw).1
    have hmem := hfm huH
    rw [← N21_3.exterior_eq hrec] at hmem
    obtain ⟨x, hx, hxe⟩ := hmem
    have hjx : b.jCoord s (f (F w)) = x := by rw [← hxe]; exact N21_3.jCoord_chart hrec hx
    have hxlt : ‖x‖ < 1 := by
      obtain ⟨hx1, -⟩ := hx
      exact mem_ball_zero_iff.1 hx1
    have hxP : x - o.poleImage ≠ 0 := fun h => by
      rw [sub_eq_zero.1 h, hP] at hxlt
      exact lt_irrefl _ hxlt
    have hzz : star o.z - o.z ≠ 0 := by
      intro h
      have h' := congrArg Complex.im h
      rw [Complex.sub_im, show star o.z = conj o.z from rfl, Complex.conj_im,
        Complex.zero_im] at h'
      linarith
    have hP0 : o.poleImage ≠ 0 := fun h => by simp [h] at hP
    have hof : o.f (o.inv x) = x := by
      have e1 : o.inv x - o.z = x * (star o.z - o.z) / (x - o.poleImage) := by
        unfold Opening.inv
        field_simp
        ring
      have e2 : o.inv x - star o.z = o.poleImage * (star o.z - o.z) / (x - o.poleImage) := by
        unfold Opening.inv
        field_simp
        ring
      unfold Opening.f
      rw [e1, e2]
      field_simp
    have hwx : o.f w = x := by
      conv_lhs => rw [← (hFq w hw).2]
      rw [hqf _ huH, hjx, hof]
    refine ⟨?_, ?_⟩
    · rw [hwx, ← hxe]; rfl
    · rw [hjx, hwx]
  have hAU : Lift U F A := ⟨hA.1.mono hUq, fun w hw => hA.2 w (hUq hw)⟩
  have hphase := fun w (hw : w ∈ U) =>
    own_phase hk hrec ho hN hfd hfm δ θ hδc hδ hδ0 hθ0 hlift F A hFd hFm
      (fun w hw => (hchart w hw).1) (fun w hw => (hchart w hw).2) hAU
      (hA0.mono_left (nhdsWithin_mono _ hUq))
      (collar_inverse_tendsto hq hr hUq hF) hw
  -- composition of the two pullbacks
  have hMU : points N.middle.inside ⊆ U := N27_1.points_subset_of_within hNv.2.2.2.2
  have hfFd : DifferentiableOn ℂ (fun w => f (F w)) (points N.middle.inside) :=
    hfd.comp (hFd.mono hMU) (hFm.mono_left hMU)
  have hfFi : InjOn (fun w => f (F w)) (points N.middle.inside) :=
    hfi.comp (hFi.mono hMU) (hFm.mono_left hMU)
  have hga : ∀ w ∈ points N.middle.inside,
      -chi k * (exteriorPhase b s (f (F w)) - 2 * δ (F w) + θ (F w) + A w) =
        -chi k * (g (F w) + A w + (j : ℝ) * fullTurn) := by
    intro w hw
    rw [hg _ (hFm (hMU hw))]
    ring
  have hgF : ContinuousOn (fun w => exteriorPhase b s (f (F w)) - 2 * δ (F w) + θ (F w) + A w)
      (points N.middle.inside) :=
    (hlift.1.comp (hFd.continuousOn.mono hMU) (hFm.mono_left hMU)).add (hAU.1.mono hMU)
  have hcompd : DifferentiableOn ℂ (fun w => f (F w) + z₀) (points N.middle.inside) :=
    hfFd.add_const z₀
  have hcompi : InjOn (fun w => f (F w) + z₀) (points N.middle.inside) := fun a ha c hc hac =>
    hfFi ha hc (add_right_cancel hac)
  have hcompm : MapsTo (fun w => f (F w) + z₀) (points N.middle.inside) (points V) :=
    fun w hw => hfV _ (hFm (hMU hw))
  set a₁ : ℂ → ℝ := fun w => -chi k * (exteriorPhase b s (f (F w)) - 2 * δ (F w) + θ (F w) + A w)
    with ha₁
  have ha₁c : ContinuousOn a₁ (points N.middle.inside) := continuousOn_const.mul hgF
  have hW : ∀ w, w ∈ points (around d.U z₀) ↔ w + z₀ ∈ points d.U := fun w =>
    N30_1SelectedCut.mem_around_iff
  have hmv : MapsTo (fun w => w + z₀) (points (around d.U z₀)) (points d.U) := fun w hw =>
    (hW w).1 hw
  have hfFm : MapsTo (fun w => f (F w)) (points N.middle.inside) (points (around d.U z₀)) :=
    fun w hw => (hW _).2 (hV (hcompm hw))
  have hstep := N4_6FieldCompose.pullAdd_comp (U := d.U) (V := around d.U z₀)
    (W := N.middle.inside) (f := fun w => w + z₀) (g := fun w => f (F w))
    (a := fun _ => θ₀ * (Seed.flow k 0 0).σ) (b := a₁)
    (differentiableOn_id.add_const z₀) (fun a _ c _ hac => add_right_cancel hac) hmv
    continuousOn_const hfFd hfFi hfFm ha₁c h
  have hsum : ContinuousOn (fun w => θ₀ * (Seed.flow k 0 0).σ + a₁ w) (points N.middle.inside) :=
    continuousOn_const.add ha₁c
  have hσ : (Seed.flow k 0 0).σ = chi k := rfl
  have hR := pullAdd_restrict_any (U := d.U) (V := V) (W := N.middle.inside)
    (f := fun w => f (F w) + z₀)
    (a := fun w => θ₀ * chi k - chi k * (g (F w) + A w + (j : ℝ) * fullTurn))
    hcompm hV hcompd hcompi (by
      refine (hσ ▸ hsum).congr fun w hw => ?_
      rw [ha₁]
      dsimp only
      rw [hg _ (hFm (hMU hw))]
      ring) h
  rw [hR]
  unfold Opening.fromExit moveField
  dsimp only
  refine (N4_6FieldRead.pullAdd_congr_on (f := localCoord (b.inv s) ∘ o.f)
    (g := fun w => f (F w)) _ (fun w hw => ((hchart w (hMU hw)).1).symm)
    (a := fun w => o.windowTerm N (Seed.flow k 0 0).q (Seed.flow k 0 0).b w -
      b.chartTerm (Seed.flow k 0 0) s ((localCoord (b.inv s) ∘ o.f) w)) (b := a₁)
    (fun w hw => hphase w (hMU hw))).trans (hstep.trans ?_)
  refine N4_6FieldRead.pullAdd_congr_on _ (fun w _ => rfl) (fun w hw => ?_)
  rw [ha₁, hσ]
  dsimp only
  rw [hg _ (hFm (hMU hw))]
  ring

end IGBlueprint.Lib.N27_3
