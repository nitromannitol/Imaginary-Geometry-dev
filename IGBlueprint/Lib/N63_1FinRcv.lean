import IGBlueprint.Lib.N63_1FinRfl
import IGBlueprint.Lib.N63_1FinCor
import IGBlueprint.Lib.N63_1FinWgt
import IGBlueprint.Lib.N63_1FinShr

/-!
# Node 63.1: the cap at a contact

`cap_at`: a chart `C` of the disk, a map `Ψ` of the half-plane which is real near `y₀`, and a wall with an increasing clock give a cap at `y₀`: the
map `C ∘ Ψ` is injective on it and its bank is a piece of the wall.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N63_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_2Fin (LocArc Fol)
open IGBlueprint.Lib.N62_8Fin (real_mem_rim mem_rim F_eq value_cont isCompact_rim map_arc)

theorem ray_open (e : Side) : IsOpen e.ray := by
  cases e
  · rw [show Side.left.ray = Iio 0 from ext fun x => N29_7Fin.mem_ray.2]; exact isOpen_Iio
  · rw [show Side.right.ray = Ioi 0 from ext fun x => N29_7Fin.mem_ray.1]; exact isOpen_Ioi

theorem rim_eq {d : Receiver} {p : Sph} (hp : p ∈ d.rim) : ∃ z : ℂ, p = pt z ∧ 0 ≤ z.im ∧ ‖z - d.center‖ ≤ d.radius := by
  have h1 : IsCompact (pt '' (closedBall (d.center : ℂ) d.radius ∩ {z : ℂ | 0 ≤ z.im})) :=
    ((isCompact_closedBall _ _).inter_right (isClosed_le continuous_const Complex.continuous_im)).image OnePoint.continuous_coe
  have h2 : onSphere d.cap ⊆ pt '' (closedBall (d.center : ℂ) d.radius ∩ {z : ℂ | 0 ≤ z.im}) := by
    rintro _ ⟨z, hz, rfl⟩
    rw [N62_8Fin.cap_points] at hz
    exact ⟨z, ⟨ball_subset_closedBall hz.2, (show 0 < z.im from hz.1).le⟩, rfl⟩
  obtain ⟨z, ⟨h3, h4⟩, rfl⟩ := closure_minimal h2 h1.isClosed hp
  exact ⟨z, rfl, h4, mem_closedBall_iff_norm.1 h3⟩

/-- **The cap at a contact.** -/
theorem cap_at {C Ψ : SphereMap} {W : Window} (hC : Extended C half (onSphere W)) (hΨ : Inc Ψ) {e : Side} {y₀ : ℝ}
    (hr : ∀ᶠ y in 𝓝 y₀, ∃ p : ℝ, Ψ (realPt y) = realPt p ∧ p ∈ e.ray) {a : Passage} (hI : a.I = univ) (hl : ∀ t, LocArc a.pos t)
    {T : ℝ → ℝ} (hT : ContinuousOn T e.ray) (hTm : StrictMonoOn (fun y => e.sign * T y) e.ray)
    (hw : ∀ y ∈ e.ray, C (realPt y) = pt (a.pos (T y))) (arg : ℂ → ℝ) :
    ∃ r₀ > 0, ∀ r, 0 < r → r ≤ r₀ → let d : Receiver := ⟨y₀, r, e, C ∘ Ψ, arg⟩
      ContinuousOn d.F d.rim ∧ InjOn d.F d.rim ∧ MapsTo d.F d.rim (onSphere ⊤) ∧
        ∃ u ∈ a.I, ∃ v ∈ a.I, u < v ∧ Icc u v ⊆ a.I ∧ InjOn a.pos (Icc u v) ∧ d.bankArc = a.piece u v := by
  have hr' : ∀ᶠ y in 𝓝 y₀, Ψ (realPt y) ∈ range realPt := hr.mono fun y ⟨p, h, _⟩ => ⟨p, h.symm⟩
  obtain ⟨⟨r₁, hr₁, HB⟩, -⟩ := hΨ.near hr'
  set ψ : ℝ → ℝ := fun y => (value (Ψ (realPt y))).re with hψ
  have hψe : ∀ y p, Ψ (realPt y) = realPt p → ψ y = p := fun y p h => by
    show (value (Ψ (realPt y))).re = p; rw [h]; exact Complex.ofReal_re p
  obtain ⟨r₂, hr₂, h2⟩ := Metric.eventually_nhds_iff_ball.1 hr
  have h2' : ∀ y ∈ ball y₀ r₂, Ψ (realPt y) = realPt (ψ y) ∧ ψ y ∈ e.ray := fun y hy => by
    obtain ⟨p, h3, h4⟩ := h2 y hy
    have := hψe y p h3
    rw [this]; exact ⟨h3, h4⟩
  have hbo : (ball y₀ r₂).OrdConnected := by rw [Real.ball_eq_Ioo]; exact ordConnected_Ioo
  have hψm : StrictMonoOn ψ (ball y₀ r₂) := hΨ.mono isOpen_ball hbo fun y hy => ⟨_, (h2' y hy).1.symm⟩
  have hψc : ContinuousOn ψ (ball y₀ r₂) := fun y hy => by
    obtain ⟨-, d, -, hd⟩ := hΨ.near (Filter.mem_of_superset (isOpen_ball.mem_nhds hy) fun x hx => ⟨_, (h2' x hx).1.symm⟩)
    exact hd.continuousAt.continuousWithinAt
  -- the wall is injective near the contact
  obtain ⟨δ, hδ, hac, hai⟩ := hl (T (ψ y₀))
  have hTc : ContinuousAt (fun y => T (ψ y)) y₀ := by
    have h3 := h2' y₀ (mem_ball_self hr₂)
    exact ContinuousAt.comp (f := ψ) (hT.continuousAt ((ray_open e).mem_nhds h3.2)) (hψc.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hr₂)))
  obtain ⟨r₃, hr₃, h3⟩ := Metric.eventually_nhds_iff_ball.1 (hTc.eventually (Icc_mem_nhds (show T (ψ y₀) - δ < T (ψ y₀) by linarith)
    (show T (ψ y₀) < T (ψ y₀) + δ by linarith)))
  refine ⟨min r₁ (min (r₂ / 2) (r₃ / 2)), by positivity, fun r h0 hle => ?_⟩
  have hle1 : r ≤ r₁ := hle.trans (min_le_left _ _)
  have hle2 : r < r₂ := by have := hle.trans ((min_le_right _ _).trans (min_le_left _ _)); linarith
  have hle3 : r < r₃ := by have := hle.trans ((min_le_right _ _).trans (min_le_right _ _)); linarith
  intro d
  obtain ⟨b1, b2, -⟩ := HB r h0 hle1
  have hrim : d.rim ⊆ pt '' (closedBall (y₀ : ℂ) r ∩ closure H) := fun p hp => by
    obtain ⟨z, rfl, hz, hz'⟩ := rim_eq hp
    exact ⟨z, ⟨mem_closedBall_iff_norm.2 hz', N29_7Fin.mem_clH.2 hz⟩, rfl⟩
  have hcl : d.rim ⊆ closure half := fun p hp => by
    obtain ⟨z, rfl, hz, -⟩ := rim_eq hp; exact N4_5.pt_mem_closure_half hz
  -- the points of the rim
  have hcase : ∀ p ∈ d.rim, p ∈ half ∨ ∃ y ∈ ball y₀ r₂, y ∈ ball y₀ r₃ ∧ p = realPt y := fun p hp => by
    obtain ⟨z, rfl, hz, hz'⟩ := rim_eq hp
    rcases hz.eq_or_lt with h | h
    · right
      have hz2 : z = ((z.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [← h])
      have h4 := re_mem (mem_closedBall_iff_norm.2 hz')
      exact ⟨z.re, by rw [mem_ball, Real.dist_eq]; exact h4.trans_lt hle2, by rw [mem_ball, Real.dist_eq]; exact h4.trans_lt hle3, congrArg pt hz2⟩
    · exact Or.inl ⟨z, h, rfl⟩
  have hval : ∀ y ∈ ball y₀ r₂, C (Ψ (realPt y)) = pt (a.pos (T (ψ y))) := fun y hy => by
    obtain ⟨h4, h5⟩ := h2' y hy; rw [h4, hw _ h5]
  have hF1 : ContinuousOn d.F d.rim := hC.2.comp (hΨ.cont.mono hcl) fun p hp => hΨ.maps (hcl hp)
  have hF3 : MapsTo d.F d.rim (onSphere ⊤) := fun p hp => by
    rcases hcase p hp with h | ⟨y, hy, -, rfl⟩
    · obtain ⟨w, -, hw⟩ := hC.1.2.2.1.mapsTo (hΨ.up h)
      exact ⟨w, mem_univ _, hw⟩
    · exact ⟨_, mem_univ _, (hval y hy).symm⟩
  have hF2 : InjOn d.F d.rim := by
    have key : ∀ p ∈ d.rim, ∀ y ∈ ball y₀ r₂, p ∈ half → C (Ψ p) ≠ C (Ψ (realPt y)) := fun p hp y hy h h' => by
      have h4 := hC.1.2.2.1.mapsTo (hΨ.up h)
      rw [h', (h2' y hy).1] at h4
      exact N7_3Fin.realPt_not_half _ (N36_2Fin.bd_of hC (pole_not _) _ (N7_3Fin.realPt_mem _) h4)
    intro p hp q hq hpq
    have hpq : C (Ψ p) = C (Ψ q) := hpq
    rcases hcase p hp with h | ⟨y, hy, hy3, rfl⟩ <;> rcases hcase q hq with h' | ⟨y', hy', hy3', rfl⟩
    · exact hΨ.inj h h' (hC.1.2.2.1.injOn (hΨ.up h) (hΨ.up h') hpq)
    · exact absurd hpq (key p hp y' hy' h)
    · exact absurd hpq.symm (key q hq y hy h')
    · rw [hval y hy, hval y' hy'] at hpq
      have h4 := hai (h3 y hy3) (h3 y' hy3') (OnePoint.coe_injective hpq)
      have h5 := hTm.injOn (h2' y hy).2 (h2' y' hy').2 (show e.sign * _ = e.sign * _ by rw [h4])
      rw [hψm.injOn hy hy' h5]
  refine ⟨hF1, hF2, hF3, ?_⟩
  -- the bank
  set f : ℝ → Sph := fun y => realPt (y₀ + e.sign * y) with hf
  have hfc : Continuous f := OnePoint.continuous_coe.comp (by fun_prop)
  have hsy : ∀ y ∈ Icc (-r) r, |e.sign * y| ≤ r := fun y hy => by
    rw [abs_mul, show |e.sign| = 1 by cases e <;> simp [Side.sign], one_mul]; exact abs_le.2 hy
  have hfm : MapsTo f (Icc (-r) r) d.rim := fun y hy => by
    have h4 := abs_le.1 (hsy y hy)
    exact real_mem_rim (show y₀ + e.sign * y ∈ Icc (y₀ - r) (y₀ + r) from ⟨by linarith [h4.1], by linarith [h4.2]⟩) h0
  have hb2 : ∀ y ∈ Icc (-r) r, y₀ + e.sign * y ∈ ball y₀ r₂ := fun y hy => by
    rw [mem_ball, Real.dist_eq, add_sub_cancel_left]; exact (hsy y hy).trans_lt hle2
  have hb3 : ∀ y ∈ Icc (-r) r, y₀ + e.sign * y ∈ ball y₀ r₃ := fun y hy => by
    rw [mem_ball, Real.dist_eq, add_sub_cancel_left]; exact (hsy y hy).trans_lt hle3
  set α : ℝ → ℂ := fun y => value (d.F (f y)) with hα
  have hαc : ContinuousOn α (Icc (-r) r) := value_cont hF3 hF1 hfc.continuousOn hfm
  have h1 : d.bankArc = N28_2Fin.arc α (-r) r := by
    have hl : linePiece (d.center - d.s.sign * r) (d.center + d.s.sign * r) = Curve.ofFun fun t => f (-r + (r - -r) * t) := by
      refine N1_2.ofFun_congr fun t _ => ?_
      rw [hf]; dsimp only; congr 1; ring
    have hs : ∀ t ∈ unitInterval, -r + (r - -r) * t ∈ Icc (-r) r := fun t ht => ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
    have hq : Continuous fun t => f (-r + (r - -r) * t) := hfc.comp (by fun_prop)
    show (linePiece (d.center - d.s.sign * r) (d.center + d.s.sign * r)).map d.F = _
    rw [hl, map_arc hF3 hF1 hq.continuousOn fun t ht => hfm (hs t ht)]
    rfl
  set ρ : ℝ → ℝ := fun y => T (ψ (y₀ + e.sign * y)) with hρ
  have hρc : ContinuousOn ρ (Icc (-r) r) := hT.comp (hψc.comp (by fun_prop) hb2) fun y hy => (h2' _ (hb2 y hy)).2
  have hρm : StrictMonoOn ρ (Icc (-r) r) := by
    intro y hy y' hy' hyy
    have m2 := hb2 y hy
    have m2' := hb2 y' hy'
    show T (ψ (y₀ + e.sign * y)) < T (ψ (y₀ + e.sign * y'))
    cases e with
    | left =>
      have h4 := hTm (h2' _ m2').2 (h2' _ m2).2 (hψm m2' m2 (by simp only [Side.sign]; linarith))
      simp only [Side.sign] at h4 ⊢; linarith
    | right =>
      have h4 := hTm (h2' _ m2).2 (h2' _ m2').2 (hψm m2 m2' (by simp only [Side.sign]; linarith))
      simp only [Side.sign] at h4 ⊢; linarith
  have m1 : -r ∈ Icc (-r) r := ⟨le_rfl, by linarith⟩
  have m2 : r ∈ Icc (-r) r := ⟨by linarith, le_rfl⟩
  have hsub : Icc (ρ (-r)) (ρ r) ⊆ Icc (T (ψ y₀) - δ) (T (ψ y₀) + δ) := Icc_subset_Icc (h3 _ (hb3 _ m1)).1 (h3 _ (hb3 _ m2)).2
  refine ⟨ρ (-r), hI ▸ mem_univ _, ρ r, hI ▸ mem_univ _, hρm m1 m2 (by linarith), fun _ _ => hI ▸ mem_univ _, hai.mono hsub, ?_⟩
  rw [h1]
  exact N28_2Fin.arc_of_fol (by linarith) hαc (hac.mono hsub) ⟨hρc, hρm, fun y hy => OnePoint.coe_injective
    ((hval _ (hb2 y hy)).symm.trans (F_eq hF3 (hfm hy)))⟩

end IGBlueprint.Lib.N63_1Fin
