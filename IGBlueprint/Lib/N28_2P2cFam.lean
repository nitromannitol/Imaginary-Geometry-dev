import IGBlueprint.Lib.N28_2P2cComp

/-!
# Node 28.2, piece P2c: a measurable family of inlays

`exists_family`: open subsets `W t` of the half-plane with centres `c t`, measurable for the inclusions of discs. If
each `W t` has an inlay at `c t`, then one jointly measurable function of the parameter and the point agrees with all
these inlays, and one with the lifts of their arguments.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real
open IGBlueprint IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N28_2FinPer IGBlueprint.Lib.N28_2P2
open InteractingSLE
open SupercriticalConformalCovariance (IsConformalBijection)

namespace IGBlueprint.Lib.N28_2P2c

variable {N : Nest} {T : Type*} [MeasurableSpace T] {W : T → Set ℂ} {c : T → ℂ}

open scoped ComplexOrder in
/-- The normalized disk maps of the moved components with their inverses. -/
theorem exists_disks (hWo : ∀ t, IsOpen (W t)) (hWH : ∀ t, W t ⊆ H)
    (hWm : ∀ p r, MeasurableSet {t | closedBall p r ⊆ W t}) (hc : Measurable c)
    (hex : ∀ t, ∃ B β, Inlay N (W t) (c t) B β) :
    ∃ F φ : T → ℂ → ℂ, Measurable (fun q : T × ℂ => F q.1 q.2) ∧ (∀ z, Measurable fun t => φ t z) ∧
      ∀ t, IsConformalBijection (φ t) (cen W c t) (ball 0 1) ∧ φ t 0 = 0 ∧ ∀ w ∈ cen W c t, F t (φ t w) = w := by
  have hop := isOpen_cen (c := c) hWo
  have hsc : ∀ t, IsSimplyConnected (cen W c t) := fun t => by
    obtain ⟨B, β, h⟩ := hex t
    exact isSimplyConnected_of_isConformalBijection isOpen_H (moved h) isSimplyConnected_H
  have hcn : ∀ t, IsConnected (cen W c t) := fun t => by
    obtain ⟨B, β, h⟩ := hex t
    have e : (fun z => B z - c t) '' H = cen W c t := (moved h).2.image_eq
    rw [← e]
    exact ⟨⟨_, Complex.I, show 0 < Complex.I.im by simp, rfl⟩, isPreconnected_H.image _ (moved h).1.continuousOn⟩
  have h0 : ∀ t, (0 : ℂ) ∈ cen W c t := fun t => by
    obtain ⟨B, β, h⟩ := hex t
    have h1 := (moved h).2.mapsTo (show Complex.I ∈ H from show 0 < Complex.I.im by simp)
    simp only [h.base, sub_self] at h1
    exact h1
  have hne : ∀ t, cen W c t ≠ univ := fun t h => by
    have h1 : -c t ∈ cen W c t := h ▸ mem_univ _
    have h2 : -c t + c t ∈ connectedComponentIn (W t) (c t) := h1
    rw [neg_add_cancel] at h2
    have h3 : 0 < (0 : ℂ).im := hWH t (connectedComponentIn_subset _ _ h2)
    exact absurd h3 (by simp)
  obtain ⟨F, hF, -, hFm⟩ := exists_measurable_normalizedRiemannMap hop hcn hsc hne h0 (meas_disc_cen hWo hWm hc)
  obtain ⟨φ, hφ, -, hφm⟩ := exists_measurable_normalizedChart hop hcn hsc hne h0 (meas_disc_cen hWo hWm hc)
  have hb0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hl : ∀ t, ∀ w ∈ ball (0 : ℂ) 1, φ t (F t w) = w := fun t w hw => by
    obtain ⟨⟨f1, f2⟩, f3, f4⟩ := hF t
    obtain ⟨⟨g1, g2⟩, g3, g4⟩ := hφ t
    have hda : HasDerivAt (F t) (deriv (F t) 0) 0 := (f1.differentiableAt (isOpen_ball.mem_nhds hb0)).hasDerivAt
    have hdb : HasDerivAt (φ t) (deriv (φ t) 0) (F t 0) := by
      rw [f3]; exact (g1.differentiableAt ((hop t).mem_nhds (h0 t))).hasDerivAt
    have hpos : 0 < deriv (φ t ∘ F t) 0 := by rw [(hdb.comp 0 hda).deriv]; exact mul_pos g4 f4
    have hp := Complex.pos_iff.1 hpos
    exact isConformalBijection_unique_of_deriv_pos isOpen_ball hb0 (φ := φ t ∘ F t) (ψ := id)
      ⟨g1.comp f1 f2.mapsTo, g2.comp f2⟩ ⟨differentiableOn_id, bijOn_id _⟩
      (by rw [Function.comp_apply, f3, g3]) rfl hp.1 hp.2.symm
      (by rw [deriv_id]; exact one_pos) (by rw [deriv_id]; rfl) hw
  classical
  refine ⟨fun t z => if h : z ∈ ball (0 : ℂ) 1 then F t z else 0, φ, ?_, hφm, fun t => ⟨(hφ t).1, (hφ t).2.1, ?_⟩⟩
  · have hs : MeasurableSet {q : T × ℂ | q.2 ∈ ball (0 : ℂ) 1} := measurable_snd isOpen_ball.measurableSet
    refine Measurable.dite (s := {q : T × ℂ | q.2 ∈ ball (0 : ℂ) 1}) (f := fun q => F q.1.1 q.1.2) (g := fun _ => 0)
      ?_ measurable_const hs
    exact hFm.comp (f := fun q : {q : T × ℂ | q.2 ∈ ball (0 : ℂ) 1} => (q.1.1, (⟨q.1.2, q.2⟩ : ball (0 : ℂ) 1)))
      ((measurable_fst.comp measurable_subtype_coe).prodMk
        ((measurable_snd.comp measurable_subtype_coe).subtype_mk))
  · intro w hw
    obtain ⟨z, hz, rfl⟩ := (hF t).1.2.surjOn hw
    simp only [hl t z hz, hz, dite_true]

/-- **One measurable family for all inlays.** -/
theorem exists_family (hN : N.valid) (hWo : ∀ t, IsOpen (W t)) (hWH : ∀ t, W t ⊆ H)
    (hWm : ∀ p r, MeasurableSet {t | closedBall p r ⊆ W t}) (hc : Measurable c)
    (hex : ∀ t, ∃ B β, Inlay N (W t) (c t) B β) :
    ∃ (F : T → ℂ → ℂ) (a : T → ℂ → ℝ), Measurable (fun q : T × ℂ => F q.1 q.2) ∧
      Measurable (fun q : T × ℂ => a q.1 q.2) ∧
      ∀ t B β, Inlay N (W t) (c t) B β → EqOn (F t) B H ∧ EqOn (a t) β H := by
  obtain ⟨F₀, φ, hF₀, hφm, hφ⟩ := exists_disks hWo hWH hWm hc hex
  -- the rotation is read at the probes
  choose g hgm hg using fun n : ℕ => N27_3K2.exists_read hφm (w := fun t => prb n - c t) (measurable_const.sub hc)
  let u (t : T) : ℂ := -limUnder atTop fun n => g n t
  have hum : Measurable u := (StronglyMeasurable.limUnder fun n => (hgm n).stronglyMeasurable).measurable.neg
  let F (t : T) (z : ℂ) : ℂ := F₀ t (u t * QuantumZipper.CA.cayley z) + c t
  have hFm : Measurable fun q : T × ℂ => F q.1 q.2 :=
    (hF₀.comp (measurable_fst.prodMk ((hum.comp measurable_fst).mul (measurable_cayley.comp measurable_snd)))).add
      (hc.comp measurable_fst)
  have hFB : ∀ t B β, Inlay N (W t) (c t) B β → EqOn (F t) B H := fun t B β h => by
    obtain ⟨r, -, hr⟩ := exists_rot (hφ t).1 (hφ t).2.1 (moved h) (by rw [h.base, sub_self])
    obtain ⟨z, hz, hzn⟩ := h.probe hN (hWH t)
    have h1 : Tendsto (fun n => r * QuantumZipper.CA.cayley (z n)) atTop (𝓝 (r * -1)) := by
      have h2 : ContinuousAt QuantumZipper.CA.cayley 0 := (QuantumZipper.CA.differentiableAt_cayley (by simp)).continuousAt
      have h3 : QuantumZipper.CA.cayley 0 = -1 := by simp [QuantumZipper.CA.cayley]
      rw [← h3]
      exact (h2.tendsto.comp hz).const_mul r
    have h2 : u t = r := by
      have h3 : Tendsto (fun n => g n t) atTop (𝓝 (r * -1)) := h1.congr' (by
        filter_upwards [hzn] with n hn
        have h4 : prb n - c t ∈ cen W c t := by rw [← hn.2]; exact (moved h).2.mapsTo hn.1
        rw [hg n t ((hφ t).1.1.differentiableAt ((isOpen_cen hWo t).mem_nhds h4)).continuousAt, ← hn.2, hr _ hn.1])
      show -limUnder atTop (fun n => g n t) = r
      rw [h3.limUnder_eq]; ring
    intro w hw
    show F₀ t (u t * QuantumZipper.CA.cayley w) + c t = B w
    rw [h2, ← hr w hw, (hφ t).2.2 _ ((moved h).2.mapsTo hw), sub_add_cancel]
  obtain ⟨θ, hθ, hθL⟩ := N4_6LiftCode.exists_physical_lift_code hFm
  refine ⟨F, fun t z => θ (t, z) - limUnder atTop fun n => θ (t, prb n), hFm, ?_, fun t B β h =>
    ⟨hFB t B β h, ?_⟩⟩
  · have h1 : Measurable fun t => limUnder atTop fun n => θ (t, prb n) :=
      (StronglyMeasurable.limUnder fun n =>
        (hθ.comp (measurable_id.prodMk measurable_const)).stronglyMeasurable).measurable
    exact hθ.sub (h1.comp measurable_fst)
  · have he := hFB t B β h
    have hL := hθL t (h.holo.congr he) (h.bij.injOn.congr he.symm)
    have hint : ∀ z ∈ H, ∃ n : ℤ, θ (t, z) - β z = n * fullTurn := fun z hz => by
      have h1 := hL.2 z hz
      rw [he.deriv isOpen_H hz] at h1
      exact N27_1Fin.argOf_diff h1 (h.lift.2 z hz)
    have hk : ∀ z ∈ H, θ (t, z) - β z = θ (t, Complex.I) - β Complex.I := fun z hz =>
      N29_1.connected_turn_constant isPreconnected_H (hL.1.sub h.lift.1) hint hz (show 0 < Complex.I.im by simp)
    set κ := θ (t, Complex.I) - β Complex.I
    have h1 : Tendsto (fun n => β (prb n)) atTop (𝓝 0) := by
      obtain ⟨ε, hε, hb⟩ := half_ball hN
      have h2 := h.flat 0 ⟨hN.2.2.1.1, hN.2.2.1.2.1⟩
      rw [Complex.ofReal_zero] at h2
      refine h2.comp (tendsto_nhdsWithin_iff.2 ⟨prb_tendsto, ?_⟩)
      filter_upwards [prb_tendsto.eventually (isOpen_ball.mem_nhds (mem_ball_self hε))] with n hn
      exact hb _ hn (prb_mem n)
    have h2 : Tendsto (fun n => θ (t, prb n)) atTop (𝓝 (0 + κ)) := by
      refine (h1.add_const κ).congr fun n => ?_
      rw [← hk _ (prb_mem n)]; ring
    intro z hz
    show θ (t, z) - limUnder atTop (fun n => θ (t, prb n)) = β z
    rw [h2.limUnder_eq, zero_add, ← hk z hz]; ring

end IGBlueprint.Lib.N28_2P2c
