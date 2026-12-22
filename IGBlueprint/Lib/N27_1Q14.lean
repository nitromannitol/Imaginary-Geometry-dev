import IGBlueprint.Lib.N27_1Q14Hist
import IGBlueprint.Lib.N27_3K12
import IGBlueprint.Lib.N43_1FinGr
import IGBlueprint.Lib.N27_3K1
import IGBlueprint.S22
import IGBlueprint.S23

/-!
# Node 27.1, piece Q14: the field given the past of the receiver

`posterior`: given the history of a ray at a constant time, the field is a free field in the complement of the
past. Its mean has the value of a flow line on both banks of the past at every earlier time, also at a point
which later lies in a closed pocket.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N27_1Q14

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N27_3K1
open IGBlueprint.Lib.N22_1Fin (SamePast absolute_absolute)
open IGBlueprint.Lib.N25_1Fin (Rg)

theorem same_trans {a b c : PlaneRay} {T : ℝ} (h1 : SamePast a b T) (h2 : SamePast b c T) : SamePast a c T :=
  ⟨h1.U.trans h2.U, h1.X.trans h2.X, h1.η.trans h2.η⟩

/-- Rays with the same history at a time have the same past before. -/
theorem same_of_absolute {a b : PlaneRay} {q s : ℝ} (h : a.absolute q = b.absolute q) (hs : s ≤ q) :
    SamePast a b s := by
  have h1 := SamePast.absolute a q
  rw [h] at h1
  exact (same_trans h1 (SamePast.absolute b q).symm).mono hs

/-- **The value on a bank.** `g'` is the mean at an earlier time, `g` the mean at the later time. -/
theorem bank_value {k θ : ℝ} (hk : flowing k) {z : ℂ} {e : PlaneRay} (hf : N29_7Fin.Fine e) {s : ℝ} {d : Side}
    {y₀ r u : ℝ} (hI : y₀ + u + e.U s ∈ d.select (Ioo (-e.X s) 0) (Ioo 0 (2 * π - e.X s))) {g g' : ℂ → ℝ}
    (h1 : ∀ t : ℝ, Tendsto (fun y => g' (chE (e.trace s) y + z) + θ * chi k -
      e.extMean (.flow k 0 0) s (chE (e.trace s) y)) (𝓝[IGBlueprint.H] (t : ℂ)) (𝓝 0))
    (h2 : Tendsto (fun w => g (Complex.exp (N29_7Fin.Psi e s (y₀ + w)) + z) -
      g' (Complex.exp (N29_7Fin.Psi e s (y₀ + w)) + z)) (𝓝[halfDisk r] (u : ℂ)) (𝓝 0)) :
    Tendsto (fun w => g (Complex.exp (N29_7Fin.Psi e s (y₀ + w)) + z) + θ * chi k -
        chi k * (N29_7Fin.Lam e s (y₀ + w, y₀ + w) + (N29_7Fin.Psi e s (y₀ + w)).im))
      (𝓝[halfDisk r] (u : ℂ)) (𝓝 (d.sign * lam k)) := by
  have hg := hf.gen
  have hp := N26_1Fin.flow_good k hk
  have hin : ∀ w ∈ halfDisk r, 0 < ((y₀ : ℂ) + w).im := fun w hw => by
    have : 0 < w.im := hw.1
    simpa using this
  have ht : Tendsto (fun w : ℂ => (y₀ : ℂ) + w) (𝓝[halfDisk r] (u : ℂ)) (𝓝[IGBlueprint.H] ((y₀ + u : ℝ) : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun w : ℂ => (y₀ : ℂ) + w) (𝓝 (u : ℂ)) (𝓝 ((y₀ : ℂ) + u)) :=
        (continuous_const.add continuous_id).tendsto _
      rw [show ((y₀ + u : ℝ) : ℂ) = (y₀ : ℂ) + u by push_cast; rfl]
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with w hw
      exact hin w hw
  have a1 := (h1 (y₀ + u)).comp ht
  have a2 : Tendsto (N29_8Fin.reading e (.flow k 0 0) s) (𝓝[IGBlueprint.H] ((y₀ + u : ℝ) : ℂ))
      (𝓝 (d.sign * lam k)) := by
    cases d with
    | left =>
      have := N29_8Fin.reading_left hg hp (s := s) (θ := y₀ + u) hI
      rw [show Side.left.sign * lam k = -lam k by simp [Side.sign]]
      exact this
    | right =>
      have := N29_8Fin.reading_right hg hp (s := s) (θ := y₀ + u) hI
      rw [show Side.right.sign * lam k = lam k by simp [Side.sign]]
      exact this
  have a3 := (h2.add a1).add (a2.comp ht)
  rw [add_zero, zero_add] at a3
  refine a3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  have hy := hin w hw
  simp only [Function.comp_apply]
  rw [chE_psi hg s hy]
  unfold N29_8Fin.reading
  rw [N25_6Fin.flow_A hk.1]
  change _ + _ + (_ - (0 + chi k) * _ - 0 * _ - chi k * _) = _
  ring

section

variable {k : ℝ} {U : Window} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {z : ℂ}
  {θ : ℝ} {h : Ω → Fld U} {γ : Ω → Ray}

theorem around_proper {U : Window} (hU : U ≠ ⊤) (z : ℂ) : around U z ≠ ⊤ := by
  intro h
  refine hU (TopologicalSpace.Opens.ext (eq_univ_of_forall fun w => ?_))
  have h1 : w - z ∈ points (around U z) := by rw [h]; trivial
  have h2 := N25_1Fin.mem_around.1 h1
  rwa [sub_add_cancel] at h2

/-- **The law in a fibre of the history.** -/
theorem law_hist (hU : Dom U 0) {n : ℕ} {q : ℝ}
    (hr : ∀ᵐ x ∂P, Rg (.flow k 0 0) (around U z) (γ x)) {K : Ray → Measure (Fld U)}
    (hK : Given P (fun x => Ray.history (around U z) (γ x) q) h K) {M : Ω → Fld U}
    (hM : At P k U 0 z θ h γ n q M) :
    ∀ᵐ x ∂P, q < Ray.endTime (around U z) (γ x) n → ∀ (W : Window) (m : ℂ → ℝ),
      points W = points U \ hul z (rcdAt (cap U z n q) (γ x n)) → LocallyIntegrableOn m (points W) →
      (∀ φ : Test U, tsupport φ ⊆ points W → M x φ = ∫ z, m z * φ z) →
      (K (Ray.history (around U z) (γ x) q)).map (restrictField W) = gffLaw W m := by
  have hV := around_proper hU.2.2.1 z
  refine fib_law_on hU.1.2 hK (A := fun x => points U \ hul z (rcdAt (cap U z n q) (γ x n)))
    (E := fun x => q < Ray.endTime (around U z) (γ x) n) ?_ fun φ => ?_
  · filter_upwards [hM.past] with x a
    exact ⟨U.isOpen.sdiff a.hul_closed, sdiff_subset⟩
  · have h1 := condExp_on hM.meas (H := fun x => Ray.history (around U z) (γ x) q) (meas_recOf n q)
      (meas_histOf n) (meas_stay n) (hr.mono fun x a => read_rec hV a n q)
      (hr.mono fun x a => read_hist hV a) fun x => cis (h x φ)
    filter_upwards [h1, hM.green.2.2 φ, hr] with x a b c hx
    rw [a ((mem_stay c n q).2 hx), b]

end

/-- **The field given the past of the receiver.** -/
theorem posterior {k : ℝ} (hk : flowing k) {U : Window} (hU : N27_3K1.Dom U 0)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {z : ℂ} {θ : ℝ} {h : Ω → Fld U}
    {γ : Ω → Ray} (hs : RaySample (.proper U 0) (.flow k 0 0) P z θ h γ) (q : ℝ) {K : Ray → Measure (Fld U)}
    (hK : Given P (fun x => Ray.history (around U z) (γ x) q) h K) :
    ∀ᵐ x ∂P, Ray.live (around U z) (γ x) q →
      let a := Passage.ray U z (γ x) k θ
      ∃ (W : Window) (m : ℂ → ℝ), points W = points U \ a.earlier q ∧ LQGMetric.ZBAdmissible W ∧ Harmonic (points W) m ∧
        (K (Ray.history (around U z) (γ x) q)).map (restrictField W) = gffLaw W m ∧
        ∀ e : PlaneRay, N29_7Fin.Fine e → Ray.atClock (around U z) (γ x) q = e.absolute q →
        ∀ (d : Side) (q' : ℚ) (y₀ r : ℝ), (q' : ℝ) < q → 0 < r →
        (∀ u ∈ Ioo (-r) r, y₀ + u + e.U q' ∈ d.select (Ioo (-e.X q') 0) (Ioo 0 (2 * π - e.X q'))) →
        ∀ F : ℂ ≃ₜ ℂ, F '' (Complex.ofReal '' Ioo (-1) 1) ⊆ a.earlier q' → F '' (H ∩ D) ⊆ points W →
        ∀ t ∈ Ioo (-1 : ℝ) 1, ∀ u ∈ Ioo (-r) r,
        Tendsto (fun w => Complex.exp (N29_7Fin.Psi e q' (y₀ + w)) + z) (𝓝[halfDisk r] (u : ℂ))
          (𝓝[F '' (H ∩ D)] (F t)) →
        Tendsto (fun w => m (Complex.exp (N29_7Fin.Psi e q' (y₀ + w)) + z) + θ * chi k -
            chi k * (N29_7Fin.Lam e q' (y₀ + w, y₀ + w) + (N29_7Fin.Psi e q' (y₀ + w)).im))
          (𝓝[halfDisk r] (u : ℂ)) (𝓝 (d.sign * lam k)) := by
  have hp := N26_1Fin.flow_good k hk
  have hfits : (Background.proper U 0).fits (.flow k 0 0) :=
    ⟨.inl ⟨hU.1, hU.2.2.1, hU.2.2.2, rfl⟩, hU.2.1, fun h => absurd h hU.2.2.1⟩
  have hr : ∀ᵐ x ∂P, Rg (.flow k 0 0) (around U z) (γ x) := N43_1Fin.ae_rg_one hp hfits hs
  have hfine : ∀ᵐ x ∂P, N28_2Fin.Fine (around U z) (γ x) :=
    N28_2Fin.ae_fine IGBlueprint.n22_1 IGBlueprint.n23_1 hp hk.2 hfits hs
  choose M hM using fun (n : ℕ) (s : ℝ) => exists_at hk hU hs n s
  have hlaw := ae_all_iff.2 fun n => law_hist hU hr hK (hM n q)
  have hval := ae_all_iff.2 fun n => (hM n q).val
  have hval' := ae_all_iff.2 fun n => ae_all_iff.2 fun s : ℚ => (hM n s).val
  have hpa := ae_all_iff.2 fun n => (hM n q).past
  have htwo : ∀ᵐ x ∂P, ∀ (n : ℕ) (s : ℚ), (s : ℝ) ≤ q →
      ∀ F : ℂ ≃ₜ ℂ, F '' (Complex.ofReal '' Ioo (-1) 1) ⊆ hul z (rcdAt (cap U z n s) (γ x n)) →
      F '' (IGBlueprint.H ∩ D) ⊆ points U \ hul z (rcdAt (cap U z n q) (γ x n)) → ∀ t ∈ Ioo (-1 : ℝ) 1,
        Tendsto (hvalue (M n q x - M n s x)) (𝓝[F '' (IGBlueprint.H ∩ D)] (F t)) (𝓝 0) := by
    refine ae_all_iff.2 fun n => ae_all_iff.2 fun s => ?_
    by_cases hsq : (s : ℝ) ≤ q
    · exact (two_stops hU.2.2.1 hs hsq (hM n s) (hM n q)).mono fun x a _ => a
    · exact ae_of_all _ fun x a => absurd a hsq
  filter_upwards [hr, hfine, hlaw, hval, hval', hpa, htwo] with x hrx hF hL hv hv' hpx h2 hlive
  intro a
  obtain ⟨n, hn⟩ := hF.walks.level hlive
  have hcap : ∀ s ≤ q, cap U z n s (γ x n) = s := fun s hsq => min_eq_left (hsq.trans hn.le)
  have hhul : ∀ s ≤ q, hul z (rcdAt (cap U z n s) (γ x n)) = a.earlier s := fun s hsq => by
    unfold rcdAt
    rw [hcap s hsq]
    exact N27_3K12.hul_eq hF (hsq.trans hn.le)
  obtain ⟨g, g1, g2, -⟩ := hv n
  have hO : IsOpen (points U \ hul z (rcdAt (cap U z n q) (γ x n))) := U.isOpen.sdiff (hpx n).hul_closed
  set W : Window := ⟨points U \ hul z (rcdAt (cap U z n q) (γ x n)), hO⟩
  have hWU : W ≤ U := fun w hw => hw.1
  have hW : points W = points U \ hul z (rcdAt (cap U z n q) (γ x n)) := rfl
  refine ⟨W, g, by rw [hW, hhul q le_rfl], InteractingSLE.GFF.zbAdmissible_mono hWU hU.1.2, g1, ?_, ?_⟩
  · refine hL n hn W g hW ?_ g2
    exact ContinuousOn.locallyIntegrableOn (fun w hw => (g1 w hw).1.continuousAt.continuousWithinAt)
      hO.measurableSet
  intro e he hat d s y₀ r hsq hr0 hI F hF1 hF2 t ht u hu hc
  -- the ray `e` has the past of the receiver
  have hD : (γ x n).absolute q = e.absolute q := by
    have h3 := N30_1SelectedCut.selected_level_live hlive
    have h4 : sInf {n | q ≤ Ray.endTime (around U z) (γ x) n} ≤ n := Nat.sInf_le hn.le
    rw [← hat]
    exact (hrx.level_absolute h4 h3).symm
  have hsp : SamePast (γ x n) e s := same_of_absolute hD hsq.le
  obtain ⟨g', g1', g2', g3'⟩ := hv' n s
  rw [hcap s hsq.le] at g3'
  rw [hsp.trace le_rfl, hsp.extMean le_rfl] at g3'
  refine bank_value hk he (hI u hu) g3' ?_
  have h3 := (h2 n s hsq.le F (by rw [hhul s hsq.le]; exact hF1) hF2 t ht).comp hc
  refine h3.congr' ?_
  have h4 : ∀ᶠ w in 𝓝[halfDisk r] (u : ℂ), Complex.exp (N29_7Fin.Psi e s (y₀ + w)) + z ∈ F '' (IGBlueprint.H ∩ D) :=
    hc.eventually self_mem_nhdsWithin
  filter_upwards [h4] with w hw
  have hsub : points U \ hul z (rcdAt (cap U z n q) (γ x n)) ⊆ points U \ hul z (rcdAt (cap U z n s) (γ x n)) := by
    refine sdiff_subset_sdiff_right ?_
    rw [hhul s hsq.le, hhul q le_rfl]
    exact N28_2Fin.earlier_mono hsq.le
  exact hvalue_sub hO sdiff_subset g1 (fun v hv => g1' v (hsub hv)) g2 (fun φ hφ => g2' φ (hφ.trans hsub)) (hF2 hw)

end IGBlueprint.Lib.N27_1Q14
