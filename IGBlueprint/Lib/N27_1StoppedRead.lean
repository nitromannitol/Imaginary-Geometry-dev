import IGBlueprint.Lib.N27_1PrefixPath
import IGBlueprint.Lib.N27_1TipReader
import IGBlueprint.Lib.N22_1PassiveUnique
import IGBlueprint.Lib.N22_1LiftGeometry
import IGBlueprint.Lib.N30_1PastGeometry
import IGBlueprint.Lib.N21_1

/-! Node 27.1 (board draft, igc-c2): **the separator of a stopped canonical ray is read from the
prefix curve.** These are versions of `PrefixPath`, `TipRead` and `PassiveReader` for rays that are
only `geometricTo T` (exit rays are stopped, so not `generated`) and not normalized (the 22.1
candidate lifts the driver by an integer turn).

* `atTip_to`, `step_to`, `not_const_eta_to`, `time_eq_of_trace_eq_to`, `match_time_to`,
  `eq_of_prefixTo_to`: the prefix curve at `s` determines `s` and `η` on `Iic s`, for rays
  `geometricTo s`. The proofs of `PrefixPath` use the generated clauses only at times `≤ s`.
* `radialInv_eq_to`, `cis_U_eq_of_lt_to`, `cis_U_eq_of_le_to`: `cis U` agrees on `Iic T`.
* `U_shift_of_prefix_to`: so `U` agrees on `Iic T` up to one integer turn (continuous lifts,
  Lib `N24_5.eq_of_cis_comp`).
* `X_eq_of_prefix_canonical`: two rays canonical to `T` with the same path on `Iic T` have the same
  separator on `Iic T`. Lift one ray by the integer turn (`N22_1.liftRay_canonical`) and apply Lib
  `N22_1.passive_separator_unique_to`. No initial separator and no normalization are needed.
* `canonicalTo_mono`; `Good`, `X_eq_of_good`, `recovers_canonical_X`: the Borel reader
  `X S = Ξ (prefix S)` on the good set (prefix regular, canonical to `S`, `U` and `X` continuous).

With `ExitPassive.ae_canonical_exitJoint` this reads the exit ray's separator at every stop up to the
exit time from the prefix curve, for every good seed (`ρ ≠ 0` included). -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.CurveBorel

attribute [local instance] sphMetric sph_secondCountable

local notation "I" => unitInterval

namespace StoppedRead

theorem atTip_to {e : PlaneRay} {T : ℝ} (hg : e.geometricTo T) {u : ℝ} (hu : u ≤ T) : e.atTip u :=
  (hg.2.2.2 u hu).2.1

theorem step_to {e : PlaneRay} {T : ℝ} (hg : e.geometricTo T) {s : ℝ} {t : ℝ≥0}
    (hst : s + t ≤ T) : e.step s t :=
  (hg.2.2.2 s (le_trans (le_add_of_nonneg_right t.2) hst)).2.2.2 t hst

theorem passiveTo_mono {e : PlaneRay} {S T : ℝ} (h : e.passiveTo T) (hST : S ≤ T) :
    e.passiveTo S :=
  ⟨fun s t hst ht => h.1 s t hst (ht.trans hST), fun s t hst ht => h.2 s t hst (ht.trans hST)⟩

theorem canonicalTo_mono {e : PlaneRay} {S T : ℝ} (h : e.canonicalTo T) (hST : S ≤ T) :
    e.canonicalTo S :=
  ⟨N30_1PastGeometry.geometricTo_mono h.1 hST, passiveTo_mono h.2 hST⟩

/-! ### The prefix curve determines the stop and the path -/

theorem not_const_eta_to {e : PlaneRay} {T : ℝ} (hg : e.geometricTo T) {a b : ℝ} (hab : a < b)
    (hb : b ≤ T) : ¬ ∀ x ∈ Icc a b, e.η x = e.η a := by
  intro hc
  have htr : e.trace b = e.trace a := by
    simp only [PlaneRay.trace]
    congr 1
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      rcases le_or_gt x a with hxa | hxa
      · exact ⟨x, hxa, rfl⟩
      · exact ⟨a, mem_Iic.2 le_rfl, (hc x ⟨hxa.le, hx⟩).symm⟩
    · exact image_mono (Iic_subset_Iic.2 hab.le)
  have h₁ : reciprocalDisk (e.trace a) a (e.inv a) := (atTip_to hg (hab.le.trans hb)).1
  have h₂ : reciprocalDisk (e.trace a) b (e.inv b) := htr ▸ (atTip_to hg hb).1
  have := N24_5Ray.exp_le_of_reciprocalDisk (N24_5Ray.zero_mem_trace e a) h₁ h₂
  rw [Real.exp_le_exp] at this
  linarith

theorem time_eq_of_trace_eq_to {e e' : PlaneRay} {T T' : ℝ} (hg : e.geometricTo T)
    (hg' : e'.geometricTo T') {r r' : ℝ} (hr : r ≤ T) (hr' : r' ≤ T')
    (h : e.trace r = e'.trace r') : r = r' := by
  have h1 := (atTip_to hg hr).1
  have h2 := (atTip_to hg' hr').1
  rw [← h] at h2
  have hK := N24_5Ray.zero_mem_trace e r
  have a1 := N24_5Ray.exp_le_of_reciprocalDisk hK h1 h2
  have a2 := N24_5Ray.exp_le_of_reciprocalDisk hK h2 h1
  have := Real.exp_injective (le_antisymm a1 a2)
  linarith

theorem match_time_to {e e' : PlaneRay} {s s' : ℝ} (hg : e.geometricTo s)
    (he : e ∈ N22_1.PrefixRegular) (he' : e' ∈ N22_1.PrefixRegular)
    (h : e.prefixTo s = e'.prefixTo s') {r : ℝ} (hr : r ≤ s) :
    ∃ r' ≤ s', e.trace r = e'.trace r' ∧ e'.η r' = e.η r := by
  have hm : matchCost (N22_1.rawPrefix (s, e)) (N22_1.rawPrefix (s', e')) = 0 :=
    N24_5.matchCost_zero_of_eq (by
      show N22_1.prefixRead (s, e) = N22_1.prefixRead (s', e')
      rw [N22_1.prefixRead_eq he, N22_1.prefixRead_eq he', h])
  have hu0 : 0 < Real.exp (r - s) := Real.exp_pos _
  have hu1 : Real.exp (r - s) ≤ 1 := by
    have h1 : r - s ≤ 0 := by linarith
    calc Real.exp (r - s) ≤ Real.exp 0 := Real.exp_le_exp.2 h1
      _ = 1 := Real.exp_zero
  obtain ⟨v, hv, himg⟩ := N24_5.exists_match hm ⟨Real.exp (r - s), ⟨hu0.le, hu1⟩⟩
  have hlogu : s + Real.log (Real.exp (r - s)) = r := by
    rw [Real.log_exp]
    ring
  rw [PrefixPath.image_rawPrefix he s (u := ⟨Real.exp (r - s), ⟨hu0.le, hu1⟩⟩) hu0] at himg
  have himg' : pt '' e.trace r = N22_1.rawPrefix (s', e') '' Iic v := by
    have hh : s + Real.log ((⟨Real.exp (r - s), ⟨hu0.le, hu1⟩⟩ : I) : ℝ) = r := hlogu
    rw [hh] at himg
    exact himg
  have hv0 : 0 < (v : ℝ) := by
    refine lt_of_le_of_ne v.2.1 fun h0 => ?_
    have hv0' : v = 0 := Subtype.ext h0.symm
    rw [hv0'] at himg'
    have hz : ∀ x ≤ r, e.η x = 0 := by
      intro x hx
      have hmem : pt (e.η x) ∈ N22_1.rawPrefix (s', e') '' Iic 0 := by
        rw [← himg']
        exact ⟨e.η x, mem_insert_of_mem _ ⟨x, hx, rfl⟩, rfl⟩
      obtain ⟨y, hy, hye⟩ := hmem
      have hy0 : y = 0 := le_antisymm hy (show (0 : I) ≤ y from y.2.1)
      rw [hy0, PrefixPath.rawPrefix_apply he', PrefixPath.prefixFun_zero] at hye
      exact (OnePoint.coe_injective hye).symm
    exact not_const_eta_to hg (show r - 1 < r by linarith) hr fun x hx => by
      rw [hz x hx.2, hz (r - 1) (by linarith)]
  refine ⟨s' + Real.log v, ?_, ?_, ?_⟩
  · have := Real.log_nonpos v.2.1 v.2.2
    linarith
  · rw [PrefixPath.image_rawPrefix he' s' hv0] at himg'
    exact OnePoint.coe_injective.image_injective himg'
  · have hPu : N22_1.rawPrefix (s, e) ⟨Real.exp (r - s), ⟨hu0.le, hu1⟩⟩ = pt (e.η r) := by
      rw [PrefixPath.rawPrefix_apply he]
      show N22_1.prefixFun e s (Real.exp (r - s)) = _
      rw [PrefixPath.prefixFun_pos e s hu0, hlogu]
    have hPv : N22_1.rawPrefix (s', e') v = pt (e'.η (s' + Real.log v)) := by
      rw [PrefixPath.rawPrefix_apply he', PrefixPath.prefixFun_pos e' s' hv0]
    rw [hPu, hPv] at hv
    exact OnePoint.coe_injective hv

/-- **The prefix curve of a ray geometric to its stop determines the stop and the path.** -/
theorem eq_of_prefixTo_to {e e' : PlaneRay} {s s' : ℝ} (hg : e.geometricTo s)
    (hg' : e'.geometricTo s') (he : e ∈ N22_1.PrefixRegular) (he' : e' ∈ N22_1.PrefixRegular)
    (h : e.prefixTo s = e'.prefixTo s') : s = s' ∧ EqOn e.η e'.η (Iic s) := by
  have key : ∀ r ≤ s, r ≤ s' ∧ e'.η r = e.η r := by
    intro r hr
    obtain ⟨r', hr', htr, hη⟩ := match_time_to hg he he' h hr
    have hrr := time_eq_of_trace_eq_to hg hg' hr hr' htr
    rw [← hrr] at hr' hη
    exact ⟨hr', hη⟩
  have key' : ∀ r ≤ s', r ≤ s ∧ e.η r = e'.η r := by
    intro r hr
    obtain ⟨r', hr', htr, hη⟩ := match_time_to hg' he' he h.symm hr
    have hrr := time_eq_of_trace_eq_to hg' hg hr hr' htr
    rw [← hrr] at hr' hη
    exact ⟨hr', hη⟩
  have hss : s = s' := le_antisymm (key s le_rfl).1 (key' s' le_rfl).1
  exact ⟨hss, fun r hr => ((key r hr).2).symm⟩

/-! ### The path determines the driver up to one integer turn -/

theorem radialInv_eq_to {e e' : PlaneRay} {T : ℝ} (hg : e.geometricTo T) (hg' : e'.geometricTo T)
    (h : EqOn e.η e'.η (Iic T)) (s : ℝ) (t : ℝ≥0) (hst : s + t ≤ T) {z : ℂ} (hz : z ∈ D) :
    radialInv (e.inward s).W t z = radialInv (e'.inward s).W t z := by
  have h1 := (step_to hg hst).2.2 z (subset_closure hz)
  have h2 := (step_to hg' hst).2.2 z (subset_closure hz)
  have hd1 := (step_to hg hst).1
  have hd2 := (step_to hg' hst).1
  have hs : s ≤ T := le_trans (le_add_of_nonneg_right t.2) hst
  have hA : EqOn e.η e'.η (Iic s) := h.mono (Iic_subset_Iic.2 hs)
  have hB : EqOn e.η e'.η (Iic (s + t)) := h.mono (Iic_subset_Iic.2 hst)
  rw [TipRead.inv_congr hA, TipRead.inv_congr hB] at h1
  have hinj : InjOn (e'.inv s) disc := (atTip_to hg' hs).1.1.1.2.2.1.injOn
  have hm1 : radialInv (e.inward s).W t z ∈ D :=
    N24_5.mem_D_of_radialDomain (hd1.2.2.1.mapsTo hz)
  have hm2 : radialInv (e'.inward s).W t z ∈ D :=
    N24_5.mem_D_of_radialDomain (hd2.2.2.1.mapsTo hz)
  have := hinj (mem_image_of_mem pt hm1) (mem_image_of_mem pt hm2) (h1.symm.trans h2)
  exact OnePoint.coe_injective this

theorem cis_U_eq_of_lt_to {e e' : PlaneRay} {T : ℝ} (hg : e.geometricTo T)
    (hg' : e'.geometricTo T) (h : EqOn e.η e'.η (Iic T)) {s : ℝ} (hs : s < T) :
    cis (e.U s) = cis (e'.U s) := by
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ≥0, (τ : ℝ) = T - s :=
    ⟨(T - s).toNNReal, Real.coe_toNNReal _ (by linarith)⟩
  have hτ0 : 0 < τ := by
    rw [← NNReal.coe_pos, hτ]
    linarith
  have hle : ∀ t : ℝ≥0, t ≤ τ → s + t ≤ T := fun t ht => by
    have h' : (t : ℝ) ≤ (τ : ℝ) := NNReal.coe_le_coe.2 ht
    linarith
  have := TipRead.cis_eq_of_radialInv (W := (e.inward s).W) (W' := (e'.inward s).W) hτ0
    (fun t ht => (step_to hg (hle t ht)).1)
    (fun t ht => (step_to hg' (hle t ht)).1)
    (fun t ht z hz => radialInv_eq_to hg hg' h s t (hle t ht) hz)
  rwa [N24_5.inward_W_zero, N24_5.inward_W_zero, N24_5.cis_neg_w, N24_5.cis_neg_w] at this

theorem continuous_U_min {e : PlaneRay} {T : ℝ} (hg : e.geometricTo T) :
    Continuous fun u => e.U (min u T) :=
  hg.2.1.comp_continuous (continuous_id.min continuous_const) fun u => min_le_right u T

theorem cis_U_eq_of_le_to {e e' : PlaneRay} {T : ℝ} (hg : e.geometricTo T)
    (hg' : e'.geometricTo T) (h : EqOn e.η e'.η (Iic T)) {s : ℝ} (hs : s ≤ T) :
    cis (e.U s) = cis (e'.U s) := by
  rcases hs.lt_or_eq with hlt | heq
  · exact cis_U_eq_of_lt_to hg hg' h hlt
  · rw [heq]
    have hc : Continuous fun u => cis (e.U (min u T)) :=
      N21_2.continuous_cis.comp (continuous_U_min hg)
    have hc' : Continuous fun u => cis (e'.U (min u T)) :=
      N21_2.continuous_cis.comp (continuous_U_min hg')
    have h1 : Tendsto (fun u => cis (e.U (min u T))) (𝓝[<] T) (𝓝 (cis (e.U (min T T)))) :=
      (hc.tendsto T).mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun u => cis (e'.U (min u T))) (𝓝[<] T) (𝓝 (cis (e'.U (min T T)))) :=
      (hc'.tendsto T).mono_left nhdsWithin_le_nhds
    have hev : (fun u => cis (e.U (min u T))) =ᶠ[𝓝[<] T] fun u => cis (e'.U (min u T)) :=
      eventually_nhdsWithin_of_forall fun u hu => by
        show cis (e.U (min u T)) = cis (e'.U (min u T))
        rw [min_eq_left (mem_Iio.1 hu).le]
        exact cis_U_eq_of_lt_to hg hg' h hu
    have := tendsto_nhds_unique (h1.congr' hev) h2
    rwa [min_self] at this

/-- **The path determines the driver up to one integer turn.** -/
theorem U_shift_of_prefix_to {e e' : PlaneRay} {T : ℝ} (hg : e.geometricTo T)
    (hg' : e'.geometricTo T) (h : EqOn e.η e'.η (Iic T)) :
    ∃ n : ℤ, ∀ u ≤ T, e.U u = e'.U u + n * fullTurn := by
  have hf := continuous_U_min hg
  have hf' := continuous_U_min hg'
  have hc : ∀ u, cis (e.U (min u T)) = cis (e'.U (min u T)) := fun u =>
    cis_U_eq_of_le_to hg hg' h (min_le_right u T)
  obtain ⟨n, hn⟩ := N24_5.eq_of_cis_eq_one ((N21_1.cis_sub_eq_one_iff _ _).2 (hc 0))
  have hturn : ∀ x : ℝ, cis (x + n * fullTurn) = cis x := fun x => by
    rw [N21_2.cis_add, show (n : ℝ) * fullTurn = 2 * Real.pi * n by unfold fullTurn; ring,
      N21_2.cis_int, mul_one]
  have hg2 : Continuous fun u => e'.U (min u T) + n * fullTurn := hf'.add continuous_const
  have hc2 : ∀ u, cis (e.U (min u T)) = cis (e'.U (min u T) + n * fullTurn) := fun u => by
    rw [hturn, hc u]
  have h0 : e.U (min 0 T) = e'.U (min 0 T) + n * fullTurn := by
    unfold fullTurn
    linarith
  have hfg := N24_5.eq_of_cis_comp hf hg2 hc2 h0
  refine ⟨n, fun u hu => ?_⟩
  have := congrFun hfg u
  simp only [min_eq_left hu] at this
  exact this

/-! ### The separator of a canonical ray -/

/-- **Pathwise: the separator of a ray canonical to `T` is a function of the path on `Iic T`.** -/
theorem X_eq_of_prefix_canonical {e e' : PlaneRay} {T : ℝ} (hc : e.canonicalTo T)
    (hc' : e'.canonicalTo T) (hU : Continuous e.U) (hU' : Continuous e'.U)
    (hX : Continuous e.X) (hX' : Continuous e'.X) (h : EqOn e.η e'.η (Iic T)) :
    EqOn e.X e'.X (Iic T) := by
  obtain ⟨n, hn⟩ := U_shift_of_prefix_to hc.1 hc'.1 h
  have hp : (N22_1.liftRay e' n).passiveTo T := (N22_1.liftRay_canonical hc' n).2
  have hcont : Continuous (N22_1.liftRay e' n).U := by
    show Continuous fun s => e'.U s + (n : ℝ) * fullTurn
    exact hU'.add continuous_const
  have := N22_1.passive_separator_unique_to hc.2 hp (fun u hu => hn u hu) hU hcont hX hX'
    (fun u hu => (hc.1.2.2.2 u hu).1) (fun u hu => (hc'.1.2.2.2 u hu).1)
  exact this

variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ] [StandardBorelSpace Ξ] [Nonempty Ξ]
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ξ} [IsProbabilityMeasure Q]
  {d : Ξ → Ω}

/-- The good set for the stopped canonical reader at the stop `S`. -/
def Good (S : Ω → ℝ) (R : Ω → PlaneRay) : Set Ω :=
  {ω | R ω ∈ N22_1.PrefixRegular ∧ (R ω).canonicalTo (S ω) ∧ Continuous (R ω).U ∧
    Continuous (R ω).X}

theorem X_eq_of_good {S : Ω → ℝ} {R : Ω → PlaneRay} {x y : Ω} (hx : x ∈ Good S R)
    (hy : y ∈ Good S R) (h : (R x).prefixTo (S x) = (R y).prefixTo (S y)) :
    (R x).X (S x) = (R y).X (S y) := by
  obtain ⟨hrx, hcx, hUx, hXx⟩ := hx
  obtain ⟨hry, hcy, hUy, hXy⟩ := hy
  obtain ⟨hs, hη⟩ := eq_of_prefixTo_to hcx.1 hcy.1 hrx hry h
  rw [← hs] at hcy
  rw [← hs]
  exact X_eq_of_prefix_canonical hcx hcy hUx hUy hXx hXy hη (mem_Iic.2 le_rfl)

/-- **The separator of a stopped canonical ray at a stop is a Borel function of the prefix
curve.** -/
theorem recovers_canonical_X {S : Ω → ℝ} {R : Ω → PlaneRay} (hd : Measurable d)
    (hLaw : Q.map d = P) (hSR : Measurable fun ω => (S ω, R ω))
    (hX : Measurable fun ω => (R ω).X (S ω)) (hE : ∀ᵐ ω ∂P, ω ∈ Good S R) :
    Recovers P (fun ω => N22_1.prefixRead (S ω, R ω)) (fun ω => (R ω).X (S ω)) :=
  N22_1.recovers_of_decoded_conull_fiber_unique hd hLaw (TipReader.measurable_read hSR) hX hE
    (fun x hx y hy h => by
      have hrx : R x ∈ N22_1.PrefixRegular := by
        obtain ⟨hr, -⟩ := hx
        exact hr
      have hry : R y ∈ N22_1.PrefixRegular := by
        obtain ⟨hr, -⟩ := hy
        exact hr
      rw [N22_1.prefixRead_eq hrx (S x), N22_1.prefixRead_eq hry (S y)] at h
      exact X_eq_of_good hx hy h)

end StoppedRead

end IGBlueprint.Lib.N27_1
