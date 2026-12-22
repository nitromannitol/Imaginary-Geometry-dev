import IGBlueprint.Lib.N30_1RayPrefix
import IGBlueprint.Lib.N30_1RawClock
import IGBlueprint.Lib.N30_1ClockConsistency

/-!
# Node 30.2: an open arc of a stopped ray lies in an earlier past, up to its ends

`arc_early`: if the open trace of a part of the ray stopped at `T` is an arc `F(-1,1)`, then the middle half of the arc
was drawn before some time `τ < T`. No simplicity is used.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped unitInterval

namespace IGBlueprint.Lib.N30_2Fin

open IGBlueprint N4_3Rep N4_5B N30_1PrefixParts

/-- The canonical clock stays before a time of the raw clock. -/
theorem run_early {p : RawCurve} (hp : ∃ x, p x ≠ p 0) {v : I} (hv : v < 1) :
    ∃ u : I, u < 1 ∧ ∀ v' ≤ v, ∃ u' ≤ u, (Curve.ofRaw p).run v' = p u' := by
  have hL : 0 < Curve.clock p 1 := by
    rcases (clock_nonneg p 1).lt_or_eq with h | h0
    · exact h
    · obtain ⟨x, hne⟩ := hp
      exact (hne (N6_2.const_of_clock_one h0.symm x)).elim
  have hr : ∀ t : I, (Curve.ofRaw p).run (Phi p t) = p t := fun t => by
    rw [N1_2.run_eq_rep]; exact N1_1.rep_ofRaw_Phi hL t
  obtain ⟨u, hu⟩ := Phi_surj p hL v
  refine ⟨u, lt_of_le_of_ne u.2.2 fun h => ?_, fun v' hv' => ?_⟩
  · have : u = 1 := h
    rw [this, Phi_one p hL] at hu
    exact hv.ne hu.symm
  · obtain ⟨u', hu'⟩ := Phi_surj p hL v'
    rcases le_total u' u with h | h
    · exact ⟨u', h, by rw [← hu', hr]⟩
    · refine ⟨u, le_rfl, ?_⟩
      have h1 := Phi_mono p h
      rw [hu, hu'] at h1
      rw [le_antisymm hv' h1, ← hu, hr]

/-- The same for a part of the curve. -/
theorem part_early {p : RawCurve} {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hne : ∃ x, partP (Curve.ofRaw p) a b x ≠ partP (Curve.ofRaw p) a b 0) {v : I} (hv : v < 1) :
    ∃ u : I, u < 1 ∧ ∀ v' ≤ v, ∃ u' ≤ u, ((Curve.ofRaw p).part a b).run v' = p u' := by
  obtain ⟨w, hw, h1⟩ := run_early hne hv
  have hI : ∀ t : I, a + (b - a) * t ∈ Icc (0:ℝ) 1 := fun t => by
    constructor <;> nlinarith [t.2.1, t.2.2]
  have hp : ∃ x, p x ≠ p 0 := by
    by_contra h
    push Not at h
    have h2 : p = ⟨fun _ => p 0, continuous_const⟩ := by ext t; exact h t
    obtain ⟨x, hx⟩ := hne
    have h3 : ∀ y ∈ Icc (0:ℝ) 1, (Curve.ofRaw p).run y = p 0 := fun y hy => by
      have h4 : (Curve.ofRaw p).run y ∈ (Curve.ofRaw p).trace := ⟨y, hy, rfl⟩
      rw [N15_3G1Cut.trace_ofRaw] at h4
      obtain ⟨t, ht⟩ := h4
      rw [← ht, h t]
    exact hx ((h3 _ (hI x)).trans (h3 _ (hI 0)).symm)
  have hw' : (⟨a + (b - a) * w, hI w⟩ : I) < 1 := by
    have : (w : ℝ) < 1 := hw
    show a + (b - a) * (w:ℝ) < 1
    nlinarith
  obtain ⟨u, hu, h2⟩ := run_early hp hw'
  refine ⟨u, hu, fun v' hv' => ?_⟩
  obtain ⟨w', hw1, hw2⟩ := h1 v' hv'
  obtain ⟨u', hu1, hu2⟩ := h2 ⟨a + (b - a) * w', hI w'⟩ (by
    have : (w' : ℝ) ≤ w := hw1
    show a + (b - a) * (w':ℝ) ≤ a + (b - a) * (w:ℝ)
    nlinarith)
  refine ⟨u', hu1, ?_⟩
  rw [part_eq, hw2]
  exact hu2

/-- **The middle of an open arc of a stopped ray was drawn earlier.** -/
theorem arc_early {e : PlaneRay} {T : ℝ} (hgeo : e.geometricTo T) (z : ℂ) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hb : b ≤ 1) {F : ℂ ≃ₜ ℂ}
    (hF : F '' (Complex.ofReal '' Ioo (-1) 1) = pt ⁻¹' (((e.prefixTo T).map (translate z)).part a b).openTrace)
    (hfin : (((e.prefixTo T).map (translate z)).part a b).openTrace ⊆ pt '' univ) :
    ∃ τ < T, F '' (Complex.ofReal '' Ioo (-(1/2)) (1/2)) ⊆ insert z ((fun t => e.η t + z) '' Iic τ) := by
  set c := ((e.prefixTo T).map (translate z)).part a b with hc
  -- the point of the arc at each time
  have hpt : ∀ v ∈ Ioo (0:ℝ) 1, ∃ x ∈ Ioo (-1:ℝ) 1, c.run v = pt (F x) := by
    intro v hv
    obtain ⟨w, -, hw⟩ := hfin ⟨v, hv, rfl⟩
    have h1 : w ∈ F '' (Complex.ofReal '' Ioo (-1) 1) := by
      rw [hF]; exact ⟨v, hv, hw.symm⟩
    obtain ⟨_, ⟨x, hx, rfl⟩, rfl⟩ := h1
    exact ⟨x, hx, hw.symm⟩
  have hat : ∀ x ∈ Ioo (-1:ℝ) 1, ∃ v ∈ Ioo (0:ℝ) 1, c.run v = pt (F x) := by
    intro x hx
    have h1 : F x ∈ pt ⁻¹' c.openTrace := hF ▸ ⟨x, ⟨x, hx, rfl⟩, rfl⟩
    obtain ⟨v, hv, h2⟩ := h1
    exact ⟨v, hv, h2⟩
  let φ : ℝ → ℝ := fun v => (F.symm (value (c.run v))).re
  have hφ : ∀ {v x : ℝ}, c.run v = pt (F x) → φ v = x := fun {v x} h => by
    show (F.symm (value (c.run v))).re = x
    rw [h]
    show (F.symm (F x)).re = x
    simp
  have hφc : ContinuousOn φ (Ioo 0 1) := by
    have h1 : ContinuousOn (fun v => value (c.run v)) (Ioo 0 1) := by
      intro v hv
      obtain ⟨x, -, hx⟩ := hpt v hv
      have h2 : ContinuousAt value (c.run v) := by
        rw [hx]
        exact OnePoint.continuousAt_coe.2 (continuousAt_id (x := F x))
      exact (h2.comp (N17_2Window.continuous_run c).continuousAt).continuousWithinAt
    exact Complex.continuous_re.comp_continuousOn (F.symm.continuous.comp_continuousOn h1)
  obtain ⟨v₁, hv₁, h₁⟩ := hat (-(1/2)) (by norm_num)
  obtain ⟨v₂, hv₂, h₂⟩ := hat (1/2) (by norm_num)
  have hv : max v₁ v₂ ∈ Ioo (0:ℝ) 1 := ⟨lt_max_of_lt_left hv₁.1, max_lt hv₁.2 hv₂.2⟩
  -- the raw clock
  have hη : ContinuousOn (fun t => e.η t + z) (Iic T) := hgeo.2.2.1.add continuousOn_const
  have hlim : Tendsto (fun t => e.η t + z) atBot (𝓝 z) := by simpa using hgeo.1.add_const z
  have hraw : (e.prefixTo T).map (translate z) = Curve.ofRaw (prefixRaw (fun t => e.η t + z) z T hη hlim) :=
    N30_1RayPrefix.prefixTo_map_eq_raw hgeo z
  have hne : ∃ x, partP (Curve.ofRaw (prefixRaw (fun t => e.η t + z) z T hη hlim)) a b x ≠
      partP (Curve.ofRaw (prefixRaw (fun t => e.η t + z) z T hη hlim)) a b 0 := by
    by_contra h
    push Not at h
    set P := partP (Curve.ofRaw (prefixRaw (fun t => e.η t + z) z T hη hlim)) a b with hP
    have hcP : c = Curve.ofRaw P := by rw [hc, hraw, part_eq]
    have h3 : ∀ y ∈ Ioo (0:ℝ) 1, c.run y = P 0 := fun y hy => by
      have h4 : (Curve.ofRaw P).run y ∈ (Curve.ofRaw P).trace := ⟨y, Ioo_subset_Icc_self hy, rfl⟩
      rw [N15_3G1Cut.trace_ofRaw] at h4
      obtain ⟨t, ht⟩ := h4
      rw [hcP, ← ht, h t]
    have h5 := (hφ h₁).symm.trans ((congrArg (fun s => (F.symm (value s)).re) ((h3 _ hv₁).trans (h3 _ hv₂).symm)).trans (hφ h₂))
    norm_num at h5
  obtain ⟨u, hu, h3⟩ := part_early ha hab hb hne (v := ⟨max v₁ v₂, Ioo_subset_Icc_self hv⟩) hv.2
  refine ⟨if (u:ℝ) ≤ 0 then T - 1 else T + Real.log u, ?_, ?_⟩
  · split_ifs with h
    · linarith
    · linarith [Real.log_neg (not_le.1 h) hu]
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  -- the time at which `F x` is drawn
  have hsub : uIcc v₁ v₂ ⊆ Ioo 0 1 := fun w hw =>
    ⟨(lt_min hv₁.1 hv₂.1).trans_le hw.1, hw.2.trans_lt (max_lt hv₁.2 hv₂.2)⟩
  have hiv := intermediate_value_uIcc (hφc.mono hsub)
  obtain ⟨v, hvm, hvx⟩ := hiv (show x ∈ uIcc (φ v₁) (φ v₂) by
    rw [hφ h₁, hφ h₂, uIcc_of_le (by norm_num)]; exact Ioo_subset_Icc_self hx)
  obtain ⟨y, -, hy⟩ := hpt v (hsub hvm)
  have hyx : y = x := (hφ hy).symm.trans hvx
  subst hyx
  obtain ⟨u', hu1, hu2⟩ := h3 ⟨v, Ioo_subset_Icc_self (hsub hvm)⟩ hvm.2
  rw [← hraw] at hu2
  have h4 : pt (F y) = pt (prefixParam (fun t => e.η t + z) z T u') := hy.symm.trans hu2
  rw [OnePoint.coe_injective h4]
  unfold prefixParam
  split_ifs with h5 h6 h6
  · exact Or.inl rfl
  · exact absurd (le_trans (show (u':ℝ) ≤ u from hu1) h5) h6
  · exact Or.inl rfl
  · refine Or.inr ⟨_, ?_, rfl⟩
    have : Real.log u' ≤ Real.log u := Real.log_le_log (not_le.1 h6) hu1
    exact mem_Iic.2 (by linarith)

end IGBlueprint.Lib.N30_2Fin
