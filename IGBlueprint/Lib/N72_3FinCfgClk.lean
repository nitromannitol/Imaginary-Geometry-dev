import IGBlueprint.Lib.N72_3FinCfgSta
import IGBlueprint.Lib.N60_4FinLim

/-!
# Node 72.3, `CfgStep`: the later path in the band

`yf s Y`: the later path on `[0, 1]`, in turns. `Ck X s Y θ`: the curve `X` runs through `Y` after `s` on the clock `θ`. `Cy.exists_ck`. `Ck.first`: the first visits.
`Cy.y_bn`: the later path is in the closed band. `Cy.dense`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Function
open InteractingSLE.WangWu (jordanIn jordanOut)

namespace IGBlueprint.Lib.N72_3Fin.Cfg

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N72_3Fin.Roo
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N29_5Fin (Below Gap Cell loop pk lineArc lineArc_mid Diam)
open IGBlueprint.Lib.N48_4Fin (Str Con sig_mem lt_sig arc_sig sig_lt)
open IGBlueprint.Lib.N55_1Fin (Bd Wl)
open IGBlueprint.Lib.N60_4Fin (ft)
open Real (sigmoid)

local notation "I" => unitInterval

/-- The later path on the unit interval. -/
def yf (s : ℝ) (Y : ℝ → ℂ) (u : ℝ) : Sph := if u < 1 then pt (sc (Y (s + u / (1 - u)))) else pole

/-- The curve `X` runs through `Y` after the time `s`. -/
structure Ck (X : Curve) (s : ℝ) (Y : ℝ → ℂ) (θ : ℝ → ℝ) : Prop where
  mono : ∀ t t', s ≤ t → t ≤ t' → θ t ≤ θ t'
  mem : ∀ t ≥ s, θ t ∈ Ico (0:ℝ) 1
  run : ∀ t ≥ s, X.run (θ t) = pt (sc (Y t))
  surj : ∀ u ∈ I, u < 1 → ∃ t ≥ s, θ t = u
  zero : θ s = 0
  one : X.run 1 = pole

theorem yf_cont {s : ℝ} {Y : ℝ → ℂ} (hc : Continuous Y) (ht : Tendsto (fun t => (Y t).re) atTop atBot) : ContinuousOn (yf s Y) (Icc 0 1) := by
  intro u hu
  rcases hu.2.eq_or_lt with rfl | h1
  · have h2 : yf s Y 1 = pole := if_neg (lt_irrefl _)
    rw [ContinuousWithinAt, h2]
    have h3 : Tendsto (fun t => pt (sc (Y t))) atTop (𝓝 pole) := by
      have h4 : Tendsto (fun t => ‖Y t‖) atTop atTop := tendsto_atTop_mono (fun t => (neg_le_abs _).trans (Complex.abs_re_le_norm _)) (tendsto_neg_atBot_atTop.comp ht)
      have h5 : Tendsto Y atTop (cocompact ℂ) := by rw [← Metric.cobounded_eq_cocompact]; exact tendsto_norm_atTop_iff_cobounded.1 h4
      have h6 : Tendsto (Sc ∘ pt) (cocompact ℂ) (𝓝 (Sc pole)) := (Sc.continuous.tendsto _).comp (by
        have := OnePoint.tendsto_coe_infty (X := ℂ); rwa [coclosedCompact_eq_cocompact] at this)
      exact h6.comp h5
    have h4 : Tendsto (fun u : ℝ => s + u / (1 - u)) (𝓝[<] 1) atTop := by
      refine tendsto_atTop_add_const_left _ _ ?_
      have h5 : Tendsto (fun u : ℝ => (1 - u)⁻¹) (𝓝[<] 1) atTop := by
        refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
        · have : Tendsto (fun u : ℝ => 1 - u) (𝓝 1) (𝓝 (1 - 1)) := (continuous_const.sub continuous_id).tendsto _
          rw [sub_self] at this; exact this.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with x hx using sub_pos.2 (show x < 1 from hx)
      have h6 : Tendsto (fun u : ℝ => -1 + (1 - u)⁻¹) (𝓝[<] 1) atTop := tendsto_atTop_add_const_left _ _ h5
      refine h6.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      have : (1 : ℝ) - x ≠ 0 := (sub_pos.2 hx).ne'
      field_simp; ring
    intro V hV
    refine mem_map.2 ?_
    obtain ⟨O, hO, h7⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 ((h3.comp h4) hV)
    refine mem_nhdsWithin_iff_exists_mem_nhds_inter.2 ⟨O, hO, fun x hx => ?_⟩
    rcases hx.2.2.eq_or_lt with rfl | h8
    · show yf s Y 1 ∈ V; rw [h2]; exact mem_of_mem_nhds hV
    · show yf s Y x ∈ V; unfold yf; rw [if_pos h8]; exact h7 ⟨hx.1, h8⟩
  · refine ContinuousAt.continuousWithinAt ?_
    have h2 : ContinuousAt (fun u => pt (sc (Y (s + u / (1 - u))))) u := by
      refine ptsc_cont.continuousAt.comp (hc.continuousAt.comp ?_)
      exact continuousAt_const.add (continuousAt_id.div (continuousAt_const.sub continuousAt_id) (sub_pos.2 h1).ne')
    exact h2.congr (by filter_upwards [Iio_mem_nhds h1] with x hx using (if_pos hx).symm)

theorem exists_ck {s : ℝ} {Y : ℝ → ℂ} (hc : Continuous Y) (ht : Tendsto (fun t => (Y t).re) atTop atBot) : ∃ θ, Ck (Curve.ofFun (yf s Y)) s Y θ := by
  obtain ⟨φ, h⟩ := N62_7Fin.exists_clocked (yf_cont (s := s) hc ht)
  set κ : ℝ → ℝ := fun t => (t - s) / (1 + (t - s)) with hκ
  have k1 : ∀ t ≥ s, κ t ∈ Ico (0:ℝ) 1 := fun t ht => by
    have : 0 ≤ t - s := sub_nonneg.2 ht
    exact ⟨by positivity, (div_lt_one (by positivity)).2 (by linarith)⟩
  have k2 : ∀ t ≥ s, s + κ t / (1 - κ t) = t := fun t ht => by
    have h1 : 0 ≤ t - s := sub_nonneg.2 ht
    have h2 : (1 + (t - s)) ≠ 0 := by positivity
    have h3 : 1 - κ t = (1 + (t - s))⁻¹ := by rw [hκ]; field_simp; ring
    rw [h3, div_inv_eq_mul, hκ]; field_simp; ring
  have k3 : ∀ u ∈ Ico (0:ℝ) 1, κ (s + u / (1 - u)) = u := fun u hu => by
    have h1 : 1 - u ≠ 0 := (sub_pos.2 hu.2).ne'
    have h2 : 1 + u / (1 - u) = (1 - u)⁻¹ := by field_simp; ring
    show (s + u / (1 - u) - s) / (1 + (s + u / (1 - u) - s)) = u
    rw [add_sub_cancel_left, h2]; field_simp
  have k4 : ∀ t ≥ s, (Curve.ofFun (yf s Y)).run (φ (κ t)) = pt (sc (Y t)) := fun t ht => by
    rw [h.run _ (Ico_subset_Icc_self (k1 t ht))]; unfold yf; rw [if_pos (k1 t ht).2, k2 t ht]
  have k5 : (Curve.ofFun (yf s Y)).run 1 = pole := by
    have := h.run 1 ⟨zero_le_one, le_rfl⟩
    rw [h.one] at this; rw [this]; exact if_neg (lt_irrefl _)
  refine ⟨fun t => φ (κ t), fun t t' h1 h2 => ?_, fun t h1 => ⟨(h.maps (Ico_subset_Icc_self (k1 t h1))).1, ?_⟩, k4, fun u hu h1 => ?_, ?_, k5⟩
  · refine h.mono (Ico_subset_Icc_self (k1 t h1)) (Ico_subset_Icc_self (k1 t' (h1.trans h2))) ?_
    have a1 : 0 ≤ t - s := sub_nonneg.2 h1
    have a2 : 0 ≤ t' - s := sub_nonneg.2 (h1.trans h2)
    exact (div_le_div_iff₀ (by positivity) (by positivity)).2 (by nlinarith)
  · refine lt_of_le_of_ne (h.maps (Ico_subset_Icc_self (k1 t h1))).2 fun e => ?_
    have := k4 t h1
    rw [e, k5] at this
    exact OnePoint.coe_ne_infty _ this.symm
  · obtain ⟨v, hv, rfl⟩ := h.surj hu
    have h2 : v < 1 := lt_of_le_of_ne hv.2 fun e => h1.ne (by rw [e, h.one])
    exact ⟨s + v / (1 - v), by have := div_nonneg hv.1 (sub_pos.2 h2).le; linarith, congrArg φ (k3 v ⟨hv.1, h2⟩)⟩
  · show φ (κ s) = 0
    rw [hκ]; simp [h.zero]

namespace Ck

variable {X : Curve} {s : ℝ} {Y : ℝ → ℂ} {θ : ℝ → ℝ} (h : Ck X s Y θ)
include h

theorem trace : X.trace = insert pole ((fun t => pt (sc (Y t))) '' Ici s) := by
  ext x
  constructor
  · rintro ⟨u, hu, rfl⟩
    rcases hu.2.eq_or_lt with rfl | h1
    · exact Or.inl h.one
    · obtain ⟨t, ht, rfl⟩ := h.surj u hu h1
      exact Or.inr ⟨t, ht, (h.run t ht).symm⟩
  · rintro (rfl | ⟨t, ht, rfl⟩)
    · exact ⟨1, ⟨zero_le_one, le_rfl⟩, h.one⟩
    · exact ⟨_, Ico_subset_Icc_self (h.mem t ht), h.run t ht⟩

theorem first_pole : ft X pole = 1 := by
  refine le_antisymm (N60_4Fin.ft_mem _ _).2 (N16_1Fin.le_firstTime ⟨zero_le_one, le_rfl⟩ fun u hu e => ?_)
  by_contra hn
  obtain ⟨t, ht, rfl⟩ := h.surj u hu (not_le.1 hn)
  rw [h.run t ht] at e
  exact OnePoint.coe_ne_infty _ e

theorem first_le {t : ℝ} (ht : t ≥ s) : ft X (pt (sc (Y t))) ≤ θ t := N16_1Fin.firstTime_le (Ico_subset_Icc_self (h.mem t ht)) (h.run t ht)

/-- The first visit. -/
theorem first {t : ℝ} (ht : t ≥ s) (hm : ∀ t' ≥ s, Y t' = Y t → t ≤ t') : ft X (pt (sc (Y t))) = θ t := by
  refine le_antisymm (h.first_le ht) (N16_1Fin.le_firstTime (Ico_subset_Icc_self (h.mem t ht)) fun u hu e => ?_)
  rcases hu.2.eq_or_lt with rfl | h1
  · exact (h.mem t ht).2.le
  · obtain ⟨t', ht', rfl⟩ := h.surj u hu h1
    rw [h.run t' ht'] at e
    exact h.mono _ _ ht (hm t' ht' (ptsc_inj e))

theorem times_pole : X.times pole = {1} := by
  ext u
  constructor
  · rintro ⟨hu, e⟩
    by_contra hn
    obtain ⟨t, ht, rfl⟩ := h.surj u hu (lt_of_le_of_ne hu.2 hn)
    rw [h.run t ht] at e
    exact OnePoint.coe_ne_infty _ e
  · rintro rfl; exact ⟨⟨zero_le_one, le_rfl⟩, h.one⟩

end Ck

variable {e : Prop} {a b : Passage} {T : Set Lens} {d : InwardLift} {s : ℝ} {E : ℂ → ℂ} {Y : ℝ → ℂ} {x₀ y₀ y₁ t₁ q : ℝ}

/-- A point of the band off the two lines is in a disk. -/
theorem Cy.gap_occ (h : Cy e a b T d s E Y x₀ y₀ y₁ t₁ q) {z : ℂ} (h1 : z ∈ Gap (Fl a b E y₁ q) (Gl b E x₀)) (h2 : z ∈ Hl) : pt (sc z) ∈ (Zf a b E x₀ y₁ q).occupied := by
  have h3 : z ∈ Bn a b E x₀ y₁ q := (h.bn_or ⟨fun h3 => Set.disjoint_left.1 h.line_f.sides.2.2.1 h1.1 h3, fun h3 => Set.disjoint_left.1 h.line_g.sides.2.2.1 h3 h1.2⟩).resolve_right
    (not_lt.2 (le_of_lt h2))
  rcases h3 with ⟨s₀, s₁, τ₀, τ₁, hc, h4, hz⟩ | ⟨t, ht, e1⟩ | ⟨t, ht, e1⟩
  · have h5 : ch (Fl a b E y₁ q) (Gl b E x₀) s₀ s₁ τ₀ τ₁ ∈ (Zf a b E x₀ y₁ q).disks := by
      rw [h.disksF]; exact ⟨s₀, s₁, τ₀, τ₁, hc, (h4 (right_mem_Icc.2 hc.slt.le)).2, rfl⟩
    exact mem_iUnion₂.2 ⟨_, h5, _, ⟨z, hz, rfl⟩, rfl⟩
  · obtain ⟨-, rfl⟩ := pk_arc ⟨ht.1, ht.2.trans (sig_mem _).2.le⟩ e1
    exact absurd h1.1 (N29_5Fin.range_notMem_sides h.line_f _).1
  · obtain ⟨-, rfl⟩ := pk_arc ⟨ht.1, ht.2.trans (sig_mem _).2.le⟩ e1
    exact absurd h1.2 (N29_5Fin.range_notMem_sides h.line_g _).2

/-- **The later path is a limit of the disks.** -/
theorem Cy.y_cl (h : Cy e a b T d s E Y x₀ y₀ y₁ t₁ q) {t : ℝ} (ht : s ≤ t) : Y t ∈ closure (Gap (Fl a b E y₁ q) (Gl b E x₀) ∩ Hl) := by
  have key : ∀ t > s, Y t ∈ closure (Gap (Fl a b E y₁ q) (Gl b E x₀) ∩ Hl) := fun t ht => by
    have hl := h.off_ne t
    set l := 𝓝 t ⊓ 𝓟 {q | d.L q ∈ upSet a.pos ∩ downSet b.pos}
    have h3 : Tendsto Y l (𝓝 (Y t)) := h.cY.continuousAt.tendsto.mono_left inf_le_left
    refine isClosed_closure.mem_of_tendsto h3 ?_
    have h4 : ∀ᶠ r in l, s < r := Filter.mem_inf_of_left (Ioi_mem_nhds ht)
    have h5 : ∀ᶠ r in l, d.L r ∈ upSet a.pos ∩ downSet b.pos := Filter.mem_inf_of_right (mem_principal_self _)
    filter_upwards [h4, h5] with r r1 r2
    have h6 : Y r ∈ closure Hl := by
      show Y r ∈ closure {z : ℂ | z.re < 0}
      rw [Complex.closure_setOf_re_lt]; exact h.Yre r
    rw [← h.tim r r1.le] at r2
    have h7 : ∀ᶠ z in 𝓝[Hl] (Y r), E z ∈ upSet a.pos ∩ downSet b.pos :=
      ((h.cE (Y r) (h.Yre r)).mono fun z hz => le_of_lt (show z.re < 0 from hz)).eventually ((h.la.sides.1.inter h.lb.sides.2.1).mem_nhds r2)
    have : (𝓝[Hl] (Y r)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 h6
    refine mem_closure_of_tendsto (b := 𝓝[Hl] (Y r)) (f := id) (tendsto_id.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [h7, self_mem_nhdsWithin] with z z1 z2
    refine ⟨⟨by_contra fun h8 => ?_, (h.side_g z2).2 z1.2⟩, z2⟩
    by_cases h9 : z ∈ downSet (Fl a b E y₁ q)
    · exact Set.disjoint_left.1 h.la.sides.2.2.1 z1.1 ((h.side_f z2).1 h9)
    · obtain ⟨y, hy⟩ := (h.ran_f z2).1 (N29_5Fin.mem_range_of_notMem h.line_f h8 h9)
      exact (N29_5Fin.range_notMem_sides h.la y).1 (hy ▸ z1.1)
  rcases ht.eq_or_lt with rfl | h1
  · refine isClosed_closure.mem_of_tendsto (h.cY.continuousAt.tendsto.mono_left nhdsWithin_le_nhds : Tendsto Y (𝓝[>] s) _) ?_
    filter_upwards [self_mem_nhdsWithin] with t ht using key t ht
  · exact key t h1

theorem Cy.y_bn (h : Cy e a b T d s E Y x₀ y₀ y₁ t₁ q) {t : ℝ} (ht : s ≤ t) : Y t ∈ Bn a b E x₀ y₁ q := by
  refine closure_minimal ?_ h.bn_closed (h.y_cl ht)
  rintro z ⟨h1, h2⟩
  exact (h.bn_or ⟨fun h3 => Set.disjoint_left.1 h.line_f.sides.2.2.1 h1.1 h3, fun h3 => Set.disjoint_left.1 h.line_g.sides.2.2.1 h3 h1.2⟩).resolve_right (not_lt.2 (le_of_lt h2))

namespace Ck

variable {X : Curve} {θ : ℝ → ℝ} (k : Ck X s Y θ) (h : Cy e a b T d s E Y x₀ y₀ y₁ t₁ q)
include k h

theorem cover : X.trace ⊆ (Zf a b E x₀ y₁ q).closed := by
  rw [k.trace, h.closed_eq]
  exact insert_subset_insert (by rintro _ ⟨t, ht, rfl⟩; exact ⟨_, ⟨_, h.y_bn ht, rfl⟩, rfl⟩)

theorem dense : X.trace ⊆ closure (Zf a b E x₀ y₁ q).occupied := by
  have h1 : ∀ t ≥ s, pt (sc (Y t)) ∈ closure (Zf a b E x₀ y₁ q).occupied := fun t ht =>
    closure_mono (by rintro _ ⟨z, hz, rfl⟩; exact h.gap_occ hz.1 hz.2) (image_closure_subset_closure_image ptsc_cont ⟨_, h.y_cl ht, rfl⟩)
  rw [k.trace]
  rintro _ (rfl | ⟨t, ht, rfl⟩)
  · have h2 := yf_cont (s := s) h.cY h.top 1 ⟨zero_le_one, le_rfl⟩
    rw [ContinuousWithinAt, show yf s Y 1 = pole from if_neg (lt_irrefl _)] at h2
    have h3 : Tendsto (yf s Y) (𝓝[Ioo 0 1] 1) (𝓝 pole) := h2.mono_left (nhdsWithin_mono _ Ioo_subset_Icc_self)
    have : (𝓝[Ioo (0:ℝ) 1] 1).NeBot := right_nhdsWithin_Ioo_neBot zero_lt_one
    refine isClosed_closure.mem_of_tendsto h3 ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    unfold yf; rw [if_pos hu.2]
    exact h1 _ (by have := div_nonneg hu.1.le (sub_pos.2 hu.2).le; linarith)
  · exact h1 t ht

theorem start : X.start = realPt 0 := by
  have := k.run s le_rfl
  rw [k.zero, h.Ys, ← ax_zero, sc_ax] at this
  exact this

end Ck

end IGBlueprint.Lib.N72_3Fin.Cfg
