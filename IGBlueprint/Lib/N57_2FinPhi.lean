import IGBlueprint.Lib.N57_2FinCov
import IGBlueprint.Lib.N9_4FinMob
import IGBlueprint.Lib.N59_2FinIncoming

/-!
# Node 57.2: the lifted inverse chart

`Ph W T`: the inverse radial chart at the time `T`, lifted to the cover; it takes the end `pole` to the lifted tip. `Str W T`: the lifts of the past
path, in the coordinate `-1/z`. `Ph_inj`: two points of the closed half-plane with one image are equal, unless the image is on the past path.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N57_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N23_1 (radialCoverInv radialCoverInv_spec radialCoverTip radialCoverTip_exp radialCoverTip_zero radialCoverInv_bijOn deck_eq_of_cover_exp_eq radialCoverInv_boundary_ne_interior)
open IGBlueprint.Lib.N23_1Fin
open IGBlueprint.Lib.N59_2Fin (wc wc_pole continuousAt_wc)

/-- The lifted inverse chart in the coordinate `-1/z`. -/
def ph (W : Angle) (T : ℝ≥0) (w : ℂ) : ℂ := radialCoverInv W T (w + W T) - W 0

/-- The lifted inverse chart. -/
def Ph (W : Angle) (T : ℝ≥0) (x : Sph) : Sph := if x = pt 0 then pt 0 else wp (ph W T (wc x))

/-- The lifts of the past path. -/
def Str (W : Angle) (T : ℝ≥0) : Set ℂ := {z | ∃ t ≤ T, ∃ j : ℤ, z = radialCoverTip W t - W 0 + 2 * π * j}

theorem wc_im {x : Sph} (hx : x ≠ pt 0) (h : x ∈ closure half) : 0 ≤ (wc x).im := by
  have h1 := N17_2Raw.mapsTo_exchange h
  rw [N59_2Fin.exchange_eq hx] at h1
  exact N9_4Fin.mem_shut.1 h1

theorem pt_half {z : ℂ} : pt z ∈ half ↔ 0 < z.im := by
  constructor
  · rintro ⟨w, hw, e⟩; rw [← OnePoint.coe_injective e]; exact hw
  · exact fun h => ⟨z, h, rfl⟩

theorem real_of {x : Sph} (h : x ∈ closure half) (hn : x ∉ half) (hx : x ≠ pt 0) : (wc x).im = 0 := by
  refine le_antisymm (not_lt.1 fun h1 => hn ?_) (wc_im hx h)
  have h2 := N59_2Fin.eq_exchange hx
  have h3 : wc x ≠ 0 := fun e => by rw [e] at h1; exact lt_irrefl _ h1
  rw [h2, N59_2Fin.exchange_of_ne h3, pt_half, Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
  exact div_pos h1 (Complex.normSq_pos.2 h3)

theorem half_wc {x : Sph} (h : x ∈ half) : 0 < (wc x).im := by
  obtain ⟨z, hz, rfl⟩ := h
  have h3 : z ≠ 0 := fun e => by rw [e] at hz; exact lt_irrefl (0:ℝ) hz
  rw [N59_2Fin.wc_pt h3, Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
  exact div_pos hz (Complex.normSq_pos.2 h3)

theorem half_ne {x : Sph} (h : x ∈ half) : x ≠ pt 0 := fun e => by
  rw [e, pt_half] at h; exact lt_irrefl _ h

theorem wp_half {w : ℂ} (h : 0 < w.im) : wp w ∈ half := by
  by_contra hn
  have h1 := real_of (wp_closure h.le) hn (wp_ne w)
  have h2 : wc (wp w) = w := wp_inj (wp_wc (wp_ne w))
  rw [h2] at h1; exact h.ne' h1

theorem wc_wp (w : ℂ) : wc (wp w) = w := wp_inj (wp_wc (wp_ne w))

/-- Near the point zero the coordinate `-1/z` is large. -/
theorem wc_far : Tendsto (fun x => ‖wc x‖) (𝓝[≠] (pt 0)) atTop := by
  have h1 : Tendsto exchange (𝓝[≠] (pt 0)) (𝓝 pole) := by
    rw [← N59_2Fin.exchange_zero]; exact N17_2Rev.continuous_exchange.continuousAt.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun x => (OnePoint.some (wc x) : Sph)) (𝓝[≠] (pt 0)) (𝓝 pole) := by
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact N59_2Fin.exchange_eq hx
  have h3 : Tendsto wc (𝓝[≠] (pt 0)) (Filter.coclosedCompact ℂ) := by
    rw [← OnePoint.comap_coe_nhds_infty, tendsto_comap_iff]; exact h2
  rw [Filter.coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact] at h3
  exact tendsto_norm_cobounded_atTop.comp h3

variable {W : Angle} {T : ℝ≥0} (hA : AllGen W)
include hA

theorem shift_im {w : ℂ} : (w + W T).im = w.im := by simp

theorem ph_im {w : ℂ} (h : 0 ≤ w.im) : 0 ≤ (ph W T w).im := by
  have h1 := (radialCoverInv_spec hA.cont (hA.gen0 T)).2.2.1 (show 0 ≤ (w + W T).im by rwa [shift_im hA])
  have h2 : 0 ≤ (radialCoverInv W T (w + W T)).im := h1
  unfold ph; simpa using h2

theorem ph_pos {w : ℂ} (h : 0 < w.im) : 0 < (ph W T w).im := by
  have h1 := (radialCoverInv_spec hA.cont (hA.gen0 T)).2.2.2.1 (show 0 < (w + W T).im by rwa [shift_im hA])
  have h2 : 0 < (radialCoverInv W T (w + W T)).im := h1
  unfold ph; simpa using h2

theorem ph_cont : ContinuousOn (ph W T) {w | 0 ≤ w.im} := by
  refine (ContinuousOn.comp (radialCoverInv_spec hA.cont (hA.gen0 T)).1 (by fun_prop) fun w hw => ?_).sub continuousOn_const
  show 0 ≤ (w + W T).im
  rwa [shift_im hA]

theorem ph_diff : DifferentiableOn ℂ (ph W T) H := by
  refine (DifferentiableOn.comp (radialCoverInv_spec hA.cont (hA.gen0 T)).2.1 (by fun_prop) fun w hw => ?_).sub_const _
  show 0 < (w + W T).im
  rwa [shift_im hA]

theorem Ph_mem {x : Sph} (h : x ∈ closure half) : Ph W T x ∈ closure half := by
  unfold Ph
  split_ifs with h1
  · rw [← h1]; exact h
  · exact wp_closure (ph_im hA (wc_im h1 h))

theorem Ph_half {x : Sph} (h : x ∈ half) : Ph W T x ∈ half := by
  unfold Ph
  rw [ite_eq_right (half_ne h)]
  exact wp_half (ph_pos hA (half_wc h))

omit hA in
theorem Ph_ne {x : Sph} : Ph W T x = pt 0 ↔ x = pt 0 := by
  unfold Ph
  split_ifs with h1
  · simp [h1]
  · exact ⟨fun h => absurd h (wp_ne _), fun h => absurd h h1⟩

omit hA in
theorem Ph_zero : Ph W T (pt 0) = pt 0 := Ph_ne.2 rfl

/-- **The lifted chart is continuous on the closed half-plane.** -/
theorem Ph_cont : ContinuousOn (Ph W T) (closure half) := by
  intro x hx
  by_cases h0 : x = pt 0
  · subst h0
    rw [← continuousWithinAt_sdiff_self]
    show Tendsto (Ph W T) _ (𝓝 (Ph W T (pt 0)))
    rw [Ph_zero]
    obtain ⟨C, hC⟩ := exists_displacement hA.cont (hA.gen0 T)
    have h1 : Tendsto (fun x => ‖ph W T (wc x)‖) (𝓝[closure half \ {pt 0}] (pt 0)) atTop := by
      have h2 : Tendsto (fun x => ‖wc x‖ - (C + ‖(W T : ℂ)‖ + ‖(W 0 : ℂ)‖)) (𝓝[closure half \ {pt 0}] (pt 0)) atTop :=
        tendsto_atTop_add_const_right _ _ (wc_far.mono_left (nhdsWithin_mono _ fun y hy => hy.2))
      refine tendsto_atTop_mono' _ ?_ h2
      filter_upwards [self_mem_nhdsWithin] with y hy
      have h3 := hC (wc y + W T) (by rw [shift_im hA]; exact wc_im hy.2 hy.1)
      have h4 : wc y = ph W T (wc y) - (radialCoverInv W T (wc y + W T) - (wc y + W T)) + W 0 - W T := by unfold ph; ring
      have h5 : ‖wc y‖ ≤ ‖ph W T (wc y)‖ + ‖radialCoverInv W T (wc y + W T) - (wc y + W T)‖ + ‖(W 0 : ℂ)‖ + ‖(W T : ℂ)‖ := by
        conv_lhs => rw [h4]
        exact (norm_sub_le _ _).trans (add_le_add_left ((norm_add_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)) _)
      linarith
    refine (wp_tendsto h1).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    unfold Ph; rw [ite_eq_right (show y ≠ pt 0 from hy.2)]
  · have h1 : Ph W T =ᶠ[𝓝[closure half] x] fun y => wp (ph W T (wc y)) := by
      filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds h0)] with y hy
      unfold Ph; rw [ite_eq_right hy]
    refine ContinuousWithinAt.congr_of_eventuallyEq ?_ h1 (by unfold Ph; rw [ite_eq_right h0])
    refine wp_cont.continuousAt.comp_continuousWithinAt ?_
    refine Tendsto.comp (ph_cont hA (T := T) (wc x) (wc_im h0 hx)) (tendsto_nhdsWithin_iff.2 ⟨(continuousAt_wc h0).mono_left nhdsWithin_le_nhds, ?_⟩)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_ne.mem_nhds h0)] with y hy hy'
    exact wc_im hy' hy

/-- **Boundary identifications lie on the past path.** -/
theorem inj_real {x y : ℝ} (he : ph W T x = ph W T y) (hq : ph W T x ∉ Str W T) : x = y := by
  -- it is enough to exclude `x < y`
  suffices key : ∀ a b : ℝ, a < b → radialCoverInv W T a = radialCoverInv W T b → (∀ r ≤ T, ∀ j : ℤ, radialCoverInv W T a ≠ radialCoverTip W r + 2 * π * j) → False by
    have e1 : radialCoverInv W T ((x + W T : ℝ) : ℂ) = radialCoverInv W T ((y + W T : ℝ) : ℂ) := by
      push_cast; exact sub_left_injective he
    have e2 : ∀ r ≤ T, ∀ j : ℤ, radialCoverInv W T ((x + W T : ℝ) : ℂ) ≠ radialCoverTip W r + 2 * π * j := fun r hr j e => by
      refine hq ⟨r, hr, j, ?_⟩
      show radialCoverInv W T (x + W T) - W 0 = _
      push_cast at e; rw [e]; ring
    rcases lt_trichotomy x y with h | h | h
    · exact (key _ _ (by linarith) e1 e2).elim
    · exact h
    · exact (key _ _ (by linarith) e1.symm (e1 ▸ e2)).elim
  intro x y hxy he hq
  have hW := hA.cont
  have hg : ∀ r ≤ T, diskGenerated W r := fun r _ => hA.gen0 r
  have hc : ContinuousOn (radialTip W) (Icc 0 T) := hA.tip0.continuousOn
  have hgs := hA.gen0 T
  have hspec := radialCoverInv_spec hW hgs
  set q := radialCoverInv W T x with hqd
  have hnconst := QuantumZipper.CA.Car.not_forall_eq_const_Ioo hspec.2.1 (radialCoverInv_bijOn hW hgs).injOn
    (fun _ _ => rfl) hspec.1 hxy q
  push Not at hnconst
  obtain ⟨t, ht, htq⟩ := hnconst
  have hunb (Z : Set ℂ) (hZ : Z ⊆ liftSet W T \ {q}) (hZc : IsPreconnected Z) (hZu : ¬ Bornology.IsBounded Z)
      (htZ : radialCoverInv W T t ∈ Z) : False := by
    rcases fold hW hg hc hxy he hZ hZc with h | h
    · exact h t ht htZ
    · exact hZu h.2
  have hreal : {z : ℂ | z.im = 0} ⊆ liftSet W T := fun z hz => Or.inl (exp_mem_circle_iff.2 hz)
  rcases real_mem_liftSet hW hgs hc t with htE | ⟨r, hr, htr⟩
  · have him := exp_mem_circle_iff.1 htE
    have hre : radialCoverInv W T t = ((radialCoverInv W T t).re : ℂ) := Complex.ext (by simp) (by simpa using him)
    obtain ⟨Z, hZc, hZu, hZ, hpZ⟩ := exists_real_ray (radialCoverInv W T t).re (q := q) (by rw [← hre]; exact htq)
    exact hunb Z (fun z hz => ⟨hreal (hZ hz).1, (hZ hz).2⟩) hZc hZu (by rw [hre]; exact hpZ)
  · rw [← radialCoverTip_exp hW (hg r hr.2)] at htr
    obtain ⟨j, hj⟩ := deck_eq_of_cover_exp_eq htr.symm
    let γ : ℝ≥0 → ℂ := fun v => radialCoverTip W v + 2 * π * j
    have hγc : Continuous γ := (continuous_coverTip hA).add continuous_const
    have hqγ : ∀ v ≤ T, γ v ≠ q := fun v hv e => hq v hv j e.symm
    have h0 : γ 0 = ((W 0 + 2 * π * j : ℝ) : ℂ) := by
      change radialCoverTip W 0 + 2 * π * j = _
      rw [radialCoverTip_zero hW (hg 0 bot_le)]
      push_cast; ring
    obtain ⟨Z, hZc, hZu, hZ, hpZ⟩ := exists_real_ray (W 0 + 2 * π * j) (q := q) (h0 ▸ hqγ 0 bot_le)
    have hB : IsPreconnected (γ '' Icc 0 r) := isPreconnected_Icc.image _ hγc.continuousOn
    refine hunb (Z ∪ γ '' Icc 0 r) ?_ (IsPreconnected.union _ hpZ ⟨0, ⟨le_rfl, bot_le⟩, h0⟩ hZc hB)
      (fun h => hZu (h.subset subset_union_left)) (Or.inr ⟨r, ⟨bot_le, le_rfl⟩, hj.symm⟩)
    rintro z (hz | ⟨a, ha, rfl⟩)
    · exact ⟨hreal (hZ hz).1, (hZ hz).2⟩
    · exact ⟨coverTip_add_mem hW hg (ha.2.trans hr.2) j, hqγ a (ha.2.trans hr.2)⟩

/-- **The lifted chart is injective off the past path.** -/
theorem Ph_inj {x y : Sph} (hx : x ∈ closure half) (hy : y ∈ closure half) (he : Ph W T x = Ph W T y)
    (hq : x ≠ pt 0 → ph W T (wc x) ∉ Str W T) : x = y := by
  by_cases h0 : x = pt 0
  · subst h0
    rw [Ph_zero] at he
    exact (Ph_ne.1 he.symm).symm
  have h0' : y ≠ pt 0 := fun e => h0 (Ph_ne.1 (he.trans (Ph_ne.2 e)))
  have e : ph W T (wc x) = ph W T (wc y) := by
    unfold Ph at he
    rw [ite_eq_right h0, ite_eq_right h0'] at he
    exact wp_inj he
  have e' : radialCoverInv W T (wc x + W T) = radialCoverInv W T (wc y + W T) := sub_left_injective e
  have back : wc x = wc y → x = y := N59_2Fin.wc_inj h0 h0'
  have hW := hA.cont
  have hg := hA.gen0 T
  have hr : ∀ {z : ℂ}, z.im = 0 → (z.re : ℂ) = z := fun h => Complex.ext (by simp) (by simpa using h.symm)
  rcases (wc_im h0 hx).eq_or_lt with h1 | h1 <;> rcases (wc_im h0' hy).eq_or_lt with h2 | h2
  · have h3 := hr h1.symm
    have h4 := hr h2.symm
    have h5 := inj_real hA (x := (wc x).re) (y := (wc y).re) (by rw [h3, h4]; exact e) (by rw [h3]; exact hq h0)
    exact back (by rw [← h3, ← h4, h5])
  · exact absurd e'.symm (radialCoverInv_boundary_ne_interior hW hg (show 0 < (wc y + W T).im by rwa [shift_im hA]) (by rw [shift_im hA, ← h1]))
  · exact absurd e' (radialCoverInv_boundary_ne_interior hW hg (show 0 < (wc x + W T).im by rwa [shift_im hA]) (by rw [shift_im hA, ← h2]))
  · have h3 := (radialCoverInv_spec hW hg).2.2.2.2.1 (show 0 < (wc x + W T).im by rwa [shift_im hA]) (show 0 < (wc y + W T).im by rwa [shift_im hA]) e'
    exact back (add_right_cancel h3)

end IGBlueprint.Lib.N57_2Fin
