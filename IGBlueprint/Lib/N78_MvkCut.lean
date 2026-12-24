import IGBlueprint.Lib.N78_MvaCls
import IGBlueprint.Lib.N78_Mct
import IGBlueprint.Lib.N5_4FinLand

/-!
# Node 78.1, `CutSidesStep`: the clauses of a line from those of its parts

`fam`: a countable family of small closed sets, all of the sphere or on the wall. `path_of_cuts`: when `PathSides` holds for the line `Z` stopped at each
set of the family which it meets, it holds for `Z`. The clauses inside the line are read from a part which stops a little before the end (`cut_late`); at
a landing point the part stops exactly there (`cut_at`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N78_Mvk

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib IGBlueprint.Lib.N78_Mva

attribute [local instance] CurveBorel.sph_secondCountable

local notation "I" => unitInterval

/-! ### The sets -/

/-- Small closed sets of the sphere (`false`) and of the wall (`true`). -/
def fam (i : TopologicalSpace.countableBasis Sph × Bool) : Set Sph := if i.2 then closure i.1.1 ∩ halfᶜ else closure i.1.1

theorem half_open : IsOpen half := OnePoint.isOpenMap_coe _ QuantumZipper.isOpen_H

theorem fam_closed (i) : IsClosed (fam i) := by
  unfold fam
  split_ifs
  · exact isClosed_closure.inter half_open.isClosed_compl
  · exact isClosed_closure

variable {Z : Curve}

/-- A small closed neighbourhood off a part of the line. -/
theorem small_off (hZ : Z.Simple) {v σ : ℝ} (hσ : σ ∈ I) (hv : v < σ) :
    ∃ B : TopologicalSpace.countableBasis Sph, Z.run σ ∈ B.1 ∧ ∀ u ∈ Icc 0 v, Z.run u ∉ closure B.1 := by
  have hI : Icc 0 v ⊆ I := Icc_subset_Icc_right (hv.le.trans hσ.2)
  have hc : IsClosed (Z.run '' Icc 0 v) := (isCompact_Icc.image_of_continuousOn ((N1_2.continuousOn_run Z).mono hI)).isClosed
  have hn : Z.run σ ∈ (Z.run '' Icc 0 v)ᶜ := by
    rintro ⟨u, hu, e⟩
    exact absurd (hZ (hI hu) hσ e ▸ hu.2) (not_le.2 hv)
  obtain ⟨B, hB, h1, h2⟩ := (TopologicalSpace.isBasis_countableBasis Sph).exists_closure_subset (hc.isOpen_compl.mem_nhds hn)
  exact ⟨⟨B, hB⟩, h1, fun u hu h => h2 h ⟨u, hu, rfl⟩⟩

theorem time_le {C : Set Sph} {t : ℝ} (ht : t ∈ I) (h : Z.run t ∈ C) : Z.firstTime C ≤ t :=
  csInf_le ⟨0, by rintro x (rfl | hx); exacts [zero_le_one, hx.1.1]⟩ (.inr ⟨ht, h⟩)

/-- A stop later than a given time. -/
theorem cut_late (hZ : Z.Simple) {v : ℝ} (hv : v < 1) : ∃ i, (Z.trace ∩ fam i).Nonempty ∧ v < Z.firstTime (fam i) := by
  obtain ⟨B, h1, h2⟩ := small_off hZ ⟨zero_le_one, le_rfl⟩ hv
  refine ⟨(B, false), ⟨Z.run 1, ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩, subset_closure h1⟩, not_le.1 fun h => ?_⟩
  obtain ⟨h3, h4 | h4⟩ := N5_4Fin.firstTime_hit (fam_closed (B, false)) Z
  · exact h2 _ ⟨h3.1, h⟩ h4
  · exact absurd (h4 ▸ h) (not_le.2 hv)

/-- A stop at a landing point. -/
theorem cut_at (hZ : Z.Simple) {v σ : ℝ} (hσ : σ ∈ I) (hv : v < σ) (h0 : Z.run σ ∉ half) (h : ∀ u ∈ Ioo v σ, Z.run u ∈ half) :
    ∃ i, (Z.trace ∩ fam i).Nonempty ∧ Z.firstTime (fam i) = σ := by
  obtain ⟨B, h1, h2⟩ := small_off hZ hσ hv
  have hm : Z.run σ ∈ fam (B, true) := ⟨subset_closure h1, h0⟩
  refine ⟨(B, true), ⟨Z.run σ, ⟨σ, hσ, rfl⟩, hm⟩, le_antisymm (time_le hσ hm) (not_lt.1 fun h3 => ?_)⟩
  obtain ⟨h4, h5 | h5⟩ := N5_4Fin.firstTime_hit (fam_closed (B, true)) Z
  · rcases le_or_gt (Z.firstTime (fam (B, true))) v with h6 | h6
    · exact h2 _ ⟨h4.1, h6⟩ h5.1
    · exact h5.2 (h _ ⟨h6, h3⟩)
  · exact absurd (h5 ▸ h3) (not_lt.2 hσ.2)

/-! ### Runs along the stopped line -/

variable {φ : ℂ → ℂ} {s t x0 : ℝ} {τ : ℝ → ℝ} {C : Set Sph}

theorem run_through (Z : Curve) (C : Set Sph) {u : ℝ} (hu : u ∈ I) : (Z.through C).run u = Z.run (Z.firstTime C * u) :=
  N17_1Fin.part_run Z (N15_3G1Cut.firstTime_mem Z C) hu

theorem line_cut (h : OnLine φ Z τ s t) (h0 : 0 < Z.firstTime C) (hτ : ∀ x ∈ Ioo s t, τ x ≤ Z.firstTime C) :
    OnLine φ (Z.through C) (fun x => τ x / Z.firstTime C) s t := by
  refine ⟨h.1.div_const _, fun x hx => ?_⟩
  obtain ⟨h1, h2, h3⟩ := h.2 x hx
  have h4 : τ x / Z.firstTime C ∈ I := ⟨div_nonneg h2.1 h0.le, (div_le_one h0).2 (hτ x hx)⟩
  exact ⟨h1, h4, by rw [run_through Z C h4, mul_div_cancel₀ _ h0.ne']; exact h3⟩

theorem fwd_cut (h : OnLine φ Z τ s t) (hm : StrictMonoOn τ (Ioo s t)) (h0 : 0 < Z.firstTime C) (hτ : ∀ x ∈ Ioo s t, τ x ≤ Z.firstTime C) :
    RunsFwd φ (Z.through C) s t := ⟨_, line_cut h h0 hτ, fun _ hx _ hy hxy => div_lt_div_of_pos_right (hm hx hy hxy) h0⟩

theorem bwd_cut (h : OnLine φ Z τ s t) (hm : StrictAntiOn τ (Ioo s t)) (h0 : 0 < Z.firstTime C) (hτ : ∀ x ∈ Ioo s t, τ x ≤ Z.firstTime C) :
    RunsBwd φ (Z.through C) s t := ⟨_, line_cut h h0 hτ, fun _ hx _ hy hxy => div_lt_div_of_pos_right (hm hx hy hxy) h0⟩

theorem on_mono (h : OnLine φ Z τ s t) {u v : ℝ} (hu : s ≤ u) (hv : v ≤ t) : OnLine φ Z τ u v :=
  ⟨h.1.mono (Ioo_subset_Ioo hu hv), fun x hx => h.2 x ⟨hu.trans_lt hx.1, hx.2.trans_le hv⟩⟩

/-! ### The time at the end of a run -/

theorem real_cont (hφ : ContinuousOn φ (H ∪ (fun x : ℝ => (x : ℂ)) '' Ioo s t)) (h1 : s < x0) (h2 : x0 < t) :
    ContinuousAt (fun x : ℝ => pt (φ (x : ℂ))) x0 := by
  have h : ContinuousOn (fun x : ℝ => φ (x : ℂ)) (Ioo s t) :=
    hφ.comp Complex.continuous_ofReal.continuousOn fun x hx => .inr ⟨x, hx, rfl⟩
  exact OnePoint.continuous_coe.continuousAt.comp (h.continuousAt (Ioo_mem_nhds h1 h2))

theorem time_lim {l : Filter ℝ} [NeBot l] (hl : l ≤ 𝓝 x0) (hφ : ContinuousAt (fun x : ℝ => pt (φ (x : ℂ))) x0) {σ : ℝ} (h : Tendsto τ l (𝓝 σ))
    (hon : ∀ᶠ x in l, τ x ∈ I ∧ pt (φ (x : ℂ)) = Z.run (τ x)) : σ ∈ I ∧ Z.run σ = pt (φ (x0 : ℂ)) := by
  have hσ : σ ∈ I := isClosed_Icc.mem_of_tendsto h (hon.mono fun _ h => h.1)
  refine ⟨hσ, tendsto_nhds_unique ?_ (hφ.tendsto.mono_left hl)⟩
  have h1 : Tendsto (fun x => Z.run (τ x)) l (𝓝 (Z.run σ)) :=
    ((N1_2.continuousOn_run Z) σ hσ).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨h, hon.mono fun _ h => h.1⟩)
  exact h1.congr' (hon.mono fun _ h => h.2.symm)

variable (hφ : ContinuousAt (fun x : ℝ => pt (φ (x : ℂ))) x0)

include hφ in
/-- A forward run which ends at `x0`. -/
theorem fwd_end (hs : s < x0) (h : OnLine φ Z τ s x0) (hm : StrictMonoOn τ (Ioo s x0)) :
    ∃ σ ∈ I, Z.run σ = pt (φ (x0 : ℂ)) ∧ (∀ x ∈ Ioo s x0, τ x < σ) ∧ Tendsto τ (𝓝[<] x0) (𝓝 σ) := by
  have hb : BddAbove (τ '' Ioo s x0) := ⟨1, by rintro _ ⟨x, hx, rfl⟩; exact (h.2 x hx).2.1.2⟩
  have h1 := hm.monotoneOn.tendsto_nhdsWithin_Ioo_left (nonempty_Ioo.2 hs) hb
  obtain ⟨h2, h3⟩ := time_lim (Z := Z) nhdsWithin_le_nhds hφ h1 (by
    filter_upwards [Ioo_mem_nhdsLT hs] with x hx using ⟨(h.2 x hx).2.1, (h.2 x hx).2.2⟩)
  refine ⟨_, h2, h3, fun x hx => ?_, h1⟩
  obtain ⟨y, hy1, hy2⟩ := exists_between hx.2
  have hy : y ∈ Ioo s x0 := ⟨hx.1.trans hy1, hy2⟩
  exact (hm hx hy hy1).trans_le (le_csSup hb ⟨y, hy, rfl⟩)

include hφ in
/-- A backward run which begins at `x0`. -/
theorem bwd_begin (ht : x0 < t) (h : OnLine φ Z τ x0 t) (hm : StrictAntiOn τ (Ioo x0 t)) :
    ∃ σ ∈ I, Z.run σ = pt (φ (x0 : ℂ)) ∧ (∀ x ∈ Ioo x0 t, τ x < σ) ∧ Tendsto τ (𝓝[>] x0) (𝓝 σ) := by
  have hb : BddAbove (τ '' Ioo x0 t) := ⟨1, by rintro _ ⟨x, hx, rfl⟩; exact (h.2 x hx).2.1.2⟩
  have h1 := hm.antitoneOn.tendsto_nhdsWithin_Ioo_right (nonempty_Ioo.2 ht) hb
  obtain ⟨h2, h3⟩ := time_lim (Z := Z) nhdsWithin_le_nhds hφ h1 (by
    filter_upwards [Ioo_mem_nhdsGT ht] with x hx using ⟨(h.2 x hx).2.1, (h.2 x hx).2.2⟩)
  refine ⟨_, h2, h3, fun x hx => ?_, h1⟩
  obtain ⟨y, hy1, hy2⟩ := exists_between hx.1
  have hy : y ∈ Ioo x0 t := ⟨hy1, hy2.trans hx.2⟩
  exact (hm hy hx hy2).trans_le (le_csSup hb ⟨y, hy, rfl⟩)

include hφ in
/-- A forward run which begins at `x0`. -/
theorem fwd_begin (ht : x0 < t) (h : OnLine φ Z τ x0 t) (hm : StrictMonoOn τ (Ioo x0 t)) :
    ∃ σ ∈ I, Z.run σ = pt (φ (x0 : ℂ)) ∧ ∀ x ∈ Ioo x0 t, σ < τ x := by
  have hb : BddBelow (τ '' Ioo x0 t) := ⟨0, by rintro _ ⟨x, hx, rfl⟩; exact (h.2 x hx).2.1.1⟩
  have h1 := hm.monotoneOn.tendsto_nhdsWithin_Ioo_right (nonempty_Ioo.2 ht) hb
  obtain ⟨h2, h3⟩ := time_lim (Z := Z) nhdsWithin_le_nhds hφ h1 (by
    filter_upwards [Ioo_mem_nhdsGT ht] with x hx using ⟨(h.2 x hx).2.1, (h.2 x hx).2.2⟩)
  refine ⟨_, h2, h3, fun x hx => ?_⟩
  obtain ⟨y, hy1, hy2⟩ := exists_between hx.1
  have hy : y ∈ Ioo x0 t := ⟨hy1, hy2.trans hx.2⟩
  exact (csInf_le hb ⟨y, hy, rfl⟩).trans_lt (hm hy hx hy2)

include hφ in
/-- A backward run which ends at `x0`. -/
theorem bwd_end (hs : s < x0) (h : OnLine φ Z τ s x0) (hm : StrictAntiOn τ (Ioo s x0)) :
    ∃ σ ∈ I, Z.run σ = pt (φ (x0 : ℂ)) ∧ ∀ x ∈ Ioo s x0, σ < τ x := by
  have hb : BddBelow (τ '' Ioo s x0) := ⟨0, by rintro _ ⟨x, hx, rfl⟩; exact (h.2 x hx).2.1.1⟩
  have h1 := hm.antitoneOn.tendsto_nhdsWithin_Ioo_left (nonempty_Ioo.2 hs) hb
  obtain ⟨h2, h3⟩ := time_lim (Z := Z) nhdsWithin_le_nhds hφ h1 (by
    filter_upwards [Ioo_mem_nhdsLT hs] with x hx using ⟨(h.2 x hx).2.1, (h.2 x hx).2.2⟩)
  refine ⟨_, h2, h3, fun x hx => ?_⟩
  obtain ⟨y, hy1, hy2⟩ := exists_between hx.2
  have hy : y ∈ Ioo s x0 := ⟨hx.1.trans hy1, hy2⟩
  exact (csInf_le hb ⟨y, hy, rfl⟩).trans_lt (hm hx hy hy1)

/-- Just before the time `σ` the line is in the open half plane. -/
theorem half_before {l : Filter ℝ} [NeBot l] {a b σ : ℝ} (hab : a < b) (h : OnLine φ Z τ a b) (hσ : ∀ x ∈ Ioo a b, τ x < σ) (hl : Tendsto τ l (𝓝 σ))
    (hm : ∀ᶠ x in l, x ∈ Ioo a b) : ∃ v < σ, ∀ u ∈ Ioo v σ, Z.run u ∈ half := by
  obtain ⟨r, hr⟩ := nonempty_Ioo.2 hab
  refine ⟨τ r, hσ r hr, fun u hu => ?_⟩
  obtain ⟨x, hx1, hx⟩ := ((hl.eventually (lt_mem_nhds hu.2)).and hm).exists
  have hsub : uIcc r x ⊆ Ioo a b := ordConnected_Ioo.uIcc_subset hr hx
  obtain ⟨z, hz, rfl⟩ := intermediate_value_uIcc (h.1.mono hsub) (Icc_subset_uIcc ⟨hu.1.le, hx1.le⟩)
  obtain ⟨h1, -, h3⟩ := h.2 z (hsub hz)
  exact ⟨φ z, h1, h3⟩

end IGBlueprint.Lib.N78_Mvk
