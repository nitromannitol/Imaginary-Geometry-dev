import IGBlueprint.Lib.N53_1FinCFut

/-!
# Node 53.1: from the current cell through the later cells to the end

`reach`: at each time after the current lens the open lenses which the path visits near this time are in one component of the points off the past.
`chain`: hence the part of the current lens at its closing end is in one component with the far left half-plane.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N53_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N48_4Fin
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)

variable {a c : Passage} {T : Set Lens} {B : Lens → Curve} {φ : Lens → ℝ → ℝ} {S : ℝ → ℂ} {l l' : Lens} {τ : ℝ}

/-- Two connected parts with a common point are in one component. -/
theorem comp_of {E C D : Set ℂ} {x w : ℂ} (hC : IsPreconnected C) (hCE : C ⊆ E) (hD : IsPreconnected D) (hDE : D ⊆ E) (hw : w ∈ C)
    (h1 : x ∈ C) (h2 : x ∈ D) : D ⊆ connectedComponentIn E w := by
  have h3 := hC.subset_connectedComponentIn hw hCE h1
  rw [connectedComponentIn_eq h3]
  exact hD.subset_connectedComponentIn h2 hDE

/-- A later lens is off the past. -/
theorem later_off (H : Run a c T B φ S) (hl' : l' ∈ T) (h : τ < φ l' 0) : points l'.dom ⊆ Off2 S τ := fun w hw => by
  obtain ⟨h1, h2⟩ := Run.dom_gap H hl' hw
  refine gap_off H h1 h2 ?_
  rintro ⟨s, hs, rfl⟩
  obtain ⟨v, hv, e⟩ := Run.time_lens H hl' hw
  have h3 := H.mono l' hl' i0 (Ioo_subset_Icc_self hv) hv.1
  have : s ≤ τ := hs
  linarith

/-- **Near one time.** -/
theorem reach (H : Run a c T B φ S) (hl : l ∈ T) (hτ : τ < φ l 1) {V : Set ℂ} (hVc : IsPreconnected V) (hVE : V ⊆ Off2 S τ)
    (hVn : ∃ N ∈ 𝓝 (S (φ l 1)), N ∩ points l.dom ⊆ V) {t : ℝ} (ht : φ l 1 ≤ t) :
    ∃ ε > 0, ∃ w : ℂ, (∀ l' ∈ T, φ l 1 ≤ φ l' 0 → ∀ v ∈ Ioo (0:ℝ) 1, |φ l' v - t| < ε → points l'.dom ⊆ connectedComponentIn (Off2 S τ) w) ∧
      (t = φ l 1 → V ⊆ connectedComponentIn (Off2 S τ) w) := by
  rcases H.cov t with ⟨l₁, hl₁, v₁, hv₁, e₁⟩ | hz
  · -- inside the time of one lens
    have h0 := H.mono l₁ hl₁ i0 (Ioo_subset_Icc_self hv₁) hv₁.1
    have h1 := H.mono l₁ hl₁ (Ioo_subset_Icc_self hv₁) i1 hv₁.2
    rw [e₁] at h0 h1
    have hne : φ l 1 < t := by
      refine lt_of_le_of_ne ht fun e => ?_
      have h2 := (Run.end_con H hl).2
      rw [e, ← e₁] at h2
      -- a contact inside a lens
      obtain ⟨_, _, _, _, _, _, k⟩ := Run.walls2 H
      obtain ⟨y, hy, h3⟩ := k.W.hit _ h2
      have h4 := H.stp_ne hl₁ hv₁
      have h5 := H.stp_room hl₁ (Ioo_subset_Icc_self hv₁)
      rw [stp_sig, ← h3] at h4 h5
      rcases k.W.ends l₁ hl₁ y hy h5 with rfl | rfl
      · exact h4.2 (k.W.en l₁ hl₁).symm
      · exact h4.1 (k.W.ex l₁ hl₁).symm
    have h2 : φ l 1 ≤ φ l₁ 0 := Run.later H hl hl₁ hv₁ (by rwa [e₁])
    obtain ⟨w, hw⟩ := Run.dom_ne H hl₁
    refine ⟨min (t - φ l₁ 0) (φ l₁ 1 - t), lt_min (by linarith) (by linarith), w, fun l' hl' _ v hv hvt => ?_, fun e => absurd e hne.ne'⟩
    obtain ⟨h3, h4⟩ := lt_min_iff.1 hvt
    rw [abs_lt] at h3 h4
    obtain ⟨r, hr, e⟩ := intermediate_value_Ioo zero_le_one (H.cont l₁ hl₁) (show φ l' v ∈ Ioo (φ l₁ 0) (φ l₁ 1) from ⟨by linarith, by linarith⟩)
    have := H.disj l₁ hl₁ l' hl' ⟨_, ⟨r, hr, e⟩, v, hv, rfl⟩
    subst this
    exact (Run.dom_conn H hl₁).subset_connectedComponentIn hw (later_off H hl₁ (hτ.trans_le h2))
  · -- at a contact
    obtain ⟨N, hN, C, hCE, hCc, hNC⟩ := pinch H hz (hτ.trans_le ht)
    obtain ⟨ε, hε, hS⟩ := Metric.mem_nhds_iff.1 (H.cS.continuousAt.preimage_mem_nhds (interior_mem_nhds.2 hN))
    obtain ⟨w, hw⟩ : ∃ w, C.Nonempty → w ∈ C := by
      by_cases h : C.Nonempty
      · exact ⟨h.some, fun _ => h.some_mem⟩
      · exact ⟨0, fun h' => absurd h' h⟩
    refine ⟨ε, hε, w, fun l' hl' h1 v hv hvt => ?_, fun e => ?_⟩
    · have h2 : S (φ l' v) ∈ interior N := hS (by rwa [Metric.mem_ball, Real.dist_eq])
      obtain ⟨x, hx, hx'⟩ := mem_closure_iff.1 (Run.mem_cl H hl' (Ioo_subset_Icc_self hv)) _ isOpen_interior h2
      have h3 := hNC ⟨interior_subset hx, Run.dom_gap H hl' hx'⟩
      exact comp_of hCc hCE (Run.dom_conn H hl') (later_off H hl' (hτ.trans_le h1)) (hw ⟨x, h3⟩) h3 hx'
    · subst e
      obtain ⟨N', hN', hV⟩ := hVn
      obtain ⟨x, hx, hx'⟩ := mem_closure_iff_nhds.1 (Run.mem_cl H hl i1) _ (inter_mem hN hN')
      have h3 := hNC ⟨hx.1, Run.dom_gap H hl hx'⟩
      exact comp_of hCc hCE hVc hVE (hw ⟨x, h3⟩) h3 (hV ⟨hx.2, hx'⟩)

/-- **From the closing end of the current lens to the far left.** -/
theorem chain (H : Run a c T B φ S) (hl : l ∈ T) (hτ : τ < φ l 1) {V : Set ℂ} (hVc : IsPreconnected V) (hVE : V ⊆ Off2 S τ)
    (hVn : ∃ N ∈ 𝓝 (S (φ l 1)), N ∩ points l.dom ⊆ V) {M : ℝ} (hM : ∀ s ≤ τ, M ≤ (S s).re) {x y : ℂ} (hx : x ∈ V) (hy : y.re < M) :
    y ∈ connectedComponentIn (Off2 S τ) x := by
  choose! ε hε w hw hw' using fun t (ht : t ∈ Ici (φ l 1)) => reach H hl hτ hVc hVE hVn (mem_Ici.1 ht)
  set E := Off2 S τ
  have key : ∀ s ∈ Ici (φ l 1), ∀ t ∈ Ici (φ l 1), |t - s| < ε s → connectedComponentIn E (w s) = connectedComponentIn E (w t) := by
    intro s hs t ht hst
    obtain ⟨l', hl', _, ⟨h1, h2⟩, v, hv, rfl⟩ := H.dens t (t + min (ε t) (ε s - |t - s|)) (by
      have := hε t ht; linarith [lt_min this (show 0 < ε s - |t - s| by linarith)])
    have h3 : φ l 1 ≤ φ l' 0 := Run.later H hl hl' hv (lt_of_le_of_lt ht h1)
    obtain ⟨p, hp⟩ := Run.dom_ne H hl'
    have a1 := hw t ht l' hl' h3 v hv (by rw [abs_lt]; constructor <;> linarith [min_le_left (ε t) (ε s - |t - s|), hε t ht]) hp
    have a2 := hw s hs l' hl' h3 v hv (by
      have h4 := min_le_right (ε t) (ε s - |t - s|)
      rw [abs_lt]; constructor <;> linarith [neg_abs_le (t - s), le_abs_self (t - s), abs_nonneg (t - s)]) hp
    rw [connectedComponentIn_eq a1, connectedComponentIn_eq a2]
  have all : ∀ t ∈ Ici (φ l 1), connectedComponentIn E (w (φ l 1)) = connectedComponentIn E (w t) := fun t ht => by
    refine isPreconnected_Ici.induction₂' (fun s t => connectedComponentIn E (w s) = connectedComponentIn E (w t)) (fun s hs => ?_)
      (fun _ _ _ _ _ _ h h' => h.trans h') (mem_Ici.2 le_rfl) ht
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds s (hε s hs))] with t ht ht'
    have := key s hs t ht (by rwa [Metric.mem_ball, Real.dist_eq] at ht')
    exact ⟨this, this.symm⟩
  -- far to the left
  have hL : {z : ℂ | z.re < M} ⊆ E := by
    rintro z hz j ⟨_, ⟨s, hs, rfl⟩, rfl⟩
    have h1 : (deck j (S s)).re < M := hz
    rw [deck_reE] at h1
    exact absurd (hM s hs) (not_le.2 h1)
  obtain ⟨t₀, ht₀⟩ := (H.bot.eventually_lt_atBot M).exists_forall_of_atTop
  set t := max t₀ (φ l 1)
  have htI : t ∈ Ici (φ l 1) := mem_Ici.2 (le_max_right _ _)
  obtain ⟨l', hl', _, ⟨h1, h2⟩, v, hv, rfl⟩ := H.dens t (t + ε t) (by linarith [hε t htI])
  have h3 : φ l 1 ≤ φ l' 0 := Run.later H hl hl' hv (lt_of_le_of_lt htI h1)
  have ho : IsOpen {z : ℂ | z.re < M} := isOpen_lt Complex.continuous_re continuous_const
  obtain ⟨p, hp, hp'⟩ := mem_closure_iff.1 (Run.mem_cl H hl' (Ioo_subset_Icc_self hv)) _ ho (ht₀ _ ((le_max_left _ _).trans h1.le))
  have a1 := hw t htI l' hl' h3 v hv (by rw [abs_lt]; constructor <;> linarith [hε t htI]) hp'
  have a2 := hw' _ (mem_Ici.2 le_rfl) rfl hx
  rw [← connectedComponentIn_eq a2, all t htI, connectedComponentIn_eq a1]
  exact (convex_halfSpace_re_lt M).isPreconnected.subset_connectedComponentIn hp hL hy

end IGBlueprint.Lib.N53_1Fin
