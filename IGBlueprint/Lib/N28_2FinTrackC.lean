import IGBlueprint.Lib.N28_2FinTrackB

/-!
# Node 28.2: propagation of a track

`propagate`: a track is continued along a simple arc as long as every reached visit can be continued
a little (`matchedOut`) and the follower does not die at a limit.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N28_2Fin

open IGBlueprint IGBlueprint.Lib.N27_3Fin

/-- A passage with an interval of times and local arcs everywhere. -/
structure IsPath (a : Passage) : Prop where
  ord : a.I.OrdConnected
  arc : ∀ s ∈ a.I, a.localArc s

variable {a b : Passage} {k s u t v x m : ℝ} {σ τ : ℝ → ℝ}

theorem IsPath.cont (h : IsPath a) : ContinuousOn a.pos a.I := fun _ hs =>
  (localArc_cont (h.arc _ hs)).continuousWithinAt

theorem IsPath.contIcc (h : IsPath a) (hs : s ∈ a.I) (hu : u ∈ a.I) :
    ContinuousOn a.pos (Icc s u) := h.cont.mono (h.ord.out hs hu)

theorem Track.eqOn (h : Track a b k s u σ) {u' : ℝ} (h' : Track a b k s u' τ) (hsu : s ≤ u)
    (hu : u ≤ u') (h0 : σ s = τ s) (ia : InjOn a.pos (Icc s u')) : EqOn σ τ (Icc s u) := by
  refine h.unique h' hsu hu h0 ?_
  have h1 := h.injOn hsu (ia.mono (Icc_subset_Icc le_rfl hu))
  have h2 := h'.injOn (hsu.trans hu) ia
  rcases le_total (σ u) (τ u') with hle | hle
  · rw [max_eq_right hle, h0]; exact h2
  · rw [max_eq_left hle]; exact h1

/-- A family of tracks up to all times before `x` whose limit time is a time of the follower gives
a track up to `x`. -/
theorem Track.limit (hsx : s < x) (ha : ∀ y ∈ Icc s x, a.localArc y)
    (h : ∀ y ∈ Ico s x, Track a b k s y σ) (hb : b.localArc (sSup (σ '' Ico s x)))
    (hbd : BddAbove (σ '' Ico s x)) :
    Track a b k s x (Function.update σ x (sSup (σ '' Ico s x))) := by
  set y₀ := sSup (σ '' Ico s x) with hy₀
  set ρ := Function.update σ x y₀ with hρ
  have hmid : ∀ r ∈ Ico s x, r < (r + x) / 2 ∧ (r + x) / 2 ∈ Ico s x := fun r hr =>
    ⟨by linarith [hr.2], by linarith [hr.1, hr.2], by linarith [hr.2]⟩
  have hm : StrictMonoOn σ (Ico s x) := fun p hp q hq hpq =>
    (h q hq).mono ⟨hp.1, hpq.le⟩ ⟨hq.1, le_rfl⟩ hpq
  have hlt : ∀ r ∈ Ico s x, σ r < y₀ := fun r hr =>
    (hm hr (hmid r hr).2 (hmid r hr).1).trans_le (le_csSup hbd (mem_image_of_mem _ (hmid r hr).2))
  have e1 : ∀ r, r ≠ x → ρ r = σ r := fun r hr => Function.update_of_ne hr _ _
  have e2 : ρ x = y₀ := Function.update_self _ _ _
  have hlim : Tendsto σ (𝓝[<] x) (𝓝 y₀) := by
    refine tendsto_order.2 ⟨fun y hy => ?_, fun y hy => ?_⟩
    · obtain ⟨_, ⟨r, hr, rfl⟩, h1⟩ := exists_lt_of_lt_csSup
        ((nonempty_Ico.2 hsx).image σ) hy
      filter_upwards [Ioo_mem_nhdsLT hr.2] with q hq
      exact h1.trans (hm hr ⟨hr.1.trans hq.1.le, hq.2⟩ hq.1)
    · filter_upwards [Ico_mem_nhdsLT hsx] with q hq
      exact (hlt q hq).trans hy
  have hlim' : Tendsto ρ (𝓝[<] x) (𝓝 y₀) :=
    hlim.congr' (eventually_nhdsWithin_of_forall fun r hr => (e1 r (ne_of_lt hr)).symm)
  have hρm : StrictMonoOn ρ (Icc s x) := fun p hp q hq hpq => by
    have hpx : p ∈ Ico s x := ⟨hp.1, hpq.trans_le hq.2⟩
    rw [e1 p hpx.2.ne]
    rcases hq.2.eq_or_lt with rfl | hqx
    · rw [e2]; exact hlt p hpx
    · rw [e1 q hqx.ne]; exact hm hpx ⟨hq.1, hqx⟩ hpq
  have hc : ContinuousOn ρ (Icc s x) := by
    intro r hr
    rcases hr.2.eq_or_lt with rfl | hrx
    · have h1 : Tendsto ρ (𝓝[≤] r) (𝓝 (ρ r)) := by
        rw [← Iio_insert, nhdsWithin_insert, e2]
        exact tendsto_sup.2 ⟨by rw [← e2]; exact tendsto_pure_nhds _ _, hlim'⟩
      exact h1.mono_left (nhdsWithin_mono _ fun _ hq => hq.2)
    · have h2 := hmid r ⟨hr.1, hrx⟩
      have h1 := (h _ h2.2).cont r ⟨hr.1, h2.1.le⟩
      have h3 : ContinuousWithinAt σ (Icc s x) r :=
        h1.mono_of_mem_nhdsWithin (by
          filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h2.1)]
            with q hq hq' using ⟨hq.1, le_of_lt hq'⟩)
      refine h3.congr_of_eventuallyEq ?_ (e1 r hrx.ne)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hrx)] with q hq
      exact e1 q (ne_of_lt hq)
  have hp : ∀ r ∈ Icc s x, b.pos (ρ r) = a.pos r := by
    intro r hr
    rcases hr.2.eq_or_lt with rfl | hrx
    · rw [e2]
      have h1 : Tendsto (fun q => b.pos (σ q)) (𝓝[<] r) (𝓝 (b.pos y₀)) :=
        ((localArc_cont hb).tendsto).comp hlim
      have h2 : Tendsto a.pos (𝓝[<] r) (𝓝 (a.pos r)) :=
        (localArc_cont (ha r ⟨hsx.le, le_rfl⟩)).tendsto.mono_left nhdsWithin_le_nhds
      refine tendsto_nhds_unique (h1.congr' ?_) h2
      filter_upwards [Ico_mem_nhdsLT hsx] with q hq
      exact (h q hq).pos q ⟨hq.1, le_rfl⟩
    · rw [e1 r hrx.ne]
      exact (h r ⟨hr.1, hrx⟩).pos r ⟨hr.1, le_rfl⟩
  refine ⟨hc, hρm, hp, fun r hr => ?_⟩
  have hlow : ∀ r ∈ Ico s x, ∀ᶠ z in 𝓝 (r, r), z.1 ∈ Icc s x → z.2 ∈ Icc s x → z.1 < z.2 →
      N28_2Fin.hgt a k z.1 z.2 = N28_2Fin.hgt b k (ρ z.1) (ρ z.2) := fun r hr => by
    have h2 := hmid r hr
    have h1 := (h _ h2.2).hgt r ⟨hr.1, h2.1.le⟩
    have h3 : ∀ᶠ z in 𝓝 (r, r), z.1 < (r + x) / 2 ∧ z.2 < (r + x) / 2 :=
      prod_mem_nhds (Iio_mem_nhds h2.1) (Iio_mem_nhds h2.1)
    filter_upwards [h1, h3] with z z1 z2 z3 z4 z5
    rw [e1 _ (z2.1.trans h2.2.2).ne, e1 _ (z2.2.trans h2.2.2).ne]
    exact z1 ⟨z3.1, z2.1.le⟩ ⟨z4.1, z2.2.le⟩ z5
  rcases hr.2.eq_or_lt with rfl | hrx
  · refine hgt_near (ha r hr) (by rw [e2]; exact hb) hc hρm hp hr ?_
    refine Metric.nhds_basis_ball.frequently_iff.2 fun ε hε => ?_
    let r' := max s (r - ε / 2)
    have h1 : r' ∈ Ico s r := ⟨le_max_left _ _, max_lt hsx (by linarith)⟩
    have h2 : (r', r') ∈ Metric.ball (r, r) ε := by
      rw [Metric.mem_ball, Prod.dist_eq, max_self, Real.dist_eq, abs_sub_comm,
        abs_of_nonneg (by linarith [h1.2])]
      linarith [le_max_right s (r - ε / 2)]
    have h3 := (hlow r' h1).and (Metric.isOpen_ball.mem_nhds h2)
    obtain ⟨η, hη, h4⟩ := Metric.eventually_nhds_iff.1 h3
    have h5 : 0 < min (η / 2) (r - r') := lt_min (by linarith) (by linarith [h1.2])
    obtain ⟨h6, h7⟩ := h4 (y := (r', r' + min (η / 2) (r - r'))) (by
      rw [Prod.dist_eq, dist_self, Real.dist_eq, add_sub_cancel_left, abs_of_pos h5]
      exact max_lt hη ((min_le_left _ _).trans_lt (by linarith)))
    have h8 : r' + min (η / 2) (r - r') ≤ r := by linarith [min_le_right (η / 2) (r - r')]
    have h9 : r' ∈ Icc s r := ⟨h1.1, h1.2.le⟩
    have h10 : r' + min (η / 2) (r - r') ∈ Icc s r := ⟨by linarith [h1.1], h8⟩
    exact ⟨_, h7, h9, h10, by simp only; linarith, h6 h9 h10 (by simp only; linarith)⟩
  · exact hlow r ⟨hr.1, hrx⟩

/-- **Propagation.** -/
theorem propagate (hsm : s < m) (hmu : m ≤ u) (ha : IsPath a) (hs : s ∈ a.I) (hu : u ∈ a.I)
    (ia : InjOn a.pos (Icc s u)) (hb : IsPath b) (h0 : Track a b k s m σ) (hσm : σ m ∈ b.I)
    (hlim : ∀ y ∈ Ioc m u, ∀ τ, τ s = σ s → (∀ z ∈ Ico s y, Track a b k s z τ) →
      BddAbove (τ '' Ico s y) ∧ sSup (τ '' Ico s y) ∈ b.I)
    (hstep : ∀ y ∈ Ico m u, ∀ τ, τ s = σ s → Track a b k s y τ → τ y ∈ b.I →
      a.matchedOut b k y (τ y)) :
    ∃ τ, Track a b k s u τ ∧ EqOn τ σ (Icc s m) ∧ τ u ∈ b.I := by
  have haI : Icc s u ⊆ a.I := ha.ord.out hs hu
  let S : Set ℝ := {y | y ∈ Icc m u ∧ ∃ τ, Track a b k s y τ ∧ τ s = σ s ∧ τ y ∈ b.I}
  have hmS : m ∈ S := ⟨⟨le_rfl, hmu⟩, σ, h0, rfl, hσm⟩
  have hbd : BddAbove S := ⟨u, fun y hy => hy.1.2⟩
  have hmx : m ≤ sSup S := le_csSup hbd hmS
  have hxu : sSup S ≤ u := csSup_le ⟨m, hmS⟩ fun y hy => hy.1.2
  set x := sSup S with hx
  have hsx : s < x := hsm.trans_le hmx
  have hxS : x ∈ S := by
    rcases hmx.eq_or_lt with h | hmx'
    · rw [← h]; exact hmS
    have h1 : ∀ r ∈ Ico s x, ∃ (τ : ℝ → ℝ) (y : ℝ), r < y ∧ y ≤ u ∧ Track a b k s y τ ∧ τ s = σ s :=
      fun r hr => by
        obtain ⟨y, ⟨hy, τ, h2, h3, -⟩, h4⟩ := exists_lt_of_lt_csSup ⟨m, hmS⟩ hr.2
        exact ⟨τ, y, h4, hy.2, h2, h3⟩
    choose! T Y hY hYu hT hTs using h1
    let ρ : ℝ → ℝ := fun r => T r r
    have he : ∀ z ∈ Ico s x, EqOn ρ (T z) (Icc s z) := fun z hz r hr => by
      have hr' : r ∈ Ico s x := ⟨hr.1, hr.2.trans_lt hz.2⟩
      have hsr : s ≤ r := hr.1
      have h2 : T r s = T z s := (hTs r hr').trans (hTs z hz).symm
      rcases le_total (Y r) (Y z) with hle | hle
      · exact (hT r hr').eqOn (hT z hz) (hsr.trans (hY r hr').le) hle h2
          (ia.mono (Icc_subset_Icc le_rfl (hYu z hz))) ⟨hsr, (hY r hr').le⟩
      · exact ((hT z hz).eqOn (hT r hr') (hz.1.trans (hY z hz).le) hle h2.symm
          (ia.mono (Icc_subset_Icc le_rfl (hYu r hr'))) ⟨hsr, hr.2.trans (hY z hz).le⟩).symm
    have hρ : ∀ z ∈ Ico s x, Track a b k s z ρ := fun z hz =>
      ((hT z hz).mono' le_rfl (hY z hz).le).congr (he z hz)
    have hρs : ρ s = σ s := hTs s ⟨le_rfl, hsx⟩
    obtain ⟨h2, h3⟩ := hlim x ⟨hmx', hxu⟩ ρ hρs hρ
    have h4 := Track.limit hsx (fun y hy => ha.arc y (haI ⟨hy.1, hy.2.trans hxu⟩)) hρ
      (hb.arc _ h3) h2
    refine ⟨⟨hmx, hxu⟩, _, h4, ?_, ?_⟩
    · rw [Function.update_of_ne hsx.ne, hρs]
    · rw [Function.update_self]; exact h3
  obtain ⟨-, τ, h1, h2, h3⟩ := hxS
  have hfin : x = u := by
    by_contra hne
    have hxu' : x < u := lt_of_le_of_ne hxu hne
    obtain ⟨u₁, hu₁, v₁, hv₁, hxu₁, hτv, hag⟩ := hstep x ⟨hmx, hxu'⟩ τ h2 h1 h3
    have hxI : x ∈ a.I := haI ⟨hsx.le, hxu⟩
    have harc := ha.arc x hxI
    obtain ⟨u₂, hu₂, τ', h4, h5, h6⟩ := track_of_agreesOn harc (hb.arc _ h3)
      (h1.pos x ⟨hsx.le, le_rfl⟩).symm hxu₁ hτv (ha.contIcc hxI hu₁) (hb.contIcc h3 hv₁) hag
    have hw : x < min u₂ u := lt_min hu₂.1 hxu'
    have h7 := h6.mono' le_rfl (min_le_left u₂ u)
    have h8 := h1.glue h7 hsx hw h4.symm harc (hb.arc _ h3)
    have h9 : min u₂ u ∈ S := by
      refine ⟨⟨hmx.trans hw.le, min_le_right _ _⟩, _, h8, ?_, ?_⟩
      · simp only [hsx.le, ite_true]; exact h2
      · simp only [not_le.2 hw, ite_false]
        have h10 := h6.maps ⟨hw.le, min_le_left u₂ u⟩
        exact hb.ord.out h3 hv₁ ⟨h4 ▸ h10.1, h10.2.trans h5⟩
    exact absurd (le_csSup hbd h9) (not_le.2 hw)
  rw [hfin] at h1 h3
  exact ⟨τ, h1, (h0.eqOn h1 hsm.le hmu h2.symm ia).symm, h3⟩

end IGBlueprint.Lib.N28_2Fin
