import IGBlueprint.Lib.N63_1FinClk

/-!
# Node 63.1: following a ray along a stretch

`fol_mat`: a path which follows one ray and then, on an overlap, another ray, follows the first ray on the whole stretch. `fol_chain`: if the
path can always go on following the ray, it follows it up to the end of the stretch.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N63_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_2Fin (Fol Co LocArc neg)
open IGBlueprint.Lib.N28_4Fin (Ridge CR Mat mat_of_rule)

variable {g y y' : ℝ → ℂ} {z z' : ℂ} {p r t T : ℝ} {σ τ : ℝ → ℝ}

theorem fol_glue (h : Fol g y p t σ) (h' : Fol g y t r τ) (e : σ t = τ t) (hpt : p ≤ t) (htr : t ≤ r) :
    Fol g y p r fun x => if x ≤ t then σ x else τ x := by
  have e1 : EqOn (fun x => if x ≤ t then σ x else τ x) σ (Icc p t) := fun x hx => ite_eq_left hx.2
  have e2 : EqOn (fun x => if x ≤ t then σ x else τ x) τ (Icc t r) := fun x hx => by
    by_cases hxt : x ≤ t
    · have : x = t := le_antisymm hxt hx.1
      subst this
      exact (ite_eq_left hxt).trans e
    · exact ite_eq_right hxt
  have hu : Icc p r = Icc p t ∪ Icc t r := (Icc_union_Icc_eq_Icc hpt htr).symm
  refine ⟨?_, ?_, fun x hx => ?_⟩
  · rw [hu]
    exact (h.cont.congr e1).union_of_isClosed (h'.cont.congr e2) isClosed_Icc isClosed_Icc
  · rw [hu]
    exact (h.mono.congr e1.symm).union (h'.mono.congr e2.symm) (isGreatest_Icc hpt) (isLeast_Icc htr)
  · rw [hu] at hx
    rcases hx with hx | hx
    · exact (congrArg y (e1 hx)).trans (h.pos x hx)
    · exact (congrArg y (e2 hx)).trans (h'.pos x hx)

/-- **Two rays with a common arc.** -/
theorem fol_mat (hy : Ridge y z) (hy' : Ridge y' z') (hr : ∀ a b, y a = y' b → CR y y' a b) (h : Fol g y p T σ) {u v : ℝ}
    (h' : Fol g y' u v τ) (hpT : p < T) (huT : u < T) (hTv : T < v) : ∃ ρ, ρ p = σ p ∧ Fol g y p v ρ := by
  set t := (max p u + T) / 2 with ht
  have m1 : max p u < t := by have := max_lt hpT huT; rw [ht]; linarith
  have m2 : t < T := by have := max_lt hpT huT; rw [ht]; linarith
  have hpt : p < t := (le_max_left _ _).trans_lt m1
  have hut : u < t := (le_max_right _ _).trans_lt m1
  have c1 : Co g y t (σ t) := ⟨T, m2, σ, rfl, h.mono' hpt.le le_rfl⟩
  have c2 : Co g y' t (τ t) := ⟨v, m2.trans hTv, τ, rfl, h'.mono' hut.le le_rfl⟩
  obtain ⟨e, he⟩ := mat_of_rule hy hy' hr (c1.symm.trans c2)
  -- the times of the first ray, read from the second one
  have h2 : Fol g y' t v τ := h'.mono' hut.le le_rfl
  have hmem : ∀ x ∈ Icc t v, τ t ≤ τ x := fun x hx => (h2.maps hx).1
  set ρ : ℝ → ℝ := fun x => if hx : τ t ≤ τ x then (e.symm ⟨τ x, hx⟩ : ℝ) else 0 with hρ
  have e1 : ∀ x (hx : x ∈ Icc t v), ρ x = e.symm ⟨τ x, hmem x hx⟩ := fun x hx => dite_eq_left (hmem x hx)
  have h3 : Fol g y t v ρ := by
    refine ⟨?_, fun x hx x' hx' hxx => ?_, fun x hx => ?_⟩
    · rw [continuousOn_iff_continuous_domRestrict]
      have h4 : Continuous fun x : Icc t v => (e.symm ⟨τ x, hmem x x.2⟩ : ℝ) :=
        continuous_subtype_val.comp (e.symm.continuous.comp (Continuous.subtype_mk (continuousOn_iff_continuous_domRestrict.1 h2.cont) _))
      exact h4.congr fun x => (e1 x x.2).symm
    · rw [e1 x hx, e1 x' hx']
      exact e.symm.strictMono (h2.mono hx hx' hxx)
    · rw [e1 x hx, ← he, e.apply_symm_apply]
      exact h2.pos x hx
  have h4 : ρ t = σ t := by
    rw [e1 t ⟨le_rfl, (m2.trans hTv).le⟩]
    have h5 : e.symm ⊥ = ⊥ := e.symm.map_bot
    exact congrArg Subtype.val h5
  refine ⟨fun x => if x ≤ t then σ x else ρ x, ite_eq_left hpt.le, ?_⟩
  exact fol_glue (h.mono' le_rfl m2.le) h3 h4.symm hpt.le (m2.trans hTv).le

theorem fol_uniq (h : Fol g y p T σ) (h' : Fol g y p T τ) (hi : InjOn g (Icc p T)) (e : σ p = τ p) : EqOn σ τ (Icc p T) := by
  have key : ∀ {σ τ : ℝ → ℝ}, Fol g y p T σ → Fol g y p T τ → σ p = τ p → σ T ≤ τ T → EqOn σ τ (Icc p T) := by
    intro σ τ h h' e hle t ht
    have hpT := ht.1.trans ht.2
    have h1 : σ t ∈ Icc (τ p) (τ T) := ⟨e ▸ (h.maps ht).1, (h.maps ht).2.trans hle⟩
    obtain ⟨t', ht', e1⟩ := intermediate_value_Icc hpT h'.cont h1
    have h2 : g t = g t' := by rw [← h.pos t ht, ← h'.pos t' ht', e1]
    rw [← e1, hi ht ht' h2]
  rcases le_total (σ T) (τ T) with hle | hle
  · exact key h h' e hle
  · exact (key h' h e.symm hle).symm

/-- The limit of a followed stretch. -/
theorem fol_lim (hy : Ridge y z) {S : ℝ} (hpS : p < S) (hc : ContinuousOn g (Icc p S)) {ρ : ℝ → ℝ}
    (h : ∀ T, p < T → T < S → Fol g y p T ρ) : ∃ L, Fol g y p S (Function.update ρ S L) := by
  have hne : (Ioo p S).Nonempty := nonempty_Ioo.2 hpS
  have hmo : StrictMonoOn ρ (Ico p S) := fun x hx x' hx' hxx => by
    have := (h ((x' + S) / 2) (by linarith [hx'.1, hx'.2]) (by linarith [hx'.2])).mono
    exact this ⟨hx.1, by linarith [hx'.2]⟩ ⟨hx'.1, by linarith [hx'.2]⟩ hxx
  have hpos : ∀ x ∈ Ico p S, y (ρ x) = g x := fun x hx =>
    (h ((x + S) / 2) (by linarith [hx.1, hx.2]) (by linarith [hx.2])).pos x ⟨hx.1, by linarith [hx.2]⟩
  have hgS : Tendsto g (𝓝[<] S) (𝓝 (g S)) :=
    ((hc S ⟨hpS.le, le_rfl⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsLT hpS)).tendsto
  have hev : ∀ᶠ x in 𝓝[<] S, x ∈ Ico p S := Ico_mem_nhdsLT hpS
  have hyr : Tendsto (fun x => y (ρ x)) (𝓝[<] S) (𝓝 (g S)) := hgS.congr' (hev.mono fun x hx => (hpos x hx).symm)
  have hb : BddAbove (ρ '' Ioo p S) := by
    by_contra hn
    have h1 : Tendsto ρ (𝓝[<] S) atTop := tendsto_atTop.2 fun M => by
      obtain ⟨_, ⟨x, hx, rfl⟩, hM⟩ := not_bddAbove_iff.1 hn M
      filter_upwards [Ioo_mem_nhdsLT hx.2] with x' hx'
      exact hM.le.trans (hmo.monotoneOn (Ioo_subset_Ico_self hx) ⟨hx.1.le.trans hx'.1.le, hx'.2⟩ hx'.1.le)
    exact not_tendsto_nhds_of_tendsto_atTop (tendsto_norm_cobounded_atTop.comp (hy.top.comp h1)) _ hyr.norm
  set L := sSup (ρ '' Ioo p S) with hL
  have hlim : Tendsto ρ (𝓝[<] S) (𝓝 L) := MonotoneOn.tendsto_nhdsWithin_Ioo_left hne (hmo.monotoneOn.mono Ioo_subset_Ico_self) hb
  have hu : ∀ x, x < S → Function.update ρ S L x = ρ x := fun x hx => Function.update_of_ne hx.ne _ _
  refine ⟨L, fun x hx => ?_, fun x hx x' hx' hxx => ?_, fun x hx => ?_⟩
  · rcases hx.2.eq_or_lt with rfl | hlt
    · have h3 : ContinuousWithinAt (Function.update ρ x L) (Iic x) x := by
        rw [← continuousWithinAt_Iio_iff_Iic, ContinuousWithinAt, Function.update_self]
        exact hlim.congr' (eventually_nhdsWithin_of_forall fun a ha => (hu a ha).symm)
      exact h3.mono Icc_subset_Iic_self
    · have h3 := (h ((x + S) / 2) (by linarith [hx.1]) (by linarith)).cont x ⟨hx.1, by linarith⟩
      have h4 : Icc p ((x + S) / 2) ∈ 𝓝[Icc p S] x := by
        rw [mem_nhdsWithin]
        exact ⟨Iio ((x + S) / 2), isOpen_Iio, by show x < _; linarith, fun a ha => ⟨ha.2.1, (show a < _ from ha.1).le⟩⟩
      refine (h3.mono_of_mem_nhdsWithin h4).congr_of_eventuallyEq ?_ (hu x hlt)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hlt)] with a ha using hu a ha
  · have hxS : x < S := hxx.trans_le hx'.2
    rw [hu x hxS]
    rcases hx'.2.eq_or_lt with rfl | hlt
    · rw [Function.update_self]
      have m1 : (x + x') / 2 ∈ Ioo p x' := ⟨by linarith [hx.1], by linarith⟩
      exact (hmo ⟨hx.1, hxS⟩ (Ioo_subset_Ico_self m1) (by linarith)).trans_le (le_csSup hb ⟨_, m1, rfl⟩)
    · rw [hu x' hlt]; exact hmo ⟨hx.1, hxS⟩ ⟨hx'.1, hlt⟩ hxx
  · rcases hx.2.eq_or_lt with rfl | hlt
    · rw [Function.update_self]
      exact tendsto_nhds_unique ((hy.cont.tendsto L).comp hlim) hyr
    · rw [hu x hlt]; exact hpos x ⟨hx.1, hlt⟩

/-- **Following without end.** -/
theorem fol_chain (hy : Ridge y z) (hc : ContinuousOn g (Icc p r)) (hi : InjOn g (Icc p r)) {a : ℝ}
    (h0 : ∃ T > p, T < r ∧ ∃ σ, σ p = a ∧ Fol g y p T σ)
    (step : ∀ T, p < T → T < r → ∀ σ, σ p = a → Fol g y p T σ → ∃ T' > T, ∃ σ', σ' p = a ∧ Fol g y p T' σ') :
    ∀ T, p < T → T < r → ∃ σ, σ p = a ∧ Fol g y p T σ := by
  set P : ℝ → Prop := fun T => ∃ σ, σ p = a ∧ Fol g y p T σ with hP
  have dn : ∀ T T', T ≤ T' → P T' → P T := fun T T' hT ⟨σ, h1, h2⟩ => ⟨σ, h1, h2.mono' le_rfl hT⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨T₁, hp1, hr1, hno⟩ := hcon
  have hno : ¬ P T₁ := fun ⟨σ, h1, h2⟩ => hno σ h1 h2
  obtain ⟨T₀, hp0, hr0, h0⟩ := h0
  set A := {T | p < T ∧ P T} with hA
  have hub : ∀ T ∈ A, T ≤ T₁ := fun T hT => by
    by_contra hn
    exact hno (dn _ _ (not_le.1 hn).le hT.2)
  have hbd : BddAbove A := ⟨T₁, hub⟩
  have hA0 : T₀ ∈ A := ⟨hp0, h0⟩
  set S := sSup A with hS
  have hS1 : S ≤ T₁ := csSup_le ⟨_, hA0⟩ hub
  have hpS : p < S := hp0.trans_le (le_csSup hbd hA0)
  have hlt : ∀ T, T < S → P T := fun T hT => by
    obtain ⟨T', hT', h1⟩ := exists_lt_of_lt_csSup ⟨_, hA0⟩ hT
    exact dn _ _ h1.le hT'.2
  have hSr : S < r := hS1.trans_lt hr1
  choose! F hF1 hF2 using hlt
  set ρ : ℝ → ℝ := fun t => F ((t + S) / 2) t with hρ
  have hfol : ∀ T, p < T → T < S → Fol g y p T ρ := fun T hpT hTS => by
    have m : (T + S) / 2 < S := by linarith
    have e : EqOn ρ (F ((T + S) / 2)) (Icc p T) := fun t ht => by
      have mt : (t + S) / 2 < S := by linarith [ht.2]
      exact fol_uniq (hF2 _ mt) ((hF2 _ m).mono' le_rfl (by linarith [ht.2])) (hi.mono (Icc_subset_Icc le_rfl (by linarith)))
        ((hF1 _ mt).trans (hF1 _ m).symm) ⟨ht.1, by linarith [ht.2]⟩
    have h1 := (hF2 _ m).mono' (s' := p) (u' := T) le_rfl (by linarith)
    exact ⟨h1.cont.congr e, h1.mono.congr e.symm, fun x hx => by rw [e hx]; exact h1.pos x hx⟩
  obtain ⟨L, hL⟩ := fol_lim hy hpS (hc.mono (Icc_subset_Icc le_rfl hSr.le)) hfol
  have h1 : Function.update ρ S L p = a := by
    rw [Function.update_of_ne hpS.ne]
    exact hF1 _ (by linarith)
  obtain ⟨T', hT', σ', h2, h3⟩ := step S hpS hSr _ h1 hL
  exact absurd (le_csSup hbd ⟨hpS.trans hT', σ', h2, h3⟩) (not_le.2 hT')

end IGBlueprint.Lib.N63_1Fin
