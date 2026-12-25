import IGBlueprint.Lib.RingStrandsDef

/-!
# Following maps: change of the followed path, and the passage to the end

Statements about paths only, used by the helper line.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.RingStrands

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N31_1Fin
open IGBlueprint.Lib.N28_2Fin (Co Fol)

variable {x y σ : ℝ → ℂ} {τ : ℝ → ℝ} {a b s t : ℝ}

theorem exit_eq {x : ℝ → ℂ} {V : Set ℂ} {T T' : ℝ} (h : ExitAt x V T) (h' : ExitAt x V T') : T = T' := by
  rcases lt_trichotomy T T' with hlt | he | hlt
  · exact absurd (h'.2 T hlt) h.1
  · exact he
  · exact absurd (h.2 T' hlt) h'.1

/-- A followed arc is carried through a change of time of the followed path. -/
theorem iso_lift {T T' : ℝ} (e : Iic T ≃o Iic T') (he : ∀ r : Iic T, y (e r) = x r) (hf : Fol σ x a b τ) (hab : a ≤ b)
    (hb : τ b ≤ T) :
    ∃ τ', Fol σ y a b τ' ∧ (τ b = T → τ' b = T') ∧ ∀ u ≤ τ' b, ∃ v ≤ τ b, y u = x v := by
  let g : ℝ → Iic T := fun q => ⟨min q T, mem_Iic.2 (min_le_right q T)⟩
  have hg : ∀ r ∈ Icc a b, (g (τ r) : ℝ) = τ r := fun r hr => min_eq_left ((hf.maps hr).2.trans hb)
  have hgc : Continuous g := (continuous_id.min continuous_const).subtype_mk _
  have hbm : b ∈ Icc a b := ⟨hab, le_rfl⟩
  refine ⟨fun r => (e (g (τ r)) : ℝ), ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · exact continuous_subtype_val.comp_continuousOn (e.continuous.comp_continuousOn (hgc.comp_continuousOn hf.cont))
  · intro p hp q hq hpq
    refine Subtype.coe_lt_coe.2 (e.strictMono (Subtype.coe_lt_coe.1 ?_))
    rw [hg p hp, hg q hq]
    exact hf.mono hp hq hpq
  · intro r hr
    show y (e (g (τ r))) = σ r
    rw [he, hg r hr, hf.pos r hr]
  · intro h
    have h0 : g (τ b) = ⟨T, self_mem_Iic⟩ := Subtype.ext (by rw [hg b hbm, h])
    show (e (g (τ b)) : ℝ) = T'
    rw [h0]
    have h1 : e.symm ⟨T', self_mem_Iic⟩ ≤ ⟨T, self_mem_Iic⟩ := (e.symm _).2
    exact le_antisymm (e _).2 (e.symm_apply_le.1 h1)
  · intro u hu
    have huT : u ≤ T' := hu.trans (e (g (τ b))).2
    have h1 : e.symm ⟨u, huT⟩ ≤ g (τ b) := e.symm_apply_le.2 hu
    refine ⟨(e.symm ⟨u, huT⟩ : ℝ), (Subtype.coe_le_coe.2 h1).trans_eq (hg b hbm), ?_⟩
    rw [← he, e.apply_symm_apply]

/-- A followed arc is carried to a path with a common tail. -/
theorem mat_fol (h : Mat x y s t) (hf : Fol σ x a b τ) (hab : a ≤ b) (hs : s ≤ τ a) :
    ∃ τ', Fol σ y a b τ' ∧ (τ a = s → τ' a = t) ∧ ∀ v ∈ Icc t (τ' b), ∃ r ∈ Icc s (τ b), y v = x r := by
  obtain ⟨e, he⟩ := h
  let g : ℝ → Ici s := fun q => ⟨max q s, mem_Ici.2 (le_max_right q s)⟩
  have hg : ∀ r ∈ Icc a b, (g (τ r) : ℝ) = τ r := fun r hr => max_eq_left (hs.trans (hf.maps hr).1)
  have hgc : Continuous g := (continuous_id.max continuous_const).subtype_mk _
  refine ⟨fun r => (e (g (τ r)) : ℝ), ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · exact continuous_subtype_val.comp_continuousOn (e.continuous.comp_continuousOn (hgc.comp_continuousOn hf.cont))
  · intro p hp q hq hpq
    refine Subtype.coe_lt_coe.2 (e.strictMono (Subtype.coe_lt_coe.1 ?_))
    rw [hg p hp, hg q hq]
    exact hf.mono hp hq hpq
  · intro r hr
    show y (e (g (τ r))) = σ r
    rw [he, hg r hr, hf.pos r hr]
  · intro h
    have h0 : g (τ a) = ⟨s, self_mem_Ici⟩ := Subtype.ext (by rw [hg a ⟨le_rfl, hab⟩, h])
    show (e (g (τ a)) : ℝ) = t
    rw [h0]
    exact iso_base e
  · intro v hv
    have h1 : e.symm ⟨v, hv.1⟩ ≤ g (τ b) := e.symm_apply_le.2 hv.2
    refine ⟨(e.symm ⟨v, hv.1⟩ : ℝ), ⟨(e.symm _).2, (Subtype.coe_le_coe.2 h1).trans_eq (hg b ⟨hab, le_rfl⟩)⟩, ?_⟩
    rw [← he, e.apply_symm_apply]

/-- **The end.** If the line follows `σ` up to every time before `e`, then it follows it up to `e`, and leaves the set
there. -/
theorem lift_to_end {y σ : ℝ → ℂ} (hy : Continuous y) (hloc : ∀ s, N28_2Fin.LocArc y s) {t₁ e τ₁ T' : ℝ} (hte : t₁ < e)
    (hσ : ContinuousOn σ (Icc t₁ e)) {V : Set ℂ} (hT : ExitAt y V T') (he : σ e ∉ V)
    (h : ∀ u ∈ Ioo t₁ e, ∃ τ, Fol σ y t₁ u τ ∧ τ t₁ = τ₁ ∧ τ u < T') :
    ∃ τ, Fol σ y t₁ e τ ∧ τ t₁ = τ₁ ∧ τ e = T' := by
  choose! G hG using h
  have hmid : ∀ q ∈ Ico t₁ e, (q + e) / 2 ∈ Ioo t₁ e ∧ q ≤ (q + e) / 2 := fun q hq =>
    ⟨⟨by linarith [hq.1, hq.2], by linarith [hq.2]⟩, by linarith [hq.2]⟩
  let R : ℝ → ℝ := fun q => G ((q + e) / 2) q
  have hR : ∀ q ∈ Ico t₁ e, EqOn R (G ((q + e) / 2)) (Icc t₁ q) := by
    intro q hq p hp
    have hp' : p ∈ Ico t₁ e := ⟨hp.1, hp.2.trans_lt hq.2⟩
    have h1 := (hG _ (hmid p hp').1)
    have h2 := (hG _ (hmid q hq).1)
    exact Fol.eqOn hloc (h1.1.mono' le_rfl (hmid p hp').2) (h2.1.mono' le_rfl (hp.2.trans (hmid q hq).2))
      (h1.2.1.trans h2.2.1.symm) hp.1 ⟨hp.1, le_rfl⟩
  have hRF : ∀ q ∈ Ico t₁ e, Fol σ y t₁ q R := fun q hq => by
    have h1 := (hG _ (hmid q hq).1).1.mono' le_rfl (hmid q hq).2
    exact ⟨h1.cont.congr (hR q hq), h1.mono.congr (hR q hq).symm, fun r hr => by
      rw [hR q hq hr]
      exact h1.pos r hr⟩
  have hRT : ∀ q ∈ Ico t₁ e, R q < T' := fun q hq => by
    have h1 := hG _ (hmid q hq).1
    have hqm := (hmid q hq).2
    exact (h1.1.mono.monotoneOn ⟨hq.1, hqm⟩ ⟨hq.1.trans hqm, le_rfl⟩ hqm).trans_lt h1.2.2
  have hmono : StrictMonoOn R (Ico t₁ e) := fun p hp q hq hpq =>
    (hRF q hq).mono ⟨hp.1, hpq.le⟩ ⟨hq.1, le_rfl⟩ hpq
  have hne : (R '' Ico t₁ e).Nonempty := ⟨_, t₁, ⟨le_rfl, hte⟩, rfl⟩
  have hbd : BddAbove (R '' Ico t₁ e) := ⟨T', by
    rintro _ ⟨q, hq, rfl⟩
    exact (hRT q hq).le⟩
  set S := sSup (R '' Ico t₁ e) with hSd
  have hIo : Ico t₁ e ∈ 𝓝[<] e := Ico_mem_nhdsLT hte
  have hlim : Tendsto R (𝓝[<] e) (𝓝 S) := by
    refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
    · obtain ⟨_, ⟨q, hq, rfl⟩, haq⟩ := exists_lt_of_lt_csSup hne ha
      filter_upwards [Ico_mem_nhdsLT hq.2] with r hr
      exact haq.trans_le (hmono.monotoneOn hq ⟨hq.1.trans hr.1, hr.2⟩ hr.1)
    · filter_upwards [hIo] with r hr
      exact (le_csSup hbd ⟨r, hr, rfl⟩).trans_lt ha
  have hlt : ∀ q ∈ Ico t₁ e, R q < S := fun q hq => by
    obtain ⟨r, hqr, hre⟩ := exists_between hq.2
    exact (hmono hq ⟨hq.1.trans hqr.le, hre⟩ hqr).trans_le (le_csSup hbd ⟨r, ⟨hq.1.trans hqr.le, hre⟩, rfl⟩)
  have hyS : y S = σ e := by
    have h1 : Tendsto (fun q => y (R q)) (𝓝[<] e) (𝓝 (y S)) := (hy.tendsto S).comp hlim
    have h2 : Tendsto σ (𝓝[<] e) (𝓝 (σ e)) :=
      (hσ e (right_mem_Icc.2 hte.le)).mono_left
        (nhdsWithin_le_of_mem (mem_of_superset hIo Ico_subset_Icc_self))
    refine tendsto_nhds_unique h1 (h2.congr' ?_)
    filter_upwards [hIo] with q hq using ((hRF q hq).pos q ⟨hq.1, le_rfl⟩).symm
  have hST : S = T' := by
    refine le_antisymm (csSup_le hne (by
      rintro _ ⟨q, hq, rfl⟩
      exact (hRT q hq).le)) (not_lt.1 fun h => ?_)
    exact he (hyS ▸ hT.2 S h)
  have hup : ∀ q ∈ Ico t₁ e, Function.update R e T' q = R q := fun q hq => Function.update_of_ne hq.2.ne _ _
  refine ⟨Function.update R e T', ⟨?_, ?_, ?_⟩, ?_, Function.update_self _ _ _⟩
  · intro q hq
    rcases hq.2.lt_or_eq with hlt' | rfl
    · have h1 : ContinuousWithinAt R (Icc t₁ e) q := by
        obtain ⟨r, hqr, hre⟩ := exists_between hlt'
        refine ((hRF r ⟨hq.1.trans hqr.le, hre⟩).cont q ⟨hq.1, hqr.le⟩).mono_of_mem_nhdsWithin ?_
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hqr)]
          with p hp hpr using ⟨hp.1, hpr.le⟩
      refine h1.congr_of_eventuallyEq ?_ (Function.update_of_ne hlt'.ne _ _)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hlt')] with p hp
      exact Function.update_of_ne (ne_of_lt hp) _ _
    · have h1 : ContinuousWithinAt (Function.update R q T') (Iio q) q := by
        rw [continuousWithinAt_update_same, ← hST]
        exact hlim.mono_left (nhdsWithin_mono _ sdiff_subset)
      have h2 : ContinuousWithinAt (Function.update R q T') (Iic q) q :=
        continuousWithinAt_Iio_iff_Iic.1 h1
      exact h2.mono fun p hp => hp.2
  · intro p hp q hq hpq
    have hpe : p ∈ Ico t₁ e := ⟨hp.1, hpq.trans_le hq.2⟩
    rw [hup p hpe]
    rcases hq.2.lt_or_eq with hlt' | rfl
    · rw [hup q ⟨hq.1, hlt'⟩]
      exact hmono hpe ⟨hq.1, hlt'⟩ hpq
    · rw [Function.update_self, ← hST]
      exact hlt p hpe
  · intro q hq
    rcases hq.2.lt_or_eq with hlt' | rfl
    · rw [hup q ⟨hq.1, hlt'⟩]
      exact (hRF q ⟨hq.1, hlt'⟩).pos q ⟨hq.1, le_rfl⟩
    · rw [Function.update_self, ← hST]
      exact hyS
  · rw [hup t₁ ⟨le_rfl, hte⟩]
    exact (hG _ (hmid t₁ ⟨le_rfl, hte⟩).1).2.1

end IGBlueprint.Lib.RingStrands
