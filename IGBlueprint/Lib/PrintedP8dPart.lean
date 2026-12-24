import IGBlueprint.Lib.N28_4FinProp
import IGBlueprint.Lib.N30_1FinRuleRun
import IGBlueprint.Lib.N30_1FinRuleTurn

/-!
# The pair rule on short pieces of two paths

`match_along`: from one common germ and one later common point of a piece of `x` the two paths run
together, provided that no common incoming arc splits, the second path leaves the piece of the first
one in a later window, and it has no short loop.

`pairRule_clocks`: the pair rule of 30.1 for two pieces read by clocks.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.PrintedIV.P8d

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
  IGBlueprint.Lib.N30_1Fin

variable {x y x' y' : ℝ → ℂ} {p q a b c d τ1 s t s' t' : ℝ}

/-- Two matchings which agree at the joint make one matching. -/
theorem fol_glue {x y : ℝ → ℂ} {σ ρ : ℝ → ℝ} {s m u : ℝ} (h : Fol x y s m σ)
    (h' : Fol x y m u ρ) (hsm : s ≤ m) (hmu : m ≤ u) (e : σ m = ρ m) :
    Fol x y s u fun r => if r ≤ m then σ r else ρ r := by
  have e1 : EqOn (fun r => if r ≤ m then σ r else ρ r) σ (Icc s m) := fun r hr => if_pos hr.2
  have e2 : EqOn (fun r => if r ≤ m then σ r else ρ r) ρ (Icc m u) := fun r hr => by
    rcases hr.1.eq_or_lt with h | h
    · exact (if_pos h.ge).trans (h ▸ e)
    · exact if_neg (not_le.2 h)
  have hu : Icc s m ∪ Icc m u = Icc s u := Icc_union_Icc_eq_Icc hsm hmu
  refine ⟨?_, ?_, fun r hr => ?_⟩
  · rw [← hu]
    exact (h.cont.congr e1).union_of_isClosed (h'.cont.congr e2) isClosed_Icc isClosed_Icc
  · rw [← hu]
    exact (h.mono.congr e1.symm).union (h'.mono.congr e2.symm)
      (isGreatest_Icc hsm) (isLeast_Icc hmu)
  · rcases le_or_gt r m with h1 | h1
    · rw [if_pos h1]; exact h.pos r ⟨hr.1, h1⟩
    · rw [if_neg (not_le.2 h1)]; exact h'.pos r ⟨h1.le, hr.2⟩

/-- **Matching along a piece.** -/
theorem match_along (hx : Continuous x) (hy : Continuous y) (hly : ∀ r, LocArc y r)
    (hab : a ≤ b) (hbτ : b ≤ τ1)
    (leave : ¬ y '' Icc b τ1 ⊆ x '' Icc p q)
    (noloop : ∀ u ∈ Icc a τ1, ∀ v ∈ Icc a τ1, u < v → y u = y v →
      ¬ y '' Icc u v ⊆ x '' Icc p q ∪ y '' Icc a b)
    (keep : ∀ s ∈ Icc p q, ∀ t ∈ Icc a τ1, x s = y t → Co (neg x) (neg y) (-s) (-t) → Co x y s t)
    {s1 s2 t1 t2 : ℝ} (hs1 : s1 ∈ Icc p q) (hs2 : s2 ∈ Icc p q) (h12 : s1 < s2)
    (ht1 : t1 ∈ Icc a b) (ht2 : t2 ∈ Icc a b) (hg : Germ x y s1 t1) (h2 : x s2 = y t2) :
    ∀ s ∈ Ioo s1 s2, ∃ t ∈ Icc t1 t2, Germ x y s t := by
  set E := {u | u ∈ Icc s1 s2 ∧ ∃ σ : ℝ → ℝ, σ s1 = t1 ∧ Fol x y s1 u σ ∧ σ u ≤ τ1} with hE
  have h1E : s1 ∈ E := by
    refine ⟨⟨le_rfl, h12.le⟩, fun _ => t1, rfl, ⟨continuousOn_const, fun u hu v hv h => ?_,
      fun r hr => ?_⟩, ht1.2.trans hbτ⟩
    · exact absurd h (by linarith [hu.1, hv.2])
    · rw [le_antisymm hr.2 hr.1]
      exact hg.pos
  have hEb : BddAbove E := ⟨s2, fun u hu => hu.1.2⟩
  set m := sSup E with hm
  have h1m : s1 ≤ m := le_csSup hEb h1E
  have hm2 : m ≤ s2 := csSup_le ⟨s1, h1E⟩ fun u hu => hu.1.2
  have hmI : ∀ r ∈ Icc s1 s2, r ∈ Icc p q := fun r hr => ⟨hs1.1.trans hr.1, hr.2.trans hs2.2⟩
  -- the supremum is attained
  have hmE : m ∈ E := by
    rcases h1m.eq_or_lt with h | h
    · rw [← h]; exact h1E
    have hex : ∀ r, ∃ σ : ℝ → ℝ, r ∈ Ico s1 m →
        σ s1 = t1 ∧ Fol x y s1 r σ ∧ σ r ≤ τ1 := fun r => by
      by_cases hr : r ∈ Ico s1 m
      · obtain ⟨u, ⟨hu, σ, h0, hσ, hτ⟩, hru⟩ := exists_lt_of_lt_csSup ⟨s1, h1E⟩ hr.2
        refine ⟨σ, fun _ => ⟨h0, hσ.mono' le_rfl hru.le, le_trans ?_ hτ⟩⟩
        exact (hσ.maps ⟨hr.1, hru.le⟩).2
      · exact ⟨0, fun h => absurd h hr⟩
    choose F hF using hex
    set σ : ℝ → ℝ := fun r => F r r with hσdef
    have agree : ∀ r ∈ Ico s1 m, EqOn σ (F r) (Icc s1 r) := by
      intro r hr v hv
      have hv' : v ∈ Ico s1 m := ⟨hv.1, hv.2.trans_lt hr.2⟩
      obtain ⟨a0, a1, -⟩ := hF r hr
      obtain ⟨b0, b1, -⟩ := hF v hv'
      exact Fol.eqOn hly b1 (a1.mono' le_rfl hv.2) (b0.trans a0.symm) hv.1 ⟨hv.1, le_rfl⟩
    have smono : StrictMonoOn σ (Ico s1 m) := by
      intro u hu v hv huv
      rw [agree v hv ⟨hu.1, huv.le⟩]
      change F v u < F v v
      exact (hF v hv).2.1.mono ⟨hu.1, huv.le⟩ ⟨hv.1, le_rfl⟩ huv
    have sle : ∀ r ∈ Ico s1 m, σ r ≤ τ1 := fun r hr => (hF r hr).2.2
    have s0 : σ s1 = t1 := (hF s1 ⟨le_rfl, h⟩).1
    have hne : (Ioo s1 m).Nonempty := nonempty_Ioo.2 h
    have hbdd : BddAbove (σ '' Ioo s1 m) := ⟨τ1, by
      rintro _ ⟨r, hr, rfl⟩
      exact sle r (Ioo_subset_Ico_self hr)⟩
    set T := sSup (σ '' Ioo s1 m) with hT
    have hlim : Tendsto σ (𝓝[<] m) (𝓝 T) :=
      (smono.monotoneOn.mono Ioo_subset_Ico_self).tendsto_nhdsWithin_Ioo_left hne hbdd
    have hTτ : T ≤ τ1 := csSup_le (hne.image _) (by
      rintro _ ⟨r, hr, rfl⟩
      exact sle r (Ioo_subset_Ico_self hr))
    have ltT : ∀ r ∈ Ico s1 m, σ r < T := by
      intro r hr
      obtain ⟨v, hrv, hvm⟩ := exists_between hr.2
      have hv : v ∈ Ioo s1 m := ⟨hr.1.trans_lt hrv, hvm⟩
      exact (smono hr (Ioo_subset_Ico_self hv) hrv).trans_le (le_csSup hbdd (mem_image_of_mem _ hv))
    set ρ : ℝ → ℝ := fun r => if r < m then σ r else T with hρ
    have ρlt : ∀ r < m, ρ r = σ r := fun r hr => ite_eq_left hr
    have ρm : ρ m = T := ite_eq_right (lt_irrefl m)
    have ρ0 : ρ s1 = t1 := (ρlt s1 h).trans s0
    have ρmono : StrictMonoOn ρ (Icc s1 m) := by
      intro u hu v hv huv
      have hum : u < m := huv.trans_le hv.2
      rcases hv.2.eq_or_lt with hvm | hvm
      · rw [hvm, ρlt u hum, ρm]; exact ltT u ⟨hu.1, hum⟩
      · rw [ρlt u hum, ρlt v hvm]; exact smono ⟨hu.1, hum⟩ ⟨hv.1, hvm⟩ huv
    have ρpos : ∀ r ∈ Ico s1 m, y (ρ r) = x r := fun r hr => by
      rw [ρlt r hr.2]
      exact (hF r hr).2.1.pos r ⟨hr.1, le_rfl⟩
    have hTm : y T = x m := by
      have h1 : Tendsto (fun r => y (σ r)) (𝓝[<] m) (𝓝 (y T)) := (hy.tendsto T).comp hlim
      have h2' : Tendsto (fun r => y (σ r)) (𝓝[<] m) (𝓝 (x m)) := by
        refine ((hx.tendsto m).mono_left nhdsWithin_le_nhds).congr' ?_
        filter_upwards [Ioo_mem_nhdsLT h] with r hr
        have := ρpos r (Ioo_subset_Ico_self hr)
        rw [ρlt r hr.2] at this
        exact this.symm
      exact tendsto_nhds_unique h1 h2'
    have ρc : ContinuousOn ρ (Icc s1 m) := by
      intro r hr
      rcases hr.2.eq_or_lt with hrm | hrm
      · rw [hrm]
        have h1 : ContinuousWithinAt ρ (Iio m) m := by
          unfold ContinuousWithinAt
          rw [ρm]
          exact hlim.congr' (eventually_nhdsWithin_of_forall fun v hv => (ρlt v hv).symm)
        refine (continuousWithinAt_Iio_iff_Iic.1 h1).mono fun v hv => hv.2
      · obtain ⟨v, hrv, hvm⟩ := exists_between hrm
        have hv : v ∈ Ico s1 m := ⟨hr.1.trans hrv.le, hvm⟩
        have hc : ContinuousOn ρ (Icc s1 v) := by
          refine (hF v hv).2.1.cont.congr fun w hw => ?_
          rw [ρlt w (hw.2.trans_lt hvm)]
          exact agree v hv hw
        refine (hc r ⟨hr.1, hrv.le⟩).mono_of_mem_nhdsWithin ?_
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hrv)]
          with w hw hw'
        exact ⟨hw.1, le_of_lt hw'⟩
    refine ⟨⟨h1m, hm2⟩, ρ, ρ0, ⟨ρc, ρmono, fun r hr => ?_⟩, ρm.le.trans hTτ⟩
    rcases hr.2.eq_or_lt with hrm | hrm
    · rw [hrm, ρm]; exact hTm
    · exact ρpos r ⟨hr.1, hrm⟩
  obtain ⟨-, σ, σ0, hσ, hσm⟩ := hmE
  have img : ∀ u, s1 ≤ u → ∀ ρ : ℝ → ℝ, ρ s1 = t1 → Fol x y s1 u ρ → u ≤ s2 →
      ∀ w ∈ Icc t1 (ρ u), y w ∈ x '' Icc p q := by
    intro u hu ρ ρ0 hρ hu2 w hw
    obtain ⟨r, hr, rfl⟩ := intermediate_value_Icc hu hρ.cont (show w ∈ Icc (ρ s1) (ρ u) from
      ρ0.symm ▸ hw)
    exact ⟨r, hmI r ⟨hr.1, hr.2.trans hu2⟩, (hρ.pos r hr).symm⟩
  have stay : σ m < τ1 := by
    refine hσm.lt_of_ne fun h => leave ?_
    rintro _ ⟨w, hw, rfl⟩
    exact img m h1m σ σ0 hσ hm2 w ⟨ht1.2.trans hw.1, hw.2.trans h.ge⟩
  have top : m = s2 := by
    refine hm2.eq_of_not_lt fun hlt => ?_
    have t1m : t1 ≤ σ m := σ0 ▸ (hσ.maps ⟨le_rfl, h1m⟩).2
    have hrev : Co (neg x) (neg y) (-m) (-(σ m)) := by
      rcases h1m.eq_or_lt with h | h
      · have := hg.co_neg
        rw [← h, σ0]
        exact this
      · exact ⟨-s1, by linarith, _, by simp, fol_neg hσ⟩
    have hco := keep m (hmI m ⟨h1m, hm2⟩) (σ m) ⟨ht1.1.trans t1m, hσm⟩ (hσ.pos m ⟨h1m, le_rfl⟩).symm
      hrev
    obtain ⟨v, hv, ρ, ρ0, hρ⟩ := hco
    have hρt : Tendsto ρ (𝓝[>] m) (𝓝 (ρ m)) := by
      have h1 : ContinuousWithinAt ρ (Icc m v) m := hρ.cont m ⟨le_rfl, hv.le⟩
      exact h1.mono_left (nhdsWithin_le_of_mem (Icc_mem_nhdsGT hv))
    rw [ρ0] at hρt
    obtain ⟨u, hu1, hu2⟩ := ((hρt.eventually (Iio_mem_nhds stay)).and
      (Ioo_mem_nhdsGT (lt_min hv hlt))).exists
    have huv : u ≤ v := hu2.2.le.trans (min_le_left _ _)
    have hus : u ≤ s2 := hu2.2.le.trans (min_le_right _ _)
    have glue := fol_glue hσ (hρ.mono' le_rfl huv) h1m hu2.1.le ρ0.symm
    have hE' : u ∈ E := by
      refine ⟨⟨h1m.trans hu2.1.le, hus⟩, _, ?_, glue, ?_⟩
      · exact (if_pos h1m).trans σ0
      · exact (if_neg (not_le.2 hu2.1)).trans_le (le_of_lt hu1)
    exact (le_csSup hEb hE').not_gt hu2.1
  rw [top] at hσ hσm
  -- the end point
  have t1s : t1 ≤ σ s2 := σ0 ▸ (hσ.maps ⟨le_rfl, h12.le⟩).2
  have yσ : y (σ s2) = y t2 := (hσ.pos s2 ⟨h12.le, le_rfl⟩).trans h2
  have hend : σ s2 = t2 := by
    by_contra hne
    have mu : min t2 (σ s2) ∈ Icc a τ1 :=
      ⟨le_min ht2.1 (ht1.1.trans t1s), (min_le_left _ _).trans (ht2.2.trans hbτ)⟩
    have mv : max t2 (σ s2) ∈ Icc a τ1 :=
      ⟨ht2.1.trans (le_max_left _ _), max_le (ht2.2.trans hbτ) hσm⟩
    have hyy : y (min t2 (σ s2)) = y (max t2 (σ s2)) := by
      rcases le_total t2 (σ s2) with h | h
      · rw [min_eq_left h, max_eq_right h, yσ]
      · rw [min_eq_right h, max_eq_left h, yσ]
    refine noloop _ mu _ mv (min_lt_max.2 (Ne.symm hne)) hyy ?_
    rintro _ ⟨w, hw, rfl⟩
    by_cases hwb : w ≤ b
    · exact Or.inr ⟨w, ⟨mu.1.trans hw.1, hwb⟩, rfl⟩
    · have hbw : b < w := not_le.1 hwb
      refine Or.inl (img s2 h12.le σ σ0 hσ le_rfl w ⟨ht1.2.trans hbw.le, ?_⟩)
      refine (le_max_iff.1 hw.2).resolve_left fun h => ?_
      exact (h.trans ht2.2).not_gt hbw
  intro s hs
  refine ⟨σ s, ⟨?_, ?_⟩, min (s - s1) (s2 - s), lt_min (by linarith [hs.1]) (by linarith [hs.2]), σ,
    rfl, hσ.mono' ?_ ?_⟩
  · exact σ0 ▸ (hσ.maps (Ioo_subset_Icc_self hs)).1
  · exact hend ▸ (hσ.maps (Ioo_subset_Icc_self hs)).2
  · linarith [min_le_left (s - s1) (s2 - s)]
  · linarith [min_le_right (s - s1) (s2 - s)]

/-- A germ read through two increasing changes of time. -/
theorem germ_comp {α β : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hαc : ContinuousOn α (Icc (s' - δ) (s' + δ))) (hαm : StrictMonoOn α (Icc (s' - δ) (s' + δ)))
    (hα0 : α s' = s) (hx : ∀ r ∈ Icc (s' - δ) (s' + δ), x' r = x (α r))
    (hβc : ContinuousOn β (Icc (t - δ) (t + δ))) (hβm : StrictMonoOn β (Icc (t - δ) (t + δ)))
    (hβ0 : β t = t') (hy : ∀ v ∈ Icc (t - δ) (t + δ), y' (β v) = y v)
    (h : Germ x y s t) : Germ x' y' s' t' := by
  obtain ⟨ε, hε, σ, σ0, hσ⟩ := h
  have hs' : s' ∈ Icc (s' - δ) (s' + δ) := ⟨by linarith, by linarith⟩
  have hαt : ContinuousAt α s' := hαc.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
  have hσt : ContinuousAt σ s :=
    hσ.cont.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
  have h1 : ∀ᶠ r in 𝓝 s', α r ∈ Ioo (s - ε) (s + ε) :=
    hαt.preimage_mem_nhds (hα0 ▸ Ioo_mem_nhds (by linarith) (by linarith))
  have h2 : ∀ᶠ r in 𝓝 s', σ (α r) ∈ Ioo (t - δ) (t + δ) := by
    have : ContinuousAt (fun r => σ (α r)) s' := (hα0 ▸ hσt : ContinuousAt σ (α s')).comp hαt
    refine this.preimage_mem_nhds ?_
    rw [hα0, σ0]
    exact Ioo_mem_nhds (by linarith) (by linarith)
  obtain ⟨η, hη, h3⟩ := Metric.eventually_nhds_iff.1 (h1.and h2)
  set ε' := min δ (η / 2) with hε'
  have hε'0 : 0 < ε' := lt_min hδ (by linarith)
  have hsub : Icc (s' - ε') (s' + ε') ⊆ Icc (s' - δ) (s' + δ) :=
    Icc_subset_Icc (by linarith [min_le_left δ (η / 2)]) (by linarith [min_le_left δ (η / 2)])
  have hmem : ∀ r ∈ Icc (s' - ε') (s' + ε'),
      α r ∈ Ioo (s - ε) (s + ε) ∧ σ (α r) ∈ Ioo (t - δ) (t + δ) := by
    intro r hr
    refine h3 ?_
    have := min_le_right δ (η / 2)
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hr.1, hr.2]
  have m1 : MapsTo α (Icc (s' - ε') (s' + ε')) (Icc (s - ε) (s + ε)) := fun r hr =>
    Ioo_subset_Icc_self (hmem r hr).1
  have m2 : MapsTo (fun r => σ (α r)) (Icc (s' - ε') (s' + ε')) (Icc (t - δ) (t + δ)) :=
    fun r hr => Ioo_subset_Icc_self (hmem r hr).2
  refine ⟨ε', hε'0, fun r => β (σ (α r)), by simp only [hα0, σ0, hβ0], ?_, ?_, ?_⟩
  · exact hβc.comp (hσ.cont.comp (hαc.mono hsub) m1) m2
  · intro u hu v hv huv
    exact hβm (m2 hu) (m2 hv) (hσ.mono (m1 hu) (m1 hv) (hαm (hsub hu) (hsub hv) huv))
  · intro r hr
    rw [hy _ (m2 hr), hx r (hsub hr)]
    exact hσ.pos _ (m1 hr)

/-- A right germ read through two increasing changes of time. -/
theorem co_comp {α β : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hαc : ContinuousOn α (Icc s' (s' + δ))) (hαm : StrictMonoOn α (Icc s' (s' + δ)))
    (hα0 : α s' = s) (hx : ∀ r ∈ Icc s' (s' + δ), x' r = x (α r))
    (hβc : ContinuousOn β (Icc t (t + δ))) (hβm : StrictMonoOn β (Icc t (t + δ)))
    (hβ0 : β t = t') (hy : ∀ v ∈ Icc t (t + δ), y' (β v) = y v)
    (h : Co x y s t) : Co x' y' s' t' := by
  obtain ⟨u, hu, σ, σ0, hσ⟩ := h
  have hs' : s' ∈ Icc s' (s' + δ) := ⟨le_rfl, by linarith⟩
  have h1 : ∀ᶠ r in 𝓝[Icc s' (s' + δ)] s', α r ∈ Iio u :=
    (hαc s' hs').eventually (hα0 ▸ Iio_mem_nhds hu)
  have hmaps : ∀ᶠ r in 𝓝[Icc s' (s' + δ)] s', α r ∈ Icc s u := by
    filter_upwards [h1, self_mem_nhdsWithin] with r hr hr'
    exact ⟨hα0 ▸ hαm.monotoneOn hs' hr' hr'.1, le_of_lt hr⟩
  have hσt : ContinuousWithinAt (fun r => σ (α r)) (Icc s' (s' + δ)) s' := by
    have h2 : Tendsto α (𝓝[Icc s' (s' + δ)] s') (𝓝[Icc s u] s) :=
      tendsto_nhdsWithin_iff.2 ⟨hα0 ▸ hαc s' hs', hmaps⟩
    have := (hσ.cont s ⟨le_rfl, hu.le⟩).tendsto.comp h2
    simpa only [ContinuousWithinAt, hα0, Function.comp_def] using this
  have h2 : ∀ᶠ r in 𝓝[Icc s' (s' + δ)] s', σ (α r) < t + δ :=
    hσt (Iio_mem_nhds (show σ (α s') < t + δ by rw [hα0, σ0]; linarith))
  obtain ⟨η, hη, h3⟩ := Metric.mem_nhdsWithin_iff.1 (hmaps.and h2)
  set e := min δ (η / 2) with he
  have he0 : 0 < e := lt_min hδ (by linarith)
  have hsub : Icc s' (s' + e) ⊆ Icc s' (s' + δ) :=
    Icc_subset_Icc le_rfl (by linarith [min_le_left δ (η / 2)])
  have hmem : ∀ r ∈ Icc s' (s' + e), α r ∈ Icc s u ∧ σ (α r) < t + δ := by
    intro r hr
    refine h3 ⟨?_, hsub hr⟩
    have := min_le_right δ (η / 2)
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hr.1, hr.2]
  have m1 : MapsTo α (Icc s' (s' + e)) (Icc s u) := fun r hr => (hmem r hr).1
  have m2 : MapsTo (fun r => σ (α r)) (Icc s' (s' + e)) (Icc t (t + δ)) := fun r hr =>
    ⟨σ0 ▸ (hσ.maps (m1 hr)).1, (hmem r hr).2.le⟩
  refine ⟨s' + e, by linarith, fun r => β (σ (α r)), by simp only [hα0, σ0, hβ0], ?_, ?_, ?_⟩
  · exact hβc.comp (hσ.cont.comp (hαc.mono hsub) m1) m2
  · intro v hv w hw hvw
    exact hβm (m2 hv) (m2 hw) (hσ.mono (m1 hv) (m1 hw) (hαm (hsub hv) (hsub hw) hvw))
  · intro r hr
    rw [hy _ (m2 hr), hx r (hsub hr)]
    exact hσ.pos _ (m1 hr)

/-- A change of time: increasing, continuous, onto `(p, q)`. -/
structure Clock (φ : ℝ → ℝ) (p q : ℝ) : Prop where
  cont : Continuous φ
  mono : StrictMono φ
  range : Set.range φ = Ioo p q

namespace Clock

variable {φ : ℝ → ℝ}

theorem mem (h : Clock φ p q) (r : ℝ) : φ r ∈ Ioo p q := h.range ▸ mem_range_self r

theorem inv (h : Clock φ p q) : ∃ ψ : ℝ → ℝ, (∀ r, ψ (φ r) = r) ∧ (∀ u ∈ Ioo p q, φ (ψ u) = u) ∧
    ContinuousOn ψ (Ioo p q) ∧ StrictMonoOn ψ (Ioo p q) := by
  set ψ := Function.invFun φ with hψ
  have l : ∀ r, ψ (φ r) = r := Function.leftInverse_invFun h.mono.injective
  have rr : ∀ u ∈ Ioo p q, φ (ψ u) = u := fun u hu =>
    Function.invFun_eq (show u ∈ Set.range φ from h.range ▸ hu)
  have mono : StrictMonoOn ψ (Ioo p q) := by
    intro u hu v hv huv
    refine h.mono.lt_iff_lt.1 ?_
    rwa [rr u hu, rr v hv]
  refine ⟨ψ, l, rr, fun u hu => ContinuousAt.continuousWithinAt ?_, mono⟩
  have : ψ '' Ioo p q = univ := eq_univ_of_forall fun r => ⟨φ r, h.mem r, l r⟩
  exact mono.continuousAt_of_image_mem_nhds (isOpen_Ioo.mem_nhds hu) (this ▸ univ_mem)

theorem locArc (h : Clock φ p q) (hx : LocArc x (φ s)) : LocArc (x ∘ φ) s := by
  obtain ⟨d, hd, hc, hi⟩ := hx
  have h1 : ∀ᶠ r in 𝓝 s, φ r ∈ Ioo (φ s - d) (φ s + d) :=
    h.cont.continuousAt.preimage_mem_nhds (Ioo_mem_nhds (by linarith) (by linarith))
  obtain ⟨η, hη, h2⟩ := Metric.eventually_nhds_iff.1 h1
  have hm : MapsTo φ (Icc (s - η / 2) (s + η / 2)) (Icc (φ s - d) (φ s + d)) := fun r hr => by
    refine Ioo_subset_Icc_self (h2 ?_)
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hr.1, hr.2]
  exact ⟨η / 2, by linarith, hc.comp h.cont.continuousOn hm,
    fun u hu v hv e => h.mono.injective (hi (hm hu) (hm hv) e)⟩

theorem germ (hφ : Clock φ p q) {ψ : ℝ → ℝ} (hψ : Clock ψ c d) :
    Germ (x ∘ φ) (y ∘ ψ) s t ↔ Germ x y (φ s) (ψ t) := by
  constructor
  · intro h
    obtain ⟨φ', l, r, hc, hm⟩ := hφ.inv
    have hs := hφ.mem s
    obtain ⟨η, hη, hsub⟩ := Metric.isOpen_iff.1 isOpen_Ioo (φ s) hs
    set δ := min (η / 2) 1 with hδ
    have hI : Icc (φ s - δ) (φ s + δ) ⊆ Ioo p q := fun u hu => hsub (by
      have := min_le_left (η / 2) 1
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hu.1, hu.2])
    refine germ_comp (α := φ') (β := ψ) (δ := δ) (lt_min (by linarith) one_pos) (hc.mono hI)
      (hm.mono hI) (l s) (fun u hu => ?_) hψ.cont.continuousOn (hψ.mono.strictMonoOn _) rfl
      (fun _ _ => rfl) h
    simp only [Function.comp_apply, r u (hI hu)]
  · intro h
    obtain ⟨ψ', l, r, hc, hm⟩ := hψ.inv
    have ht := hψ.mem t
    obtain ⟨η, hη, hsub⟩ := Metric.isOpen_iff.1 isOpen_Ioo (ψ t) ht
    set δ := min (η / 2) 1 with hδ
    have hI : Icc (ψ t - δ) (ψ t + δ) ⊆ Ioo c d := fun u hu => hsub (by
      have := min_le_left (η / 2) 1
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hu.1, hu.2])
    refine germ_comp (α := φ) (β := ψ') (δ := δ) (lt_min (by linarith) one_pos)
      hφ.cont.continuousOn (hφ.mono.strictMonoOn _) rfl (fun _ _ => rfl) (hc.mono hI) (hm.mono hI)
      (l t) (fun v hv => ?_) h
    simp only [Function.comp_apply, r v (hI hv)]

/-- The opposite direction. -/
theorem co_neg (hφ : Clock φ p q) {ψ : ℝ → ℝ} (hψ : Clock ψ c d)
    (h : Co (x ∘ φ) (neg (y ∘ ψ)) s (-t)) : Co x (neg y) (φ s) (-(ψ t)) := by
  obtain ⟨φ', l, r, hc, hm⟩ := hφ.inv
  obtain ⟨η, hη, hsub⟩ := Metric.isOpen_iff.1 isOpen_Ioo (φ s) (hφ.mem s)
  set δ := min (η / 2) 1 with hδ
  have hδ0 : 0 < δ := lt_min (by linarith) one_pos
  have hI : Icc (φ s) (φ s + δ) ⊆ Ioo p q := fun u hu => hsub (by
    have := min_le_left (η / 2) 1
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hu.1, hu.2])
  refine co_comp (α := φ') (β := fun v => -(ψ (-v))) (δ := δ) hδ0 (hc.mono hI) (hm.mono hI) (l s)
    (fun u hu => ?_) (hψ.cont.comp continuous_neg).neg.continuousOn
    (fun u _ v _ huv => neg_lt_neg (hψ.mono (neg_lt_neg huv))) (by simp only [neg_neg])
    (fun v _ => by simp only [neg, neg_neg, Function.comp_apply]) h
  simp only [Function.comp_apply, r u (hI hu)]

theorem xp (hφ : Clock φ p q) {ψ : ℝ → ℝ} (hψ : Clock ψ c d)
    (h : XP (y ∘ ψ) (x ∘ φ) t s) : XP y x (ψ t) (φ s) := by
  obtain ⟨h0, e, F, ⟨hL, hz, N, hN, hmono, hreal⟩, hl, hr⟩ := h
  refine ⟨h0, e, F, ⟨hL, hz, ψ '' N, ?_, ?_, ?_⟩, ?_, ?_⟩
  · have hemb : IsOpenEmbedding ψ :=
      ⟨hψ.mono.isEmbedding_of_ordConnected (hψ.range ▸ ordConnected_Ioo), hψ.range ▸ isOpen_Ioo⟩
    exact hemb.isOpenMap.image_mem_nhds hN
  · rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ huv
    exact hmono hu hv (hψ.mono.lt_iff_lt.1 huv)
  · rintro _ ⟨u, hu, rfl⟩
    exact hreal u hu
  · have : Tendsto φ (𝓝[<] s) (𝓝[<] (φ s)) :=
      hφ.cont.continuousWithinAt.tendsto_nhdsWithin fun u hu => hφ.mono hu
    exact this.frequently hl
  · have : Tendsto φ (𝓝[>] s) (𝓝[>] (φ s)) :=
      hφ.cont.continuousWithinAt.tendsto_nhdsWithin fun u hu => hφ.mono hu
    exact this.frequently hr

end Clock

/-- **The pair rule on two short pieces**, read by clocks. -/
theorem pairRule_clocks {φ ψ : ℝ → ℝ} (hφ : Clock φ p q) (hψ : Clock ψ c d)
    (hx : Continuous x) (hy : Continuous y) (hlx : ∀ r, LocArc x r) (hly : ∀ r, LocArc y r)
    (hcd : c ≤ d) (hdτ : d ≤ τ1)
    (leave : ¬ y '' Icc d τ1 ⊆ x '' Icc p q)
    (noloop : ∀ u ∈ Icc c τ1, ∀ v ∈ Icc c τ1, u < v → y u = y v →
      ¬ y '' Icc u v ⊆ x '' Icc p q ∪ y '' Icc c d)
    (keep : ∀ s ∈ Icc p q, ∀ t ∈ Icc c τ1, x s = y t → Co (neg x) (neg y) (-s) (-t) → Co x y s t)
    (norev : ∀ s ∈ Icc p q, ∀ t ∈ Icc c d, x s = y t → ¬ Co x (neg y) s (-t))
    (sub : ({z : ℝ × ℝ | XP y x z.1 z.2} ∩ Icc c d ×ˢ Icc p q).Subsingleton) :
    PairRule (x ∘ φ) (y ∘ ψ) := by
  have lx : ∀ r, LocArc (x ∘ φ) r := fun r => hφ.locArc (hlx _)
  have ly : ∀ r, LocArc (y ∘ ψ) r := fun r => hψ.locArc (hly _)
  have mp : ∀ r, φ r ∈ Icc p q := fun r => Ioo_subset_Icc_self (hφ.mem r)
  have mc : ∀ r, ψ r ∈ Icc c d := fun r => Ioo_subset_Icc_self (hψ.mem r)
  refine ⟨fun J hJ => ?_, fun a0 b0 c0 d0 hab hcd0 hsub hinj => ?_, ?_⟩
  · refine ordConnected_of_Ioo fun s1 h1 s2 h2 h12 s hs => ?_
    obtain ⟨t1, ht1, g1⟩ := h1
    obtain ⟨t2, ht2, g2⟩ := h2
    obtain ⟨u, hu, g⟩ := match_along hx hy hly hcd hdτ leave noloop keep (mp s1) (mp s2)
      (hφ.mono h12) (mc t1) (mc t2) ((hφ.germ hψ).1 g1) g2.pos.symm (φ s)
      ⟨hφ.mono hs.1, hφ.mono hs.2⟩
    have hur : u ∈ Set.range ψ := by
      rw [hψ.range]
      exact ⟨(hψ.mem t1).1.trans_le hu.1, hu.2.trans_lt (hψ.mem t2).2⟩
    obtain ⟨t, rfl⟩ := hur
    exact ⟨t, hJ.out ht1 ht2 ⟨hψ.mono.le_iff_le.1 hu.1, hψ.mono.le_iff_le.1 hu.2⟩,
      (hφ.germ hψ).2 g⟩
  · obtain ⟨s, hs, t, ht, h | h⟩ := goalRun (x ∘ φ) (y ∘ ψ) (hx.comp hφ.cont) (hy.comp hψ.cont) lx
      a0 b0 c0 d0 hab hcd0 hsub hinj
    · exact ⟨s, Ioo_subset_Icc_self hs, t, ht, h⟩
    · have he : x (φ s) = y (ψ t) := by
        have := h.pos
        simp only [neg, neg_neg, Function.comp_apply] at this
        exact this.symm
      exact absurd (hφ.co_neg hψ h.co) (norev _ (mp s) _ (mc t) he)
  · refine goalTurn (x ∘ φ) (y ∘ ψ) ly fun z hz w hw => ?_
    have h := @sub (ψ z.1, φ z.2) ⟨hφ.xp hψ hz, mc _, mp _⟩ (ψ w.1, φ w.2) ⟨hφ.xp hψ hw, mc _, mp _⟩
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    exact Prod.ext (hψ.mono.injective h1) (hφ.mono.injective h2)

end IGBlueprint.PrintedIV.P8d
