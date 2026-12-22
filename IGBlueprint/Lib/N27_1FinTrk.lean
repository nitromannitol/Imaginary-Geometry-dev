import IGBlueprint.Lib.N27_1FinCapC
import IGBlueprint.Lib.N7_1Curve
import IGBlueprint.Lib.N4_1Meas
import IGBlueprint.Lib.N24_5I

/-!
# Node 27.1: paths read in a growing family of caps

`match_curves`: two injective parametrizations of one curve differ by an increasing change of time.
`first_exit`: a path in the half-plane leaves a cap through its boundary arc. `glue_track`: paths
which agree in all caps up to a change of time are one path up to its limit.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N27_1Fin

open IGBlueprint

open IGBlueprint.Lib.CurveBorel in
attribute [local instance] CurveBorel.sphMetric in
theorem match_curves {p q : RawCurve} (hq : Function.Injective q)
    (hp : ∀ u w : unitInterval, u < w → ∃ v ∈ Icc u w, p v ≠ p u)
    (h : Curve.ofRaw p = Curve.ofRaw q) :
    ∃ φ : unitInterval → unitInterval, Continuous φ ∧ StrictMono φ ∧ φ 0 = 0 ∧ φ 1 = 1 ∧
      ∀ u, q (φ u) = p u := by
  have hr : range p = range q := by rw [← N4_1.trace_ofRaw, ← N4_1.trace_ofRaw, h]
  have h0 : p 0 = q 0 := by rw [← N4_3Rep.start_ofRaw, ← N4_3Rep.start_ofRaw, h]
  have h1 : p 1 = q 1 := by rw [← N4_3Rep.finish_ofRaw, ← N4_3Rep.finish_ofRaw, h]
  have hex : ∀ u, ∃ v, q v = p u := fun u => by
    have : p u ∈ range q := hr ▸ mem_range_self u
    exact this
  choose φ hφ using hex
  have hqe : Topology.IsClosedEmbedding q := q.continuous.isClosedEmbedding hq
  have hφc : Continuous φ := by
    rw [hqe.isEmbedding.continuous_iff]
    have e : q ∘ φ = p := funext hφ
    rw [e]
    exact p.continuous
  have hφ0 : φ 0 = 0 := hq (by rw [hφ, h0])
  have hφ1 : φ 1 = 1 := hq (by rw [hφ, h1])
  have hm : matchCost p q = 0 := N24_5.matchCost_zero_of_eq h
  have hexk : ∀ k : ℕ, ∃ e : unitInterval ≃o unitInterval, mc p q e < 1 / ((k : ℝ) + 1) := fun k =>
    exists_mc_lt (by rw [hm]; positivity)
  choose e he using hexk
  have hlim : ∀ u, Tendsto (fun k => e k u) atTop (𝓝 (φ u)) := fun u => by
    rw [hqe.isEmbedding.tendsto_nhds_iff, hφ u, tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) (fun k => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    show dist (q (e k u)) (p u) ≤ _
    rw [dist_comm]
    exact (dist_le_sdist _ _).trans ((le_mc p q (e k) u).trans (he k).le)
  have hmono : Monotone φ := fun u w huw =>
    le_of_tendsto_of_tendsto' (hlim u) (hlim w) fun k => (e k).monotone huw
  refine ⟨φ, hφc, fun u w huw => lt_of_le_of_ne (hmono huw.le) fun heq => ?_, hφ0, hφ1, hφ⟩
  obtain ⟨v, hv, hne⟩ := hp u w huw
  have h2 : φ v = φ u := le_antisymm (heq ▸ hmono hv.2) (hmono hv.1)
  exact hne (by rw [← hφ v, ← hφ u, h2])

/-- A path leaves a relatively open set through the rest of its closure. -/
theorem leave {Y : Type} [TopologicalSpace Y] {p : ℝ → Y} {b : ℝ} (hb : 0 < b)
    (hc : ContinuousOn p (Icc 0 b)) {O E W : Set Y} (hOE : IsClosed (O ∪ E)) (hW : IsOpen W)
    (hWO : ∀ t ∈ Icc 0 b, p t ∈ W → p t ∈ O) (hOW : O ⊆ W) (h0 : p 0 ∈ O) (hb' : p b ∉ O ∪ E) :
    ∃ F ∈ Ioo 0 b, p F ∈ E ∧ ∀ t ∈ Ico 0 F, p t ∈ O := by
  set A := Icc 0 b ∩ p ⁻¹' Wᶜ with hA
  have hAc : IsCompact A := isCompact_Icc.of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed isClosed_Icc hW.isClosed_compl) inter_subset_left
  have hAn : A.Nonempty := ⟨b, ⟨hb.le, le_rfl⟩, fun h => hb' (Or.inl (hWO b ⟨hb.le, le_rfl⟩ h))⟩
  obtain ⟨F, hF, hmin⟩ := hAc.exists_isLeast hAn
  have hF0 : 0 < F := lt_of_le_of_ne hF.1.1 fun h1 => by
    have h2 : p F ∉ W := hF.2
    rw [← h1] at h2; exact h2 (hOW h0)
  have hbef : ∀ t ∈ Ico 0 F, p t ∈ O := fun t ht => by
    have h1 : t ∈ Icc 0 b := ⟨ht.1, ht.2.le.trans hF.1.2⟩
    refine hWO t h1 ?_
    by_contra h2
    exact absurd (hmin ⟨h1, h2⟩) (not_le.2 ht.2)
  have hFE : p F ∈ O ∪ E := by
    have h2 : Tendsto p (𝓝[<] F) (𝓝 (p F)) :=
      (hc F hF.1).tendsto.mono_left (nhdsWithin_le_iff.2 (mem_of_superset (Ioo_mem_nhdsLT hF0)
        fun u hu => ⟨hu.1.le, hu.2.le.trans hF.1.2⟩))
    exact hOE.mem_of_tendsto h2 (by
      filter_upwards [Ioo_mem_nhdsLT hF0] with u hu
      exact Or.inl (hbef u ⟨hu.1.le, hu.2⟩))
  have hFb : F < b := lt_of_le_of_ne hF.1.2 fun h1 => hb' (h1 ▸ hFE)
  exact ⟨F, ⟨hF0, hFb⟩, hFE.resolve_left fun h => hF.2 (hOW h), hbef⟩

section Exit

variable {l r : ℝ} {γ : ℝ → ℂ} {S : Set ℂ} (h : CapRegion l r γ S)
include h

theorem CapRegion.arc_compact : IsCompact (γ '' unitInterval) :=
  isCompact_Icc.image_of_continuousOn h.arc.cont

theorem CapRegion.flat_off {x : ℝ} (hx : x ∈ Ioo l r) : (x : ℂ) ∉ γ '' unitInterval := by
  rintro ⟨t, ht, he⟩
  rcases eq_or_lt_of_le ht.1 with h0 | h0
  · rw [← h0, h.arc.zero] at he
    exact hx.1.ne (by exact_mod_cast he)
  · rcases eq_or_lt_of_le ht.2 with h1 | h1
    · rw [h1, h.arc.one] at he
      exact hx.2.ne' (by exact_mod_cast he)
    · have := h.arc.up t ⟨h0, h1⟩
      rw [he] at this; simp at this

theorem CapRegion.near_flat {x : ℝ} (hx : x ∈ Ioo l r) : ∃ ρ > 0, H ∩ ball (x : ℂ) ρ ⊆ S := by
  obtain ⟨ρ, hρ, hρ'⟩ := Metric.isOpen_iff.1 h.arc_compact.isClosed.isOpen_compl x (h.flat_off hx)
  refine ⟨ρ, hρ, ?_⟩
  have hc : IsPreconnected (H ∩ ball (x : ℂ) ρ) :=
    (((convex_Ioi (0 : ℝ)).is_linear_preimage Complex.imLm.isLinear).inter (convex_ball _ _)).isPreconnected
  have h0 : (x : ℂ) ∈ closure S := by
    rw [h.bd]; exact Or.inr ⟨x, ⟨hx.1.le, hx.2.le⟩, rfl⟩
  obtain ⟨w, hwS, hw⟩ := Metric.mem_closure_iff.1 h0 ρ hρ
  refine hc.subset_left_of_subset_union h.op isClosed_closure.isOpen_compl
    (Set.disjoint_left.2 fun z hz hz' => hz' (subset_closure hz)) (fun z hz => ?_)
    ⟨w, ⟨h.up hwS, by rwa [mem_ball, dist_comm]⟩, hwS⟩
  by_cases hz' : z ∈ closure S
  · rw [h.bd] at hz'
    rcases hz' with (h1 | h1) | ⟨x, -, rfl⟩
    · exact Or.inl h1
    · exact absurd h1 (hρ' hz.2)
    · have := hz.1; change 0 < ((x : ℂ)).im at this; simp at this
  · exact Or.inr hz'

/-- The closed cap without its arc is open in the closed half-plane. -/
theorem CapRegion.rel_open : ∃ W : Set ℂ, IsOpen W ∧ closure S \ γ '' unitInterval ⊆ W ∧
    ∀ z ∈ W, 0 ≤ z.im → z ∈ closure S \ γ '' unitInterval := by
  refine ⟨(closure ({z | 0 ≤ z.im} \ closure S) ∪ γ '' unitInterval)ᶜ,
    (isClosed_closure.union h.arc_compact.isClosed).isOpen_compl, ?_, fun z hz hz' => ⟨?_, fun h1 =>
      hz (Or.inr h1)⟩⟩
  · rintro z ⟨hz, hzE⟩ (h1 | h1)
    · have hz₂ := hz
      rw [h.bd] at hz
      have key : ∃ ρ > 0, {z : ℂ | 0 ≤ z.im} ∩ ball z ρ ⊆ closure S := by
        rcases hz with (h2 | h2) | ⟨x, hx, rfl⟩
        · obtain ⟨ρ, hρ, h3⟩ := Metric.isOpen_iff.1 h.op z h2
          exact ⟨ρ, hρ, fun w hw => subset_closure (h3 hw.2)⟩
        · exact absurd h2 hzE
        · have hx' : x ∈ Ioo l r := by
            refine ⟨lt_of_le_of_ne hx.1 fun h3 => hzE ⟨0, ⟨le_rfl, zero_le_one⟩, by rw [h.arc.zero, h3]⟩,
              lt_of_le_of_ne hx.2 fun h3 => hzE ⟨1, ⟨zero_le_one, le_rfl⟩, by rw [h.arc.one, h3]⟩⟩
          obtain ⟨ρ, hρ, h3⟩ := h.near_flat hx'
          refine ⟨ρ, hρ, fun w hw => ?_⟩
          have hw1 : 0 ≤ w.im := hw.1
          rw [Metric.mem_closure_iff]
          intro ε hε
          have hd := Metric.mem_ball.1 hw.2
          set η := min (ε / 2) ((ρ - dist w x) / 2) with hη
          have hη0 : 0 < η := lt_min (half_pos hε) (half_pos (sub_pos.2 hd))
          have hdist : dist w (w + (η : ℂ) * Complex.I) = η := by
            rw [dist_eq_norm]; simp [abs_of_pos hη0]
          refine ⟨w + (η : ℂ) * Complex.I, h3 ⟨?_, ?_⟩, ?_⟩
          · show 0 < (w + (η : ℂ) * Complex.I).im
            simp; linarith
          · rw [mem_ball]
            have h4 := dist_triangle (w + (η : ℂ) * Complex.I) w x
            rw [dist_comm _ w, hdist] at h4
            have h5 : η ≤ (ρ - dist w x) / 2 := min_le_right _ _
            linarith
          · rw [hdist]
            have h5 : η ≤ ε / 2 := min_le_left _ _
            linarith
      obtain ⟨ρ, hρ, h3⟩ := key
      obtain ⟨w, hw, hw'⟩ := Metric.mem_closure_iff.1 h1 ρ hρ
      exact hw.2 (h3 ⟨hw.1, by rwa [mem_ball, dist_comm]⟩)
    · exact hzE h1
  · by_contra h2
    exact hz (Or.inl (subset_closure ⟨hz', h2⟩))

theorem CapRegion.zero_mem : (0 : ℂ) ∈ closure S \ γ '' unitInterval := by
  have h1 := h.flat_off ⟨h.l0, h.r0⟩
  rw [Complex.ofReal_zero] at h1
  exact ⟨by rw [h.bd]; exact Or.inr ⟨0, ⟨h.l0.le, h.r0.le⟩, by simp⟩, h1⟩

theorem CapRegion.arc_sub : γ '' unitInterval ⊆ closure S := by
  rw [h.bd]; exact fun z hz => Or.inl (Or.inr hz)

/-- A path in the closed half-plane leaves a cap through its arc. -/
theorem CapRegion.first_exit {β : ℝ → ℂ} {b : ℝ} (hb : 0 < b) (hc : ContinuousOn β (Icc 0 b))
    (h0 : β 0 = 0) (hH : ∀ t ∈ Icc 0 b, 0 ≤ (β t).im) (hb' : β b ∉ closure S) :
    ∃ F ∈ Ioo 0 b, β F ∈ γ '' unitInterval ∧ ∀ t ∈ Ico 0 F, β t ∈ closure S \ γ '' unitInterval := by
  obtain ⟨W, hW, hW1, hW2⟩ := h.rel_open
  have he : closure S \ γ '' unitInterval ∪ γ '' unitInterval = closure S :=
    sdiff_union_of_subset h.arc_sub
  exact leave hb hc (by rw [he]; exact isClosed_closure) hW (fun t ht h1 => hW2 _ h1 (hH t ht)) hW1
    (by rw [h0]; exact h.zero_mem) (by rwa [he])

end Exit

/-- **Gluing.** -/
theorem glue_track {β c : ℝ → ℂ} {T F : ℕ → ℝ} {b M : ℝ} {x : ℂ} (hb : 0 < b)
    (hcc : ContinuousOn c (Icc 0 b)) (hci : InjOn c (Icc 0 b)) (hc0 : c 0 = 0) (hcb : c b = x)
    (hT : ∀ n, 0 < T n) (hTM : ∀ n, T n ≤ M) (hF : ∀ n, F n ∈ Ioo 0 b)
    (hFlim : Tendsto F atTop (𝓝 b))
    (hφ : ∀ n, ∃ φ : ℝ → ℝ, ContinuousOn φ (Icc 0 (T n)) ∧ StrictMonoOn φ (Icc 0 (T n)) ∧ φ 0 = 0 ∧
      φ (T n) = F n ∧ ∀ t ∈ Icc 0 (T n), β t = c (φ t)) :
    ∃ e : ℝ, 0 < e ∧ (∀ n, T n < e) ∧ (∀ t < e, ∃ n, t < T n) ∧
      ContinuousOn (fun t => if t < e then β t else x) (Icc 0 e) ∧
      InjOn (fun t => if t < e then β t else x) (Icc 0 e) ∧ β 0 = 0 ∧
      ∀ t ∈ Ioo 0 e, ∃ s ∈ Ioo 0 b, β t = c s := by
  choose φ hφc hφm hφ0 hφT hφβ using hφ
  have hmaps : ∀ n, ∀ t ∈ Icc 0 (T n), φ n t ∈ Icc 0 (F n) := fun n t ht => by
    constructor
    · rw [← hφ0 n]; exact (hφm n).monotoneOn ⟨le_rfl, (hT n).le⟩ ht ht.1
    · rw [← hφT n]; exact (hφm n).monotoneOn ht ⟨(hT n).le, le_rfl⟩ ht.2
  have hsubF : ∀ n, Icc 0 (F n) ⊆ Icc 0 b := fun n => Icc_subset_Icc_right (hF n).2.le
  -- the reading at the end of a cap does not depend on the cap
  have hread : ∀ n m, T m ≤ T n → φ n (T m) = F m := fun n m hmn => by
    have h1 : T m ∈ Icc 0 (T n) := ⟨(hT m).le, hmn⟩
    have h2 : T m ∈ Icc 0 (T m) := ⟨(hT m).le, le_rfl⟩
    have h3 : c (φ n (T m)) = c (F m) := by
      rw [← hφβ n _ h1, hφβ m _ h2, hφT]
    exact hci (hsubF n (hmaps n _ h1)) (Ioo_subset_Icc_self (hF m)) h3
  have hmono : ∀ n m, F n < F m → T n < T m := fun n m hnm => by
    by_contra h1
    have h1 : T m ≤ T n := not_lt.1 h1
    have h2 := (hmaps n (T m) ⟨(hT m).le, h1⟩).2
    rw [hread n m h1] at h2
    linarith
  have hnext : ∀ n, ∃ m, F n < F m := fun n =>
    ((hFlim.eventually (lt_mem_nhds (hF n).2))).exists
  have hbdd : BddAbove (range T) := ⟨M, by rintro _ ⟨n, rfl⟩; exact hTM n⟩
  set e := sSup (range T) with he
  have hlt : ∀ n, T n < e := fun n => by
    obtain ⟨m, hm⟩ := hnext n
    exact (hmono n m hm).trans_le (le_csSup hbdd ⟨m, rfl⟩)
  have hex : ∀ t < e, ∃ n, t < T n := fun t ht => by
    obtain ⟨_, ⟨n, rfl⟩, hn⟩ := exists_lt_of_lt_csSup (range_nonempty T) ht
    exact ⟨n, hn⟩
  have he0 : 0 < e := (hT 0).trans (hlt 0)
  have hβ : ∀ t ∈ Ioo 0 e, ∃ s ∈ Ioo 0 b, β t = c s := fun t ht => by
    obtain ⟨n, hn⟩ := hex t ht.2
    have h1 : t ∈ Icc 0 (T n) := ⟨ht.1.le, hn.le⟩
    refine ⟨φ n t, ⟨?_, (hmaps n t h1).2.trans_lt (hF n).2⟩, hφβ n t h1⟩
    rw [← hφ0 n]; exact hφm n ⟨le_rfl, (hT n).le⟩ h1 ht.1
  refine ⟨e, he0, hlt, hex, ?_, ?_, ?_, hβ⟩
  · intro t ht
    rcases eq_or_lt_of_le ht.2 with h1 | h1
    · -- the limit at the end
      rw [h1, ContinuousWithinAt, ite_eq_right (lt_irrefl _), Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      have h2 : Tendsto c (𝓝[Icc 0 b] b) (𝓝 x) := by
        have := (hcc b ⟨hb.le, le_rfl⟩).tendsto; rwa [hcb] at this
      obtain ⟨η, hη, hη'⟩ := Metric.tendsto_nhdsWithin_nhds.1 h2 ε hε
      obtain ⟨n, hn⟩ := ((hFlim.eventually (lt_mem_nhds (by linarith : b - η < b)))).exists
      refine ⟨e - T n, sub_pos.2 (hlt n), fun {s} hs hsd => ?_⟩
      rcases eq_or_lt_of_le hs.2 with h3 | h3
      · rw [h3, ite_eq_right (lt_irrefl _), dist_self]; exact hε
      · rw [ite_eq_left h3]
        have h4 : T n < s := by
          rw [Real.dist_eq, abs_lt] at hsd; linarith [hsd.1]
        obtain ⟨m, hm⟩ := hex s h3
        have h5 : s ∈ Icc 0 (T m) := ⟨hs.1, hm.le⟩
        rw [hφβ m s h5]
        have h6 : F n < φ m s := by
          rw [← hread m n (h4.trans hm).le]
          exact hφm m ⟨(hT n).le, (h4.trans hm).le⟩ h5 h4
        have h7 := (hmaps m s h5).2.trans_lt (hF m).2
        refine hη' ⟨(hF n).1.le.trans h6.le, h7.le⟩ ?_
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith
    · obtain ⟨n, hn⟩ := hex t h1
      have h2 : ContinuousWithinAt β (Icc 0 (T n)) t :=
        ((hcc.comp (hφc n) fun u hu => hsubF n (hmaps n u hu)).congr (hφβ n)) t ⟨ht.1, hn.le⟩
      have h3 : ContinuousWithinAt β (Icc 0 e) t :=
        h2.mono_of_mem_nhdsWithin (mem_nhdsWithin_iff_exists_mem_nhds_inter.2
          ⟨Iio (T n), Iio_mem_nhds hn, fun u hu => ⟨hu.2.1, le_of_lt hu.1⟩⟩)
      refine h3.congr_of_eventuallyEq ?_ (ite_eq_left h1)
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds h1)] with u hu
      exact ite_eq_left hu
  · have key : ∀ t ∈ Icc 0 e, t < e → ∃ s ∈ Ico 0 b, β t = c s := fun t ht h1 => by
      obtain ⟨n, hn⟩ := hex t h1
      have h2 : t ∈ Icc 0 (T n) := ⟨ht.1, hn.le⟩
      exact ⟨_, ⟨(hmaps n t h2).1, (hmaps n t h2).2.trans_lt (hF n).2⟩, hφβ n t h2⟩
    have hbI : b ∈ Icc 0 b := ⟨hb.le, le_rfl⟩
    intro t ht u hu htu
    beta_reduce at htu
    by_cases h1 : t < e <;> by_cases h2 : u < e
    · rw [ite_eq_left h1, ite_eq_left h2] at htu
      obtain ⟨n, hn⟩ := hex _ (max_lt h1 h2)
      have h3 : t ∈ Icc 0 (T n) := ⟨ht.1, (le_max_left _ _).trans hn.le⟩
      have h4 : u ∈ Icc 0 (T n) := ⟨hu.1, (le_max_right _ _).trans hn.le⟩
      rw [hφβ n t h3, hφβ n u h4] at htu
      exact (hφm n).injOn h3 h4 (hci (hsubF n (hmaps n t h3)) (hsubF n (hmaps n u h4)) htu)
    · rw [ite_eq_left h1, ite_eq_right h2] at htu
      obtain ⟨s, hs, he'⟩ := key t ht h1
      rw [he', ← hcb] at htu
      exact absurd (hci (Ico_subset_Icc_self hs) hbI htu) hs.2.ne
    · rw [ite_eq_right h1, ite_eq_left h2] at htu
      obtain ⟨s, hs, he'⟩ := key u hu h2
      rw [he', ← hcb] at htu
      exact absurd (hci (Ico_subset_Icc_self hs) hbI htu.symm) hs.2.ne
    · exact (le_antisymm ht.2 (not_lt.1 h1)).trans (le_antisymm hu.2 (not_lt.1 h2)).symm
  · rw [hφβ 0 0 ⟨le_rfl, (hT 0).le⟩, hφ0, hc0]

end IGBlueprint.Lib.N27_1Fin
