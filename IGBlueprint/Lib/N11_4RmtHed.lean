import IGBlueprint.Lib.N11_4RdpMch
import IGBlueprint.Lib.N63_9FinVis

/-!
# Node 11.4: matching of joined paths does not see their first parts

`swap_head`: if the first parts `a, a', b, b'` stay in an open set off `Z`, and `a·m` matches `a'·m'` in `Z`, then `b·m` matches `b'·m'` in `Z`.
`drop_head`: then `m` matches `m'` in `Z` too. The first parts need not be simple; `m`, `m'` are simple.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N11_4Rmt

open IGBlueprint IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdp

local notation "I" => unitInterval

variable {Z : Region} {x x' x'' : Curve} {p q p' q' p'' q'' : ℝ}

theorem mat_symm (h : Mat Z x x' p q p' q') : Mat Z x' x p' q' p q := by
  obtain ⟨φ, m, e, k⟩ := h
  let β : ℝ → ℝ := Function.invFunOn φ (Icc p q)
  have b1 : ∀ t ∈ Icc p' q', β t ∈ Icc p q ∧ φ (β t) = t := fun t ht => by
    rw [← e] at ht
    exact ⟨Function.invFunOn_mem ht, Function.invFunOn_eq ht⟩
  refine ⟨β, fun s hs t ht hst => ?_, ?_, fun t ht hz => ?_⟩
  · by_contra hn
    have := m.monotoneOn (b1 t ht).1 (b1 s hs).1 (not_lt.1 hn)
    rw [(b1 t ht).2, (b1 s hs).2] at this
    exact absurd hst (not_lt.2 this)
  · refine Subset.antisymm ?_ fun v hv => ?_
    · rintro _ ⟨t, ht, rfl⟩
      exact (b1 t ht).1
    · have hv' : φ v ∈ Icc p' q' := e ▸ mem_image_of_mem φ hv
      exact ⟨φ v, hv', m.injOn (b1 _ hv').1 hv (b1 _ hv').2⟩
  · have := k (β t) (b1 t ht).1
    rw [(b1 t ht).2] at this
    exact (this hz.symm).symm

theorem mat_trans (h : Mat Z x x' p q p' q') (h' : Mat Z x' x'' p' q' p'' q'') : Mat Z x x'' p q p'' q'' := by
  obtain ⟨φ, m, e, k⟩ := h
  obtain ⟨χ, m', e', k'⟩ := h'
  have hm : ∀ t ∈ Icc p q, φ t ∈ Icc p' q' := fun t ht => e ▸ mem_image_of_mem φ ht
  refine ⟨fun t => χ (φ t), fun s hs t ht hst => m' (hm s hs) (hm t ht) (m hs ht hst), ?_, fun t ht hz => ?_⟩
  · rw [← e', ← e, image_image]
  · rcases hz with hz | hz
    · have h1 := k t ht (Or.inl hz)
      exact h1.trans (k' _ (hm t ht) (Or.inl (h1 ▸ hz)))
    · have h1 := k' _ (hm t ht) (Or.inr hz)
      exact (k t ht (Or.inr (h1 ▸ hz))).trans h1

theorem mat_of_ordered (h : OrderedMatch Z x x') : Mat Z x x' 0 1 0 1 := by
  obtain ⟨u, hu⟩ := h
  let U : ℝ → ℝ := fun t => (u (projIcc 0 1 zero_le_one t) : ℝ)
  have Uv : ∀ t (ht : t ∈ I), U t = u ⟨t, ht⟩ := fun t ht => by simp only [U, projIcc_of_mem _ ht]
  refine ⟨U, fun s hs t ht hst => ?_, ?_, fun t ht hz => ?_⟩
  · rw [Uv s hs, Uv t ht]
    exact Subtype.coe_lt_coe.2 (u.strictMono (Subtype.mk_lt_mk.2 hst))
  · refine Subset.antisymm ?_ fun v hv => ?_
    · rintro _ ⟨t, -, rfl⟩
      exact (u _).2
    · refine ⟨u.symm ⟨v, hv⟩, (u.symm ⟨v, hv⟩).2, ?_⟩
      rw [Uv _ (u.symm ⟨v, hv⟩).2]
      show ((u (u.symm ⟨v, hv⟩) : I) : ℝ) = v
      rw [OrderIso.apply_symm_apply]
  · have := hu ⟨t, ht⟩
    rw [← N17_2Chart.run_coe, ← N17_2Chart.run_coe, ← Uv t ht] at this
    exact this hz

/-- The end piece of a matching. -/
theorem mat_tail (h : Mat Z x x' p q p' q') (hpq : p ≤ q) {r : ℝ} (hr : r ∈ Icc p q) :
    ∃ r' ∈ Icc p' q', Mat Z x x' r q r' q' ∧ (∀ t ∈ Icc p r, x.run t ∈ Z → ∃ t' ∈ Icc p' r', x'.run t' = x.run t) ∧
      ∀ t' ∈ Icc p' r', x'.run t' ∈ Z → ∃ t ∈ Icc p r, x'.run t' = x.run t := by
  obtain ⟨φ, m, e, k⟩ := h
  obtain ⟨e0, e1⟩ := ends_of hpq m e
  have hs : Icc r q ⊆ Icc p q := Icc_subset_Icc_left hr.1
  have hs' : Icc p r ⊆ Icc p q := Icc_subset_Icc_right hr.2
  have hm : ∀ t ∈ Icc p q, φ t ∈ Icc p' q' := fun t ht => e ▸ mem_image_of_mem φ ht
  refine ⟨φ r, hm r hr, ⟨φ, m.mono hs, ?_, fun t ht => k t (hs ht)⟩, fun t ht hz => ?_, fun t' ht' hz => ?_⟩
  · refine Subset.antisymm ?_ fun v hv => ?_
    · rintro _ ⟨t, ht, rfl⟩
      exact ⟨m.monotoneOn hr (hs ht) ht.1, (hm t (hs ht)).2⟩
    · obtain ⟨t, ht, rfl⟩ : v ∈ φ '' Icc p q := e ▸ ⟨(hm r hr).1.trans hv.1, hv.2⟩
      exact ⟨t, ⟨m.le_iff_le hr ht |>.1 hv.1, ht.2⟩, rfl⟩
  · exact ⟨φ t, ⟨(hm t (hs' ht)).1, m.monotoneOn (hs' ht) hr ht.2⟩, (k t (hs' ht) (Or.inl hz)).symm⟩
  · obtain ⟨t, ht, rfl⟩ : t' ∈ φ '' Icc p q := e ▸ ⟨ht'.1, ht'.2.trans (hm r hr).2⟩
    exact ⟨t, ⟨ht.1, m.le_iff_le ht hr |>.1 ht'.2⟩, (k t ht (Or.inr hz)).symm⟩

/-- Two pieces off `Z` match. -/
theorem mat_off (hpq : p < q) (hpq' : p' < q') (h : ∀ t ∈ Icc p q, x.run t ∉ Z) (h' : ∀ t ∈ Icc p' q', x'.run t ∉ Z) :
    Mat Z x x' p q p' q' := by
  have hc : 0 < (q' - p') / (q - p) := div_pos (sub_pos.2 hpq') (sub_pos.2 hpq)
  have hq : (q' - p') / (q - p) * (q - p) = q' - p' := div_mul_cancel₀ _ (sub_pos.2 hpq).ne'
  set c := (q' - p') / (q - p) with hcd
  have hm : ∀ t ∈ Icc p q, p' + c * (t - p) ∈ Icc p' q' := fun t ht =>
    ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
  refine ⟨fun t => p' + c * (t - p), fun s _ t _ hst => ?_, ?_, fun t ht hz => ?_⟩
  · show p' + c * (s - p) < p' + c * (t - p)
    nlinarith
  · refine Subset.antisymm ?_ fun v hv => ?_
    · rintro _ ⟨t, ht, rfl⟩
      exact hm t ht
    · have e1 : c * ((v - p') / c) = v - p' := mul_div_cancel₀ _ hc.ne'
      refine ⟨p + (v - p') / c, ⟨by have := div_nonneg (sub_nonneg.2 hv.1) hc.le; linarith, ?_⟩, ?_⟩
      · have : (v - p') / c ≤ q - p := by
          rw [div_le_iff₀ hc]
          nlinarith [hv.2]
        linarith
      · show p' + c * (p + (v - p') / c - p) = v
        rw [add_sub_cancel_left, e1]
        ring
  · exact (hz.elim (h t ht) (h' _ (hm t ht))).elim

/-- The clock of a part gives a matching of its end pieces. -/
theorem mat_along {a : Curve} {α : ℝ → ℝ} (h : Along x a α) {s : ℝ} (hs : s ∈ I) : Mat Z a x s 1 (α s) (α 1) := by
  have hsub : Icc s 1 ⊆ I := Icc_subset_Icc_left hs.1
  refine ⟨α, h.mono.mono hsub, ?_, fun t ht _ => h.run t (hsub ht)⟩
  refine Subset.antisymm ?_ (intermediate_value_Icc hs.2 (h.cont.mono hsub))
  rintro _ ⟨u, hu, rfl⟩
  exact ⟨h.mono.monotoneOn hs (hsub hu) hu.1, h.mono.monotoneOn (hsub hu) unitInterval.one_mem hu.2⟩

/-- The clock of the second part of a join; before it the join runs in the first part. -/
theorem join_tail {a m : Curve} (h : a.finish = m.start) (hm : m.Simple) :
    ∃ β, Along (a.join m) m β ∧ β 1 = 1 ∧ ∀ t ∈ Icc 0 (β 0), (a.join m).run t ∈ a.trace := by
  obtain ⟨φ, hφ, hr⟩ := N63_9Fin.join_clock h
  have ho : ∀ s ∈ I, (1 + s) / 2 ∈ I := fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have run : ∀ s ∈ I, m.run s = (a.join m).run (φ ((1 + s) / 2)) := by
    intro s hs
    rw [hr _ (ho s hs)]
    split_ifs with h1
    · have h0 : s = 0 := le_antisymm (by linarith) hs.1
      subst h0
      rw [show (2 : ℝ) * ((1 + 0) / 2) = 1 by norm_num]
      exact h.symm
    · congr 1
      ring
  have mono : MonotoneOn (fun s => φ ((1 + s) / 2)) I := fun s hs t ht hst => hφ.mono (ho s hs) (ho t ht) (by linarith)
  have inj : InjOn (fun s => φ ((1 + s) / 2)) I := fun s hs t ht hst => hm hs ht (by
    rw [run s hs, run t ht]
    exact congrArg _ hst)
  refine ⟨fun s => φ ((1 + s) / 2), ⟨fun s hs t ht hst => ?_, hφ.cont.comp (by fun_prop) ho, fun s hs => hφ.maps (ho s hs), run⟩, ?_, ?_⟩
  · exact lt_of_le_of_ne (mono hs ht hst.le) fun e => hst.ne (inj hs ht e)
  · show φ ((1 + 1) / 2) = 1
    norm_num [hφ.one]
  · intro t ht
    have hm0 := hφ.maps (ho 0 unitInterval.zero_mem)
    obtain ⟨u, hu, rfl⟩ := hφ.surj ⟨ht.1, ht.2.trans hm0.2⟩
    by_cases h1 : u ≤ 1 / 2
    · rw [hr u hu, if_pos h1]
      exact ⟨2 * u, ⟨by linarith [hu.1], by linarith⟩, rfl⟩
    · have h2 : φ u = φ (1 / 2) := le_antisymm (by simpa using ht.2) (hφ.mono ⟨by norm_num, by norm_num⟩ hu (not_le.1 h1).le)
      rw [h2, hr (1 / 2) ⟨by norm_num, by norm_num⟩, if_pos le_rfl]
      exact ⟨2 * (1 / 2), ⟨by norm_num, by norm_num⟩, rfl⟩

/-- A path which starts in the open set `O` stays there for a while. -/
theorem stay_open {m : Curve} {O : Set Sph} (hO : IsOpen O) (h : m.start ∈ O) : ∃ ε ∈ Ioc (0 : ℝ) 1, ∀ s ∈ Icc 0 ε, m.run s ∈ O := by
  have h1 := (N17_2Window.continuous_run m).continuousAt.preimage_mem_nhds (hO.mem_nhds h)
  obtain ⟨δ, hδ, h2⟩ := Metric.mem_nhds_iff.1 h1
  refine ⟨min (δ / 2) 1, ⟨by positivity, min_le_right _ _⟩, fun s hs => h2 ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
  linarith [hs.2.trans (min_le_left _ _)]

/-- The join is off `Z` up to the time `s` of the second part, if that part is. -/
theorem join_off {O : Set Sph} (hOZ : ∀ z ∈ O, z ∉ Z) {c n : Curve} {β : ℝ → ℝ} {s : ℝ} (hβ : Along (c.join n) n β)
    (h0 : ∀ t ∈ Icc 0 (β 0), (c.join n).run t ∈ c.trace) (hc : c.trace ⊆ O) (hs : s ∈ I) (hn : ∀ u ∈ Icc 0 s, n.run u ∉ Z) :
    ∀ t ∈ Icc 0 (β s), (c.join n).run t ∉ Z := by
  intro t ht
  rcases le_total t (β 0) with h1 | h1
  · exact hOZ _ (hc (h0 t ⟨ht.1, h1⟩))
  · obtain ⟨u, hu, rfl⟩ := intermediate_value_Icc hs.1 (hβ.cont.mono (Icc_subset_Icc_right hs.2)) ⟨h1, ht.2⟩
    rw [← hβ.run u ⟨hu.1, hu.2.trans hs.2⟩]
    exact hn u hu

/-- The second parts match from two positive times on, and before they are off `Z`. -/
theorem head_core {O : Set Sph} (hO : IsOpen O) (hOZ : ∀ z ∈ O, z ∉ Z) {a a' m m' : Curve} (hm : m.Simple) (hm' : m'.Simple)
    (ha : a.trace ⊆ O) (ha' : a'.trace ⊆ O) (ea : a.finish = m.start) (ea' : a'.finish = m'.start)
    (H : OrderedMatch Z (a.join m) (a'.join m')) :
    ∃ s ∈ I, ∃ s' ∈ I, 0 < s ∧ 0 < s' ∧ Mat Z m m' s 1 s' 1 ∧ (∀ u ∈ Icc 0 s, m.run u ∉ Z) ∧ ∀ u ∈ Icc 0 s', m'.run u ∉ Z := by
  have one : (1 : ℝ) ∈ I := unitInterval.one_mem
  have fin : ∀ c : Curve, c.finish ∈ c.trace := fun c => ⟨1, one, rfl⟩
  obtain ⟨ε, hε, off⟩ := stay_open hO (ea ▸ ha (fin a) : m.start ∈ O)
  obtain ⟨ε', hε', off'⟩ := stay_open hO (ea' ▸ ha' (fin a') : m'.start ∈ O)
  obtain ⟨β, h1, h1o, h1h⟩ := join_tail ea hm
  obtain ⟨β', h2, h2o, h2h⟩ := join_tail ea' hm'
  have εI : ε ∈ I := ⟨hε.1.le, hε.2⟩
  have εI' : ε' ∈ I := ⟨hε'.1.le, hε'.2⟩
  have M := mat_of_ordered H
  -- a time `s` of `m` and a time `s'` of `m'`, both positive, where the matching passes
  obtain ⟨s, hs, s', hs', s0, s0', hN, no, no'⟩ : ∃ s ∈ I, ∃ s' ∈ I, 0 < s ∧ 0 < s' ∧ Mat Z (a.join m) (a'.join m') (β s) 1 (β' s') 1 ∧
      (∀ t ∈ Icc 0 (β s), (a.join m).run t ∉ Z) ∧ ∀ t ∈ Icc 0 (β' s'), (a'.join m').run t ∉ Z := by
    have o1 := join_off hOZ h1 h1h ha εI fun u hu => hOZ _ (off u hu)
    have o2 := join_off hOZ h2 h2h ha' εI' fun u hu => hOZ _ (off' u hu)
    obtain ⟨r', hr', N1, p1, p2⟩ := mat_tail M zero_le_one (h1.maps ε εI)
    rcases le_total (β' ε') r' with h | h
    · have hrr : r' ∈ Icc (β' ε') (β' 1) := ⟨h, hr'.2.trans_eq h2o.symm⟩
      obtain ⟨s', hs', rfl⟩ := intermediate_value_Icc hε'.2 (h2.cont.mono (Icc_subset_Icc_left hε'.1.le)) hrr
      refine ⟨ε, εI, s', ⟨hε'.1.le.trans hs'.1, hs'.2⟩, hε.1, hε'.1.trans_le hs'.1, N1, o1, fun t ht hz => ?_⟩
      obtain ⟨t', ht', e⟩ := p2 t ht hz
      exact o1 t' ht' (e ▸ hz)
    · obtain ⟨r, hr, N2, p3, p4⟩ := mat_tail (mat_symm N1) hr'.2 (r := β' ε') ⟨h, (h2.maps ε' εI').2⟩
      have o3 : ∀ t ∈ Icc 0 r, (a.join m).run t ∉ Z := fun t ht hz => by
        rcases le_total t (β ε) with h5 | h5
        · exact o1 t ⟨ht.1, h5⟩ hz
        · obtain ⟨t', ht', e⟩ := p4 t ⟨h5, ht.2⟩ hz
          exact o2 t' ⟨hr'.1.trans ht'.1, ht'.2⟩ (e ▸ hz)
      have hrr : r ∈ Icc (β ε) (β 1) := ⟨hr.1, hr.2.trans_eq h1o.symm⟩
      obtain ⟨s, hs, rfl⟩ := intermediate_value_Icc hε.2 (h1.cont.mono (Icc_subset_Icc_left hε.1.le)) hrr
      exact ⟨s, ⟨hε.1.le.trans hs.1, hs.2⟩, ε', εI', hε.1.trans_le hs.1, hε'.1, mat_symm N2, o3, o2⟩
  have m1 := mat_along (Z := Z) h1 hs
  have m2 := mat_along (Z := Z) h2 hs'
  rw [h1o] at m1
  rw [h2o] at m2
  refine ⟨s, hs, s', hs', s0, s0', mat_trans m1 (mat_trans hN (mat_symm m2)), fun u hu => ?_, fun u hu => ?_⟩
  · rw [h1.run u ⟨hu.1, hu.2.trans hs.2⟩]
    exact no _ ⟨(h1.maps u ⟨hu.1, hu.2.trans hs.2⟩).1, h1.mono.monotoneOn ⟨hu.1, hu.2.trans hs.2⟩ hs hu.2⟩
  · rw [h2.run u ⟨hu.1, hu.2.trans hs'.2⟩]
    exact no' _ ⟨(h2.maps u ⟨hu.1, hu.2.trans hs'.2⟩).1, h2.mono.monotoneOn ⟨hu.1, hu.2.trans hs'.2⟩ hs' hu.2⟩

/-- **The second parts match.** -/
theorem drop_head {O : Set Sph} (hO : IsOpen O) (hOZ : ∀ z ∈ O, z ∉ Z) {a a' m m' : Curve} (hm : m.Simple) (hm' : m'.Simple)
    (ha : a.trace ⊆ O) (ha' : a'.trace ⊆ O) (ea : a.finish = m.start) (ea' : a'.finish = m'.start)
    (H : OrderedMatch Z (a.join m) (a'.join m')) : OrderedMatch Z m m' := by
  obtain ⟨s, hs, s', hs', s0, s0', M, no, no'⟩ := head_core hO hOZ hm hm' ha ha' ea ea' H
  exact ((mat_off s0 s0' no no').glue s0.le hs.2 M).ordered

/-- **The match of joined paths does not see their first parts.** -/
theorem swap_head {O : Set Sph} (hO : IsOpen O) (hOZ : ∀ z ∈ O, z ∉ Z) {a a' b b' m m' : Curve} (hm : m.Simple) (hm' : m'.Simple)
    (ha : a.trace ⊆ O) (ha' : a'.trace ⊆ O) (hb : b.trace ⊆ O) (hb' : b'.trace ⊆ O) (ea : a.finish = m.start) (ea' : a'.finish = m'.start)
    (eb : b.finish = m.start) (eb' : b'.finish = m'.start) (H : OrderedMatch Z (a.join m) (a'.join m')) :
    OrderedMatch Z (b.join m) (b'.join m') := by
  obtain ⟨s, hs, s', hs', s0, s0', M, no, no'⟩ := head_core hO hOZ hm hm' ha ha' ea ea' H
  have zero : (0 : ℝ) ∈ I := unitInterval.zero_mem
  obtain ⟨γ, h3, h3o, h3h⟩ := join_tail eb hm
  obtain ⟨γ', h4, h4o, h4h⟩ := join_tail eb' hm'
  have m3 := mat_along (Z := Z) h3 hs
  have m4 := mat_along (Z := Z) h4 hs'
  rw [h3o] at m3
  rw [h4o] at m4
  have pos : 0 < γ s := (h3.maps 0 zero).1.trans_lt (h3.mono zero hs s0)
  have pos' : 0 < γ' s' := (h4.maps 0 zero).1.trans_lt (h4.mono zero hs' s0')
  exact ((mat_off pos pos' (join_off hOZ h3 h3h hb hs no) (join_off hOZ h4 h4h hb' hs' no')).glue pos.le (h3.maps s hs).2
    (mat_trans (mat_symm m3) (mat_trans M m4))).ordered

end IGBlueprint.Lib.N11_4Rmt
