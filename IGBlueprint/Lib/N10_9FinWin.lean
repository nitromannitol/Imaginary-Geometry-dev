import IGBlueprint.Lib.N10_9FinDisk
import IGBlueprint.Lib.N10_8Fin

/-!
# Node 10.9: one window

`Pat m A Fl Bk`: the open pattern of a bad window: a near loop, a point close to the set `Bk`, or a point close
to one of countably many points of the wall line. `window`: for a suitable choice of the moduli `m`, uniform
over all charts with good banks, a chord without returns has a bad window with small probability.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real ENNReal

namespace IGBlueprint.Lib.N10_9Fin

open IGBlueprint IGBlueprint.Lib.N10_7Fin
open IGBlueprint.Lib.N9_3Fin (lg lg_spec lg_logPoint logPoint_mem prob_chordal)
open IGBlueprint.Lib.N10_8Fin (lo up lo_gt up_nonneg)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel
attribute [-instance] curveTopology

local notation "I" => unitInterval

/-! ### Words with one mark a side -/

theorem single_wdil {w : Word} {l r a : ℝ} (ha : 0 < a) (h : w.single l r) : (N61_1.wdil a w).single l r := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨N61_1.ordered_wdil ha h1, ?_, ?_⟩
  · rcases h2 with h | ⟨x, h⟩
    · exact Or.inl (by simp [N61_1.wdil, h])
    · exact Or.inr ⟨a * x, by simp [N61_1.wdil, h]⟩
  · rcases h3 with h | ⟨x, h⟩
    · exact Or.inl (by simp [N61_1.wdil, h])
    · exact Or.inr ⟨a * x, by simp [N61_1.wdil, h]⟩

theorem single_ok {k : ℝ} (hk : 0 < k) {w : Word} {l r : ℝ} (hl : -2 < l) (hr : -2 < r) (h : w.single l r) :
    N10_8Fin.Ok l r w := by
  obtain ⟨l', r', y, h1, h2, hy, -, h4⟩ := N10_3Fin.exists_U hk h
  have h0 : ∀ s z, 0 ≤ z → min 0 (min l r) ≤ w.cum s z ∧ w.cum s z ≤ max 0 (max l r) := fun s z hz => by
    rw [h4 s z hz]
    obtain ⟨h5, h6⟩ := N10_8Fin.two_in l' r' y.1 y.2 s z
    have e1 : min 0 (min l r) ≤ min 0 (min l' r') := by
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> simp
    have e2 : max 0 (max l' r') ≤ max 0 (max l r) := by
      refine max_le (le_max_left _ _) (max_le ?_ ?_)
      · rcases h1 with rfl | rfl
        exacts [(le_max_left _ _).trans (le_max_right _ _), le_max_left _ _]
      · rcases h2 with rfl | rfl
        exacts [(le_max_right _ _).trans (le_max_right _ _), le_max_left _ _]
    exact ⟨e1.trans h5, h6.trans e2⟩
  exact ⟨⟨h.1, fun s z hz => (lo_gt hl hr).trans_le (h0 s z hz).1⟩, fun s z hz => (h0 s z hz).1,
    fun s z hz => abs_le_max_abs_abs (h0 s z hz).1 (h0 s z hz).2⟩

theorem ok_ready {w : Word} {l r : ℝ} (h : N10_8Fin.Ok l r w) : w.ready := N5_2.ready_of_legal h.legal

/-- **Disks at both edges, for all these words.** -/
theorem disk_word {k l r : ℝ} (hk : ordinary k) (hl : -2 < l) (hr : -2 < r) :
    ∃ a C : ℝ, 0 < a ∧ 0 < C ∧ ∀ w : Word, N10_8Fin.Ok l r w → ∀ (s : Side) (x : ℂ), x.im = bankCoord s →
      ∀ h ∈ Ioo (0 : ℝ) 1, (chordal k w).real {c | enters c (ball x h)} ≤ C * h ^ a := by
  obtain ⟨a, C, ha, hC, H⟩ := disk_gen hk (lo_gt hl hr) (up_nonneg (l := l) (r := r))
  exact ⟨a, C, ha, hC, fun w hw s x hx h hh => H w s (ok_ready hw) hw.abs x hx (fun z hz => hw.low s z hz.1) h hh⟩

/-! ### The bad pattern -/

/-- The open window of the sphere. -/
def Wd (A : ℝ) : Set Sph := {p | high (-A) p ∧ low A p}

theorem isOpen_Wd (A : ℝ) : IsOpen (Wd A) := (N14_1.isOpen_high _).inter (N14_1.isOpen_low _)

theorem mem_Wd {A : ℝ} {p : Sph} (hp : p ∈ closure half) (h : p ∈ Wd A) : ∃ z ∈ win0 A, p = logPoint z := by
  rcases three hp A with h1 | h1 | h1
  · exact absurd h1 (N10_8Fin.high_not_low h.1)
  · exact absurd h.2 (N10_8Fin.high_not_low h1)
  · exact h1

theorem Wd_log {A : ℝ} {z : ℂ} : logPoint z ∈ Wd A ↔ |z.re| < A := by
  rw [abs_lt]; exact and_congr high_log low_log

/-- The moduli. -/
structure Md where
  ρ : ℕ → ℝ
  r : ℕ → ℝ
  δ : ℝ

structure Md.Pos (m : Md) : Prop where
  ρ : ∀ n, 0 < m.ρ n
  r : ∀ n, 0 < m.r n
  δ : 0 < m.δ

/-- A dense sequence with its reflection. -/
def ws (n : ℕ) : ℝ := (if n % 2 = 0 then 1 else -1) * TopologicalSpace.denseSeq ℝ (n / 2)

/-- Countably many points of the wall line. -/
def wp (s : Side) (n : ℕ) : ℂ := ⟨ws n, bankCoord s⟩

theorem bank_closed (s : Side) (x : ℝ) : (⟨x, bankCoord s⟩ : ℂ) ∈ Sclosed := by
  cases s
  · exact ⟨Real.pi_pos.le, le_rfl⟩
  · exact ⟨le_rfl, Real.pi_pos.le⟩

/-- **The bad pattern of a window.** -/
def Pat (m : Md) (A : ℝ) (Fl : Side → Prop) (Bk : Set Sph) : Set Tr :=
  {x | x.1 ∈ Wd A ∧ ((x.2.2 ∈ Wd A ∧ ∃ n : ℕ, dist x.1 x.2.2 < m.ρ n ∧ 1 / ((n : ℝ) + 1) < dist x.1 x.2.1) ∨
    (∃ y ∈ Bk, dist x.1 y < m.δ) ∨ ∃ s, Fl s ∧ ∃ n : ℕ, dist x.1 (logPoint (wp s n)) < m.r n)}

theorem isOpen_Pat (m : Md) (A : ℝ) (Fl : Side → Prop) (Bk : Set Sph) : IsOpen (Pat m A Fl Bk) := by
  have c1 : Continuous fun x : Tr => x.1 := continuous_fst
  have c2 : Continuous fun x : Tr => x.2.1 := continuous_fst.comp continuous_snd
  have c3 : Continuous fun x : Tr => x.2.2 := continuous_snd.comp continuous_snd
  refine ((isOpen_Wd A).preimage c1).inter ((((isOpen_Wd A).preimage c3).inter ?_).union (IsOpen.union ?_ ?_))
  · have e : {x : Tr | ∃ n : ℕ, dist x.1 x.2.2 < m.ρ n ∧ 1 / ((n : ℝ) + 1) < dist x.1 x.2.1} =
        ⋃ n : ℕ, {x : Tr | dist x.1 x.2.2 < m.ρ n} ∩ {x : Tr | 1 / ((n : ℝ) + 1) < dist x.1 x.2.1} := by
      ext x; simp
    show IsOpen {x : Tr | ∃ n : ℕ, dist x.1 x.2.2 < m.ρ n ∧ 1 / ((n : ℝ) + 1) < dist x.1 x.2.1}
    rw [e]
    exact isOpen_iUnion fun n => (isOpen_lt (c1.dist c3) continuous_const).inter
      (isOpen_lt continuous_const (c1.dist c2))
  · have e : {x : Tr | ∃ y ∈ Bk, dist x.1 y < m.δ} = ⋃ y ∈ Bk, {x : Tr | dist x.1 y < m.δ} := by ext x; simp
    show IsOpen {x : Tr | ∃ y ∈ Bk, dist x.1 y < m.δ}
    rw [e]
    exact isOpen_biUnion fun y _ => isOpen_lt (c1.dist continuous_const) continuous_const
  · have e : {x : Tr | ∃ s, Fl s ∧ ∃ n : ℕ, dist x.1 (logPoint (wp s n)) < m.r n} =
        ⋃ s : {s // Fl s}, ⋃ n : ℕ, {x : Tr | dist x.1 (logPoint (wp s n)) < m.r n} := by ext x; simp
    show IsOpen {x : Tr | ∃ s, Fl s ∧ ∃ n : ℕ, dist x.1 (logPoint (wp s n)) < m.r n}
    rw [e]
    exact isOpen_iUnion fun s => isOpen_iUnion fun n => isOpen_lt (c1.dist continuous_const) continuous_const

theorem close_mono {f : SphereMap} {s : Side} {h b d δ δ' : ℝ} (hδ : δ ≤ δ') {c : Curve}
    (hc : CloseToBank f s h b d δ c) : CloseToBank f s h b d δ' c := by
  obtain ⟨z, h1, h2, ⟨x, h3, h4⟩, h5⟩ := hc
  exact ⟨z, h1, h2, ⟨x, h3, h4.trans_le hδ⟩, h5⟩

/-- The images of the banks in a class. -/
def bks (Φ : SphereMap) (P : Side → Prop) : Set Sph := {q | ∃ s, P s ∧ q ∈ Φ '' closure s.physicalRay}

/-- No return between the levels `A` and `A + g`, on both sides. -/
def Calm (A g : ℝ) (f : I → Sph) : Prop :=
  (∀ s t : I, s ≤ t → high (A + g) (f s) → ¬ low (A + 1) (f t)) ∧
    ∀ s t : I, s ≤ t → low (-(A + g)) (f t) → ¬ high (-(A + 1)) (f s)

/-- **A bad window is rare, uniformly over the charts.** -/
theorem window {k l r A g d θ : ℝ} (hk : ordinary k) (hl : -2 < l) (hr : -2 < r) (hA : 0 < A) (hg : 0 ≤ g)
    (hd : 0 < d) (hd1 : d ≤ 1) (hθ : 0 < θ) : ∃ m : Md, m.Pos ∧
      (∀ p ∈ closure half, p ∈ Wd A → ∀ q ∈ closure half, dist p q < m.δ → q ∈ Wd (A + 1)) ∧
      ∀ w : Word, w.single l r →
      ∀ (Φ : SphereMap) (P : Side → Prop), Bed Φ P d (A + g + 3) → (∀ s, P s → w.protects k s) →
        chordal k w {c | Calm A g (Φ ∘ c.rep) ∧ Occ (Φ ∘ c.rep) (Pat m A (fun s => ¬ P s) (bks Φ P))} ≤
          ENNReal.ofReal θ := by
  -- clearance
  obtain ⟨δ₁, hδ₁, H1⟩ := clear_zp k l r hk hl hr (A + g + 1) d (θ / 8) (by linarith) hd (by positivity)
  set δ := min δ₁ d with hδd
  have hδ : 0 < δ := lt_min hδ₁ hd
  have hδd' : δ ≤ d := min_le_right _ _
  -- the compact set
  obtain ⟨N, H2⟩ := exists_cen A hδ
  obtain ⟨K, hK, hKs, H3⟩ := (N10_3Fin.n10_3 k l r hk hl hr (θ / (4 * (N + 1))) (by positivity)).1
  -- the moduli
  have q1 : ∀ n : ℕ, ∃ ρ : ℝ, 0 < ρ ∧ ∀ {Φ : SphereMap} {P : Side → Prop}, Bed Φ P d (A + g + 3) →
      ∀ {c : Curve}, Ok Φ P d δ A g c → ∀ {T : ℕ → ℝ}, Cen Φ δ A N T → (∀ j < N, shiftC (T j) c ∈ K) →
      ∀ s u t : I, s ≤ u → u ≤ t → Φ (c.rep s) ∈ Wd A → Φ (c.rep t) ∈ Wd A →
        dist (Φ (c.rep s)) (Φ (c.rep t)) < ρ → dist (Φ (c.rep s)) (Φ (c.rep u)) ≤ 1 / ((n : ℝ) + 1) := fun n => by
    obtain ⟨ω, hω, h1⟩ := log_dist A (ε := 1 / ((n : ℝ) + 1)) (by positivity)
    obtain ⟨ρ', hρ', h2⟩ := det_loop hK hKs hA hg hδ hδd' hd1 hω
    obtain ⟨ρ, hρ, h3⟩ := near_dist A hρ'
    refine ⟨ρ, hρ, fun {Φ P} hB {c} hc {T} hT hj s u t hsu hut hs ht hlt => ?_⟩
    have hm : ∀ v, Φ (c.rep v) ∈ closure half := fun v => hB.zp.maps (rep_mem hc.half.2.2 v)
    obtain ⟨x, hx, ex⟩ := mem_Wd (hm s) hs
    obtain ⟨y, hy, ey⟩ := mem_Wd (hm t) ht
    have h4 := (h3 x hx _ (hm t) (by rw [← ex]; exact hlt.le)).2.2
    rw [ey, lg_logPoint hy.1] at h4
    obtain ⟨z, hz, ez, h5⟩ := h2 hB hc hT hj s u t hsu hut x hx y hy.1 ex ey h4
    rw [ex, ez]
    exact h1 x hx z hz h5
  choose ρ hρ Hρ using q1
  -- the disks
  obtain ⟨a, C, ha, hC, H4⟩ := disk_word hk hl hr
  have q2 : ∀ n : ℕ, ∃ η : ℝ, η ∈ Ioo (0 : ℝ) 1 ∧ C * η ^ a ≤ θ / 8 / 2 / 2 ^ n := fun n => by
    have h1 : Tendsto (fun η : ℝ => C * η ^ a) (𝓝[>] 0) (𝓝 0) := by
      have h2 := ((Real.continuousAt_rpow_const 0 a (Or.inr ha.le)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi 0)))
      rw [Real.zero_rpow ha.ne'] at h2
      simpa using h2.const_mul C
    obtain ⟨η, h3, h4⟩ := ((h1.eventually (gt_mem_nhds (show 0 < θ / 8 / 2 / 2 ^ n by positivity))).and
      (Ioo_mem_nhdsGT one_pos)).exists
    exact ⟨η, h4, h3.le⟩
  choose η hη hCη using q2
  have q3 : ∀ n : ℕ, ∃ r : ℝ, 0 < r ∧ ∀ {Φ : SphereMap} {P : Side → Prop}, Bed Φ P d (A + g + 3) → ∀ σ : Side,
      ∃ (s : Side) (x : ℂ), x.im = bankCoord s ∧ ∀ {c : Curve}, Ok Φ P d δ A g c →
        ∀ t : I, Φ (c.rep t) ∈ Wd A → dist (Φ (c.rep t)) (logPoint (wp σ n)) < r → enters c (ball x (η n)) :=
      fun n => by
    obtain ⟨r', hr', h1⟩ := det_disk (A := A) hg hδ hδd' hd1 (hη n).1
    obtain ⟨r, hr, h2⟩ := near_dist A (half_pos hr')
    refine ⟨r, hr, fun {Φ P} hB σ => ?_⟩
    have hw : wp σ n ∈ Sclosed := bank_closed σ _
    obtain ⟨s, x, hx, h3⟩ := h1 hB (wp σ n) (bank_not_open rfl)
    refine ⟨s, x, hx, fun {c} hc t ht hlt => ?_⟩
    obtain ⟨z, hz, ez⟩ := mem_Wd (hB.zp.maps (rep_mem hc.half.2.2 t)) ht
    have h4 := (h2 z hz _ (logPoint_mem hw) (by rw [← ez]; exact hlt.le)).2.2
    rw [lg_logPoint hw] at h4
    exact h3 hc t z hz ez (by linarith)
  choose rr hrr Hr using q3
  -- the clearance in the sphere
  obtain ⟨δ', hδ', H5⟩ := near_dist A (half_pos hδ)
  refine ⟨⟨ρ, rr, δ'⟩, ⟨hρ, hrr, hδ'⟩, fun p hp hpW q hq hpq => ?_, fun w hw Φ P hB hprot => ?_⟩
  · obtain ⟨z, hz, rfl⟩ := mem_Wd hp hpW
    have hpq' : dist (logPoint z) q < δ' := hpq
    obtain ⟨n1, n2, n3⟩ := H5 z hz q hq hpq'.le
    obtain ⟨-, n5⟩ := lg_spec hq n1 n2
    rw [← n5, Wd_log]
    have h1 := (Complex.abs_re_le_norm (z - lg q)).trans n3
    rw [Complex.sub_re, abs_sub_comm] at h1
    linarith [abs_sub_abs_le_abs_sub (lg q).re z.re, hz.2]
  have hok := single_ok hk.1 hl hr hw
  have hrd := ok_ready hok
  have hP := prob_chordal hk hrd
  set μ := chordal k w with hμ
  obtain ⟨T, hT⟩ := H2 hB.zp
  choose σ' x hx Hx using fun n σ => Hr n hB σ
  -- the exceptional sets
  have p1 : ∀ s, P s → μ {c | CloseToBank Φ s 0 (A + g + 1) d δ c} ≤ ENNReal.ofReal (θ / 8) := fun s hs => by
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ {c | CloseToBank Φ s 0 (A + g + 1) d δ c})]
    refine ENNReal.ofReal_le_ofReal ((measureReal_mono fun c hc => ?_).trans (H1 w s 0 Φ hw (hprot s hs) hB.zp).le)
    exact close_mono (min_le_left _ _) hc
  have p2 : ∀ j : ℕ, μ {c | shiftC (T j) c ∉ K} ≤ ENNReal.ofReal (θ / (4 * (N + 1))) := fun j => by
    have h1 := H3 _ (single_wdil (Real.exp_pos (-T j)) hw)
    have h2 := N61_1.chordal_wdil' hk.1 hw.1 (Real.exp_pos (-T j))
    have h3 : Measurable fun c : Curve => c.map (dilation (Real.exp (-T j))) :=
      N8_1Fin.measurable_dil (Real.exp_pos _).ne'
    rw [h2, map_measureReal_apply h3 hK.1.compl] at h1
    have h4 : μ {c | shiftC (T j) c ∉ K} =
        ENNReal.ofReal (μ.real ((fun c : Curve => c.map (dilation (Real.exp (-T j)))) ⁻¹' Kᶜ)) :=
      (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    rw [h4]
    exact ENNReal.ofReal_le_ofReal h1.le
  have p3 : ∀ (n : ℕ) (σ : Side), μ {c | enters c (ball (x n σ) (η n))} ≤ ENNReal.ofReal (θ / 8 / 2 / 2 ^ n) :=
      fun n σ => by
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ {c | enters c (ball (x n σ) (η n))})]
    exact ENNReal.ofReal_le_ofReal ((H4 w hok _ _ (hx n σ) _ (hη n)).trans (hCη n))
  have p4 : ∀ σ : Side, μ (⋃ n : ℕ, {c | enters c (ball (x n σ) (η n))}) ≤ ENNReal.ofReal (θ / 8) := fun σ => by
    refine (measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum fun n => p3 n σ).trans ?_)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) (summable_geometric_two' _), tsum_geometric_two']
  have p5 : μ (⋃ j ∈ Finset.range N, {c | shiftC (T j) c ∉ K}) ≤ ENNReal.ofReal (θ / 4) := by
    refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun j _ => p2 j).trans ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg N)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have p6 : ∀ s : Side, μ {c | P s ∧ CloseToBank Φ s 0 (A + g + 1) d δ c} ≤ ENNReal.ofReal (θ / 8) := fun s => by
    by_cases hs : P s
    · exact (measure_mono fun c hc => hc.2).trans (p1 s hs)
    · rw [show {c | P s ∧ CloseToBank Φ s 0 (A + g + 1) d δ c} = ∅ from
        eq_empty_of_forall_notMem fun c hc => hs hc.1, measure_empty]
      exact zero_le
  set E1 := fun s : Side => {c | P s ∧ CloseToBank Φ s 0 (A + g + 1) d δ c} with hE1
  set E2 := ⋃ j ∈ Finset.range N, {c | shiftC (T j) c ∉ K} with hE2
  set E3 := fun σ : Side => ⋃ n : ℕ, {c | enters c (ball (x n σ) (η n))} with hE3
  calc μ {c | Calm A g (Φ ∘ c.rep) ∧ Occ (Φ ∘ c.rep) (Pat ⟨ρ, rr, δ'⟩ A (fun s => ¬ P s) (bks Φ P))}
      ≤ μ ((E1 .left ∪ E1 .right) ∪ (E2 ∪ (E3 .left ∪ E3 .right))) := by
        refine measure_mono_ae ?_
        filter_upwards [N4_5I.C3a k w hk hrd hok.legal] with c hgood
        rintro ⟨⟨hup, hdn⟩, s, u, t, hsu, hut, hW, hpat⟩
        by_contra hn
        have hn' : ∀ A' : Set Curve, A' ⊆ (E1 .left ∪ E1 .right) ∪ (E2 ∪ (E3 .left ∪ E3 .right)) → c ∉ A' :=
          fun A' h1 h2 => hn (h1 h2)
        have n1 : ∀ s, c ∉ E1 s := by
          rintro (_ | _)
          · exact hn' _ (subset_union_left.trans subset_union_left)
          · exact hn' _ (subset_union_right.trans subset_union_left)
        have n2 : c ∉ E2 := hn' _ (subset_union_left.trans subset_union_right)
        have n3 : ∀ s, c ∉ E3 s := by
          rintro (_ | _)
          · exact hn' _ ((subset_union_left.trans subset_union_right).trans subset_union_right)
          · exact hn' _ ((subset_union_right.trans subset_union_right).trans subset_union_right)
        have hhc : halfChord c := ⟨hgood.2.1, hgood.2.2.1, hgood.2.2.2.1⟩
        have hc : Ok Φ P d δ A g c := ⟨hhc, fun s hs h => n1 s ⟨hs, h⟩,
          fun s t hst h => N10_8Fin.not_low_high (by linarith) (hup s t hst h),
          fun s t hst h => N10_8Fin.not_high_low (by linarith) (hdn s t hst h)⟩
        have hj : ∀ j < N, shiftC (T j) c ∈ K := fun j hj => by
          by_contra h
          exact n2 (mem_iUnion₂.2 ⟨j, Finset.mem_range.2 hj, h⟩)
        rcases hpat with ⟨hW', n, h1, h2⟩ | ⟨y, ⟨s', hs', hy⟩, h1⟩ | ⟨σ, -, n, h1⟩
        · exact absurd (Hρ n hB hc hT hj s u t hsu hut hW hW' h1) (not_le.2 h2)
        · obtain ⟨z, hz, ez⟩ := mem_Wd (hB.zp.maps (rep_mem hhc.2.2 s)) hW
          have hyc : y ∈ closure half := by
            obtain ⟨v, hv, rfl⟩ := hy
            exact hB.zp.maps (N5_2Fin.ray_closure_half s' hv)
          have h1' : dist (Φ (c.rep s)) y < δ' := h1
          obtain ⟨m1, m2, m3⟩ := H5 z hz y hyc (by rw [← ez]; exact h1'.le)
          obtain ⟨v, hv, rfl⟩ := hy
          have h3 := no_close hδd' hd1 hB hc hs' (t := s) ⟨hz.1, by linarith [hz.2]⟩ ez
            (N10_4Fin.lg_bankLog hB.zp hv m1 m2)
          linarith
        · exact n3 σ (mem_iUnion.2 ⟨n, Hx n σ hc s hW h1⟩)
    _ ≤ (ENNReal.ofReal (θ / 8) + ENNReal.ofReal (θ / 8)) +
        (ENNReal.ofReal (θ / 4) + (ENNReal.ofReal (θ / 8) + ENNReal.ofReal (θ / 8))) := by
        refine (measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans (add_le_add (p6 _) (p6 _))) ?_)
        exact (measure_union_le _ _).trans (add_le_add p5 ((measure_union_le _ _).trans (add_le_add (p4 _) (p4 _))))
    _ = ENNReal.ofReal (3 * θ / 4) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring
    _ ≤ ENNReal.ofReal θ := ENNReal.ofReal_le_ofReal (by linarith)

end IGBlueprint.Lib.N10_9Fin
