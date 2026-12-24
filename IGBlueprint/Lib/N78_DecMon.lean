import IGBlueprint.Lib.N78_DecLin

/-! Node 78.1, the true marks: the sets of angles in `receiverSet` and in `HeightAt` are unions of rational intervals which are certified by a
strictly monotone function on the rational points (`receiver_iff`, `height_iff`). -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N78_Dec
open IGBlueprint.E3 IGBlueprint.E3.Datum

/-- `q` is strictly monotone on the rational points of `(c, d)`, up (`true`) or down. -/
def Cert (dir : Bool) (c d : ℝ) (q : ℚ → ℝ) : Prop :=
  ∀ a b : ℚ, c < a → a < b → (b : ℝ) < d → if dir then q a < q b else q b < q a

theorem ext_up {c d : ℝ} {q : ℚ → ℝ} (hq : ∀ a b : ℚ, c < a → a < b → (b : ℝ) < d → q a < q b) :
    ∃ τ : ℝ → ℝ, StrictMonoOn τ (Ioo c d) ∧ ∀ y ∈ Ioo c d,
      (∃ a b : ℚ, (a : ℝ) ∈ Ioo c d ∧ (b : ℝ) ∈ Ioo c d ∧ q a ≤ τ y ∧ τ y ≤ q b) ∧
      ∃ u : ℕ → ℚ, (∀ n, (u n : ℝ) ∈ Ioo c d) ∧ Tendsto (fun n => (u n : ℝ)) atTop (𝓝 y) ∧ Tendsto (fun n => q (u n)) atTop (𝓝 (τ y)) := by
  set τ : ℝ → ℝ := fun y => sSup (q '' {a : ℚ | c < a ∧ (a : ℝ) < y}) with hτ
  have hub : ∀ {y : ℝ} {b : ℚ}, y ≤ b → (b : ℝ) < d → ∀ v ∈ q '' {a : ℚ | c < a ∧ (a : ℝ) < y}, v ≤ q b := by
    rintro y b hyb hb _ ⟨a, ⟨ha1, ha2⟩, rfl⟩
    exact (hq a b ha1 (by exact_mod_cast ha2.trans_le hyb) hb).le
  have hle : ∀ {y : ℝ} {b : ℚ}, c < y → y ≤ b → (b : ℝ) < d → τ y ≤ q b := by
    intro y b hy hyb hb
    obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn hy
    exact csSup_le ⟨_, a, ⟨ha1, ha2⟩, rfl⟩ (hub hyb hb)
  have hge : ∀ {y : ℝ} {a : ℚ}, y < d → c < a → (a : ℝ) < y → q a ≤ τ y := by
    intro y a hy ha1 ha2
    obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn hy
    exact le_csSup ⟨q b, hub hb1.le hb2⟩ ⟨a, ⟨ha1, ha2⟩, rfl⟩
  refine ⟨τ, ?_, fun y hy => ⟨?_, ?_⟩⟩
  · intro y hy z hz hyz
    obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn hyz
    obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn ha2
    calc τ y ≤ q a := hle hy.1 ha1.le (ha2.trans hz.2)
      _ < q b := hq a b (hy.1.trans ha1) (by exact_mod_cast hb1) (hb2.trans hz.2)
      _ ≤ τ z := hge hz.2 (hy.1.trans (ha1.trans hb1)) hb2
  · obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn hy.1
    obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn hy.2
    exact ⟨a, b, ⟨ha1, ha2.trans hy.2⟩, ⟨hy.1.trans hb1, hb2⟩, hge hy.2 ha1 ha2, hle hy.1 hb1.le hb2⟩
  · have h1 : ∀ n : ℕ, ∃ a : ℚ, max c (y - 1 / (n + 1)) < a ∧ (a : ℝ) < y := fun n =>
      exists_rat_btwn (max_lt hy.1 (by have : (0 : ℝ) < 1 / (n + 1) := by positivity
                                       linarith))
    choose u hu1 hu2 using h1
    have hut : Tendsto (fun n => (u n : ℝ)) atTop (𝓝 y) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun n : ℕ => y - 1 / ((n : ℝ) + 1)) (h := fun _ => y) ?_ tendsto_const_nhds
        (fun n => (le_max_right _ _).trans (hu1 n).le) (fun n => (hu2 n).le)
      have := (tendsto_const_nhds (x := y)).sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      rwa [sub_zero] at this
    refine ⟨u, fun n => ⟨(le_max_left _ _).trans_lt (hu1 n), (hu2 n).trans hy.2⟩, hut, ?_⟩
    refine tendsto_order.2 ⟨fun v hv => ?_, fun v hv => ?_⟩
    · obtain ⟨a₀, ha₀, haq⟩ : ∃ a₀, a₀ ∈ q '' {a : ℚ | c < a ∧ (a : ℝ) < y} ∧ v < a₀ := by
        obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn hy.1
        exact exists_lt_of_lt_csSup ⟨_, a, ⟨ha1, ha2⟩, rfl⟩ hv
      obtain ⟨a, ⟨ha1, ha2⟩, rfl⟩ := ha₀
      filter_upwards [hut.eventually (lt_mem_nhds ha2)] with n hn
      exact haq.trans (hq a (u n) ha1 (by exact_mod_cast hn) ((hu2 n).trans hy.2))
    · exact Eventually.of_forall fun n => (hge hy.2 ((le_max_left _ _).trans_lt (hu1 n)) (hu2 n)).trans_lt hv

/-- A strictly monotone function on the rational points extends to all points, with the limits along rational points as values. -/
theorem ext_mono {dir : Bool} {c d : ℝ} {q : ℚ → ℝ} (hq : Cert dir c d q) :
    ∃ τ : ℝ → ℝ, (if dir then StrictMonoOn τ (Ioo c d) else StrictAntiOn τ (Ioo c d)) ∧ ∀ y ∈ Ioo c d,
      (∃ a b : ℚ, (a : ℝ) ∈ Ioo c d ∧ (b : ℝ) ∈ Ioo c d ∧ q a ≤ τ y ∧ τ y ≤ q b) ∧
      ∃ u : ℕ → ℚ, (∀ n, (u n : ℝ) ∈ Ioo c d) ∧ Tendsto (fun n => (u n : ℝ)) atTop (𝓝 y) ∧ Tendsto (fun n => q (u n)) atTop (𝓝 (τ y)) := by
  cases dir
  · obtain ⟨τ, h1, h2⟩ := ext_up (c := -d) (d := -c) (q := fun a => q (-a)) (by
      intro a b ha hab hb
      have := hq (-b) (-a) (by push_cast; linarith) (by linarith) (by push_cast; linarith)
      simpa using this)
    refine ⟨fun y => τ (-y), ?_, fun y hy => ?_⟩
    · show StrictAntiOn _ _
      intro y hy z hz hyz
      exact h1 ⟨by linarith [hz.2], by linarith [hz.1]⟩ ⟨by linarith [hy.2], by linarith [hy.1]⟩ (neg_lt_neg hyz)
    · obtain ⟨⟨a, b, ha, hb, h3, h4⟩, u, hu1, hu2, hu3⟩ := h2 (-y) ⟨by linarith [hy.2], by linarith [hy.1]⟩
      refine ⟨⟨-a, -b, ?_, ?_, h3, h4⟩, fun n => -u n, fun n => ?_, ?_, hu3⟩
      · push_cast; exact ⟨by linarith [ha.2], by linarith [ha.1]⟩
      · push_cast; exact ⟨by linarith [hb.2], by linarith [hb.1]⟩
      · push_cast; exact ⟨by linarith [(hu1 n).2], by linarith [(hu1 n).1]⟩
      · have := hu2.neg
        rw [neg_neg] at this
        exact this.congr fun n => by push_cast; rfl
  · obtain ⟨τ, h1, h2⟩ := ext_up (c := c) (d := d) (q := q) (fun a b ha hab hb => by simpa using hq a b ha hab hb)
    exact ⟨τ, h1, h2⟩

theorem cert_of_mono {dir : Bool} {c d : ℝ} {τ : ℝ → ℝ} (h : if dir then StrictMonoOn τ (Ioo c d) else StrictAntiOn τ (Ioo c d)) :
    Cert dir c d fun a => τ a := by
  intro a b ha hab hb
  have hab' : (a : ℝ) < b := by exact_mod_cast hab
  cases dir
  · exact h ⟨ha, hab'.trans hb⟩ ⟨ha.trans hab', hb⟩ hab'
  · exact h ⟨ha, hab'.trans hb⟩ ⟨ha.trans hab', hb⟩ hab'

theorem mono_sub {dir : Bool} {c d c' d' : ℝ} (hc : c ≤ c') (hd : d' ≤ d) {τ : ℝ → ℝ}
    (h : if dir then StrictMonoOn τ (Ioo c d) else StrictAntiOn τ (Ioo c d)) : if dir then StrictMonoOn τ (Ioo c' d') else StrictAntiOn τ (Ioo c' d') := by
  cases dir
  · exact StrictAntiOn.mono h (Ioo_subset_Ioo hc hd)
  · exact StrictMonoOn.mono h (Ioo_subset_Ioo hc hd)

section
variable {e : Exp} {m : Curve × Curve}

theorem edge_cont' (h : Fine e m) : Continuous (edge e m) := edge_cont (disk_spec h)

/-- Points of the edge near `x` are not on the part `K` of the line, if the point at `x` is not. -/
theorem stay (h : Fine e m) (j : Bool) {K : Set ℝ} (hK : IsCompact K) {x : ℝ} (hx : edge e m x ∉ (lineOf m j).run '' K) :
    ∃ δ > 0, ∀ y ∈ Ioo (x - δ) (x + δ), edge e m y ∉ (lineOf m j).run '' K := by
  have ho : IsOpen {y | edge e m y ∉ (lineOf m j).run '' K} :=
    (hK.image (run_cont _)).isClosed.isOpen_compl.preimage (edge_cont' h)
  obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 ho x hx
  exact ⟨δ, hδ, fun y hy => hb (by rw [Real.ball_eq_Ioo]; exact hy)⟩

/-- The certificate that `(c, d)` shows the arc of `j`, in the direction `dir`. -/
def RunBit (e : Exp) (m : Curve × Curve) (dir j : Bool) (c d : ℝ) : Prop :=
  ∃ q : ℚ → ℝ, Cert dir c d q ∧ ∀ a : ℚ, c < a → (a : ℝ) < d → q a ∈ e.arc j ∧ (lineOf m j).run (q a) = edge e m a

/-- **`receiverSet` is a union of certified rational intervals.** -/
theorem receiver_iff (h : Fine e m) (j : Bool) (x : ℝ) :
    x ∈ receiverSet e m j ↔ ∃ c d : ℚ, (c : ℝ) < x ∧ x < d ∧ RunBit e m (!e.side false) j c d := by
  have hruns : (if e.side false then RunsDown e m j x else RunsUp e m j x) ↔ ∃ ε > 0, ∃ τ : ℝ → ℝ,
      (if (!e.side false) then StrictMonoOn τ (Ioo (x - ε) (x + ε)) else StrictAntiOn τ (Ioo (x - ε) (x + ε))) ∧
      ∀ y ∈ Ioo (x - ε) (x + ε), τ y ∈ Ico (0 : ℝ) 1 ∧ (lineOf m j).run (τ y) = edge e m y := by
    cases e.side false <;> exact Iff.rfl
  constructor
  · rintro ⟨⟨s, hs, hsx⟩, hr⟩
    obtain ⟨ε, hε, τ, hτ, hτe⟩ := hruns.1 hr
    have hK : IsCompact (Icc (0 : ℝ) 1 \ e.arc j) := isCompact_Icc.diff isOpen_Ioo
    have hx : edge e m x ∉ (lineOf m j).run '' (Icc (0 : ℝ) 1 \ e.arc j) := by
      rintro ⟨t, ht, he⟩
      have h1 : t ∈ (lineOf m j).times ((lineOf m j).run s) := ⟨ht.1, he.trans hsx.symm⟩
      rw [h.once j s hs] at h1
      exact ht.2 (h1 ▸ hs)
    obtain ⟨δ, hδ, hδs⟩ := stay h j hK hx
    obtain ⟨c, hc1, hc2⟩ := exists_rat_btwn (max_lt (show x - ε < x by linarith) (show x - δ < x by linarith))
    obtain ⟨d, hd1, hd2⟩ := exists_rat_btwn (lt_min (show x < x + ε by linarith) (show x < x + δ by linarith))
    refine ⟨c, d, hc2, hd1, fun a => τ a, cert_of_mono (mono_sub ((le_max_left _ _).trans hc1.le) (hd2.le.trans (min_le_left _ _)) hτ), fun a ha hb => ?_⟩
    have h1 : (a : ℝ) ∈ Ioo (x - ε) (x + ε) := ⟨((le_max_left _ _).trans_lt hc1).trans ha, hb.trans (hd2.trans_le (min_le_left _ _))⟩
    have h2 : (a : ℝ) ∈ Ioo (x - δ) (x + δ) := ⟨((le_max_right _ _).trans_lt hc1).trans ha, hb.trans (hd2.trans_le (min_le_right _ _))⟩
    refine ⟨?_, (hτe a h1).2⟩
    by_contra hcon
    exact hδs a h2 ⟨τ a, ⟨⟨(hτe a h1).1.1, (hτe a h1).1.2.le⟩, hcon⟩, (hτe a h1).2⟩
  · rintro ⟨c, d, hc, hd, q, hq, hqe⟩
    obtain ⟨τ, hτ, hτe⟩ := ext_mono hq
    have key : ∀ y ∈ Ioo (c : ℝ) d, τ y ∈ e.arc j ∧ (lineOf m j).run (τ y) = edge e m y := by
      intro y hy
      obtain ⟨⟨a, b, ha, hb, h1, h2⟩, u, hu1, hu2, hu3⟩ := hτe y hy
      refine ⟨⟨(hqe a ha.1 ha.2).1.1.trans_le h1, h2.trans_lt (hqe b hb.1 hb.2).1.2⟩, ?_⟩
      refine tendsto_nhds_unique (((run_cont _).tendsto _).comp hu3) ((((edge_cont' h).tendsto y).comp hu2).congr fun n => ?_)
      exact ((hqe (u n) (hu1 n).1 (hu1 n).2).2).symm
    refine ⟨⟨τ x, (key x ⟨hc, hd⟩).1, (key x ⟨hc, hd⟩).2⟩, hruns.2 ⟨min (x - c) (d - x), lt_min (by linarith) (by linarith), τ, ?_, fun y hy => ?_⟩⟩
    · exact mono_sub (by linarith [min_le_left (x - (c : ℝ)) (d - x)]) (by linarith [min_le_right (x - (c : ℝ)) (d - x)]) hτ
    · have h1 : y ∈ Ioo (c : ℝ) d := ⟨by linarith [min_le_left (x - (c : ℝ)) (d - x), hy.1], by linarith [min_le_right (x - (c : ℝ)) (d - x), hy.2]⟩
      have h2 := h.arc j (key y h1).1
      exact ⟨⟨h2.1.le, h2.2⟩, (key y h1).2⟩

/-- The value of the datum along line `j` in the direction `dir`, `k` turns up. -/
def hval (p : PairParameters) (dir j : Bool) (k : ℤ) : ℝ := (if dir then leftValue p else rightValue p) - colour p j - (k : ℝ) * p.r

/-- The certificate for a height on `(c, d)`. -/
def LogBit (e : Exp) (m : Curve × Curve) (dir j : Bool) (k : ℤ) (c d : ℝ) : Prop :=
  ∃ q : ℚ → ℝ, Cert dir c d q ∧ ∀ a : ℚ, c < a → (a : ℝ) < d → q a ∈ Ico (0 : ℝ) 1 ∧ edge e m a ≠ pole ∧
    edgeLog e m a = lineLift e m j (q a) + (k : ℂ) * (fullTurn : ℂ) * Complex.I

theorem heightAt_dir (p : PairParameters) (x v : ℝ) : HeightAt p e m x v ↔ ∃ dir j : Bool, ∃ k : ℤ, ∃ ε > 0, ∃ τ : ℝ → ℝ,
    (∀ y ∈ Ioo (x - ε) (x + ε), τ y ∈ Ico (0 : ℝ) 1 ∧ edgeLog e m y = lineLift e m j (τ y) + (k : ℂ) * (fullTurn : ℂ) * Complex.I) ∧
    (if dir then StrictMonoOn τ (Ioo (x - ε) (x + ε)) else StrictAntiOn τ (Ioo (x - ε) (x + ε))) ∧ v = hval p dir j k := by
  constructor
  · rintro ⟨j, k, ε, hε, τ, h1, ⟨h2, h3⟩ | ⟨h2, h3⟩⟩
    · exact ⟨true, j, k, ε, hε, τ, h1, h2, h3⟩
    · exact ⟨false, j, k, ε, hε, τ, h1, h2, h3⟩
  · rintro ⟨dir, j, k, ε, hε, τ, h1, h2, h3⟩
    cases dir
    · exact ⟨j, k, ε, hε, τ, h1, Or.inr ⟨h2, h3⟩⟩
    · exact ⟨j, k, ε, hε, τ, h1, Or.inl ⟨h2, h3⟩⟩

theorem exp_turn (z : ℂ) (k : ℤ) : Complex.exp (z + (k : ℂ) * (fullTurn : ℂ) * Complex.I) = Complex.exp z := by
  rw [Complex.exp_eq_exp_iff_exists_int]
  exact ⟨k, by unfold fullTurn; push_cast; ring⟩

/-- An equation between the logarithms gives an equation between the points. -/
theorem run_of_log (h : Fine e m) (hs : Seen e m) {j : Bool} {k : ℤ} {y t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) (hy : edge e m y ≠ pole)
    (he : edgeLog e m y = lineLift e m j t + (k : ℂ) * (fullTurn : ℂ) * Complex.I) : (lineOf m j).run t = edge e m y := by
  refine value_inj (h.ne_pole j ht) hy ?_
  rw [← exp_edgeLog h hy, he, exp_turn, (lift_spec h hs j).2.1 t ht]

/-- Where a height is certified, the edge is not at the pole. -/
theorem no_pole (h : Fine e m) (hs : Seen e m) {dir j : Bool} {k : ℤ} {c d : ℝ} {τ : ℝ → ℝ}
    (h1 : ∀ y ∈ Ioo c d, τ y ∈ Ico (0 : ℝ) 1 ∧ edgeLog e m y = lineLift e m j (τ y) + (k : ℂ) * (fullTurn : ℂ) * Complex.I)
    (h2 : if dir then StrictMonoOn τ (Ioo c d) else StrictAntiOn τ (Ioo c d)) : ∀ y ∈ Ioo c d, edge e m y ≠ pole := by
  intro y hy hp
  have ht := (h1 y hy).1
  have hn : edge e m y ∉ (lineOf m j).run '' Icc 0 (τ y) := by
    rintro ⟨t, ht', he⟩
    exact h.ne_pole j ⟨ht'.1, ht'.2.trans_lt ht.2⟩ (he.trans hp)
  obtain ⟨δ, hδ, hδs⟩ := stay h j isCompact_Icc hn
  have key : ∀ z ∈ Ioo c d, z ∈ Ioo (y - δ) (y + δ) → edge e m z ≠ pole → ¬ τ z ≤ τ y := fun z hz hzd hzp hle =>
    hδs z hzd ⟨τ z, ⟨(h1 z hz).1.1, hle⟩, run_of_log h hs (h1 z hz).1 hzp (h1 z hz).2⟩
  cases dir
  · obtain ⟨z, hz, hzp⟩ := pole_dense h (disk_spec h) (lt_min (show y < d from hy.2) (show y < y + δ by linarith))
    have hz' : z ∈ Ioo c d := ⟨hy.1.trans hz.1, hz.2.trans_le (min_le_left _ _)⟩
    exact key z hz' ⟨by linarith [hz.1], hz.2.trans_le (min_le_right _ _)⟩ hzp (StrictAntiOn.antitoneOn h2 hy hz' hz.1.le)
  · obtain ⟨z, hz, hzp⟩ := pole_dense h (disk_spec h) (max_lt (show c < y from hy.1) (show y - δ < y by linarith))
    have hz' : z ∈ Ioo c d := ⟨(le_max_left _ _).trans_lt hz.1, hz.2.trans hy.2⟩
    exact key z hz' ⟨(le_max_right _ _).trans_lt hz.1, by linarith [hz.2]⟩ hzp (StrictMonoOn.monotoneOn h2 hz' hy hz.2.le)

/-- **The sets of the heights are unions of certified rational intervals.** -/
theorem height_iff (h : Fine e m) (hs : Seen e m) (p : PairParameters) (x v : ℝ) :
    HeightAt p e m x v ↔ ∃ dir j : Bool, ∃ k : ℤ, ∃ c d : ℚ, (c : ℝ) < x ∧ x < d ∧ LogBit e m dir j k c d ∧ v = hval p dir j k := by
  rw [heightAt_dir]
  constructor
  · rintro ⟨dir, j, k, ε, hε, τ, h1, h2, h3⟩
    have hp := no_pole h hs h1 h2
    obtain ⟨c, hc1, hc2⟩ := exists_rat_btwn (show x - ε < x by linarith)
    obtain ⟨d, hd1, hd2⟩ := exists_rat_btwn (show x < x + ε by linarith)
    refine ⟨dir, j, k, c, d, hc2, hd1, ⟨fun a => τ a, cert_of_mono (mono_sub hc1.le hd2.le h2), fun a ha hb => ?_⟩, h3⟩
    have ha' : (a : ℝ) ∈ Ioo (x - ε) (x + ε) := ⟨hc1.trans ha, hb.trans hd2⟩
    exact ⟨(h1 a ha').1, hp a ha', (h1 a ha').2⟩
  · rintro ⟨dir, j, k, c, d, hc, hd, ⟨q, hq, hqe⟩, h3⟩
    obtain ⟨τ, hτ, hτe⟩ := ext_mono hq
    have key : ∀ y ∈ Ioo (c : ℝ) d, τ y ∈ Ico (0 : ℝ) 1 ∧ edgeLog e m y = lineLift e m j (τ y) + (k : ℂ) * (fullTurn : ℂ) * Complex.I := by
      intro y hy
      obtain ⟨⟨a, b, ha, hb, h1, h2⟩, u, hu1, hu2, hu3⟩ := hτe y hy
      have hm : τ y ∈ Ico (0 : ℝ) 1 := ⟨(hqe a ha.1 ha.2).1.1.trans h1, h2.trans_lt (hqe b hb.1 hb.2).1.2⟩
      refine ⟨hm, ?_⟩
      have hrun : (lineOf m j).run (τ y) = edge e m y := by
        refine tendsto_nhds_unique (((run_cont _).tendsto _).comp hu3) ((((edge_cont' h).tendsto y).comp hu2).congr fun n => ?_)
        obtain ⟨g1, g2, g3⟩ := hqe (u n) (hu1 n).1 (hu1 n).2
        exact (run_of_log h hs g1 g2 g3).symm
      have hyp : edge e m y ≠ pole := hrun ▸ h.ne_pole j hm
      have t1 : Tendsto (fun n => edgeLog e m (u n)) atTop (𝓝 (edgeLog e m y)) :=
        (edgeLog_cont h y hyp).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hu2, Eventually.of_forall fun n => (hqe (u n) (hu1 n).1 (hu1 n).2).2.1⟩)
      have t2 : Tendsto (fun n => lineLift e m j (q (u n)) + (k : ℂ) * (fullTurn : ℂ) * Complex.I) atTop
          (𝓝 (lineLift e m j (τ y) + (k : ℂ) * (fullTurn : ℂ) * Complex.I)) :=
        (((lift_spec h hs j).1 _ hm).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hu3, Eventually.of_forall fun n =>
          (hqe (u n) (hu1 n).1 (hu1 n).2).1⟩)).add tendsto_const_nhds
      exact tendsto_nhds_unique t1 (t2.congr fun n => ((hqe (u n) (hu1 n).1 (hu1 n).2).2.2).symm)
    refine ⟨dir, j, k, min (x - c) (d - x), lt_min (by linarith) (by linarith), τ, fun y hy => key y ?_, ?_, h3⟩
    · exact ⟨by linarith [min_le_left (x - (c : ℝ)) (d - x), hy.1], by linarith [min_le_right (x - (c : ℝ)) (d - x), hy.2]⟩
    · exact mono_sub (by linarith [min_le_left (x - (c : ℝ)) (d - x)]) (by linarith [min_le_right (x - (c : ℝ)) (d - x)]) hτ

end

end IGBlueprint.Lib.N78_Dec
