import IGBlueprint.Lib.N67_1FinTrn
import IGBlueprint.Lib.N67_1FinGo
import IGBlueprint.Lib.N67_1FinBnk

/-!
# Node 67.1: two walks which land together on the same side of their roots

`arc_ex`: the times of a common piece up to the exchange. `bank_in`, `bank_point`: the points of the walk on the bank side of the chart at a landing.
`read_side`: their heights. `same_turn`: if two walks land together on the same side of their roots, then the angles differ by the exchange only.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real ComplexConjugate ComplexOrder

namespace IGBlueprint.Lib.N67_1Fin

open IGBlueprint.Lib.N59_1Fin
open IGBlueprint.Lib.N27_4Fin (Plate)
open IGBlueprint.Lib.N59_2Fin (isOpen_uh LocalRead)
open IGBlueprint.Lib.N33_1Fin (exchange_pt)
open QuantumZipper (Hbar)

variable {A B S S' : Curve} {a b t v y r r' ρ k : ℝ} {σ : Side} {gA gB : HField} {fA fB : ℂ → ℂ} {θA θB : ℂ → ℝ}

/-- **The times of a common piece up to the exchange.** -/
theorem arc_ex (hA : A.Simple) (hB : B.Simple) (ha : 0 ≤ a) (hat : a < t) (ht : t ≤ 1) (hb : 0 ≤ b) (hbv : b < v) (hv : v ≤ 1)
    (h : A.part a t = (B.part b v).map exchange) : A.run a = exchange (B.run b) ∧ A.run t = exchange (B.run v) ∧
      (∀ s ∈ Ioo a t, ∃ s' ∈ Ioo b v, A.run s = exchange (B.run s')) ∧ ∀ s' ∈ Ioo b v, ∃ s ∈ Ioo a t, A.run s = exchange (B.run s') := by
  obtain ⟨κ, hκ⟩ := exists_xch hB
  have hB' := ex_simple hB
  have hb1 : b ∈ Icc (0 : ℝ) 1 := ⟨hb, hbv.le.trans hv⟩
  have hv1 : v ∈ Icc (0 : ℝ) 1 := ⟨hb.trans hbv.le, hv⟩
  have h' : A.part a t = (B.map exchange).part (κ b) (κ v) := h.trans (hκ.part hB hb hbv hv).symm
  have hbv' := hκ.mono hb1 hv1 hbv
  obtain ⟨h1, h2⟩ := arc_run h'
  rw [hκ.run b hb1] at h1; rw [hκ.run v hv1] at h2
  refine ⟨h1, h2, fun s hs => ?_, fun s' hs' => ?_⟩
  · obtain ⟨c, hc, h3, -, h4⟩ := arc_cut hB' hA (hκ.mem hb1).1 hbv' (hκ.mem hv1).2 ha hat ht h'.symm (c := s) ⟨hs.1.le, hs.2⟩
    have h5 := (h4 hs.1).1
    obtain ⟨s', hs', rfl⟩ := Param.surj hκ (t := c) ⟨(hκ.mem hb1).1.trans h5.le, hc.2.le.trans (hκ.mem hv1).2⟩
    exact ⟨s', ⟨(hκ.mono.lt_iff_lt hb1 hs').1 h5, (hκ.mono.lt_iff_lt hs' hv1).1 hc.2⟩, by rw [← h3, hκ.run s' hs']⟩
  · have hs1 : s' ∈ Icc (0 : ℝ) 1 := ⟨hb.trans hs'.1.le, hs'.2.le.trans hv⟩
    obtain ⟨c, hc, h3, -, h4⟩ := arc_cut hA hB' ha hat ht (hκ.mem hb1).1 hbv' (hκ.mem hv1).2 h' (c := κ s')
      ⟨(hκ.mono hb1 hs1 hs'.1).le, hκ.mono hs1 hv1 hs'.2⟩
    exact ⟨c, ⟨(h4 (hκ.mono hb1 hs1 hs'.1)).1, hc.2⟩, by rw [h3, hκ.run s' hs1]⟩

theorem half_ne {x : Sph} (h : x ∈ half) : x ≠ pole ∧ x ≠ pt 0 := by
  obtain ⟨z, hz, rfl⟩ := h
  exact ⟨OnePoint.coe_ne_infty _, fun h1 => h_ne hz (OnePoint.coe_injective h1)⟩

/-- **The closed sets agree close to `y`.** -/
theorem seen_ex (ha : 0 ≤ a) (hat : a ≤ t) (ht : t ≤ 1) (hb : 0 ≤ b) (hbv : b ≤ v) (hv : v ≤ 1) (h : A.part a t = (B.part b v).map exchange) {z : ℂ}
    (hz0 : z ≠ 0) (hfar : (pt z ∉ S.trace ∧ pt z ∉ A.run '' Icc 0 a) ∧ exchange (pt z) ∉ S'.trace ∧ exchange (pt z) ∉ B.run '' Icc 0 b) :
    z ∈ seen S A t ↔ -z⁻¹ ∈ seen S' B v := by
  obtain ⟨⟨n1, n2⟩, n3, n4⟩ := hfar
  rw [seen_iff (ha.trans hat) ht, seen_iff (hb.trans hbv) hv, ← exchange_pt hz0]
  have h1 := ex_image ha hat ht hb hbv hv h
  have h0 : pt z ∈ exchange '' (B.run '' Icc b v) ↔ exchange (pt z) ∈ B.run '' Icc b v :=
    ⟨by rintro ⟨w, hw, h2⟩; rwa [← h2, N3_2.exchange_exchange], fun h2 => ⟨_, h2, N3_2.exchange_exchange _⟩⟩
  rw [← Icc_union_Icc_eq_Icc ha hat, ← Icc_union_Icc_eq_Icc hb hbv, image_union, image_union, h1, mem_union, mem_union, h0]
  constructor
  · rintro (h2 | h2 | h2)
    · exact absurd h2 n1
    · exact absurd h2 n2
    · exact Or.inr (Or.inr h2)
  · rintro (h2 | h2 | h2)
    · exact absurd h2 n3
    · exact absurd h2 n4
    · exact Or.inr (Or.inr h2)

/-- The points on the bank side belong to the last piece of the walk. -/
theorem bank_in (hat : a ≤ t) (ha : 0 ≤ a) (ht : t ≤ 1) (tA : Tip r σ (seen S A t) y fA θA)
    (hfar : ∀ z ∈ ball (y : ℂ) ρ, pt z ∉ S.trace ∧ pt z ∉ A.run '' Icc 0 a) (hside : ∀ w : ℝ, (w : ℂ) ∈ ball (y : ℂ) ρ → 0 < σ.sign * (w - r))
    {x : ℝ} (hx : σ.sign * x < 0) (hb : fA x ∈ ball (y : ℂ) ρ) : ∃ s ∈ Ioc a t, pt (fA x) = A.run s := by
  have h1 : fA x ∈ seen S A t := by
    by_contra hn
    obtain ⟨h0, h2, h3⟩ := tA.free_real hn
    rw [real_of h2] at hb
    have h5 := hside _ hb
    rcases side_cases σ h0 with h4 | ⟨s, h4, h6⟩
    · exact absurd (show (0 : ℝ) < σ.sign * x from h4) (not_lt.2 hx.le)
    · have h7 := h3 s h4
      rw [h6] at h7; linarith
  rcases (seen_iff (ha.trans hat) ht).1 h1 with h2 | ⟨s, hs, h2⟩
  · exact absurd h2 (hfar _ hb).1
  · exact ⟨s, ⟨not_le.1 fun h3 => (hfar _ hb).2 ⟨s, ⟨hs.1, h3⟩, h2⟩, hs.2⟩, h2.symm⟩

/-- **A point of the walk on the bank side, close to the landing.** -/
theorem bank_point (hat : a ≤ t) (ha : 0 ≤ a) (ht : t ≤ 1) (hy : A.run t = realPt y) (tA : Tip r σ (seen S A t) y fA θA)
    (hfar : ∀ z ∈ ball (y : ℂ) ρ, pt z ∉ S.trace ∧ pt z ∉ A.run '' Icc 0 a) (hside : ∀ w : ℝ, (w : ℂ) ∈ ball (y : ℂ) ρ → 0 < σ.sign * (w - r))
    {δ : ℝ} (hδ : 0 < δ) (hb : ∀ x : ℝ, |x| < δ → fA x ∈ ball (y : ℂ) ρ) :
    ∃ x : ℝ, σ.sign * x < 0 ∧ |x| < δ ∧ ∃ s ∈ Ioo a t, pt (fA x) = A.run s := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = -σ.sign * (δ / 2) := ⟨_, rfl⟩
  have hin : ∀ w ∈ Ioo (c - δ / 2) (c + δ / 2), σ.sign * w < 0 ∧ |w| < δ := fun w hw => by
    cases σ <;> simp only [Side.sign] at hc ⊢ <;> refine ⟨by linarith [hw.1, hw.2], ?_⟩ <;> rw [abs_lt] <;> constructor <;> linarith [hw.1, hw.2]
  obtain ⟨x, hx, hne⟩ : ∃ x ∈ Ioo (c - δ / 2) (c + δ / 2), fA (x : ℝ) ≠ y := by
    by_contra hn
    push Not at hn
    have h2 := real_strict tA.plate (x := c) (δ := δ / 2) fun w hw => by
      rw [ball_real, abs_lt] at hw
      rw [hn w ⟨by linarith [hw.1], by linarith [hw.2]⟩, Complex.ofReal_im]
    have h4 : c ∈ Ioo (c - δ / 2) (c + δ / 2) := ⟨by linarith, by linarith⟩
    have h5 : c + δ / 4 ∈ Ioo (c - δ / 2) (c + δ / 2) := ⟨by linarith, by linarith⟩
    have h6 := h2 h4 h5 (by linarith)
    simp only [hn _ h4, hn _ h5] at h6
    exact lt_irrefl _ h6
  obtain ⟨h1, h2⟩ := hin x hx
  obtain ⟨s, hs, h3⟩ := bank_in hat ha ht tA hfar hside h1 (hb x h2)
  refine ⟨x, h1, h2, s, ⟨hs.1, lt_of_le_of_ne hs.2 fun h4 => hne (OnePoint.coe_injective ?_)⟩, h3⟩
  show pt (fA x) = pt y
  rw [h3, h4]; exact hy

/-- **The height at a point of a bank**, in the chart at the landing. -/
theorem read_side {g : HField} {f h Φ : ℂ → ℂ} {θ η ϕ : ℂ → ℝ} {u Y : ℝ} {Z : Set ℂ} (hc : CutBoth k g r σ S A a t u f θ h η Φ ϕ Z Y) (hf : Plate f θ)
    (hA : A.Simple) (h0 : 0 ≤ a) (ht : t ≤ 1) (hfin : ∀ s ∈ Ioc a t, A.run s ≠ pole) (hut : u ≤ t) {s : ℝ} (hs : s ∈ Ioo a u) {e : Side} {x : ℝ}
    (hx : x ∈ e.ray) (he : pt (f x) = A.run s) : ∃ ε > 0, LocalRead f θ x ε (chi k) g fun _ => e.sign * lam k := by
  have he' : f x = value (A.run s) := by rw [← he]; rfl
  have hbank : ∀ x : ℝ, x ∈ e.ray → h x = value (A.run s) → ReadAt k g h η x (e.sign * lam k) := fun x hx h1 => by
    cases e
    · have := hc.left s hs x (by have : (0 : ℝ) < -1 * x := hx; linarith) h1
      rwa [show Side.left.sign * lam k = -lam k by simp [Side.sign]]
    · have := hc.bank s hs x (by have : (0 : ℝ) < 1 * x := hx; linarith) h1
      rwa [show Side.right.sign * lam k = lam k by simp [Side.sign]]
  have hx0 : x ≠ 0 := fun h1 => by rw [h1] at hx; exact absurd (show (0 : ℝ) < e.sign * 0 from hx) (by simp)
  have hcx := hc.comp x (real_mem x)
  have hZ : Φ x ∉ Z := by
    intro h1
    obtain ⟨s₁, h2, h3⟩ := hc.image _ h1
    have hs' : s ∈ Ioc a t := ⟨hs.1, hs.2.le.trans hut⟩
    have hs₁ : s₁ ∈ Ioc a t := ⟨(hs.1.trans hs.2).trans_le h2.1, h2.2⟩
    have h4 : A.run s = A.run s₁ := by
      rw [← N17_2Chart.pt_value (hfin s hs'), ← N17_2Chart.pt_value (hfin s₁ hs₁), ← he', hcx, h3]
    have h5 := hA ⟨h0.trans hs'.1.le, hs'.2.trans ht⟩ ⟨h0.trans hs₁.1.le, hs₁.2.trans ht⟩ h4
    linarith [hs.2, h2.1]
  obtain ⟨h1, h2, h3⟩ := hc.tip.free_real hZ
  have hr : Φ x = ((Φ x).re : ℂ) := real_of h2
  have h4 : (Φ x).re ∈ e.ray := by have := h3 e hx; rwa [sub_zero] at this
  obtain ⟨ε, hε, hR⟩ := read_local hc.slit.plate (hbank _ h4 (by rw [← hr, ← hcx, he']))
  obtain ⟨δ, hδ, hb⟩ : ∃ δ > 0, ∀ z ∈ ball (x : ℂ) δ, z ∈ Hbar → Φ z ∉ Z := by
    have h5 := (hc.tip.plate.cont x (real_mem x)).tendsto.eventually (hc.tip.closed.isOpen_compl.mem_nhds hZ)
    obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_nhdsWithin_iff.1 h5)
    exact ⟨δ, hδ, fun z hz hz' => hb z hz hz'⟩
  have hO : Over f h (ball (x : ℂ) δ) := by
    refine ⟨isOpen_ball, fun z hz => ball_conj hz, fun z _ hz => ⟨Φ z, hc.tip.plate.up hz, (hc.comp z (H_sub hz)).symm⟩, fun v hv => ?_⟩
    rw [hc.comp v (real_mem v), real_of (hc.tip.free_real (hb v hv (real_mem v))).2.1]
    exact hc.slit.real_out _
  have hxU : (x : ℂ) ∈ ball (x : ℂ) δ := mem_ball_self hδ
  have hup : ∀ z ∈ H, trans f h z = Φ z := fun z hz => by
    rw [trans_up hz, hc.comp z (H_sub hz), inv_left hc.slit.plate (hc.tip.plate.up hz)]
  have := neBot_real x
  have hval : trans f h x = Φ x := by
    have h5 : Tendsto (trans f h) (𝓝[H] (x : ℂ)) (𝓝 (trans f h x)) :=
      (((trans_diff hf hc.slit.plate hO).differentiableAt (isOpen_ball.mem_nhds hxU)).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
    refine tendsto_nhds_unique h5 ((tendsto_real hc.tip.plate x).congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with z hz using (hup z hz).symm
  obtain ⟨n, hn, -, hT⟩ := trans_turn hf hc.slit.plate hO hxU
  have hn0 : (n : ℝ) * (2 * π) = 0 := by
    refine tendsto_nhds_unique hn ((hc.tip.flat x hx0 hZ).congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [hup z hz, hc.arg z hz]; ring
  obtain ⟨ε', hε', h6⟩ := hT (chi k) g ε (fun _ => e.sign * lam k) hε (by rw [hval]; exact hR)
  refine ⟨ε', hε', ?_⟩
  simpa only [hn0, mul_zero, sub_zero] using h6

end IGBlueprint.Lib.N67_1Fin
