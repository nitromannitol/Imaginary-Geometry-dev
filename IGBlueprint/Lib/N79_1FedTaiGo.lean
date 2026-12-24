import IGBlueprint.Lib.N65_4FinRay

/-!
# `follows_edge` of node 79.1, `TailStep`: a path which joins a ray stays on it

`run_on`: a path `X` on an open interval, with a common arc with the path `y` at one time. At each time a common incoming arc of `X` and `y` goes on, and
`y` leaves the compact pieces of `X` in the end. Then `X` runs along `y` up to the end of its interval.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N79_1Fed

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_4Fin (Germ)
open IGBlueprint.Lib.N28_2Fin (Co neg Fol LocArc)

/-- An increasing clock from the negative numbers to the interval `(a,t)`. -/
def clk (a t s : ℝ) : ℝ := a + (t - a) / (1 - s)

/-- The inverse clock. -/
def clkInv (a t r : ℝ) : ℝ := 1 - (t - a) / (r - a)

section Clock

variable {a t s r : ℝ}

theorem clk_mem (hat : a < t) (hs : s < 0) : clk a t s ∈ Ioo a t := by
  have h1 : 0 < 1 - s := by linarith
  have h2 : 0 < t - a := by linarith
  refine ⟨by unfold clk; linarith [div_pos h2 h1], ?_⟩
  have h3 : (t - a) / (1 - s) < t - a := (div_lt_iff₀ h1).2 (by nlinarith)
  unfold clk; linarith

theorem clkInv_neg (hr : r ∈ Ioo a t) : clkInv a t r < 0 := by
  have h1 : 0 < r - a := by linarith [hr.1]
  have h2 : 1 < (t - a) / (r - a) := (one_lt_div h1).2 (by linarith [hr.2])
  unfold clkInv; linarith

theorem clk_inv (hr : r ∈ Ioo a t) : clk a t (clkInv a t r) = r := by
  have h1 : r - a ≠ 0 := by linarith [hr.1]
  have h2 : t - a ≠ 0 := by linarith [hr.1, hr.2]
  unfold clk clkInv
  rw [sub_sub_cancel, div_div_eq_mul_div, mul_div_cancel_left₀ _ h2]; ring

theorem clk_mono (hat : a < t) : StrictMonoOn (clk a t) (Iio 0) := fun s hs u hu hsu => by
  have h1 : 0 < 1 - u := by linarith [mem_Iio.1 hu]
  have h2 : 0 < t - a := by linarith
  have := div_lt_div_of_pos_left h2 h1 (show 1 - u < 1 - s by linarith)
  unfold clk; linarith

theorem clkInv_mono (hat : a < t) : StrictMonoOn (clkInv a t) (Ioo a t) := fun r hr u hu hru => by
  have h1 : 0 < r - a := by linarith [hr.1]
  have h2 : 0 < t - a := by linarith
  have := div_lt_div_of_pos_left h2 h1 (show r - a < u - a by linarith)
  unfold clkInv; linarith

theorem clk_cont : ContinuousOn (clk a t) (Iio 0) := by
  unfold clk
  exact continuousOn_const.add (continuousOn_const.div (by fun_prop) fun s hs => by linarith [mem_Iio.1 hs])

theorem clkInv_cont : ContinuousOn (clkInv a t) (Ioo a t) := by
  unfold clkInv
  exact continuousOn_const.sub (continuousOn_const.div (by fun_prop) fun s hs => by linarith [hs.1])

end Clock

/-- A local arc in a new clock. -/
theorem locArc_comp {X : ℝ → ℂ} {φ : ℝ → ℝ} {S : Set ℝ} (hS : IsOpen S) (hc : ContinuousOn φ S) (hi : InjOn φ S) {s : ℝ} (hs : s ∈ S)
    (h : LocArc X (φ s)) : LocArc (fun r => X (φ r)) s := by
  obtain ⟨d, hd, h1, h2⟩ := h
  have h3 : ∀ᶠ r in 𝓝 s, φ r ∈ Icc (φ s - d) (φ s + d) ∧ r ∈ S :=
    ((hc.continuousAt (hS.mem_nhds hs)).eventually_mem (Icc_mem_nhds (by linarith) (by linarith))).and (hS.mem_nhds hs)
  obtain ⟨e, he, h4⟩ := Metric.nhds_basis_closedBall.mem_iff.1 h3
  rw [Real.closedBall_eq_Icc] at h4
  exact ⟨e, he, h1.comp (hc.mono fun r hr => (h4 hr).2) fun r hr => (h4 hr).1,
    fun r hr u hu e1 => hi (h4 hr).2 (h4 hu).2 (h2 (h4 hr).1 (h4 hu).1 e1)⟩

/-- A path and its reading in a new clock have a common arc on both sides. -/
theorem germ_comp {X : ℝ → ℂ} {φ : ℝ → ℝ} {S : Set ℝ} (hS : IsOpen S) (hc : ContinuousOn φ S) (hi : StrictMonoOn φ S) {s : ℝ} (hs : s ∈ S) :
    Germ (fun r => X (φ r)) X s (φ s) := by
  obtain ⟨e, he, h4⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hS.mem_nhds hs)
  rw [Real.closedBall_eq_Icc] at h4
  exact ⟨e, he, φ, rfl, hc.mono h4, hi.mono h4, fun _ _ => rfl⟩

/-- **A path which joins a ray stays on it**, up to the end of its interval. -/
theorem run_on {X y : ℝ → ℂ} {B : Set ℝ} {a t r₀ τ₀ : ℝ} (hr₀ : r₀ ∈ Ioo a t) (hB : ∀ b ∈ B, ∀ a ≤ b, a ∈ B) (oB : IsOpen B)
    (ax : ∀ r ∈ Ioo a t, LocArc X r) (ay : ∀ b ∈ B, LocArc y b)
    (stay : ∀ r r' : ℝ, a < r → r' < t → ∃ M ∈ B, ∀ τ ∈ B, M < τ → y τ ∉ X '' Icc r r')
    (keep : ∀ r ∈ Ioo a t, ∀ b ∈ B, X r = y b → Co (neg X) (neg y) (-r) (-b) → Co X y r b)
    (hg : Germ X y r₀ τ₀) (hτ₀ : τ₀ ∈ B) :
    ∃ f : ℝ → ℝ, StrictMonoOn f (Ico r₀ t) ∧ ContinuousOn f (Ico r₀ t) ∧ ∀ r ∈ Ico r₀ t, f r ∈ B ∧ y (f r) = X r := by
  have hat : a < t := hr₀.1.trans hr₀.2
  set φ := clk a t with hφ
  have hφc : ContinuousOn φ (Iio 0) := clk_cont
  have hφm : StrictMonoOn φ (Iio 0) := clk_mono hat
  have gφ : ∀ s < 0, Germ (fun r => X (φ r)) X s (φ s) := fun s hs => germ_comp isOpen_Iio hφc hφm hs
  set s := clkInv a t r₀ with hsd
  have hs : s < 0 := clkInv_neg hr₀
  have hφs : φ s = r₀ := clk_inv hr₀
  -- the first common arc
  have g0 : Germ (fun r => X (φ r)) y s τ₀ := (gφ s hs).trans (hφs.symm ▸ hg)
  obtain ⟨ε, hε, σ, hσ, hF⟩ := g0
  have hσc : ContinuousAt σ s := (hF.cont s ⟨by linarith, by linarith⟩).continuousAt (Icc_mem_nhds (by linarith) (by linarith))
  obtain ⟨u, ⟨hu1, hu2⟩, hu3⟩ : ∃ u, (σ u ∈ B ∧ u < min 0 (s + ε)) ∧ s < u := by
    have h1 : ∀ᶠ u in 𝓝[>] s, σ u ∈ B ∧ u < min 0 (s + ε) :=
      ((hσc.eventually_mem (oB.mem_nhds (hσ ▸ hτ₀))).and (Iio_mem_nhds (lt_min hs (by linarith)))).filter_mono nhdsWithin_le_nhds
    exact (h1.and self_mem_nhdsWithin).exists
  have hu0 : u < 0 := hu2.trans_le (min_le_left _ _)
  have hF' : Fol (fun r => X (φ r)) y s u σ := hF.mono' (by linarith) (hu2.le.trans (min_le_right _ _))
  -- the arcs up to each time
  have hgo : ∀ U ∈ Ico u 0, ∃ τ, EqOn τ σ (Icc s u) ∧ Fol (fun r => X (φ r)) y s U τ ∧ τ U ∈ B := fun U hU => by
    refine N65_4Fin.fol_go (A := Iio 0) (fun b hb a ha => ha.trans_lt hb) hB oB
      (fun r hr => locArc_comp isOpen_Iio hφc hφm.injOn hr (ax _ (clk_mem hat hr))) ay (fun V hV => ?_) (fun r hr b hb e hc => ?_)
      hF' hu3 hu1 hU.2 hU.1
    · obtain ⟨M, hM, h1⟩ := stay (φ s) (φ V) (clk_mem hat hs).1 (clk_mem hat hV).2
      refine ⟨M, hM, fun τ hτ hMτ => ?_⟩
      rintro ⟨r, hr, e⟩
      have hr0 : r < 0 := hr.2.trans_lt hV
      exact h1 τ hτ hMτ ⟨φ r, ⟨hφm.monotoneOn hs hr0 hr.1, hφm.monotoneOn hr0 hV hr.2⟩, e⟩
    · have g1 := gφ r hr
      exact g1.co.trans (keep (φ r) (clk_mem hat hr) b hb e (g1.co_neg.symm.trans hc))
  choose! T hT using hgo
  have huv : ∀ q ∈ Ico s 0, max q u ∈ Ico u 0 := fun q hq => ⟨le_max_right _ _, max_lt hq.2 hu0⟩
  set ρ : ℝ → ℝ := fun r => T (max r u) r with hρ
  have key : ∀ q ∈ Ico u 0, EqOn ρ (T q) (Icc s q) := fun q hq r hr => by
    have hr' : r ∈ Ico s 0 := ⟨hr.1, hr.2.trans_lt hq.2⟩
    obtain ⟨a1, a2, a3⟩ := hT _ (huv r hr')
    obtain ⟨b1, b2, b3⟩ := hT q hq
    refine N65_4Fin.fol_unique (fun p hp => ay _ (hB _ a3 _ (a2.maps ⟨hp.1, hp.2.trans (le_max_left _ _)⟩).2)) (a2.mono' le_rfl (le_max_left _ _))
      (b2.mono' le_rfl hr.2) ?_ ⟨hr.1, le_rfl⟩
    rw [a1 ⟨le_rfl, hu3.le⟩, b1 ⟨le_rfl, hu3.le⟩]
  have hfol : ∀ q ∈ Ico u 0, Fol (fun r => X (φ r)) y s q ρ := fun q hq => N65_4Fin.fol_congr (hT q hq).2.1 (key q hq)
  have hρB : ∀ q ∈ Ico s 0, ρ q ∈ B := fun q hq => by
    obtain ⟨-, a2, a3⟩ := hT _ (huv q hq)
    exact hB _ a3 _ (a2.maps ⟨hq.1, le_max_left _ _⟩).2
  have hρm : StrictMonoOn ρ (Ico s 0) := fun p hp q hq hpq =>
    (hfol _ (huv q hq)).mono ⟨hp.1, hpq.le.trans (le_max_left _ _)⟩ ⟨hq.1, le_max_left _ _⟩ hpq
  have hρc : ContinuousOn ρ (Ico s 0) := fun q hq => by
    obtain ⟨q', h1, h2⟩ := exists_between (huv q hq).2
    have h3 : q < q' := (le_max_left _ _).trans_lt h1
    refine ((hfol q' ⟨(le_max_right _ _).trans h1.le, h2⟩).cont q ⟨hq.1, h3.le⟩).mono_of_mem_nhdsWithin ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h3)] with p hp hpr using ⟨hp.1, hpr.le⟩
  have hmap : MapsTo (clkInv a t) (Ico r₀ t) (Ico s 0) := fun r hr => by
    have hr' : r ∈ Ioo a t := ⟨hr₀.1.trans_le hr.1, hr.2⟩
    exact ⟨(clkInv_mono hat).monotoneOn hr₀ hr' hr.1, clkInv_neg hr'⟩
  have hsub : Ico r₀ t ⊆ Ioo a t := fun r hr => ⟨hr₀.1.trans_le hr.1, hr.2⟩
  refine ⟨fun r => ρ (clkInv a t r), hρm.comp ((clkInv_mono hat).mono hsub) hmap, hρc.comp (clkInv_cont.mono hsub) hmap,
    fun r hr => ⟨hρB _ (hmap hr), ?_⟩⟩
  have h1 := (hfol _ (huv _ (hmap hr))).pos _ ⟨(hmap hr).1, le_max_left _ _⟩
  rw [h1]
  show X (clk a t (clkInv a t r)) = X r
  rw [clk_inv (hsub hr)]

end IGBlueprint.Lib.N79_1Fed
