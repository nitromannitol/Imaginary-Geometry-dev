import IGBlueprint.Lib.N47_4FinPai
import IGBlueprint.Lib.N47_4FinCel

/-!
# Node 47.4: the last cell of a late band against the last cell of the limit

`Near`: the chart of the last cell of the limit factors through the one of a late band off a small half-disc, the change of the chart is close to the identity, and
the lifts agree. `Lat.nearby`: this is true for all late bands.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N47_4Fin

open IGBlueprint IGBlueprint.Lib

variable {K : ℝ} {w : Word} {u : ℂ} {Z : BankPair} {X : Curve} {Y : ℕ → BankPair} {X' : ℕ → Curve} {τ : ℕ → Sph} {V : ℕ → Region}

/-- The last cell `T'` of the band `y` with the data `Q` is close to the cell with the data `R`. -/
structure Near (K : ℝ) (w : Word) (u : ℂ) (y : BankPair) (t : Sph) (R : RoundCell) (T' : Chamber) (Q : RoundCell) (r m : ℝ) : Prop where
  mem : T' ∈ y.disks
  leave : T'.leave = t
  valid : Q.valid K w u y T'
  tail : Tail R Q u (chg R.f Q.f) r
  fac : ∀ z ∈ Ann r, R.f (pt z) = Q.f (pt (chg R.f Q.f z))
  lt : r < m
  turn : ∀ z ∈ Ann m, ∀ v ∈ Ann m, z ≠ v → chg R.f Q.f z ≠ chg R.f Q.f v ∧
    R.turn z v = Q.turn (chg R.f Q.f z) (chg R.f Q.f v) + (quo (chg R.f Q.f) z v).arg
  near : ∀ z ∈ Ann m, ∀ v ∈ Ann m, z ≠ v → ‖quo (chg R.f Q.f) z v - 1‖ ≤ 1 / 2
  pt : ∀ z ∈ Ann m, ‖chg R.f Q.f z - z‖ ≤ ‖z‖ / 4

/-- Two lifts of the divided differences which agree at one pair agree. -/
theorem pair_uniq {F : ℂ → ℂ} {L L' : ℂ → ℂ → ℝ} (h : PairLift (closure H) F L) (h' : PairLift (closure H) F L') {x y : ℂ} (hx : x ∈ closure H)
    (hy : y ∈ closure H) (hxy : x ≠ y) (e : L x y = L' x y) {z v : ℂ} (hz : z ∈ closure H) (hv : v ∈ closure H) (hzv : z ≠ v) : L z v = L' z v := by
  have h2 := N47_2FinLaw.pair_const h h' hz hv hzv hx hy hxy
  linarith

/-- **The last cells of late bands are close to the last cell of the limit.** -/
theorem Lat.nearby (L : Lat K w u Z X Y X' τ V) {T : Chamber} (hT : T ∈ Z.disks) (hTl : T.leave = IGBlueprint.pt 0) {R : RoundCell} (hR : R.valid K w u Z T)
    (hS : Strong R u Z) {m : ℝ} (hm : 0 < m) : ∀ᶠ n in atTop, ∃ T' Q r, Near K w u (Y n) (τ n) R T' Q r m := by
  have hu := L.lim.hu
  obtain ⟨hf, ⟨z₀, hz₀, h1, e₀⟩, ⟨hRt, -⟩, -⟩ := hR
  -- one rate
  have hk : ∀ k : ℕ, (0 : ℝ) < 1 / (k + 2) ∧ (1 : ℝ) / (k + 2) < 1 := fun k => by
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    exact ⟨by positivity, by rw [div_lt_one (by positivity)]; linarith⟩
  obtain ⟨κ, hκ, hev⟩ := exists_rate fun k : ℕ => L.stage hT hTl hf hz₀ h1 e₀ (hk k).1 (hk k).2
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  let ρ : ℕ → ℝ := fun n => 1 / (κ (n + N) + 2)
  have hρ : Tendsto ρ atTop (𝓝 0) := by
    have h2 : Tendsto (fun k : ℕ => (1 : ℝ) / (k + 2)) atTop (𝓝 0) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
      refine this.congr fun k => ?_
      simp only [Function.comp_apply]; push_cast; ring
    exact h2.comp (hκ.comp (tendsto_add_atTop_nat N))
  have hst : ∀ n, (∀ z ∈ closure H, R.f (IGBlueprint.pt z) ∈ V (n + N) → ‖z‖ ≤ ρ n) ∧ ∃ T' Q, At K w u (Y (n + N)) T R.f (τ (n + N)) z₀ (ρ n) T' Q :=
    fun n => hN (n + N) (Nat.le_add_left _ _)
  have hVf := fun n => (hst n).1
  choose T' Q A using fun n => (hst n).2
  let φ : ℕ → ℂ → ℂ := fun n => chg R.f (Q n).f
  have hF : Fac (localCoord (toOut u ∘ R.f)) (fun n => localCoord ((Q n).chart u)) φ ρ (fun n => (Q n).turn) z₀ :=
    { cont := L.lim.chart_cont hT hf
      inj := L.lim.chart_inj hT hf
      hol := L.lim.chart_hol hT hf
      holG := fun n => (L.band _).chart_hol (A n).mem (A n).valid.1
      injG := fun n => (L.band _).chart_inj (A n).mem (A n).valid.1
      tr := fun n => (A n).tr
      lim := hρ
      mem := hz₀
      one := h1
      keep := fun n => (A n).keep
      fac := fun n z hz => congrArg (fun x => value (toOut u x)) ((A n).fac z hz)
      lift := fun n => (A n).valid.2.2.1.1 }
  obtain ⟨t, ht, v, hv, x₀, hx₀, y₀, hy₀, hxy, p1, p2, p3⟩ := L.lim.first_pins hT hTl hf
  obtain ⟨q, hq⟩ := L.lim.esc .left
  have ray0 : ∀ {s : Side} {x : ℝ}, x ∈ s.ray → x ≠ 0 := fun {s x} hx e => by
    have h2 : 0 < s.sign * x := hx
    rw [e, mul_zero] at h2; exact lt_irrefl _ h2
  have hsm : ∀ {x : ℝ}, x ≠ 0 → ∀ᶠ n in atTop, ρ n < |x| := fun hx => hρ.eventually (gt_mem_nhds (abs_pos.2 hx))
  have e1 := hS .left t ht v hv x₀ hx₀ y₀ hy₀ p1 p2 p3 q hq
  have hc : ∀ᶠ n in atTop, (Q n).turn (φ n x₀) (φ n y₀) = R.turn x₀ y₀ := by
    filter_upwards [hsm (ray0 hx₀), hsm (ray0 hy₀)] with n a1 a2
    have := L.pin hT hf (hVf n) (A n) ht hv hx₀ hy₀ a1 a2 p1 p2 p3 hq
    rw [e1] at this
    linarith
  obtain ⟨Lt, hLt, hconv⟩ := hF.exists_turn (ray0 hx₀) (ray0 hy₀) hxy hc
  have hxy' : (x₀ : ℂ) ≠ y₀ := fun e => hxy (Complex.ofReal_injective e)
  have hsame : ∀ z ∈ closure H, ∀ v ∈ closure H, z ≠ v → R.turn z v = Lt z v := fun z hz v hv hzv => by
    refine pair_uniq hRt hLt (N47_2FinLaw.real_cl x₀) (N47_2FinLaw.real_cl y₀) hxy' ?_ hz hv hzv
    obtain ⟨n, h2, h3⟩ := ((hF.turn_real hconv (lt_min (abs_pos.2 (ray0 hx₀)) (abs_pos.2 (ray0 hy₀)) |> half_pos)).and hc).exists
    have h4 : ∀ {a : ℝ}, 0 < a → a / 2 < a := fun h => half_lt_self h
    have h5 := lt_min (abs_pos.2 (ray0 hx₀)) (abs_pos.2 (ray0 hy₀))
    rw [h2.2 x₀ y₀ ((h4 h5).trans_le (min_le_left _ _)) ((h4 h5).trans_le (min_le_right _ _)) hxy, h3]
  have hTail : ∀ n, Tail R (Q n) u (φ n) (ρ n) := fun n =>
    ⟨(A n).tr.pos, (A n).tr, fun x hx y hy e => hf.1.2 hx hy (N64_6Fin.out_injective hu e), fun z hz => congrArg (toOut u) ((A n).fac z hz), (A n).ray⟩
  -- closeness
  set m' := min m (1 / 2) with hm'
  have hm0 : 0 < m' := lt_min hm one_half_pos
  have hz₀A : z₀ ∈ Ann m' := ⟨subset_closure hz₀, by rw [h1]; exact (min_le_right _ _).trans_lt (by norm_num)⟩
  have hz₀0 : z₀ ≠ 0 := fun e => by rw [e, norm_zero] at h1; exact zero_ne_one h1
  have hpt := Trans.near_pt (fun n => (A n).tr) hρ hz₀ h1 (fun n => (A n).keep) (subset_closure hz₀) hz₀0
  have hev' : ∀ᶠ n in atTop, ∃ T' Q r, Near K w u (Y (n + N)) (τ (n + N)) R T' Q r m := by
    filter_upwards [hconv m hm, hF.near hm one_half_pos, Trans.near (fun n => (A n).tr) hρ hz₀ h1 (fun n => (A n).keep) hm0 (show 0 < m' / 16 by linarith),
      Metric.tendsto_nhds.1 hpt (m' / 8) (by linarith)] with n b1 b2 b3 b4
    refine ⟨T' n, Q n, ρ n, (A n).mem, (A n).leave, (A n).valid, hTail n, (A n).fac, b1.1, fun z hz v hv hzv => ?_, b2.2, fun z hz => ?_⟩
    · rw [hsame z hz.1 v hv.1 hzv]; exact b1.2 z hz v hv hzv
    · have hzm : m' < ‖z‖ := (min_le_left _ _).trans_lt hz.2
      have c1 := b3.2 z₀ (subset_closure hz₀) z hz.1 hz₀A.2.le hzm.le
      rw [dist_eq_norm] at b4
      have c2 : ‖φ n z - z‖ ≤ ‖φ n z - φ n z₀ - (z - z₀)‖ + ‖φ n z₀ - z₀‖ := by
        have := norm_add_le (φ n z - φ n z₀ - (z - z₀)) (φ n z₀ - z₀)
        rwa [show φ n z - φ n z₀ - (z - z₀) + (φ n z₀ - z₀) = φ n z - z by ring] at this
      have c3 : ‖z - z₀‖ ≤ ‖z‖ + 1 := by rw [← h1]; exact norm_sub_le _ _
      have c4 : m' ≤ 1 / 2 := min_le_right _ _
      have c5 : m' / 16 * ‖z - z₀‖ ≤ m' / 16 * (‖z‖ + 1) := mul_le_mul_of_nonneg_left c3 (by linarith)
      have c6 : m' / 16 * ‖z‖ ≤ 1 / 16 * ‖z‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg z)
      show ‖φ n z - z‖ ≤ ‖z‖ / 4
      have c7 : ‖φ n z₀ - z₀‖ < m' / 8 := b4
      nlinarith
  obtain ⟨M, hM⟩ := eventually_atTop.1 hev'
  refine eventually_atTop.2 ⟨M + N, fun n hn => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = k + N := ⟨n - N, by omega⟩
  exact hM k (by omega)

end IGBlueprint.Lib.N47_4Fin
