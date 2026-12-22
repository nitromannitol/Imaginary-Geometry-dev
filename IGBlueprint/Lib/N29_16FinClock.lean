import IGBlueprint.Lib.N29_12FinGraph
import IGBlueprint.Lib.N1_1Stop

/-!
# Node 29.16: a canonical clock for a path

`clk α t` is the total intrinsic clock of the initial arc of `α` up to `t`. It depends only on the
arc. For a path which is simple near every positive time it is continuous, increasing and bounded.
A path is canonical (`Can`) when this clock is `T t / (1 + t)`. Every path has a canonical change of
clock (`exists_canon`), and canonical paths with the same initial arcs are equal (`canon_unique`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped unitInterval

namespace IGBlueprint.Lib.N29_16Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_12Fin
open IGBlueprint.Lib.N1_1 (Lc)

variable {α β : ℝ → ℂ}

def clk (α : ℝ → ℂ) (t : ℝ) : ℝ := Lc (arc α 0 t)

theorem Lc_le_two (c : Curve) : Lc c ≤ 2 := by
  show Curve.clock c.rep 1 ≤ 2
  rw [N6_2.clock_eq_tsum]
  exact ((N6_2.clock_summable c.rep 1).tsum_le_tsum (N6_2.clockTerm_le c.rep 1)
    summable_geometric_two).trans tsum_geometric_two.le

theorem locArc_scale {B : ℝ} (hB : 0 < B) {q : ℝ} (h : LocArc α (B * q)) :
    LocArc (fun s => α (B * s)) q := by
  have h1 : Fol (fun s => α (B * s)) α (q - 1) (q + 1) (fun s => B * s) :=
    ⟨by fun_prop, fun a _ b _ hab => mul_lt_mul_of_pos_left hab hB, fun _ _ => rfl⟩
  exact locArc_of_germ (germ_of_fol h1 ⟨by linarith, by linarith⟩) h

/-- The clock on an interval. -/
theorem clk_scale (hc : Continuous α) (hl : ∀ s > 0, LocArc α s) {B : ℝ} (hB : 0 < B) :
    0 < clk α B ∧ ∃ E : I ≃o I, ∀ a : I, clk α (B * a) = E a * clk α B := by
  set γ : ℝ → ℂ := fun s => α (B * s) with hγ
  have hcγ : Continuous γ := hc.comp (continuous_const.mul continuous_id)
  have hlγ : ∀ q ∈ Ioo (0 : ℝ) 1, LocArc γ q := fun q hq => locArc_scale hB (hl _ (mul_pos hB hq.1))
  have harc : ∀ b : ℝ, arc γ 0 b = arc α 0 (B * b) := fun b => by
    refine N17_2Chart.ofFun_congr fun q => ?_
    show pt (α (B * (0 + (b - 0) * q))) = pt (α (0 + (B * b - 0) * q))
    congr 2; ring
  have h1 : arc γ 0 1 = arc α 0 B := by rw [harc, mul_one]
  obtain ⟨E, hE⟩ := part_arc hcγ.continuousOn hlγ
  refine ⟨?_, E, fun a => ?_⟩
  · refine lt_of_le_of_ne (N1_1.Lc_nonneg _) fun h0 => ?_
    rw [show clk α B = Lc (arc γ 0 1) by rw [h1]; rfl] at h0
    have hm := arc_moves zero_lt_one hcγ.continuousOn hlγ
    obtain ⟨E', -, -, -, -, hrun⟩ := N30_1RawClock.exists_raw_clock hm
    rw [← arc_eq zero_le_one hcγ.continuousOn] at hrun
    have hconst : ∀ u : I, (arc γ 0 1).run u = (arc γ 0 1).rep 0 := fun u => by
      rw [N1_2.run_eq_rep]; exact N6_2.const_of_clock_one h0.symm u
    obtain ⟨x, -, hx⟩ := hm 0 1 zero_lt_one
    exact hx (((hrun x).symm.trans (hconst _)).trans ((hconst _).symm.trans (hrun 0)))
  · have h2 := hE 0 a a.2.1
    rw [N1_2.orderIso_zero] at h2
    show Lc (arc α 0 (B * a)) = _ * Lc (arc α 0 B)
    rw [← harc, ← h1]
    refine Eq.trans (congrArg Lc h2.symm) ?_
    exact N1_1.Lc_part _ (E a).2

theorem clk_zero (hc : Continuous α) (hl : ∀ s > 0, LocArc α s) : clk α 0 = 0 := by
  obtain ⟨-, E, hE⟩ := clk_scale hc hl one_pos
  have := hE 0
  rw [N1_2.orderIso_zero] at this
  simpa using this

theorem clk_strictMono (hc : Continuous α) (hl : ∀ s > 0, LocArc α s) :
    StrictMonoOn (clk α) (Ici 0) := fun s hs t _ hst => by
  have ht : 0 < t := lt_of_le_of_lt hs hst
  obtain ⟨h0, E, hE⟩ := clk_scale hc hl ht
  let a : I := ⟨s / t, div_nonneg hs ht.le, (div_le_one ht).2 hst.le⟩
  have h1 := hE a
  rw [show t * (a : ℝ) = s from mul_div_cancel₀ _ ht.ne'] at h1
  have h2 : E a < E 1 := E.strictMono (show s / t < 1 from (div_lt_one ht).2 hst)
  rw [N1_2.orderIso_one] at h2
  rw [h1]
  exact mul_lt_of_lt_one_left h0 h2

theorem clk_continuous (hc : Continuous α) (hl : ∀ s > 0, LocArc α s) :
    Continuous fun t => clk α (max t 0) := by
  refine continuous_iff_continuousAt.2 fun t => ?_
  set B := max t 0 + 1 with hBd
  have hB : 0 < B := by positivity
  obtain ⟨-, E, hE⟩ := clk_scale hc hl hB
  have h1 : Continuous fun s : ℝ => ((E (projIcc 0 1 zero_le_one (max s 0 / B)) : I) : ℝ) * clk α B := by
    have := E.continuous
    fun_prop
  refine h1.continuousAt.congr ?_
  filter_upwards [Iio_mem_nhds (show t < B by linarith [le_max_left t 0])] with s hs
  have hm : max s 0 / B ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one hB).2 (max_le (le_of_lt hs) hB.le)⟩
  rw [← hE, projIcc_of_mem _ hm, mul_div_cancel₀ _ hB.ne']

/-! ### Change of clock -/

theorem arc_change {τ : ℝ ≃o ℝ} (hc : Continuous α) (h0 : τ 0 = 0) {t : ℝ} (ht : 0 ≤ t) :
    arc (α ∘ τ) 0 t = arc α 0 (τ t) := by
  rcases ht.lt_or_eq with ht | rfl
  · have h1 : Fol (α ∘ τ) α 0 t τ :=
      ⟨τ.continuous.continuousOn, τ.strictMono.strictMonoOn _, fun _ _ => rfl⟩
    have h2 := arc_of_fol ht (hc.comp τ.continuous).continuousOn hc.continuousOn h1
    rwa [h0] at h2
  · rw [h0]
    refine N17_2Chart.ofFun_congr fun q => ?_
    simp [h0]

theorem locArc_change {τ : ℝ ≃o ℝ} {s : ℝ} (h : LocArc α (τ s)) : LocArc (α ∘ τ) s := by
  have h1 : Fol (α ∘ τ) α (s - 1) (s + 1) τ :=
    ⟨τ.continuous.continuousOn, τ.strictMono.strictMonoOn _, fun _ _ => rfl⟩
  exact locArc_of_germ (germ_of_fol h1 ⟨by linarith, by linarith⟩) h

/-- The path runs with its canonical clock. -/
def Can (α : ℝ → ℂ) : Prop := ∀ t ≥ 0, clk α t * (1 + t) = 2 * clk α 1 * t

theorem exists_canon (hc : Continuous α) (hl : ∀ s > 0, LocArc α s) :
    ∃ τ : ℝ ≃o ℝ, (∀ t ≤ 0, τ t = t) ∧ Can (α ∘ τ) := by
  have hm := clk_strictMono hc hl
  have h0 := clk_zero hc hl
  have hbd : BddAbove (clk α '' Ici 0) := ⟨2, by rintro _ ⟨t, -, rfl⟩; exact Lc_le_two _⟩
  set T := sSup (clk α '' Ici 0) with hT
  have hlt : ∀ t ≥ 0, clk α t < T := fun t ht =>
    (hm ht (show (0 : ℝ) ≤ t + 1 by linarith) (by linarith)).trans_le
      (le_csSup hbd ⟨t + 1, show (0 : ℝ) ≤ t + 1 by linarith, rfl⟩)
  have hT0 : 0 < T := by have := hlt 0 le_rfl; rwa [h0] at this
  have hnn : ∀ t ≥ 0, 0 ≤ clk α t := fun t _ => N1_1.Lc_nonneg _
  let N : ℝ → ℝ := fun t => min t 0 + clk α (max t 0) / (T - clk α (max t 0))
  have hN1 : ∀ t ≤ 0, N t = t := fun t ht => by
    simp only [N, min_eq_left ht, max_eq_right ht, h0]; simp
  have hN2 : ∀ t ≥ 0, N t = clk α t / (T - clk α t) := fun t ht => by
    simp only [N, min_eq_right ht, max_eq_left ht, zero_add]
  have hNc : Continuous N := by
    have h1 := clk_continuous hc hl
    exact (continuous_id.min continuous_const).add (h1.div (continuous_const.sub h1) fun t =>
      (sub_pos.2 (hlt _ (le_max_right t 0))).ne')
  have hpos : StrictMonoOn N (Ici 0) := fun s hs t ht hst => by
    rw [hN2 s hs, hN2 t ht, div_lt_div_iff₀ (sub_pos.2 (hlt s hs)) (sub_pos.2 (hlt t ht))]
    have := hm hs ht hst
    nlinarith
  have hNm : StrictMono N := by
    have hneg : StrictMonoOn N (Iic 0) := fun s hs t ht hst => by rwa [hN1 s hs, hN1 t ht]
    exact hneg.Iic_union_Ici hpos
  have hNs : Function.Surjective N := by
    refine hNc.surjective (tendsto_atTop_atTop_of_monotone hNm.monotone fun K => ?_)
      (tendsto_atBot_atBot_of_monotone hNm.monotone fun K =>
        ⟨min K 0, (hN1 _ (min_le_right _ _)).le.trans (min_le_left _ _)⟩)
    set K' := max K 0
    have hK : 0 ≤ K' := le_max_right _ _
    have h1 : T * K' / (1 + K') < T := by
      rw [div_lt_iff₀ (by linarith)]; nlinarith
    obtain ⟨_, ⟨t, ht, rfl⟩, h2⟩ := exists_lt_of_lt_csSup (⟨_, 0, self_mem_Ici, rfl⟩ : (clk α '' Ici 0).Nonempty) h1
    refine ⟨t, (le_max_left K 0).trans ?_⟩
    rw [hN2 t ht, le_div_iff₀ (sub_pos.2 (hlt t ht))]
    rw [div_lt_iff₀ (by linarith)] at h2
    nlinarith
  let e : ℝ ≃o ℝ := hNm.orderIsoOfSurjective N hNs
  have he : ∀ t, e t = N t := fun _ => rfl
  have hs0 : ∀ t ≤ 0, e.symm t = t := fun t ht => by
    rw [OrderIso.symm_apply_eq, he, hN1 t ht]
  refine ⟨e.symm, hs0, ?_⟩
  have key : ∀ t ≥ 0, clk (α ∘ e.symm) t * (1 + t) = T * t := fun t ht => by
    have h1 : 0 ≤ e.symm t := by rw [← hs0 0 le_rfl]; exact e.symm.monotone ht
    have h2 : clk (α ∘ e.symm) t = clk α (e.symm t) := congrArg Lc (arc_change hc (hs0 0 le_rfl) ht)
    have h3 : N (e.symm t) = t := e.apply_symm_apply t
    rw [hN2 _ h1, div_eq_iff (sub_pos.2 (hlt _ h1)).ne'] at h3
    rw [h2]; linear_combination h3
  intro t ht
  have h1 := key 1 zero_le_one
  rw [key t ht]; linear_combination (-t) * h1

/-- **Canonical paths with the same initial arcs are equal.** -/
theorem canon_unique (hα : Continuous α) (hαl : ∀ s > 0, LocArc α s) (hβ : Continuous β)
    (hβl : ∀ s > 0, LocArc β s) (h1 : Can α) (h2 : Can β)
    (h : arc α 0 '' Ici 0 = arc β 0 '' Ici 0) : ∀ t ≥ 0, α t = β t := by
  have hle : ∀ {α β : ℝ → ℂ}, Continuous β → (∀ s > 0, LocArc β s) → Can α → Can β →
      arc α 0 '' Ici 0 ⊆ arc β 0 '' Ici 0 → clk α 1 ≤ clk β 1 := by
    intro α β hβ hβl h1 h2 h
    have hb : 0 < clk β 1 := (clk_scale hβ hβl one_pos).1
    by_contra hlt
    rw [not_le] at hlt
    set a := clk α 1
    set b := clk β 1
    -- a time where the clock of `α` exceeds `2 b`
    set t := b / (a - b) + 1
    have hab : 0 < a - b := by linarith
    have ht : 0 ≤ t := by positivity
    obtain ⟨s, hs, hst⟩ := h ⟨t, ht, rfl⟩
    have e1 : clk α t = clk β s := congrArg Lc hst.symm
    have e2 := h1 t ht
    have e3 := h2 s hs
    have hs' : (0 : ℝ) ≤ s := hs
    have e4 : clk β s < 2 * b := by
      by_contra h5
      rw [not_lt] at h5
      nlinarith
    rw [e1] at e2
    have e5 : 2 * a * t < 2 * b * (1 + t) := by rw [← e2]; nlinarith
    have e6 : (a - b) * t = b + (a - b) := by simp only [t]; field_simp
    nlinarith
  have hT : clk α 1 = clk β 1 := le_antisymm (hle hβ hβl h1 h2 h.subset) (hle hα hαl h2 h1 h.superset)
  have hb : 0 < clk β 1 := (clk_scale hβ hβl one_pos).1
  have harc : ∀ t ≥ 0, arc α 0 t = arc β 0 t := fun t ht => by
    obtain ⟨s, hs, hst⟩ := h.subset ⟨t, ht, rfl⟩
    have hs' : (0 : ℝ) ≤ s := hs
    have ht' : (0 : ℝ) ≤ t := ht
    have e1 : clk α t = clk β s := congrArg Lc hst.symm
    have e2 := h1 t ht
    have e3 := h2 s hs
    rw [e1, hT] at e2
    have e4 : 2 * clk β 1 * (t * (1 + s) - s * (1 + t)) = 0 := by linear_combination (1 + t) * e3 - (1 + s) * e2
    have e5 : t * (1 + s) - s * (1 + t) = 0 := (mul_eq_zero.1 e4).resolve_left (by positivity)
    have : t = s := by linarith
    rw [this]; rw [this] at hst; exact hst.symm
  have hpos : ∀ t > 0, α t = β t ∧ α 0 = β 0 := fun t ht => by
    obtain ⟨ς, a1, a2, a3⟩ := fol_of_arcs ht ht hα.continuousOn (fun q hq => hαl q hq.1)
      hβ.continuousOn (fun q hq => hβl q hq.1) (harc t ht.le)
    have b1 := a3.pos t ⟨ht.le, le_rfl⟩
    have b2 := a3.pos 0 ⟨le_rfl, ht.le⟩
    rw [a2] at b1; rw [a1] at b2
    exact ⟨b1.symm, b2.symm⟩
  intro t ht
  rcases (show (0 : ℝ) ≤ t from ht).lt_or_eq with h3 | rfl
  · exact (hpos t h3).1
  · exact (hpos 1 one_pos).2

/-- It is enough to test the clock at rational times. -/
theorem can_of_rat (hc : Continuous α) (hl : ∀ s > 0, LocArc α s)
    (h : ∀ q : ℚ, 0 ≤ (q : ℝ) → clk α q * (1 + q) = 2 * clk α 1 * q) : Can α := by
  have h1 := clk_continuous hc hl
  have h2 : (fun t : ℝ => clk α (max t 0) * (1 + max t 0)) = fun t => 2 * clk α 1 * max t 0 := by
    refine Rat.denseRange_cast.equalizer (by fun_prop) (by fun_prop) (funext fun q => ?_)
    have := h (max q 0) (by push_cast; exact le_max_right _ _)
    push_cast at this
    exact this
  intro t ht
  have h3 := congrFun h2 t
  simpa only [max_eq_left (show (0 : ℝ) ≤ t from ht)] using h3

end IGBlueprint.Lib.N29_16Fin
