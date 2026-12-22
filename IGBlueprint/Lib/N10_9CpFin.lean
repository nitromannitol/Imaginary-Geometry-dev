import IGBlueprint.Lib.N10_3FinK
import IGBlueprint.Lib.N10_8FinSym
import IGBlueprint.Lib.N9_4FinRdr

/-!
# Node 10.9: compact families of arcs

`Lps ρ`: the curves whose near loops are small, with the modulus `ρ`. `tv_bound`: their truncated variation
is bounded. `lps_osc`: their representatives have one modulus of continuity. `arcs_compact`: the arcs between
two level lines with a loop modulus are a compact family of simple curves.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real NNReal ENNReal Classical

namespace IGBlueprint.Lib.N10_9Fin

open IGBlueprint
open IGBlueprint.Lib.N4_3Rep (dn dn_pos term)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

local notation "I" => unitInterval

/-- The curves whose near loops are small. -/
def Lps (ρ : ℕ → ℝ) : Set Curve := {c | ∀ n : ℕ, ∀ s u t : I, s ≤ u → u ≤ t →
  dist (c.rep s) (c.rep t) < ρ n → dist (c.rep s) (c.rep u) ≤ 1 / ((n : ℝ) + 1)}

/-! ### The variation is bounded -/

/-- **The truncated variation is bounded, uniformly.** -/
theorem tv_bound {ρ : ℕ → ℝ} (hρ : ∀ n, 0 < ρ n) {δ : ℝ} (hδ : 0 < δ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ c ∈ Lps ρ, Curve.truncatedVariation c.rep 1 δ ≤ B := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < 2 / π * δ by positivity)
  obtain ⟨T, hTf, hT⟩ := Metric.totallyBounded_iff.1 (isCompact_univ (X := Sph)).totallyBounded (ρ n / 2)
    (half_pos (hρ n))
  refine ⟨hTf.toFinset.card * π, by positivity, fun c hc => ?_⟩
  rw [N4_3Rep.tv_eq]
  refine csSup_le (N4_3Rep.tvSet_nonempty _ _ _) ?_
  rintro _ ⟨m, u, hu, -, -, rfl⟩
  have hx : ∀ p : Sph, ∃ x ∈ T, dist p x < ρ n / 2 := fun p => by
    obtain ⟨x, hx, h⟩ := mem_iUnion₂.1 (hT (mem_univ p))
    exact ⟨x, hx, h⟩
  choose f hf hfd using hx
  let J := (Finset.range m).filter fun i => δ < sdist (c.rep (u i)) (c.rep (u (i + 1)))
  have hinj : ∀ i ∈ J, ∀ j ∈ J, i < j → f (c.rep (u i)) ≠ f (c.rep (u j)) := by
    intro i hi j hj hij e
    have h1 := (Finset.mem_filter.1 hi).2
    have h2 := CurveBorel.sdist_le_dist (c.rep (u i)) (c.rep (u (i + 1)))
    have h3 : dist (c.rep (u i)) (c.rep (u j)) < ρ n := by
      have a1 := dist_triangle_right (c.rep (u i)) (c.rep (u j)) (f (c.rep (u i)))
      have a2 := hfd (c.rep (u i))
      have a3 := hfd (c.rep (u j))
      rw [← e] at a3
      linarith
    have h4 := hc n _ _ _ (hu (Nat.le_succ i)) (hu (Nat.succ_le_of_lt hij)) h3
    have h5 : π / 2 * dist (c.rep (u i)) (c.rep (u (i + 1))) < δ := by
      calc _ < π / 2 * (2 / π * δ) := mul_lt_mul_of_pos_left (h4.trans_lt hn) (by positivity)
        _ = δ := by field_simp
    linarith
  have hcard : J.card ≤ hTf.toFinset.card := by
    refine Finset.card_le_card_of_injOn (fun i => f (c.rep (u i))) (fun i _ => hTf.mem_toFinset.2 (hf _)) ?_
    intro i hi j hj e
    rcases lt_trichotomy i j with h | h | h
    · exact absurd e (hinj i hi j hj h)
    · exact h
    · exact absurd e.symm (hinj j hj i hi h)
  calc ∑ i ∈ Finset.range m, max (sdist (c.rep (u i)) (c.rep (u (i + 1))) - δ) 0
      ≤ ∑ i ∈ Finset.range m, if δ < sdist (c.rep (u i)) (c.rep (u (i + 1))) then π else 0 := by
        refine Finset.sum_le_sum fun i _ => ?_
        split_ifs with h
        · exact max_le (by linarith [CurveBorel.sdist_le_pi (c.rep (u i)) (c.rep (u (i + 1)))]) Real.pi_pos.le
        · exact max_le (by linarith) le_rfl
    _ = J.card * π := by rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by gcongr

/-! ### A common modulus of continuity -/

theorem ratio_sub {v w B : ℝ} (h0 : 0 ≤ v) (h : v ≤ w) (hB : w ≤ B) :
    (w - v) / (1 + B) ^ 2 ≤ w / (1 + w) - v / (1 + v) := by
  have e : w / (1 + w) - v / (1 + v) = (w - v) / ((1 + w) * (1 + v)) := by
    have h1 : (1 + w) ≠ 0 := by linarith
    have h2 : (1 + v) ≠ 0 := by linarith
    field_simp
    ring
  rw [e]
  have h1 : 0 < 1 + w := by linarith
  have h2 : 0 < 1 + v := by linarith
  refine div_le_div_of_nonneg_left (by linarith) (by positivity) ?_
  nlinarith

/-- **One modulus of continuity.** -/
theorem lps_osc {ρ : ℕ → ℝ} (hρ : ∀ n, 0 < ρ n) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ c ∈ Lps ρ, ∀ s t : I, s ≤ t → (t : ℝ) - s < η → dist (c.rep s) (c.rep t) ≤ ε := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, dn n < ε / 2 := by
    have h := N4_3Rep.summable_dn.tendsto_atTop_zero
    exact (h.eventually (gt_mem_nhds (half_pos hε))).exists
  obtain ⟨B, hB0, hB⟩ := tv_bound hρ (dn_pos n)
  have hd := dn_pos n
  refine ⟨dn n * (ε / 2 / (1 + B) ^ 2), by positivity, fun c hc s t hst hlt => ?_⟩
  by_contra hgt
  push Not at hgt
  have h1 := N4_3Rep.tv_add_le c.rep hst hd
  have h2 := (hgt.trans_le (CurveBorel.dist_le_sdist _ _))
  have h3 : ε / 2 ≤ N4_3Rep.tv c.rep t n - N4_3Rep.tv c.rep s n := by
    have := le_max_left (sdist (c.rep s) (c.rep t) - dn n) 0
    show ε / 2 ≤ Curve.truncatedVariation c.rep t (dn n) - Curve.truncatedVariation c.rep s (dn n)
    linarith
  have h4 : N4_3Rep.tv c.rep t n ≤ B := (N4_3Rep.tv_mono c.rep (show t ≤ 1 from t.2.2) hd).trans (hB c hc)
  have h5 : 0 ≤ N4_3Rep.tv c.rep s n := N4_3Rep.tv_nonneg _ _ hd
  have h6 := ratio_sub h5 (by linarith) h4
  have h7 : term c.rep t n - term c.rep s n ≤ Curve.clock c.rep t - Curve.clock c.rep s := by
    have e := Summable.sum_add_tsum_compl (s := {n}) (N4_3Rep.summable_term c.rep t)
    have e' := Summable.sum_add_tsum_compl (s := {n}) (N4_3Rep.summable_term c.rep s)
    rw [Finset.sum_singleton] at e e'
    rw [N4_3Rep.clock_eq, N4_3Rep.clock_eq, ← e, ← e']
    have := Summable.tsum_le_tsum (fun i : ↑((↑({n} : Finset ℕ) : Set ℕ)ᶜ) => N4_3Rep.term_mono c.rep hst i.1)
      ((N4_3Rep.summable_term c.rep s).subtype _) ((N4_3Rep.summable_term c.rep t).subtype _)
    linarith
  have hspec : ∀ x : I, Curve.clock c.rep x = (x : ℝ) * Curve.clock c.rep 1 :=
    (Classical.epsilon_spec (N4_3Rep.hasRep c)).2
  have h8 : Curve.clock c.rep 1 ≤ 1 := by
    rw [N4_3Rep.clock_eq]
    refine (Summable.tsum_le_tsum (N4_3Rep.term_le c.rep 1) (N4_3Rep.summable_term c.rep 1) N4_3Rep.summable_dn).trans ?_
    have : ∑' n : ℕ, dn n = 1 := by
      unfold dn
      simp_rw [pow_succ]
      rw [tsum_mul_right, tsum_geometric_two]
      norm_num
    exact this.le
  rw [hspec t, hspec s, ← sub_mul] at h7
  have hst' : (0 : ℝ) ≤ t - s := sub_nonneg.2 hst
  have h9 : ((t : ℝ) - s) * Curve.clock c.rep 1 ≤ t - s := mul_le_of_le_one_right hst' h8
  have h10 : dn n * (ε / 2 / (1 + B) ^ 2) ≤ term c.rep t n - term c.rep s n := by
    show _ ≤ dn n * (N4_3Rep.tv c.rep t n / (1 + N4_3Rep.tv c.rep t n)) - dn n * (N4_3Rep.tv c.rep s n / (1 + N4_3Rep.tv c.rep s n))
    rw [← mul_sub]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ h6) hd.le
    gcongr
  linarith

/-- The raw curves with a given modulus of continuity are a compact set. -/
theorem compact_mod (η : ℕ → ℝ) (hη : ∀ m, 0 < η m) : IsCompact {p : RawCurve | ∀ m : ℕ, ∀ s t : I,
    s ≤ t → (t : ℝ) - s < η m → dist (p s) (p t) ≤ 1 / ((m : ℝ) + 1)} := by
  set G : Set (I → Sph) := {g | ∀ m : ℕ, ∀ s t : I, s ≤ t → (t : ℝ) - s < η m → dist (g s) (g t) ≤ 1 / ((m : ℝ) + 1)}
    with hG
  have key : ∀ g ∈ G, ∀ ε > 0, ∃ m : ℕ, 1 / ((m : ℝ) + 1) < ε ∧ ∀ s t : I, dist s t < η m → dist (g s) (g t) < ε := by
    intro g hg ε hε
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    refine ⟨m, hm, fun s t h => ?_⟩
    rw [Subtype.dist_eq, Real.dist_eq] at h
    rcases le_total s t with h1 | h1
    · refine (hg m s t h1 ?_).trans_lt hm
      rw [abs_sub_comm] at h
      exact (le_abs_self _).trans_lt h
    · rw [dist_comm]
      exact (hg m t s h1 ((le_abs_self _).trans_lt h)).trans_lt hm
  refine ArzelaAscoli.isCompact_of_equicontinuous _ ?_ ?_
  · have e : (ContinuousMap.toFun '' {p : RawCurve | ∀ m : ℕ, ∀ s t : I,
        s ≤ t → (t : ℝ) - s < η m → dist (p s) (p t) ≤ 1 / ((m : ℝ) + 1)}) = G := by
      refine Subset.antisymm (by rintro _ ⟨p, hp, rfl⟩; exact hp) fun g hg => ?_
      refine ⟨⟨g, Metric.continuous_iff.2 fun t ε hε => ?_⟩, hg, rfl⟩
      obtain ⟨m, -, h⟩ := key g hg ε hε
      exact ⟨η m, hη m, fun s hs => h s t hs⟩
    rw [e]
    refine IsClosed.isCompact ?_
    simp only [hG, ofPred_forall]
    refine isClosed_iInter fun m => isClosed_iInter fun s => isClosed_iInter fun t => isClosed_iInter fun _ =>
      isClosed_iInter fun _ => ?_
    exact isClosed_le ((continuous_apply s).dist (continuous_apply t)) continuous_const
  · refine fun t => Metric.equicontinuousAt_iff_right.2 fun ε hε => ?_
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    refine Metric.eventually_nhds_iff.2 ⟨η m, hη m, fun s hs p => ?_⟩
    obtain ⟨p, hp⟩ := p
    rw [Subtype.dist_eq, Real.dist_eq] at hs
    show dist (p t) (p s) < ε
    rcases le_total s t with h1 | h1
    · rw [dist_comm]
      rw [abs_sub_comm] at hs
      exact (hp m s t h1 ((le_abs_self _).trans_lt hs)).trans_lt hm
    · exact (hp m t s h1 ((le_abs_self _).trans_lt hs)).trans_lt hm

/-! ### Closed conditions -/

/-- **The loop conditions are closed.** -/
theorem isClosed_lps (ρ : ℕ → ℝ) : IsClosed (Lps ρ) := by
  refine isClosed_of_closure_subset fun c hc => ?_
  obtain ⟨x, hx, hl⟩ := mem_closure_iff_seq_limit.1 hc
  obtain ⟨e, he⟩ := N9_4Fin.rep_close hl
  have hp : ∀ t : I, Tendsto (fun n => (x n).rep (e n t)) atTop (𝓝 (c.rep t)) := fun t =>
    Metric.tendsto_nhds.2 fun ε hε => (he ε hε).mono fun n hn => hn t
  intro n s u t hsu hut h
  refine le_of_tendsto ((hp s).dist (hp u)) ?_
  filter_upwards [((hp s).dist (hp t)).eventually (gt_mem_nhds h)] with i hi
  exact hx i n _ _ _ ((e i).monotone hsu) ((e i).monotone hut) hi

theorem isClosed_not_high (h : ℝ) : IsClosed {p : Sph | ¬ high h p} := by
  have e : {p : Sph | ¬ high h p} = N10_7Fin.lowC (Real.exp h) := Set.ext fun p => N10_8Fin.not_high
  rw [e]
  exact N10_7Fin.isClosed_lowC _

theorem isClosed_not_low (h : ℝ) : IsClosed {p : Sph | ¬ low h p} := by
  have e : {p : Sph | ¬ low h p} = exchange ⁻¹' {p : Sph | ¬ high (-h) p} := Set.ext fun p =>
    not_congr (by rw [N10_8Fin.high_exch, neg_neg])
  rw [e]
  exact (isClosed_not_high _).preimage N17_2Rev.continuous_exchange

theorem isClosed_band (h r : ℝ) : IsClosed (band h r) := (isClosed_not_high _).inter (isClosed_not_low _)

theorem isClosed_atLevel (h : ℝ) : IsClosed (atLevel h) := (isClosed_not_high _).inter (isClosed_not_low _)

/-- The two level lines are disjoint. -/
theorem levels_ne {A : ℝ} (hA : 0 < A) {p : Sph} (h1 : p ∈ atLevel (-A)) (h2 : p ∈ atLevel A) : False :=
  h2.2 (N10_8Fin.not_high_low (by linarith) h1.1)

/-! ### Compactness -/

/-- A curve in all the loop conditions whose ends differ is simple. -/
theorem lps_simple {ρ : ℕ → ℝ} (hρ : ∀ n, 0 < ρ n) {c : Curve} (hc : c ∈ Lps ρ) (h0 : c.start ≠ c.finish) :
    c.Simple := by
  have hspec : ∀ t : I, Curve.clock c.rep t = (t : ℝ) * Curve.clock c.rep 1 :=
    (Classical.epsilon_spec (N4_3Rep.hasRep c)).2
  have hrun : ∀ x : I, c.run x = c.rep x := fun x => N17_2Chart.run_coe c x
  have hL : Curve.clock c.rep 1 ≠ 0 := fun h => h0 (by
    have h5 := N4_3Rep.eq_of_clock_eq c.rep (a := 0) (b := 1) zero_le_one (by rw [N4_3Rep.clock_zero]; exact h.symm)
    have e0 : c.start = c.rep 0 := hrun 0
    have e1 : c.finish = c.rep 1 := hrun 1
    rw [e0, e1, h5])
  have key : ∀ s t : I, s ≤ t → c.rep s = c.rep t → s = t := fun s t hst he => by
    have h1 : ∀ u : I, s ≤ u → u ≤ t → c.rep u = c.rep s := fun u hu hu' => by
      refine (dist_le_zero.1 (le_of_forall_pos_lt_add fun ε hε => ?_)).symm
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
      rw [zero_add]
      exact (hc m s u t hu hu' (by rw [he, dist_self]; exact hρ m)).trans_lt hm
    have h2 := N10_3Fin.clock_const c.rep hst h1
    rw [hspec t, hspec s] at h2
    exact Subtype.ext (mul_right_cancel₀ hL h2).symm
  intro s hs t ht he
  have he' : c.rep ⟨s, hs⟩ = c.rep ⟨t, ht⟩ := by rw [← hrun, ← hrun]; exact he
  rcases le_total (⟨s, hs⟩ : I) ⟨t, ht⟩ with h | h
  · exact congrArg Subtype.val (key _ _ h he')
  · exact (congrArg Subtype.val (key _ _ h he'.symm)).symm

/-- **A closed set of curves with small near loops is compact.** -/
theorem lps_compact {ρ : ℕ → ℝ} (hρ : ∀ n, 0 < ρ n) {K : Set Curve} (hK : IsClosed K) (hKρ : K ⊆ Lps ρ) :
    IsCompact K := by
  choose η hη h using fun m : ℕ => lps_osc hρ (show 0 < 1 / ((m : ℝ) + 1) by positivity)
  refine ((compact_mod η hη).image CurveBorel.continuous_ofRaw).of_isClosed_subset hK fun c hc => ?_
  exact ⟨c.rep, fun m s t hst hlt => h m c (hKρ hc) s t hst hlt, N17_2Chart.ofRaw_rep c⟩

theorem compact_curves {K : Set Curve} (hK : IsCompact K) : compactCurves K := by
  refine ⟨hK.isClosed.measurableSet, fun f hf => ?_⟩
  obtain ⟨c, hc, u, hu, hl⟩ := hK.tendsto_subseq hf
  exact ⟨c, hc, u, hu, tendsto_iff_dist_tendsto_zero.1 hl⟩

/-- **S3: the arcs between two level lines with a loop modulus.** -/
theorem arcs_compact {A : ℝ} (hA : 0 < A) {ρ : ℕ → ℝ} (hρ : ∀ n, 0 < ρ n) :
    let K := {c : Curve | c.trace ⊆ closure half ∩ band 0 A ∧ c.start ∈ atLevel (-A) ∧ c.finish ∈ atLevel A ∧
      ∀ n : ℕ, ∀ s u t : unitInterval, s ≤ u → u ≤ t → dist (c.rep s) (c.rep t) < ρ n →
        dist (c.rep s) (c.rep u) ≤ 1 / ((n : ℝ) + 1)}
    compactCurves K ∧ ∀ c ∈ K, c.Simple := by
  intro K
  have hcl : IsClosed K := (N17_2Chart.isClosed_traceIn (isClosed_closure.inter (isClosed_band 0 A))).inter
    (((isClosed_atLevel (-A)).preimage N4_3Start.continuous_start).inter
      (((isClosed_atLevel A).preimage N17_2Ends.continuous_finish).inter (isClosed_lps ρ)))
  refine ⟨compact_curves (lps_compact hρ hcl fun c hc => hc.2.2.2), fun c hc => ?_⟩
  exact lps_simple hρ hc.2.2.2 fun e => levels_ne hA hc.2.1 (e ▸ hc.2.2.1)

end IGBlueprint.Lib.N10_9Fin
