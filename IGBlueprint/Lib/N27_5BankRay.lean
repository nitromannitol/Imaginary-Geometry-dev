import IGBlueprint.Lib.N27_5BankLimit
import IGBlueprint.Lib.N27_5BankChart
import IGBlueprint.Lib.N29_1C
import IGBlueprint.Lib.N29_1V
import IGBlueprint.Lib.N29_1Deck
import IGBlueprint.Lib.N27_1_IicSecants
import IGBlueprint.Lib.N27_1_RecordSupport
import IGBlueprint.Lib.N21_3Kern

/-! What one sampled plane ray gives to a bank chart: the exit regularity of the
shifted ray, the line in closed form, the isolation of one passage and the
component of the past which the chart is in. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped Real NNReal Classical

namespace IGBlueprint.Lib.N27_5

open IGBlueprint IGBlueprint.Lib N27_1 N27_1.Q025 N27_1.Q025.Items N21_3

/-- A point in an unbounded complementary component of `K` is in the component
of the point at infinity. -/
theorem mem_unboundedComp_of_unbounded {K : Set ℂ} {z : ℂ}
    (h : ¬ Bornology.IsBounded (connectedComponentIn Kᶜ z)) : pt z ∈ unboundedComp K := by
  set C := connectedComponentIn Kᶜ z with hC
  have hzK : z ∈ Kᶜ := by
    by_contra hz
    refine h ?_
    rw [hC, connectedComponentIn_eq_empty hz]
    exact Bornology.isBounded_empty
  have hD : IsPreconnected (pt '' C) :=
    isPreconnected_connectedComponentIn.image pt OnePoint.continuous_coe.continuousOn
  have hcl : pole ∈ closure (pt '' C) := by
    change (OnePoint.infty : OnePoint ℂ) ∈ closure (((↑) : ℂ → OnePoint ℂ) '' C)
    rw [mem_closure_iff_nhds_basis OnePoint.hasBasis_nhds_infty]
    rintro s ⟨_, hs⟩
    have hns : ¬ C ⊆ s := fun hsub => h (hs.isBounded.subset hsub)
    obtain ⟨w, hwC, hws⟩ := not_subset.1 hns
    exact ⟨pt w, mem_image_of_mem _ hwC, Or.inl ⟨w, hws, rfl⟩⟩
  have hins : IsPreconnected (insert pole (pt '' C)) :=
    hD.subset_closure (subset_insert _ _) (insert_subset hcl subset_closure)
  have hsub : insert pole (pt '' C) ⊆ (pt '' K)ᶜ := by
    refine insert_subset ?_ ?_
    · rintro ⟨w, _, hw⟩
      exact OnePoint.coe_ne_infty w hw
    · rintro _ ⟨w, hw, rfl⟩ ⟨v, hv, hvw⟩
      have : v = w := OnePoint.coe_injective hvw
      exact (connectedComponentIn_subset _ _ hw) (this ▸ hv)
  exact hins.subset_connectedComponentIn (mem_insert _ _) hsub
    (mem_insert_of_mem _ (mem_image_of_mem _ (mem_connectedComponentIn hzK)))

theorem around_top (z : ℂ) : around ⊤ z = ⊤ := by simp [around]

theorem points_top : points (⊤ : Window) = univ := rfl

theorem deck_deck (i j : ℤ) (w : ℂ) : deck i (deck j w) = deck (j + i) w := by
  unfold deck
  push_cast
  ring

theorem expTurn_deck (j : ℤ) (u v : ℂ) :
    expTurn (deck j u) (deck j v) = expTurn u v + j * (2 * π) := by
  have h1 : deck j v - deck j u = v - u := by unfold deck; ring
  have h2 : (deck j u).im = u.im + j * (2 * π) := by
    unfold deck fullTurn
    simp
    ring
  have h3 : (deck j u = deck j v) ↔ u = v := by
    unfold deck
    exact add_left_inj _
  unfold expTurn
  rw [h1, h2]
  by_cases h : u = v
  · rw [if_pos h, if_pos (h3.2 h)]
    ring
  · rw [if_neg h, if_neg (fun h' => h (h3.1 h'))]
    ring

/-- The almost sure facts about a plane ray which the banks use. -/
structure GoodRay (e : PlaneRay) : Prop where
  log : N29_1.LogProps e
  adm : e.admissible
  cut : ∀ s : ℚ, e.X s ∈ Ioo 0 (2 * π)

namespace GoodRay

variable {e : PlaneRay}

theorem generated (h : GoodRay e) : e.generated := fun T => (h.adm.2 T).1

theorem cont_tip (h : GoodRay e) : Continuous e.tipLog :=
  N29_1.continuous_tipLog h.generated h.log.ne

theorem inj_tip (h : GoodRay e) : Function.Injective e.tipLog :=
  N29_1.injective_tipLog h.log h.cont_tip

theorem lo_tip (h : GoodRay e) : Tendsto (Complex.re ∘ e.tipLog) atBot atBot :=
  N29_1.tendsto_re_tipLog_atBot h.log

theorem exp_tip (h : GoodRay e) (t : ℝ) : Complex.exp (e.tipLog t) = e.η t :=
  N29_1.exp_tipLog (h.log.tip t) (h.log.ne t)

theorem compact_trace (h : GoodRay e) (t : ℝ) : IsCompact (e.trace t) :=
  N25_1.isCompact_trace_of_cont h.log.cont h.log.zero t

theorem exitReg (h : GoodRay e) (i : ℤ) (T : ℝ) : ExitReg ⊤ (e.addIndex i) T := by
  have htl : (e.addIndex i).tipLog = fun t => deck i (e.tipLog t) :=
    funext (N29_1.tipLog_addIndex i)
  have hc : ContinuousOn (e.addIndex i).tipLog (Iic T) := by
    rw [htl]
    exact (h.cont_tip.add continuous_const).continuousOn
  have hinj : InjOn (e.addIndex i).tipLog (Iic T) := by
    rw [htl]
    exact fun a _ b _ hab => h.inj_tip (add_right_cancel hab)
  have hlo : Tendsto (Complex.re ∘ (e.addIndex i).tipLog) atBot atBot := by
    have h1 : Complex.re ∘ (e.addIndex i).tipLog = Complex.re ∘ e.tipLog := by
      funext t
      rw [Function.comp_apply, htl]
      exact N29_1.re_deck i (e.tipLog t)
    rw [h1]
    exact h.lo_tip
  have hsec := N27_1.logSecants_spec_Iic (T := T) hc hinj hlo
  refine ⟨N26_1.addIndex_admissibleTo (h.adm.2 T) i, h.compact_trace T, by rw [points_top]; exact subset_univ _,
    hc, hinj, ?_, hlo, hsec.1, hsec.2, fun q _ => h.cut q⟩
  intro t _
  rw [htl]
  change Complex.exp (deck i (e.tipLog t)) = e.η t
  rw [N29_1.exp_deck, h.exp_tip]

/-- The line of a sheet, read from a plane sample, in closed form. -/
theorem line_pos (h : GoodRay e) (z : ℂ) (i : ℤ) (p : Seed) (θ : ℝ) (m : ℤ) :
    (Passage.fromRay ⊤ z (e.addIndex i).sequence p θ m).pos = fun t => e.η t + z := by
  funext t
  change Complex.exp (deck m (Ray.logPath (around ⊤ z) (e.addIndex i).sequence t)) + z = _
  rw [around_top, N29_1.logPath_sequence h.log.toTipProps, N29_1.exp_deck, N29_1.exp_deck,
    h.exp_tip]

theorem line_I (h : GoodRay e) (z : ℂ) (i : ℤ) (p : Seed) (θ : ℝ) (m : ℤ) :
    (Passage.fromRay ⊤ z (e.addIndex i).sequence p θ m).I = univ := by
  change (Passage.logLine (around ⊤ z) (e.addIndex i).sequence p θ m).I = univ
  rw [around_top]
  exact N29_1.logLine_I h.log.toTipProps i m p θ

theorem line_arg (h : GoodRay e) (z : ℂ) (i : ℤ) (p : Seed) (θ : ℝ) (m : ℤ) (s t : ℝ) :
    (Passage.fromRay ⊤ z (e.addIndex i).sequence p θ m).arg s t =
      logSecants univ e.tipLog s t + expTurn (e.tipLog s) (e.tipLog t)
        + ((i + m : ℤ) : ℝ) * (2 * π) := by
  have hv : Ray.logPath (around ⊤ z) (e.addIndex i).sequence = deck i ∘ e.tipLog := by
    rw [around_top]
    exact funext (N29_1.logPath_sequence h.log.toTipProps i)
  have hI : {t | Ray.live (around ⊤ z) (e.addIndex i).sequence t} = univ := h.line_I z i p θ m
  change logSecants {t | Ray.live (around ⊤ z) (e.addIndex i).sequence t}
        (deck m ∘ Ray.logPath (around ⊤ z) (e.addIndex i).sequence) s t +
      expTurn (deck m (Ray.logPath (around ⊤ z) (e.addIndex i).sequence s))
        (deck m (Ray.logPath (around ⊤ z) (e.addIndex i).sequence t)) = _
  rw [hI, hv, N29_1.logSecants_deck, N29_1.logSecants_deck]
  simp only [Function.comp_apply, deck_deck]
  rw [expTurn_deck]
  ring

theorem line_offset (z : ℂ) (i : ℤ) (p : Seed) (θ : ℝ) (m : ℤ) :
    (Passage.fromRay ⊤ z (e.addIndex i).sequence p θ m).offset = -θ * p.σ - m * p.r := rfl

theorem oldLine_pos (h : GoodRay e) (i : ℤ) (q t : ℝ) :
    (oldLine (e.addIndex i) q).pos t = e.η t := by
  change Complex.exp ((e.addIndex i).tipLog t) + 0 = _
  rw [add_zero, N29_1.tipLog_addIndex, N29_1.exp_deck, h.exp_tip]

theorem oldLine_arg (h : GoodRay e) (i : ℤ) {q s t : ℝ} (hst : s < t) (htq : t ≤ q) :
    (oldLine (e.addIndex i) q).arg s t =
      logSecants univ e.tipLog s t + expTurn (e.tipLog s) (e.tipLog t) + (i : ℝ) * (2 * π) := by
  have htl : (e.addIndex i).tipLog = deck i ∘ e.tipLog := funext (N29_1.tipLog_addIndex i)
  change logSecants (Iic q) (e.addIndex i).tipLog s t +
      expTurn ((e.addIndex i).tipLog s) ((e.addIndex i).tipLog t) = _
  rw [htl, N29_1.logSecants_deck]
  have hr := logSecants_restrict (J := univ) (L := e.tipLog) (L' := e.tipLog) (T := q)
    isOpen_univ univ_nonempty (fun _ _ => subset_univ _) h.cont_tip.continuousOn
    h.inj_tip.injOn h.lo_tip (mem_univ _) (fun _ _ => rfl) s t hst htq
  rw [hr]
  simp only [Function.comp_apply]
  rw [expTurn_deck]
  ring

/-- A passage of the line which is isolated in the past is isolated for the old
line of the shifted ray, and does not return before time `q`. -/
theorem isolated_old (h : GoodRay e) (z : ℂ) (i : ℤ) (p : Seed) (θ : ℝ) (m : ℤ) {q s : ℝ}
    (hsq : s < q)
    (hi : (Passage.fromRay ⊤ z (e.addIndex i).sequence p θ m).isolatedIn (univ ∩ Iic q) s) :
    (oldLine (e.addIndex i) q).isolatedIn (Iic q) s ∧
      ∀ q' : ℝ, s < q' → ∀ u ∈ Icc q' q, e.η s ≠ e.η u := by
  set l := Passage.fromRay ⊤ z (e.addIndex i).sequence p θ m with hl
  have hpos : l.pos = fun t => e.η t + z := h.line_pos z i p θ m
  have harg : ∀ a b, a < b → b ≤ q →
      l.arg a b = (oldLine (e.addIndex i) q).arg a b + m * (2 * π) := by
    intro a b hab hbq
    rw [hl, h.line_arg z i p θ m, h.oldLine_arg i hab hbq]
    push_cast
    ring
  have hop : (oldLine (e.addIndex i) q).pos = e.η := funext (h.oldLine_pos i q)
  obtain ⟨⟨d, hd, hdI, hc, hinj, hsc, hsa⟩, _, hcl⟩ := hi
  have hcl' : ∀ N ∈ 𝓝 s, e.η s ∉ closure (e.η '' (Iic q \ N)) := by
    intro N hN hmem
    refine hcl N hN ?_
    rw [univ_inter, hpos]
    exact map_mem_closure (f := fun w : ℂ => w + z) (continuous_id.add continuous_const) hmem (by
      rintro _ ⟨u, hu, rfl⟩
      exact ⟨u, hu, rfl⟩)
  constructor
  · set d' := min d (q - s) with hd'
    have hd'0 : 0 < d' := lt_min hd (sub_pos.2 hsq)
    have hsub : Icc (s - d') (s + d') ⊆ Icc (s - d) (s + d) :=
      Icc_subset_Icc (by linarith [min_le_left d (q - s)]) (by linarith [min_le_left d (q - s)])
    have hle : ∀ t ∈ Icc (s - d') (s + d'), t ≤ q := fun t ht =>
      ht.2.trans (by linarith [min_le_right d (q - s)])
    refine ⟨⟨d', hd'0, fun t ht => hle t ht, ?_, ?_, ?_, ?_⟩, hsq.le, ?_⟩
    · rw [hop]
      exact h.log.cont.continuousOn
    · intro a ha b hb hab
      rw [hop] at hab
      exact hinj (hsub ha) (hsub hb) (by rw [hpos]; exact congrArg (· + z) hab)
    · have h1 : ContinuousOn (Function.uncurry l.arg) (secantDomain (Icc (s - d') (s + d'))) :=
        hsc.mono fun a ha => ⟨hsub ha.1, hsub ha.2.1, ha.2.2⟩
      refine (h1.sub (continuousOn_const (c := (m : ℝ) * (2 * π)))).congr fun a ha => ?_
      change (oldLine (e.addIndex i) q).arg a.1 a.2 = l.arg a.1 a.2 - m * (2 * π)
      rw [harg a.1 a.2 ha.2.2 (hle _ ha.2.1)]
      ring
    · intro a ha
      have h1 := hsa a ⟨hsub ha.1, hsub ha.2.1, ha.2.2⟩
      rw [harg a.1 a.2 ha.2.2 (hle _ ha.2.1)] at h1
      have h2 : ArgOf ((oldLine (e.addIndex i) q).arg a.1 a.2) (l.pos a.2 - l.pos a.1) :=
        (N29_1.argOf_add_int_mul m).1 h1
      have h3 : l.pos a.2 - l.pos a.1 =
          (oldLine (e.addIndex i) q).pos a.2 - (oldLine (e.addIndex i) q).pos a.1 := by
        rw [hpos, hop]
        ring
      rwa [h3] at h2
    · intro N hN
      rw [hop]
      exact hcl' N hN
  · intro q' hsq' u hu heq
    refine hcl' (Iio q') (Iio_mem_nhds hsq') ?_
    rw [heq]
    exact subset_closure ⟨u, ⟨hu.2, fun h' => absurd hu.1 (not_le.2 h')⟩, rfl⟩

/-- The past of the line is the translate of the trace. -/
theorem past_eq (h : GoodRay e) (z : ℂ) (q : ℝ) :
    closure ((fun t => e.η t + z) '' Iic q) = (fun w => w + z) '' e.trace q := by
  have hcomp : IsClosed ((fun w => w + z) '' e.trace q) :=
    ((h.compact_trace q).image ((continuous_id.add continuous_const : Continuous fun w : ℂ => w + z))).isClosed
  apply Subset.antisymm
  · refine closure_minimal ?_ hcomp
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨e.η t, Or.inr ⟨t, ht, rfl⟩, rfl⟩
  · rintro _ ⟨w, (rfl | ⟨t, ht, rfl⟩), rfl⟩
    · refine mem_closure_of_tendsto (b := atBot) (h.log.zero.add_const z) ?_
      filter_upwards [eventually_le_atBot q] with t ht
      exact ⟨t, ht, rfl⟩
    · exact subset_closure ⟨t, ht, rfl⟩

theorem pastSet_eq (h : GoodRay e) (z : ℂ) (q : ℝ) :
    pastSet e.η z q = (fun w => w + z) '' e.trace q := by
  have hz : z ∈ closure ((fun t => e.η t + z) '' Iic q) := by
    rw [h.past_eq z q]
    exact ⟨0, Or.inl rfl, zero_add z⟩
  have h1 : pastSet e.η z q = closure (insert z ((fun t => e.η t + z) '' Iic q)) := rfl
  rw [h1, ← h.past_eq z q, insert_eq, closure_union, closure_singleton]
  exact union_eq_self_of_subset_left (singleton_subset_iff.2 hz)

end GoodRay

end IGBlueprint.Lib.N27_5
