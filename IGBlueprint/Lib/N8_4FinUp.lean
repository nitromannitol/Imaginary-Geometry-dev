import IGBlueprint.Lib.N8_4FinEnd

/-!
# Node 8.4: the first pass

`up_low`: the values of the first pass are lower semicontinuous along states whose words agree off short
neutral windows behind the pass.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N8_4Fin

open IGBlueprint IGBlueprint.Lib.N8_1Fin
open IGBlueprint.Lib.N7_3Fin (Fit sign_ne sign_opp mem_opp)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

variable {k : ℝ} {s : Side} {T : ℕ → ℝ ≃o ℝ} {I : ℕ → Set ℝ} {X : ℕ → St} {x : St} {y : ℝ} {n : ℕ → ℝ}
  {β : ℝ}

/-- The relation of the states of the first pass. -/
def Ur (k : ℝ) (s : Side) (β : ℝ) (X : ℕ → St) (x : St) : Prop :=
  ∃ T I y n, Rl k s T I X x ∧ Bt k s β T I X x y n

/-- In the windows the limit word reads the bottom value. -/
theorem win_near (h : Rl k s T I X x) (hb : Bt k s β T I X x y n) : ∀ᶠ j in atTop, ∀ z, T j z ∈ I j →
    z = y ∨ x.2.1.heights k z = s.sign * lam k * (β - 1) := by
  obtain ⟨b, hb1, hb2⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hb.near
  have h1 := (iso_inv h.lim hb.nl).const_mul s.sign
  filter_upwards [h1.eventually (gt_mem_nhds hb1), hb.In] with j h2 h3 z hz
  rw [h3] at hz
  have h4 : s.sign * y ≤ s.sign * z := (sign_mv s y z).1 hz.1
  have h5 : s.sign * z ≤ s.sign * (T j).symm (n j) := (sign_mv (T := T j) s z _).1 (by
    rw [OrderIso.apply_symm_apply]; exact hz.2)
  rcases eq_or_lt_of_le h4 with e | h6
  · exact .inl (mul_left_cancel₀ (sign_ne s) e).symm
  · have := hb2 ⟨h6, h5.trans_lt h2⟩
    right
    rw [mem_ofPred_eq, ss] at this
    exact this

/-- **The coupling at a ready state.** -/
theorem up_cp (hk : ordinary k) (hF : AeFit k s) (h : Rl k s T I X x) (hb : Bt k s β T I X x y n)
    {us : ℕ → Wall} {u : Wall} (hX : ∀ j, Inv k s (us j) (X j)) (hx : Inv k s u x) (hr : x.2.1.ready) :
    ∃ N, Cp k x.2.1 (fun j => T (j + N)) (fun j => chordal k (X (j + N)).2.1) fun _ c c' => c' = c := by
  have hyn : s.sign * y < 0 := lt_of_le_of_ne hb.yo (mul_ne_zero (sign_ne s) (hb.nz hr))
  have hσ : ∀ r, s.opp.sign * r = -(s.sign * r) := fun r => by rw [sign_opp, neg_mul]
  have hlo : ∀ᶠ j in atTop, ∀ m ∈ lo s.opp y (x.2.1.atSide s.opp), s.opp.sign * T j m.1 ≤ s.opp.sign * n j := by
    refine (List.finite_toSet (lo s.opp y (x.2.1.atSide s.opp))).eventually_all.2 fun m hm => ?_
    have h1 : s.opp.sign * m.1 < s.opp.sign * y := of_decide_eq_true (List.mem_filter.1 hm).2
    exact (((h.lim m.1).const_mul _).eventually_lt (hb.nl.const_mul _) h1).mono fun j hj => hj.le
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((h.ze hr).and (h.hts.and (hb.In.and (hb.nT.and
    (hlo.and (win_near h hb))))))
  have hNt : Tendsto (fun j => j + N) atTop atTop := tendsto_add_atTop_nat N
  have hN' := fun j => hN (j + N) (Nat.le_add_left _ _)
  have hnn : ∀ j, s.sign * n (j + N) < 0 := fun j => by
    obtain ⟨⟨-, h2⟩, -, h3, h4, -⟩ := hN' j
    refine lt_of_le_of_ne h4.2 fun e => h2 ?_
    rw [h3]
    exact ⟨by rw [mul_zero]; linarith [h4.1], by rw [mul_zero, e]⟩
  refine ⟨N, split_cp (σ := s.opp) (β := β) (n := fun j => n (j + N)) hk hr (by rw [hσ]; linarith) (fun z => (h.lim z).comp hNt)
    (fun j => (hN' j).1.1) (hb.nl.comp hNt) (fun j => by rw [hσ]; linarith [hnn j])
    (fun j => by rw [hσ, hσ]; linarith [(hN' j).2.2.2.1.1]) (fun j => (hN' j).2.2.2.2.1) ?_
    (fun j => (hX _).ord) fun j => ?_⟩
  · filter_upwards [ae_fit hF hk hx hr] with c hc hm
    have h1 : realPt y ∈ (rdr k x.2.1 c).path.trace := by rw [hc.1]; exact hm
    exact disjoint_left.1 hc.2.2.off h1 (mem_opp.2 hyn)
  · obtain ⟨⟨h1, -⟩, ⟨S, hS, h2⟩, h3, h4, -, h5⟩ := hN' j
    refine ⟨T (j + N) '' (insert y S), (hS.insert y).image _, fun q hq => ?_⟩
    obtain ⟨z, rfl⟩ := (T (j + N)).surjective q
    have hz : z ∉ insert y S := fun hz => hq ⟨z, hz, rfl⟩
    rw [mem_insert_iff, not_or] at hz
    have h6 := h2 z hz.2
    rw [heights_mv h1]
    simp only [hσ, neg_le_neg_iff, neg_lt_neg_iff]
    by_cases h7 : T (j + N) z ∈ I (j + N)
    · rw [h6.1 h7, (h5 z h7).resolve_left hz.1]
      rw [h3] at h7
      rw [ite_eq_left ⟨h7.2, lt_of_le_of_ne h7.1 fun e => hz.1
        ((T (j + N)).injective (mul_left_cancel₀ (sign_ne s) e)).symm⟩]
      ring
    · rw [h6.2 h7, ite_eq_right, add_zero]
      rintro ⟨h8, h9⟩
      refine h7 ?_
      rw [h3]
      exact ⟨h9.le, h8⟩

/-- **The first pass is lower semicontinuous.** -/
theorem up_low (hk : ordinary k) (hF : ∀ s, AeFit k s) {g : Curve → ℝ≥0∞} (hg : Continuous g) (m : ℕ)
    {us : ℕ → Wall} {u : Wall} (hβ : β < 0) (n : ℕ) {X : ℕ → St} {x : St} (hR : Ur k s β X x)
    (hX : ∀ j, Inv k s (us j) (X j)) (hx : Inv k s u x)
    (hgX : ∀ j, gd k s (Ψ k s g (1 + m) (us j)) (GG k s g (1 + m) (us j)) (fun _ => True) n (X j))
    (hgx : gd k s (Ψ k s g m u) (GG k s g m u) (fun _ => True) n x) :
    val k s (Ψ k s g m u) n x ≤ liminf (fun j => val k s (Ψ k s g (1 + m) (us j)) n (X j)) atTop := by
  have key := val_low hk (hF s) (us := us) (u := u) (Φs := fun j => Ψ k s g (1 + m) (us j))
    (Φ := Ψ k s g m u) (Gs := fun j => GG k s g (1 + m) (us j)) (G := GG k s g m u) (e := 0)
    (R := Ur k s β) ?_ ?_ ?_ ?_ ?_ n id X x tendsto_id hR hX hx
  · simp only [Nat.zero_add] at key
    exact key hgX hgx
  · rintro X x ⟨T, I, y, n, h, -⟩
    exact h.rd
  · rintro X x ms hms ⟨T, I, y, n, h, hb⟩
    exact ⟨_, _, _, _, h.sub hms, hb.sub hms⟩
  · rintro ns X x ⟨T, I, y, n, h, hb⟩ hX hx hr hE
    obtain ⟨-, h1, h2⟩ := rl_con hk h (fun j => (hX j).trav) hx.trav hE
    exact ⟨h1.mono fun j hj => hj.1, _, _, _, _, h2, bt_con hk h hb (fun j => (hX j).trav) hx.trav hE⟩
  · rintro ns X x hns ⟨T, I, y, n, h, hb⟩ hX hx hr
    obtain ⟨N, hcp⟩ := up_cp hk (hF s) h hb hX hx hr
    have hNt : Tendsto (fun j => j + N) atTop atTop := tendsto_add_atTop_nat N
    refine ⟨N, _, _, hcp, ?_, ?_⟩
    · intro a ha hl ms hms d b hd0 hd hb' hs hp hz
      have hms' : Tendsto (fun i => ms i + N) atTop atTop := hNt.comp hms
      obtain ⟨φ, xa, A, -, h1, hA, -, h2⟩ := act_step (h.sub hms') (fun j => hX _) hx hr ha hl hb' hd0 hd hs hp
        {y} (fun z hz => by rw [Finset.mem_singleton.1 hz]; exact hb.yo) hz
      have h3 := (hb.sub hms').adj (φ := φ) (h1.mono fun j hj => hj y (Finset.mem_singleton_self y))
      exact ⟨_, _, _, _, h2, bt_act h3 hx.ord hr ha hl hb' hd0 hd hs hp hA⟩
    · intro a ha hl ms hms b hb' hp hE hG hGs m'
      have hms' : Tendsto (fun i => ms i + N) atTop atTop := hNt.comp hms
      obtain ⟨M, hM⟩ := eventually_atTop.1 hE
      have hMt : Tendsto (fun i => i + M) atTop atTop := tendsto_add_atTop_nat M
      have hM' : ∀ i, (b (i + M)).path = a.path := fun i => hM _ (Nat.le_add_left _ _)
      have hbl : ∀ i, (b (i + M)).life = ⊤ := fun i => by
        by_contra hl'
        exact fit_finish (hb' _) hl' (by rw [hM' i]; exact StrongMarkov.path_finish' ha.gen hl)
      rw [← liminf_nat_add _ M]
      have h1 := h.sub (hms'.comp hMt)
      have h2 := hb.sub (hms'.comp hMt)
      have h3 := up_end hk (hF s.opp) hg m (us := fun i => us (ns (ms (i + M) + N))) hβ h1 h2 (fun j => hX _)
        hx (tq_active h1 h2 (fun j => hX _) hx hr ha hl) (fun i => by
          have := hGs (i + M) (hbl i)
          rwa [hM' i] at this) hG
      refine h3.trans (le_of_eq (congrArg (fun f => liminf f atTop) (funext fun i => ?_)))
      unfold outS
      rw [ite_eq_left (hbl i), hM' i]
      rfl
  · rintro ns X x hns ⟨T, I, y, n, h, hb⟩ hX hx hr hrX hE hG hGs m'
    obtain ⟨M, hM⟩ := eventually_atTop.1 (sit_empty h hb hE)
    have hMt : Tendsto (fun i => i + M) atTop atTop := tendsto_add_atTop_nat M
    have hEX : ∀ i, sit s (X (i + M)).2.1 = ∅ := fun i => hM _ (Nat.le_add_left _ _)
    rw [← liminf_nat_add _ M]
    have h1 := h.sub hMt
    have h2 := hb.sub hMt
    have h3 := up_end hk (hF s.opp) hg m (us := fun i => us (ns (i + M))) hβ h1 h2 (fun j => hX _) hx
      (tq_ray hk h1 h2 (fun j => hX _) hx hr hE (fun j => hrX _) hEX) (fun i => hGs _ (hEX i)) hG
    refine h3.trans (le_of_eq (congrArg (fun f => liminf f atTop) (funext fun i => ?_)))
    rw [val, ite_eq_right (hrX _), ite_eq_left (hEX i)]

end IGBlueprint.Lib.N8_4Fin
