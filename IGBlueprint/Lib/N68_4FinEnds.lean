import IGBlueprint.Lib.N68_4FinRoo
import IGBlueprint.Lib.N68_4FinTra
import IGBlueprint.Lib.N57_1Fin
import IGBlueprint.Lib.N57_1FinSpl
import IGBlueprint.Lib.N51_1FinTreBdy
import IGBlueprint.Lib.N49_5FinPth

/-!
# Node 68.4: a rooted filling is at its root only at its two ends

`root_off`: for `4 < K < 8` the branch of the root word screens its first point at once, so this point is not in the closure of the domains of the small cuts which are
near infinity. `ends_ae`: the domains of the small cuts exhaust the half-plane, and the rooted filling is there in one interval; hence it is at the root only at its ends.
`rtd_ae`: all clauses of `Rtd`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N68_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N49_2Fin
open IGBlueprint.Lib.N49_1Fin (Ur Cr sv_cr)
open IGBlueprint.Lib.N47_2Fin (Whole)
open IGBlueprint.Lib.N34_5Fin (Open34_2 Open34_3 Open34_4)

variable {A c : Curve} {r : Radial} {q : ℂ} {T : ℝ≥0}

/-- **The first point is not in the closure of a cut domain near infinity.** -/
theorem root_off (hw : Whole r) (hq : q ∈ H) (hc : EndScreen c) (h0 : c.run 0 = pt 0) (ha : agreeToSplit half pole (pt q) c (r.path.map (diskToHalf q)))
    (hT : 0 < T) (hp : pole ∈ closure (Ur q r T)) : pt 0 ∉ closure (Ur q r T) := by
  obtain ⟨Φ, Φm, ΦI, -, ΦP, -, -⟩ := branch_clock hw hq
  obtain ⟨-, σ, hσ, τ, hτ, he, -⟩ := N57_1Fin.split_pos hq h0 ha
  have hΦ : 0 < Φ T := (ΦI 0).1.trans_lt (Φm hT)
  set u : ℝ := min 1 (Φ T / τ) with hu
  have hu0 : 0 < u := lt_min one_pos (div_pos hΦ hτ.1)
  have hu1 : u ≤ 1 := min_le_left _ _
  have hs : σ * u ∈ Ioc (0 : ℝ) 1 := ⟨mul_pos hσ.1 hu0, mul_le_one₀ hσ.2 hu0.le hu1⟩
  have hsub : (c.part 0 (σ * u)).trace ⊆ Cr q r T := by
    rw [N60_4Fin.part_tr c le_rfl hs.1.le hs.2, ← ΦP]
    rintro _ ⟨t, ht, rfl⟩
    have h1 : t / σ ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg ht.1 hσ.1.le, by rw [div_le_one hσ.1]; exact ht.2.trans (mul_le_of_le_one_right hσ.1.le hu1)⟩
    have h2 := he _ h1
    rw [mul_div_cancel₀ _ hσ.1.ne'] at h2
    rw [h2]
    refine ⟨_, ⟨mul_nonneg hτ.1.le h1.1, ?_⟩, rfl⟩
    have h3 : t / σ ≤ Φ T / τ := by
      rw [div_le_iff₀ hσ.1, mul_comm]
      exact ht.2.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hσ.1.le)
    rw [mul_comm]; exact (le_div_iff₀ hτ.1).1 h3
  obtain ⟨h4, -, h5⟩ := sv_cr hw hq T
  have hqm : pt q ∈ Ur q r T := by rw [h5]; exact mem_connectedComponentIn ⟨⟨q, hq, rfl⟩, h4.off⟩
  have hd : Ur q r T ⊆ half \ (c.part 0 (σ * u)).trace := by
    rw [h5]; exact (connectedComponentIn_subset _ _).trans (sdiff_subset_sdiff_right hsub)
  have hV : Ur q r T ⊆ connectedComponentIn (half \ (c.part 0 (σ * u)).trace) (pt q) :=
    (h5 ▸ isPreconnected_connectedComponentIn : IsPreconnected (Ur q r T)).subset_connectedComponentIn hqm hd
  obtain ⟨ε, hε, -, h6⟩ := hc _ hs
  have h7 := h6 _ ⟨pt q, hd hqm, rfl⟩ (closure_mono hV hp)
  intro h
  obtain ⟨x, h8, h9⟩ := mem_closure_iff_nhds.1 h (sBall (pt 0) ε) (((N57_1Fin.isOpen_sBall ε).mem_nhds (N57_1Fin.zero_sBall hε)))
  exact disjoint_left.1 h7 (hV h9) h8

/-- A domain which misses only a small part near the first point is near infinity. -/
theorem pole_near {O : Set Sph} {U : Region} (hO : IsOpen O) (h : half \ U ⊆ O) (hp : ∃ N ∈ 𝓝 pole, Disjoint N O) : pole ∈ closure U := by
  obtain ⟨N, hN, hd⟩ := hp
  refine mem_closure_iff_nhds.2 fun M hM => ?_
  obtain ⟨x, ⟨h1, h2⟩, h3⟩ := mem_closure_iff_nhds.1 N1_1.pole_mem_closure_half (M ∩ N) (inter_mem hM hN)
  refine ⟨x, h1, ?_⟩
  by_contra hx
  exact disjoint_left.1 hd h2 (h ⟨h3, hx⟩)

/-- **A curve which is in one interval in each domain of an exhaustion.** -/
theorem loop_ends (hd : unitInterval ⊆ closure {t | t ∈ unitInterval ∧ A.run t ∈ half}) {U : ℕ → Region} (hU : ∀ p ∈ half, ∀ᶠ n in atTop, p ∈ U n)
    (hb : ∀ n, A.singleBlock (U n)) {x : Sph} (hx : ∀ᶠ n in atTop, x ∉ closure (U n)) : ∀ t ∈ unitInterval, A.run t = x → t = 0 ∨ t = 1 := by
  intro t ht e
  by_contra! hne
  have h0 : 0 < t := lt_of_le_of_ne ht.1 hne.1.symm
  have h1 : t < 1 := lt_of_le_of_ne ht.2 hne.2
  have pick : ∀ x y : ℝ, 0 ≤ x → x < y → y ≤ 1 → ∃ t ∈ Ioo x y, t ∈ unitInterval ∧ A.run t ∈ half := fun x y hx hxy hy => by
    obtain ⟨t, h1, h2⟩ := mem_closure_iff.1 (hd (show (x + y) / 2 ∈ unitInterval from ⟨by linarith, by linarith⟩)) (Ioo x y) isOpen_Ioo ⟨by linarith, by linarith⟩
    exact ⟨t, h1, h2⟩
  obtain ⟨a, ha, ha1, ha2⟩ := pick 0 t le_rfl h0 ht.2
  obtain ⟨b, hb', hb1, hb2⟩ := pick t 1 ht.1 h1 le_rfl
  obtain ⟨n, ⟨n1, n2⟩, n3⟩ := (((hU _ ha2).and (hU _ hb2)).and hx).exists
  have m : t ∈ closure (A.inRegion (U n)) := by
    rw [(hb n).2.1]
    have b1 : BddBelow (A.inRegion (U n)) := ⟨0, fun x hx => hx.1.1⟩
    have b2 : BddAbove (A.inRegion (U n)) := ⟨1, fun x hx => hx.1.2⟩
    exact ⟨(csInf_le b1 ⟨ha1, n1⟩).trans ha.2.le, hb'.1.le.trans (le_csSup b2 ⟨hb1, n2⟩)⟩
  rw [← e] at n3
  refine n3 ?_
  exact closure_mono (image_subset_iff.2 fun s hs => hs.2 : A.run '' A.inRegion (U n) ⊆ U n) (image_closure_subset_closure_image (N17_2Window.continuous_run A) (mem_image_of_mem A.run m))

/-- The ends of the exchanged curve. -/
theorem ends_exchange (hd : unitInterval ⊆ closure {t | t ∈ unitInterval ∧ A.run t ∈ half}) (h : ∀ t ∈ unitInterval, (A.map exchange).run t = pt 0 → t = 0 ∨ t = 1)
    (h0 : A.run 0 = pole) : ∀ t ∈ unitInterval, A.run t = pole → t = 0 ∨ t = 1 := by
  obtain ⟨φ, hφ⟩ := N62_7Fin.exists_clocked (F := fun t => exchange (A.run t)) (N17_2Rev.continuous_exchange.comp (N59_2Fin.continuous_run A)).continuousOn
  intro t ht e
  by_contra! hne
  have t0 : 0 < t := lt_of_le_of_ne ht.1 hne.1.symm
  have t1 : t < 1 := lt_of_le_of_ne ht.2 hne.2
  have i0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have i1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  -- no interval on which the clock stands
  have stop : ∀ x y, x ∈ Icc (0:ℝ) 1 → y ∈ Icc (0:ℝ) 1 → x < y → φ x = φ y → A.run x ∉ half → False := fun x y hx hy hxy e hn => by
    obtain ⟨u, h1, h2, h3⟩ := mem_closure_iff.1 (hd (show (x + y) / 2 ∈ unitInterval from ⟨by linarith [hx.1, hy.1], by linarith [hx.2, hy.2]⟩)) (Ioo x y) isOpen_Ioo ⟨by linarith, by linarith⟩
    have h4 : φ u = φ x := le_antisymm ((hφ.mono h2 hy h1.2.le).trans e.symm.le) (hφ.mono hx h2 h1.1.le)
    have h5 : exchange (A.run u) = exchange (A.run x) := by rw [← hφ.run u h2, ← hφ.run x hx, h4]
    have h6 := congrArg exchange h5
    rw [N3_2.exchange_exchange, N3_2.exchange_exchange] at h6
    exact hn (h6 ▸ h3)
  have hp : pole ∉ half := by rintro ⟨v, -, hv⟩; exact OnePoint.coe_ne_infty v hv
  rcases h (φ t) (hφ.maps ht) ((hφ.run t ht).trans (by rw [e]; exact N17_2Ends.exchange_pole)) with h' | h'
  · exact stop 0 t i0 ht t0 (hφ.zero.trans h'.symm) (h0 ▸ hp)
  · exact stop t 1 ht i1 t1 (h'.trans hφ.one.symm) (e ▸ hp)

/-- The chord of the root word screens its first point. -/
theorem chord_ae (h35 : N36_2Fin.Open35_3) {K : ℝ} (s : Side) (hK : narrow K) : ∀ᵐ g ∂JR K s, let c := N36_2Fin.targetBranch K (s.rootWord K) pole g
    EndScreen c ∧ c.run 0 = pt 0 ∧ agreeToSplit half pole (pt Complex.I) c ((RR K s Complex.I g).path.map (diskToHalf Complex.I)) := by
  have hw := (word_ok (s := s) hK).1
  obtain ⟨g1, -⟩ := h35 K _ hK.1 hw half (pt 0) pole id N17_2Close.stripChart_id
  filter_upwards [N57_1Fin.of_graph (by linarith [hK.1]) hw.1.1 g1 (N57_1Fin.screen_ae hK s),
    N51_1Fin.Tre.split_ae h35 hK hw N17_2Chart.pole_mem (subset_closure ⟨Complex.I, I_mem, rfl⟩ : pt Complex.I ∈ closure half) (OnePoint.coe_ne_infty _).symm] with g a h
  have e1 : N36_2Fin.targetBranch K (s.rootWord K) pole g = graphPath K (s.rootWord K) g := by
    unfold N36_2Fin.targetBranch
    rw [ite_eq_right (show pole ≠ pt 0 from (OnePoint.coe_ne_infty (0 : ℂ)).symm), ite_eq_left rfl]
  rw [N49_5Fin.target_int I_mem g] at h
  refine ⟨by rw [e1]; exact a.2, by rw [e1]; exact a.1.1, h⟩

/-- **All clauses of `Rtd`** for almost every rooted filling. -/
theorem rtd_ae (h2 : Open34_2) (h3 : Open34_3) (h4 : Open34_4) (h35 : N36_2Fin.Open35_3) (hR : RootStep) (K : ℝ) (s : Side) (hK : narrow K) :
    ∀ᵐ h ∂s.rootLaw K, Rtd (rootFillN K s h) := by
  have S := steps_of (N49_1Fin.steps36 h2 h3 h4 h35)
  obtain ⟨G, hG⟩ := nested_of (s := s) S hK
  have hr : N49_2Fin.rooted K s (rootFillN K s) := Classical.epsilon_spec (p := N49_2Fin.rooted K s) ⟨G, hG.1⟩
  have hN : nestedPlain K s (rootFillN K s) := nested_of_rooted hr
  filter_upwards [chordy_of S hK hr, ae_all_iff.2 fun n : ℕ => hN Complex.I I_mem _ (lv_mem n), pull0 S hK (ae_all_iff.2 fun n : ℕ => tcut_ae (s := s) h35 hK I_mem (lv_mem n)),
    pull0 S hK (S.fine K s hK _ I_mem), pull0 S hK (S.time K s hK _ I_mem).2, pull0 S hK (chord_ae h35 s hK), hR K s hK] with h a b b' d e c hn
  obtain ⟨e1, _, e2⟩ := e
  have hL : Loop ((rootFillN K s h).map exchange) := by rw [← rootBack_zero]; exact loop_back a 0
  set g := rootSigned K 0 h with hg
  set T : ℕ → ℝ≥0 := fun n => tcut K s Complex.I ((n:ℝ)+1)⁻¹ g with hTd
  have hT : Tendsto T atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds e2 (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [e1] with n hn
    exact csInf_le (OrderBot.bddBelow _) hn
  have hsm := (S.small s _ _ I_mem d T hT).1
  have hx : ∀ᶠ n in atTop, pt 0 ∉ closure (cr K s Complex.I g (T n)).U := by
    obtain ⟨O, N, hO, hN', h0, hp, hdis⟩ := t2_separation (show pt 0 ≠ pole from OnePoint.coe_ne_infty _)
    filter_upwards [hsm O (hO.mem_nhds h0)] with n hn
    exact root_off d.whole I_mem c.1 c.2.1 c.2.2 (tcut_pos (lv_mem n) (b' n)) (pole_near hO hn ⟨N, hN'.mem_nhds hp, hdis.symm⟩)
  have key := loop_ends (A := (rootFillN K s h).map exchange) (U := fun n => (cr K s Complex.I g (T n)).U) (hL.2.2.2.2.trans (closure_mono ?_)) (fun p hp => ?_)
    (fun n => (b n).2.2.2.2.2.2.1) hx
  · refine ⟨a.1, a.2.1, a.2.2.1, a.2.2.2.2, fun t ht e => ?_, hn⟩
    have hB : unitInterval ⊆ closure {t | t ∈ unitInterval ∧ (rootFillN K s h).run t ∈ half} := by
      refine Subset.trans a.2.2.2.2 (closure_mono ?_)
      rintro t ⟨v, hv, ht⟩
      have : t ∈ (rootFillN K s h).times (pt v) := by rw [ht]; rfl
      exact ⟨this.1, by rw [this.2]; exact ⟨v, hv, rfl⟩⟩
    exact ends_exchange hB key a.1 t ht e
  · rintro t ⟨v, hv, ht⟩
    have : t ∈ ((rootFillN K s h).map exchange).times (pt v) := by rw [ht]; rfl
    exact ⟨this.1, by rw [this.2]; exact ⟨v, hv, rfl⟩⟩
  · have hp0 : p ≠ pt 0 := fun e => by
      obtain ⟨v, hv, e'⟩ := hp
      rw [e] at e'
      have h4 := OnePoint.coe_injective e'
      have h5 : 0 < v.im := hv
      rw [h4] at h5; simp at h5
    filter_upwards [hsm {p}ᶜ (isOpen_compl_singleton.mem_nhds hp0.symm)] with n hn
    by_contra h'
    exact hn ⟨hp, h'⟩ rfl

end IGBlueprint.Lib.N68_4Fin
