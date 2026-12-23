import IGBlueprint.Lib.N56_4FinWal
import IGBlueprint.Lib.N56_4FinCut
import IGBlueprint.Lib.N56_1FinCol
import IGBlueprint.Lib.N46_3FinBdd
import IGBlueprint.Lib.N56_2FinOrd

/-!
# Node 56.4: the lifted path between the walls

`exists_time`: the clock between the lift and the strip path. `lf_of`: the data of the strip path (`Dat`, `Vw`, `Ord` of 56.2 and 55.1) for the lift.
`bdd_dom`: after two points on neighbouring sheets the domain is bounded. `not_open`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N56_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 (upSet downSet)
open IGBlueprint.Lib.N55_1Fin (Bd Wl Vw Vs Cn Ct packed_inj wl_band)
open IGBlueprint.Lib.N56_2Fin (Dat Sh Ord Tm)
open IGBlueprint.Lib.N48_4Fin (strip stp stp_mid stp_sig stp_cont sig_mem sig_lt lt_sig)
open IGBlueprint.Lib.N29_5Fin (lt lt_strictMono pk pk_injective turn_eq_of_unbounded LiftOn)

variable {K ρ : ℝ} {a c : Passage} {d : InwardLift} {w : ℝ → ℝ} {p : Seed}

/-- The path of a valid lift is constant on no interval. -/
theorem not_const (hd : d.valid) {s t : ℝ} (h : s < t) : ∃ r ∈ Ioc s t, d.X r ≠ d.X s := by
  by_contra hn
  push Not at hn
  have h1 := hd.2.2.2.2.2.1 s t h
  refine h1.ne ?_
  unfold InwardLift.dom
  congr 2
  refine Subset.antisymm ?_ (image_mono (Iic_subset_Iic.2 h.le))
  rintro _ ⟨r, hr, rfl⟩
  rcases le_or_gt r s with h2 | h2
  · exact ⟨r, h2, rfl⟩
  · exact ⟨s, self_mem_Iic, (hn r ⟨h2, hr⟩).symm⟩

/-- **The clock between the lift and the strip path.** -/
theorem exists_time (hd : d.valid) : ∃ T : ℝ → ℝ, StrictMono T ∧ (∀ t, T t ∈ Ioo (0:ℝ) 1) ∧ (∀ q ∈ Ioo (0:ℝ) 1, ∃ t, T t = q) ∧
    ∀ t, (strip d.L).run (T t) = packed (d.L t) := by
  obtain ⟨hb, ht⟩ := N56_1Fin.re_ends hd
  have hF : ContinuousOn (fun u => pt (stp d.L u)) (Icc 0 1) := OnePoint.continuous_coe.comp_continuousOn (stp_cont hd.2.2.2.1 hb ht)
  obtain ⟨ψ, hψ⟩ := N62_7Fin.exists_clocked hF
  have hs : StrictMonoOn ψ (Icc 0 1) := hψ.strict fun x y hx hxy hy => by
    by_contra hn
    push Not at hn
    obtain ⟨x', h1, h2⟩ := exists_between hxy
    obtain ⟨y', h3, h4⟩ := exists_between h2
    have hx' : x' ∈ Ioo (0:ℝ) 1 := ⟨hx.trans_lt h1, h2.trans_le hy⟩
    have hy' : y' ∈ Ioo (0:ℝ) 1 := ⟨hx'.1.trans h3, h4.trans_le hy⟩
    obtain ⟨r, hr, h5⟩ := not_const hd (lt_strictMono hx' hy' h3)
    refine h5 ?_
    have hq := sig_mem r
    have h6 : x' < Real.sigmoid r := by rw [← sig_lt hx']; exact Real.sigmoid_lt hr.1
    have h7 : Real.sigmoid r ≤ y' := by rw [← sig_lt hy']; exact Real.sigmoid_le hr.2
    have h8 := (hn _ ⟨(h1.trans h6).le, h7.trans h4.le⟩).trans (hn x' ⟨h1.le, h2.le⟩).symm
    have h8 : stp d.L (Real.sigmoid r) = stp d.L x' := OnePoint.coe_injective h8
    rw [stp_sig, stp_mid _ hx'] at h8
    rw [← (hd.2.2.2.2.1 r).1, pk_injective h8, (hd.2.2.2.2.1 _).1]
  have hI : ∀ t, Real.sigmoid t ∈ Icc (0:ℝ) 1 := fun t => Ioo_subset_Icc_self (sig_mem t)
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine ⟨fun t => ψ (Real.sigmoid t), fun s t h => hs (hI s) (hI t) (Real.sigmoid_lt h), fun t => ⟨?_, ?_⟩, fun q hq => ?_, fun t => ?_⟩
  · have := hs h0 (hI t) (sig_mem t).1; rwa [hψ.zero] at this
  · have := hs (hI t) h1 (sig_mem t).2; rwa [hψ.one] at this
  · obtain ⟨u, hu, rfl⟩ := hψ.surj (Ioo_subset_Icc_self hq)
    have hu' : u ∈ Ioo (0:ℝ) 1 := by
      refine ⟨lt_of_le_of_ne hu.1 fun h => ?_, lt_of_le_of_ne hu.2 fun h => ?_⟩
      · rw [← h, hψ.zero] at hq; exact lt_irrefl _ hq.1
      · rw [h, hψ.one] at hq; exact lt_irrefl _ hq.2
    exact ⟨lt u, by beta_reduce; rw [sig_lt hu']⟩
  · show (Curve.ofFun _).run (ψ _) = _
    rw [hψ.run _ (hI t), stp_sig]; rfl

/-- **The lift between the walls.** -/
theorem lf_of (hK : narrow K) (hd : d.valid) (D : Dat a c (strip d.L)) (V : Vw K a c (strip d.L))
    (hup : ∀ (i : ℤ) (j : ℕ), 1 ≤ j → j < bankJ K ρ → Cl (circleDimension K ρ j) (deck i ∘ c.pos) (upSet (deck i ∘ c.pos)) (deck (i + j) ∘ a.pos))
    (hdn : ∀ (i : ℤ) (j : ℕ), 1 ≤ j → j < bankJ K ρ → Cl (circleDimension K ρ j) (deck i ∘ a.pos) (downSet (deck i ∘ a.pos)) (deck (i - j) ∘ c.pos)) :
    Lf K ρ a c d := by
  obtain ⟨T, hT, hTm, hTs, hTr⟩ := exists_time hd
  have hU : ∀ t, T t ∈ unitInterval := fun t => Ioo_subset_Icc_self (hTm t)
  have hin : ∀ {t u}, d.L t = u → T t ∈ (strip d.L).times (packed u) := fun {t u} h => ⟨hU t, by rw [hTr, h]⟩
  have hBd : ∀ t, d.L t ∈ Bd a c := fun t => D.band _ (hTm t) _ (hTr t)
  have hsh : ∀ {t i u}, d.L t = deck (-i) u → i ∈ Sh a c u := fun {t i u} h => show deck (-i) u ∈ Bd a c from h ▸ hBd t
  have hone : ∀ u, (Sh a c u).Nontrivial → ∀ i t, d.L t = deck (-i) u → T t = Tm (strip d.L) u i := fun u hu i t h => by
    have h1 := hin h
    rw [(N56_2Fin.orderStep a c _ u D hu).one i (hsh h)] at h1
    exact h1
  refine ⟨D.str, hBd, fun u hu => ?_, fun u hu i _ s t hs ht => ?_, fun s t u h1 h2 e1 e2 => ?_, fun u hu => ?_, fun s t h => ?_, hup, hdn⟩
  · have h1 := V.on u hu
    obtain ⟨q, hq, e⟩ : ((strip d.L).times (packed u)).Nonempty := by
      rw [nonempty_iff_ne_empty]; intro h
      unfold Vs Curve.visits at h1
      rw [h, encard_empty] at h1; exact absurd h1 (by norm_num)
    have hs := abs_lt.1 (N29_5Fin.abs_squeeze_lt u.re)
    have hre : ∀ r : ℝ, packed u ≠ pt (r:ℂ) ∨ squeeze u.re = r := fun r => by
      by_contra h
      push Not at h
      exact h.2 ((N29_5Fin.pk_re u).symm.trans ((congrArg Complex.re (OnePoint.coe_injective h.1)).trans (Complex.ofReal_re r)))
    have hq' : q ∈ Ioo (0:ℝ) 1 := by
      rcases N29_5Fin.Icc_cases hq with rfl | rfl | h
      · have h3 : packed u = pt ((1:ℝ):ℂ) := by rw [Complex.ofReal_one]; exact e.symm.trans D.ends.start
        have := (hre 1).resolve_left (not_not.2 h3); linarith [hs.2]
      · have h3 : packed u = pt ((-1:ℝ):ℂ) := by rw [Complex.ofReal_neg, Complex.ofReal_one]; exact e.symm.trans D.ends.finish
        have := (hre (-1)).resolve_left (not_not.2 h3); linarith [hs.1]
      · exact h
    obtain ⟨t, rfl⟩ := hTs q hq'
    exact ⟨t, packed_inj (by rw [← hTr, e])⟩
  · exact hT.injective ((hone u hu i s hs).trans (hone u hu i t ht).symm)
  · have h3 := V.all (d.L s)
    unfold intrinsicMax at h3
    rw [ite_eq_left hK.2] at h3
    have h4 : ({T s, T t, T u} : Set ℝ) ⊆ (strip d.L).times (packed (d.L s)) := by
      rintro _ (rfl | rfl | rfl)
      · exact hin rfl
      · exact hin e1.symm
      · exact hin (e1.trans e2).symm
    have h5 := (encard_le_encard h4).trans h3
    rw [encard_insert_of_notMem (by
      rintro (h | h)
      · exact (hT h1).ne h
      · exact (hT (h1.trans h2)).ne h), encard_pair (hT h2).ne] at h5
    exact absurd h5 (by norm_num)
  · have O := N56_2Fin.orderStep a c _ u D hu
    refine O.mono.imp (fun h i j s t hij hs ht => ?_) fun h i j s t hij hs ht => ?_
    · refine hT.lt_iff_lt.1 ?_
      rw [hone u hu i s hs, hone u hu j t ht]; exact h (hsh hs) (hsh ht) hij
    · refine hT.lt_iff_lt.1 ?_
      rw [hone u hu i s hs, hone u hu j t ht]; exact h (hsh hs) (hsh ht) hij
  · obtain ⟨q, hq, u, e, hu⟩ := D.off (T s) (T t) (hTm s).1.le (hT h) (hTm t).2.le
    obtain ⟨r, rfl⟩ := hTs q ⟨(hTm s).1.trans hq.1, hq.2.trans (hTm t).2⟩
    rw [hTr] at e
    exact ⟨r, ⟨hT.lt_iff_lt.1 hq.1, hT.lt_iff_lt.1 hq.2⟩, packed_inj e ▸ hu⟩

/-- **After two points on neighbouring sheets the domain is bounded.** -/
theorem bdd_dom (hd : d.valid) {r r' t : ℝ} (hrr : d.L r = deck 1 (d.L r')) (ht : r < t) (ht' : r' < t) : IsBounded (d.dom t) := by
  have hex : ∀ s, Complex.exp (d.L s) = d.X s := fun s => (hd.2.2.2.2.1 s).1
  have hl : d.L r = d.L r' + 2 * π * Complex.I := by rw [hrr]; unfold deck fullTurn; push_cast; ring
  have hX : d.X r = d.X r' := by rw [← hex, ← hex, hl, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  obtain ⟨p, q, hpq, hq, hXe, hLe⟩ : ∃ p q, p ≤ q ∧ q < t ∧ d.X p = d.X q ∧ d.L q - d.L p ≠ 0 := by
    rcases le_total r r' with h | h
    · exact ⟨r, r', h, ht', hX, by rw [hl]; simp⟩
    · exact ⟨r', r, h, ht, hX.symm, by rw [hl]; simp⟩
  by_contra hub
  have hoff : ∀ s ≤ t, d.X s ∉ d.dom t := fun s hs => N45_1Fin.dom_out t hs
  have h3 := turn_eq_of_unbounded (u := d.X) (v := fun _ => d.X p) (a := p) (b := q) (c := 0) (d := 0) hpq le_rfl hd.1.continuousOn
    continuousOn_const rfl hXe.symm isPreconnected_connectedComponentIn (fun s hs => hoff s (hs.2.trans hq.le)) (fun s _ => hoff p (hpq.trans hq.le)) hub
    (N45_1Fin.zero_dom hd t)
  have h4 : LiftOn d.X p q 0 d.L := ⟨hd.2.2.2.1.continuousOn, fun s _ => by rw [hex, sub_zero]⟩
  have h5 : LiftOn (fun _ => d.X p) 0 0 0 fun _ => d.L p := ⟨continuousOn_const, fun s _ => by rw [hex, sub_zero]⟩
  rw [h4.turn_eq hpq, h5.turn_eq le_rfl, sub_self] at h3
  exact hLe h3

/-- **The domains are bounded at last.** -/
theorem not_open (L : Lf K ρ a c d) (R : Dr d w) (hc : (Ct a c 1).Nonempty) : ¬ d.openEnd := by
  obtain ⟨u, hu, s, hs⟩ := hc
  obtain ⟨r, hr⟩ := L.wall u (.inr hu)
  obtain ⟨r', hr'⟩ := L.wall (a.pos s) (.inl ⟨s, rfl⟩)
  intro h
  refine h (max r r' + 1) ?_
  unfold InwardLift.regionAt
  rw [R.phys]
  refine bdd_dom R.val (r := r) (r' := r') ?_ (by linarith [le_max_left r r']) (by linarith [le_max_right r r'])
  rw [hr, hr']; exact_mod_cast hs.symm

end IGBlueprint.Lib.N56_4Fin
