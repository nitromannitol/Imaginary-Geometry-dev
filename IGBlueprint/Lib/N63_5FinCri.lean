import IGBlueprint.Lib.N63_5FinPrd
import IGBlueprint.Lib.N63_5FinPar
import IGBlueprint.Lib.N56_9FinArmTop
import IGBlueprint.Lib.N60_2FinCov
import IGBlueprint.Lib.N57_2FinPhi

/-!
# Node 63.5: the stopping law in terms of the first visit

`law_iff`: for simple banks the law of the stops holds exactly if the first visit of the stop set is attained by each bank.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N63_5Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_7Fin (up up_cont up_ne up_inj)
open IGBlueprint.Lib.N56_9Fin (Ban stopSet img img_run img_part map_img part_mid exists_cand zero_nmem pole_nmem firstTime_mem_I)
open IGBlueprint.Lib.StrongMarkov (phr phr_zero phr_one phr_mem monotone_phr continuous_phr run_phr)

variable {K : ℝ} {w : Word} {u : ℂ} {g : HField} {s e : Side} {n : ℤ} {c : Curve}

/-- The first visit is attained. -/
def Att (w : Word) (u : ℂ) (Z : BankPair) : Prop :=
  ∀ s : Side, (Z s).run ((Z s).firstTime (stopSet w s.opp (s.select 0 (-1)) u)) ∈ stopSet w s.opp (s.select 0 (-1)) u

/-- **The cover is not constant on a part of a simple curve.** -/
theorem not_const (hu : u ∈ H) (hs : c.Simple) (h0 : c.start = pt 0) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) {q : Sph} :
    ¬ ∀ t ∈ Icc a b, coverIn u (c.run t) = q := by
  intro h
  have hI : ∀ t ∈ Ioo a b, t ∈ Icc (0 : ℝ) 1 := fun t ht => ⟨ha.trans ht.1.le, ht.2.le.trans hb⟩
  have hne : ∀ t ∈ Ioo a b, c.run t ≠ pt 0 := fun t ht h1 => by
    have h2 : t = 0 := hs (hI t ht) ⟨le_rfl, zero_le_one⟩ (h1.trans h0.symm)
    exact absurd ht.1 (by rw [h2]; exact not_lt.2 ha)
  obtain ⟨m, hm⟩ := nonempty_Ioo.2 hab
  have hc : (range fun k : ℤ => up (lg (c.run m) + k * (2 * π * Complex.I))).Countable := countable_range _
  have hsub : c.run '' Ioo a b ⊆ range fun k : ℤ => up (lg (c.run m) + k * (2 * π * Complex.I)) := by
    rintro _ ⟨t, ht, rfl⟩
    have h1 := (h t ⟨ht.1.le, ht.2.le⟩).trans (h m ⟨hm.1.le, hm.2.le⟩).symm
    have e1 : ∀ x : Sph, x ≠ pt 0 → coverIn u x = diskToHalf u (pt (cis (2 * u.arg) * Complex.exp (lg x))) := fun x hx => by
      conv_lhs => rw [← up_lg hx]
      show diskToHalf u (coverDisk u _) = _
      rw [N60_2Fin.cover_up]
    rw [e1 _ (hne t ht), e1 _ (hne m hm)] at h1
    have h2 := OnePoint.coe_injective (N36_2Fin.inj_toHalf hu h1)
    have h3 := mul_left_cancel₀ (Complex.exp_ne_zero _) h2
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 h3
    refine ⟨k, ?_⟩
    show up _ = _
    rw [← hk, up_lg (hne t ht)]
  have h1 : (c.run '' Ioo a b).Countable := hc.mono hsub
  have h2 : (Ioo a b).Countable := countable_of_injective_of_countable_image (hs.mono hI) h1
  exact (Cardinal.Real.Ioo_countable_iff.not.2 (not_le.2 hab)) h2

theorem first_le {S : Set Sph} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (h : c.run t ∈ S) : c.firstTime S ≤ t :=
  csInf_le ⟨0, by
    rintro t (rfl | ht)
    · exact zero_le_one
    · exact ht.1.1⟩ (Or.inr ⟨ht, h⟩)

/-- The time of a candidate is the clock time of a visit. -/
theorem cand_time (hu : u ∈ H) (h : Ban u (geometricBanks K w u g s)) {a : StopAccess} (ha : a ∈ stopCandidates K w u g s (stoppedBank K w u g s)) :
    ∃ t ∈ Ioo (0 : ℝ) 1, (geometricBanks K w u g s).run t ∈ stopSet w s.opp (s.select 0 (-1)) u ∧ a.time = phr (img _ _ h.cont) t := by
  obtain ⟨hm, hsh, t, ht, hv, hlap, hpart⟩ := ha
  have htI : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
  have hL := h.clock_pos hu
  refine ⟨t, ht, ⟨?_, ?_⟩, ?_⟩
  · rw [← hv, hm.2.2.2.1]; exact ⟨_, ⟨hm.2.2.2.2.1, hm.2.2.2.2.2.1⟩, rfl⟩
  · rw [← hsh]; exact hlap
  · have hXL : 0 < N1_1.Lc (stoppedBank K w u g s) := by
      rw [show stoppedBank K w u g s = Curve.ofRaw (img _ _ h.cont) from map_img h.cont]; exact StrongMarkov.Lc_ofRaw_pos hL
    have ha' : a.time ∈ Icc (0 : ℝ) 1 := ⟨hm.2.1.1.le, hm.2.1.2.le⟩
    have hp := hpart.trans (img_part h.cont hL htI).symm
    rcases le_total a.time (phr (img _ _ h.cont) t) with h1 | h1
    · exact (part_mid ha' (phr_mem _ t) h1 le_rfl hXL hp).symm
    · exact part_mid (phr_mem _ t) ha' h1 le_rfl hXL hp.symm

/-- **The law of the stops, for simple banks.** -/
theorem law_iff (hu : u ∈ H) (hb : ∀ s, Ban u (geometricBanks K w u g s)) (hs : ∀ s, (geometricBanks K w u g s).Simple) :
    stoppingLaw K w u g ↔ Att w u (geometricBanks K w u g) := by
  constructor
  · intro hl s
    have h := hb s
    have hL := h.clock_pos hu
    obtain ⟨ha, hmin, -⟩ := hl s
    obtain ⟨t, ht, htS, hat⟩ := cand_time hu h ha
    have htI : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
    set S := stopSet w s.opp (s.select 0 (-1)) u with hS
    set c := geometricBanks K w u g s with hc
    set p := img _ c h.cont with hp
    have hle : ∀ t' ∈ Icc (0 : ℝ) 1, c.run t' ∈ S → phr p t ≤ phr p t' := fun t' h1 h2 => by
      have h3 : t' ≠ 0 := fun h0 => zero_nmem hu (by rw [h0, show c.run 0 = pt 0 from h.start] at h2; exact h2)
      have h4 : t' ≠ 1 := fun h0 => pole_nmem hu (by rw [h0, show c.run 1 = pole from h.finish] at h2; exact h2)
      obtain ⟨b, hb, hbt⟩ := exists_cand hu h ⟨h1.1.lt_of_ne h3.symm, h1.2.lt_of_ne h4⟩ h2
      exact hat.symm.trans_le ((hmin.2 ⟨b, hb, rfl⟩).trans_eq hbt)
    have hτI : c.firstTime S ∈ Icc (0 : ℝ) 1 := firstTime_mem_I c S
    have h1 : c.firstTime S ≤ t := first_le htI htS
    have h2 : phr p t ≤ phr p (c.firstTime S) := by
      have hcl : IsClosed {y : ℝ | phr p t ≤ phr p y} := isClosed_le continuous_const (continuous_phr p)
      refine hcl.closure_subset_iff.2 ?_ (csInf_mem_closure ⟨1, mem_insert _ _⟩ ⟨0, by
        rintro t (rfl | ht)
        · exact zero_le_one
        · exact ht.1.1⟩)
      rintro y (rfl | hy)
      · show phr p t ≤ phr p 1; exact monotone_phr p ht.2.le
      · exact hle y hy.1 hy.2
    have h3 : c.firstTime S = t := by
      by_contra hne
      have hlt := lt_of_le_of_ne h1 hne
      refine not_const (q := coverIn u (c.run t)) hu (hs s) h.start hτI.1 hlt ht.2.le fun r hr => ?_
      have hrI : r ∈ Icc (0 : ℝ) 1 := ⟨hτI.1.trans hr.1, hr.2.trans ht.2.le⟩
      have h4 : phr p r = phr p t := le_antisymm (monotone_phr p hr.2) (h2.trans (monotone_phr p hr.1))
      rw [← img_run h.cont hrI, ← img_run h.cont htI, ← run_phr hL r, ← run_phr hL t, h4]
    show c.run (c.firstTime S) ∈ S
    rw [h3]; exact htS
  · intro hA s
    have h := hb s
    have hL := h.clock_pos hu
    have hτ := hA s
    set S := stopSet w s.opp (s.select 0 (-1)) u with hS
    set c := geometricBanks K w u g s with hc
    set p := img _ c h.cont with hp
    have hτI : c.firstTime S ∈ Icc (0 : ℝ) 1 := firstTime_mem_I c S
    have h3 : c.firstTime S ≠ 0 := fun h0 => zero_nmem hu (by rw [h0, show c.run 0 = pt 0 from h.start] at hτ; exact hτ)
    have h4 : c.firstTime S ≠ 1 := fun h0 => pole_nmem hu (by rw [h0, show c.run 1 = pole from h.finish] at hτ; exact hτ)
    have hτ' : c.firstTime S ∈ Ioo (0 : ℝ) 1 := ⟨hτI.1.lt_of_ne h3.symm, hτI.2.lt_of_ne h4⟩
    obtain ⟨a, ha, hat⟩ := exists_cand hu h hτ' hτ
    have hl : IsLeast (StopAccess.time '' stopCandidates K w u g s (stoppedBank K w u g s)) a.time := by
      refine ⟨⟨a, ha, rfl⟩, ?_⟩
      rintro _ ⟨b, hb, rfl⟩
      obtain ⟨t, ht, htS, hbt⟩ := cand_time hu h hb
      rw [hat, hbt]
      exact monotone_phr p (first_le ⟨ht.1.le, ht.2.le⟩ htS)
    have hm : matchingAccess K w u g s ∈ stopCandidates K w u g s (stoppedBank K w u g s) ∧
        IsLeast (StopAccess.time '' stopCandidates K w u g s (stoppedBank K w u g s)) (matchingAccess K w u g s).time :=
      Classical.epsilon_spec (p := fun a : StopAccess => a ∈ stopCandidates K w u g s (stoppedBank K w u g s) ∧
        IsLeast (StopAccess.time '' stopCandidates K w u g s (stoppedBank K w u g s)) a.time) ⟨a, ha, hl⟩
    refine ⟨hm.1, hm.2, c.firstTime S, hτ', ?_, ?_⟩
    · exact N4_5B.simple_part (hs s) le_rfl hτ'.1 hτI.2
    · show (c.part 0 (c.firstTime S)).map (coverIn u) = (stoppedBank K w u g s).part 0 (matchingAccess K w u g s).time
      rw [hm.2.unique hl, hat]
      exact (img_part h.cont hL hτI).symm

end IGBlueprint.Lib.N63_5Fin
