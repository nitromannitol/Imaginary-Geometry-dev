import IGBlueprint.Lib.N51_3FinEar
import IGBlueprint.Lib.N17_3FinPath
import IGBlueprint.Lib.N33_1FinHoDet

/-!
# Node 51.3: the continuous tour

`BTree.tour`: branches with the properties `BTree`, small suffixes and a dense countable set of labels have a tour in the sense of the
blueprint. The clock of the tour is a sum over the branches of the parts which are not after the given point (`Twig.pos'`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology

namespace IGBlueprint.Lib.N51_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N1_1 (Lc Lc_part Lc_nonneg)
open IGBlueprint.Lib.StrongMarkov (prefix_trans)
open IGBlueprint.Lib.N17_3Fin (Clocked clocked_fun)

attribute [local instance] CurveBorel.sphMetric

local notation "I" => unitInterval

variable {S : Set Sph} {B : Sph → Curve}

theorem exists_weight {ι : Type*} [Countable ι] [Nonempty ι] : ∃ w : ι → ℝ, Twig.Weight w := by
  haveI := Encodable.ofCountable ι
  obtain ⟨w, hw, c, hc, -⟩ := posSumOfEncodable one_pos ι
  have hc0 : 0 < c := by
    rw [← hc.tsum_eq]
    exact hc.summable.tsum_pos (fun i => (hw i).le) (Classical.arbitrary ι) (hw _)
  exact ⟨fun i => w i / c, fun i => div_pos (hw i) hc0, by have := hc.div_const c; rwa [div_self hc0.ne'] at this⟩

namespace Twig

variable {ι : Type*} {T : Twig ι} {w : ι → ℝ}

theorem Weight.zero (i : ι) : T.pos' w (i, 0) = 0 := by
  have hA : (i, (0:ℝ)) ∈ T.Pt := ⟨le_rfl, (T.Lpos i).le⟩
  have : ∀ k, T.lev k (i, 0) = 0 := fun k => by
    refine le_antisymm (T.lev_le hA ⟨le_rfl, zero_le_one⟩ ?_) (T.lev_mem hA k).1
    rw [zero_mul]; exact T.not_lt_zero le_rfl i
  unfold pos'
  simp [this]

theorem Weight.top (hw : Weight w) {o : ι} (ho : T.s o = 0) : T.pos' w (o, T.L o) = 1 := by
  have hA : (o, T.L o) ∈ T.Pt := ⟨(T.Lpos o).le, le_rfl⟩
  have : ∀ k, T.lev k (o, T.L o) = 1 := fun k => by
    refine le_antisymm (T.lev_mem hA k).2 (T.le_lev ⟨zero_le_one, le_rfl⟩ ?_)
    rw [one_mul]
    rintro (⟨h1, h2⟩ | ⟨h1, h2, h3⟩)
    · simp only at h1 h2
      have h3 : T.κ o k = T.L o := le_antisymm (T.le _ _) (by rcases h1 with h1 | h1 <;> linarith)
      have hne : o ≠ k := by rintro rfl; exact absurd h2 (_root_.lt_irrefl _)
      have h4 := T.miss o k hne h3
      rw [ho] at h4
      have h5 := T.sep o k hne
      rw [ho] at h5
      rcases lt_or_gt_of_ne h5 with h6 | h6
      · rcases h4.2 h6 with h7 | h7 <;> linarith
      · rcases h4.1 h6 with h7 | h7 <;> linarith
    · have := h3.2
      simp only [ho] at this
      rcases this with h | h <;> linarith [h.1, h.2.1, h.2.2]
  unfold pos'
  simp only [this, mul_one]
  exact hw.sum.tsum_eq

end Twig

/-- **The tour.** -/
theorem BTree.tour (h : BTree S B) (hp : pole ∈ S) (hd : frontier half ⊆ closure S) (hs : Sfx S B)
    (h0 : pt 0 ∈ S → B (pt 0) = Curve.const (pt 0)) {e : BoundaryList} (he : range e = S) :
    ∃ (Z : Curve) (v : Curve → ℝ), BoundaryTree.tours (fun n => B (e n)) e Z v := by
  classical
  set T := h.twig hp with hT
  haveI : Countable (Lab S) := by
    have : S.Countable := he ▸ countable_range e
    exact (this.mono fun v (hv : v ∈ S ∧ v ≠ pt 0) => hv.1).to_subtype
  haveI : Nonempty (Lab S) := ⟨lp hp⟩
  obtain ⟨w, hw⟩ := exists_weight (ι := Lab S)
  have heS : ∀ n, e n ∈ S := fun n => he ▸ mem_range_self n
  set E : Lab S → Set ℝ := fun i => {ℓ | at' B i ℓ ∈ half} with hE
  have hEd : T.Dns E := by
    intro i r r' hr hrr hr'
    have hL := h.len' i
    obtain ⟨u, hu, hu1, -⟩ := h.fresh i i.2.1 i.2.2 (r / Lc (B i)) (r' / Lc (B i)) (div_nonneg hr hL.le) (div_lt_div_of_pos_right hrr hL)
      ((div_le_one hL).2 hr')
    refine ⟨u * Lc (B i), ⟨(div_lt_iff₀ hL).1 hu.1, (lt_div_iff₀ hL).1 hu.2⟩, ?_⟩
    show (B i).run _ ∈ half
    rwa [mul_div_cancel_right₀ _ hL.ne']
  obtain ⟨Zf, hZc, hZ⟩ := hw.extend (T := T) (fun ε hε => h.fine hp hd hs ε hε) hEd
  obtain ⟨φ, hφ⟩ := clocked_fun hZc
  set Z := Curve.ofFun Zf with hZdef
  -- the clock on the beginnings
  have hv : ∃ v : Curve → ℝ, ∀ (i : Lab S) (A : Curve), A.Prefix (B i) → v A = φ (T.pos' w (i, Lc A)) := by
    have : ∀ A : Curve, ∃ y, ∀ i : Lab S, A.Prefix (B i) → y = φ (T.pos' w (i, Lc A)) := by
      intro A
      by_cases hA : ∃ i : Lab S, A.Prefix (B i)
      · obtain ⟨i, hi⟩ := hA
        refine ⟨_, fun j hj => congrArg φ ((hw.eq_iff (T := T) (A := (i, Lc A)) (B := (j, Lc A)) ⟨Lc_nonneg A, len_le hi⟩ ⟨Lc_nonneg A, len_le hj⟩).1 ⟨rfl, ?_⟩)⟩
        refine h.le_com (Lc_nonneg A) (len_le hi) (len_le hj) ?_
        rw [← eq_bg (h.len' i) hi, ← eq_bg (h.len' j) hj]
      · exact ⟨0, fun i hi => (hA ⟨i, hi⟩).elim⟩
    choose v hv using this
    exact ⟨v, fun i A => hv A i⟩
  obtain ⟨v, hv⟩ := hv
  have ptm : ∀ (i : Lab S) (A : Curve), A.Prefix (B i) → (i, Lc A) ∈ T.Pt := fun i A hA => ⟨Lc_nonneg A, len_le hA⟩
  have fin : ∀ (i : Lab S) (A : Curve), A.Prefix (B i) → at' B i (Lc A) = A.finish := fun i A hA => by
    conv_rhs => rw [eq_bg (h.len' i) hA]
    exact (bg_finish (h.len' i) (Lc_nonneg A) (len_le hA)).symm
  -- the events
  have ev : ∀ A ∈ BoundaryTree.events (fun n => B (e n)), A.finish ∈ half ∧ ∃ i : Lab S, A.Prefix (B i) := by
    rintro A ⟨hA, n, hn⟩
    refine ⟨hA, ⟨e n, heS n, fun e' => ?_⟩, hn⟩
    simp only [e'] at hn
    rw [h0 (e' ▸ heS n)] at hn
    rw [prefix_const hn] at hA
    exact N7_3Fin.realPt_not_half 0 (by rw [N7_3Fin.realPt_zero]; exact hA)
  have ev' : ∀ A ∈ T.Evs E, ∃ C ∈ BoundaryTree.events (fun n => B (e n)), C.Prefix (B A.1) ∧ Lc C = A.2 := by
    rintro ⟨i, ℓ⟩ ⟨⟨h1, h2⟩, h3⟩
    obtain ⟨n, hn⟩ : (i : Sph) ∈ range e := he ▸ i.2.1
    have h4 := bg_prefix (h.len' i) h1 h2
    refine ⟨bg (B i) ℓ, ⟨?_, n, by simp only [hn]; exact h4⟩, h4, bg_len (h.len' i) h1 h2⟩
    rw [bg_finish (h.len' i) h1 h2]; exact h3
  have evne : ∀ A ∈ BoundaryTree.events (fun n => B (e n)), A.finish ≠ pt 0 := fun A hA e' =>
    N7_3Fin.realPt_not_half 0 (by rw [N7_3Fin.realPt_zero, ← e']; exact hA.1)
  -- density
  have hden : ∀ s s' : ℝ, 0 ≤ s → s < s' → s' ≤ 1 → ∃ A ∈ T.Evs E, T.pos' w A ∈ Ioo s s' := by
    intro s s' h1 h2 h3
    have h4 := hw.dense hEd (⟨by linarith, by linarith⟩ : (s + s') / 2 ∈ Icc (0:ℝ) 1)
    obtain ⟨_, h5, A, hA, rfl⟩ := mem_closure_iff_nhds.1 h4 _ (Ioo_mem_nhds (a := s) (b := s') (by linarith) (by linarith))
    exact ⟨A, hA, h5⟩
  have maps : ∀ A ∈ T.Pt, T.pos' w A ∈ I := fun A hA => hw.mem hA
  -- the clock does not stop
  have hφs : ∀ s ∈ I, ∀ t ∈ I, s < t → φ s < φ t := by
    intro s hs t ht hst
    refine lt_of_le_of_ne (hφ.mono hs ht hst.le) fun heq => ?_
    have hcon : ∀ r ∈ Icc s t, Zf r = Zf s := fun r hr => by
      have hrI : r ∈ I := ⟨hs.1.trans hr.1, hr.2.trans ht.2⟩
      rw [← hφ.run r hrI, ← hφ.run s hs]
      exact congrArg _ (le_antisymm (heq ▸ hφ.mono hrI ht hr.2) (hφ.mono hs hrI hr.1))
    obtain ⟨A, hA, h1⟩ := hden s ((s + t) / 2) hs.1 (by linarith) (by linarith [ht.2])
    obtain ⟨⟨k, b⟩, hC, h2⟩ := hden ((s + t) / 2) t (by linarith [hs.1]) (by linarith) ht.2
    obtain ⟨r, r0, r1, r2⟩ := Twig.piece hA.1 hC.1 ((hw.lt_iff hA.1 hC.1).2 (h1.2.trans h2.1))
    simp only at r1 r2
    have hbL : b ≤ Lc (B k) := hC.1.2
    have hL := h.len' k
    have hall : ∀ ℓ ∈ Icc r b, at' B k ℓ = Zf s := by
      intro ℓ hℓ
      have hm : (k, ℓ) ∈ T.Pt := ⟨r0.trans hℓ.1, hℓ.2.trans hbL⟩
      rw [← hZ (k, ℓ) hm]
      refine hcon _ ⟨h1.1.le.trans ?_, ?_⟩
      · refine hw.mono hA.1 hm fun h3 => r2 ?_
        rcases hℓ.1.lt_or_eq with h4 | h4
        · exact T.lt_trans ((T.lt_same (hℓ.1.trans (hℓ.2.trans hbL))).2 h4) h3
        · rw [h4]; exact h3
      · refine (hw.mono hm hC.1 fun h3 => ?_).trans h2.2.le
        exact absurd ((T.lt_same hbL).1 h3) (not_lt.2 hℓ.2)
    obtain ⟨u, hu, -, hu2⟩ := h.fresh k k.2.1 k.2.2 (r / Lc (B k)) (b / Lc (B k)) (div_nonneg r0 hL.le) (div_lt_div_of_pos_right r1 hL)
      ((div_le_one hL).2 hbL)
    refine hu2 ⟨r / Lc (B k), ⟨div_nonneg r0 hL.le, le_rfl⟩, ?_⟩
    have g1 := hall r ⟨le_rfl, r1.le⟩
    have g2 := hall (u * Lc (B k)) ⟨((div_lt_iff₀ hL).1 hu.1).le, ((lt_div_iff₀ hL).1 hu.2).le⟩
    unfold at' at g1 g2
    rw [mul_div_cancel_right₀ _ hL.ne'] at g2
    exact g1.trans g2.symm
  have tr : Z.trace = Zf '' I := by
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨s, hs, rfl⟩ := hφ.surj ht
      exact ⟨s, hs, (hφ.run s hs).symm⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨φ s, hφ.maps hs, hφ.run s hs⟩
  have Z0 : Zf 0 = pt 0 := by
    have := hZ (lp hp, 0) ⟨le_rfl, (T.Lpos _).le⟩
    rw [Twig.Weight.zero] at this
    rw [this]; exact h.at_zero _ le_rfl
  have Z1 : Zf 1 = pole := by
    have := hZ (lp hp, T.L (lp hp)) ⟨(T.Lpos _).le, le_rfl⟩
    rw [hw.top (sg_lp hp)] at this
    rw [this]; exact h.at_end _
  have hsk : Z.trace = BoundaryTree.skeleton fun n => B (e n) := by
    rw [tr]
    have hcl : IsClosed (Zf '' I) := (isCompact_Icc.image_of_continuousOn hZc).isClosed
    have hin : ∀ (i : Lab S) ℓ, 0 ≤ ℓ → ℓ ≤ Lc (B i) → at' B i ℓ ∈ Zf '' I := fun i ℓ h1 h2 =>
      ⟨_, maps (i, ℓ) ⟨h1, h2⟩, hZ (i, ℓ) ⟨h1, h2⟩⟩
    refine Subset.antisymm ?_ (hcl.closure_subset_iff.2 (union_subset ?_ (iUnion_subset fun n => ?_)))
    · rintro _ ⟨s, hs, rfl⟩
      have h1 : s ∈ closure (T.pos' w '' T.Evs E) := hw.dense hEd hs
      have h2 := (hZc s hs).mono (show T.pos' w '' T.Evs E ⊆ I by rintro _ ⟨A, hA, rfl⟩; exact maps A hA.1)
      refine closure_mono ?_ (h2.mem_closure_image h1)
      rintro _ ⟨_, ⟨⟨i, ℓ⟩, hA, rfl⟩, rfl⟩
      rw [hZ _ hA.1]
      obtain ⟨n, hn⟩ : (i : Sph) ∈ range e := he ▸ i.2.1
      exact Or.inr (mem_iUnion.2 ⟨n, by simp only [hn]; exact h.at_mem i hA.1.1 hA.1.2⟩)
    · refine hd.trans (hcl.closure_subset_iff.2 fun x hx => ?_)
      by_cases hx0 : x = pt 0
      · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by rw [Z0, hx0]⟩
      · have := hin ⟨x, hx, hx0⟩ _ (h.len' ⟨x, hx, hx0⟩).le le_rfl
        rwa [h.at_end] at this
    · by_cases hx0 : e n = pt 0
      · simp only [hx0]
        rw [h0 (hx0 ▸ heS n)]
        rintro x ⟨t, ht, rfl⟩
        have h1 : (Curve.const (pt 0)).run t = pt 0 := by
          rw [← N1_1J.part_finish (Curve.const (pt 0)) 0 t]; exact prefix_const ⟨t, ht, rfl⟩
        exact ⟨0, ⟨le_rfl, zero_le_one⟩, by rw [Z0, h1]⟩
      · rintro x ⟨t, ht, rfl⟩
        have hL := h.len' ⟨e n, heS n, hx0⟩
        have := hin ⟨e n, heS n, hx0⟩ (t * Lc (B (e n))) (mul_nonneg ht.1 hL.le) (mul_le_of_le_one_left hL.le ht.2)
        unfold at' at this
        rwa [mul_div_cancel_right₀ _ hL.ne'] at this
  have vord : ∀ A ∈ BoundaryTree.events (fun n => B (e n)), ∀ A' ∈ BoundaryTree.events (fun n => B (e n)),
      BoundaryTree.earlier (fun n => B (e n)) e A A' ↔ v A < v A' := by
    intro A hA A' hA'
    obtain ⟨-, i, hi⟩ := ev A hA
    obtain ⟨-, j, hj⟩ := ev A' hA'
    rw [h.earlier_iff hp h0 he hi hj (evne A hA) (evne A' hA'), hw.lt_iff (ptm i A hi) (ptm j A' hj), hv i A hi, hv j A' hj]
    constructor
    · exact hφs _ (maps _ (ptm i A hi)) _ (maps _ (ptm j A' hj))
    · intro h1
      by_contra! h2
      exact absurd (hφ.mono (maps _ (ptm j A' hj)) (maps _ (ptm i A hi)) h2) (not_le.2 h1)
  refine ⟨Z, v, ⟨?_, ?_, ?_⟩, hsk, fun A hA => ?_, ?_, ?_, vord⟩
  · rw [hφ.ends.1, Z0]
  · rw [hφ.ends.2, Z1]
  · rw [hsk]
    refine closure_minimal (union_subset frontier_subset_closure (iUnion_subset fun n => ?_)) isClosed_closure
    by_cases hx0 : e n = pt 0
    · simp only [hx0]
      rw [h0 (hx0 ▸ heS n)]
      rintro x ⟨t, ht, rfl⟩
      rw [← N1_1J.part_finish (Curve.const (pt 0)) 0 t, prefix_const ⟨t, ht, rfl⟩]
      exact N4_1.pt_mem_closure_half (by simp)
    · exact h.trace _ (heS n) hx0
  · obtain ⟨-, i, hi⟩ := ev A hA
    rw [hv i A hi]
    refine ⟨hφ.maps (maps _ (ptm i A hi)), ?_⟩
    rw [hφ.run _ (maps _ (ptm i A hi)), hZ _ (ptm i A hi)]
    exact fin i A hi
  · refine Subset.antisymm (closure_minimal ?_ isClosed_Icc) fun t ht => ?_
    · rintro _ ⟨A, hA, rfl⟩
      obtain ⟨-, i, hi⟩ := ev A hA
      rw [hv i A hi]; exact hφ.maps (maps _ (ptm i A hi))
    · rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨a, b, ha, hab, hb, ha', hb'⟩ : ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧ t - ε < a ∧ b < t + ε := by
        rcases le_or_gt t (1/2) with h1 | h1
        · refine ⟨t, min (t + ε/2) 1, ht.1, lt_min (by linarith) (by linarith), min_le_right _ _, by linarith, (min_le_left _ _).trans_lt (by linarith)⟩
        · refine ⟨max (t - ε/2) 0, t, le_max_right _ _, max_lt (by linarith) (by linarith), ht.2, lt_of_lt_of_le (by linarith) (le_max_left _ _), by linarith⟩
      obtain ⟨s, hs, rfl⟩ := hφ.surj ⟨ha, hab.le.trans hb⟩
      obtain ⟨s', hs', rfl⟩ := hφ.surj ⟨ha.trans hab.le, hb⟩
      have hss : s < s' := by
        by_contra! h1
        exact absurd (hφ.mono hs' hs h1) (not_le.2 hab)
      obtain ⟨A, hA, h1⟩ := hden s s' hs.1 hss hs'.2
      obtain ⟨C, hC, hC1, hC2⟩ := ev' A hA
      refine ⟨v C, mem_image_of_mem _ hC, ?_⟩
      have eA : (A.1, Lc C) = A := by rw [hC2]
      rw [hv A.1 C hC1, eA, Real.dist_eq, abs_lt]
      have l1 := hφ.mono hs (maps A hA.1) h1.1.le
      have l2 := hφ.mono (maps A hA.1) hs' h1.2.le
      constructor <;> linarith
  · intro A hA A' hA' heq
    obtain ⟨-, i, hi⟩ := ev A hA
    obtain ⟨-, j, hj⟩ := ev A' hA'
    rw [hv i A hi, hv j A' hj] at heq
    have h1 : T.pos' w (i, Lc A) = T.pos' w (j, Lc A') := by
      rcases lt_trichotomy (T.pos' w (i, Lc A)) (T.pos' w (j, Lc A')) with h1 | h1 | h1
      · exact absurd heq (hφs _ (maps _ (ptm i A hi)) _ (maps _ (ptm j A' hj)) h1).ne
      · exact h1
      · exact absurd heq.symm (hφs _ (maps _ (ptm j A' hj)) _ (maps _ (ptm i A hi)) h1).ne
    obtain ⟨h2, h3⟩ := (hw.eq_iff (ptm i A hi) (ptm j A' hj)).2 h1
    simp only at h2 h3
    rw [eq_bg (h.len' i) hi, eq_bg (h.len' j) hj, ← h2]
    exact h.com_eq (Lc_nonneg _) h3

end IGBlueprint.Lib.N51_3Fin
