import IGBlueprint.Lib.N78_MzjOpb

/-! Node 78.1, `opening`: `ordered_ae_op`, the windows and the injectivity (`Lib/N78_1Opening.lean` of the other group, team/x2, 85702cb5, l. 3809 to 5021, text and names unchanged but
for the suffix `_op` of `ordered_ae`, `translate_zero`, `stub_prefix`, names which other files of our tree have too) -/

section
/-! `ordered_ae_op` of the root of `opening` (node 78.1), proved over the data modules themselves. The words of 78.1 carry
their own copies of the definitions of `S77OrderedData` (identical text), so the two cannot be imported together:
`liftA`, `liftB` and the statement below are written word for word as in the words and the root. The proof is the
ordering of the held lifts from node 77.1. -/


set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3

variable (p : PairParameters) (P : Measure DirectedPair)

theorem ordered_ae_op (hp : p.good) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u) :
    ∀ᵐ x ∂P, orderedLifts (liftA x) (liftB x) x :=
  IGBlueprint.Lib.N77_1Fin.lifts_ordered p P hP


end IGBlueprint.E3

end
end

section
/-! The deterministic part of `good_times_pos` (E6c of node 78.1), by w1: `goodTimes_of_window` (no ribbon words) and
`goodTimes_of_ribbons`, whose hypotheses are the clauses of the 77.4 ribbon event that are used.

`(lo j, hi j)` are times on the two paths, `U j` sets holding the points of these windows and nothing else of either path.
If the two windows are simple and the parts before and after them do not meet across, good times exist.

In the application (pair support of 77.5 over 77.4) the window of the first path is its middle between the two stubs, that
of the second one its exterior part from the LAST visit of the entry to the first visit of the exit, and `U j` are the two
disjoint ribbons. `hsides` and `hout` need that the pocket parts of the second path lie in the two filled stubs: this is
not a consequence of the confinement of the exterior part (tasks/77.4/POCKETS.md), it is part of the event there. -/


set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3

theorem goodTimes_of_window (x : DirectedPair) (lo hi : Bool → ℝ) (U : Bool → Set Sph)
    (h0 : ∀ j, 0 ≤ lo j ∧ lo j < hi j ∧ hi j ≤ 1) (hU : Disjoint (U false) (U true))
    (hin : ∀ j, MapsTo (pr x j).run (Ioo (lo j) (hi j)) (U j))
    (hout : ∀ i j, ∀ t ∈ Icc (0 : ℝ) 1, t ∉ Ioo (lo i) (hi i) → (pr x i).run t ∉ U j)
    (hinj : ∀ j, InjOn (pr x j).run (Ioo (lo j) (hi j)))
    (hsides : ∀ i j, Disjoint ((pr x i).run '' Icc 0 (lo i)) ((pr x j).run '' Icc (hi j) 1)) :
    ∃ I, goodTimes x I := by
  have hq : ∀ j, ∃ q : ℚ × ℚ, lo j < q.1 ∧ (q.1 : ℝ) < q.2 ∧ (q.2 : ℝ) < hi j := by
    intro j
    obtain ⟨a, ha, ha'⟩ := exists_rat_btwn (h0 j).2.1
    obtain ⟨b, hb, hb'⟩ := exists_rat_btwn ha'
    exact ⟨(a, b), ha, hb, hb'⟩
  choose I hI using hq
  refine ⟨I, fun j => ⟨(h0 j).1.trans_lt (hI j).1, (hI j).2.1, (hI j).2.2.trans_le (h0 j).2.2⟩,
    fun a ha j => ?_⟩
  have haw : ∀ j, a j ∈ Ioo (lo j) (hi j) := fun j =>
    ⟨(hI j).1.trans (ha j).1, (ha j).2.trans (hI j).2.2⟩
  have ha01 : ∀ j, a j ∈ Icc (0 : ℝ) 1 := fun j =>
    ⟨(h0 j).1.trans (haw j).1.le, (haw j).2.le.trans (h0 j).2.2⟩
  refine ⟨?_, fun i => ?_⟩
  · ext t
    constructor
    · rintro ⟨ht, he⟩
      by_cases h : t ∈ Ioo (lo j) (hi j)
      · exact hinj j h (haw j) he
      · exact absurd (he ▸ hin j (haw j)) (hout j j t ht h)
    · rintro rfl
      exact ⟨ha01 j, rfl⟩
  · rw [Set.disjoint_left]
    rintro p ⟨t, ht, rfl⟩ ⟨u, hu, hue⟩
    have ht01 : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.le.trans (ha01 j).2⟩
    have hu01 : u ∈ Icc (0 : ℝ) 1 := ⟨(ha01 i).1.trans hu.1, hu.2⟩
    have hUd : ∀ k l : Bool, k ≠ l → Disjoint (U k) (U l) := by
      intro k l hkl
      cases k <;> cases l
      exacts [absurd rfl hkl, hU, hU.symm, absurd rfl hkl]
    by_cases hT : t ∈ Ioo (lo j) (hi j)
    · by_cases hS : u ∈ Ioo (lo i) (hi i)
      · by_cases hij : i = j
        · subst hij
          have := hinj i hS hT hue
          exact absurd (this ▸ hu.1) (not_le.2 ht.2)
        · exact Set.disjoint_left.1 (hUd j i (Ne.symm hij)) (hin j hT) (hue ▸ hin i hS)
      · exact hout i j u hu01 hS (hue ▸ hin j hT)
    · by_cases hS : u ∈ Ioo (lo i) (hi i)
      · exact hout j i t ht01 hT (hue ▸ hin i hS)
      · have htl : t ≤ lo j := by
          by_contra h
          exact hT ⟨not_le.1 h, ht.2.trans (haw j).2⟩
        have huh : hi i ≤ u := by
          by_contra h
          exact hS ⟨(haw i).1.trans_le hu.1, not_le.1 h⟩
        exact Set.disjoint_left.1 (hsides j i) ⟨t, ⟨ht.1, htl⟩, rfl⟩ ⟨u, ⟨huh, hu.2⟩, hue⟩


/-! ### From the ribbon event to the windows -/

def innerFill (A : Curve) : Region := (connectedComponentIn A.traceᶜ pole)ᶜ
def outerFill (D : Curve) : Region := (connectedComponentIn D.traceᶜ (pt 0))ᶜ
def lastTime (c : Curve) (x : Sph) : ℝ := sSup (c.times x)
def outerPart (c : Curve) (x y : Sph) : Curve := c.part (lastTime c x) (c.firstTime {y})

lemma isClosed_fill (K : Set Sph) (hK : IsClosed K) (z : Sph) : IsClosed (connectedComponentIn Kᶜ z)ᶜ := by
  have : LocallyConnectedSpace Sph := inferInstance
  exact hK.isOpen_compl.connectedComponentIn.isClosed_compl

/-- A connected set off `K` with a limit point outside the fill of `K` misses the fill. -/
lemma disjoint_fill {K S : Set Sph} (hK : IsClosed K) {z q : Sph} (hS : IsPreconnected S) (hSK : Disjoint S K)
    (hq : q ∈ closure S) (hqf : q ∈ connectedComponentIn Kᶜ z) :
    Disjoint S (connectedComponentIn Kᶜ z)ᶜ := by
  rw [Set.disjoint_left]
  intro w hw hwf
  have hsub : S ⊆ (connectedComponentIn Kᶜ z)ᶜ := by
    intro v hv hvz
    have h1 := hS.subset_connectedComponentIn hv hSK.subset_compl_right hw
    rw [connectedComponentIn_eq hvz] at hwf
    exact hwf h1
  exact closure_minimal hsub (isClosed_fill K hK z) hq hqf

lemma not_mem_fill_of_mem {K : Set Sph} {z q : Sph} (h : q ∈ K) : q ∈ (connectedComponentIn Kᶜ z)ᶜ :=
  fun hq => connectedComponentIn_subset _ _ hq h

/-- A curve with a simple part: its run is injective on the window, and the inner points are in the open trace. -/
lemma window_of_simple_part {c : Curve} {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hs : (c.part a b).Simple) :
    InjOn c.run (Icc a b) ∧ c.run '' Ioo a b ⊆ (c.part a b).openTrace := by
  set F : ℝ → Sph := fun s => c.run (a + (b - a) * s) with hFd
  have hpart : c.part a b = Curve.ofFun F := rfl
  have hF : ContinuousOn F unitInterval := ((Lib.N1_2.continuousOn_run c).comp (by fun_prop : Continuous
    fun s : ℝ => a + (b - a) * s).continuousOn fun s hs' => ⟨by nlinarith [hs'.1], by nlinarith [hs'.2]⟩)
  have h01 : c.run a ≠ c.run b := by
    intro h
    have := hs (x₁ := 0) ⟨le_rfl, zero_le_one⟩ (x₂ := 1) ⟨zero_le_one, le_rfl⟩
      (by
        change (c.part a b).start = (c.part a b).finish
        rw [Lib.N31_6.start_part, Lib.N31_6.finish_part, h])
    exact zero_ne_one this
  have hF01 : F 0 = c.run a ∧ F 1 = c.run b := by
    constructor <;> simp [hFd]
  have hRF : ∀ u : unitInterval, Lib.N5_2.rawOf F u = F u := Lib.N1_2.ofFun_spec hF
  have hL : 0 < Curve.clock (Lib.N5_2.rawOf F) 1 := by
    refine Lib.N15_1.clock_pos_of fun h => h01 ?_
    have h0 := hRF 0
    have h1 := hRF 1
    rw [h] at h0
    have := h0.symm.trans h1
    rwa [show ((0 : unitInterval) : ℝ) = 0 from rfl, show ((1 : unitInterval) : ℝ) = 1 from rfl,
      hF01.1, hF01.2] at this
  have hLc : 0 < Lib.N1_1.Lc c := by
    rcases (Lib.N1_1.Lc_nonneg c).lt_or_eq with h | h
    · exact h
    exfalso
    have hcon : ∀ t ∈ unitInterval, c.run t = c.rep 0 := by
      intro t ht
      rw [Lib.N1_2.run_eq_rep c ⟨t, ht⟩]
      exact Lib.CurveRepMeasurable.const_of_cs (Lib.CurveRepMeasurable.rep_mem c) h.symm _
    exact h01 ((hcon a ⟨ha, by linarith⟩).trans (hcon b ⟨by linarith, hb⟩).symm)
  have hrun : ∀ u : unitInterval, (c.part a b).run (Lib.N4_3Rep.Phi (Lib.N5_2.rawOf F) u) = F u := by
    intro u
    rw [hpart]
    exact Lib.N5_2.run_Phi hF hL u
  have hFinj : ∀ u v : unitInterval, u ≤ v → F u = F v → u = v := by
    intro u v huv h
    have hP := hs (Lib.N4_3Rep.Phi (Lib.N5_2.rawOf F) u).2 (Lib.N4_3Rep.Phi (Lib.N5_2.rawOf F) v).2
      (by rw [hrun, hrun, h])
    have hconst : ∀ t : unitInterval, u ≤ t → t ≤ v → F t = F u := by
      intro t h1 h2
      have := Lib.N1_1.const_of_Phi_eq hL huv (Subtype.ext hP) (t := t) ⟨h1, h2⟩
      rwa [hRF, hRF] at this
    by_contra hne
    have huv' : (u : ℝ) < v := lt_of_le_of_ne huv (fun e => hne (Subtype.ext e))
    have hmem : ∀ w : unitInterval, a + (b - a) * (w : ℝ) ∈ unitInterval := fun w =>
      ⟨by nlinarith [w.2.1], by nlinarith [w.2.2]⟩
    obtain ⟨t, h1, h2, h3⟩ := Lib.N1_1.rep_ne_on_interval c hLc (a := ⟨_, hmem u⟩) (b := ⟨_, hmem v⟩)
      (show a + (b - a) * (u : ℝ) < a + (b - a) * (v : ℝ) by nlinarith)
    apply h3
    have h1' : a + (b - a) * (u : ℝ) ≤ t := h1
    have h2' : (t : ℝ) ≤ a + (b - a) * (v : ℝ) := h2
    have hba : (0 : ℝ) < b - a := sub_pos.2 hab
    set w : ℝ := ((t : ℝ) - a) / (b - a) with hw
    have htw : a + (b - a) * w = t := by rw [hw]; field_simp; ring
    have huw : (u : ℝ) ≤ w := by rw [hw, le_div_iff₀ hba]; nlinarith
    have hwv : w ≤ v := by rw [hw, div_le_iff₀ hba]; nlinarith
    have := hconst ⟨w, u.2.1.trans huw, hwv.trans v.2.2⟩ huw hwv
    simp only [hFd] at this
    rw [htw] at this
    rw [← Lib.N1_2.run_eq_rep c t, ← Lib.N1_2.run_eq_rep c ⟨_, hmem u⟩]
    exact this
  have hFI : InjOn F unitInterval := by
    intro u hu v hv h
    rcases le_total u v with huv | huv
    · exact congrArg Subtype.val (hFinj ⟨u, hu⟩ ⟨v, hv⟩ huv h)
    · exact congrArg Subtype.val (hFinj ⟨v, hv⟩ ⟨u, hu⟩ huv h.symm).symm
  have hba : (0 : ℝ) < b - a := sub_pos.2 hab
  have hinv : ∀ t ∈ Icc a b, (t - a) / (b - a) ∈ unitInterval ∧ F ((t - a) / (b - a)) = c.run t := by
    intro t ht
    refine ⟨⟨div_nonneg (by linarith [ht.1]) hba.le, (div_le_one hba).2 (by linarith [ht.2])⟩, ?_⟩
    simp only [hFd]
    congr 1
    field_simp
    ring
  constructor
  · intro s hs' t ht h
    have := hFI (hinv s hs').1 (hinv t ht).1 (by rw [(hinv s hs').2, (hinv t ht).2, h])
    have := (div_left_inj' hba.ne').1 this
    linarith
  · rintro _ ⟨t, ht, rfl⟩
    obtain ⟨hu, hue⟩ := hinv t (Ioo_subset_Icc_self ht)
    set u : unitInterval := ⟨_, hu⟩ with hud
    have hu0 : (0 : ℝ) < (u : ℝ) := div_pos (by linarith [ht.1]) hba
    have hu1 : (u : ℝ) < 1 := (div_lt_one hba).2 (by linarith [ht.2])
    set τ := Lib.N4_3Rep.Phi (Lib.N5_2.rawOf F) u with hτ
    have hτe : (c.part a b).run τ = c.run t := (hrun u).trans hue
    refine ⟨τ, ⟨lt_of_le_of_ne τ.2.1 ?_, lt_of_le_of_ne τ.2.2 ?_⟩, hτe⟩
    · intro h
      have h' : (c.part a b).run τ = F 0 := by
        rw [← h]
        have := hrun 0
        rwa [Lib.N4_3Rep.Phi_zero _ hL] at this
      have := hFI hu (show (0 : ℝ) ∈ unitInterval from ⟨le_rfl, zero_le_one⟩)
        (show F u = F 0 from (hrun u).symm.trans h')
      exact hu0.ne' this
    · intro h
      have h' : (c.part a b).run τ = F 1 := by
        rw [h]
        have := hrun 1
        rwa [Lib.N4_3Rep.Phi_one _ hL] at this
      have := hFI hu (show (1 : ℝ) ∈ unitInterval from ⟨zero_le_one, le_rfl⟩)
        (show F u = F 1 from (hrun u).symm.trans h')
      exact hu1.ne this

/-- A point visited once: it is the first time. -/
lemma firstTime_of_visits {c : Curve} {p : Sph} (h : c.visits p = 1) {t : ℝ} (ht : t ∈ unitInterval)
    (he : c.run t = p) : c.firstTime {p} = t := by
  obtain ⟨r, hr⟩ := Set.encard_eq_one.1 h
  have htr : t = r := by
    have : t ∈ c.times p := ⟨ht, he⟩
    rwa [hr] at this
  have hset : {s ∈ unitInterval | c.run s ∈ ({p} : Set Sph)} = c.times p := rfl
  unfold Curve.firstTime
  rw [hset, hr, ← htr, csInf_insert (bddBelow_singleton) (singleton_nonempty _), csInf_singleton]
  exact min_eq_right ht.2

/-- The first stub: a prefix up to a point visited once. -/
lemma stub_first {x A : Curve} (hA : A.Prefix x) (hv : x.visits A.finish = 1) :
    x.firstTime {A.finish} ∈ unitInterval ∧ x.run (x.firstTime {A.finish}) = A.finish ∧
      x.run '' Icc 0 (x.firstTime {A.finish}) = A.trace := by
  obtain ⟨τ, hτ, hτe⟩ := hA
  have hfin : x.run τ = A.finish := by rw [← hτe, Lib.N31_6.finish_part]
  rw [firstTime_of_visits hv hτ hfin]
  refine ⟨hτ, hfin, ?_⟩
  rw [← hτe, Lib.N15_1.trace_part x le_rfl hτ.1 hτ.2]

/-- The last stub, read on the reversed path. -/
lemma stub_last {x D : Curve} (hD : D.rev.Prefix x.rev) (hv : x.visits D.start = 1) :
    x.firstTime {D.start} ∈ unitInterval ∧ x.run (x.firstTime {D.start}) = D.start ∧
      x.run '' Icc (x.firstTime {D.start}) 1 ⊆ D.trace := by
  obtain ⟨τ, hτ, hτe⟩ := hD
  set y := x.rev with hy
  have hstart : y.run τ = D.start := by
    have h1 : D.rev.finish = D.start := by
      change (D.part 1 0).finish = D.run 0
      rw [Lib.N31_6.finish_part]
    rw [← h1, ← hτe, Lib.N31_6.finish_part]
  have htr : y.run '' Icc 0 τ = D.trace := by
    rw [← Lib.N15_1.trace_part y le_rfl hτ.1 hτ.2, hτe, Lib.N14_1.trace_rev_eq]
  set p := Lib.N17_2Rev.revRaw y.rep with hp
  have hxp : Curve.ofRaw p = x := by
    rw [hp, ← Lib.N17_2Rev.rev_eq, hy, Lib.N14_1.rev_rev_curve]
  have hnc : ¬ x.trace.Subsingleton := by
    intro h
    have hsub : unitInterval ⊆ x.times D.start := by
      intro t ht
      obtain ⟨r, hr⟩ := Set.encard_eq_one.1 hv
      have hr' : r ∈ x.times D.start := by rw [hr]; rfl
      exact ⟨ht, (h ⟨t, ht, rfl⟩ ⟨r, hr'.1, rfl⟩).trans hr'.2⟩
    obtain ⟨r, hr⟩ := Set.encard_eq_one.1 hv
    have h0 := hsub (show (0 : ℝ) ∈ unitInterval from ⟨le_rfl, zero_le_one⟩)
    have h1 := hsub (show (1 : ℝ) ∈ unitInterval from ⟨zero_le_one, le_rfl⟩)
    rw [hr] at h0 h1
    exact zero_ne_one (h0.trans h1.symm : (0 : ℝ) = 1)
  have hL : 0 < Curve.clock p 1 := Lib.N4_6Lifted.clock_pos_of_nonsingleton (hxp ▸ hnc)
  have hrun : ∀ u : unitInterval, x.run (Lib.N4_3Rep.Phi p u) = y.run (1 - (u : ℝ)) := by
    intro u
    have h1 : x.run (Lib.N4_3Rep.Phi p u) = p u := by
      rw [← hxp, Lib.N1_2.run_eq_rep]
      exact Lib.N1_1.rep_ofRaw_Phi hL u
    rw [h1, hp, Lib.N17_2Rev.revRaw_apply]
    exact (Lib.N1_2.run_eq_rep y (unitInterval.symm u)).symm
  set u : unitInterval := unitInterval.symm ⟨τ, hτ⟩ with hu
  have huv : (u : ℝ) = 1 - τ := rfl
  have hr : x.run (Lib.N4_3Rep.Phi p u) = D.start := by
    rw [hrun, huv, sub_sub_cancel, hstart]
  rw [firstTime_of_visits hv (Lib.N4_3Rep.Phi p u).2 hr]
  refine ⟨(Lib.N4_3Rep.Phi p u).2, hr, ?_⟩
  rintro _ ⟨s, hs, rfl⟩
  have hsur : (⟨s, (Lib.N4_3Rep.Phi p u).2.1.trans hs.1, hs.2⟩ : unitInterval) ∈
      Lib.N4_3Rep.Phi p '' Icc u 1 := by
    refine intermediate_value_Icc unitInterval.le_one' (Lib.N4_3Rep.Phi_continuous p).continuousOn ⟨hs.1, ?_⟩
    rw [Lib.N4_3Rep.Phi_one p hL]
    exact unitInterval.le_one'
  obtain ⟨v, hv', hve⟩ := hsur
  have hsv : (Lib.N4_3Rep.Phi p v : ℝ) = s := congrArg Subtype.val hve
  rw [← hsv, hrun, ← htr]
  refine ⟨_, ⟨by linarith [v.2.2], ?_⟩, rfl⟩
  have : (u : ℝ) ≤ v := hv'.1
  linarith

lemma part_eq_ofRaw (c : Curve) (a b : ℝ) : ∃ g : RawCurve, c.part a b = Curve.ofRaw g ∧
    ∀ u : unitInterval, g u = c.run (a + (b - a) * u) := by
  have h : Continuous (fun s : unitInterval => c.run (a + (b - a) * s)) :=
    (Lib.N17_2Window.continuous_run c).comp (by fun_prop)
  exact ⟨⟨_, h⟩, Lib.N1_2.ofFun_eq_ofRaw fun _ => rfl, fun _ => rfl⟩

lemma finish_part' (c : Curve) (a b : ℝ) : (c.part a b).finish = c.run b := by
  obtain ⟨g, hg, hv⟩ := part_eq_ofRaw c a b
  rw [hg, Lib.N4_3Rep.finish_ofRaw, hv]
  simp

lemma start_part' (c : Curve) (a b : ℝ) : (c.part a b).start = c.run a := by
  obtain ⟨g, hg, hv⟩ := part_eq_ofRaw c a b
  rw [hg, Lib.N4_3Rep.start_ofRaw, hv]
  simp

/-! ### Passages: the form of the event that the pair support reaches -/

/-- The deterministic step. Each path `j` leaves `K` after `lo`, enters `L` at `hi`, is injective there off `K` and `L`, lies there in
`W j ∪ K ∪ L`, and has left `K` for good before it first meets `L` (the times `a < b`). -/
theorem goodTimes_of_passage (x : DirectedPair) (K L : Set Sph) (W : Bool → Set Sph) (hKL : Disjoint K L)
    (hW : Disjoint (W false) (W true))
    (h : ∀ j, ∃ lo a b hi : ℝ, 0 ≤ lo ∧ lo ≤ a ∧ a < b ∧ b ≤ hi ∧ hi ≤ 1 ∧
      (pr x j).run '' Icc 0 lo ⊆ K ∧ (pr x j).run '' Icc hi 1 ⊆ L ∧ (∀ s ∈ Icc lo hi, ∀ t ∈ Icc lo hi, (pr x j).run s = (pr x j).run t → (pr x j).run s ∉ K →
        (pr x j).run s ∉ L → s = t) ∧
      (pr x j).run '' Ioo lo hi ⊆ W j ∪ K ∪ L ∧ Disjoint ((pr x j).run '' Icc a hi) K ∧
      Disjoint ((pr x j).run '' Icc lo b) L) :
    ∃ I, goodTimes x I := by
  choose lo a b hi h0 hla hab hbh h1 hK hL hinj hin haK hbL using h
  have hUK : ∀ j, ∀ u ∈ Ioo (a j) (b j), (pr x j).run u ∉ K := fun j u hu =>
    Set.disjoint_left.1 (haK j) ⟨u, ⟨hu.1.le, hu.2.le.trans (hbh j)⟩, rfl⟩
  have hUL : ∀ j, ∀ u ∈ Ioo (a j) (b j), (pr x j).run u ∉ L := fun j u hu =>
    Set.disjoint_left.1 (hbL j) ⟨u, ⟨(hla j).trans hu.1.le, hu.2.le⟩, rfl⟩
  have hsub : ∀ j, Ioo (a j) (b j) ⊆ Ioo (lo j) (hi j) := fun j => Ioo_subset_Ioo (hla j) (hbh j)
  have hUW : ∀ j, ∀ u ∈ Ioo (a j) (b j), (pr x j).run u ∈ W j := fun j u hu => by
    rcases hin j ⟨u, hsub j hu, rfl⟩ with (h | h) | h
    exacts [h, absurd h (hUK j u hu), absurd h (hUL j u hu)]
  have hWd : ∀ i j : Bool, i ≠ j → ∀ y ∈ W i, y ∉ W j := by
    intro i j hij y hi' hj'
    cases i <;> cases j
    exacts [hij rfl, Set.disjoint_left.1 hW hi' hj', Set.disjoint_left.1 hW hj' hi', hij rfl]
  refine goodTimes_of_window x a b (fun j => (pr x j).run '' Ioo (a j) (b j))
    (fun j => ⟨(h0 j).trans (hla j), hab j, (hbh j).trans (h1 j)⟩) ?_ (fun j => mapsTo_image _ _)
    (fun i j t ht hti => ?_)
    (fun j s hs t ht he => hinj j s ⟨(hla j).trans hs.1.le, hs.2.le.trans (hbh j)⟩ t
      ⟨(hla j).trans ht.1.le, ht.2.le.trans (hbh j)⟩ he (hUK j s hs) (hUL j s hs))
    (fun i j => ?_)
  · exact Set.disjoint_left.2 fun y ⟨u, hu, hue⟩ ⟨v, hv, hve⟩ =>
      hWd false true (by decide) y (hue ▸ hUW false u hu) (hve ▸ hUW true v hv)
  · rintro ⟨u, hu, hue⟩
    have hyK : (pr x i).run t ∉ K := hue ▸ hUK j u hu
    have hyL : (pr x i).run t ∉ L := hue ▸ hUL j u hu
    have htlo : lo i < t := not_le.1 fun h => hyK (hK i ⟨t, ⟨ht.1, h⟩, rfl⟩)
    have hthi : t < hi i := not_le.1 fun h => hyL (hL i ⟨t, ⟨h, ht.2⟩, rfl⟩)
    by_cases hij : i = j
    · subst hij
      have := hinj i u ⟨(hsub i hu).1.le, (hsub i hu).2.le⟩ t ⟨htlo.le, hthi.le⟩ hue (hUK i u hu) (hUL i u hu)
      exact hti (this ▸ hu)
    · rcases hin i ⟨t, ⟨htlo, hthi⟩, rfl⟩ with (h | h) | h
      exacts [hWd i j hij _ h (hue ▸ hUW j u hu), hyK h, hyL h]
  · rw [Set.disjoint_left]
    rintro y ⟨t, ht, rfl⟩ ⟨u, hu, hue⟩
    have hu1 : u ∈ Icc (0 : ℝ) 1 := ⟨(h0 j).trans ((hla j).trans ((hab j).le.trans hu.1)), hu.2⟩
    by_cases htlo : t ≤ lo i
    · have hyK : (pr x i).run t ∈ K := hK i ⟨t, ⟨ht.1, htlo⟩, rfl⟩
      by_cases huhi : hi j ≤ u
      · exact Set.disjoint_left.1 hKL hyK (hue ▸ hL j ⟨u, ⟨huhi, hu1.2⟩, rfl⟩)
      · exact Set.disjoint_left.1 (haK j)
          ⟨u, ⟨(hab j).le.trans hu.1, (not_le.1 huhi).le⟩, rfl⟩ (hue ▸ hyK)
    have htlo' : lo i < t := not_le.1 htlo
    have hyL : (pr x i).run t ∉ L :=
      Set.disjoint_left.1 (hbL i) ⟨t, ⟨htlo'.le, ht.2.trans (hab i).le⟩, rfl⟩
    by_cases huhi : hi j ≤ u
    · exact hyL (hue ▸ hL j ⟨u, ⟨huhi, hu1.2⟩, rfl⟩)
    have huhi' : u < hi j := not_le.1 huhi
    have hthi : t < hi i := ht.2.trans_lt ((hab i).trans_le (hbh i))
    have hulo : lo j < u := (hla j).trans_lt ((hab j).trans_le hu.1)
    have hyK : (pr x i).run t ∉ K :=
      hue ▸ Set.disjoint_left.1 (haK j) ⟨u, ⟨(hab j).le.trans hu.1, huhi'.le⟩, rfl⟩
    by_cases hij : i = j
    · subst hij
      have := hinj i t ⟨htlo'.le, hthi.le⟩ u ⟨hulo.le, huhi'.le⟩ hue.symm hyK hyL
      exact absurd (this ▸ hu.1) (not_le.2 (ht.2.trans_lt (hab i)))
    have h1' : (pr x i).run t ∈ W i := by
      rcases hin i ⟨t, ⟨htlo', hthi⟩, rfl⟩ with (h | h) | h
      exacts [h, absurd h hyK, absurd h hyL]
    have h2' : (pr x i).run t ∈ W j := by
      rcases hin j ⟨u, ⟨hulo, huhi'⟩, hue⟩ with (h | h) | h
      exacts [h, absurd h hyK, absurd h hyL]
    exact hWd i j hij _ h1' h2'

/-- The event of one pair of paths that the supplier has to reach. `A, D` are the retained stubs of the first path, `B, C`
the two ribbons of `ribbonPair`. First path: its middle is simple and in `B.outer` (reference `B.reference p.q .bare`).
Second path: its exterior part (from the LAST visit of the entry) is confined, so in `C.outer` or on the stubs, and is injective
off the two fills (it need not be simple: from two sides it may meet one point of a stub);
its pockets lie in the two fills (the cell `V` of 77.4, tasks/77.4/POCKETS.md); and the exterior part has left the inner
fill for good before it first meets the outer fill. -/
def ribbonEvent (x : DirectedPair) : Prop :=
  ∃ (A D : Curve) (B C : Ribbon),
    Disjoint (innerFill A) (outerFill D) ∧
    (A.Prefix x.1 ∧ D.rev.Prefix x.1.rev ∧ x.1.visits A.finish = 1 ∧ x.1.visits D.start = 1) ∧
    (B.entry = A.finish ∧ B.exit = D.start) ∧
    (Disjoint B.outer C.outer ∧ Disjoint (B.outer ∪ C.outer) (A.trace ∪ D.trace)) ∧
    ((x.1.between B.entry B.exit).Simple ∧ (x.1.between B.entry B.exit).openTrace ⊆ B.outer) ∧
    ((∀ s ∈ Icc (lastTime x.2 C.entry) (x.2.firstTime {C.exit}),
        ∀ t ∈ Icc (lastTime x.2 C.entry) (x.2.firstTime {C.exit}),
          x.2.run s = x.2.run t → x.2.run s ∉ innerFill A → x.2.run s ∉ outerFill D → s = t) ∧
      (outerPart x.2 C.entry C.exit).openTrace ⊆ C.outer ∪ A.trace ∪ D.trace ∧
      (outerPart x.2 C.entry C.exit).start = C.entry ∧ (outerPart x.2 C.entry C.exit).finish = C.exit) ∧
    ((x.2.part 0 (lastTime x.2 C.entry)).trace ⊆ innerFill A ∧
      (x.2.part (x.2.firstTime {C.exit}) 1).trace ⊆ outerFill D) ∧
    ∃ a b : ℝ, lastTime x.2 C.entry ≤ a ∧ a < b ∧ b ≤ x.2.firstTime {C.exit} ∧
      Disjoint (x.2.run '' Icc a (x.2.firstTime {C.exit})) (innerFill A) ∧
      Disjoint (x.2.run '' Icc (lastTime x.2 C.entry) b) (outerFill D)

theorem goodTimes_of_ribbonEvent (x : DirectedPair) (h : ribbonEvent x) : ∃ I, goodTimes x I := by
  obtain ⟨A, D, B, C, hdis, ⟨hA, hD, hvA, hvD⟩, ⟨hBe, hBx⟩, ⟨hBC, hR⟩, ⟨hMs, hM⟩,
    ⟨hNi, hN, hNs, hNf⟩, ⟨hp1, hp2⟩, a, b, hla, hab, hbh, haK, hbL⟩ := h
  have hAc : IsClosed A.trace := (Lib.N37_3.isCompact_trace A).isClosed
  have hDc : IsClosed D.trace := (Lib.N37_3.isCompact_trace D).isClosed
  obtain ⟨ht1, he1, htrA⟩ := stub_first hA hvA
  obtain ⟨ht2, he2, htrD⟩ := stub_last hD hvD
  set t1 := x.1.firstTime {A.finish} with ht1d
  set t2 := x.1.firstTime {D.start} with ht2d
  have hbet : x.1.between B.entry B.exit = x.1.part t1 t2 := by
    rw [Curve.between, hBe, hBx]
  set lo := lastTime x.2 C.entry with hlod
  set hi := x.2.firstTime {C.exit} with hhid
  have hout : outerPart x.2 C.entry C.exit = x.2.part lo hi := rfl
  have hlo : lo ∈ unitInterval :=
    ⟨Real.sSup_nonneg fun t ht => ht.1.1, Real.sSup_le (fun t ht => ht.1.2) zero_le_one⟩
  have hhi : hi ∈ unitInterval := by
    have hmem : ∀ t ∈ insert (1 : ℝ) {s ∈ unitInterval | x.2.run s ∈ ({C.exit} : Set Sph)},
        t ∈ unitInterval := by
      rintro t (rfl | ht)
      exacts [⟨zero_le_one, le_rfl⟩, ht.1]
    exact ⟨le_csInf (insert_nonempty _ _) fun t ht => (hmem t ht).1,
      csInf_le ⟨0, fun t ht => (hmem t ht).1⟩ (mem_insert _ _)⟩
  have hlohi : lo < hi := hla.trans_lt (hab.trans_le hbh)
  have htr1 : x.2.run '' Icc 0 lo ⊆ innerFill A := by
    rwa [← Lib.N15_1.trace_part x.2 le_rfl hlo.1 hlo.2]
  have htr2 : x.2.run '' Icc hi 1 ⊆ outerFill D := by
    rwa [← Lib.N15_1.trace_part x.2 hhi.1 hhi.2 le_rfl]
  have hAK : A.trace ⊆ innerFill A := fun q hq => not_mem_fill_of_mem hq
  have hDL : D.trace ⊆ outerFill D := fun q hq => not_mem_fill_of_mem hq
  have hAfin : A.finish ∈ innerFill A := hAK ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  have hDst : D.start ∈ outerFill D := hDL ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  have ht12 : t1 < t2 := by
    by_contra h
    have : x.1.run t2 ∈ A.trace := htrA ▸ ⟨t2, ⟨ht2.1, not_lt.1 h⟩, rfl⟩
    rw [he2] at this
    exact Set.disjoint_left.1 hdis (hAK this) hDst
  have hw1 := window_of_simple_part ht1.1 ht12 ht2.2 (hbet ▸ hMs)
  have hS1 : x.1.run '' Ioo t1 t2 ⊆ B.outer := hw1.2.trans (hbet ▸ hM)
  have hS2 : x.2.run '' Ioo lo hi ⊆ C.outer ∪ innerFill A ∪ outerFill D := by
    have hE : C.entry ∈ innerFill A := by
      rw [← hNs, hout, start_part']
      exact htr1 ⟨lo, ⟨hlo.1, le_rfl⟩, rfl⟩
    have hX : C.exit ∈ outerFill D := by
      rw [← hNf, hout, finish_part']
      exact htr2 ⟨hi, ⟨le_rfl, hhi.2⟩, rfl⟩
    intro y hy
    have hy' : y ∈ (x.2.part lo hi).trace := by
      rw [Lib.N15_1.trace_part x.2 hlo.1 hlohi.le hhi.2]
      exact image_mono Ioo_subset_Icc_self hy
    obtain ⟨v, hv, rfl⟩ := hy'
    by_cases h0 : v = 0
    · have : (x.2.part lo hi).run v = C.entry := by rw [h0, ← hNs]; rfl
      exact Or.inl (Or.inr (this ▸ hE))
    by_cases h1 : v = 1
    · have : (x.2.part lo hi).run v = C.exit := by rw [h1, ← hNf]; rfl
      exact Or.inr (this ▸ hX)
    have : (x.2.part lo hi).run v ∈ (outerPart x.2 C.entry C.exit).openTrace :=
      hout ▸ ⟨v, ⟨lt_of_le_of_ne hv.1 (Ne.symm h0), lt_of_le_of_ne hv.2 h1⟩, rfl⟩
    rcases hN this with (h | h) | h
    exacts [Or.inl (Or.inl h), Or.inl (Or.inr (hAK h)), Or.inr (hDL h)]
  -- the middle of the first path misses the two fills
  have hsub : Icc t1 t2 ⊆ unitInterval := Icc_subset_Icc ht1.1 ht2.2
  have hcont := (Lib.N1_2.continuousOn_run x.1).mono hsub
  have hS : IsPreconnected (x.1.run '' Ioo t1 t2) :=
    isPreconnected_Ioo.image _ (hcont.mono Ioo_subset_Icc_self)
  have hcl : ∀ t ∈ Icc t1 t2, x.1.run t ∈ closure (x.1.run '' Ioo t1 t2) := by
    intro t ht
    rw [← closure_Ioo ht12.ne] at ht hcont
    exact hcont.image_closure ⟨t, ht, rfl⟩
  have hSR : Disjoint (x.1.run '' Ioo t1 t2) (A.trace ∪ D.trace) :=
    hR.mono_left (hS1.trans subset_union_left)
  have hfK : Disjoint (x.1.run '' Ioo t1 t2) (innerFill A) := by
    refine disjoint_fill hAc hS (hSR.mono_right subset_union_left) (hcl t2 ⟨ht12.le, le_rfl⟩) ?_
    by_contra h
    exact Set.disjoint_left.1 hdis (show x.1.run t2 ∈ innerFill A from h) (he2 ▸ hDst)
  have hfL : Disjoint (x.1.run '' Ioo t1 t2) (outerFill D) := by
    refine disjoint_fill hDc hS (hSR.mono_right subset_union_right) (hcl t1 ⟨le_rfl, ht12.le⟩) ?_
    by_contra h
    exact Set.disjoint_left.1 hdis (he1 ▸ hAfin) (show x.1.run t1 ∈ outerFill D from h)
  have hin1 : x.1.run '' Icc 0 t1 ⊆ innerFill A := htrA ▸ hAK
  have hin2 : x.1.run '' Icc t2 1 ⊆ outerFill D := htrD.trans hDL
  refine goodTimes_of_passage x (innerFill A) (outerFill D) (fun j => if j then C.outer else B.outer) hdis hBC
    fun j => ?_
  cases j
  · have h13 : t1 < t1 + (t2 - t1) / 3 := by linarith
    have h23 : t1 + 2 * (t2 - t1) / 3 < t2 := by linarith
    refine ⟨t1, t1 + (t2 - t1) / 3, t1 + 2 * (t2 - t1) / 3, t2, ht1.1, h13.le, by linarith, h23.le, ht2.2,
      hin1, hin2, fun s hs t ht he _ _ => hw1.1 hs ht he, hS1.trans (subset_union_left.trans subset_union_left), ?_, ?_⟩
    · rw [Set.disjoint_left]
      rintro _ ⟨t, ht, rfl⟩ hK
      rcases ht.2.lt_or_eq with h | h
      · exact Set.disjoint_left.1 hfK ⟨t, ⟨h13.trans_le ht.1, h⟩, rfl⟩ hK
      · exact Set.disjoint_left.1 hdis hK (h ▸ he2 ▸ hDst)
    · rw [Set.disjoint_left]
      rintro _ ⟨t, ht, rfl⟩ hL
      rcases ht.1.lt_or_eq with h | h
      · exact Set.disjoint_left.1 hfL ⟨t, ⟨h, ht.2.trans_lt h23⟩, rfl⟩ hL
      · exact Set.disjoint_left.1 hdis (h ▸ he1 ▸ hAfin) hL
  · exact ⟨lo, a, b, hi, hlo.1, hla, hab, hbh, hhi.2, htr1, htr2, hNi, hS2, haK, hbL⟩

/-- **The named hypothesis behind `good_times_pos`**: the retained data of positive mass are reached by the ribbon event.
Supplier: the pair support of 77.5 for the law of the two paths given the retained stubs (tasks/77.5, group L), with the
cell `V` of 77.4 for the pockets; positivity of the cell at a realised path is `near_second_stubs`
(Lib/N77_4First.lean l.261, branch ig-q-774); simplicity is that of the two references. -/
def RibbonSupply (p : PairParameters) (P : Measure DirectedPair) (u : ℝ) : Prop :=
  ∃ N : ℕ, ∀ s t : ℚ, s ≤ -(N : ℚ) → t ≤ -(N : ℚ) →
    ∀ B : Set (Curve × Curve × ℤ), MeasurableSet B →
      0 < (P.restrict {x | singleEnds x.1 (u + s) (u + t)}).map (fun x => retainedPair x.1 (u + s) (u + t)) B →
      0 < P.restrict {x | singleEnds x.1 (u + s) (u + t)}
        ((fun x => retainedPair x.1 (u + s) (u + t)) ⁻¹' B ∩ {x | ribbonEvent x})

/-- `good_times_pos` from the supply. -/
theorem good_times_of_supply (p : PairParameters) (P : Measure DirectedPair) (u : ℝ) (h : RibbonSupply p P u) :
    ∃ N : ℕ, ∀ s t : ℚ, s ≤ -(N : ℚ) → t ≤ -(N : ℚ) →
      ∀ B : Set (Curve × Curve × ℤ), MeasurableSet B →
        0 < (P.restrict {x | singleEnds x.1 (u + s) (u + t)}).map (fun x => retainedPair x.1 (u + s) (u + t)) B →
        0 < P.restrict {x | singleEnds x.1 (u + s) (u + t)}
          ((fun x => retainedPair x.1 (u + s) (u + t)) ⁻¹' B ∩ {x | ∃ I, goodTimes x I}) := by
  obtain ⟨N, hN⟩ := h
  refine ⟨N, fun s t hs ht B hB hpos => (hN s t hs ht B hB hpos).trans_le (measure_mono ?_)⟩
  exact inter_subset_inter_right _ fun x hx => goodTimes_of_ribbonEvent x hx


end IGBlueprint.E3


end
end

section
/-!
# Injectivity of the two paths read from their logarithmic lifts

The paths need not be simple. `inj_window`: a window of a lifted path which stays in one disk missing `0` and `∞` is
injective. `inj_gap`: of two ordered lifts, the second path is injective off the trace of the first one.
-/


set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3
open IGBlueprint IGBlueprint.Lib

/-- A curve which lifts to a log line runs along it under a monotone clock. -/
lemma lift_run {c : Passage} {A : Curve} (h : c.lifts A) : ∃ ψ : ℝ → ℝ,
    (∀ τ ∈ Ioo (0 : ℝ) 1, ∃ u ∈ Ioo (0 : ℝ) 1, ψ u = τ) ∧ MonotoneOn ψ (Icc 0 1) ∧
    MapsTo ψ (Ioo 0 1) (Ioo 0 1) ∧
    (∀ u ∈ Ioo (0 : ℝ) 1, A.run (ψ u) = pt (Complex.exp (c.pos (N29_5.logit u)))) ∧
    A.run 0 = pt 0 ∧ A.run 1 = pole := by
  have e : A = Curve.ofFun (N77_4.proj c.pos) := h.2.symm.trans (N77_4.map_expPacked h.1)
  obtain ⟨ψ, hψ, hinj, hrun⟩ := N77_4.run_proj h.1 e
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have h0 : ψ 0 = 0 := by
    obtain ⟨u, hu, hue⟩ := hψ.surj i0
    exact le_antisymm ((hψ.mono i0 hu hu.1).trans hue.le) (hψ.maps i0).1
  have h1 : ψ 1 = 1 := by
    obtain ⟨u, hu, hue⟩ := hψ.surj i1
    exact le_antisymm (hψ.maps i1).2 (hue.symm.le.trans (hψ.mono hu i1 hu.2))
  refine ⟨ψ, fun τ hτ => ?_, hψ.mono, fun u hu => ?_, fun u hu => ?_, ?_, ?_⟩
  · obtain ⟨u, hu, hue⟩ := hψ.surj (Ioo_subset_Icc_self hτ)
    refine ⟨u, ⟨lt_of_le_of_ne hu.1 ?_, lt_of_le_of_ne hu.2 ?_⟩, hue⟩
    · rintro rfl
      rw [h0] at hue
      exact hτ.1.ne hue
    · rintro rfl
      rw [h1] at hue
      exact hτ.2.ne' hue
  · have hm := hψ.maps (Ioo_subset_Icc_self hu)
    refine ⟨lt_of_le_of_ne hm.1 fun hc => ?_, lt_of_le_of_ne hm.2 fun hc => ?_⟩
    · exact hu.1.ne' (hinj (Ioo_subset_Icc_self hu) i0 (by rw [h0, ← hc]))
    · exact hu.2.ne (hinj (Ioo_subset_Icc_self hu) i1 (by rw [h1, hc]))
  · rw [hrun u (Ioo_subset_Icc_self hu), N77_4.proj_mem c.pos hu]
  · have := hrun 0 i0
    rwa [h0, N77_4.proj_zero] at this
  · have := hrun 1 i1
    rwa [h1, N77_4.proj_one] at this

/-- A path in a disk which misses `0` and `∞` and returns to the same point has the same logarithm there. -/
lemma exp_loop {f : SphereMap} {V : Region} (hf : IsUniformization f half V) (h0 : pt 0 ∉ V) (h1 : pole ∉ V)
    (z : ℝ → ℂ) {a b : ℝ} (hab : a ≤ b) (hz : ContinuousOn z (Icc a b))
    (hV : ∀ v ∈ Icc a b, pt (Complex.exp (z v)) ∈ V) (he : Complex.exp (z a) = Complex.exp (z b)) :
    z a = z b := by
  obtain ⟨-, -, hbij, -, hd⟩ := hf
  set g : ℂ → ℂ := fun w => value (f (pt w)) with hg
  have hH : IsOpen QuantumZipper.H := QuantumZipper.isOpen_H
  have hconv : Convex ℝ QuantumZipper.H := convex_halfSpace_gt (f := fun z : ℂ => z.im) Complex.imLm.isLinear 0
  have hI : Complex.I ∈ QuantumZipper.H := show 0 < Complex.I.im by simp
  have h2I : 2 * Complex.I ∈ QuantumZipper.H := show 0 < (2 * Complex.I).im by simp
  have hhalf : ∀ w ∈ QuantumZipper.H, pt w ∈ half := fun w hw => ⟨w, hw, rfl⟩
  have hfg : ∀ w ∈ QuantumZipper.H, f (pt w) = pt (g w) := by
    intro w hw
    have hne : f (pt w) ≠ pole := fun h => h1 (h ▸ hbij.mapsTo (hhalf w hw))
    obtain ⟨y, hy⟩ := OnePoint.ne_infty_iff_exists.1 hne
    show _ = pt (value (f (pt w)))
    rw [← hy]
    rfl
  have hg0 : ∀ w ∈ QuantumZipper.H, g w ≠ 0 := by
    intro w hw h
    exact h0 (h ▸ hfg w hw ▸ hbij.mapsTo (hhalf w hw))
  have hdiff : DifferentiableOn ℂ g QuantumZipper.H := fun w hw =>
    (hd w (hhalf w hw) fun h => h1 (h ▸ hbij.mapsTo (hhalf w hw))).differentiableWithinAt
  have hginj : InjOn g QuantumZipper.H := by
    intro w hw w' hw' h
    refine OnePoint.coe_injective (hbij.injOn (hhalf w hw) (hhalf w' hw') ?_)
    exact (hfg w hw).trans ((congrArg pt h).trans (hfg w' hw').symm)
  have hopen : ∀ s ⊆ QuantumZipper.H, IsOpen s → IsOpen (g '' s) := by
    rcases (hdiff.analyticOnNhd hH).is_constant_or_isOpen hconv.isPreconnected with ⟨c, hc⟩ | h
    · have h := hginj hI h2I ((hc _ hI).trans (hc _ h2I).symm)
      have := congrArg Complex.im h
      norm_num at this
    · exact h
  have hinv : ContinuousOn (Function.invFunOn g QuantumZipper.H) (g '' QuantumZipper.H) := by
    rw [continuousOn_iff']
    intro s hs
    refine ⟨g '' (s ∩ QuantumZipper.H), hopen _ inter_subset_right (hs.inter hH), ?_⟩
    ext y
    constructor
    · rintro ⟨hys, w, hw, rfl⟩
      rw [mem_preimage, hginj.leftInvOn_invFunOn hw] at hys
      exact ⟨⟨w, ⟨hys, hw⟩, rfl⟩, w, hw, rfl⟩
    · rintro ⟨⟨w, ⟨hws, hw⟩, rfl⟩, -⟩
      exact ⟨by rw [mem_preimage, hginj.leftInvOn_invFunOn hw]; exact hws, w, hw, rfl⟩
  have hyW : ∀ v ∈ Icc a b, Complex.exp (z v) ∈ g '' QuantumZipper.H := by
    intro v hv
    obtain ⟨p, ⟨w, hw, rfl⟩, hp⟩ := hbij.surjOn (hV v hv)
    refine ⟨w, hw, OnePoint.coe_injective ?_⟩
    exact (hfg w hw).symm.trans hp
  haveI : ContractibleSpace QuantumZipper.H := hconv.contractibleSpace ⟨_, hI⟩
  haveI : LocallyPathConnectedSpace QuantumZipper.H := hH.locallyPathConnectedSpace
  set G : C(QuantumZipper.H, {z : ℂ // z ≠ 0}) := ⟨fun w => ⟨g w.1, hg0 w.1 w.2⟩,
    (hdiff.continuousOn.comp_continuous continuous_subtype_val Subtype.prop).subtype_mk _⟩ with hG
  obtain ⟨F, ⟨-, hF⟩, -⟩ := Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts G ⟨_, hI⟩
    (Complex.log (g Complex.I)) (Subtype.ext (Complex.exp_log (hg0 _ hI)))
  have hFe : ∀ w : QuantumZipper.H, Complex.exp (F w) = g w.1 := fun w =>
    congrArg Subtype.val (congrFun hF w)
  have hwH : ∀ v : Icc a b, Function.invFunOn g QuantumZipper.H (Complex.exp (z v)) ∈ QuantumZipper.H := fun v =>
    Function.invFunOn_mem (hyW v v.2)
  set L : Icc a b → ℂ := fun v => F ⟨_, hwH v⟩ with hL
  have hzc : Continuous fun v : Icc a b => z v := hz.restrict
  have hLc : Continuous L :=
    F.continuous.comp ((hinv.comp_continuous (Complex.continuous_exp.comp hzc) fun v => hyW v v.2).subtype_mk _)
  have hLe : ∀ v : Icc a b, Complex.exp (L v) = Complex.exp (z v) := fun v =>
    (hFe _).trans (Function.invFunOn_eq (hyW v v.2))
  set a' : Icc a b := ⟨a, le_rfl, hab⟩ with ha'
  set b' : Icc a b := ⟨b, hab, le_rfl⟩ with hb'
  set k : ℂ := z a - L a' with hk
  have hk1 : Complex.exp k = 1 := by
    rw [hk, Complex.exp_sub, hLe a']
    exact div_self (Complex.exp_ne_zero _)
  haveI : PreconnectedSpace (Icc a b) := Subtype.preconnectedSpace isPreconnected_Icc
  have heq := Complex.isCoveringMap_exp.eq_of_comp_eq (g₁ := fun v => L v + k) (g₂ := fun v : Icc a b => z v)
    (hLc.add continuous_const) hzc
    (by
      funext v
      refine Subtype.ext ?_
      show Complex.exp (L v + k) = Complex.exp (z v)
      rw [Complex.exp_add, hk1, mul_one, hLe])
    a' (by show L a' + (z a - L a') = z a; ring)
  have hLab : L b' = L a' := by
    refine congrArg F (Subtype.ext ?_)
    exact congrArg (Function.invFunOn g QuantumZipper.H) he.symm
  have hb := congrFun heq b'
  change L b' + (z a - L a') = z b at hb
  rw [hLab] at hb
  rw [← hb]
  ring

/-- A window of a lifted path which stays in one disk missing `0` and `∞` is injective. -/
lemma inj_window {A : Curve} {a : Passage} (h : a.lifts A) {f : SphereMap} {V : Region}
    (hf : IsUniformization f half V) (h0 : pt 0 ∉ V) (h1 : pole ∉ V) {t1 t2 : ℝ} (ht1 : 0 ≤ t1) (ht2 : t2 ≤ 1)
    (hV : ∀ t ∈ Ioo t1 t2, A.run t ∈ V) : InjOn A.run (Ioo t1 t2) := by
  obtain ⟨ψ, hsur, hmono, hmaps, hrun, -, -⟩ := lift_run h
  have key : ∀ s ∈ Ioo t1 t2, ∀ t ∈ Ioo t1 t2, s < t → A.run s ≠ A.run t := by
    intro s hs t ht hst he
    obtain ⟨us, hus, hse⟩ := hsur s ⟨ht1.trans_lt hs.1, hs.2.trans_le ht2⟩
    obtain ⟨ut, hut, hte⟩ := hsur t ⟨ht1.trans_lt ht.1, ht.2.trans_le ht2⟩
    have huu : us < ut := by
      by_contra hc
      have := hmono (Ioo_subset_Icc_self hut) (Ioo_subset_Icc_self hus) (not_lt.1 hc)
      rw [hse, hte] at this
      exact absurd hst (not_lt.2 this)
    have hsub : Icc us ut ⊆ Ioo (0 : ℝ) 1 := Icc_subset_Ioo hus.1 hut.2
    set z : ℝ → ℂ := fun v => a.pos (N29_5.logit v) with hz
    have hzc : ContinuousOn z (Icc us ut) :=
      h.1.2.1.comp_continuousOn (N29_5.continuousOn_logit.mono hsub)
    have hzV : ∀ v ∈ Icc us ut, pt (Complex.exp (z v)) ∈ V := by
      intro v hv
      rw [← hrun v (hsub hv)]
      have h1' := hmono (Ioo_subset_Icc_self hus) (Ioo_subset_Icc_self (hsub hv)) hv.1
      have h2' := hmono (Ioo_subset_Icc_self (hsub hv)) (Ioo_subset_Icc_self hut) hv.2
      rw [hse] at h1'
      rw [hte] at h2'
      exact hV _ ⟨hs.1.trans_le h1', h2'.trans_lt ht.2⟩
    have hexp : Complex.exp (z us) = Complex.exp (z ut) := by
      refine OnePoint.coe_injective ?_
      show pt (Complex.exp (z us)) = pt (Complex.exp (z ut))
      rw [← hrun us hus, ← hrun ut hut, hse, hte, he]
    have := h.1.2.2.1 (exp_loop hf h0 h1 z huu.le hzc hzV hexp)
    have := congrArg N29_5.logistic this
    rw [N29_5.logistic_logit hus, N29_5.logistic_logit hut] at this
    exact huu.ne this
  intro s hs t ht he
  rcases lt_trichotomy s t with h' | h' | h'
  · exact absurd he (key s hs t ht h')
  · exact h'
  · exact absurd he.symm (key t ht s hs h')

/-- A point of the closure of a side of a closed line which is not on the line is on that side. -/
lemma side_of_closure {K S : Set ℂ} (hK : IsClosed K) {l : Filter ℝ}
    (hS : S = {z | ∀ᶠ y : ℝ in l, z ∈ connectedComponentIn Kᶜ (y * Complex.I)}) {w : ℂ} (hw : w ∈ closure S)
    (hwK : w ∉ K) : w ∈ S := by
  have hU : IsOpen (connectedComponentIn Kᶜ w) := hK.isOpen_compl.connectedComponentIn
  obtain ⟨v, hvU, hvS⟩ := mem_closure_iff.1 hw _ hU (mem_connectedComponentIn hwK)
  rw [hS] at hvS ⊢
  filter_upwards [hvS] with y hy
  have e1 := connectedComponentIn_eq hy
  have e2 := connectedComponentIn_eq hvU
  rw [e1, ← e2]
  exact mem_connectedComponentIn hwK

lemma translate_zero_op (p : Passage) : p.translate 0 = p := by
  have h : deck 0 ∘ p.pos = p.pos := by
    funext x
    simp [deck]
  unfold Passage.translate
  rw [h]

/-- Of two ordered lifts the second path is injective off the trace of the first one. -/
lemma inj_gap {a b : Passage} {A B : Curve} (h : orderedLifts a b (A, B)) {s t : ℝ} (hs : s ∈ unitInterval)
    (ht : t ∈ unitInterval) (he : B.run s = B.run t) (hA : B.run s ∉ A.trace) : s = t := by
  obtain ⟨ha, hb, hi⟩ := h
  have h0 := hi 0
  simp only [translate_zero_op, zero_add] at h0
  obtain ⟨⟨-, -, -, hab⟩, ⟨-, -, hbc, -⟩, -, -, hlog⟩ := h0
  have hbij := hlog.2.2.2.1
  obtain ⟨ψa, -, -, hamaps, harun, ha0, ha1⟩ := lift_run ha
  obtain ⟨ψb, hbsur, -, -, hbrun, hb0, hb1⟩ := lift_run hb
  have hin : ∀ r ∈ unitInterval, B.run r = B.run s → r ∈ Ioo (0 : ℝ) 1 := by
    intro r hr hrs
    refine ⟨lt_of_le_of_ne hr.1 ?_, lt_of_le_of_ne hr.2 ?_⟩
    · rintro rfl
      exact hA ⟨0, ⟨le_rfl, zero_le_one⟩, by rw [ha0, ← hb0, hrs]⟩
    · rintro rfl
      exact hA ⟨1, ⟨zero_le_one, le_rfl⟩, by rw [ha1, ← hb1, hrs]⟩
  obtain ⟨us, hus, hse⟩ := hbsur s (hin s hs rfl)
  obtain ⟨ut, hut, hte⟩ := hbsur t (hin t ht he.symm)
  set c := a.translate 1 with hc
  have hcpos : range c.pos = deck 1 '' range a.pos := by
    rw [← range_comp]
    rfl
  have haclosed : IsClosed (range a.pos) := by
    have hp : IsProperMap a.pos := by
      refine isProperMap_iff_tendsto_cocompact.2 ⟨ha.1.2.1, ?_⟩
      rw [cocompact_eq_atBot_atTop, tendsto_sup, ← Metric.cobounded_eq_cocompact,
        ← tendsto_norm_atTop_iff_cobounded, ← tendsto_norm_atTop_iff_cobounded]
      constructor
      · exact tendsto_atTop_mono (fun x => Complex.abs_re_le_norm _)
          (tendsto_abs_atBot_atTop.comp ha.1.2.2.2.1)
      · exact tendsto_atTop_mono (fun x => Complex.abs_re_le_norm _)
          (tendsto_abs_atTop_atTop.comp ha.1.2.2.2.2)
    exact hp.isClosedMap.isClosed_range
  have hcclosed : IsClosed (range c.pos) := by
    rw [hcpos]
    exact (Homeomorph.addRight ((fullTurn : ℂ) * ((1 : ℤ) : ℂ) * Complex.I)).isClosedMap _ haclosed
  have hdeck : ∀ x, Complex.exp (deck 1 x) = Complex.exp x := by
    intro x
    have : Complex.exp ((fullTurn : ℂ) * ((1 : ℤ) : ℂ) * Complex.I) = 1 := by
      rw [show ((fullTurn : ℂ) * ((1 : ℤ) : ℂ) * Complex.I) = 2 * π * Complex.I by
        unfold fullTurn; push_cast; ring]
      exact Complex.exp_two_pi_mul_I
    unfold deck
    rw [Complex.exp_add, this, mul_one]
  have hgap : ∀ u ∈ Ioo (0 : ℝ) 1, B.run (ψb u) = B.run s → b.pos (N29_5.logit u) ∈ a.gapRegion c := by
    intro u hu hus'
    set w := b.pos (N29_5.logit u) with hw
    have hoff : ∀ r, Complex.exp (a.pos r) ≠ Complex.exp w := by
      intro r hr
      set v := N29_5.logistic r with hv
      have hvI : v ∈ Ioo (0 : ℝ) 1 := N29_5.logistic_mem r
      refine hA ⟨ψa v, Ioo_subset_Icc_self (hamaps hvI), ?_⟩
      rw [harun v hvI, hv, N29_5.logit_logistic, hr, hw, ← hbrun u hu, hus']
    have hwa : w ∉ range a.pos := by
      rintro ⟨r, hr⟩
      exact hoff r (by rw [hr])
    have hwc : w ∉ range c.pos := by
      rw [hcpos]
      rintro ⟨_, ⟨r, rfl⟩, hr⟩
      exact hoff r (by rw [← hr, hdeck])
    exact ⟨side_of_closure haclosed rfl (hab ⟨_, rfl⟩) hwa,
      side_of_closure hcclosed rfl (hbc ⟨_, rfl⟩) hwc⟩
  have hs' : B.run (ψb us) = B.run s := by rw [hse]
  have ht' : B.run (ψb ut) = B.run s := by rw [hte, he]
  have hexp : Complex.exp (b.pos (N29_5.logit us)) = Complex.exp (b.pos (N29_5.logit ut)) := by
    refine OnePoint.coe_injective ?_
    show pt (Complex.exp (b.pos (N29_5.logit us))) = pt (Complex.exp (b.pos (N29_5.logit ut)))
    rw [← hbrun us hus, ← hbrun ut hut, hs', ht']
  have := hb.1.2.2.1 (hbij.injOn (hgap us hus hs') (hgap ut hut ht') hexp)
  have := congrArg N29_5.logistic this
  rw [N29_5.logistic_logit hus, N29_5.logistic_logit hut] at this
  rw [← hse, ← hte, this]


end IGBlueprint.E3

end
end
