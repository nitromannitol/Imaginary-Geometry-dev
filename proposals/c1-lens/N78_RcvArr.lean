import IGBlueprint.Lib.N78_RcvOri
import IGBlueprint.Lib.N78_RcvGood
import IGBlueprint.Lib.N1_2Mark
import IGBlueprint.Lib.N29_5Projection
import IGBlueprint.Lib.N29_7FinWall
import IGBlueprint.Lib.N77_4StubLift
import IGBlueprint.Lib.N11_1FinFinA
import IGBlueprint.Lib.N4_5
import IGBlueprint.Lib.N78_MxlTrn

/-!
The local chart at the point where path `j` meets line `j`, on `Base`: the lens of the auxiliary, near the real point where
the auxiliary lands. With `E4Orient.wrong_dir` it fixes the direction of the line at the circle of the disk chart.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical unitInterval

namespace IGBlueprint.E3
open IGBlueprint.Lib IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N29_7Fin

/-! ### Clocks -/

/-- A clock of `Curve.ofFun F`, for `F` which stands still on no interval, is strictly monotone. -/
lemma clock_strict {F : ℝ → Sph} (hF : ContinuousOn F unitInterval)
    (hnc : ∀ s ∈ unitInterval, ∀ t ∈ unitInterval, s < t → ∃ u ∈ Icc s t, F u ≠ F s) :
    ∃ φ : ℝ → ℝ, StrictMonoOn φ unitInterval ∧ ContinuousOn φ unitInterval ∧ MapsTo φ unitInterval unitInterval ∧
      φ 0 = 0 ∧ φ 1 = 1 ∧ (∀ t ∈ unitInterval, ∃ s ∈ unitInterval, φ s = t) ∧
      ∀ s ∈ unitInterval, (Curve.ofFun F).run (φ s) = F s := by
  obtain ⟨φ, hm, hc, hmaps, h0, h1, hsurj, hrun⟩ := Lib.N11_1FinFin.clock_exists hF
  refine ⟨φ, fun s hs t ht hst => lt_of_le_of_ne (hm hs ht hst.le) fun e => ?_, hc, hmaps, h0, h1, hsurj, hrun⟩
  obtain ⟨u, hu, hne⟩ := hnc s hs t ht hst
  have huI : u ∈ unitInterval := ⟨hs.1.trans hu.1, hu.2.trans ht.2⟩
  have : φ u = φ s := le_antisymm (e ▸ hm huI ht hu.2) (hm hs huI hu.1)
  exact hne (by rw [← hrun u huI, ← hrun s hs, this])

/-- The logistic clock of the line. -/
def sg (v : ℝ) : ℝ := Real.exp v / (1 + Real.exp v)

lemma sg_mem (v : ℝ) : sg v ∈ Ioo (0 : ℝ) 1 := by
  have h := Real.exp_pos v
  refine ⟨div_pos h (by linarith), ?_⟩
  rw [sg, div_lt_one (by linarith)]
  linarith

lemma lt_sg (v : ℝ) : Real.log (sg v / (1 - sg v)) = v := by
  have h := Real.exp_pos v
  have h1 : (1 : ℝ) + Real.exp v ≠ 0 := by positivity
  have : sg v / (1 - sg v) = Real.exp v := by
    unfold sg
    rw [one_sub_div h1]
    field_simp
    ring
  rw [this, Real.log_exp]

lemma sg_lt {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) : sg (Real.log (u / (1 - u))) = u := by
  have h1 : 0 < 1 - u := by linarith [hu.2]
  have h2 : (1 : ℝ) - u ≠ 0 := h1.ne'
  rw [sg, Real.exp_log (div_pos hu.1 h1)]
  field_simp
  ring

lemma sg_strictMono : StrictMono sg := by
  intro a b h
  have ha := Real.exp_pos a
  have hb := Real.exp_pos b
  have he := Real.exp_lt_exp.2 h
  unfold sg
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

lemma continuous_sg : Continuous sg :=
  Real.continuous_exp.div (continuous_const.add Real.continuous_exp) fun v => by
    have := Real.exp_pos v
    positivity

lemma exp_pk (W : ℂ) : expPacked (pt (Lib.N29_5Fin.pk W)) = pt (Complex.exp W) := by
  have hne : ∀ c : ℂ, |c.re| = 1 → pt (Lib.N29_5Fin.pk W) ≠ pt c := by
    intro c hc e
    have h1 : |(Lib.N29_5Fin.pk W).re| + |(Lib.N29_5Fin.pk W).im| < 1 := Lib.N29_5Fin.pk_mem W
    rw [show Lib.N29_5Fin.pk W = c from OnePoint.coe_injective e] at h1
    linarith [abs_nonneg c.im]
  unfold expPacked
  rw [if_neg (hne (-1) (by simp)), if_neg (hne 1 (by simp)), Lib.N29_5Fin.unpack_pk]

/-- The curve below a lift, in a strictly monotone clock. -/
lemma passage_clock {p : Passage} {A : Curve} (hp : p.lifts A) :
    ∃ T : ℝ → ℝ, StrictMono T ∧ Continuous T ∧ (∀ v, T v ∈ Ioo (0 : ℝ) 1) ∧
      (∀ v, A.run (T v) = pt (Complex.exp (p.pos v))) ∧
      (∀ s ∈ unitInterval, ∀ t ∈ unitInterval, s < t → ∃ u ∈ Icc s t, A.run u ≠ A.run s) ∧
      (∀ w ∈ A.trace, w = pt 0 ∨ w = pole ∨ ∃ v, w = pt (Complex.exp (p.pos v))) := by
  have ha := Lib.N29_5.properLine_of_line hp.1
  set F : ℝ → Sph := Lib.N77_4.proj p.pos with hF
  have hA : A = Curve.ofFun F := by rw [← hp.2, Lib.N77_4.map_expPacked hp.1]
  have hFc : ContinuousOn F unitInterval := Lib.N77_4.continuousOn_proj hp.1
  have hFmid : ∀ u ∈ Ioo (0 : ℝ) 1, F u = pt (Complex.exp (p.pos (Real.log (u / (1 - u))))) := by
    intro u hu
    rw [hF, Lib.N77_4.proj_mem _ hu]
    rfl
  have hnc : ∀ s ∈ unitInterval, ∀ t ∈ unitInterval, s < t → ∃ u ∈ Icc s t, F u ≠ F s := by
    intro s hs t ht hst
    by_contra hcon
    push Not at hcon
    set m := (s + t) / 2 with hm
    have hms : s < m := by rw [hm]; linarith
    have hmt : m < t := by rw [hm]; linarith
    have hm01 : m ∈ Ioo (0 : ℝ) 1 := ⟨hs.1.trans_lt hms, hmt.trans_le ht.2⟩
    set g : ℝ → ℂ := fun u => p.pos (Real.log (u / (1 - u))) with hg
    have hgc : ContinuousAt g m := by
      have h1 : (1 : ℝ) - m ≠ 0 := by linarith [hm01.2]
      have h2 : m / (1 - m) ≠ 0 := (div_pos hm01.1 (by linarith [hm01.2])).ne'
      exact ha.cont.continuousAt.comp
        ((continuousAt_id.div (continuousAt_const.sub continuousAt_id) h1).log h2)
    have e1 : ∀ᶠ u in 𝓝 m, ‖g u - g m‖ < 2 * π := by
      have := (Metric.continuousAt_iff'.1 hgc) (2 * π) (by positivity)
      simpa only [dist_eq_norm] using this
    have e2 : ∀ᶠ u in 𝓝 m, u ∈ Ioo s t := isOpen_Ioo.mem_nhds ⟨hms, hmt⟩
    obtain ⟨u, ⟨hu1, hu2⟩, hum⟩ := (((e1.and e2).filter_mono (nhdsWithin_le_nhds (s := {m}ᶜ))).and
      self_mem_nhdsWithin).exists
    have hu01 : u ∈ Ioo (0 : ℝ) 1 := ⟨hs.1.trans_lt hu2.1, hu2.2.trans_le ht.2⟩
    have hFF : F u = F m := (hcon u ⟨hu2.1.le, hu2.2.le⟩).trans (hcon m ⟨hms.le, hmt.le⟩).symm
    rw [hFmid u hu01, hFmid m hm01] at hFF
    have hex : Complex.exp (g u) = Complex.exp (g m) := OnePoint.coe_injective hFF
    have him : |(g u - g m).im| < 2 * π := lt_of_le_of_lt (Complex.abs_im_le_norm _) hu1
    rw [Complex.sub_im, abs_lt] at him
    have hgg := E4Orient.eq_of_exp_eq_im hex him.2 him.1
    have hll := ha.inj hgg
    exact hum (show u = m by rw [← sg_lt hu01, ← sg_lt hm01, hll])
  obtain ⟨φ, hφm, hφc, hφmaps, hφ0, hφ1, hφs, hφrun⟩ := clock_strict hFc hnc
  have hsgI : ∀ v, sg v ∈ unitInterval := fun v => Ioo_subset_Icc_self (sg_mem v)
  have h0I : (0 : ℝ) ∈ unitInterval := ⟨le_rfl, zero_le_one⟩
  have h1I : (1 : ℝ) ∈ unitInterval := ⟨zero_le_one, le_rfl⟩
  refine ⟨fun v => φ (sg v), fun a b h => hφm (hsgI a) (hsgI b) (sg_strictMono h),
    hφc.comp_continuous continuous_sg hsgI, fun v => ⟨?_, ?_⟩, fun v => ?_, ?_, ?_⟩
  · rw [← hφ0]; exact hφm h0I (hsgI v) (sg_mem v).1
  · rw [← hφ1]; exact hφm (hsgI v) h1I (sg_mem v).2
  · rw [hA, hφrun _ (hsgI v), hFmid _ (sg_mem v), lt_sg]
  · intro s hs t ht hst
    obtain ⟨s', hs', rfl⟩ := hφs s hs
    obtain ⟨t', ht', rfl⟩ := hφs t ht
    have hst' : s' < t' := (hφm.lt_iff_lt hs' ht').1 hst
    obtain ⟨u, hu, hne⟩ := hnc s' hs' t' ht' hst'
    have huI : u ∈ unitInterval := ⟨hs'.1.trans hu.1, hu.2.trans ht'.2⟩
    refine ⟨φ u, ⟨hφm.monotoneOn hs' huI hu.1, hφm.monotoneOn huI ht' hu.2⟩, ?_⟩
    rw [hA, hφrun _ huI, hφrun _ hs']
    exact hne
  · rintro w ⟨t, ht, rfl⟩
    obtain ⟨s, hs, rfl⟩ := hφs t ht
    rw [hA, hφrun s hs]
    rcases eq_or_lt_of_le hs.1 with h0 | h0
    · left
      rw [hF, ← h0]
      exact Lib.N77_4.proj_zero _
    rcases eq_or_lt_of_le hs.2 with h1 | h1
    · right; left
      rw [hF, h1]
      exact Lib.N77_4.proj_one _
    · exact Or.inr (Or.inr ⟨_, hFmid s ⟨h0, h1⟩⟩)

/-! ### The lens avoids both paths -/

/-- A lifted line, moved by some sheets, is a lift of the same path. -/
lemma lifts_translate {a : Passage} {A : Curve} (ha : a.lifts A) (n : ℤ) : (a.translate n).lifts A := by
  have hpos : (a.translate n).pos = Lib.N29_5.deckLine a n := by
    funext t
    show deck n (a.pos t) = a.pos t + ((2 * Real.pi * n : ℝ) : ℂ) * Complex.I
    simp only [deck, fullTurn]
    push_cast
    ring
  have h : (a.translate n).line := by
    have hp := Lib.N29_5.proper_deckLine ha.1 n
    rw [← hpos] at hp
    exact ⟨ha.1.1, hp.cont, hp.inj, hp.lo, hp.hi⟩
  refine ⟨h, ?_⟩
  rw [Lib.N77_4.map_expPacked h, ← ha.2, Lib.N77_4.map_expPacked ha.1]
  refine IGBlueprint.Lib.N1_2.ofFun_congr fun u hu => ?_
  rcases Lib.N77_4.icc_cases hu with rfl | rfl | hu'
  · rw [Lib.N77_4.proj_zero, Lib.N77_4.proj_zero]
  · rw [Lib.N77_4.proj_one, Lib.N77_4.proj_one]
  · rw [Lib.N77_4.proj_mem _ hu', Lib.N77_4.proj_mem _ hu', hpos]
    refine congrArg _ (Complex.exp_eq_exp_iff_exists_int.2 ⟨n, ?_⟩)
    unfold Lib.N29_5.deckLine
    push_cast
    ring

lemma translate_zero (p : Passage) : p.translate 0 = p := by
  have h : (p.translate 0).pos = p.pos := by
    funext t
    show deck 0 (p.pos t) = p.pos t
    simp [deck]
  cases p
  simp only [Passage.translate] at h ⊢
  rw [h]

/-- The lifted lines of one path and of its next copy bound a strip which the path does not meet. -/
lemma gap_avoids {p p' : Passage} {A : Curve} (hp : p.lifts A) (hpos : p'.pos = Lib.N29_5.deckLine p 1)
    (habove : Lib.N29_1.Above p.pos p'.pos) {z : ℂ} (hz : z ∈ p.above) (hz' : z ∈ p'.below) :
    pt (Complex.exp z) ∉ A.trace := by
  intro hmem
  have hd : Lib.N29_5.DeckPair p p' := ⟨hp.1, hpos, habove⟩
  obtain ⟨T, -, -, -, -, -, htr⟩ := passage_clock hp
  have hgap : z ∈ Lib.N29_5.deckGap p 0 := by
    rw [← Lib.N29_5.gapRegion_eq hd]
    exact ⟨hz, hz'⟩
  rcases htr _ hmem with h | h | ⟨v, h⟩
  · exact Complex.exp_ne_zero z (OnePoint.coe_injective h)
  · exact OnePoint.coe_ne_infty _ h
  · obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 (OnePoint.coe_injective h)
    refine Lib.N29_5.deckGap_notMem hd hgap k ⟨v, ?_⟩
    rw [hk]
    show p.pos v + ((2 * Real.pi * k : ℝ) : ℂ) * Complex.I = _
    push_cast
    ring

/-- The two passages of the lens of `j`. -/
def lensA (e : Exp) (x : DirectedPair) (j : Bool) (k : ℤ) : Passage :=
  if e.side j then (liftA x).translate k else (liftB x).translate k
def lensC (e : Exp) (x : DirectedPair) (j : Bool) (k : ℤ) : Passage :=
  if e.side j then (liftB x).translate k else (liftA x).translate (k + 1)

lemma lens_avoids_pair {x : DirectedPair} {a b : Passage} (hord : orderedLifts a b x) (e : Exp) (j : Bool) {z : ℂ}
    (ha : z ∈ (if e.side j then a else b).above) (hc : z ∈ (if e.side j then b else a.translate 1).below) (i : Bool) :
    pt (Complex.exp z) ∉ (pr x i).trace := by
  obtain ⟨hp, hq, hall⟩ := hord
  set p := a with hpdef
  set q := b with hqdef
  have h0 := hall 0
  have hm := hall (-1)
  have h1 := hall 1
  simp only [zero_add] at h0
  rw [show (-1 : ℤ) + 1 = 0 by norm_num] at hm
  simp only [translate_zero] at h0 hm
  obtain ⟨pq0, qp1, -⟩ := h0
  obtain ⟨-, qm, -⟩ := hm
  obtain ⟨pq1, -⟩ := h1
  have hdeck : ∀ (r : Passage) (i j : ℤ), j = i + 1 →
      (r.translate j).pos = Lib.N29_5.deckLine (r.translate i) 1 := by
    intro r i k hk
    subst hk
    funext t
    show deck (i + 1) (r.pos t) = deck i (r.pos t) + ((2 * Real.pi * (1 : ℤ) : ℝ) : ℂ) * Complex.I
    simp only [deck, fullTurn]
    push_cast
    ring
  have hpos1 : (p.translate 1).pos = Lib.N29_5.deckLine p 1 := by
    have := hdeck p 0 1 (by norm_num)
    rwa [translate_zero] at this
  have hposq1 : (q.translate 1).pos = Lib.N29_5.deckLine q 1 := by
    have := hdeck q 0 1 (by norm_num)
    rwa [translate_zero] at this
  have hposm : q.pos = Lib.N29_5.deckLine (q.translate (-1)) 1 := by
    have := hdeck q (-1) 0 (by norm_num)
    rwa [translate_zero] at this
  -- the three pairs `(line, next copy)`
  have abA : Lib.N29_1.Above p.pos (p.translate 1).pos := by
    intro w hw
    have h1 : w ∈ closure q.above := qp1.2.2.2 hw
    exact closure_mono pq0.2.1 h1
  have abB : Lib.N29_1.Above q.pos (q.translate 1).pos := by
    intro w hw
    have h1 : w ∈ closure (p.translate 1).above := pq1.2.2.2 hw
    exact closure_mono qp1.2.1 h1
  have abC : Lib.N29_1.Above (q.translate (-1)).pos q.pos := by
    intro w hw
    have h1 : w ∈ closure p.above := pq0.2.2.2 hw
    exact closure_mono qm.2.1 h1
  have hmq : (q.translate (-1)).lifts x.2 := lifts_translate hq (-1)
  cases hs : e.side j
  · simp only [hs, Bool.false_eq_true, if_false] at ha hc
    cases i
    · exact gap_avoids hp hpos1 abA (pq0.2.1 ha) hc
    · exact gap_avoids hq hposq1 abB ha (pq1.1 hc)
  · simp only [hs, if_true] at ha hc
    cases i
    · exact gap_avoids hp hpos1 abA ha (qp1.1 hc)
    · exact gap_avoids hmq hposm abC (qm.2.1 ha) hc

/-! ### Arrival and the join -/

lemma arrive_mem (e : Exp) (x : DirectedPair) (γ : Ray × Ray) (j : Bool)
    (hfin : (aux e x γ j).finish ∈ (pr x j).trace) :
    arrive e x γ j ∈ unitInterval ∧ (pr x j).run (arrive e x γ j) = (aux e x γ j).finish := by
  set z := (aux e x γ j).finish with hz
  set T := {t ∈ unitInterval | (pr x j).run t = z} with hT
  have hTne : T.Nonempty := by
    obtain ⟨t, ht, hte⟩ := hfin
    exact ⟨t, ht, hte⟩
  have hTc : IsClosed T :=
    (IGBlueprint.Lib.N1_2.continuousOn_run (pr x j)).preimage_isClosed_of_isClosed isClosed_Icc
      isClosed_singleton
  have hbdd : BddBelow T := ⟨0, fun t ht => ht.1.1⟩
  have e1 : arrive e x γ j = sInf T := by
    change sInf (insert 1 T) = sInf T
    obtain ⟨t, ht⟩ := hTne
    rw [csInf_insert hbdd ⟨t, ht⟩]
    exact min_eq_right ((csInf_le hbdd ht).trans ht.1.2)
  have h := hTc.csInf_mem hTne hbdd
  rw [← e1] at h
  exact h

/-- Clocks for the two halves of the line. -/
lemma line_clock (e : Exp) (x : DirectedPair) (γ : Ray × Ray) (j : Bool)
    (hfin : (aux e x γ j).finish ∈ (pr x j).trace) :
    ∃ φJ φP : ℝ → ℝ, MonotoneOn φJ unitInterval ∧ MapsTo φJ unitInterval unitInterval ∧ φJ 0 = 0 ∧
      (∀ t ∈ unitInterval, ∃ s ∈ unitInterval, φJ s = t) ∧ MonotoneOn φP unitInterval ∧
      (∀ t ∈ unitInterval, ∃ s ∈ unitInterval, φP s = t) ∧ φP 0 = 0 ∧ MapsTo φP unitInterval unitInterval ∧
      (∀ s ∈ Icc (0 : ℝ) (1 / 2), (line e x γ j).run (φJ s) = (aux e x γ j).run (2 * s)) ∧
      ∀ r ∈ unitInterval, (line e x γ j).run (φJ ((1 + φP r) / 2)) =
        (pr x j).run (arrive e x γ j + (1 - arrive e x γ j) * r) := by
  obtain ⟨haI, haz⟩ := arrive_mem e x γ j hfin
  set a := arrive e x γ j with ha
  set G : ℝ → Sph := fun r => (pr x j).run (a + (1 - a) * r) with hG
  have hmaps : MapsTo (fun r : ℝ => a + (1 - a) * r) unitInterval unitInterval := by
    intro r hr
    have h1 : 0 ≤ (1 - a) * r := mul_nonneg (by linarith [haI.2]) hr.1
    have h2 : (1 - a) * r ≤ (1 - a) * 1 := mul_le_mul_of_nonneg_left hr.2 (by linarith [haI.2])
    exact ⟨by linarith [haI.1], by linarith⟩
  have hGc : ContinuousOn G unitInterval :=
    (IGBlueprint.Lib.N1_2.continuousOn_run (pr x j)).comp
      (continuous_const.add (continuous_const.mul continuous_id)).continuousOn hmaps
  obtain ⟨φP, hPm, -, hPmaps, hP0, -, hPs, hPrun⟩ := Lib.N11_1FinFin.clock_exists hGc
  have h0I : (0 : ℝ) ∈ unitInterval := ⟨le_rfl, zero_le_one⟩
  have hP0r : ((pr x j).part a 1).run 0 = (aux e x γ j).run 1 := by
    have h := hPrun 0 h0I
    rw [hP0] at h
    refine h.trans ?_
    show (pr x j).run (a + (1 - a) * 0) = _
    rw [mul_zero, add_zero]
    exact haz
  set J : ℝ → Sph := fun s => if s ≤ 1 / 2 then (aux e x γ j).run (2 * s)
    else ((pr x j).part a 1).run (2 * s - 1) with hJ
  have hJc : ContinuousOn J unitInterval := by
    have h1 : ContinuousOn J (Icc (0 : ℝ) (1 / 2)) := by
      refine ((IGBlueprint.Lib.N1_2.continuousOn_run (aux e x γ j)).comp
        (continuous_const.mul continuous_id : Continuous fun s : ℝ => 2 * s).continuousOn (fun s hs => ?_)).congr (fun s hs => ?_)
      · exact ⟨by show (0 : ℝ) ≤ 2 * s; linarith [hs.1], by show 2 * s ≤ 1; linarith [hs.2]⟩
      · exact if_pos hs.2
    have h2 : ContinuousOn J (Icc (1 / 2 : ℝ) 1) := by
      refine ((IGBlueprint.Lib.N1_2.continuousOn_run ((pr x j).part a 1)).comp
        ((continuous_const.mul continuous_id).sub continuous_const : Continuous fun s : ℝ => 2 * s - 1).continuousOn
        (fun s hs => ?_)).congr (fun s hs => ?_)
      · exact ⟨by show (0 : ℝ) ≤ 2 * s - 1; linarith [hs.1], by show 2 * s - 1 ≤ 1; linarith [hs.2]⟩
      · rcases eq_or_lt_of_le hs.1 with h | h
        · show J s = ((pr x j).part a 1).run (2 * s - 1)
          rw [← h]
          simp only [hJ, le_refl, if_true]
          rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num, show (1 : ℝ) - 1 = 0 by norm_num, hP0r]
        · exact if_neg (not_le.2 h)
    have h3 := h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc
    rwa [Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)] at h3
  obtain ⟨φJ, hJm, -, hJmaps, hJ0, -, hJs, hJrun⟩ := Lib.N11_1FinFin.clock_exists hJc
  have hline : line e x γ j = Curve.ofFun J := rfl
  refine ⟨φJ, φP, hJm, hJmaps, hJ0, hJs, hPm, hPs, hP0, hPmaps, fun s hs => ?_, fun r hr => ?_⟩
  · have hsI : s ∈ unitInterval := ⟨hs.1, hs.2.trans (by norm_num)⟩
    rw [hline, hJrun s hsI]
    exact if_pos hs.2
  · have hpI := hPmaps hr
    have hsI : (1 + φP r) / 2 ∈ unitInterval := ⟨by linarith [hpI.1], by linarith [hpI.2]⟩
    rw [hline, hJrun _ hsI]
    have h2 : 2 * ((1 + φP r) / 2) - 1 = φP r := by ring
    have hPr : ((pr x j).part a 1).run (φP r) = G r := hPrun r hr
    by_cases h : (1 + φP r) / 2 ≤ 1 / 2
    · have h0 : φP r = 0 := le_antisymm (by linarith) hpI.1
      have h1 : J ((1 + φP r) / 2) = (aux e x γ j).run 1 := by
        refine (if_pos h).trans ?_
        rw [h0]
        norm_num
      rw [h0] at hPr
      rw [h1, ← hP0r, hPr]
    · refine (if_neg h).trans ?_
      rw [h2, hPr]

/-! ### The lifted lens -/

/-- A boundary point of the lens is the image of a point of the closed half plane, or lies on both lines. -/
lemma lens_bdry {l : Lens} {a c : Passage} {A C : Curve} (ha : a.lifts A) (hc : c.lifts C) (hv : l.valid)
    (hw : l.walls a.packedLine c.packedLine) (hL : LiftOK l) {w : ℂ} (hwc : w ∈ closure (points l.dom)) :
    (pt (Complex.exp w) ∈ A.trace ∧ pt (Complex.exp w) ∈ C.trace) ∨
      ∃ q ∈ closure H \ {0}, l.liftMap q = w := by
  have hcont : Continuous fun u => pt (Lib.N29_5Fin.pk u) :=
    OnePoint.continuous_coe.comp Lib.N29_5Fin.continuous_pk
  have h1 : pt (Lib.N29_5Fin.pk w) ∈ closure l.room := by
    have h2 := image_closure_subset_closure_image (s := points l.dom) hcont (mem_image_of_mem _ hwc)
    exact h2
  obtain ⟨v, hv', hve⟩ := hv.2.2.2.1.surjOn h1
  have hends : ∀ {p : Passage} {P : Curve}, p.lifts P → ∀ u ∈ p.packedLine.trace, u = pt (Lib.N29_5Fin.pk w) →
      pt (Complex.exp w) ∈ P.trace := by
    intro p P hp u hu hue
    have hpl := Lib.N29_5.properLine_of_line hp.1
    obtain ⟨s, hs, hse⟩ := Lib.N29_5Fin.packed_point hpl hu
    have he : Lib.N29_5Fin.pk w = lineArc p.pos s := OnePoint.coe_injective (hue.symm.trans hse)
    have hm : |(Lib.N29_5Fin.pk w).re| + |(Lib.N29_5Fin.pk w).im| < 1 := Lib.N29_5Fin.pk_mem w
    have hs0 : 0 < s := by
      refine lt_of_le_of_ne hs.1 fun h => ?_
      rw [he, ← h] at hm
      norm_num [lineArc] at hm
    have hs1 : s < 1 := by
      refine lt_of_le_of_ne hs.2 fun h => ?_
      rw [he, h] at hm
      norm_num [lineArc] at hm
    rw [lineArc_mid ⟨hs0, hs1⟩] at he
    have hwe := Lib.N29_5Fin.pk_injective he
    obtain ⟨T, -, -, hTm, hTr, -, -⟩ := passage_clock hp
    refine ⟨T (Lib.N29_5Fin.lt s), Ioo_subset_Icc_self (hTm _), ?_⟩
    rw [hTr, ← hwe]
  rcases eq_or_ne v pole with rfl | hvp
  · left
    exact ⟨hends ha _ hw.1.2.1 hve, hends hc _ hw.2.1.2.1 hve⟩
  obtain ⟨q, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hvp
  have hq : q ∈ closure H := by
    have h := (OnePoint.isOpenEmbedding_coe (X := ℂ)).isEmbedding.closure_eq_preimage_closure_image H
    rw [h]
    exact hv'
  by_cases hq0 : q = 0
  · left
    subst hq0
    exact ⟨hends ha _ hw.1.1 hve, hends hc _ hw.2.1.1 hve⟩
  · right
    refine ⟨q, ⟨hq, hq0⟩, ?_⟩
    have h := hL.chart q ⟨hq, hq0⟩
    exact Lib.N29_5Fin.pk_injective (OnePoint.coe_injective (h.symm.trans hve))

/-- The preimages in the half plane follow a path of the lens to its end on the real line. -/
lemma lens_tendsto {l : Lens} (hv : l.valid) (hL : LiftOK l) {Y : Type} {F : Filter Y} {u : Y → ℂ} {w : Y → ℂ} {y : ℂ}
    (hy : y ∈ closure H \ {0}) (hu : ∀ᶠ n in F, u n ∈ H ∧ l.liftMap (u n) = w n)
    (hw : Tendsto w F (𝓝 (l.liftMap y))) : Tendsto u F (𝓝 y) := by
  have hcl : ∀ z ∈ closure H, pt z ∈ closure half := fun z hz =>
    Lib.N4_5.pt_mem_closure_half (mem_clH.1 hz)
  have huH : ∀ᶠ n in F, u n ∈ closure H \ {0} := hu.mono fun n hn =>
    ⟨subset_closure hn.1, fun h => by
      have : (0 : ℝ) < (u n).im := hn.1
      rw [show u n = 0 from h] at this
      simp at this⟩
  have hlim : Tendsto (fun n => l.chart (pt (u n))) F (𝓝 (l.chart (pt y))) := by
    have hcont : Continuous fun z => pt (Lib.N29_5Fin.pk z) :=
      OnePoint.continuous_coe.comp Lib.N29_5Fin.continuous_pk
    rw [hL.chart y hy]
    refine ((hcont.tendsto _).comp hw).congr' ?_
    filter_upwards [hu, huH] with n hn hn'
    rw [Function.comp_apply, hL.chart _ hn', hn.2]
  have hpt : Tendsto (fun n => pt (u n)) F (𝓝 (pt y)) := by
    refine (isClosed_closure (s := half)).isCompact.tendsto_nhds_of_unique_mapClusterPt
      (huH.mono fun n hn => hcl _ hn.1) fun v hv' hc => ?_
    set G := 𝓝 v ⊓ Filter.map (fun n => pt (u n)) F with hG
    have : G.NeBot := hc
    have h1 : G ≤ 𝓝[closure half] v := by
      refine inf_le_inf_left _ (le_principal_iff.2 ?_)
      exact huH.mono fun n hn => hcl _ hn.1
    have h2 : Tendsto l.chart G (𝓝 (l.chart v)) := (hv.2.2.1 v hv').mono_left h1
    have h3 : Tendsto l.chart G (𝓝 (l.chart (pt y))) := by
      refine Tendsto.mono_left ?_ (inf_le_right : G ≤ Filter.map (fun n => pt (u n)) F)
      rw [tendsto_map'_iff]
      exact hlim
    have h4 : l.chart v = l.chart (pt y) := tendsto_nhds_unique h2 h3
    exact hv.2.2.2.1.injOn hv' (hcl _ hy.1) h4
  exact ((OnePoint.isOpenEmbedding_coe (X := ℂ)).isEmbedding.tendsto_nhds_iff).2 hpt

/-! ### The local chart and the direction -/

lemma lens_avoids {x : DirectedPair} (hord : orderedLifts (liftA x) (liftB x) x) (e : Exp) (j : Bool) (k : ℤ) {z : ℂ}
    (ha : z ∈ (lensA e x j k).above) (hc : z ∈ (lensC e x j k).below) (i : Bool) :
    pt (Complex.exp z) ∉ (pr x i).trace := by
  refine lens_avoids_pair (IGBlueprint.Lib.N78_Mxl.ordered_translate hord k) e j ha ?_ i
  unfold lensC at hc
  rw [IGBlueprint.Lib.N78_Mxl.translate_translate, add_comm]
  exact hc

/-- **The direction of line `j` where path `j` arrives.** The wrong direction is impossible. -/
theorem arrival_wrong (e : Exp) (x : DirectedPair) (γ : Ray × Ray) (h : Base e x γ) (j : Bool) (θ : ℝ)
    {f : SphereMap} {U : Region} {B : Set Sph} {α β : ℝ}
    (hS : E4Side.Setting f U (line e x γ j) B α β) (harc : e.arc j = Ioo α β)
    (hinU : ∀ i, (pr x i).run '' Ico 0 (arrive e x γ i) ⊆ U)
    (hlim : Tendsto (fun t => InverseOn f disc ((pr x j).run t)) (𝓝[<] (arrive e x γ j)) (𝓝 (pt (cis θ)))) :
    ¬ (if e.side false then E4Side.Up f (line e x γ j) θ else E4Side.Down f (line e x γ j) θ) := by
  intro hwrong
  obtain ⟨hx1, hx2, hord, hside, -, -, hj, -⟩ := h
  have hjj := hj j
  have hji := hj (!j)
  obtain ⟨hlp, -, ⟨y, ⟨hys, -⟩, hfinish⟩, hsimple, hstart, -, -, hfin, hdisj, -, -, -, hzarc, -, -, hdarc, hsingle,
    -⟩ := hjj
  have hfin' := hji.2.2.2.2.2.2.2.1
  obtain ⟨y', -, hfinish'⟩ := hji.2.2.1
  set c := line e x γ j with hc
  set a := arrive e x γ j with ha
  set z := (aux e x γ j).finish with hz
  set l := lensOf e x j with hldef
  have h0I : (0 : ℝ) ∈ unitInterval := ⟨le_rfl, zero_le_one⟩
  have h1I : (1 : ℝ) ∈ unitInterval := ⟨zero_le_one, le_rfl⟩
  -- the point `z` on the free arc
  obtain ⟨t1, ht1, ht1z⟩ := hzarc
  have ht1' : t1 ∈ Ioo α β := harc ▸ ht1
  have ht1I : t1 ∈ unitInterval := ⟨(hS.α0.trans ht1'.1).le, (ht1'.2.trans hS.β1).le⟩
  have honly : ∀ t ∈ unitInterval, c.run t = z → t = t1 := by
    intro t ht he
    have h1 : t ∈ c.times (c.run t1) := ⟨ht, he.trans ht1z.symm⟩
    rw [hsingle t1 ht1] at h1
    exact h1
  have hzU : z ∉ U := fun hu => (hS.off _ hu).1 (ht1z ▸ mem_image_of_mem _ ht1I)
  have hpr : ∀ i : Bool, (pr x i).run 0 = pt 0 ∧ (pr x i).finish = pole := by
    intro i
    cases i
    · exact ⟨hx1.1, hx1.2.1⟩
    · exact ⟨hx2.1, hx2.2.1⟩
  have h0tr : ∀ i : Bool, pt 0 ∈ (pr x i).trace := fun i => ⟨0, h0I, (hpr i).1⟩
  have hpoletr : ∀ i : Bool, pole ∈ (pr x i).trace := fun i => ⟨1, h1I, (hpr i).2⟩
  have hzy : z = pt (l.project (y : ℂ)) := hfinish
  have hzfin : z ≠ pole := by rw [hzy]; exact OnePoint.coe_ne_infty _
  have hz0 : z ≠ pt 0 := fun h => hzU (h ▸ hS.zeroU)
  obtain ⟨haI, haz⟩ := arrive_mem e x γ j hfin
  obtain ⟨haI', haz'⟩ := arrive_mem e x γ (!j) hfin'
  rw [← ha, ← hz] at haz
  rw [← ha] at haI
  have ha0 : 0 < a := by
    refine lt_of_le_of_ne haI.1 fun e0 => hz0 ?_
    rw [← haz, ← e0, (hpr j).1]
  have ha1 : a < 1 := by
    refine lt_of_le_of_ne haI.2 fun e1 => hzfin ?_
    rw [← haz, e1]
    exact (hpr j).2
  -- `z` is not on the other path
  have hzother : z ∉ (pr x (!j)).trace := by
    rintro ⟨t, ht, hte⟩
    set a' := arrive e x γ (!j) with ha'
    by_cases hta : t < a'
    · exact hzU (hinU (!j) ⟨t, ⟨ht.1, hta⟩, hte⟩)
    · rw [not_lt] at hta
      have ha1' : a' < 1 := by
        refine lt_of_le_of_ne haI'.2 fun e1 => ?_
        have h2 : (aux e x γ (!j)).finish = pole := by
          rw [← haz', e1]
          exact (hpr (!j)).2
        rw [hfinish'] at h2
        exact OnePoint.coe_ne_infty _ h2
      obtain ⟨φJ, φP, -, hJmaps, -, -, -, -, -, hPmaps, -, hPr⟩ := line_clock e x γ (!j) hfin'
      set r := (t - a') / (1 - a') with hr
      have hrI : r ∈ unitInterval := by
        refine ⟨div_nonneg (by linarith) (by linarith), ?_⟩
        rw [hr, div_le_one (by linarith)]
        linarith [ht.2]
      have h := hPr r hrI
      rw [← ha'] at h
      have htr : a' + (1 - a') * r = t := by
        rw [hr, mul_div_cancel₀ _ (by linarith : (1 : ℝ) - a' ≠ 0)]
        ring
      rw [htr, hte] at h
      have hp := hPmaps hrI
      refine Set.disjoint_left.1 hdarc ⟨t1, ht1, ht1z⟩
        ⟨_, hJmaps ⟨by linarith [hp.1], by linarith [hp.2]⟩, h⟩
  obtain ⟨φJ, φP, hJm, hJmaps, hJ0, hJs, hPm, hPs, hP0, hPmaps, hL1, hL2⟩ := line_clock e x γ j hfin
  rw [← hc] at hL1 hL2
  rw [← ha] at hL2
  -- the lens and its two lifted lines
  have hprop : lensProp e x j l := Classical.epsilon_spec hlp
  obtain ⟨k, hk⟩ := hprop.1
  have hinc : l.incident (lensA e x j k) (lensC e x j k) := by
    unfold lensA lensC
    cases hs : e.side j <;> simpa [hs] using hk
  obtain ⟨hv, hcomp, hw⟩ := hinc
  have hlogdom : e.logSeed j ∈ points l.dom := hprop.2.2
  have hR : (e.side j ≠ j) ↔ e.side false = true := by
    cases j
    · simp
    · revert hside
      cases e.side false <;> cases e.side true <;> simp
  set pj : Passage := if e.side false then lensA e x j k else lensC e x j k with hpj
  set pk : Passage := if e.side false then lensC e x j k else lensA e x j k with hpk
  have hlifts : pj.lifts (pr x j) ∧ pk.lifts (pr x (!j)) := by
    have h1 : ((liftA x).translate k).lifts x.1 := lifts_translate hord.1 k
    have h2 : ((liftB x).translate k).lifts x.2 := lifts_translate hord.2.1 k
    have h3 : ((liftA x).translate (k + 1)).lifts x.1 := lifts_translate hord.1 (k + 1)
    rw [hpj, hpk]
    unfold lensA lensC
    cases j
    · cases hs : e.side false
      · exact ⟨h3, h2⟩
      · exact ⟨h1, h2⟩
    · cases hs : e.side false
      · have hs' : e.side true = true := by
          rw [hs] at hside
          exact Bool.of_not_eq_false (Ne.symm hside)
        simp only [hs', if_true, if_false, Bool.false_eq_true]
        exact ⟨h2, h1⟩
      · have hs' : e.side true = false := by
          rw [hs] at hside
          exact Bool.eq_false_iff.2 (Ne.symm hside)
        simp only [hs', if_true, if_false, Bool.false_eq_true]
        exact ⟨h2, h3⟩
  have hliftA : (lensA e x j k).line ∧ (lensC e x j k).line := by
    have h1 := hlifts.1.1
    have h2 := hlifts.2.1
    rw [hpj] at h1
    rw [hpk] at h2
    cases hs : e.side false
    · simp only [hs, Bool.false_eq_true, if_false] at h1 h2
      exact ⟨h2, h1⟩
    · simp only [hs, if_true] at h1 h2
      exact ⟨h1, h2⟩
  have hAC : ∃ A C : Curve, (lensA e x j k).lifts A ∧ (lensC e x j k).lifts C ∧
      (A = pr x j ∧ C = pr x (!j) ∨ A = pr x (!j) ∧ C = pr x j) := by
    have h1 := hlifts.1
    have h2 := hlifts.2
    rw [hpj] at h1
    rw [hpk] at h2
    cases hs : e.side false
    · simp only [hs, Bool.false_eq_true, if_false] at h1 h2
      exact ⟨_, _, h2, h1, Or.inr ⟨rfl, rfl⟩⟩
    · simp only [hs, if_true] at h1 h2
      exact ⟨_, _, h1, h2, Or.inl ⟨rfl, rfl⟩⟩
  obtain ⟨A, C, hA, hC, hcases⟩ := hAC
  obtain ⟨hL, τ, σw, hW⟩ := exists_walls (Lib.N29_5.properLine_of_line hliftA.1)
    (Lib.N29_5.properLine_of_line hliftA.2) hv hw
  have hDsub : points l.dom ⊆ (lensA e x j k).gapRegion (lensC e x j k) := by
    obtain ⟨w, -, he⟩ := hcomp
    rw [he]
    exact connectedComponentIn_subset _ _
  have havoid : ∀ w ∈ points l.dom, ∀ i, pt (Complex.exp w) ∉ (pr x i).trace := fun w hwD i =>
    lens_avoids hord e j k (hDsub hwD).1 (hDsub hwD).2 i
  have hbdry : ∀ w ∈ closure (points l.dom), (pt (Complex.exp w) ∈ (pr x j).trace ∧
      pt (Complex.exp w) ∈ (pr x (!j)).trace) ∨ ∃ q ∈ closure H \ {0}, l.liftMap q = w := by
    intro w hwc
    rcases lens_bdry hA hC hv hw hL hwc with ⟨h1, h2⟩ | h
    · left
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨h1, h2⟩
      · exact ⟨h2, h1⟩
    · exact Or.inr h
  -- the two half lines
  obtain ⟨Tj, hTm, hTc, hTI, hTr, hTnc, -⟩ := passage_clock hlifts.1
  obtain ⟨Tk, -, -, hTkI, hTkr, -, -⟩ := passage_clock hlifts.2
  set σs : ℝ := if e.side false then 1 else -1 with hσs
  have hσ : σs = 1 ∨ σs = -1 := by rw [hσs]; split_ifs <;> simp
  have hσ2 : σs * σs = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  have hσy : 0 < σs * y := by
    rw [hσs]
    cases hs : e.side false
    · have hn : ¬ (e.side j ≠ j) := fun h => by simpa [hs] using hR.1 h
      rw [if_neg hn] at hys
      simp only [Bool.false_eq_true, if_false]
      linarith
    · rw [if_pos (hR.2 hs)] at hys
      simp only [if_true]
      linarith
  have hy0 : y ≠ 0 := fun h => by rw [h, mul_zero] at hσy; exact lt_irrefl _ hσy
  set μ : ℝ → ℝ := fun q => if e.side false then τ q else σw q with hμ
  have hon : ∀ q : ℝ, 0 < σs * q → l.liftMap (q : ℂ) = pj.pos (μ q) := by
    intro q hq
    rw [hσs] at hq
    rw [hpj]
    simp only [hμ]
    cases hs : e.side false
    · simp only [hs, Bool.false_eq_true, if_false] at hq ⊢
      exact hW.left q (by linarith)
    · simp only [hs, if_true] at hq ⊢
      exact hW.right q (by linarith)
  have hoff : ∀ q : ℝ, q ≠ 0 → ¬ 0 < σs * q → pt (l.project (q : ℂ)) ∈ (pr x (!j)).trace := by
    intro q hq0 hq
    have hex : ∃ t, l.liftMap (q : ℂ) = pk.pos t := by
      rw [hσs] at hq
      rw [hpk]
      cases hs : e.side false
      · simp only [hs, Bool.false_eq_true, if_false] at hq ⊢
        have : 0 < q := lt_of_le_of_ne (by linarith) (Ne.symm hq0)
        exact ⟨_, hW.right q this⟩
      · simp only [hs, if_true] at hq ⊢
        have : q < 0 := lt_of_le_of_ne (by linarith) hq0
        exact ⟨_, hW.left q this⟩
    obtain ⟨t, ht⟩ := hex
    refine ⟨Tk t, Ioo_subset_Icc_self (hTkI t), ?_⟩
    rw [hTkr, ← ht]
    rfl
  have hrun : ∀ q : ℝ, 0 < σs * q → (pr x j).run (Tj (μ q)) = pt (l.project (q : ℂ)) := by
    intro q hq
    rw [hTr, ← hon q hq]
    rfl
  -- `z` is met once by path `j`
  have huniq : ∀ t ∈ unitInterval, (pr x j).run t = z → t = a := by
    intro t ht hte
    have hat : a ≤ t := by
      by_contra hcon
      exact hzU (hinU j ⟨t, ⟨ht.1, not_le.1 hcon⟩, hte⟩)
    set r := (t - a) / (1 - a) with hr
    have hrI : r ∈ unitInterval := by
      refine ⟨div_nonneg (by linarith) (by linarith), ?_⟩
      rw [hr, div_le_one (by linarith)]
      linarith [ht.2]
    have htr : a + (1 - a) * r = t := by
      rw [hr, mul_div_cancel₀ _ (by linarith : (1 : ℝ) - a ≠ 0)]
      ring
    have hmem : ∀ r' ∈ unitInterval, (1 + φP r') / 2 ∈ unitInterval := fun r' hr' => by
      have := hPmaps hr'
      exact ⟨by linarith [this.1], by linarith [this.2]⟩
    have hval : ∀ r' ∈ unitInterval, (pr x j).run (a + (1 - a) * r') = z →
        φJ ((1 + φP r') / 2) = t1 := fun r' hr' h =>
      honly _ (hJmaps (hmem r' hr')) ((hL2 r' hr').trans h)
    have h1 := hval r hrI (by rw [htr]; exact hte)
    have h0 := hval 0 h0I (by rw [mul_zero, add_zero]; exact haz)
    have hall : ∀ r' ∈ Icc 0 r, (pr x j).run (a + (1 - a) * r') = z := by
      intro r' hr'
      have hr'I : r' ∈ unitInterval := ⟨hr'.1, hr'.2.trans hrI.2⟩
      have hlo := hJm (hmem 0 h0I) (hmem r' hr'I) (by linarith [hPm h0I hr'I hr'.1])
      have hhi := hJm (hmem r' hr'I) (hmem r hrI) (by linarith [hPm hr'I hrI hr'.2])
      have he : φJ ((1 + φP r') / 2) = t1 := le_antisymm (hhi.trans h1.le) (h0.ge.trans hlo)
      rw [← hL2 r' hr'I, he]
      exact ht1z
    refine le_antisymm ?_ hat
    by_contra hcon
    rw [not_le] at hcon
    obtain ⟨u, hu, hne⟩ := hTnc a haI t ht hcon
    refine hne ?_
    have hur : (u - a) / (1 - a) ∈ Icc 0 r := by
      refine ⟨div_nonneg (by linarith [hu.1]) (by linarith), ?_⟩
      rw [hr]
      exact div_le_div_of_nonneg_right (by linarith [hu.2]) (by linarith)
    have h2 := hall _ hur
    rw [mul_div_cancel₀ _ (by linarith : (1 : ℝ) - a ≠ 0), show a + (u - a) = u by ring] at h2
    rw [h2, haz]
  have hμy : Tj (μ y) = a := by
    refine huniq _ (Ioo_subset_Icc_self (hTI _)) ?_
    rw [hrun y hσy, ← hzy]
  have hbelow : ∀ s ∈ Ico (0 : ℝ) (1 / 2), φJ s < t1 := by
    have hsimp : ∀ s ∈ Icc (0 : ℝ) (1 / 2), φJ s = t1 → s = 1 / 2 := by
      intro s hs he
      have h1 : (aux e x γ j).run (2 * s) = (aux e x γ j).run 1 := by
        rw [← hL1 s hs, he, ht1z]
        rfl
      obtain ⟨σ0, hσ0⟩ := hsimple
      have := hσ0.inj (2 * s) ⟨by linarith [hs.1], by linarith [hs.2]⟩ 1 ⟨hσ0.1.2.le, le_rfl⟩ h1
      linarith
    have hhalf : φJ (1 / 2) = t1 := by
      refine honly _ (hJmaps ⟨by norm_num, by norm_num⟩) ?_
      rw [hL1 _ ⟨by norm_num, le_rfl⟩, show (2 : ℝ) * (1 / 2) = 1 by norm_num]
      rfl
    intro s hs
    have h1 := hJm (show s ∈ unitInterval from ⟨hs.1, hs.2.le.trans (by norm_num)⟩)
      (show (1 / 2 : ℝ) ∈ unitInterval from ⟨by norm_num, by norm_num⟩) hs.2.le
    rw [hhalf] at h1
    exact lt_of_le_of_ne h1 fun he => hs.2.ne (hsimp s ⟨hs.1, hs.2.le⟩ he)
  have hhalf : φJ (1 / 2) = t1 := by
    refine honly _ (hJmaps ⟨by norm_num, by norm_num⟩) ?_
    rw [hL1 _ ⟨by norm_num, le_rfl⟩, show (2 : ℝ) * (1 / 2) = 1 by norm_num]
    rfl
  -- the auxiliary, lifted
  have hauxc := IGBlueprint.Lib.N1_2.continuousOn_run (aux e x γ j)
  have hauxoff : ∀ s ∈ unitInterval, (aux e x γ j).run s ≠ z → ∀ i, (aux e x γ j).run s ∉ (pr x i).trace := by
    intro s hs hne i hmem
    refine Set.disjoint_left.1 hdisj ⟨⟨s, hs, rfl⟩, hne⟩ ?_
    cases i
    · exact Or.inl hmem
    · exact Or.inr hmem
  have hauxne : ∀ s ∈ unitInterval, (aux e x γ j).run s ≠ pole ∧ (aux e x γ j).run s ≠ pt 0 := by
    intro s hs
    by_cases hsz : (aux e x γ j).run s = z
    · rw [hsz]; exact ⟨hzfin, hz0⟩
    · exact ⟨fun h => hauxoff s hs hsz j (h ▸ hpoletr j), fun h => hauxoff s hs hsz j (h ▸ h0tr j)⟩
  have hex : ∀ s : unitInterval, ∃ w : ℂ, pt w = (aux e x γ j).run s := fun s =>
    OnePoint.ne_infty_iff_exists.1 (hauxne s s.2).1
  choose β0 hβ0 using hex
  have hβc : Continuous β0 := by
    refine (OnePoint.isOpenEmbedding_coe (X := ℂ)).isEmbedding.continuous_iff.2 ?_
    have e1 : (fun w : ℂ => (w : Sph)) ∘ β0 = fun s : unitInterval => (aux e x γ j).run s := funext hβ0
    rw [e1]
    exact hauxc.comp_continuous continuous_subtype_val fun s => s.2
  set βe : ℝ → ℂ := fun s => β0 (projIcc 0 1 zero_le_one s) with hβe
  have hβec : Continuous βe := hβc.comp continuous_projIcc
  have hβev : ∀ s ∈ unitInterval, pt (βe s) = (aux e x γ j).run s := by
    intro s hs
    simp only [hβe, projIcc_of_mem zero_le_one hs, hβ0]
  have hβne : ∀ s, βe s ≠ 0 := fun s h => by
    refine (hauxne _ (projIcc 0 1 zero_le_one s).2).2 ?_
    rw [← hβ0]
    exact congrArg pt h
  have hβ00 : βe 0 = e.seed j := by
    refine OnePoint.coe_injective ((hβev 0 h0I).trans ?_)
    exact hstart
  have hseed : Complex.exp (e.logSeed j) = βe 0 := by
    have hs0 : e.seed j ≠ 0 := hβ00 ▸ hβne 0
    rw [hβ00, Exp.logSeed, Complex.exp_add, Complex.exp_log hs0]
    have : Complex.exp (((e.2.2.2.1 j : ℤ) : ℝ) * (fullTurn : ℝ) * Complex.I) = 1 := by
      rw [show (fullTurn : ℝ) = 2 * π from rfl]
      refine Complex.exp_eq_one_iff.2 ⟨e.2.2.2.1 j, ?_⟩
      push_cast
      ring
    rw [this, mul_one]
  obtain ⟨αl, ⟨hα0, hαe⟩, -⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    (⟨βe, hβec⟩ : C(ℝ, ℂ)) (a₀ := (0 : ℝ)) (e₀ := e.logSeed j) hseed
    (fun s => mem_compl_singleton_iff.2 (hβne s))
  have hαv : ∀ s, Complex.exp (αl s) = βe s := fun s => congrFun hαe s
  have hDopen : IsOpen (points l.dom) := l.dom.isOpen
  have hin_dom : Ico (0 : ℝ) 1 ⊆ αl ⁻¹' points l.dom := by
    refine isPreconnected_Ico.subset_of_closure_inter_subset (hDopen.preimage αl.continuous)
      ⟨0, ⟨le_rfl, zero_lt_one⟩, show αl 0 ∈ points l.dom by rw [hα0]; exact hlogdom⟩ ?_
    rintro s ⟨hsc, hs⟩
    have hsI : s ∈ unitInterval := ⟨hs.1, hs.2.le⟩
    have hsz : (aux e x γ j).run s ≠ z := by
      intro hsz
      obtain ⟨σ0, hσ0⟩ := hsimple
      have := hσ0.inj s hsI 1 ⟨hσ0.1.2.le, le_rfl⟩ hsz
      exact hs.2.ne this
    have htr : ∀ i, pt (Complex.exp (αl s)) ∉ (pr x i).trace := fun i => by
      rw [hαv, hβev s hsI]
      exact hauxoff s hsI hsz i
    have hcl : αl s ∈ closure (points l.dom) :=
      (αl.continuous.closure_preimage_subset _) hsc
    rcases hbdry _ hcl with ⟨h1, -⟩ | ⟨q, hq, hqe⟩
    · exact absurd h1 (htr j)
    rcases real_cases hq with h | ⟨r, rfl, hr⟩
    · exact show αl s ∈ points l.dom from hqe ▸ hL.maps h
    · exfalso
      have hr0 : r ≠ 0 := by rcases hr with h | h <;> linarith
      by_cases hrs : 0 < σs * r
      · refine htr j ⟨Tj (μ r), Ioo_subset_Icc_self (hTI _), ?_⟩
        rw [hrun r hrs, ← hqe]
        rfl
      · refine htr (!j) ?_
        rw [← hqe]
        exact hoff r hr0 hrs
  have hyH : ((y : ℝ) : ℂ) ∈ closure H \ {0} := ⟨ofReal_clH y, by simpa using hy0⟩
  have hα1 : αl 1 = l.liftMap (y : ℂ) := by
    have hcl : αl 1 ∈ closure (points l.dom) := by
      refine mem_closure_of_tendsto (b := 𝓝[<] (1 : ℝ)) (f := αl) αl.continuous.continuousWithinAt ?_
      filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with s hs
      exact hin_dom ⟨hs.1.le, hs.2⟩
    have hz1 : pt (Complex.exp (αl 1)) = z := by
      rw [hαv, hβev 1 h1I]
      rfl
    rcases hbdry _ hcl with ⟨-, h2⟩ | ⟨q, hq, hqe⟩
    · exact absurd (hz1 ▸ h2) hzother
    rcases real_cases hq with h | ⟨r, rfl, hr⟩
    · exact absurd (show pt (Complex.exp (αl 1)) ∈ (pr x j).trace from hz1 ▸ hfin)
        (havoid _ (hqe ▸ hL.maps h) j)
    have hr0 : r ≠ 0 := by rcases hr with h | h <;> linarith
    have hpr1 : pt (l.project (r : ℂ)) = z := by
      rw [← hz1, ← hqe]
      rfl
    have hrs : 0 < σs * r := by
      by_contra hrs
      exact hzother (hpr1 ▸ hoff r hr0 hrs)
    have h1 : Tj (μ r) = a :=
      huniq _ (Ioo_subset_Icc_self (hTI _)) (by rw [hrun r hrs, hpr1])
    have h2 : μ r = μ y := hTm.injective (h1.trans hμy.symm)
    rw [← hqe, hon r hrs, h2, ← hon y hσy]
  have huex : ∀ s ∈ Ico (0 : ℝ) 1, ∃ q ∈ H, l.liftMap q = αl s := fun s hs => hL.surj (hin_dom hs)
  set u : ℝ → ℂ := fun s => Classical.epsilon fun q => q ∈ H ∧ l.liftMap q = αl s with hu
  have huv : ∀ s ∈ Ico (0 : ℝ) 1, u s ∈ H ∧ l.liftMap (u s) = αl s := fun s hs =>
    Classical.epsilon_spec (huex s hs)
  have hut : Tendsto u (𝓝[<] 1) (𝓝 (y : ℂ)) := by
    refine lens_tendsto hv hL hyH (w := αl) ?_ ?_
    · filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with s hs
      exact huv s ⟨hs.1.le, hs.2⟩
    · rw [← hα1]
      exact αl.continuous.continuousWithinAt
  -- the closed half disk
  have hy' : 0 < |y| := abs_pos.2 hy0
  obtain ⟨δ, hδ, hδc⟩ := Metric.continuousWithinAt_iff.1 (hL.cont _ hyH) π Real.pi_pos
  set ρ : ℝ := min (δ / 2) (|y| / 2) with hρ
  have hρ0 : 0 < ρ := lt_min (by positivity) (by positivity)
  have hρy : ρ < |y| := (min_le_right _ _).trans_lt (by linarith)
  have hρδ : ρ < δ := (min_le_left _ _).trans_lt (by linarith)
  have hDc : E4Orient.Dc y ρ ⊆ closure H \ {0} := by
    intro q hq
    refine ⟨mem_clH.2 hq.2, fun h0 => ?_⟩
    have h := mem_closedBall.1 hq.1
    rw [show q = 0 from h0, dist_eq_norm, zero_sub, norm_neg, Complex.norm_real, Real.norm_eq_abs] at h
    linarith
  have hDo : E4Orient.Do y ρ ⊆ H := fun q hq => hq.2
  have hnear : ∀ q ∈ E4Orient.Dc y ρ, dist (l.liftMap q) (l.liftMap y) < π := fun q hq =>
    hδc (hDc hq) ((mem_closedBall.1 hq.1).trans_lt hρδ)
  have hφc : ContinuousOn l.project (E4Orient.Dc y ρ) := (hL.cont.mono hDc).cexp
  have hφi : InjOn l.project (E4Orient.Dc y ρ) := by
    intro q1 h1 q2 h2 he
    have hd : ‖l.liftMap q1 - l.liftMap q2‖ < 2 * π := by
      rw [← dist_eq_norm]
      have := dist_triangle_right (l.liftMap q1) (l.liftMap q2) (l.liftMap y)
      linarith [hnear q1 h1, hnear q2 h2]
    have him : |(l.liftMap q1 - l.liftMap q2).im| < 2 * π := (Complex.abs_im_le_norm _).trans_lt hd
    rw [Complex.sub_im, abs_lt] at him
    exact hL.inj (hDc h1) (hDc h2) (E4Orient.eq_of_exp_eq_im he him.2 him.1)
  have hφd : DifferentiableOn ℂ l.project (E4Orient.Do y ρ) := (hL.diff.mono hDo).cexp
  -- the real line near `y`, in the time of path `j`
  have hside_s : ∀ s : ℝ, |s| < |y| → 0 < σs * (y + σs * s) := by
    intro s hs
    have h1 : σs * y = |y| := by
      rw [← abs_of_pos hσy, abs_mul]
      rcases hσ with h | h <;> rw [h] <;> simp
    have h2 : σs * (y + σs * s) = |y| + s := by
      rw [mul_add, ← mul_assoc, hσ2, one_mul, h1]
    rw [h2]
    linarith [(abs_lt.1 hs).1]
  set g : ℝ → ℝ := fun s => Tj (μ (y + σs * s)) with hg
  have hg0 : g 0 = a := by simp only [hg, mul_zero, add_zero]; exact hμy
  have hgrun : ∀ s, |s| < |y| → (pr x j).run (g s) = pt (l.project ((y + σs * s : ℝ) : ℂ)) := fun s hs =>
    hrun _ (hside_s s hs)
  have hμm : StrictMonoOn (fun s => μ (y + σs * s)) (Ioo (-|y|) |y|) := by
    intro s hs t ht hst
    have h1 := hside_s s (abs_lt.2 hs)
    have h2 := hside_s t (abs_lt.2 ht)
    rw [hσs] at h1 h2 ⊢
    simp only [hμ]
    cases hse : e.side false
    · simp only [hse, Bool.false_eq_true, if_false] at h1 h2 ⊢
      exact hW.la (show y + -1 * t < 0 by linarith) (show y + -1 * s < 0 by linarith)
        (by linarith)
    · simp only [hse, if_true] at h1 h2 ⊢
      exact hW.rm (show 0 < y + 1 * s by linarith) (show 0 < y + 1 * t by linarith) (by linarith)
  have hμc : ContinuousOn (fun s => μ (y + σs * s)) (Ioo (-|y|) |y|) := by
    have hlin : Continuous fun s : ℝ => y + σs * s := continuous_const.add (continuous_const.mul continuous_id)
    have hm : ∀ s ∈ Ioo (-|y|) |y|, 0 < σs * (y + σs * s) := fun s hs => hside_s s (abs_lt.2 hs)
    rw [hσs] at hm hlin ⊢
    simp only [hμ]
    cases hse : e.side false
    · simp only [hse, Bool.false_eq_true, if_false] at hm hlin ⊢
      exact hW.lc.comp hlin.continuousOn fun s hs => show y + -1 * s < 0 by linarith [hm s hs]
    · simp only [hse, if_true] at hm hlin ⊢
      exact hW.rc.comp hlin.continuousOn fun s hs => show 0 < y + 1 * s by linarith [hm s hs]
  have hgm : StrictMonoOn g (Ioo (-|y|) |y|) := fun s hs t ht hst => hTm (hμm hs ht hst)
  have hgc : ContinuousOn g (Ioo (-|y|) |y|) := hTc.comp_continuousOn hμc
  have hsub : Icc (-ρ) ρ ⊆ Ioo (-|y|) |y| := fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have h0m : (0 : ℝ) ∈ Ioo (-|y|) |y| := ⟨by linarith, hy'⟩
  have habs : ∀ s ∈ Ioo (-|y|) |y|, |s| < |y| := fun s hs => abs_lt.2 hs
  have hinU' : ∀ s ∈ Ioc 0 ρ, pt (l.project ((y - σs * s : ℝ) : ℂ)) ∈ U := by
    intro s hs
    have hm : -s ∈ Ioo (-|y|) |y| := hsub ⟨by linarith [hs.2], by linarith [hs.1, hρ0]⟩
    have h1 : g (-s) < a := hg0 ▸ hgm hm h0m (by linarith [hs.1])
    have h2 := hgrun (-s) (habs _ hm)
    rw [show y + σs * -s = y - σs * s by ring] at h2
    rw [← h2]
    exact hinU j ⟨_, ⟨(hTI _).1.le, h1⟩, rfl⟩
  have hafter : ∀ t ∈ unitInterval, a < t → (pr x j).run t ∈ c.trace := by
    intro t ht hat
    set r := (t - a) / (1 - a) with hr
    have hrI : r ∈ unitInterval := by
      refine ⟨div_nonneg (by linarith) (by linarith), ?_⟩
      rw [hr, div_le_one (by linarith)]
      linarith [ht.2]
    have htr : a + (1 - a) * r = t := by
      rw [hr, mul_div_cancel₀ _ (by linarith : (1 : ℝ) - a ≠ 0)]
      ring
    have hp := hPmaps hrI
    exact ⟨_, hJmaps ⟨by linarith [hp.1], by linarith [hp.2]⟩, (hL2 r hrI).trans (by rw [htr])⟩
  have htail : ∀ s ∈ Ioc 0 ρ, pt (l.project ((y + σs * s : ℝ) : ℂ)) ∉ U := by
    intro s hs hcon
    have hm : s ∈ Ioo (-|y|) |y| := hsub ⟨by linarith [hs.1, hρ0], hs.2⟩
    have h1 : a < g s := hg0 ▸ hgm h0m hm hs.1
    rw [← hgrun s (habs _ hm)] at hcon
    exact (hS.off _ hcon).1 (hafter _ (Ioo_subset_Icc_self (hTI _)) h1)
  -- the line just before `t1`
  have hbef : ∃ η > 0, ∀ t ∈ Ioo (t1 - η) t1, ∃ q ∈ E4Orient.Do y ρ, c.run t = pt (l.project q) := by
    have h1 : ∀ᶠ s in 𝓝[<] (1 : ℝ), u s ∈ ball (y : ℂ) ρ := hut (ball_mem_nhds _ hρ0)
    obtain ⟨b, hb, hbs⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' (zero_lt_one' ℝ)).1 h1
    set s0 : ℝ := (max b 0 + 1) / 4 with hs0
    have hb1 : max b 0 < 1 := max_lt hb zero_lt_one
    have hs00 : 0 ≤ s0 := by rw [hs0]; linarith [le_max_right b 0]
    have hs0h : s0 < 1 / 2 := by rw [hs0]; linarith
    have hs0b : max b 0 < 2 * s0 := by rw [hs0]; linarith
    refine ⟨t1 - φJ s0, sub_pos.2 (hbelow s0 ⟨hs00, hs0h⟩), fun t ht => ?_⟩
    rw [sub_sub_cancel] at ht
    have hs0I : s0 ∈ unitInterval := ⟨hs00, by linarith⟩
    have htI : t ∈ unitInterval := ⟨(hJmaps hs0I).1.trans ht.1.le, ht.2.le.trans ht1I.2⟩
    obtain ⟨s, hsI, hst⟩ := hJs t htI
    have hs1 : s0 < s := by
      by_contra hcon
      have := hJm hsI hs0I (not_lt.1 hcon)
      linarith [ht.1]
    have hs2 : s < 1 / 2 := by
      by_contra hcon
      have := hJm (show (1 / 2 : ℝ) ∈ unitInterval from ⟨by norm_num, by norm_num⟩) hsI (not_lt.1 hcon)
      rw [hhalf, hst] at this
      linarith [ht.2]
    have h2s : 2 * s ∈ Ico (0 : ℝ) 1 := ⟨by linarith [hsI.1], by linarith⟩
    have hb2 : u (2 * s) ∈ ball (y : ℂ) ρ :=
      hbs ⟨(le_max_left b 0).trans_lt (hs0b.trans (by linarith)), h2s.2⟩
    refine ⟨u (2 * s), ⟨hb2, (huv _ h2s).1⟩, ?_⟩
    rw [← hst, hL1 s ⟨hsI.1, hs2.le⟩, ← hβev _ ⟨h2s.1, h2s.2.le⟩, ← hαv, ← (huv _ h2s).2]
    rfl
  have haft : ∃ η > 0, ∀ t ∈ Ioo t1 (t1 + η), ∃ s ∈ Ioo 0 ρ, c.run t = pt (l.project ((y + σs * s : ℝ) : ℂ)) := by
    set v := ρ / 2 with hv2
    have hvm : v ∈ Ioo (-|y|) |y| := hsub ⟨by linarith, by linarith⟩
    have h1 : a < g v := hg0 ▸ hgm h0m hvm (by positivity)
    have h2 : g v < 1 := (hTI _).2
    set r0 : ℝ := (g v - a) / (1 - a) with hr0
    have hr0p : 0 < r0 := div_pos (by linarith) (by linarith)
    have hr0I : r0 ∈ unitInterval := by
      refine ⟨hr0p.le, ?_⟩
      rw [hr0, div_le_one (by linarith)]
      linarith
    have hp0 := hPmaps hr0I
    set s0 := (1 + φP r0) / 2 with hs0
    have hs0I : s0 ∈ unitInterval := ⟨by rw [hs0]; linarith [hp0.1], by rw [hs0]; linarith [hp0.2]⟩
    have hz0' : (pr x j).run (a + (1 - a) * r0) = (pr x j).run (g v) := by
      rw [hr0, mul_div_cancel₀ _ (by linarith : (1 : ℝ) - a ≠ 0), show a + (g v - a) = g v by ring]
    have hgt : t1 < φJ s0 := by
      have hge : t1 ≤ φJ s0 := by
        rw [← hhalf]
        exact hJm ⟨by norm_num, by norm_num⟩ hs0I (by rw [hs0]; linarith [hp0.1])
      refine lt_of_le_of_ne hge fun he => ?_
      have h3 := hL2 r0 hr0I
      rw [← hs0, ← he, ht1z, hz0'] at h3
      have h4 := huniq _ (Ioo_subset_Icc_self (hTI _)) h3.symm
      exact h1.ne' h4
    refine ⟨φJ s0 - t1, sub_pos.2 hgt, fun t ht => ?_⟩
    rw [add_sub_cancel] at ht
    have htI : t ∈ unitInterval := ⟨ht1I.1.trans ht.1.le, ht.2.le.trans (hJmaps hs0I).2⟩
    obtain ⟨s, hsI, hst⟩ := hJs t htI
    have hs1 : 1 / 2 < s := by
      by_contra hcon
      have := hJm hsI (show (1 / 2 : ℝ) ∈ unitInterval from ⟨by norm_num, by norm_num⟩) (not_lt.1 hcon)
      rw [hhalf, hst] at this
      linarith [ht.1]
    have hs2 : s < s0 := by
      by_contra hcon
      have := hJm hs0I hsI (not_lt.1 hcon)
      linarith [ht.2]
    obtain ⟨r, hrI, hre⟩ := hPs (2 * s - 1) ⟨by linarith, by linarith [hsI.2]⟩
    have hrr : r < r0 := by
      by_contra hcon
      have := hPm hr0I hrI (not_lt.1 hcon)
      rw [hs0] at hs2
      linarith
    have hrp : 0 < r := by
      refine lt_of_le_of_ne hrI.1 fun h0 => ?_
      rw [← h0, hP0] at hre
      linarith
    have hval : c.run t = (pr x j).run (a + (1 - a) * r) := by
      rw [← hL2 r hrI, hre, show (1 + (2 * s - 1)) / 2 = s by ring, hst]
    have hlo : a < a + (1 - a) * r := by
      have : 0 < (1 - a) * r := mul_pos (by linarith) hrp
      linarith
    have hhi : a + (1 - a) * r < g v := by
      have : (1 - a) * r < (1 - a) * r0 := mul_lt_mul_of_pos_left hrr (by linarith)
      rw [hr0, mul_div_cancel₀ _ (by linarith : (1 : ℝ) - a ≠ 0)] at this
      linarith
    have hIcc : Icc 0 v ⊆ Ioo (-|y|) |y| := fun w hw => hsub ⟨by linarith [hw.1], by linarith [hw.2]⟩
    obtain ⟨s', hs', hse⟩ := intermediate_value_Ioo (by positivity : (0 : ℝ) ≤ v) (hgc.mono hIcc)
      (show a + (1 - a) * r ∈ Ioo (g 0) (g v) by rw [hg0]; exact ⟨hlo, hhi⟩)
    refine ⟨s', ⟨hs'.1, hs'.2.trans (by linarith)⟩, ?_⟩
    rw [hval, ← hse]
    exact hgrun s' (habs _ (hIcc ⟨hs'.1.le, hs'.2.le⟩))
  -- the point of the circle
  have hInv : ∀ t ∈ Ioo 0 a, InverseOn f disc ((pr x j).run t) ∈ disc ∧
      f (InverseOn f disc ((pr x j).run t)) = (pr x j).run t := by
    intro t ht
    have h1 : (pr x j).run t ∈ U := hinU j ⟨t, ⟨ht.1.le, ht.2⟩, rfl⟩
    exact Classical.epsilon_spec (p := fun q => q ∈ disc ∧ f q = (pr x j).run t)
      (hS.ext.1.2.2.1.surjOn h1)
  have hθz : E4Side.cm f θ = pt (l.project (y : ℂ)) := by
    have hmem : ∀ᶠ t in 𝓝[<] a, t ∈ Ioo 0 a := Ioo_mem_nhdsLT ha0
    have hcl : pt (cis θ) ∈ closure disc :=
      mem_closure_of_tendsto hlim (hmem.mono fun t ht => (hInv t ht).1)
    have h1 : Tendsto (fun t => f (InverseOn f disc ((pr x j).run t))) (𝓝[<] a) (𝓝 (f (pt (cis θ)))) := by
      refine (hS.ext.2 _ hcl).tendsto.comp ?_
      exact tendsto_nhdsWithin_iff.2 ⟨hlim, hmem.mono fun t ht => subset_closure (hInv t ht).1⟩
    have h2 : Tendsto (fun t => (pr x j).run t) (𝓝[<] a) (𝓝 (f (pt (cis θ)))) :=
      h1.congr' (hmem.mono fun t ht => (hInv t ht).2)
    have h3 : Tendsto (fun t => (pr x j).run t) (𝓝[<] a) (𝓝 ((pr x j).run a)) :=
      ((IGBlueprint.Lib.N1_2.continuousOn_run (pr x j) a haI).mono_of_mem_nhdsWithin
        (mem_of_superset hmem fun t ht => ⟨ht.1.le, ht.2.le.trans haI.2⟩)).tendsto
    have h4 := tendsto_nhds_unique h2 h3
    rw [haz, hzy] at h4
    exact h4
  have hland : Tendsto (fun s : ℝ => InverseOn f disc (pt (l.project ((y - σs * s : ℝ) : ℂ))))
      (𝓝[>] 0) (𝓝 (pt (cis θ))) := by
    have hm : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioo 0 ρ := Ioo_mem_nhdsGT hρ0
    have h1 : Tendsto (fun s => g (-s)) (𝓝[>] 0) (𝓝[<] a) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, hm.mono fun s hs => ?_⟩
      · have hc0 : ContinuousAt g 0 := hgc.continuousAt (Ioo_mem_nhds h0m.1 h0m.2)
        have hn : Tendsto (fun s : ℝ => -s) (𝓝[>] 0) (𝓝 0) := by
          have h := (continuous_neg.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
          rwa [neg_zero] at h
        rw [← hg0]
        exact hc0.tendsto.comp hn
      · have hm' : -s ∈ Ioo (-|y|) |y| := hsub ⟨by linarith [hs.2], by linarith [hs.1, hρ0]⟩
        exact hg0 ▸ hgm hm' h0m (by linarith [hs.1])
    refine (hlim.comp h1).congr' (hm.mono fun s hs => ?_)
    have hm' : -s ∈ Ioo (-|y|) |y| := hsub ⟨by linarith [hs.2], by linarith [hs.1, hρ0]⟩
    have h2 := hgrun (-s) (habs _ hm')
    rw [show y + σs * -s = y - σs * s by ring] at h2
    rw [Function.comp_apply, h2]
  -- the two sides
  obtain ⟨ε, hε, τ', hmono, hτ'⟩ : ∃ ε > 0, ∃ τ' : ℝ → ℝ, StrictMonoOn (fun v => τ' (θ + σs * v)) (Ioo (-ε) ε) ∧
      ∀ t ∈ Ioo (θ - ε) (θ + ε), τ' t ∈ Ico (0 : ℝ) 1 ∧ c.run (τ' t) = E4Side.cm f t := by
    rw [hσs]
    cases hse : e.side false
    · rw [hse] at hwrong
      simp only [Bool.false_eq_true, if_false] at hwrong ⊢
      obtain ⟨ε, hε, τ', hm, h⟩ := hwrong
      refine ⟨ε, hε, τ', fun s hs t ht hst => ?_, h⟩
      exact hm ⟨by linarith [ht.2], by linarith [ht.1]⟩ ⟨by linarith [hs.2], by linarith [hs.1]⟩ (by linarith)
    · rw [hse] at hwrong
      simp only [if_true] at hwrong ⊢
      obtain ⟨ε, hε, τ', hm, h⟩ := hwrong
      refine ⟨ε, hε, τ', fun s hs t ht hst => ?_, h⟩
      exact hm ⟨by linarith [hs.1], by linarith [hs.2]⟩ ⟨by linarith [ht.1], by linarith [ht.2]⟩ (by linarith)
  obtain ⟨η1, hη1, hbef'⟩ := hbef
  obtain ⟨η2, hη2, haft'⟩ := haft
  have ht1z' : c.run t1 = pt (l.project (y : ℂ)) := ht1z.trans hzy
  refine E4Orient.wrong_dir hS hσ hρ0 hφc hφi hφd ht1' ht1z' hinU' htail (lt_min hη1 hη2)
    (fun t ht => hbef' t ⟨?_, ht.2⟩) (fun t ht => haft' t ⟨ht.1, ?_⟩) hθz hland hε hmono hτ'
  · exact lt_of_le_of_lt (sub_le_sub_left (min_le_left _ _) _) ht.1
  · exact ht.2.trans_le (add_le_add_right (min_le_right _ _) _) |>.trans_le le_rfl

end IGBlueprint.E3
