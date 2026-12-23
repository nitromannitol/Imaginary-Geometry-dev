import IGBlueprint.Lib.N37_4FinTipStp
import IGBlueprint.Lib.N37_4FinTipKt
import IGBlueprint.Lib.N37_4FinTipMsh
import IGBlueprint.Lib.N27_1Q11Mod

/-!
# Node 37.4: the record of a ray up to a free tip

`Tt U C S q`: the time of the stop at a free tip. `Ft U C S y`: the record of the second ray up to this time. `agree_of_sample`: two rays with
the same record up to a time agree up to this time. `up_inj`, `dn_inj`: the record at the stop is a function of the record at each later
time before the exit of the level, and the record at an earlier time is a function of the record at the stop.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N25_6Fin IGBlueprint.Lib.N62_7Fin
open IGBlueprint.Lib.N28_2Fin (Fine low_alive isOpen_alive encR decR)

variable {U C : Window} {q q' : Ray} {S : PrefixStop}

/-- Two rays with the same positions up to `τ`. -/
structure Agree (U : Window) (q q' : Ray) (τ : ℝ) : Prop where
  live : τ ∈ Alive U q
  live' : τ ∈ Alive U q'
  pos : ∀ u ≤ τ, posAt U q u = posAt U q' u

theorem Agree.symm {τ : ℝ} (h : Agree U q q' τ) : Agree U q' q τ := ⟨h.live', h.live, fun u hu => (h.pos u hu).symm⟩

theorem Agree.inFace {τ : ℝ} (h : Agree U q q' τ) {u : ℝ} (hu : u ≤ τ) : u ∈ Ray.inFace U q C ↔ u ∈ Ray.inFace U q' C := by
  rw [mem_inFace, mem_inFace, h.pos u hu]
  exact and_congr_left fun _ => ⟨fun _ => low_alive h.live' hu, fun _ => low_alive h.live hu⟩

theorem lower_iff {T b : ℝ} (hT : T ∈ Ray.inFace U q C) :
    b ∈ lowerBounds (Ray.visitTimes U q C) ↔ ∀ u ≤ T, u ∈ Ray.inFace U q C → b ≤ u := by
  refine ⟨fun h u _ hu => h (inFace_visit hu), fun h => lower_visit fun t ht => ?_⟩
  rcases le_total t T with h1 | h1
  · exact h t h1 ht
  · exact (h T le_rfl hT).trans h1

/-- **The opening depends on the ray up to a visit.** -/
theorem Agree.entry {τ T : ℝ} (h : Agree U q q' τ) (hT : T ∈ Ray.inFace U q C) (hTτ : T ≤ τ) : entry U q C = entry U q' C := by
  have hT' := (h.inFace hTτ).1 hT
  have h1 : lowerBounds (Ray.visitTimes U q C) = lowerBounds (Ray.visitTimes U q' C) := by
    ext b
    rw [lower_iff hT, lower_iff hT']
    exact forall₂_congr fun u hu => by rw [h.inFace (hu.trans hTτ)]
  have h2 : BddBelow (Ray.visitTimes U q C) ↔ BddBelow (Ray.visitTimes U q' C) := by unfold BddBelow; rw [h1]
  by_cases hb : BddBelow (Ray.visitTimes U q C)
  · rw [entry_some hb, entry_some (h2.1 hb), ← csSup_lowerBounds_eq_csInf hb ⟨T, inFace_visit hT⟩,
      ← csSup_lowerBounds_eq_csInf (h2.1 hb) ⟨T, inFace_visit hT'⟩, h1]
  · rw [entry_none hb, entry_none fun h' => hb (h2.2 h')]

/-- **The part up to a visit depends on the ray up to this time.** -/
theorem Agree.bt {τ T : ℝ} (h : Agree U q q' τ) (hq : Fine U q) (hq' : Fine U q') (hT : T ∈ Ray.inFace U q C) (hTτ : T ≤ τ) :
    Bt U C q T = Bt U C q' T := by
  have hT' := (h.inFace hTτ).1 hT
  show Ray.betweenCuts U q (N37_4Fin.entry U q C) T = Ray.betweenCuts U q' (N37_4Fin.entry U q' C) T
  rw [← h.entry hT hTτ]
  rcases he : N37_4Fin.entry U q C with _ | s
  · rw [cut_none hq hT.1 (head_cont hq hT.1), cut_none hq' hT'.1 (head_cont hq' hT'.1)]
    refine N5_2.ofFun_congr fun x hx => ?_
    unfold headF
    by_cases h0 : x ≤ 0
    · rw [ite_eq_left h0, ite_eq_left h0]
    · rw [ite_eq_right h0, ite_eq_right h0, h.pos _ (by linarith [log_nonpos' hx.2 (not_le.1 h0)])]
  · have hs := (entry_lt hq hT s he).le
    rw [cut_some hq hT.1 hs, cut_some hq' hT'.1 hs]
    refine N5_2.ofFun_congr fun x hx => ?_
    unfold midF
    rw [h.pos _ ((mid_mem hs hx).2.trans hTτ)]

theorem Agree.hit {τ T : ℝ} (h : Agree U q q' τ) (hq : Fine U q) (hq' : Fine U q') (hT : THit U C S q T) (hTτ : T ≤ τ) : THit U C S q' T :=
  ⟨(h.inFace hTτ).1 hT.1, by rw [← h.bt hq hq' hT.1 hTτ]; exact hT.2⟩

/-! ### Records -/

theorem sample_at {τ : ℝ} (h : (RayCut.cut τ).sample q = (RayCut.cut τ).sample q') (n : ℕ) {u : ℝ} (hu : u ≤ τ) : (q n).η u = (q' n).η u := by
  have h1 := congrArg (fun e : PlaneRay => e.η u) (congrFun h n)
  have h2 : (q n).η (min τ u) = (q' n).η (min τ u) := h1
  rwa [min_eq_right hu] at h2

theorem sample_mono {τ σ : ℝ} (h : (RayCut.cut τ).sample q = (RayCut.cut τ).sample q') (hs : σ ≤ τ) :
    (RayCut.cut σ).sample q = (RayCut.cut σ).sample q' := by
  funext n
  show (q n).absolute σ = (q' n).absolute σ
  rw [← N22_1Fin.absolute_absolute (q n) hs, ← N22_1Fin.absolute_absolute (q' n) hs]
  exact congrArg (fun e : PlaneRay => e.absolute σ) (congrFun h n)

theorem exit_le (hq : Fine U q) (hq' : Fine U q') {τ : ℝ} (h : (RayCut.cut τ).sample q = (RayCut.cut τ).sample q') {n : ℕ} :
    τ ≤ Ray.endTime U q n → τ ≤ Ray.endTime U q' n := fun hn => by
  by_contra hlt
  have hlt := not_le.1 hlt
  refine at_exit (n := n) hq' ?_
  have h1 := before_exit hq (hlt.trans_le hn)
  rwa [(hq.walks.read (hlt.trans_le hn).le).2, sample_at h n hlt.le, ← (hq'.walks.read le_rfl).2] at h1

theorem exit_lt (hq : Fine U q) (hq' : Fine U q') {τ : ℝ} (h : (RayCut.cut τ).sample q = (RayCut.cut τ).sample q') {n : ℕ}
    (hn : τ < Ray.endTime U q n) : τ < Ray.endTime U q' n := by
  refine (exit_le hq hq' h hn.le).lt_of_ne fun he => ?_
  refine at_exit (n := n) hq' ?_
  have h1 := before_exit hq hn
  rwa [(hq.walks.read hn.le).2, sample_at h n le_rfl, ← (hq'.walks.read he.le).2, he] at h1

/-- **Rays with the same record up to a time agree up to this time.** -/
theorem agree_of_sample (hq : Fine U q) (hq' : Fine U q') {τ : ℝ} (hτ : τ ∈ Alive U q) (h : (RayCut.cut τ).sample q = (RayCut.cut τ).sample q') :
    Agree U q q' τ := by
  obtain ⟨n, hn⟩ := hτ
  have hn' := exit_le hq hq' h hn
  refine ⟨⟨n, hn⟩, ⟨n, hn'⟩, fun u hu => ?_⟩
  rw [(hq.walks.read (hu.trans hn)).2, (hq'.walks.read (hu.trans hn')).2, sample_at h n hu]

/-! ### The record at the stop -/

/-- The time of the stop at a free tip. -/
def Tt (U C : Window) (S : PrefixStop) (q : Ray) : ℝ := sInf {T | THit U C S q T}

theorem Tt_eq (hq : Fine U q) (hS : S.Valid) {T : ℝ} (hT : THit U C S q T) : Tt U C S q = T := by
  have : {T | THit U C S q T} = {T} := Subset.antisymm (fun T' hT' => thit_unique hq hS hT' hT) (singleton_subset_iff.2 hT)
  unfold Tt; rw [this, csInf_singleton]

theorem Tt_hit (hq : Fine U q) (hS : S.Valid) (h : ∃ T, THit U C S q T) : THit U C S q (Tt U C S q) := by
  obtain ⟨T, hT⟩ := h
  rw [Tt_eq hq hS hT]; exact hT

/-- The event of a stop at a free tip. -/
def Ev (U C : Window) (S : PrefixStop) (q : Ray) : Prop := ∃ T, THit U C S q T

/-- **The record up to the stop.** -/
def Ft (U C : Window) (S : PrefixStop) (y : MaxPair U) : Bool × ℝ × N28_2Fin.RayStd :=
  if Ev U C S y.1 then (true, Tt U C S y.1, encR ((RayCut.cut (Tt U C S y.1)).sample y.1)) else (false, 0, default)

theorem Ft_ev {y : MaxPair U} (h : Ev U C S y.1) : Ft U C S y = (true, Tt U C S y.1, encR ((RayCut.cut (Tt U C S y.1)).sample y.1)) := ite_eq_left h

/-- The stops of the level `l`. -/
def Evl (U C : Window) (S : PrefixStop) (l : ℕ) (q : Ray) : Prop := Ev U C S q ∧ Tt U C S q < Ray.endTime U q l

/-- Good rays. -/
structure TGd (U : Window) (q : Ray) : Prop where
  fine : Fine U q
  good : ∀ n, q n ∈ N22_1Fin.Good

theorem TGd.code (h : TGd U q) (h' : TGd U q') {τ : ℝ} (he : encR ((RayCut.cut τ).sample q) = encR ((RayCut.cut τ).sample q')) :
    (RayCut.cut τ).sample q = (RayCut.cut τ).sample q' := by
  have h1 : ∀ {q : Ray}, TGd U q → decR (encR ((RayCut.cut τ).sample q)) = (RayCut.cut τ).sample q := fun h =>
    N28_2Fin.decR_encR fun n => N22_1Fin.good_absolute (h.good n) τ
  rw [← h1 h, he, h1 h']

/-- **From a later time to the stop.** -/
theorem up_inj (hS : S.Valid) {y y' : MaxPair U} (h : TGd U y.1) (h' : TGd U y'.1) {l : ℕ} {t : ℝ} (he : Rc U l t y = Rc U l t y')
    (hE : Evl U C S l y.1) (ht : Tt U C S y.1 < t) :
    Evl U C S l y'.1 ∧ Tt U C S y'.1 = Tt U C S y.1 ∧ Ft U C S y' = Ft U C S y := by
  have e1 : Tl U l t y.1 = Tl U l t y'.1 := congrArg Prod.fst he
  have e2 := congrArg Prod.snd he
  change encR ((RayCut.cut (Tl U l t y.1)).sample y.1) = encR ((RayCut.cut (Tl U l t y'.1)).sample y'.1) at e2
  rw [← e1] at e2
  have hs := h.code h' e2
  have hA := agree_of_sample h.fine h'.fine (τ := Tl U l t y.1) ⟨l, min_le_right _ _⟩ hs
  have hT := Tt_hit h.fine hS hE.1
  have hlt : Tt U C S y.1 < Tl U l t y.1 := lt_min ht hE.2
  have hT' := hA.hit h.fine h'.fine hT hlt.le
  have e3 := Tt_eq h'.fine hS hT'
  have hE' : Evl U C S l y'.1 := ⟨⟨_, hT'⟩, by rw [e3]; exact hlt.trans_le (e1 ▸ min_le_right _ _)⟩
  refine ⟨hE', e3, ?_⟩
  rw [Ft_ev hE'.1, Ft_ev hE.1, e3, sample_mono hs hlt.le]

/-- **From the stop to an earlier time.** -/
theorem dn_inj (hS : S.Valid) {y y' : MaxPair U} (h : TGd U y.1) (h' : TGd U y'.1) {l : ℕ} (he : Ft U C S y = Ft U C S y')
    (hE : Evl U C S l y.1) :
    Evl U C S l y'.1 ∧ Tt U C S y'.1 = Tt U C S y.1 ∧ ∀ s ≤ Tt U C S y.1, Rc U l s y' = Rc U l s y := by
  have hE' : Ev U C S y'.1 := by
    by_contra hn
    have := congrArg Prod.fst he
    unfold Ft at this
    rw [ite_eq_left hE.1, ite_eq_right hn] at this
    exact absurd this (by simp)
  rw [Ft_ev hE.1, Ft_ev hE'] at he
  have e1 : Tt U C S y.1 = Tt U C S y'.1 := congrArg (fun z => z.2.1) he
  have e2 := congrArg (fun z => z.2.2) he
  simp only [← e1] at e2
  have hs := h.code h' e2
  have h3 := exit_lt h.fine h'.fine hs hE.2
  refine ⟨⟨hE', e1 ▸ h3⟩, e1.symm, fun s hsT => ?_⟩
  have k1 : Tl U l s y.1 = s := min_eq_left (hsT.trans hE.2.le)
  have k2 : Tl U l s y'.1 = s := min_eq_left (hsT.trans h3.le)
  show (Tl U l s y'.1, _) = (Tl U l s y.1, _)
  rw [k1, k2, sample_mono hs hsT]

end IGBlueprint.Lib.N37_4Fin
