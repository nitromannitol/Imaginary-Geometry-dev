import IGBlueprint.Lib.N46_3FinEnd
import IGBlueprint.Lib.N46_3FinShf
import IGBlueprint.Lib.N46_2FinRcB

/-!
# Node 46.3: visits, and two fields with the same record

`Geo.hit`: a visit happens at the first time of its label. `Tw`: what two fields with the same time and path at a visit have in common.
`Tw.early`: if also the field outside is the same, then the earlier records are the same.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N46_3Fin

open IGBlueprint InwardLift
open IGBlueprint.Lib.N46_2Fin (Sight out outer Rec pinned pinTest pinIx pinInt)

variable {K : ℝ} {p : Seed} {z : ℕ → ℂ} {g g' : WPField p.r} {i j : ℕ}

/-- The path of the chain. -/
abbrev eta (K : ℝ) (p : Seed) (g : WPField p.r) (s : ℝ) : ℂ := (chn K p g).η s

theorem Geo.clk (h : Geo K p z g) : (strp K p g).clock := h.marks.1.1

theorem Geo.eta_exp (h : Geo K p z g) (s : ℝ) : eta K p g s = Complex.exp ((strp K p g).liftAt s) := (h.valid.2.2.2.2.1 _).1.symm

theorem Geo.eta_cont (h : Geo K p z g) : Continuous (eta K p g) := h.valid.1.comp (phys_cont h.clk)

theorem Geo.lift_cont (h : Geo K p z g) : Continuous (strp K p g).liftAt := h.valid.2.2.2.1.comp (phys_cont h.clk)

theorem Geo.w_cont (h : Geo K p z g) : Continuous (chn K p g).w := h.marks.1.2.1

theorem Geo.v_cont (h : Geo K p z g) : Continuous (chn K p g).v := continuousOn_univ.1 h.marks.2.1.2.1

theorem Geo.least (h : Geo K p z g) {i : ℕ} {s : ℝ} (hs : eta K p g s = z i) : g ∈ act K p z i := by
  set V : Set ℝ := {t ∈ (chn K p g).I | (chn K p g).η t = z i} with hV
  have e : V = eta K p g ⁻¹' {z i} := by ext t; exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩
  have hc : IsClosed V := by rw [e]; exact isClosed_singleton.preimage h.eta_cont
  have h1 : Tendsto (pt ∘ eta K p g) atBot (𝓝 pole) := h.valid.2.1.comp (phys_bot h.clk)
  have h2 : ∀ᶠ t in atBot, pt (eta K p g t) ≠ pt (z i) := h1.eventually_ne (OnePoint.coe_ne_infty _).symm
  obtain ⟨b, hb⟩ := eventually_atBot.1 h2
  have h3 : BddBelow V := ⟨b, fun t ht => by
    by_contra hlt; push Not at hlt
    exact hb t hlt.le (congrArg pt ht.2)⟩
  exact ⟨hc.csInf_mem ⟨s, mem_univ _, hs⟩ h3, fun t ht => csInf_le h3 ht⟩

theorem hit (h : g ∈ act K p z i) : eta K p g (tm K p z i g) = z i := h.1.2

theorem tm_le (h : g ∈ act K p z i) {s : ℝ} (hs : eta K p g s = z i) : tm K p z i g ≤ s := h.2 ⟨mem_univ _, hs⟩

theorem Geo.between (h : Geo K p z g) {s t : ℝ} (hst : s < t) : ∃ i, g ∈ act K p z i ∧ tm K p z i g ∈ Ioo s t := by
  obtain ⟨i, r, ⟨h1, h2⟩, h3⟩ := h.dense _ _ (phys_mono h.clk hst)
  have h4 : (strp K p g).X r = z i := by
    have : r ∈ {a | (strp K p g).X a = z i} := by rw [h3]; rfl
    exact this
  obtain ⟨r', rfl⟩ := phys_surj h.clk r
  have h5 := h.least (s := r') h4
  have h6 : tm K p z i g = r' := by
    have : (strp K p g).phys (tm K p z i g) ∈ {a | (strp K p g).X a = z i} := hit h5
    rw [h3] at this
    exact (phys_mono h.clk).injective this
  exact ⟨i, h5, by rw [h6]; exact ⟨(phys_mono h.clk).lt_iff_lt.1 h1, (phys_mono h.clk).lt_iff_lt.1 h2⟩⟩

/-- The domains decrease. -/
theorem Geo.dom_le (h : Geo K p z g) (hij : tm K p z j g ≤ tm K p z i g) : dom K p z i g ≤ dom K p z j g :=
  (region_mono h.valid h.clk) hij
where
  region_mono {d : InwardLift} (hd : d.valid) (hc : d.clock) : Antitone fun s => win (d.regionAt s) := fun s t h => by
    show points (win (d.regionAt t)) ⊆ points (win (d.regionAt s))
    rw [N45_1Fin.points_region hd, N45_1Fin.points_region hd]
    exact N45_1Fin.dom_anti hd ((phys_mono hc).monotone h)

/-! ### The pins -/

/-- **The change of the pin is read from the field outside.** -/
theorem pin_diff (hr : 0 < p.r) (hj : N46_2Fin.Site (dom K p z j g)) (hle : dom K p z i g ≤ dom K p z j g) :
    pin K p z j g - pin K p z i g = -⌊(rcd K p z i g).2.2.2.read (pinTest (pinIx (out (dom K p z j g)))) / p.r⌋ := by
  rw [show (rcd K p z i g).2.2.2.read (pinTest (pinIx (out (dom K p z j g)))) = _ from
    N46_2Fin.read_res _ ((N46_2Fin.pin_supp hj).trans (N46_2Fin.out_mono hle))]
  show _ = pinInt p.r (pinIx (out (dom K p z j g))) (shift g.rep (exteriorIndex g (out (dom K p z i g)) * p.r))
  rw [N46_2Fin.pinInt_shift hr (N46_2Fin.good_pin hj).1, ← N46_2Fin.index_eq hr hj]
  rfl

theorem field_diff (g : WPField p.r) : shift g.rep (pin K p z j g * p.r) =
    shift (shift g.rep (pin K p z i g * p.r)) ((pin K p z j g - pin K p z i g : ℤ) * p.r) := by
  rw [N25_2Pin.shift_shift]; congr 1; push_cast; ring

/-- The outside at a larger domain. -/
theorem outer_read (hle : dom K p z i g ≤ dom K p z j g) : (rcd K p z j g).2.2.2 = ⟨out (dom K p z j g),
    shift (restrictField (out (dom K p z j g)) (rcd K p z i g).2.2.2.h) ((pin K p z j g - pin K p z i g : ℤ) * p.r)⟩ := by
  show (⟨out (dom K p z j g), restrictField _ (shift g.rep (pin K p z j g * p.r))⟩ : Patch) = _
  congr 1
  rw [field_diff (i := i), N29_12Fin.restrict_shift le_top]
  congr 1
  exact (N28_2Fin.restrict_restrict (N46_2Fin.out_mono hle) le_top _).symm

/-! ### Two fields with the same record -/

theorem deck_comb {x y : ℂ} {a b c d : ℤ} (h : deck a x = deck b y) (e : c = a + (d - b)) : deck c x = deck d y := by
  subst e
  unfold deck at h ⊢
  push_cast
  linear_combination h


/-- The good fields at a visit. -/
structure At (K : ℝ) (p : Seed) (z : ℕ → ℂ) (i : ℕ) (g : WPField p.r) : Prop where
  geo : Geo K p z g
  act : g ∈ act K p z i
  site : N46_2Fin.Site (dom K p z i g)

/-- What two fields with the same time and path have in common. -/
structure Tw (K : ℝ) (p : Seed) (z : ℕ → ℂ) (i : ℕ) (g g' : WPField p.r) : Prop where
  time : tm K p z i g' = tm K p z i g
  lift : ∀ s ≤ tm K p z i g, deck (pin K p z i g') ((strp K p g').liftAt s) = deck (pin K p z i g) ((strp K p g).liftAt s)
  U : ∀ s ≤ tm K p z i g, (chn K p g').U s = (chn K p g).U s
  w : ∀ s ≤ tm K p z i g, (chn K p g').w s + pin K p z i g' * fullTurn = (chn K p g).w s + pin K p z i g * fullTurn
  v : ∀ s ≤ tm K p z i g, (chn K p g').v s + pin K p z i g' * fullTurn = (chn K p g).v s + pin K p z i g * fullTurn

theorem path_cont (h : Geo K p z g) (i : ℕ) : Continuous (rcd K p z i g).2.1 := by
  show Continuous fun t => pt (deck (pin K p z i g) ((strp K p g).liftAt (min t (tm K p z i g))))
  refine OnePoint.continuous_coe.comp (Continuous.add (h.lift_cont.comp (by fun_prop)) continuous_const)

/-- **The path at rational times and the time are enough.** -/
theorem tw_of (h : Geo K p z g) (h' : Geo K p z g') (e1 : tm K p z i g = tm K p z i g')
    (e2 : ∀ q : ℚ, (rcd K p z i g).2.1 q = (rcd K p z i g').2.1 q) : Tw K p z i g g' := by
  have e3 := (Rat.denseRange_cast (𝕜 := ℝ)).equalizer (path_cont h i) (path_cont h' i) (funext e2)
  have e4 : ∀ s ≤ tm K p z i g, deck (pin K p z i g') ((strp K p g').liftAt s) = deck (pin K p z i g) ((strp K p g).liftAt s) := fun s hs => by
    have a1 : pt (deck (pin K p z i g) ((strp K p g).liftAt (min s (tm K p z i g)))) =
        pt (deck (pin K p z i g') ((strp K p g').liftAt (min s (tm K p z i g')))) := congrFun e3 s
    rw [← e1, min_eq_left hs] at a1
    exact (OnePoint.coe_injective a1).symm
  have e5 : ∀ s ≤ tm K p z i g, (strp K p g').liftAt s = deck (pin K p z i g - pin K p z i g') ((strp K p g).liftAt s) := fun s hs => by
    refine deck_inj (pin K p z i g') ?_
    rw [e4 s hs, N29_5Fin.deck_add]; congr 1; ring
  have key := fun s hs => twin h.valid h'.valid h.marks.1 h'.marks.1 h.marks.2 h'.marks.2 e5 (s := s) hs
  refine ⟨e1.symm, e4, fun s hs => ?_, fun s hs => ?_, fun s hs => ?_⟩
  · show win _ = win _
    rw [(key s hs).1]
  · show drv _ s + _ = drv _ s + _
    rw [(key s hs).2.1]; push_cast; ring
  · show sep _ s + _ = sep _ s + _
    rw [(key s hs).2.2]; push_cast; ring

namespace Tw

variable (T : Tw K p z i g g')
include T

theorem symm : Tw K p z i g' g :=
  ⟨T.time.symm, fun s hs => (T.lift s (T.time ▸ hs)).symm, fun s hs => (T.U s (T.time ▸ hs)).symm, fun s hs => (T.w s (T.time ▸ hs)).symm,
    fun s hs => (T.v s (T.time ▸ hs)).symm⟩

theorem eta (h : Geo K p z g) (h' : Geo K p z g') {s : ℝ} (hs : s ≤ tm K p z i g) : eta K p g' s = eta K p g s := by
  rw [h.eta_exp, h'.eta_exp, ← deck_exp (pin K p z i g'), T.lift s hs, deck_exp]

theorem past_sub (h : Geo K p z g) (h' : Geo K p z g') (h1 : g ∈ act K p z j) (h2 : tm K p z j g ≤ tm K p z i g) :
    g' ∈ act K p z j ∧ tm K p z j g' ≤ tm K p z j g := by
  have h3 : N46_3Fin.eta K p g' (tm K p z j g) = z j := (T.eta h h' h2).trans (hit h1)
  exact ⟨h'.least h3, tm_le (h'.least h3) h3⟩

/-- **The earlier visits are the same.** -/
theorem past (h : Geo K p z g) (h' : Geo K p z g') : ((g ∈ act K p z j ∧ tm K p z j g ≤ tm K p z i g) ↔
    g' ∈ act K p z j ∧ tm K p z j g' ≤ tm K p z i g') ∧
    (g ∈ act K p z j → tm K p z j g ≤ tm K p z i g → tm K p z j g' = tm K p z j g) := by
  have k1 : ∀ (h1 : g ∈ act K p z j) (h2 : tm K p z j g ≤ tm K p z i g), tm K p z j g' = tm K p z j g := fun h1 h2 => by
    obtain ⟨a1, a2⟩ := T.past_sub h h' h1 h2
    exact le_antisymm a2 (T.symm.past_sub h' h a1 (a2.trans (h2.trans T.time.ge))).2
  refine ⟨⟨fun ⟨h1, h2⟩ => ⟨(T.past_sub h h' h1 h2).1, by rw [k1 h1 h2, T.time]; exact h2⟩, fun ⟨h1, h2⟩ => ?_⟩, k1⟩
  obtain ⟨a1, a2⟩ := T.symm.past_sub h' h h1 h2
  exact ⟨a1, a2.trans (h2.trans T.time.le)⟩

/-- The domains and the changes of the pins at the earlier visits are the same. -/
theorem early_pin (hr : 0 < p.r) (h : Geo K p z g) (h' : Geo K p z g') (ho : (rcd K p z i g).2.2.2 = (rcd K p z i g').2.2.2)
    (h1 : g ∈ act K p z j) (h2 : tm K p z j g ≤ tm K p z i g) (hs : N46_2Fin.Site (dom K p z j g)) :
    dom K p z j g' = dom K p z j g ∧ pin K p z j g' - pin K p z i g' = pin K p z j g - pin K p z i g := by
  have e1 := (T.past h h').2 h1 h2
  have h2' := ((T.past h h').1.1 ⟨h1, h2⟩).2
  have e2 : dom K p z j g' = dom K p z j g := by
    show (chn K p g').U (tm K p z j g') = _
    rw [e1]; exact T.U _ h2
  refine ⟨e2, ?_⟩
  have a1 := pin_diff hr hs (h.dom_le h2)
  have hs' : N46_2Fin.Site (dom K p z j g') := by rw [e2]; exact hs
  have a2 := pin_diff hr hs' (h'.dom_le h2')
  let F : Patch → Window → ℤ := fun P W => -⌊P.read (pinTest (pinIx (out W))) / p.r⌋
  exact a2.trans ((congrArg₂ F ho.symm e2).trans a1.symm)

theorem early_lift (h2 : tm K p z j g ≤ tm K p z i g) (e1 : tm K p z j g' = tm K p z j g)
    (e4 : pin K p z j g' = pin K p z i g' + (pin K p z j g - pin K p z i g)) (t : ℝ) :
    (rcd K p z j g').2.1 t = (rcd K p z j g).2.1 t := by
  have h3 := T.lift (min t (tm K p z j g)) (le_trans (min_le_right t (tm K p z j g)) h2)
  have h4 := deck_comb h3 e4
  show pt (deck (pin K p z j g') ((strp K p g').liftAt (min t (tm K p z j g')))) =
        pt (deck (pin K p z j g) ((strp K p g).liftAt (min t (tm K p z j g))))
  rw [e1, h4]

omit T in
theorem early_outer (h : Geo K p z g) (h' : Geo K p z g') (ho : (rcd K p z i g).2.2.2 = (rcd K p z i g').2.2.2)
    (h2 : tm K p z j g ≤ tm K p z i g) (h2' : tm K p z j g' ≤ tm K p z i g') (e2 : dom K p z j g' = dom K p z j g)
    (e3 : pin K p z j g' - pin K p z i g' = pin K p z j g - pin K p z i g) : (rcd K p z j g').2.2.2 = (rcd K p z j g).2.2.2 := by
  rw [outer_read (h.dom_le h2), outer_read (h'.dom_le h2'), e3, e2, ho]

/-- **The earlier records are the same**, if the field outside is the same. -/
theorem early (hr : 0 < p.r) (h : Geo K p z g) (h' : Geo K p z g') (ho : (rcd K p z i g).2.2.2 = (rcd K p z i g').2.2.2)
    (h1 : g ∈ act K p z j) (h2 : tm K p z j g ≤ tm K p z i g) (hs : N46_2Fin.Site (dom K p z j g)) :
    pin K p z j g' - pin K p z i g' = pin K p z j g - pin K p z i g ∧
      (∀ t, (rcd K p z j g').2.1 t = (rcd K p z j g).2.1 t) ∧ (rcd K p z j g').2.2.2 = (rcd K p z j g).2.2.2 ∧
      (∀ s ≤ tm K p z j g, (chn K p g').w s + pin K p z j g' * fullTurn = (chn K p g).w s + pin K p z j g * fullTurn ∧
        (chn K p g').v s + pin K p z j g' * fullTurn = (chn K p g).v s + pin K p z j g * fullTurn) := by
  have e1 := (T.past h h').2 h1 h2
  have h2' := ((T.past h h').1.1 ⟨h1, h2⟩).2
  obtain ⟨e2, e3⟩ := T.early_pin hr h h' ho h1 h2 hs
  have e4 : pin K p z j g' = pin K p z i g' + (pin K p z j g - pin K p z i g) := by rw [← e3]; ring
  have e5 : (pin K p z j g' : ℝ) = pin K p z i g' + (pin K p z j g - pin K p z i g) := by rw [e4]; push_cast; ring
  refine ⟨e3, T.early_lift h2 e1 e4, early_outer h h' ho h2 h2' e2 e3, fun s hs => ⟨?_, ?_⟩⟩
  · rw [e5]; linarith [T.w s (hs.trans h2)]
  · rw [e5]; linarith [T.v s (hs.trans h2)]

end Tw

end IGBlueprint.Lib.N46_3Fin
