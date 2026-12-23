import IGBlueprint.Lib.N78_LastTail
import IGBlueprint.Lib.N1_2Mark
import IGBlueprint.Lib.N4_3Rep
import IGBlueprint.Lib.N17_2Step
import IGBlueprint.Traversals

/-!
# Node 78.2: the two legs of the pieces

For a held pair, the two pieces at a moving path are each a boundary segment followed by an arc.
`legs_second` and `legs_first` give them as paths of the strip, on the two sides of the middle line.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex

namespace IGBlueprint.Lib.N78_LastChamber

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N77_4 (Cross extPath uc run_eq_pt cross_uc)

/-- A held path of the strip which starts at the point of height `σ` of the left edge. -/
structure Held (m σ : ℝ) (c : Curve) : Prop where
  simple : c.Simple
  start : c.start = pt ((σ : ℂ) * I)
  finish : c.finish ∈ pt '' {z : ℂ | z.re = m}
  cl : c.trace ⊆ closure (pt '' {z : ℂ | z.re ∈ Ioo 0 m})
  first : c.firstTime (pt '' {z : ℂ | z.re = m}) = 1
  finite : pole ∉ c.trace

section

variable {m σ : ℝ} {c : Curve}

theorem Held.cross (hm : 0 < m) (h : Held m σ c) : Cross m σ (uc c) :=
  cross_uc hm h.simple h.finite h.start h.finish h.cl

theorem Held.run (h : Held m σ c) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : c.run t = pt (uc c t) :=
  run_eq_pt h.finite ht

theorem Held.path (hm : 0 < m) (h : Held m σ c) : Path m σ (uc c 1).im (uc c) := by
  refine { h.cross hm with far := fun t ht e => ?_, top := rfl }
  have le : c.firstTime (pt '' {z : ℂ | z.re = m}) ≤ t := by
    unfold Curve.firstTime
    refine csInf_le ⟨0, ?_⟩ (mem_insert_of_mem _ ⟨ht, uc c t, e, (h.run ht).symm⟩)
    rintro s (rfl | hs)
    · exact zero_le_one
    · exact hs.1.1
  rw [h.first] at le
  exact le_antisymm ht.2 le

theorem Held.trace (h : Held m σ c) : c.trace = pt '' (uc c '' Icc 0 1) := by
  rw [image_image]
  exact image_congr fun t ht => h.run ht

theorem deck_cont (k : ℤ) : Continuous (atInfinity (deck k)) := by
  have : deck k = fun w => (Homeomorph.addRight (fullTurn * k * I)) w := rfl
  rw [this]
  exact (Homeomorph.addRight (fullTurn * k * I)).onePointCongr.continuous

/-- The lift of a held path by `k` turns. -/
def lifted (c : Curve) (k : ℤ) (t : ℝ) : ℂ := uc c t + ((2 * Real.pi * k : ℝ) : ℂ) * I

theorem lifted_re (c : Curve) (k : ℤ) (t : ℝ) : (lifted c k t).re = (uc c t).re := by
  simp [lifted]

theorem lifted_im (c : Curve) (k : ℤ) (t : ℝ) :
    (lifted c k t).im = (uc c t).im + 2 * Real.pi * k := by
  simp [lifted]

theorem Held.lifted (hm : 0 < m) (h : Held m σ c) (k : ℤ) :
    Path m (σ + 2 * Real.pi * k) ((uc c 1).im + 2 * Real.pi * k)
      (IGBlueprint.Lib.N78_LastChamber.lifted c k) := by
  have P := h.path hm
  refine
    { cont := P.cont.add continuousOn_const
      inj := fun s hs t ht e => P.inj hs ht (add_right_cancel e)
      zero := ?_
      re := fun t ht => by rw [lifted_re]; exact P.re t ht
      one := by rw [lifted_re]; exact P.one
      far := fun t ht e => P.far t ht (by rwa [lifted_re] at e)
      top := by rw [lifted_im] }
  show uc c 0 + _ = _
  rw [P.zero]
  push_cast
  ring

theorem Held.shift_run (h : Held m σ c) (k : ℤ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    atInfinity (deck k) (c.run t) = pt (IGBlueprint.Lib.N78_LastChamber.lifted c k t) := by
  rw [h.run ht]
  show pt (deck k (uc c t)) = _
  congr 1
  simp [deck, IGBlueprint.Lib.N78_LastChamber.lifted, fullTurn]

theorem Held.shift_start (h : Held m σ c) (k : ℤ) :
    (c.map (atInfinity (deck k))).start = pt (((σ + 2 * Real.pi * k : ℝ) : ℂ) * I) := by
  have cont : ContinuousOn (atInfinity (deck k) ∘ c.run) unitInterval :=
    (deck_cont k).comp_continuousOn (N1_2.continuousOn_run c)
  unfold Curve.map
  rw [N4_3Rep.start_ofFun cont, Function.comp_apply]
  have : c.run 0 = pt ((σ : ℂ) * I) := h.start
  rw [this]
  show pt (deck k _) = _
  congr 1
  simp [deck, fullTurn]
  ring

theorem Held.shift_trace (h : Held m σ c) (k : ℤ) :
    (c.map (atInfinity (deck k))).trace =
      pt '' (IGBlueprint.Lib.N78_LastChamber.lifted c k '' Icc 0 1) := by
  rw [N30_2Trace.trace_map _ (deck_cont k), image_image]
  exact image_image (atInfinity (deck k)) c.run _ ▸ image_congr fun t ht => h.shift_run k ht

/-- The arc of a lift from the time `τ` on. -/
def tail (g : ℝ → ℂ) (τ t : ℝ) : ℂ := g (τ + t * (1 - τ))

theorem tail_mem {τ t : ℝ} (hτ : τ ∈ Ico (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    τ + t * (1 - τ) ∈ Icc (0 : ℝ) 1 := by
  have h1 : 0 ≤ 1 - τ := by linarith [hτ.2]
  constructor
  · nlinarith [mul_nonneg ht.1 h1, hτ.1]
  · nlinarith [mul_le_mul_of_nonneg_right ht.2 h1]

theorem tail_image (g : ℝ → ℂ) {τ : ℝ} (hτ : τ < 1) : tail g τ '' Icc 0 1 = g '' Icc τ 1 := by
  have pos : 0 < 1 - τ := by linarith
  have e : (fun t : ℝ => τ + t * (1 - τ)) '' Icc 0 1 = Icc τ 1 := by
    apply Subset.antisymm
    · rintro _ ⟨t, ht, rfl⟩
      constructor
      · nlinarith [mul_nonneg ht.1 pos.le]
      · nlinarith [mul_le_mul_of_nonneg_right ht.2 pos.le]
    · intro s hs
      refine ⟨(s - τ) / (1 - τ), ⟨div_nonneg (by linarith [hs.1]) pos.le, ?_⟩, ?_⟩
      · rw [div_le_one pos]
        linarith [hs.2]
      · show τ + (s - τ) / (1 - τ) * (1 - τ) = s
        rw [div_mul_cancel₀ _ pos.ne']
        ring
  rw [← e, image_image]
  rfl

/-- The leg made of the boundary segment from `H` to `y` and the tail of a path. -/
theorem tail_path {H y σ h τ : ℝ} {g : ℝ → ℂ} (hm : 0 < m) (ne : H ≠ y) (P : Path m σ h g)
    (hτ : τ ∈ Ico (0 : ℝ) 1) (at_τ : g τ = (y : ℂ) * I)
    (off : ∀ t ∈ Icc τ 1, (g t).re = 0 → (g t).im ∈ uIcc H y → t = τ) :
    Path m H h (legPath H y (tail g τ)) := by
  have pos : 0 < 1 - τ := by linarith [hτ.2]
  have one : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have maps : MapsTo (fun t : ℝ => τ + t * (1 - τ)) (Icc 0 1) (Icc 0 1) :=
    fun t ht => tail_mem hτ ht
  have e1 : τ + 1 * (1 - τ) = 1 := by ring
  refine leg_path hm ne (P.cont.comp (Continuous.continuousOn (by fun_prop)) maps) ?_ ?_
    (fun t ht => P.re _ (maps ht)) ?_ ?_ ?_ ?_
  · intro s hs t ht e
    have := P.inj (maps hs) (maps ht) e
    exact mul_right_cancel₀ pos.ne' (add_left_cancel this)
  · show g (τ + 0 * (1 - τ)) = _
    rw [zero_mul, add_zero, at_τ]
  · show (g (τ + 1 * (1 - τ))).re = m
    rw [e1]
    exact P.one
  · intro t ht e
    have := P.far _ (maps ht) e
    have h' : t * (1 - τ) = 1 * (1 - τ) := by rw [one_mul]; linarith
    exact mul_right_cancel₀ pos.ne' h'
  · show (g (τ + 1 * (1 - τ))).im = h
    rw [e1]
    exact P.top
  · intro t ht re im
    have mem : τ + t * (1 - τ) ∈ Icc τ 1 :=
      ⟨le_add_of_nonneg_right (mul_nonneg ht.1 pos.le), (maps ht).2⟩
    have := off _ mem re im
    have h' : t * (1 - τ) = 0 := by linarith
    exact (mul_eq_zero.1 h').resolve_right pos.ne'

/-- The arc from the point `pt (y I)` on, of a lift of a held path. -/
theorem between_lift (h : Held m σ c) (k : ℤ) {τ y : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1)
    (at_τ : IGBlueprint.Lib.N78_LastChamber.lifted c k τ = (y : ℂ) * I) :
    ((c.map (atInfinity (deck k))).between (pt ((y : ℂ) * I))
        (c.map (atInfinity (deck k))).finish).trace =
      pt '' (IGBlueprint.Lib.N78_LastChamber.lifted c k '' Icc τ 1) := by
  have cont : ContinuousOn (atInfinity (deck k) ∘ c.run) unitInterval :=
    (deck_cont k).comp_continuousOn (N1_2.continuousOn_run c)
  have inj : InjOn (atInfinity (deck k) ∘ c.run) unitInterval := by
    intro s hs t ht e
    apply h.simple hs ht
    have inj' : Function.Injective (atInfinity (deck k)) := by
      have : deck k = fun w => (Homeomorph.addRight (fullTurn * k * I)) w := rfl
      rw [this]
      exact (Homeomorph.addRight (fullTurn * k * I)).onePointCongr.injective
    exact inj' e
  have v : (atInfinity (deck k) ∘ c.run) τ = pt ((y : ℂ) * I) := by
    rw [Function.comp_apply, h.shift_run k hτ, at_τ]
  unfold Curve.map
  rw [← v, trace_tail cont inj hτ, image_image]
  exact image_congr fun t ht => h.shift_run k ⟨hτ.1.trans ht.1, ht.2⟩

theorem zero_shift (c : Curve) : c.map (atInfinity (deck 0)) = c := by
  have : atInfinity (deck 0) = id := by
    have e : deck 0 = id := by
      funext w
      simp [deck]
    rw [e]
    exact OnePoint.map_id
  unfold Curve.map
  rw [this, Function.id_comp]
  exact N1_2.ofFun_run (Quot.inductionOn c fun p => N4_3Rep.hasRep_ofRaw p)

theorem lifted_zero (c : Curve) : lifted c 0 = uc c := by
  funext t
  simp [lifted]

end

section

variable {m driver force : ℝ} {A X : Curve}

/-- The pieces of a path held at the driver, beside a path held at the force. -/
theorem legs_second (hm : 0 < m) (sep : force - driver ∈ Ioo 0 fullTurn)
    (hA : Held m driver A) (hX : Held m force X)
    (off : Disjoint (A.trace \ {A.start})
      (pt '' ((fun y : ℝ => (y : ℂ) * I) '' Icc (force - fullTurn) force)))
    (low : range (extPath (uc A)) ⊆ closure (downSet (extPath (uc X))))
    (high : range (extPath (lifted A 1)) ⊆ closure (upSet (extPath (uc X)))) :
    ∃ b c : ℝ → ℂ, ∃ h0 : ℝ,
      Path m force h0 b ∧ Path m force (h0 + 2 * Real.pi) c ∧
      Path m driver h0 (uc A) ∧ Path m (driver + 2 * Real.pi) (h0 + 2 * Real.pi) (lifted A 1) ∧
      range (extPath b) ⊆ closure (downSet (extPath (uc X))) ∧
      range (extPath c) ⊆ closure (upSet (extPath (uc X))) ∧
      (((linePiece force driver).map (atInfinity (fun z => z * I))).join A).trace =
        pt '' (b '' Icc 0 1) ∧
      (((linePiece force (driver + fullTurn)).map (atInfinity (fun z => z * I))).join
        (A.map (atInfinity (deck 1)))).trace = pt '' (c '' Icc 0 1) := by
  have turn : fullTurn = 2 * Real.pi := rfl
  have s1 := sep.1
  have s2 := sep.2
  rw [turn] at s2
  have P0 : Path m driver (uc A 1).im (uc A) := hA.path hm
  have P1 : Path m (driver + 2 * Real.pi) ((uc A 1).im + 2 * Real.pi) (lifted A 1) := by
    have := hA.lifted hm 1
    simpa only [Int.cast_one, mul_one] using this
  have X0 := hX.cross hm
  have zmem : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨le_rfl, zero_lt_one⟩
  have t0 : ∀ g : ℝ → ℂ, tail g 0 = g := fun g => by
    funext t
    simp [tail]
  have window : ∀ t ∈ Icc (0 : ℝ) 1, (uc A t).re = 0 →
      (uc A t).im ∈ Icc (force - 2 * Real.pi) force → t = 0 := by
    intro t ht re im
    by_contra ne
    have z : (0 : ℝ) ∈ unitInterval := ⟨le_rfl, zero_le_one⟩
    have mem : A.run t ∈ A.trace \ {A.start} :=
      ⟨⟨t, ht, rfl⟩, fun e => ne (hA.simple ht z e)⟩
    refine off.ne_of_mem mem (b := A.run t) ?_ rfl
    have e : uc A t = ((uc A t).im : ℂ) * I := by
      apply Complex.ext <;> simp [re]
    rw [hA.run ht]
    exact ⟨_, ⟨(uc A t).im, by rw [turn]; exact im, e.symm⟩, rfl⟩
  have B : Path m force (uc A 1).im (legPath force driver (tail (uc A) 0)) := by
    refine tail_path hm (by linarith) P0 zmem P0.zero fun t ht re im => ?_
    rw [uIcc_of_ge (by linarith : driver ≤ force)] at im
    exact window t ht re ⟨by linarith [im.1], im.2⟩
  have C : Path m force ((uc A 1).im + 2 * Real.pi)
      (legPath force (driver + 2 * Real.pi) (tail (lifted A 1) 0)) := by
    refine tail_path hm (by linarith) P1 zmem P1.zero fun t ht re im => ?_
    rw [uIcc_of_le (by linarith : force ≤ driver + 2 * Real.pi)] at im
    rw [lifted_re] at re
    rw [lifted_im, Int.cast_one, mul_one] at im
    exact window t ht re ⟨by linarith [im.1], by linarith [im.2]⟩
  rw [t0] at B C
  have rb : ∀ g : ℝ → ℂ, ∀ s : ℝ, 0 ≤ s → g 1 + (s : ℂ) = extPath g (1 + s) := by
    intro g s hs
    rw [IGBlueprint.Lib.N77_4.extPath_right _ (by linarith)]
    push_cast
    ring
  have sub : ∀ g : ℝ → ℂ, g '' Icc 0 1 ⊆ range (extPath g) := by
    rintro g _ ⟨t, ht, rfl⟩
    exact ⟨t, IGBlueprint.Lib.N77_4.extPath_mid _ ht⟩
  refine ⟨_, _, _, B, C, P0, P1, ?_, ?_, ?_, ?_⟩
  · exact leg_down hm X0 (by linarith) P0.zero (sub _)
      (fun s hs => ⟨1 + s, (rb _ s hs).symm⟩) low
  · exact leg_up hm X0 (by linarith) P1.zero (sub _)
      (fun s hs => ⟨1 + s, (rb _ s hs).symm⟩) high
  · rw [trace_leg _ _ _ hA.start, leg_image _ _ _ P0.zero, image_union, ← hA.trace]
  · have st := hA.shift_start 1
    have tr := hA.shift_trace 1
    simp only [Int.cast_one, mul_one] at st
    rw [turn, trace_leg _ _ _ st, leg_image _ _ _ P1.zero, image_union, ← tr]

/-- The pieces of a path held at the force, beside a path held at the driver. -/
theorem legs_first (hm : 0 < m) (sep : force - driver ∈ Ioo 0 fullTurn)
    (hX : Held m driver X) (hA : Held m force A)
    (off0 : pt ((driver : ℂ) * I) ∉ A.openTrace)
    (off1 : pt (((driver + 2 * Real.pi : ℝ) : ℂ) * I) ∉ A.openTrace)
    (low : range (extPath (lifted A (-1))) ⊆ closure (downSet (extPath (uc X))))
    (high : range (extPath (uc A)) ⊆ closure (upSet (extPath (uc X)))) :
    let u := sSup {y ∈ Icc (force - fullTurn) driver |
      pt (y * I) ∈ (A.map (atInfinity (deck (-1)))).trace}
    let v := sInf {y ∈ Icc driver force | pt (y * I) ∈ A.trace}
    ∃ b c : ℝ → ℂ, ∃ h1 : ℝ,
      Path m driver (h1 - 2 * Real.pi) b ∧ Path m driver h1 c ∧
      Path m (force - 2 * Real.pi) (h1 - 2 * Real.pi) (lifted A (-1)) ∧ Path m force h1 (uc A) ∧
      range (extPath b) ⊆ closure (downSet (extPath (uc X))) ∧
      range (extPath c) ⊆ closure (upSet (extPath (uc X))) ∧
      (((linePiece driver u).map (atInfinity (fun z => z * I))).join
        ((A.map (atInfinity (deck (-1)))).between (pt (u * I))
          (A.map (atInfinity (deck (-1)))).finish)).trace = pt '' (b '' Icc 0 1) ∧
      (((linePiece driver v).map (atInfinity (fun z => z * I))).join
        (A.between (pt (v * I)) A.finish)).trace = pt '' (c '' Icc 0 1) := by
  intro u v
  have turn : fullTurn = 2 * Real.pi := rfl
  have s1 := sep.1
  have s2 := sep.2
  rw [turn] at s2
  have P1 : Path m force (uc A 1).im (uc A) := hA.path hm
  have P0 : Path m (force - 2 * Real.pi) ((uc A 1).im - 2 * Real.pi) (lifted A (-1)) := by
    have := hA.lifted hm (-1)
    simpa only [Int.cast_neg, Int.cast_one, mul_neg, mul_one, ← sub_eq_add_neg] using this
  have X0 := hX.cross hm
  have contI : Continuous fun y : ℝ => pt ((y : ℂ) * I) :=
    OnePoint.continuous_coe.comp (by fun_prop)
  have closed : ∀ d : Curve, IsClosed d.trace := fun d =>
    (isCompact_Icc.image (N17_2Window.continuous_run d)).isClosed
  -- the two nearest contacts
  have umem : u ∈ {y ∈ Icc (force - fullTurn) driver |
      pt (y * I) ∈ (A.map (atInfinity (deck (-1)))).trace} := by
    refine IsClosed.csSup_mem (isClosed_Icc.inter ((closed _).preimage contI)) ?_
      ⟨driver, fun y hy => hy.1.2⟩
    refine ⟨force - fullTurn, ⟨le_rfl, by rw [turn]; linarith⟩, ?_⟩
    have st := hA.shift_start (-1)
    have e : force - fullTurn = force + 2 * Real.pi * ((-1 : ℤ) : ℝ) := by
      rw [turn]; push_cast; ring
    rw [e, ← st]
    exact ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  have vmem : v ∈ {y ∈ Icc driver force | pt (y * I) ∈ A.trace} := by
    refine IsClosed.csInf_mem (isClosed_Icc.inter ((closed _).preimage contI)) ?_
      ⟨driver, fun y hy => hy.1.1⟩
    refine ⟨force, ⟨by linarith, le_rfl⟩, ?_⟩
    rw [← hA.start]
    exact ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  -- their times
  obtain ⟨τu, τuI, eu⟩ : ∃ t ∈ Icc (0 : ℝ) 1, lifted A (-1) t = (u : ℂ) * I := by
    have := umem.2
    rw [hA.shift_trace] at this
    obtain ⟨_, ⟨t, ht, rfl⟩, e⟩ := this
    exact ⟨t, ht, OnePoint.coe_injective e⟩
  obtain ⟨τv, τvI, ev⟩ : ∃ t ∈ Icc (0 : ℝ) 1, uc A t = (v : ℂ) * I := by
    have := vmem.2
    rw [hA.trace] at this
    obtain ⟨_, ⟨t, ht, rfl⟩, e⟩ := this
    exact ⟨t, ht, OnePoint.coe_injective e⟩
  have not_one : ∀ t : ℝ, (uc A t).re = 0 → t ≠ 1 := by
    intro t re e
    rw [e, P1.one] at re
    exact hm.ne' re
  have τu1 : τu < 1 := by
    refine lt_of_le_of_ne τuI.2 (not_one τu ?_)
    rw [← lifted_re A (-1), eu]
    simp
  have τv1 : τv < 1 := by
    refine lt_of_le_of_ne τvI.2 (not_one τv ?_)
    rw [ev]
    simp
  -- neither contact is at the driver
  have udr : u < driver := by
    refine lt_of_le_of_ne umem.1.2 fun e => ?_
    have eA : uc A τu = ((driver + 2 * Real.pi : ℝ) : ℂ) * I := by
      have := eu
      rw [e] at this
      unfold lifted at this
      push_cast at this ⊢
      linear_combination this
    refine off1 ⟨τu, ⟨lt_of_le_of_ne τuI.1 fun z => ?_, τu1⟩, by rw [hA.run τuI, eA]⟩
    have := congrArg Complex.im eA
    rw [← z, P1.zero] at this
    simp at this
    linarith
  have vdr : driver < v := by
    refine lt_of_le_of_ne vmem.1.1 fun e => ?_
    have eA : uc A τv = (driver : ℂ) * I := by rw [ev, e]
    refine off0 ⟨τv, ⟨lt_of_le_of_ne τvI.1 fun z => ?_, τv1⟩, by rw [hA.run τvI, eA]⟩
    have := congrArg Complex.im eA
    rw [← z, P1.zero] at this
    simp at this
    linarith
  -- the two legs
  have B : Path m driver ((uc A 1).im - 2 * Real.pi) (legPath driver u (tail (lifted A (-1)) τu)) := by
    refine tail_path hm udr.ne' P0 ⟨τuI.1, τu1⟩ eu fun t ht re im => ?_
    have tI : t ∈ Icc (0 : ℝ) 1 := ⟨τuI.1.trans ht.1, ht.2⟩
    rw [uIcc_of_ge udr.le] at im
    have zi : lifted A (-1) t = ((lifted A (-1) t).im : ℂ) * I := by
      apply Complex.ext <;> simp [re]
    have mem : (lifted A (-1) t).im ∈ {y ∈ Icc (force - fullTurn) driver |
        pt (y * I) ∈ (A.map (atInfinity (deck (-1)))).trace} := by
      refine ⟨⟨umem.1.1.trans im.1, im.2⟩, ?_⟩
      rw [hA.shift_trace]
      exact ⟨_, ⟨t, tI, rfl⟩, congrArg pt zi⟩
    have le : (lifted A (-1) t).im ≤ u := le_csSup ⟨driver, fun y hy => hy.1.2⟩ mem
    have eq : (lifted A (-1) t).im = u := le_antisymm le im.1
    refine P0.inj tI τuI ?_
    rw [zi, eq, eu]
  have C : Path m driver (uc A 1).im (legPath driver v (tail (uc A) τv)) := by
    refine tail_path hm vdr.ne P1 ⟨τvI.1, τv1⟩ ev fun t ht re im => ?_
    have tI : t ∈ Icc (0 : ℝ) 1 := ⟨τvI.1.trans ht.1, ht.2⟩
    rw [uIcc_of_le vdr.le] at im
    have zi : uc A t = ((uc A t).im : ℂ) * I := by
      apply Complex.ext <;> simp [re]
    have mem : (uc A t).im ∈ {y ∈ Icc driver force | pt (y * I) ∈ A.trace} := by
      refine ⟨⟨im.1, im.2.trans vmem.1.2⟩, ?_⟩
      rw [hA.trace]
      exact ⟨_, ⟨t, tI, rfl⟩, congrArg pt zi⟩
    have ge : v ≤ (uc A t).im := csInf_le ⟨driver, fun y hy => hy.1.1⟩ mem
    have eq : (uc A t).im = v := le_antisymm im.2 ge
    refine P1.inj tI τvI ?_
    rw [zi, eq, ev]
  have rb : ∀ g : ℝ → ℂ, ∀ s : ℝ, 0 ≤ s → g 1 + (s : ℂ) = extPath g (1 + s) := by
    intro g s hs
    rw [IGBlueprint.Lib.N77_4.extPath_right _ (by linarith)]
    push_cast
    ring
  have sub : ∀ (g : ℝ → ℂ) (τ : ℝ), τ ∈ Ico (0 : ℝ) 1 → tail g τ '' Icc 0 1 ⊆ range (extPath g) := by
    rintro g τ hτ _ ⟨t, ht, rfl⟩
    exact ⟨_, IGBlueprint.Lib.N77_4.extPath_mid _ (tail_mem hτ ht)⟩
  have last : ∀ (g : ℝ → ℂ) (τ : ℝ), tail g τ 1 = g 1 := by
    intro g τ
    unfold tail
    congr 1
    ring
  have zu : tail (lifted A (-1)) τu 0 = (u : ℂ) * I := by simp [tail, eu]
  have zv : tail (uc A) τv 0 = (v : ℂ) * I := by simp [tail, ev]
  refine ⟨_, _, _, B, C, P0, P1, ?_, ?_, ?_, ?_⟩
  · exact leg_down hm X0 udr.le zu (sub _ _ ⟨τuI.1, τu1⟩)
      (fun s hs => ⟨1 + s, by rw [last, rb _ s hs]⟩) low
  · exact leg_up hm X0 vdr.le zv (sub _ _ ⟨τvI.1, τv1⟩)
      (fun s hs => ⟨1 + s, by rw [last, rb _ s hs]⟩) high
  · have mem := umem.2
    have st : ((A.map (atInfinity (deck (-1)))).between (pt (u * I))
        (A.map (atInfinity (deck (-1)))).finish).start = pt (u * I) := by
      unfold Curve.between
      rw [N1_1J.part_start]
      exact (N17_2Step.firstTime_spec mem).2
    rw [trace_leg _ _ _ st, leg_image _ _ _ zu, image_union, between_lift hA (-1) τuI eu,
      tail_image _ τu1]
  · have mem := vmem.2
    have st : (A.between (pt (v * I)) A.finish).start = pt (v * I) := by
      unfold Curve.between
      rw [N1_1J.part_start]
      exact (N17_2Step.firstTime_spec mem).2
    have tr : (A.between (pt (v * I)) A.finish).trace = pt '' (uc A '' Icc τv 1) := by
      have := between_lift hA 0 τvI (y := v) (by rw [lifted_zero]; exact ev)
      rwa [zero_shift, lifted_zero] at this
    rw [trace_leg _ _ _ st, leg_image _ _ _ zv, image_union, tr, tail_image _ τv1]

end

end IGBlueprint.Lib.N78_LastChamber
