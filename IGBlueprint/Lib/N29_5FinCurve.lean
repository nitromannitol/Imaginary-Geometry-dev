import IGBlueprint.Lib.N29_5FinLens
import IGBlueprint.Lib.N4_5B
import IGBlueprint.Lib.N15_1Simple
import IGBlueprint.Lib.N1_1Join
import IGBlueprint.Lib.N1_2Restart

/-!
# Node 29.5: the packed lines as simple curves

* `Par`: a simple curve run along a given injective path on another clock;
* `packed_par` and `precedes_iff`, `between_trace`, `between_openTrace`: the packed line of a proper
  line in terms of its arc `lineArc`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology Function
open InteractingSLE.WangWu (jordanIn jordanOut)

namespace IGBlueprint.Lib.N29_5Fin

open IGBlueprint N29_1 N29_2

local notation "I" => unitInterval

/-- The simple curve `X` runs through `r` on the clock `φ`. -/
structure Par (X : Curve) (r : ℝ → Sph) (φ : ℝ → ℝ) : Prop where
  simple : X.Simple
  mem : ∀ t ∈ I, φ t ∈ I
  run : ∀ t ∈ I, X.run (φ t) = r t
  mono : StrictMonoOn φ I
  surj : ∀ u ∈ I, ∃ t ∈ I, φ t = u

namespace Par

variable {X : Curve} {r : ℝ → Sph} {φ : ℝ → ℝ} (h : Par X r φ)
include h

theorem zero : φ 0 = 0 := by
  have h0 : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
  obtain ⟨t, ht, he⟩ := h.surj 0 h0
  exact le_antisymm ((h.mono.monotoneOn h0 ht ht.1).trans he.le) (h.mem 0 h0).1

theorem one : φ 1 = 1 := by
  have h1 : (1 : ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
  obtain ⟨t, ht, he⟩ := h.surj 1 h1
  exact le_antisymm (h.mem 1 h1).2 (he.ge.trans (h.mono.monotoneOn ht h1 ht.2))

theorem image {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    X.run '' Icc (φ s) (φ t) = r '' Icc s t := by
  ext z
  constructor
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨q, hq, rfl⟩ := h.surj u ⟨(h.mem s hs).1.trans hu.1, hu.2.trans (h.mem t ht).2⟩
    exact ⟨q, ⟨(h.mono.le_iff_le hs hq).1 hu.1, (h.mono.le_iff_le hq ht).1 hu.2⟩, (h.run q hq).symm⟩
  · rintro ⟨q, hq, rfl⟩
    have hqI : q ∈ I := ⟨hs.1.trans hq.1, hq.2.trans ht.2⟩
    exact ⟨φ q, ⟨(h.mono.le_iff_le hs hqI).2 hq.1, (h.mono.le_iff_le hqI ht).2 hq.2⟩, h.run q hqI⟩

end Par

theorem par_ofRaw {p : RawCurve} (hp : Function.Injective p) :
    ∃ φ, Par (Curve.ofRaw p) (fun t => p (projIcc 0 1 zero_le_one t)) φ := by
  have hL := N4_5B.clock_pos hp
  refine ⟨fun t => N4_3Rep.Phi p (projIcc 0 1 zero_le_one t), N4_5B.simple_ofRaw hp,
    fun t _ => (N4_3Rep.Phi p _).2, fun t _ => N4_5B.run_Phi hp _, fun s hs t ht hst => ?_,
    fun u hu => ?_⟩
  · show (N4_3Rep.Phi p (projIcc 0 1 zero_le_one s) : ℝ) < N4_3Rep.Phi p (projIcc 0 1 zero_le_one t)
    rw [projIcc_of_mem _ hs, projIcc_of_mem _ ht]
    refine lt_of_le_of_ne (N4_3Rep.Phi_mono p (show (⟨s, hs⟩ : I) ≤ ⟨t, ht⟩ from hst.le)) fun he => ?_
    exact hst.ne (congrArg Subtype.val (N4_5B.Phi_inj hp (Subtype.ext he)))
  · obtain ⟨t, ht⟩ := N4_3Rep.Phi_surj p hL ⟨u, hu⟩
    refine ⟨t, t.2, ?_⟩
    show (N4_3Rep.Phi p (projIcc 0 1 zero_le_one (t : ℝ)) : ℝ) = u
    rw [projIcc_val, ht]

/-- On a simple curve the first visit time of a point of the trace is its unique time. -/
theorem firstTime_run {c : Curve} (hc : c.Simple) {u : ℝ} (hu : u ∈ I) :
    c.firstTime {c.run u} = u := by
  unfold Curve.firstTime
  have hs : {t ∈ I | c.run t ∈ ({c.run u} : Set Sph)} = {u} := by
    ext t
    constructor
    · rintro ⟨ht, he⟩; exact hc ht hu he
    · rintro rfl; exact ⟨hu, rfl⟩
  rw [hs, csInf_pair]
  exact inf_eq_right.2 hu.2

theorem openTrace_simple {c : Curve} (hc : c.Simple) :
    c.openTrace = c.trace \ {c.start, c.finish} := by
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩
    refine ⟨⟨t, Ioo_subset_Icc_self ht, rfl⟩, ?_⟩
    rintro (h | h)
    · exact ht.1.ne' (hc (Ioo_subset_Icc_self ht) ⟨le_rfl, zero_le_one⟩ h)
    · exact ht.2.ne (hc (Ioo_subset_Icc_self ht) ⟨zero_le_one, le_rfl⟩ h)
  · rintro ⟨⟨t, ht, rfl⟩, h⟩
    refine ⟨t, ⟨lt_of_le_of_ne ht.1 ?_, lt_of_le_of_ne ht.2 ?_⟩, rfl⟩
    · rintro rfl
      exact h (Or.inl rfl)
    · rintro rfl
      exact h (Or.inr rfl)

/-- The packed line runs through its arc in diamond coordinates. -/
theorem packed_par {a : Passage} (ha : ProperLine a.pos) :
    ∃ φ, Par a.packedLine (fun t => pt (lineArc a.pos t)) φ := by
  have hc : Continuous fun u : unitInterval => pt (lineArc a.pos u) :=
    OnePoint.continuous_coe.comp ((lineArc_continuousOn ha).comp_continuous continuous_subtype_val
      fun u => u.2)
  have hi : Injective (⟨_, hc⟩ : RawCurve) := fun u v h =>
    Subtype.ext (lineArc_injOn ha u.2 v.2 (OnePoint.coe_injective h))
  have e : a.packedLine = Curve.ofRaw ⟨_, hc⟩ := by
    refine N1_2.ofFun_eq_ofRaw fun u => ?_
    show pt (lineArc a.pos u) = _
    unfold lineArc
    split_ifs <;> rfl
  obtain ⟨φ, h⟩ := par_ofRaw hi
  rw [e]
  refine ⟨φ, h.simple, h.mem, fun t ht => (h.run t ht).trans ?_, h.mono, h.surj⟩
  rw [projIcc_of_mem _ ht]; rfl

theorem packed_simple {a : Passage} (ha : ProperLine a.pos) : a.packedLine.Simple := by
  obtain ⟨φ, h⟩ := packed_par ha
  exact h.simple

theorem packed_trace {a : Passage} (ha : ProperLine a.pos) :
    a.packedLine.trace = pt '' (lineArc a.pos '' Icc 0 1) := by
  obtain ⟨φ, h⟩ := packed_par ha
  have := h.image (s := 0) (t := 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  rw [h.zero, h.one] at this
  rw [image_image]; exact this

theorem precedes_iff {a : Passage} (ha : ProperLine a.pos) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    a.packedLine.precedes (pt (lineArc a.pos s)) (pt (lineArc a.pos t)) ↔ s ≤ t := by
  obtain ⟨φ, h⟩ := packed_par ha
  have e : ∀ {s : ℝ}, s ∈ Icc (0 : ℝ) 1 → a.packedLine.firstTime {pt (lineArc a.pos s)} = φ s :=
    fun {s} hs => by rw [← h.run s hs]; exact firstTime_run h.simple (h.mem s hs)
  have hm : ∀ {s : ℝ}, s ∈ Icc (0 : ℝ) 1 → pt (lineArc a.pos s) ∈ a.packedLine.trace := fun {s} hs => by
    rw [packed_trace ha]; exact ⟨_, ⟨s, hs, rfl⟩, rfl⟩
  unfold Curve.precedes
  rw [e hs, e ht, h.mono.le_iff_le hs ht]
  exact ⟨fun h => h.2.2, fun h => ⟨hm hs, hm ht, h⟩⟩

theorem between_eq {a : Passage} (ha : ProperLine a.pos) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) (hst : s < t) :
    (a.packedLine.between (pt (lineArc a.pos s)) (pt (lineArc a.pos t))).trace =
      pt '' (lineArc a.pos '' Icc s t) ∧
    (a.packedLine.between (pt (lineArc a.pos s)) (pt (lineArc a.pos t))).openTrace =
      pt '' (lineArc a.pos '' Ioo s t) := by
  obtain ⟨φ, h⟩ := packed_par ha
  have e : ∀ {s : ℝ}, s ∈ Icc (0 : ℝ) 1 → a.packedLine.firstTime {pt (lineArc a.pos s)} = φ s :=
    fun {s} hs => by rw [← h.run s hs]; exact firstTime_run h.simple (h.mem s hs)
  have e2 : a.packedLine.between (pt (lineArc a.pos s)) (pt (lineArc a.pos t)) =
      a.packedLine.part (φ s) (φ t) := by unfold Curve.between; rw [e hs, e ht]
  have hφ := h.mono hs ht hst
  have h0 := (h.mem s hs).1
  have h1 := (h.mem t ht).2
  have ht1 : (a.packedLine.part (φ s) (φ t)).trace = pt '' (lineArc a.pos '' Icc s t) := by
    rw [N15_1.trace_part _ h0 hφ.le h1, h.image hs ht, image_image]
  rw [e2]
  refine ⟨ht1, ?_⟩
  rw [openTrace_simple (N4_5B.simple_part h.simple h0 hφ h1), ht1, N1_1J.part_start,
    N1_1J.part_finish, h.run s hs, h.run t ht]
  have hI : Icc s t ⊆ Icc 0 1 := Icc_subset_Icc hs.1 ht.2
  ext p
  constructor
  · rintro ⟨⟨_, ⟨x, hx, rfl⟩, rfl⟩, hn⟩
    refine ⟨_, ⟨x, ⟨lt_of_le_of_ne hx.1 fun e => hn (Or.inl (by rw [e])),
      lt_of_le_of_ne hx.2 fun e => hn (Or.inr (by rw [e]; rfl))⟩, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    have hxI := hI (Ioo_subset_Icc_self hx)
    refine ⟨⟨_, ⟨x, Ioo_subset_Icc_self hx, rfl⟩, rfl⟩, ?_⟩
    rintro (he | he)
    · exact hx.1.ne' (lineArc_injOn ha hxI hs (OnePoint.coe_injective he))
    · exact hx.2.ne (lineArc_injOn ha hxI ht (OnePoint.coe_injective he))

/-- A point of the packed line. -/
theorem packed_point {a : Passage} (ha : ProperLine a.pos) {p : Sph} (hp : p ∈ a.packedLine.trace) :
    ∃ s ∈ Icc (0 : ℝ) 1, p = pt (lineArc a.pos s) := by
  rw [packed_trace ha] at hp
  obtain ⟨_, ⟨s, hs, rfl⟩, rfl⟩ := hp
  exact ⟨s, hs, rfl⟩

end IGBlueprint.Lib.N29_5Fin
