import IGBlueprint.Lib.N76_5InitClock
import IGBlueprint.Lib.N76_5Core
import IGBlueprint.Lib.N76_5SeamNull
import IGBlueprint.Lib.AeFactor
import IGBlueprint.Lib.N76_4Totals

/-! The diagonal sphere read against a cone sample with the same beads: both carry a seam clock,
so their initial sides at an overlap loop are conformally equivalent; and the bridge picks such
cone samples from a full set. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric Function
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N76_5Tail.Init

open IGBlueprint IGBlueprint.Lib.CurveBorel IGBlueprint.N765
open IGBlueprint.Lib.N76_4Rigid (edge sgn pt_closure_half value_pt pt_ne_pole)
open IGBlueprint.Lib.N76_4Poisson (fieldLength measurable_fieldLength)
attribute [local instance] IGBlueprint.Lib.CurveBorel.sphMetric

local instance : StandardBorelSpace (Fld quantumStrip) :=
  LQGMetric.standardBorelSpace_distOn quantumStrip

/-! ### The clock of a cone -/

theorem disk_eq {A : Curve} {U V : Set Sph} (hU : U ∈ componentsOf A.traceᶜ)
    (hV : V ∈ componentsOf A.traceᶜ) {p : Sph} (h1 : p ∈ U) (h2 : p ∈ V) : U = V := by
  obtain ⟨z, -, rfl⟩ := hU
  obtain ⟨w, -, rfl⟩ := hV
  exact (connectedComponentIn_eq h1).trans (connectedComponentIn_eq h2).symm

theorem disk_off {D : BeadSequence} {A : Curve} (M : Maps D A) (n : ℕ) {p : Sph}
    (hp : p ∈ (D n).2.openDisk) : p ∉ A.trace := by
  obtain ⟨z, -, e⟩ := M.comp n
  rw [e] at hp
  exact connectedComponentIn_subset _ _ hp

theorem pastData_of {D : BeadSequence} {A : Curve} (M : Maps D A) {E : ℕ → QuantumBead}
    {Ts : Set ℝ} (inj : InjOn (fun n => (D n).1) {n | (D n).1 ∈ Ts})
    (ord : orderedBeads D E Ts A)
    (bank : ∀ n, (D n).1 ∈ Ts → ∀ s y, (E n).bank s y = M.u n s (sgn s y))
    (disk : ∀ n, (D n).1 ∈ Ts → (E n).openDisk = (D n).2.openDisk) :
    PastData D M {n | (D n).1 ∈ Ts} := by
  refine ⟨inj, fun n hn k hk h s x y => ?_, fun n hn k hk p h1 h2 => ?_⟩
  · have := ord.2 n k hn hk h s (sgn s x) (sgn s y)
    rwa [bank n hn, bank k hk, N76_4Rigid.sgn_sgn, N76_4Rigid.sgn_sgn] at this
  · have e : (E n).openDisk = (E k).openDisk := by
      rw [disk n hn, disk k hk]
      exact disk_eq (M.comp n) (M.comp k) h1 h2
    exact ord.1.injOn hn hk e

theorem cover_of {D : BeadSequence} {A : Curve} {E : ℕ → QuantumBead} {Ts : Set ℝ}
    (ord : orderedBeads D E Ts A)
    (disk : ∀ n, (D n).1 ∈ Ts → (E n).openDisk = (D n).2.openDisk) :
    A.traceᶜ ⊆ ⋃ n ∈ {n | (D n).1 ∈ Ts}, (D n).2.openDisk := by
  intro p hp
  obtain ⟨n, hn, e⟩ := ord.1.surjOn
    (show connectedComponentIn A.traceᶜ p ∈ componentsOf A.traceᶜ from ⟨p, hp, rfl⟩)
  refine mem_iUnion₂.2 ⟨n, hn, ?_⟩
  rw [← disk n hn]
  change p ∈ (fun n => (E n).openDisk) n
  rw [e]
  exact mem_connectedComponentIn hp

theorem clocked_cone {γ : ℝ} {D : BeadSequence} {A : Curve} (C : Chain γ D A) (M : Maps D A) :
    Clocked γ D M (Ioi 0) (Ico 0 1) (clk γ D) := by
  have ord := C.seam.2.2.1
  have h0 : A.run 0 = pt 0 := C.start
  refine
    { down := fun t _ u hu => hu.1
      P := pastData_of M C.inj.injOn ord (fun n _ s y => M.bank n s y) (fun _ _ => rfl)
      cover := cover_of ord (fun _ _ => rfl)
      Idown := fun t ht u hu => ⟨hu.1, hu.2.trans_lt ht.2⟩
      Isub := Ico_subset_Icc_self
      Iopen := Ioo_subset_Ico_self
      cont := clk_cont C
      mono := clk_mono C
      zero := (C.seam.1 .left).2.2.1
      last := fun τ hτ => ?_
      pos := fun n _ => C.pos n
      side := fun n _ s => by
        rw [sideMass_Ioo C]
        exact before_ne_top C M n s
      whl := fun n _ s => (whole_lt_top C M n s).ne
      clock := fun n _ s x => by
        rw [sideMass_Ioo C]
        exact clk_at C M n s x
      quot := C.seam.2.2.2 }
  rw [run_one C]
  rcases hτ.1.lt_or_eq with h | h
  · exact run_ne_pole C ⟨h, hτ.2⟩
  · rw [← h, h0]
    exact pt_ne_pole 0

/-! ### The clock of the diagonal sphere -/

/-- The bridge beads, with the welded disks, and a fixed one of them outside the bridge. -/
def diag (D : BeadSequence) (E : ℕ → QuantumBead) (T : ℝ) (n₁ : ℕ) : BeadSequence :=
  fun n => ((D n).1, if (D n).1 ∈ Ioo 0 T then E n else E n₁)

theorem diag_in {D : BeadSequence} {E : ℕ → QuantumBead} {T : ℝ} {n₁ n : ℕ}
    (h : (D n).1 ∈ Ioo 0 T) : (diag D E T n₁ n).2 = E n := if_pos h

theorem diag_mass {γ T : ℝ} {D : BeadSequence} {E : ℕ → QuantumBead} {n₁ : ℕ}
    (hE : ∀ n, (D n).1 ∈ Ioo 0 T → (E n).field = (D n).2.field) (s : Side) {J : Set ℝ}
    (hJ : J ⊆ Ioo 0 T) : sideMass γ (diag D E T n₁) s J = sideMass γ D s J := by
  refine tsum_congr fun n => ?_
  by_cases h : (D n).1 ∈ J
  · rw [if_pos (show (diag D E T n₁ n).1 ∈ J from h), if_pos h, diag_in (hJ h),
      length_congr (hE n (hJ h))]
  · rw [if_neg (show (diag D E T n₁ n).1 ∉ J from h), if_neg h]

theorem diag_totals {γ T : ℝ} {D : BeadSequence} {E : ℕ → QuantumBead} {n₁ : ℕ}
    (hE : ∀ n, (D n).1 ∈ Ioo 0 T → (E n).field = (D n).2.field) {J : Set ℝ}
    (hJ : J ⊆ Ioo 0 T) : beadTotals γ (diag D E T n₁) J = beadTotals γ D J := by
  unfold beadTotals
  rw [diag_mass hE _ hJ, diag_mass hE _ hJ]

theorem diag_seam {γ T : ℝ} {D : BeadSequence} {E : ℕ → QuantumBead} {n₁ : ℕ}
    (hE : ∀ n, (D n).1 ∈ Ioo 0 T → (E n).field = (D n).2.field) :
    seamRelation γ (diag D E T n₁) (Ioo 0 T) = seamRelation γ D (Ioo 0 T) := by
  have e : {z : ℝ × ℝ | ∃ n, (diag D E T n₁ n).1 ∈ Ioo 0 T ∧
        (z = beadTotals γ (diag D E T n₁) (Ioo 0 (diag D E T n₁ n).1) ∨
          z = beadTotals γ (diag D E T n₁) (Ioc 0 (diag D E T n₁ n).1))} =
      {z : ℝ × ℝ | ∃ n, (D n).1 ∈ Ioo 0 T ∧
        (z = beadTotals γ D (Ioo 0 (D n).1) ∨ z = beadTotals γ D (Ioc 0 (D n).1))} := by
    ext z
    refine exists_congr fun n => and_congr_right fun hn => ?_
    have h1 : Ioo 0 (D n).1 ⊆ Ioo 0 T := Ioo_subset_Ioo_right (le_of_lt hn.2)
    have h2 : Ioc 0 (D n).1 ⊆ Ioo 0 T := fun t ht => ⟨ht.1, lt_of_le_of_lt ht.2 hn.2⟩
    change (z = beadTotals γ (diag D E T n₁) (Ioo 0 (D n).1) ∨
      z = beadTotals γ (diag D E T n₁) (Ioc 0 (D n).1)) ↔ _
    rw [diag_totals hE h1, diag_totals hE h2]
  funext x y
  unfold seamRelation
  rw [e]

theorem clocked_diag {γ T ℓ : ℝ} {D : BeadSequence} {A : Curve} {E : ℕ → QuantumBead} {n₁ : ℕ}
    (M : Maps (diag D E T n₁) A) (hA : A ∈ properCurves) (hw : weldsWith γ ℓ D T A E)
    (hmass : ∀ s, sideMass γ D s (Ioo 0 T) ≠ ⊤)
    (hinj : InjOn (fun n => (D n).1) {n | (D n).1 ∈ Ioo 0 T}) :
    Clocked γ (diag D E T n₁) M (Ioo 0 T) (Icc 0 1)
      (fun t => (bridgeShore γ D E T .left (Icc 0 t)).toReal) := by
  obtain ⟨hE, ord, hlr, -, hc, hm, hz, -, hq, -⟩ := hw
  have hEf : ∀ n, (D n).1 ∈ Ioo 0 T → (E n).field = (D n).2.field := fun n hn => (hE n hn).1
  have disk : ∀ n, (diag D E T n₁ n).1 ∈ Ioo 0 T →
      (E n).openDisk = (diag D E T n₁ n).2.openDisk := fun n hn =>
    (congrArg QuantumBead.openDisk (diag_in (D := D) (E := E) (n₁ := n₁)
      (show (D n).1 ∈ Ioo 0 T from hn))).symm
  have bank : ∀ n, (diag D E T n₁ n).1 ∈ Ioo 0 T → ∀ s y,
      (E n).bank s y = M.u n s (sgn s y) := fun n hn s y => by
    rw [← diag_in (E := E) (n₁ := n₁) hn]
    exact M.bank n s y
  have P : PastData (diag D E T n₁) M {n | (diag D E T n₁ n).1 ∈ Ioo 0 T} :=
    pastData_of M (E := E) hinj ord bank disk
  have h0 : A.run 0 = pt 0 := hA.1
  have h1 : A.run 1 = pole := hA.2.1
  have mass : ∀ s, sideMass γ (diag D E T n₁) s (Ioo 0 T) ≠ ⊤ := fun s => by
    rw [diag_mass hEf s subset_rfl]
    exact hmass s
  have side : ∀ n, (diag D E T n₁ n).1 ∈ Ioo 0 T → ∀ s,
      sideMass γ (diag D E T n₁) s (Ioo 0 (diag D E T n₁ n).1) ≠ ⊤ := fun n hn s =>
    ne_top_of_le_ne_top (mass s) (sideMass_mono s (Ioo_subset_Ioo_right (le_of_lt hn.2)))
  have whl : ∀ n, (diag D E T n₁ n).1 ∈ Ioo 0 T → ∀ s, whole γ (diag D E T n₁) n s ≠ ⊤ := by
    intro n hn s
    refine ne_top_of_le_ne_top (mass s) ?_
    unfold sideMass whole
    refine le_trans (le_of_eq ?_) (ENNReal.le_tsum n)
    exact (if_pos hn).symm
  refine
    { down := fun t ht u hu => ⟨hu.1, lt_of_le_of_lt hu.2 ht.2⟩
      P := P
      cover := cover_of (E := E) (D := diag D E T n₁) ord disk
      Idown := fun t ht u hu => ⟨hu.1, hu.2.trans ht.2⟩
      Isub := subset_rfl
      Iopen := Ioo_subset_Icc_self
      cont := hc
      mono := hm
      zero := hz
      last := fun τ hτ => ?_
      pos := fun n hn => hn.1
      side := side
      whl := whl
      clock := fun n hn s x => ?_
      quot := ?_ }
  · rw [h1]
    rcases hτ.1.lt_or_eq with h | h
    · intro e
      exact disjoint_left.1 hA.2.2 (mem_image_of_mem _ ⟨h, hτ.2⟩) (by rw [e]; exact Or.inr rfl)
    · rw [← h, h0]
      exact pt_ne_pole 0
  · have hb : bridgeShore γ D E T .left = bridgeShore γ D E T s := by
      cases s
      · rfl
      · exact hlr
    have term : ∀ k, (if (D k).1 ∈ Ioo 0 T then ((E k).length γ s).map ((E k).bank s) else 0)
          (Icc 0 (M.u n s x)) =
        (if (diag D E T n₁ k).1 ∈ Ioo 0 (diag D E T n₁ n).1
          then whole γ (diag D E T n₁) k s else 0) +
        (if k = n then upto γ (diag D E T n₁) n s x else 0) := by
      intro k
      change _ = (if (D k).1 ∈ Ioo 0 (D n).1 then whole γ (diag D E T n₁) k s else 0) + _
      by_cases hk : (D k).1 ∈ Ioo 0 T
      swap
      · rw [if_neg hk, if_neg (show (D k).1 ∉ Ioo 0 (D n).1 from
            fun h => hk ⟨h.1, h.2.trans hn.2⟩), if_neg (show k ≠ n from fun h => hk (h ▸ hn))]
        simp
      have ek : (diag D E T n₁ k).2 = E k := diag_in hk
      have mb : Measurable ((E k).bank s) := by
        rw [← ek]
        exact (bank_cont M k s).measurable
      rw [if_pos hk, Measure.map_apply mb measurableSet_Icc]
      have pre : (E k).bank s ⁻¹' Icc 0 (M.u n s x) =
          {y | M.u k s (sgn s y) ≤ M.u n s x} := by
        ext y
        rw [mem_preimage, bank k hk]
        exact ⟨fun h => h.2, fun h => ⟨(u_mem01 M k s _).1.le, h⟩⟩
      rw [pre, ← ek]
      rcases lt_trichotomy (D k).1 (D n).1 with h | h | h
      · have all : {y | M.u k s (sgn s y) ≤ M.u n s x} = univ :=
          eq_univ_of_forall fun y => (P.later k hk n hn h s _ x).le
        rw [all, if_pos (show (D k).1 ∈ Ioo 0 (D n).1 from ⟨hk.1, h⟩),
          if_neg (show k ≠ n from fun e => (e ▸ h).false), add_zero]
        rfl
      · have e : k = n := hinj hk hn h
        subst e
        have all : {y | M.u k s (sgn s y) ≤ M.u k s x} = {y | sgn s y ≤ x} := by
          ext y
          exact (M.umono k s).le_iff_le
        rw [all, if_neg (show (D k).1 ∉ Ioo 0 (D k).1 from fun h => h.2.false), if_pos rfl,
          zero_add]
        rfl
      · have none : {y | M.u k s (sgn s y) ≤ M.u n s x} = ∅ :=
          eq_empty_of_forall_notMem fun y hy => not_le.2 (P.later n hn k hk h s x _) hy
        rw [none, measure_empty,
          if_neg (show (D k).1 ∉ Ioo 0 (D n).1 from fun c => (c.2.trans h).false),
          if_neg (show k ≠ n from fun e => (e ▸ h).false), add_zero]
    have sum : bridgeShore γ D E T .left (Icc 0 (M.u n s x)) =
        sideMass γ (diag D E T n₁) s (Ioo 0 (diag D E T n₁ n).1) +
          upto γ (diag D E T n₁) n s x := by
      rw [hb, bridgeShore, Measure.sum_apply _ measurableSet_Icc, tsum_congr term,
        ENNReal.tsum_add]
      congr 1
      · exact tsum_congr fun k => by
          unfold whole
          split <;> rfl
      · exact (tsum_eq_single n fun k hk => if_neg hk).trans (if_pos rfl)
    change (bridgeShore γ D E T .left (Icc 0 (M.u n s x))).toReal = _
    rw [sum]
    exact ENNReal.toReal_add (side n hn s)
      (ne_top_of_le_ne_top (whl n hn s) (measure_mono (subset_univ _)))
  · unfold clockQuotient at hq ⊢
    rw [diag_seam hEf]
    exact hq

theorem maps_of {D : BeadSequence} {A : Curve} (h0 : A.start = pt 0)
    (hg : ∀ n, (D n).2.geometry A) : Nonempty (Maps D A) := by
  classical
  have data := fun n => beadData' h0 (hg n)
  choose F a b u h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 using data
  exact ⟨⟨F, a, b, u, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩⟩

/-! ### The beads of a bridge read in the cone -/

theorem measurable_conf (s : ℝ) : Measurable (bridgeConfiguration s) := by
  refine Measure.measurable_of_measurable_coe _ fun S hS => ?_
  have e : (fun D => bridgeConfiguration s D S) = fun D : BeadSequence => ∑' n,
      if (D n).1 ∈ Ioo 0 s then S.indicator 1 ((D n).1, (D n).2.field) else 0 := by
    funext D
    rw [bridgeConfiguration, Measure.sum_apply _ hS]
    refine tsum_congr fun n => ?_
    split
    · rw [Measure.dirac_apply' _ hS]
    · rfl
  rw [e]
  refine Measurable.ennreal_tsum fun n => Measurable.ite
    (measurableSet_Ioo.preimage (measurable_fst.comp (measurable_pi_apply n))) ?_ measurable_const
  exact (measurable_one.indicator hS).comp (IGBlueprint.Lib.N76_4.measurable_beadPoint n)

theorem conf_apply (s : ℝ) (D : BeadSequence) {S : Set (ℝ × Fld quantumStrip)}
    (hS : MeasurableSet S) : bridgeConfiguration s D S = ∑' n,
      if (D n).1 ∈ Ioo 0 s then S.indicator 1 ((D n).1, (D n).2.field) else 0 := by
  rw [bridgeConfiguration, Measure.sum_apply _ hS]
  refine tsum_congr fun n => ?_
  split
  · rw [Measure.dirac_apply' _ hS]
  · rfl

theorem conf_mem {s : ℝ} {D D' : BeadSequence}
    (h : bridgeConfiguration s D = bridgeConfiguration s D') (n : ℕ) (hn : (D n).1 ∈ Ioo 0 s) :
    ∃ m, (D' m).1 = (D n).1 ∧ (D' m).2.field = (D n).2.field := by
  set S : Set (ℝ × Fld quantumStrip) := {((D n).1, (D n).2.field)} with hSd
  have hS : MeasurableSet S := measurableSet_singleton _
  have h1 : bridgeConfiguration s D S ≠ 0 := by
    rw [conf_apply s D hS]
    refine ne_of_gt (lt_of_lt_of_le zero_lt_one (le_trans (le_of_eq ?_) (ENNReal.le_tsum n)))
    rw [if_pos hn, indicator_of_mem (by rw [hSd]; exact mem_singleton _), Pi.one_apply]
  rw [h, conf_apply s D' hS, Ne, ENNReal.tsum_eq_zero, not_forall] at h1
  obtain ⟨m, hm⟩ := h1
  split at hm
  · have := mem_of_indicator_ne_zero hm
    rw [hSd, mem_singleton_iff, Prod.mk.injEq] at this
    exact ⟨m, this⟩
  · exact absurd rfl hm

/-- The beads of length above `1/(j+1)`. -/
def longSet (γ : ℝ) (j : ℕ) : Set (ℝ × Fld quantumStrip) :=
  {q | ((j:ℝ≥0∞)+1)⁻¹ < fieldLength γ .left q.2}

theorem measurableSet_long (γ : ℝ) (j : ℕ) : MeasurableSet (longSet γ j) :=
  measurableSet_lt measurable_const ((measurable_fieldLength γ .left).comp measurable_snd)

/-- A countable code of a configuration. -/
def confCode (γ : ℝ) (μ : Measure (ℝ × Fld quantumStrip)) : ℕ × Finset ℕ → ℝ≥0∞ :=
  fun p => μ (longSet γ p.1 ∩ IGBlueprint.Lib.AeFactor.piGen (ℝ × Fld quantumStrip) p.2)

theorem measurable_confCode (γ : ℝ) : Measurable (confCode γ) :=
  measurable_pi_iff.2 fun p => Measure.measurable_coe
    ((measurableSet_long γ p.1).inter (IGBlueprint.Lib.AeFactor.measurableSet_piGen _))

theorem confCode_inj {γ : ℝ} {μ ν : Measure (ℝ × Fld quantumStrip)}
    (hμ0 : μ {q | fieldLength γ .left q.2 = 0} = 0)
    (hν0 : ν {q | fieldLength γ .left q.2 = 0} = 0) (hfin : ∀ j, μ (longSet γ j) ≠ ⊤)
    (h : confCode γ μ = confCode γ ν) : μ = ν := by
  have at_ : ∀ j t, μ (longSet γ j ∩ IGBlueprint.Lib.AeFactor.piGen _ t) =
      ν (longSet γ j ∩ IGBlueprint.Lib.AeFactor.piGen _ t) := fun j t => congrFun h (j, t)
  have hfin' : ∀ j, ν (longSet γ j) ≠ ⊤ := fun j => by
    have := at_ j ∅
    rw [IGBlueprint.Lib.AeFactor.piGen_empty, inter_univ] at this
    exact this ▸ hfin j
  have res : ∀ j, μ.restrict (longSet γ j) = ν.restrict (longSet γ j) := by
    intro j
    haveI : IsFiniteMeasure (μ.restrict (longSet γ j)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.2 (hfin j)⟩
    haveI : IsFiniteMeasure (ν.restrict (longSet γ j)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.2 (hfin' j)⟩
    refine IGBlueprint.Lib.AeFactor.ext_piGen fun t => ?_
    rw [Measure.restrict_apply (IGBlueprint.Lib.AeFactor.measurableSet_piGen _),
      Measure.restrict_apply (IGBlueprint.Lib.AeFactor.measurableSet_piGen _), inter_comm]
    exact at_ j t
  have mono : Monotone (longSet γ) := by
    intro j k hjk q hq
    refine lt_of_le_of_lt (ENNReal.inv_le_inv.2 ?_) hq
    gcongr
  have cov : (⋃ j, longSet γ j)ᶜ ⊆ {q | fieldLength γ .left q.2 = 0} := by
    intro q hq
    by_contra h0
    obtain ⟨j, hj⟩ := ENNReal.exists_inv_nat_lt (show fieldLength γ .left q.2 ≠ 0 from h0)
    exact hq (mem_iUnion.2 ⟨j, lt_of_le_of_lt (ENNReal.inv_le_inv.2 le_self_add) hj⟩)
  have full : ∀ (κ : Measure (ℝ × Fld quantumStrip)),
      κ {q | fieldLength γ .left q.2 = 0} = 0 → ∀ S, MeasurableSet S →
      κ S = ⨆ j, κ.restrict (longSet γ j) S := by
    intro κ h0 S hS
    have e : κ (S ∩ ⋃ j, longSet γ j) = κ S :=
      measure_inter_conull (measure_mono_null cov h0)
    rw [← e, inter_iUnion,
      Monotone.measure_iUnion (show Monotone fun j => S ∩ longSet γ j from
        fun _ _ h => inter_subset_inter_right _ (mono h))]
    exact iSup_congr fun j => (Measure.restrict_apply hS).symm
  refine Measure.ext fun S hS => ?_
  rw [full μ hμ0 S hS, full ν hν0 S hS]
  exact iSup_congr fun j => by rw [res j]

theorem conf_zero {γ : ℝ} (s : ℝ) (D : BeadSequence)
    (h : ∀ n, fieldLength γ .left (D n).2.field ≠ 0) :
    bridgeConfiguration s D {q | fieldLength γ .left q.2 = 0} = 0 := by
  have hZ : MeasurableSet {q : ℝ × Fld quantumStrip | fieldLength γ .left q.2 = 0} :=
    ((measurable_fieldLength γ .left).comp measurable_snd) (measurableSet_singleton 0)
  rw [conf_apply s D hZ, ENNReal.tsum_eq_zero]
  intro n
  rw [indicator_of_notMem (show ((D n).1, (D n).2.field) ∉
    {q : ℝ × Fld quantumStrip | fieldLength γ .left q.2 = 0} from h n)]
  exact ite_self _

theorem conf_fin {γ : ℝ} (s : ℝ) (D : BeadSequence) (j : ℕ) :
    bridgeConfiguration s D (longSet γ j) ≤ ((j:ℝ≥0∞)+1) * sideMass γ D .left (Ioo 0 s) := by
  rw [conf_apply s D (measurableSet_long γ j), sideMass, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun n => ?_
  by_cases hn : (D n).1 ∈ Ioo 0 s
  swap
  · rw [if_neg hn]
    exact zero_le
  rw [if_pos hn, if_pos hn]
  by_cases hq : ((D n).1, (D n).2.field) ∈ longSet γ j
  swap
  · rw [indicator_of_notMem hq]
    exact zero_le
  rw [indicator_of_mem hq, Pi.one_apply]
  have h0 : ((j:ℝ≥0∞)+1) ≠ 0 := by simp
  have ht : ((j:ℝ≥0∞)+1) ≠ ⊤ := by simp
  calc (1:ℝ≥0∞) = ((j:ℝ≥0∞)+1) * ((j:ℝ≥0∞)+1)⁻¹ := (ENNReal.mul_inv_cancel h0 ht).symm
    _ ≤ ((j:ℝ≥0∞)+1) * (D n).2.length γ .left univ := mul_le_mul_right hq.le _

/-- **The bridge picks cone samples with its beads from any full set.** -/
theorem samples {γ W T ℓ : ℝ} (hd : DiskReadings γ W)
    {J : Measure (Curve × C(ℝ, ℝ) × PlaneField)}
    {D : (Curve × C(ℝ, ℝ) × PlaneField) → BeadSequence} (hD : AEMeasurable D J)
    (hwedge : quantumWedge γ W (J.map D))
    (hG : ∀ᵐ x ∂J, Good γ (D x) x.1 x.2.2) {q : ℝ → ℝ × ℝ → ℝ} {R : Measure BeadSequence}
    (hR : bridgeBeads γ T ℓ (J.map D) q R) {s : ℝ} (hs : s ∈ Ioo 0 T) :
    ∀ᵐ D' ∂ R, ∃ x, Good γ (D x) x.1 x.2.2 ∧
      bridgeConfiguration s (D x) = bridgeConfiguration s D' := by
  have hJ : IsFiniteMeasure J := by
    refine ⟨?_⟩
    haveI : IsProbabilityMeasure (J.map D) := hwedge.1
    have e : (J.map D) univ = J univ := by
      rw [Measure.map_apply_of_aemeasurable hD MeasurableSet.univ, preimage_univ]
    rw [← e]
    exact measure_lt_top _ _
  have hc := measurable_conf s
  have hcode := measurable_confCode γ
  set Φ : (Curve × C(ℝ, ℝ) × PlaneField) → (ℕ × Finset ℕ → ℝ≥0∞) :=
    fun x => confCode γ (bridgeConfiguration s (hD.mk D x)) with hΦd
  have hΦ : Measurable Φ := hcode.comp (hc.comp hD.measurable_mk)
  set bad := toMeasurable J {x | ¬(Good γ (D x) x.1 x.2.2 ∧ D x = hD.mk D x)} with hbadd
  have hbad : J bad = 0 := by
    rw [hbadd, measure_toMeasurable]
    exact ae_iff.1 (hG.and hD.ae_eq_mk)
  have key : ∀ᵐ y ∂J.map Φ, ∃ x, x ∈ badᶜ ∧ Φ x = y :=
    IGBlueprint.Lib.AeFactor.ae_map_of_image (p := fun y => ∃ x, x ∈ badᶜ ∧ Φ x = y) hΦ
      (measurableSet_toMeasurable _ _).compl (by rw [compl_compl]; exact hbad)
      fun x hx => ⟨x, hx, rfl⟩
  have e1 : (J.map D).map (confCode γ ∘ bridgeConfiguration s) = J.map Φ := by
    rw [AEMeasurable.map_map_of_aemeasurable (hcode.comp hc).aemeasurable hD]
    refine Measure.map_congr (hD.ae_eq_mk.mono fun x hx => ?_)
    simp only [Function.comp_apply, hΦd, hx]
  have ac : R.map (bridgeConfiguration s) ≪ (J.map D).map (bridgeConfiguration s) := by
    rw [hR.2.2 s hs]
    exact (withDensity_absolutelyContinuous _ _).map hc
  have ac' : R.map (confCode γ ∘ bridgeConfiguration s) ≪ J.map Φ := by
    rw [← e1, ← Measure.map_map hcode hc, ← Measure.map_map hcode hc]
    exact ac.map hcode
  have h1 : ∀ᵐ D' ∂ R, ∃ x, x ∈ badᶜ ∧ Φ x = confCode γ (bridgeConfiguration s D') :=
    ae_of_ae_map (hcode.comp hc).aemeasurable (ac'.ae_le key)
  have hZ : MeasurableSet {q : ℝ × Fld quantumStrip | fieldLength γ .left q.2 = 0} :=
    ((measurable_fieldLength γ .left).comp measurable_snd) (measurableSet_singleton 0)
  have h2 : ∀ᵐ D' ∂ R,
      bridgeConfiguration s D' {q | fieldLength γ .left q.2 = 0} = 0 := by
    have r : ∀ᵐ d ∂J.map D,
        bridgeConfiguration s d {q | fieldLength γ .left q.2 = 0} = 0 :=
      (readings_of_wedge hd hwedge).mono fun d h =>
        conf_zero s d fun n => ((h n).2.2.2.2 .left).2.2.2.1.ne'
    have r' : ∀ᵐ μ ∂(J.map D).map (bridgeConfiguration s),
        μ {q | fieldLength γ .left q.2 = 0} = 0 :=
      (ae_map_iff hc.aemeasurable
        ((Measure.measurable_coe hZ) (measurableSet_singleton 0))).2 r
    exact ae_of_ae_map hc.aemeasurable (ac.ae_le r')
  filter_upwards [h1, h2, hR.2.1] with D' h1' h0 hm
  obtain ⟨x, hx, e⟩ := h1'
  have hgx : Good γ (D x) x.1 x.2.2 ∧ D x = hD.mk D x := by
    by_contra c
    exact hx (subset_toMeasurable _ _ c)
  refine ⟨x, hgx.1, (confCode_inj (γ := γ) h0 (conf_zero s _ fun n =>
    ((hgx.1.read n).2.2.2.2 .left).2.2.2.1.ne') (fun j => ?_) ?_).symm⟩
  · refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp) ?_) (conf_fin s D' j)
    exact ne_top_of_le_ne_top (by rw [hm.1 .left]; exact ENNReal.ofReal_ne_top)
      (sideMass_mono .left (Ioo_subset_Ioo_right (le_of_lt hs.2)))
  · rw [← e, hΦd]
    simp only [hgx.2]

/-! ### The chart of a cone sample on the initial side -/

theorem exp_half {z : ℂ} (hz : z ∈ closure stripArea) : pt (Complex.exp z) ∈ closure half := by
  refine pt_closure_half ?_
  have h : z.im ∈ Icc 0 π := closure_minimal (s := stripArea) (t := {z : ℂ | z.im ∈ Icc 0 π})
    (fun w hw => ⟨le_of_lt hw.1, le_of_lt hw.2⟩) (isClosed_Icc.preimage Complex.continuous_im) hz
  rw [Complex.exp_im]
  exact mul_nonneg (Real.exp_pos _).le (Real.sin_nonneg_of_mem_Icc h)

/-- A point of the past of the loop is on the seam before the meeting time or in an early bead. -/
theorem past_cases {D : BeadSequence} {A : Curve} {M : Maps D A} {K : Set ℕ} {n₀ : ℕ}
    {xs : Side → ℝ} (P : PastData D M K) (hn₀ : n₀ ∈ K) (h : Meets M n₀ xs) {p : Sph}
    (hp : p ∈ pastBody D M K n₀ xs) (hl : p ∉ loopSet M n₀ xs) :
    (∃ τ ∈ Icc 0 (tmeet M n₀ xs), A.run τ = p) ∨
      (p ∉ A.trace ∧ ∃ n ∈ K, (D n).1 ≤ (D n₀).1 ∧ p ∈ (D n).2.openDisk) := by
  rcases pastBody_mem M P hn₀ h hp with c | c | ⟨n, hn, hle, -, c⟩ | ⟨q, hq, rfl⟩
  · exact absurd c hl
  · exact Or.inl c
  · rw [M.image] at c
    exact Or.inr ⟨disk_off M n c, n, hn, hle, c⟩
  · have c : N76_4Rigid.disc (M.F n₀) (stretchS xs q) ∈ (D n₀).2.openDisk := by
      rw [← M.image]
      exact mem_image_of_mem _ (stretchS_half' hq)
    exact Or.inr ⟨disk_off M n₀ c, n₀, hn₀, le_rfl, c⟩

/-- A cone sample `(D, B, h)`, read at the overlap loop of the bead `m` of the bridge. -/
structure SideChart (γ T : ℝ) (D' : BeadSequence) (E : ℕ → QuantumBead) (A : Curve)
    (D : BeadSequence) (B : Curve) (m : ℕ) (yL yR : ℝ) (f : SphereMap) (n : ℕ) : Prop where
  time : (D n).1 = (D' m).1
  unif : IsUniformization f (connectedComponentIn (overlapLoop (E m) yL yR)ᶜ (pt 0))
    (connectedComponentIn (overlapLoop (D n).2 yL yR)ᶜ (pt 0))
  zero : f (pt 0) = pt 0
  beads : ∀ i, (D' i).1 ∈ Ioo 0 T → (D' i).1 ≤ (D' m).1 →
    ∃ i', (D i').1 = (D' i).1 ∧ (D i').2.field = (D' i).2.field
  strip : ∀ k i, (D' k).1 = (D i).1 → (D' k).1 ≤ (D' m).1 → ∀ z ∈ closure stripArea,
    (E k).strip (pt z) ∈ closure (connectedComponentIn (overlapLoop (E m) yL yR)ᶜ (pt 0)) →
    f ((E k).strip (pt z)) = (D i).2.strip (pt z)
  trace : ∀ p ∈ connectedComponentIn (overlapLoop (E m) yL yR)ᶜ (pt 0), p ∈ A.trace →
    f p ∈ B.trace
  cover : ∀ p ∈ connectedComponentIn (overlapLoop (E m) yL yR)ᶜ (pt 0), p ∉ A.trace →
    ∃ k, (D' k).1 ∈ Ioo 0 T ∧ (D' k).1 ≤ (D' m).1 ∧ p ∈ (E k).openDisk
  pole : pole ∉ connectedComponentIn (overlapLoop (D n).2 yL yR)ᶜ (pt 0)

theorem side_chart {γ T : ℝ} {D' : BeadSequence} {A : Curve} {E : ℕ → QuantumBead} {n₁ : ℕ}
    {c : ℝ → ℝ} (M : Maps (diag D' E T n₁) A)
    (H : Clocked γ (diag D' E T n₁) M (Ioo 0 T) (Icc 0 1) c) (hA0 : A.start = pt 0)
    (hE : ∀ n, (D' n).1 ∈ Ioo 0 T → (E n).field = (D' n).2.field)
    {D : BeadSequence} {B : Curve} {h : PlaneField} (G : Good γ D B h)
    {s : ℝ} (hs : s ∈ Ioo 0 T) (hconf : bridgeConfiguration s D = bridgeConfiguration s D')
    {m : ℕ} (hm0 : (D' m).1 ∈ Ioo 0 s) {x₀ yL yR : ℝ} (hO : OverlapAt γ D' m x₀ yL yR) :
    ∃ (n : ℕ) (f : SphereMap), SideChart γ T D' E A D B m yL yR f n := by
  have hσ0 : ∀ k, ∃ i, (D' k).1 ∈ Ioo 0 s →
      (D i).1 = (D' k).1 ∧ (D i).2.field = (D' k).2.field := fun k => by
    by_cases hk : (D' k).1 ∈ Ioo 0 s
    · obtain ⟨i, h1⟩ := conf_mem hconf.symm k hk
      exact ⟨i, fun _ => h1⟩
    · exact ⟨0, fun h => absurd h hk⟩
  have hσi0 : ∀ i, ∃ k, (D i).1 ∈ Ioo 0 s →
      (D' k).1 = (D i).1 ∧ (D' k).2.field = (D i).2.field := fun i => by
    by_cases hi : (D i).1 ∈ Ioo 0 s
    · obtain ⟨k, h1⟩ := conf_mem hconf i hi
      exact ⟨k, fun _ => h1⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose σ hσ using hσ0
  choose σi hσi using hσi0
  have ms : (D' m).1 < s := hm0.2
  have hmT : (diag D' E T n₁ m).1 ∈ Ioo 0 T := ⟨hm0.1, ms.trans hs.2⟩
  have hO' : OverlapAt γ (diag D' E T n₁) m x₀ yL yR := by
    have e1 : (diag D' E T n₁ m).2.field = (D' m).2.field := by
      rw [diag_in (show (D' m).1 ∈ Ioo 0 T from hmT)]
      exact hE m hmT
    unfold OverlapAt
    change x₀ = (beadTotals γ (diag D' E T n₁) (Ioo 0 (D' m).1)).1 + _ ∧
      x₀ = (beadTotals γ (diag D' E T n₁) (Ioo 0 (D' m).1)).2 + _
    rw [diag_totals hE (show Ioo 0 (D' m).1 ⊆ Ioo 0 T from
      Ioo_subset_Ioo_right (le_of_lt hmT.2)), length_congr e1, length_congr e1]
    exact hO
  obtain ⟨M'⟩ := maps_exist G.chain
  have H' := clocked_cone G.chain M'
  obtain ⟨g, gi, hM⟩ := matched_of (M' := M') H H' hmT
    (show (diag D' E T n₁ m).1 ∈ Ioi 0 from hm0.1) σ σi
    (fun n hn hle => by
      have : (D' n).1 ∈ Ioo 0 s := ⟨hn.1, lt_of_le_of_lt hle ms⟩
      obtain ⟨h1, h2⟩ := hσ n this
      refine ⟨h1, h2.trans ?_⟩
      rw [diag_in (show (D' n).1 ∈ Ioo 0 T from hn)]
      exact (hE n hn).symm)
    (fun n hn hle => by
      have : (D n).1 ∈ Ioo 0 s := ⟨hn, lt_of_le_of_lt hle ms⟩
      obtain ⟨h1, h2⟩ := hσi n this
      have hk : (D' (σi n)).1 ∈ Ioo 0 T := by
        rw [h1]
        exact ⟨hn, this.2.trans hs.2⟩
      refine ⟨h1, ?_⟩
      rw [diag_in hk, hE _ hk, h2]) hO'
  set xs : Side → ℝ := fun s => if s = .right then yR else -yL with hxs
  obtain ⟨f, hf, h0, hdisc, htau⟩ := initial_chart hM G.shadow.locRem
  have a0 : A.run 0 = pt 0 := hA0
  have b0 : B.run 0 = pt 0 := G.chain.start
  have l1 : overlapLoop (E m) yL yR = loopSet M m xs := by
    rw [← diag_in (E := E) (n₁ := n₁) (show (D' m).1 ∈ Ioo 0 T from hmT)]
    exact overlapLoop_eq M m yL yR
  have l2 : overlapLoop (D (σ m)).2 yL yR = loopSet M' (σ m) xs := overlapLoop_eq M' (σ m) yL yR
  have U1 := side_component M hM.P hM.mem hM.meet hM.split hM.start hM.cover
  rw [← l1, a0] at U1
  have tm := tmeet_mem (n₀ := m) (xs := xs) M
  have tm' := tmeet_mem (n₀ := σ m) (xs := xs) M'
  have part : ∀ p ∈ connectedComponentIn (overlapLoop (E m) yL yR)ᶜ (pt 0),
      p ∈ pastBody (diag D' E T n₁) M {n | (diag D' E T n₁ n).1 ∈ Ioo 0 T} m xs ∧
        p ∉ loopSet M m xs := by
    intro p hp
    rw [U1] at hp
    exact ⟨hp.1, l1 ▸ hp.2⟩
  refine ⟨σ m, f, ⟨(hσ m hm0).1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [l1, l2]
    rwa [a0, b0] at hf
  · rwa [a0, b0] at h0
  · exact fun i hi hle => by
      obtain ⟨i', h1⟩ := conf_mem hconf.symm i ⟨hi.1, lt_of_le_of_lt hle ms⟩
      exact ⟨i', h1⟩
  · intro k i hki hle z hz hcl
    have hk0 : 0 < (D' k).1 := by
      rw [hki]
      exact G.chain.pos i
    have hkT : (D' k).1 ∈ Ioo 0 T := ⟨hk0, lt_of_le_of_lt hle hmT.2⟩
    have ek : (diag D' E T n₁ k).2 = E k := diag_in hkT
    have s1 : (E k).strip (pt z) = N76_4Rigid.disc (M.F k) (pt (Complex.exp z)) := by
      rw [← ek]
      exact M.strip k z hz
    have σk : σ k = i := G.chain.inj
      (show (D (σ k)).1 = (D i).1 from
        ((hσ k ⟨hk0, lt_of_le_of_lt hle ms⟩).1).trans hki)
    rw [M'.strip i z hz, s1, ← σk]
    refine hdisc k ⟨hkT, hle⟩ _ (exp_half hz) ?_
    rw [← l1, a0, ← s1]
    exact hcl
  · intro p hp ht
    obtain ⟨hb, hl⟩ := part p hp
    rcases past_cases hM.P hM.mem hM.meet hb hl with ⟨τ, hτ, rfl⟩ | ⟨off, -⟩
    · rw [htau τ hτ]
      have := hM.time.maps hτ
      exact ⟨g τ, ⟨this.1, this.2.trans tm'.2.le⟩, rfl⟩
    · exact absurd ht off
  · intro p hp ht
    obtain ⟨hb, hl⟩ := part p hp
    rcases past_cases hM.P hM.mem hM.meet hb hl with ⟨τ, hτ, rfl⟩ | ⟨-, k, hk, hle, hd⟩
    · exact absurd ⟨τ, ⟨hτ.1, hτ.2.trans tm.2.le⟩, rfl⟩ ht
    · have ek : (diag D' E T n₁ k).2 = E k := diag_in hk
      rw [ek] at hd
      exact ⟨k, hk, hle, hd⟩
  · intro hp
    have U2 := side_component M' hM.P' hM.mem' hM.meet' hM.split' hM.start' hM.cover'
    rw [← l2, b0] at U2
    rw [U2] at hp
    rcases past_cases hM.P' hM.mem' hM.meet' hp.1 (l2 ▸ hp.2) with ⟨τ, hτ, e⟩ | ⟨off, -⟩
    · rcases hτ.1.lt_or_eq with h | h
      · exact run_ne_pole G.chain ⟨h, lt_of_le_of_lt hτ.2 tm'.2⟩ e
      · rw [← h, b0] at e
        exact pt_ne_pole 0 e
    · exact off ⟨1, ⟨zero_le_one, le_rfl⟩, run_one G.chain⟩

end IGBlueprint.Lib.N76_5Tail.Init
