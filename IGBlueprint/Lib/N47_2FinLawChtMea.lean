import IGBlueprint.Lib.N47_2FinLawCht
import IGBlueprint.Lib.N47_2FinWalUmt

/-!
# Node 47.2, step `MeaStep`: the conditions on the chart of a code are Borel

`chtStep : ChtStep`. A walk is read through its measurable representative `Curve.rep`, so that each condition is a closed set, the
projection of a closed set along a σ-compact space, or a limit of countably many Borel functions. The condition `arg` at all points of the
half-plane follows from the other conditions and `arg` at a dense sequence (`Cht.lim_all`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N47_2FinLaw.Cht

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_8Plane (Hs ext0 meas_ex ext0_eq)

attribute [local instance] cp_compact ch_loc dm_loc ic_loc dp_loc CurveBorel.sph_secondCountable

/-! ### Points -/

/-- The inclusions of the half-plane, of the line, of the plane in the sphere. -/
def hc (z : Hs) : Ch := ⟨z, subset_closure z.2⟩
def rc (x : ℝ) : Ch := ⟨x, real_cl x⟩
def pc (z : Ch) : Cp := ⟨pt z, pt_cl z.2⟩
def poc : Cp := ⟨pole, N17_2Chart.pole_mem⟩
def swp (q : Dm) : Dm := ⟨(q.1.2, q.1.1), q.2.symm⟩

theorem hc_cont : Continuous hc := by unfold hc; fun_prop
theorem rc_cont : Continuous rc := by unfold rc; fun_prop
theorem pt_cont : Continuous pt := OnePoint.continuous_coe
theorem pc_cont : Continuous pc := (pt_cont.comp continuous_subtype_val).subtype_mk _
theorem swp_cont : Continuous swp := by unfold swp; fun_prop
theorem cis_cont : Continuous cis := by unfold cis; fun_prop

/-- The conditions on the walks and the code. -/
abbrev Q := (Curve × Curve) × Cod

theorem mL : Measurable fun q : Q => q.1.1.rep := CurveRepMeasurable.measurable_rep.comp measurable_fst.fst
theorem mR : Measurable fun q : Q => q.1.2.rep := CurveRepMeasurable.measurable_rep.comp measurable_fst.snd
theorem mS : Measurable fun q : Q => q.2.1.1 := measurable_snd.fst.fst
theorem mF : Measurable fun q : Q => q.2.1.2 := measurable_snd.fst.snd
theorem mT : Measurable fun q : Q => q.2.2.1.1 := measurable_snd.snd.fst.fst
theorem mA : Measurable fun q : Q => q.2.2.1.2 := measurable_snd.snd.fst.snd

/-! ### The map -/

theorem m_hol : Measurable fun F : C(Ch, ℂ) => DifferentiableOn ℂ (ext0 fun z : Hs => F (hc z)) H :=
  measurableSet_setOfPred.1 (N29_8Plane.isClosed_diff.preimage
    (ContinuousMap.continuous_precomp (⟨hc, hc_cont⟩ : C(Hs, Ch)))).measurableSet

theorem m_val : Measurable fun x : C(Cp, Sph) × C(Ch, ℂ) => ∀ z : Ch, x.1 (pc z) = pt (x.2 z) := by
  have h : IsClosed {x : C(Cp, Sph) × C(Ch, ℂ) | ∀ z : Ch, x.1 (pc z) = pt (x.2 z)} := by
    rw [ofPred_forall]
    exact isClosed_iInter fun z => isClosed_eq (by fun_prop) (pt_cont.comp (by fun_prop))
  exact measurableSet_setOfPred.1 h.measurableSet

theorem dp_sig : SigmaCompactSpace Dp := by
  have h1 : SecondCountableTopology (Cp × Cp) := inferInstance
  have h2 : SecondCountableTopology Dp := TopologicalSpace.Subtype.secondCountableTopology {q : Cp × Cp | q.1 ≠ q.2}
  infer_instance

theorem m_inj : Measurable fun s : C(Cp, Sph) => ∀ p q : Cp, s p = s q → p = q := by
  have := dp_sig
  have h : IsClosed {x : C(Cp, Sph) × Dp | x.1 x.2.1.1 = x.1 x.2.1.2} := isClosed_eq (by fun_prop) (by fun_prop)
  convert (meas_ex h).not using 2 with s
  constructor
  · rintro h1 ⟨⟨⟨p, q⟩, hpq⟩, h2⟩; exact hpq (h1 p q h2)
  · intro h1 p q h2; by_contra h3; exact h1 ⟨⟨(p, q), h3⟩, h2⟩

theorem m_up : Measurable fun F : C(Ch, ℂ) => ∀ z : Hs, F (hc z) ∈ H := by
  have hh := hc_cont
  have h : IsClosed {x : C(Ch, ℂ) × Hs | (x.1 (hc x.2)).im ≤ 0} := isClosed_le (Complex.continuous_im.comp (by fun_prop)) (by fun_prop)
  convert (meas_ex h).not using 2 with F
  constructor
  · rintro h1 ⟨z, h2⟩; exact absurd (show 0 < (F (hc z)).im from h1 z) (not_lt.2 h2)
  · intro h1 z; by_contra h2; exact h1 ⟨z, show (F (hc z)).im ≤ 0 from not_lt.1 h2⟩

/-- The map takes the value `a` in the half-plane. -/
theorem m_hit (a : ℂ) : Measurable fun F : C(Ch, ℂ) => ∃ z : Hs, F (hc z) = a := by
  have hh := hc_cont
  exact meas_ex (S := {x : C(Ch, ℂ) × Hs | x.1 (hc x.2) = a}) (isClosed_eq (by fun_prop) (by fun_prop))

/-! ### The map and a walk -/

theorem m_off : Measurable fun x : RawCurve × C(Ch, ℂ) => ∃ z : Hs, ∃ u : unitInterval, x.1 u = pt (x.2 (hc z)) := by
  have hh := hc_cont
  have h : IsClosed {x : (RawCurve × C(Ch, ℂ)) × (Hs × unitInterval) | x.1.1 x.2.2 = pt (x.1.2 (hc x.2.1))} :=
    isClosed_eq (by fun_prop) (pt_cont.comp (by fun_prop))
  convert meas_ex h using 2 with x
  exact ⟨fun ⟨z, u, h⟩ => ⟨(z, u), h⟩, fun ⟨⟨z, u⟩, h⟩ => ⟨z, u, h⟩⟩

theorem m_wal (S : Set ℝ) : Measurable fun x : RawCurve × C(Ch, ℂ) => ∀ t ∈ S, ∃ u : unitInterval, x.1 u = pt (x.2 (rc t)) := by
  have h : IsClosed {x : RawCurve × C(Ch, ℂ) | ∀ t ∈ S, ∃ u : unitInterval, x.1 u = pt (x.2 (rc t))} := by
    simp only [ofPred_forall]
    refine isClosed_iInter fun t => isClosed_iInter fun _ => ?_
    exact cl_ex (S := {x : (RawCurve × C(Ch, ℂ)) × unitInterval | x.1.1 x.2 = pt (x.1.2 (rc t))})
      (isClosed_eq (by fun_prop) (pt_cont.comp (by fun_prop)))
  exact measurableSet_setOfPred.1 h.measurableSet

theorem m_far (p : Cp) : Measurable fun x : RawCurve × C(Cp, Sph) => ∃ u : unitInterval, x.1 u = x.2 p :=
  meas_ex (S := {x : (RawCurve × C(Cp, Sph)) × unitInterval | x.1.1 x.2 = x.1.2 p}) (isClosed_eq (by fun_prop) (by fun_prop))

/-! ### The secants -/

theorem m_pair : Measurable fun x : C(Ch, ℂ) × C(Dm, ℝ) => ∀ d : Dm,
    ArgOf (x.2 d) ((x.1 d.1.2 - x.1 d.1.1) / ((d.1.2 : ℂ) - d.1.1)) ∧ x.2 d = x.2 (swp d) := by
  have hs := swp_cont
  have hcis := cis_cont
  have h1 : IsClosed {x : (C(Ch, ℂ) × C(Dm, ℝ)) × Dm | (x.1.1 x.2.1.2 - x.1.1 x.2.1.1) = 0} := isClosed_eq (by fun_prop) (by fun_prop)
  have h2 : IsClosed {x : C(Ch, ℂ) × C(Dm, ℝ) | ∀ d : Dm, (x.1 d.1.2 - x.1 d.1.1) / ((d.1.2 : ℂ) - d.1.1) =
      (‖(x.1 d.1.2 - x.1 d.1.1) / ((d.1.2 : ℂ) - d.1.1)‖ : ℂ) * cis (x.2 d)} := by
    rw [ofPred_forall]
    refine isClosed_iInter fun d => ?_
    have h3 : Continuous fun x : C(Ch, ℂ) × C(Dm, ℝ) => (x.1 d.1.2 - x.1 d.1.1) / ((d.1.2 : ℂ) - d.1.1) :=
      Continuous.div_const (by fun_prop) _
    exact isClosed_eq h3 ((Complex.continuous_ofReal.comp h3.norm).mul (hcis.comp (by fun_prop)))
  have h3 : IsClosed {x : C(Ch, ℂ) × C(Dm, ℝ) | ∀ d : Dm, x.2 d = x.2 (swp d)} := by
    rw [ofPred_forall]
    exact isClosed_iInter fun d => isClosed_eq (by fun_prop) (by fun_prop)
  convert (meas_ex h1).not.and ((measurableSet_setOfPred.1 h2.measurableSet).and (measurableSet_setOfPred.1 h3.measurableSet)) using 2 with x
  constructor
  · intro h
    refine ⟨fun ⟨d, hd⟩ => (h d).1.1 ?_, fun d => (h d).1.2, fun d => (h d).2⟩
    rw [show x.1 d.1.2 - x.1 d.1.1 = 0 from hd, zero_div]
  · rintro ⟨h4, h5, h6⟩ d
    refine ⟨⟨div_ne_zero (fun e => h4 ⟨d, e⟩) (sub_ne_zero.2 fun e => d.2 (Subtype.ext e.symm)), h5 d⟩, h6 d⟩

/-- The pairs `z`, `z + 1/(m+1)`. -/
def stp (z : Hs) (m : ℕ) : Dm := ⟨(hc z, hc ⟨_, step_mem z.2 m⟩), fun e => step_ne z m (congrArg Subtype.val e)⟩

theorem m_arg : Measurable fun x : C(Dm, ℝ) × C(Hs, ℝ) => ∀ i : ℕ,
    Tendsto (fun m : ℕ => x.1 (stp (denseSeq Hs i) m)) atTop (𝓝 (x.2 (denseSeq Hs i))) :=
  .forall fun i => measurableSet_setOfPred.1 (measurableSet_tendsto_fun
    (fun m => (by fun_prop : Continuous fun x : C(Dm, ℝ) × C(Hs, ℝ) => x.1 (stp (denseSeq Hs i) m)).measurable)
    (by fun_prop : Continuous fun x : C(Dm, ℝ) × C(Hs, ℝ) => x.2 (denseSeq Hs i)).measurable)

/-! ### The relation -/

theorem on_iff (c : Curve) (q : Sph) : q ∈ c.trace ↔ ∃ u, c.rep u = q := by rw [N19_2.trace_eq_range]; rfl

/-- The conditions in the form in which they are read. -/
structure Rd (L R : Curve) (n : ℕ) (c : Cod) : Prop where
  hol : DifferentiableOn ℂ (ext0 fun z : Hs => c.1.2 (hc z)) H
  val : ∀ z : Ch, c.1.1 (pc z) = pt (c.1.2 z)
  inj : ∀ p q : Cp, c.1.1 p = c.1.1 q → p = q
  up : ∀ z : Hs, c.1.2 (hc z) ∈ H
  offL : ¬ ∃ z : Hs, ∃ u : unitInterval, L.rep u = pt (c.1.2 (hc z))
  offR : ¬ ∃ z : Hs, ∃ u : unitInterval, R.rep u = pt (c.1.2 (hc z))
  base : ∃ z : Hs, c.1.2 (hc z) = planeList n
  first : ∀ i < n, ¬ ∃ z : Hs, c.1.2 (hc z) = planeList i
  rgt : ∀ x ∈ Ici (0 : ℝ), ∃ u : unitInterval, R.rep u = pt (c.1.2 (rc x))
  lft : ∀ x ∈ Iic (0 : ℝ), ∃ u : unitInterval, L.rep u = pt (c.1.2 (rc x))
  farL : ∃ u : unitInterval, L.rep u = c.1.1 poc
  farR : ∃ u : unitInterval, R.rep u = c.1.1 poc
  ordL : L.precedes (c.1.1 (pc (rc 0))) (c.1.1 poc)
  ordR : R.precedes (c.1.1 (pc (rc 0))) (c.1.1 poc)
  pair : ∀ d : Dm, ArgOf (c.2.1.1 d) ((c.1.2 d.1.2 - c.1.2 d.1.1) / ((d.1.2 : ℂ) - d.1.1)) ∧ c.2.1.1 d = c.2.1.1 (swp d)
  arg : ∀ i : ℕ, Tendsto (fun m : ℕ => c.2.1.1 (stp (denseSeq Hs i) m)) atTop (𝓝 (c.2.1.2 (denseSeq Hs i)))

theorem f_hc (c : Cod) (z : Hs) : c.f z = c.1.2 (hc z) := c.f_mk _
theorem f_rc (c : Cod) (x : ℝ) : c.f x = c.1.2 (rc x) := c.f_mk _
theorem sp_poc (c : Cod) : c.sp pole = c.1.1 poc := c.sp_mk _
theorem sp_zero (c : Cod) : c.sp (pt 0) = c.1.1 (pc (rc 0)) := by
  rw [c.sp_mk (pt_cl (by simpa using real_cl 0))]
  exact congrArg c.1.1 (Subtype.ext (by simp [pc, rc]))
theorem tn_mk (c : Cod) (d : Dm) : c.tn d.1.1 d.1.2 = c.2.1.1 d := by
  rw [Cod.tn, dite_eq_left ⟨⟨d.1.1.2, d.1.2.2⟩, fun e => d.2 (Subtype.ext e)⟩]
theorem ar_mk (c : Cod) (z : Hs) : c.ar z = c.2.1.2 z := ext0_eq _ z.2

theorem rd_iff {L R : Curve} {n : ℕ} {c : Cod} : ChtRel L R n c ↔ Rd L R n c := by
  have hh : (DifferentiableOn ℂ c.f H ↔ DifferentiableOn ℂ (ext0 fun z : Hs => c.1.2 (hc z)) H) :=
    differentiableOn_congr fun z hz => (f_hc c ⟨z, hz⟩).trans (ext0_eq (fun z : Hs => c.1.2 (hc z)) hz).symm
  constructor
  · intro h
    refine ⟨hh.1 h.hol, fun z => ?_, fun p q e => ?_, fun z => f_hc c z ▸ h.up z z.2, ?_, ?_, ?_, ?_, fun x hx => ?_, fun x hx => ?_,
      ?_, ?_, ?_, ?_, fun d => ?_, fun i => ?_⟩
    · have := h.val z z.2
      rwa [c.sp_mk (pt_cl z.2), c.f_mk z.2] at this
    · refine Subtype.ext (h.inj p.2 q.2 ?_)
      rw [c.sp_mk p.2, c.sp_mk q.2]; exact e
    · rintro ⟨z, hz⟩
      exact (h.off z z.2).1 (by rw [f_hc]; exact (on_iff _ _).2 hz)
    · rintro ⟨z, hz⟩
      exact (h.off z z.2).2 (by rw [f_hc]; exact (on_iff _ _).2 hz)
    · obtain ⟨z, hz, e⟩ := h.base
      exact ⟨⟨z, hz⟩, (f_hc c ⟨z, hz⟩).symm.trans e⟩
    · rintro i hi ⟨z, e⟩
      exact h.first i hi z z.2 ((f_hc c z).trans e)
    · exact (on_iff _ _).1 (f_rc c x ▸ h.rgt x hx)
    · exact (on_iff _ _).1 (f_rc c x ▸ h.lft x hx)
    · exact (on_iff _ _).1 (sp_poc c ▸ h.far.1)
    · exact (on_iff _ _).1 (sp_poc c ▸ h.far.2)
    · rw [← sp_zero, ← sp_poc]; exact h.ord.1
    · rw [← sp_zero, ← sp_poc]; exact h.ord.2
    · have h1 := h.pair d.1.1 d.1.1.2 d.1.2 d.1.2.2 fun e => d.2 (Subtype.ext e)
      rw [tn_mk, c.f_mk d.1.1.2, c.f_mk d.1.2.2] at h1
      exact ⟨h1.1, h1.2.trans (tn_mk c (swp d))⟩
    · have h1 := h.arg (denseSeq Hs i) (denseSeq Hs i).2
      rw [ar_mk] at h1
      exact h1.congr fun m => tn_mk c (stp (denseSeq Hs i) m)
  · intro h
    have hval : ∀ z ∈ closure H, c.sp (pt z) = pt (c.f z) := fun z hz => by
      rw [c.sp_mk (pt_cl hz), c.f_mk hz]; exact h.val ⟨z, hz⟩
    have hinj : InjOn c.sp (closure half) := fun p hp q hq e => by
      rw [c.sp_mk hp, c.sp_mk hq] at e
      exact congrArg Subtype.val (h.inj _ _ e)
    have hpair : ∀ z ∈ closure H, ∀ w ∈ closure H, z ≠ w → ArgOf (c.tn z w) ((c.f w - c.f z) / (w - z)) ∧ c.tn z w = c.tn w z := by
      intro z hz w hw hzw
      have h1 := h.pair ⟨(⟨z, hz⟩, ⟨w, hw⟩), fun e => hzw (congrArg Subtype.val e)⟩
      rw [← tn_mk, ← tn_mk, ← c.f_mk hz, ← c.f_mk hw] at h1
      exact h1
    have hfi : InjOn c.f H := fun z hz w hw e => by
      have h1 := hinj (pt_cl (subset_closure hz)) (pt_cl (subset_closure hw))
        ((hval z (subset_closure hz)).trans ((congrArg pt e).trans (hval w (subset_closure hw)).symm))
      exact OnePoint.coe_injective h1
    refine ⟨hh.2 h.hol, hval, hinj, fun z hz => ?_, fun z hz => ⟨fun h1 => ?_, fun h1 => ?_⟩, ?_, fun i hi z hz e => ?_, fun x hx => ?_,
      fun x hx => ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, hpair, ?_⟩
    · have := h.up ⟨z, hz⟩; rwa [← f_hc] at this
    · exact h.offL ⟨⟨z, hz⟩, (on_iff _ _).1 (f_hc c ⟨z, hz⟩ ▸ h1)⟩
    · exact h.offR ⟨⟨z, hz⟩, (on_iff _ _).1 (f_hc c ⟨z, hz⟩ ▸ h1)⟩
    · obtain ⟨z, e⟩ := h.base
      exact ⟨z, z.2, (f_hc c z).trans e⟩
    · exact h.first i hi ⟨⟨z, hz⟩, (f_hc c ⟨z, hz⟩).symm.trans e⟩
    · rw [f_rc]; exact (on_iff _ _).2 (h.rgt x hx)
    · rw [f_rc]; exact (on_iff _ _).2 (h.lft x hx)
    · rw [sp_poc]; exact (on_iff _ _).2 h.farL
    · rw [sp_poc]; exact (on_iff _ _).2 h.farR
    · rw [sp_zero, sp_poc]; exact h.ordL
    · rw [sp_zero, sp_poc]; exact h.ordR
    · refine lim_all c (hh.2 h.hol) hfi ⟨c.tn_cont.mono fun q hq => ⟨subset_closure hq.1, subset_closure hq.2.1, hq.2.2⟩,
        fun z hz w hw => hpair z (subset_closure hz) w (subset_closure hw)⟩ fun i => ?_
      rw [ar_mk]
      exact (h.arg i).congr fun m => (tn_mk c (stp (denseSeq Hs i) m)).symm

theorem m_rd (n : ℕ) : Measurable fun q : Q => Rd q.1.1 q.1.2 n q.2 := by
  have e : ∀ p : Cp, Measurable fun q : Q => q.2.1.1 p := fun p =>
    (by fun_prop : Continuous fun s : C(Cp, Sph) => s p).measurable.comp mS
  have hL := mL.prodMk mF
  have hR := mR.prodMk mF
  convert (m_hol.comp mF).and ((m_val.comp (mS.prodMk mF)).and ((m_inj.comp mS).and ((m_up.comp mF).and ((m_off.comp hL).not.and
    ((m_off.comp hR).not.and (((m_hit (planeList n)).comp mF).and ((Measurable.forall fun i => (measurable_const (a := i < n)).imp
      ((m_hit (planeList i)).comp mF).not).and (((m_wal (Ici 0)).comp hR).and (((m_wal (Iic 0)).comp hL).and
      (((m_far poc).comp (mL.prodMk mS)).and (((m_far poc).comp (mR.prodMk mS)).and
      ((N47_2Fin.Wal.meas_prec measurable_fst.fst (e (pc (rc 0))) (e poc)).and
      ((N47_2Fin.Wal.meas_prec measurable_fst.snd (e (pc (rc 0))) (e poc)).and
      ((m_pair.comp (mF.prodMk mT)).and (m_arg.comp (mT.prodMk mA)))))))))))))))) using 2 with q
  exact ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8, h.9, h.10, h.11, h.12, h.13, h.14, h.15, h.16⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩ =>
      ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩⟩

end Cht

/-- **The conditions on the chart of a code form a Borel set.** -/
theorem chtStep : ChtStep := fun n => by
  have h := measurableSet_setOfPred.2 (Cht.m_rd n)
  convert h using 1
  ext q
  exact Cht.rd_iff

end IGBlueprint.Lib.N47_2FinLaw
