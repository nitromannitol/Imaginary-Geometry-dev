import IGBlueprint.Lib.N40_4FinRsr

/-!
# Node 40.4: the tail of a crossing in the chart of its past

`Cut I Z W τ a t`: the stage `a` has drawn the path `runPath I Z` up to the ray time `τ` when its time is `t`. `Cut.exists_tail`:
then the rest of the path, read in the chart of `a` at `t`, is a path `Z'` of the same kind on `I ∩ Ioi τ`, and its
hydrodynamic charts and derivative arguments are those of the whole path, up to the chart of `a`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_4Fin IGBlueprint.Lib.N29_8Fin
open IGBlueprint.Lib.StrongMarkov (GoodSt)
open InteractingSLE.Sec7 (shiftNN)
open QuantumZipper (logDerivFwd)

variable {I : Set ℝ} {Z : ℝ → ℂ} {W : ℝ≥0 → ℝ} {τ s s' : ℝ} {a : Stage} {t T T' : ℝ≥0}

/-- The clock of the capacity. -/
def cc (I : Set ℝ) (Z : ℝ → ℂ) (s : ℝ) : ℝ≥0 := (runPath I Z).cap (ck I Z s).toNNReal

structure Cut (I : Set ℝ) (Z : ℝ → ℂ) (W : ℝ≥0 → ℝ) (τ : ℝ) (a : Stage) (t : ℝ≥0) : Prop where
  run : Run I Z
  drv : (runPath I Z).driven W
  mem : τ ∈ I
  good : a ∈ GoodSt
  pos : 0 < t
  inj : InjOn a.η (Icc 0 t)
  past : a.η '' Icc 0 t = (runPath I Z).η '' Icc 0 (ck I Z τ).toNNReal
  tip : a.η t = Z τ

section
variable (R : Run I Z)
include R

theorem ckn_pos (hs : s ∈ I) : 0 < (ck I Z s).toNNReal := Real.toNNReal_pos.2 (ck_pos R hs)

theorem ckn_lt (hs : s ∈ I) (hs' : s' ∈ I) (h : s < s') : (ck I Z s).toNNReal < (ck I Z s').toNNReal :=
  (Real.toNNReal_lt_toNNReal_iff (ck_pos R hs')).2 (ck_mono R hs hs' h)

theorem ckn_le (hs : s ∈ I) (hs' : s' ∈ I) (h : s ≤ s') : (ck I Z s).toNNReal ≤ (ck I Z s').toNNReal :=
  Real.toNNReal_le_toNNReal ((ck_mono R).monotoneOn hs hs' h)

theorem cc_lt (hs : s ∈ I) (hs' : s' ∈ I) (h : s < s') : cc I Z s < cc I Z s' :=
  cap_strict (run_valid R) (run_inj R) (ckn_lt R hs hs' h)

theorem cc_cont : ContinuousOn (cc I Z) I :=
  (cap_cont (run_valid R)).comp_continuousOn (continuous_real_toNNReal.comp_continuousOn (ck_cont R))

theorem cc_surj {r : ℝ≥0} (h0 : 0 < r) (hs : s ∈ I) (hr : r ≤ cc I Z s) : ∃ s' ∈ I, s' ≤ s ∧ cc I Z s' = r := by
  obtain ⟨q, hq, he⟩ := exists_time (run_valid R) (T := (ck I Z s).toNNReal) (u := r) ⟨r.2, by exact_mod_cast hr⟩
  have he' : r = (runPath I Z).cap q := by exact_mod_cast he
  have hq0 : 0 < q := by
    rw [pos_iff_ne_zero]; rintro rfl
    rw [cap_zero (run_valid R)] at he'; exact h0.ne' he'
  refine ⟨kp I Z q, kp_mem R hq0, (kp_le R hq0 hs).2 ?_, ?_⟩
  · have := NNReal.coe_le_coe.2 hq
    rwa [Real.coe_toNNReal _ (ck_pos R hs).le] at this
  · show (runPath I Z).cap (ck I Z (kp I Z q)).toNNReal = r
    rw [ck_kp R hq0, Real.toNNReal_coe, he']

end

section
variable (h : Cut I Z W τ a t)
include h

/-- The stages of the path have the past of `a`. -/
theorem Cut.base (hT : (ck I Z τ).toNNReal ≤ T) {c : Stage} (hc : Rdr (runPath I Z) W T c) :
    t = cc I Z τ ∧ EqOn a.toDrive.realDriver c.toDrive.realDriver (Icc 0 t) ∧ EqOn (a.zipChart t) (c.zipChart t) (closure half) := by
  have hv := run_valid h.run
  have hi := run_inj h.run
  have h0 : 0 < cc I Z τ := by
    have := cap_strict hv hi (ckn_pos h.run h.mem)
    rwa [cap_zero hv] at this
  have e1 := hc.track hv hi hT
  have hinj : InjOn c.η (Icc 0 (cc I Z τ)) := by
    intro r hr r' hr' e
    obtain ⟨q, hq, h1⟩ := exists_time hv (T := (ck I Z τ).toNNReal) (u := r) ⟨r.2, by exact_mod_cast hr.2⟩
    obtain ⟨q', hq', h1'⟩ := exists_time hv (T := (ck I Z τ).toNNReal) (u := r') ⟨r'.2, by exact_mod_cast hr'.2⟩
    obtain rfl : r = (runPath I Z).cap q := by exact_mod_cast h1
    obtain rfl : r' = (runPath I Z).cap q' := by exact_mod_cast h1'
    rw [hc.η q (hq.trans hT), hc.η q' (hq'.trans hT)] at e
    rw [hi e]
  have h2 := same_past h.good hc.good h.pos h0 h.inj hinj (by rw [h.past]; exact e1.symm)
    (by rw [h.tip]; exact ((hc.η _ hT).trans (run_ck h.run h.mem)).symm)
  exact ⟨h2.1, h2.2.1, by rw [← h2.1] at h2; exact h2.2.2⟩

/-- A piece of the restarted path. -/
structure Pc (I : Set ℝ) (Z : ℝ → ℂ) (W : ℝ≥0 → ℝ) (t T : ℝ≥0) (c e : Stage) : Prop where
  rd : Rdr (runPath I Z) W T c
  ge : e ∈ GoodSt
  W : e.W = shiftNN c.W t
  η : ∀ v : ℝ≥0, pt (c.η (t + v)) = c.zipChart t (pt (e.η v))

theorem Cut.pc (T : ℝ≥0) : ∃ c e, Pc I Z W t T c e := by
  obtain ⟨c, hc⟩ := exists_rdr (run_valid h.run) (run_inj h.run) h.drv T
  obtain ⟨e, h1, h2, h3⟩ := N8_2Fin.exists_rest hc.good h.pos
  exact ⟨c, e, hc, h1, h2, h3⟩

theorem Cut.eq : t = cc I Z τ := by
  obtain ⟨c, e, hp⟩ := h.pc (ck I Z τ).toNNReal
  exact (h.base le_rfl hp.rd).1

/-- The pieces are consistent. -/
theorem Cut.cons {c e c' e' : Stage} (h1 : Pc I Z W t T c e) (h2 : Pc I Z W t T' c' e') (hτT : (ck I Z τ).toNNReal ≤ T) (hT : T ≤ T') :
    ∀ v, t + v ≤ (runPath I Z).cap T → e.η v = e'.η v := by
  have hv := run_valid h.run
  have key : ∀ r ≤ (runPath I Z).cap T, c.W r = c'.W r := fun r hr => by
    obtain ⟨q, hq, he⟩ := exists_time hv (T := T) (u := r) ⟨r.2, by exact_mod_cast hr⟩
    obtain rfl : r = (runPath I Z).cap q := by exact_mod_cast he
    rw [h1.rd.W q hq, h2.rd.W q (hq.trans hT)]
  intro v hvT
  refine trace_of_driver (t := v) h1.ge h2.ge (fun r hr => ?_) v le_rfl
  rw [h1.W, h2.W]
  unfold shiftNN
  rw [key _ ((add_le_add_right hr.le t).trans hvT), key _ (le_self_add.trans hvT)]

theorem Cut.zip {c e : Stage} (h1 : Pc I Z W t T c e) (hs : s ∈ I) (hτ : τ < s) (hsT : (ck I Z s).toNNReal ≤ T) :
    a.zipChart t (pt (e.η (cc I Z s - t))) = pt (Z s) := by
  have hle : t ≤ cc I Z s := h.eq ▸ (cc_lt h.run h.mem hs hτ).le
  have h2 := (h.base ((ckn_le h.run h.mem hs hτ.le).trans hsT) h1.rd).2.2
  rw [h2 (StrongMarkov.pt_mem_closure_half' (h1.ge.1.2.1 _ (by rw [h1.ge.2.1]; exact le_top))), ← h1.η, add_tsub_cancel_of_le hle]
  congr 1
  exact (h1.rd.η _ hsT).trans (run_ck h.run hs)

/-- The chart of `a` is the hydrodynamic chart of the path at `τ`. -/
theorem Cut.zip_fi (x : ℝ) : a.zipChart t (pt x) = pt (Fi (runPath I Z) (ck I Z τ).toNNReal (x + W (ck I Z τ).toNNReal)) := by
  have hv := run_valid h.run
  have hi := run_inj h.run
  obtain ⟨c, e, hp⟩ := h.pc (ck I Z τ).toNNReal
  have hb := h.base le_rfl hp.rd
  set T := (ck I Z τ).toNNReal
  have hne : (𝓝[H] (x : ℂ)).NeBot := N29_7Fin.nhds_H_neBot (by simp)
  have hcl : ∀ y ∈ H, pt y ∈ closure half := fun y hy => StrongMarkov.pt_mem_closure_half' (le_of_lt hy)
  have hzc := (N8_2Fin.zip_facts h.good h.pos).1
  have hxc : pt (x : ℂ) ∈ closure half := StrongMarkov.pt_mem_closure_half' (by simp)
  have l1 : Tendsto (fun y : ℂ => a.zipChart t (pt y)) (𝓝[H] (x : ℂ)) (𝓝 (a.zipChart t (pt x))) := by
    refine (hzc _ hxc).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨(OnePoint.continuous_coe.tendsto _).mono_left nhdsWithin_le_nhds, ?_⟩)
    filter_upwards [self_mem_nhdsWithin] with y hy using hcl y hy
  have l2 : Tendsto (fun y : ℂ => pt (Fi (runPath I Z) T (y + W T))) (𝓝[H] (x : ℂ)) (𝓝 (pt (Fi (runPath I Z) T (x + W T)))) := by
    refine (OnePoint.continuous_coe.tendsto _).comp ?_
    have h3 := Fi_lim hv T (x + W T)
    rw [Complex.ofReal_add] at h3
    refine h3.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · exact (Continuous.tendsto (by fun_prop : Continuous fun y : ℂ => y + (W T : ℂ)) _).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with y hy using mem_shift hy _
  refine tendsto_nhds_unique l1 (l2.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hz := (Classical.epsilon_spec (N6_3.ext_unzip h.good.2.2.1.1 h.good.2.2.2 h.good.1 h.good.2.1 h.pos)).2 y hy
  have hte : (runPath I Z).cap T = t := hb.1.symm
  rw [hp.rd.fi hv hi le_rfl hy, hte, ← unzip_congr hb.2.1 h.good hp.rd.good y]
  exact hz.symm

end

end IGBlueprint.Lib.N40_4Fin
