import IGBlueprint.Lib.N69_1FinThr
import IGBlueprint.Lib.N11_3FinStp

/-!
# Node 69.1: the curve along a middle line from the target

`crvB`: the image of the beginning of a line in the cover, from the target. `Grm.erl`, `Grm.fnd`: the chambers before an early contact are early, and each
point of a bank before the contact which is not a contact is on such a chamber.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric Function
open scoped Real

namespace IGBlueprint.Lib.N69_1Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 (ProperLine)
open IGBlueprint.Lib.N47_2Fin (edge_times edge_free prec_iff run_mem mem0 mem1)

variable {u : ℂ} {Z : BankPair} {X : Curve} {a c : Passage} {m : ℤ} {b T T' : ℝ} {κ : Side → ℝ → ℝ} {C : Chamber} {l e : Side → ℝ} {f : SphereMap}
  {j : Lens} {ϑ : ℝ → ℂ} {R : ℝ} {x : Sph} {τ : Side → ℝ}

/-- The clock of the curve. -/
def crvF (u : ℂ) (ϑ : ℝ → ℂ) (R : ℝ) (t : ℝ) : Sph := if t ≤ 0 then pt 0 else Fi u (ϑ (R + Real.log t))

/-- **The image of the beginning of a line, from the target.** -/
def crvB (u : ℂ) (ϑ : ℝ → ℂ) (R : ℝ) : Curve := Curve.ofFun (crvF u ϑ R)

theorem crvF_pos {t : ℝ} (ht : 0 < t) : crvF u ϑ R t = Fi u (ϑ (R + Real.log t)) := ite_eq_right (not_le.2 ht)

theorem crvF_zero : crvF u ϑ R 0 = pt 0 := ite_eq_left le_rfl

theorem log_le {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : R + Real.log t ≤ R := by linarith [Real.log_nonpos ht.1 ht.2]

section Curve
variable (hu : u ∈ H) (hl : ProperLine ϑ) (hO : ∀ r ≤ R, ϑ r ∈ Om u)
include hu hl hO

theorem crvF_cont : ContinuousOn (crvF u ϑ R) (Icc 0 1) := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with h | h
  · subst h
    show Tendsto (crvF u ϑ R) (𝓝[Icc 0 1] 0) (𝓝 (crvF u ϑ R 0))
    rw [crvF_zero]
    have h1 : Tendsto (fun t : ℝ => (ϑ (R + Real.log t)).re) (𝓝[>] 0) atBot :=
      hl.lo.comp (tendsto_atBot_add_const_left _ _ Real.tendsto_log_nhdsGT_zero)
    have h2 : Tendsto (fun t : ℝ => Mm u (ϑ (R + Real.log t))) (𝓝[>] 0) (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨b, hb⟩ := mm_small hu hε
      filter_upwards [h1.eventually_lt_atBot b] with t ht
      rw [dist_zero_right]; exact (hb _ ht).2
    have h3 : Tendsto (crvF u ϑ R) (𝓝[>] 0) (𝓝 (pt 0)) :=
      ((OnePoint.continuous_coe.tendsto _).comp h2).congr' (by filter_upwards [self_mem_nhdsWithin] with t ht using (crvF_pos ht).symm)
    have h4 : Tendsto (crvF u ϑ R) (𝓝[≥] 0) (𝓝 (pt 0)) := by
      rw [← Ioi_insert, nhdsWithin_insert, tendsto_sup]
      exact ⟨by rw [tendsto_pure_left]; intro s hs; rw [crvF_zero]; exact mem_of_mem_nhds hs, h3⟩
    exact h4.mono_left (nhdsWithin_mono _ fun t ht => ht.1)
  · have h1 : ContinuousWithinAt (fun t => Fi u (ϑ (R + Real.log t))) (Icc 0 1) t := by
      have h2 : ContinuousAt (Fi u) (ϑ (R + Real.log t)) := (fi_cont hu).continuousAt (om_open.mem_nhds (hO _ (log_le ht)))
      have h3 : ContinuousAt (fun t => ϑ (R + Real.log t)) t :=
        hl.cont.continuousAt.comp (f := fun t => R + Real.log t) (continuousAt_const.add (Real.continuousAt_log h.ne'))
      exact (h2.comp (f := fun t => ϑ (R + Real.log t)) h3).continuousWithinAt
    refine h1.congr_of_eventuallyEq ?_ (crvF_pos h)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds h)] with s hs using crvF_pos hs

theorem crvB_trace : (crvB u ϑ R).trace = {pt 0} ∪ (fun r => Fi u (ϑ r)) '' Iic R := by
  unfold crvB
  rw [N5_2.trace_ofFun (crvF_cont hu hl hO)]
  ext z; constructor
  · rintro ⟨t, ht, rfl⟩
    rcases eq_or_lt_of_le ht.1 with h | h
    · left; rw [← h]; exact crvF_zero
    · right; exact ⟨_, log_le ht, (crvF_pos h).symm⟩
  · rintro (h | ⟨r, hr, rfl⟩)
    · exact ⟨0, mem0, by rw [crvF_zero]; exact h.symm⟩
    · refine ⟨Real.exp (r - R), ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (by linarith [show r ≤ R from hr])⟩, ?_⟩
      rw [crvF_pos (Real.exp_pos _), Real.log_exp]; congr 2; ring

omit hl in
theorem fi_ne {r : ℝ} (hr : r ≤ R) : Fi u (ϑ r) ≠ pt 0 := fun h => by
  have h1 : Mm u (ϑ r) = 0 := OnePoint.coe_injective h
  have h2 := (lg_mm hu (hO r hr)).1
  rw [h1] at h2; exact lt_irrefl (0:ℝ) h2

theorem crvB_simple : (crvB u ϑ R).Simple := by
  refine N11_3Fin.simple_ofFun (crvF_cont hu hl hO) fun s hs t ht h => ?_
  rcases eq_or_lt_of_le hs.1 with h1 | h1 <;> rcases eq_or_lt_of_le ht.1 with h2 | h2
  · rw [← h1, ← h2]
  · rw [← h1, crvF_zero, crvF_pos h2] at h; exact absurd h.symm (fi_ne hu hO (log_le ht))
  · rw [← h2, crvF_zero, crvF_pos h1] at h; exact absurd h (fi_ne hu hO (log_le hs))
  · rw [crvF_pos h1, crvF_pos h2] at h
    have h3 := hl.inj (fi_inj hu (hO _ (log_le hs)) (hO _ (log_le ht)) h)
    exact Real.log_injOn_pos h1 h2 (add_left_cancel h3)

theorem crvB_ends : (crvB u ϑ R).start = pt 0 ∧ (crvB u ϑ R).finish = Fi u (ϑ R) := by
  obtain ⟨h1, h2⟩ := N11_3Fin.ends_ofFun (crvF_cont hu hl hO)
  refine ⟨h1.trans crvF_zero, h2.trans ?_⟩
  rw [crvF_pos one_pos, Real.log_one, add_zero]

end Curve

/-- An early contact with its times. -/
structure Ecn (Z : BankPair) (T : ℝ) (x : Sph) (τ : Side → ℝ) : Prop where
  con : x ∈ Z.contacts
  mem : ∀ s, τ s ∈ Ioo 0 T
  run : ∀ s, (Z s).run (τ s) = x

namespace Grm
variable (G : Grm u Z X a c m b T T' κ)
include G

theorem wk : N64_5Fin.Weak Z := N64_5Fin.weak_of G.occ.1.1

theorem II {t : ℝ} (ht : t ∈ Ioo 0 T) : t ∈ Icc (0:ℝ) 1 := ⟨ht.1.le, (ht.2.le.trans G.TT).trans G.T1.le⟩

/-- **The chambers before an early contact are early.** -/
theorem erl (hx : Ecn Z T x τ) (h : Before Z C x) : ∃ l e, Erl Z C T l e ∧ ∀ s, e s ≤ τ s := by
  have W := G.wk
  have hC := h.1
  choose l hl e he hle e1 e2 e3 using fun s => edge_times (W.simple s) hC
  have h1 : ∀ s, e s ≤ τ s := fun s => by
    have h2 := W.side hC.1 hx.con (r := s) h.2
    rw [← e2 s, ← hx.run s] at h2
    exact (prec_iff (W.simple s) (he s) (G.II (hx.mem s))).1 h2
  have h3 : l .left ≠ 0 := fun h0 => by
    have h4 : e .left ∈ Ioo (0:ℝ) 1 := ⟨h0 ▸ hle .left, (h1 _).trans_lt ((hx.mem _).2.trans_le (G.TT.trans G.T1.le))⟩
    obtain ⟨_, ⟨t, ht, rfl⟩, hc⟩ := G.occ.2.2.2.2.2.2 _ h4
    exact edge_free W.simple W.order hC (s := .left) (by rw [e3]; exact ⟨t, ⟨h0 ▸ ht.1, ht.2⟩, rfl⟩) hc
  have h5 : ∀ s, 0 < l s := fun s => lt_of_le_of_ne (hl s).1 fun h0 => h3 (by
    have h6 : (Z .left).run (l .left) = (Z .left).run 0 := by
      rw [e1]; have := W.start s; rw [← e1 s, ← h0]; exact this
    exact W.simple .left (hl _) mem0 h6)
  exact ⟨l, e, ⟨hC, h5, hle, fun s => (h1 s).trans_lt (hx.mem s).2, e1, e2, e3⟩, h1⟩

/-- **The chamber at a point of a bank before an early contact.** -/
theorem fnd (hx : Ecn Z T x τ) {s : Side} {t : ℝ} (ht : t ∈ Ioo 0 (τ s)) (hn : (Z s).run t ∉ Z.contacts) :
    ∃ C, Before Z C x ∧ (Z s).run t ∈ (Z.across C s).openTrace := by
  have W := G.wk
  have hτ := G.II (hx.mem s)
  have htI : t ∈ Icc (0:ℝ) 1 := ⟨ht.1.le, ht.2.le.trans hτ.2⟩
  obtain ⟨C, hC, h1⟩ := W.edge s t htI hn
  refine ⟨C, ⟨hC, W.side hC.1 hx.con (s := s) ?_⟩, h1⟩
  obtain ⟨l, hl, e, he, hle, e1, e2, e3⟩ := edge_times (W.simple s) hC
  rw [← e2, ← hx.run s]
  refine (prec_iff (W.simple s) he hτ).2 (not_lt.1 fun h => ?_)
  have h2 := h1
  rw [e3] at h2
  obtain ⟨t', ht', e4⟩ := h2
  have h5 : t' = t := W.simple s ⟨hl.1.trans ht'.1.le, ht'.2.le.trans he.2⟩ htI e4
  exact edge_free W.simple W.order hC (s := s) (by rw [e3]; exact ⟨τ s, ⟨(h5 ▸ ht'.1).trans ht.2, h⟩, rfl⟩) (by rw [hx.run]; exact hx.con)

/-- There is a chamber before each early contact, so the sheets are next to each other. -/
theorem mz (hx : Ecn Z T x τ) : m = 0 := by
  have W := G.wk
  have h0 := hx.mem .right
  obtain ⟨t, ht, hn⟩ := W.free .right 0 mem0 _ (G.II h0) h0.1
  obtain ⟨C, hC, -⟩ := G.fnd hx ht hn
  obtain ⟨l, e, E, -⟩ := G.erl hx hC
  obtain ⟨f, hf⟩ := hC.1.2.2.2
  exact G.m0 E hf

end Grm

end IGBlueprint.Lib.N69_1Fin
