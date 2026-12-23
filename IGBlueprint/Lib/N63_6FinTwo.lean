import IGBlueprint.Lib.N63_6FinSlt
import IGBlueprint.Lib.N4_6LandingDensity
import IGBlueprint.Lib.DefectA06Cut

/-!
# Node 63.6: two chords to the far corner, before a landing beyond it

`Two`: two samples which agree in a window. `Two.piece`: up to any time at which the first path has not left the window and has not
passed the far point, the second path runs through the same points of the charts.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N63_6Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N27_4Fin (trace_eta)
open IGBlueprint.Lib.StrongMarkov (cl cl_mem segment_eq_part)
open QuantumZipper (Hbar)

/-- The property of the set of `MarkStep`. -/
def Follows (k : ℝ) (V : Set (Word × (Curve × HField))) : Prop :=
  ∀ p ∈ V, ∀ q ∈ V, ∀ L θ L' θ' : ℂ → ℂ, Sym L θ → Sym L' θ' →
      coordField (hCap 1) L (fun u => (θ u).im) (chi k) p.2.2 = coordField (hCap 1) L' (fun u => (θ' u).im) (chi k) q.2.2 →
      (∀ u ∈ Ioo (-1 : ℝ) 1, (L u).re ∉ p.1.marks → (L' u).re ∉ q.1.marks →
        p.1.heights k (L u).re = q.1.heights k (L' u).re) →
      ∀ r ∈ Ioo (0 : ℝ) 1, Follow L L' p.2.1 q.2.1 r

/-- The heights of the two words agree in the window. -/
def SameHgt (k r s : ℝ) (φ φ' : ℂ → ℂ) (w w' : Word) : Prop :=
  ∀ u ∈ Ioo (-1 : ℝ) 1, (φ u).re ≠ -r → (φ' u).re ≠ -s →
    r*(φ u).re/((φ u).re+r) ∉ w.marks → s*(φ' u).re/((φ' u).re+s) ∉ w'.marks →
      w.heights k (r*(φ u).re/((φ u).re+r)) = w'.heights k (s*(φ' u).re/((φ' u).re+s))

/-- **Two samples which agree in a window.** -/
structure Two (k r s : ℝ) (φ θ φ' θ' : ℂ → ℂ) (w w' : Word) (a a' : Stage) (f f' : HField)
    (V : Set (Word × (Curve × HField))) : Prop where
  rpos : 0 < r
  spos : 0 < s
  S : Sym φ θ
  S' : Sym φ' θ'
  reg : Reg w a
  reg' : Reg w' a'
  life : a.life = ⊤
  life' : a'.life = ⊤
  cor : ∃ c ∈ Ioo (-1 : ℝ) 0, φ c = (-r : ℝ) ∧ φ' c = (-s : ℝ)
  fld : coordField (hCap 1) φ (fun u => (θ u).im) (chi k) f = coordField (hCap 1) φ' (fun u => (θ' u).im) (chi k) f'
  hgt : SameHgt k r s φ φ' w w'
  fol : Follows k V
  mem : (w, (a.path, targetField k (-r) f)) ∈ V
  mem' : (w', (a'.path, targetField k (-s) f')) ∈ V

variable {k r s : ℝ} {φ θ φ' θ' : ℂ → ℂ} {w w' : Word} {a a' : Stage} {f f' : HField} {V : Set (Word × (Curve × HField))}

theorem Two.symm (T : Two k r s φ θ φ' θ' w w' a a' f f' V) : Two k s r φ' θ' φ θ w' w a' a f' f V where
  rpos := T.spos
  spos := T.rpos
  S := T.S'
  S' := T.S
  reg := T.reg'
  reg' := T.reg
  life := T.life'
  life' := T.life
  cor := by obtain ⟨c, h, h1, h2⟩ := T.cor; exact ⟨c, h, h2, h1⟩
  fld := T.fld.symm
  hgt := fun u hu h1 h2 h3 h4 => (T.hgt u hu h2 h1 h4 h3).symm
  fol := T.fol
  mem := T.mem'
  mem' := T.mem

/-- The images of two parts of the paths are the same points of the charts. -/
structure Same (r s : ℝ) (φ φ' : ℂ → ℂ) (a a' : Stage) (t t' : ℝ≥0) : Prop where
  fwd : ∀ u ≤ t, ∃ v ∈ ball (0:ℂ) 1, 0 ≤ v.im ∧ tm r (a.η u) = φ v ∧ ∃ u' ≤ t', tm s (a'.η u') = φ' v
  bwd : ∀ u' ≤ t', ∃ v ∈ ball (0:ℂ) 1, 0 ≤ v.im ∧ tm s (a'.η u') = φ' v ∧ ∃ u ≤ t, tm r (a.η u) = φ v

theorem seg_trace (h : Reg w a) (t : ℝ≥0) {z : ℂ} : pt z ∈ (a.segment t).trace ↔ ∃ u ≤ t, a.η u = z := by
  rcases (zero_le : (0:ℝ≥0) ≤ t).eq_or_lt with h0 | h0
  · rw [← h0]
    rw [StrongMarkov.segment_zero h.gen]
    show pt z ∈ (Curve.const (pt 0)).trace ↔ _
    rw [DefectA06.trace_const, mem_singleton_iff]
    constructor
    · intro h2
      exact ⟨0, le_rfl, by rw [h.gen.1.1]; exact (OnePoint.coe_injective h2).symm⟩
    · rintro ⟨u, hu, rfl⟩
      have h3 : u = 0 := le_antisymm hu bot_le
      rw [h3, h.gen.1.1]
  · rw [trace_eta h h0]
    exact ⟨fun ⟨u, hu, h1⟩ => ⟨u, hu.2, h1⟩, fun ⟨u, hu, h1⟩ => ⟨u, ⟨bot_le, hu⟩, h1⟩⟩

theorem eta_bar (h : Reg w a) (t : ℝ≥0) : a.η t ∈ Hbar := N4_6PathTip.eta_mem_Hbar h.gen t

theorem im_of {Q : ℂ → ℂ} (h : N5_2Fin.Sym 1 Q) {z : ℂ} (hz : z ∈ ball (0:ℂ) 1) (h0 : 0 ≤ (Q z).im) : 0 ≤ z.im := by
  by_contra hn
  have h1 : star z ∈ ball (0:ℂ) 1 := by
    rw [mem_ball_zero_iff] at hz ⊢; rwa [norm_star]
  have h2 := h.up _ h1 (by simpa using not_le.1 hn)
  rw [h.conj_eq hz] at h2
  have h3 : (star (Q z)).im = -(Q z).im := conj_im _
  rw [h3] at h2; linarith

theorem im_zero_of {Q : ℂ → ℂ} (h : N5_2Fin.Sym 1 Q) {z : ℂ} (hz : z ∈ ball (0:ℂ) 1) (h0 : (Q z).im = 0) : z.im = 0 := by
  refine le_antisymm (not_lt.1 fun h1 => ?_) (im_of h hz h0.symm.le)
  exact (h.up z hz h1).ne' h0

theorem tm_im_zero (hr : 0 < r) {z : ℂ} (hz : z ≠ r) (h : (tm r z).im = 0) : z.im = 0 := by
  rw [tm_im, div_eq_zero_iff] at h
  rcases h with h | h
  · rcases mul_eq_zero.1 h with h1 | h1
    · exact absurd h1 (by positivity)
    · exact h1
  · exact absurd (normSq_eq_zero.1 h) (sub_ne_zero.2 hz.symm)

/-- A point of the window before the far point lies in the smaller window. -/
theorem slit_point {c : ℝ} {m : ℂ → ℂ} (S : Sym φ θ) (hr : 0 < r) (hc : c ∈ Ioo (-1:ℝ) 0) (hφ : φ c = (-r:ℝ)) (hm : IsSlit c m)
    {z : ℂ} (h1 : z.im = 0 → z.re < r) (h2 : tm r z ∈ φ '' ball 0 1) : ∃ u ∈ ball (0:ℂ) 1, sl r φ m u = z := by
  have hne : z ≠ r := fun h => by have := h1 (by rw [h]; simp); rw [h, ofReal_re] at this; exact lt_irrefl _ this
  obtain ⟨v, hv, h3⟩ := h2
  suffices hs : v.im = 0 → c < v.re by
    obtain ⟨u, hu, rfl⟩ := (hm.2 v).2 ⟨hv, fun h4 => ⟨hs h4, (abs_lt.1 ((abs_re_le_norm v).trans_lt (mem_ball_zero_iff.1 hv))).2⟩⟩
    exact ⟨u, hu, by unfold sl; rw [h3, ti_tm hr hne]⟩
  · intro h4
    by_contra h5
    have h5 := not_lt.1 h5
    have ev : v = ((v.re:ℝ):ℂ) := Complex.ext rfl (by simp [h4])
    have hv1 : v.re ∈ Ioo (-1:ℝ) 1 := abs_lt.1 ((abs_re_le_norm v).trans_lt (mem_ball_zero_iff.1 hv))
    have hc1 : c ∈ Ioo (-1:ℝ) 1 := ⟨hc.1, hc.2.trans one_pos⟩
    have h6 := S.mono.monotoneOn hv1 hc1 h5
    simp only [hφ, ofReal_re, ← ev] at h6
    have h7 : (tm r z).im = 0 := by rw [← h3, ev, S.real hv1]; simp
    have h8 := tm_im_zero hr hne h7
    have h9 := h1 h8
    have ez : z = ((z.re:ℝ):ℂ) := Complex.ext rfl (by simp [h8])
    rw [h3, ez, tm_real, ofReal_re, div_le_iff₀ (by linarith)] at h6
    nlinarith

/-- Real points of the smaller window lie before the far point. -/
theorem slit_real {c : ℝ} {m : ℂ → ℂ} (S : Sym φ θ) (hr : 0 < r) (hc : c ∈ Ioo (-1:ℝ) 0) (hφ : φ c = (-r:ℝ)) (hm : IsSlit c m)
    {u : ℂ} (hu : u ∈ ball (0:ℂ) 1) (h : (sl r φ m u).im = 0) : (sl r φ m u).re < r := by
  have h1 := im_zero_of (slit_sym S hr hc hφ hm) hu h
  have ev : m u = (((m u).re:ℝ):ℂ) := Complex.ext rfl (by
    rw [show u = ((u.re:ℝ):ℂ) from Complex.ext rfl (by simp [h1])]
    rw [hm.1.real _ (abs_lt.2 (abs_lt.1 ((abs_re_le_norm u).trans_lt (mem_ball_zero_iff.1 hu))))]; simp)
  have h2 := ((hm.2 _).1 ⟨u, hu, rfl⟩)
  have h3 := h2.2 (by rw [ev]; simp)
  have h4 := S.mono ⟨hc.1, hc.2.trans one_pos⟩ ⟨by linarith [hc.1, h3.1], h3.2⟩ h3.1
  simp only [hφ, ofReal_re] at h4
  have e : sl r φ m u = ((r*(φ (m u)).re/(r+(φ (m u)).re) : ℝ):ℂ) := by
    have h5 := S.real ⟨by linarith [hc.1, h3.1], h3.2⟩
    rw [← ev] at h5
    unfold sl
    rw [← ti_real, ← h5]
  rw [← ev] at h4
  rw [e, ofReal_re, div_lt_iff₀ (by linarith)]
  nlinarith

/-- **The second path runs through the same points.** -/
theorem Two.piece (T : Two k r s φ θ φ' θ' w w' a a' f f' V) {t : ℝ≥0}
    (h1 : ∀ u ≤ t, (a.η u).im = 0 → (a.η u).re < r) (h2 : ∀ u ≤ t, tm r (a.η u) ∈ φ '' ball 0 1) :
    ∃ t', Same r s φ φ' a a' t t' ∧ ∀ u' ≤ t', (a'.η u').im = 0 → (a'.η u').re < s := by
  obtain ⟨c, hc, hφ, hφ'⟩ := T.cor
  obtain ⟨m, hm⟩ := exists_slit hc
  have Q := slit_sym T.S T.rpos hc hφ hm
  have Q' := slit_sym T.S' T.spos hc hφ' hm
  obtain ⟨Θ, hΘ⟩ := to_sym Q
  obtain ⟨Θ', hΘ'⟩ := to_sym Q'
  have hF := slit_field T.S T.S' T.rpos T.spos hc hφ hφ' hm hΘ hΘ' T.fld
  have hpt : ∀ p ∈ (a.segment t).trace, ∃ u ∈ ball (0:ℂ) 1, p = pt (sl r φ m u) := by
    intro p hp
    have hg : pole ∉ (a.segment t).trace := by
      rcases (zero_le : (0:ℝ≥0) ≤ t).eq_or_lt with h0 | h0
      · rw [← h0, StrongMarkov.segment_zero T.reg.gen]
        show pole ∉ (Curve.const (pt 0)).trace
        rw [DefectA06.trace_const]; exact fun h => OnePoint.infty_ne_coe _ h
      · exact (T.reg.geo h0 (by rw [T.life]; exact le_top)).fin
    induction p using OnePoint.rec with
    | infty => exact absurd hp hg
    | coe z =>
      obtain ⟨u, hu, rfl⟩ := (seg_trace T.reg t).1 hp
      obtain ⟨y, hy, h3⟩ := slit_point T.S T.rpos hc hφ hm (h1 u hu) (h2 u hu)
      exact ⟨y, hy, by rw [h3]; rfl⟩
  obtain ⟨l, hl⟩ := N7_4Fin.exists_rad Q (N37_3.isCompact_trace _) hpt
  obtain ⟨ρ, hρ, hlρ⟩ : ∃ ρ ∈ Ioo (0:ℝ) 1, N5_2Fin.rad 1 l ≤ ρ :=
    ⟨_, ⟨N5_2Fin.rad_pos le_rfl l, N5_2Fin.rad_lt_one one_pos l⟩, le_rfl⟩
  have hsre : ∀ {q : ℝ} {ψ τ : ℂ → ℂ} (Sy : Sym ψ τ) {u : ℝ}, u ∈ Ioo (-1:ℝ) 1 →
      (sl q ψ m u).re = q*(ψ (((m u).re:ℝ):ℂ)).re/((ψ (((m u).re:ℝ):ℂ)).re+q) ∧ (m u).re ∈ Ioo (-1:ℝ) 1 ∧ m u = (((m u).re:ℝ):ℂ) := by
    intro q ψ τ Sy u hu
    have e1 := hm.1.real_eq (abs_lt.2 hu)
    have e2 : (m u).re ∈ Ioo (-1:ℝ) 1 :=
      abs_lt.1 ((abs_re_le_norm _).trans_lt (mem_ball_zero_iff.1 (hm.ball (real_ball hu))))
    refine ⟨?_, e2, e1⟩
    unfold sl
    rw [e1, Sy.real e2, ti_real, ofReal_re]
    simp only [ofReal_re]
    rw [add_comm]
  have hfol := T.fol _ T.mem _ T.mem' _ _ _ _ hΘ hΘ' hF (by
    intro u hu h3 h4
    obtain ⟨e1, e2, e3⟩ := hsre (q := r) T.S hu
    obtain ⟨e1', -, -⟩ := hsre (q := s) T.S' hu
    show w.heights k _ = w'.heights k _
    have h3' : (sl r φ m u).re ∉ w.marks := h3
    have h4' : (sl s φ' m u).re ∉ w'.marks := h4
    rw [e1] at h3' ⊢
    rw [e1'] at h4' ⊢
    have n1 := slit_ne T.S hc hφ (hm.ball (real_ball hu)) (hm.ne (real_ball hu))
    have n2 := slit_ne T.S' hc hφ' (hm.ball (real_ball hu)) (hm.ne (real_ball hu))
    refine T.hgt _ e2 (fun h => n1 ?_) (fun h => n2 ?_) h3' h4'
    · rw [e3, T.S.real e2, h]; push_cast; rfl
    · rw [e3, T.S'.real e2, h]; push_cast; rfl) ρ hρ
  have hpart := segment_eq_part T.reg.gen T.life t
  have hTI := cl_mem a t
  obtain ⟨d, hd1, -, hd2, T', hT', hd3⟩ := hfol (cl a t) hTI (by
    show a.path.run '' Icc 0 (cl a t) ⊆ _
    rw [← N15_1.trace_part _ le_rfl hTI.1 hTI.2, ← hpart]
    intro p hp
    obtain ⟨_, ⟨u, hu, rfl⟩, rfl⟩ := hl hp
    refine ⟨u, ⟨im_of Q hu.1 ?_, (mem_ball_zero_iff.1 hu.2).le.trans hlρ⟩, rfl⟩
    obtain ⟨u', -, h3⟩ := (seg_trace T.reg t).1 hp
    rw [← h3]; exact eta_bar T.reg u')
  have hKc : IsCompact (pt '' hd ρ) := (hd_compact ρ).image OnePoint.continuous_coe
  have tr : ∀ {L : ℂ → ℂ}, N5_2Fin.Sym 1 L → (d.map (lft L)).trace = lft L '' d.trace := fun hL =>
    N4_1.trace_map_compact hKc hd1 (lft_cont hL.diff.continuousOn hρ.2)
  have hd2' : d.map (lft (sl r φ m)) = a.segment t := by rw [hd2, hpart]
  have hT1 : T' < 1 := by
    refine lt_of_le_of_ne hT'.2 fun h3 => ?_
    have h4 : pole ∈ (a'.path.part 0 T').trace := by
      rw [N15_1.trace_part _ le_rfl hT'.1 hT'.2]
      refine ⟨T', ⟨hT'.1, le_rfl⟩, ?_⟩
      rw [h3]; exact (T.reg'.path_facts (by rw [T.life']; exact ENNReal.zero_lt_top) T.life').2.1
    rw [← hd3, tr Q'] at h4
    obtain ⟨x, -, h5⟩ := h4
    exact OnePoint.coe_ne_infty _ h5
  obtain ⟨e, -, he, -⟩ := N4_6LandingDensity.exists_alive_time_of_run T.reg'.gen T.reg'.fr.1 T.reg'.zero
    (by rw [T.life']; exact ENNReal.zero_lt_top) ⟨hT'.1, hT1⟩
  have hd3' : d.map (lft (sl s φ' m)) = a'.segment e := by rw [hd3, segment_eq_part T.reg'.gen T.life' e, he]
  refine ⟨e, ⟨fun u hu => ?_, fun u hu => ?_⟩, fun u hu h3 => ?_⟩
  · have h3 := (seg_trace T.reg t).2 ⟨u, hu, rfl⟩
    rw [← hd2', tr Q] at h3
    obtain ⟨y, hy, h4⟩ := h3
    obtain ⟨z, hz, rfl⟩ := hd1 hy
    have hzb := hd_ball hρ.2 hz
    have h5 : sl r φ m z = a.η u := OnePoint.coe_injective h4
    have h6 : pt (sl s φ' m z) ∈ (a'.segment e).trace := by rw [← hd3', tr Q']; exact ⟨_, hy, rfl⟩
    obtain ⟨u', hu', h7⟩ := (seg_trace T.reg' e).1 h6
    exact ⟨m z, hm.ball hzb, hm.1.nonneg hzb hz.1, by rw [← h5]; exact tm_sl T.S T.rpos hc hφ hm hzb,
      u', hu', by rw [h7]; exact tm_sl T.S' T.spos hc hφ' hm hzb⟩
  · have h3 := (seg_trace T.reg' e).2 ⟨u, hu, rfl⟩
    rw [← hd3', tr Q'] at h3
    obtain ⟨y, hy, h4⟩ := h3
    obtain ⟨z, hz, rfl⟩ := hd1 hy
    have hzb := hd_ball hρ.2 hz
    have h5 : sl s φ' m z = a'.η u := OnePoint.coe_injective h4
    have h6 : pt (sl r φ m z) ∈ (a.segment t).trace := by rw [← hd2', tr Q]; exact ⟨_, hy, rfl⟩
    obtain ⟨u', hu', h7⟩ := (seg_trace T.reg t).1 h6
    exact ⟨m z, hm.ball hzb, hm.1.nonneg hzb hz.1, by rw [← h5]; exact tm_sl T.S' T.spos hc hφ' hm hzb,
      u', hu', by rw [h7]; exact tm_sl T.S T.rpos hc hφ hm hzb⟩
  · have h4 := (seg_trace T.reg' e).2 ⟨u, hu, rfl⟩
    rw [← hd3', tr Q'] at h4
    obtain ⟨y, hy, h4⟩ := h4
    obtain ⟨z, hz, rfl⟩ := hd1 hy
    have h5 : sl s φ' m z = a'.η u := OnePoint.coe_injective h4
    rw [← h5] at h3 ⊢
    exact slit_real T.S' T.spos hc hφ' hm (hd_ball hρ.2 hz) h3

end IGBlueprint.Lib.N63_6Fin
