import IGBlueprint.Lib.N43_3FinSli
import IGBlueprint.Lib.N43_3FinSym
import IGBlueprint.Lib.N43_3FinWord
import IGBlueprint.Lib.N42_1FinCum
import IGBlueprint.Lib.N5_2FinC
import IGBlueprint.Lib.N5_2FinL

/-!
# Node 43.3: the outgoing word of the slit chart

The point `pre l t` of the slit chart above `t`; the sides of the landing points `realAt t` (`re_top`, `re_low`); an
unlisted switch does not land at a break (`off_break`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Bornology
open QuantumZipper (Hbar)

namespace IGBlueprint.Lib.N43_3Fin.Cho

open IGBlueprint IGBlueprint.Lib

variable {a : ArmInput} {l : ArmSlit}

/-- The point of the slit chart above `t`. -/
def pre (l : ArmSlit) (t : ℝ) : ℝ := l.opening + (l.q - t)⁻¹

theorem M_pre {t : ℝ} : l.M (pre l t) = t := by
  unfold ArmSlit.M pre
  rw [add_sub_cancel_left, inv_inv]; ring

theorem realAt_eq {Φ : ℂ → ℂ} (hf : ∀ z ∈ Hbar, l.f (pt z) = pt (Φ z)) {t : ℝ} (ht : t ≠ l.q) :
    l.realAt t = (Φ (pre l t)).re := by
  have h1 : l.invM (realPt t) = realPt (pre l t) := by
    show translate l.opening (exchange (translate _ (realPt t))) = _
    have h2 : translate (-(l.q : ℂ)) (realPt t) = realPt (t - l.q) := by
      show pt ((t : ℂ) + -(l.q : ℂ)) = pt ((t - l.q : ℝ) : ℂ)
      push_cast; rfl
    rw [show translate (-(l.q : ℂ)) (realPt t) = realPt (t - l.q) from h2, exchange_realPt (sub_ne_zero.2 ht)]
    show pt (((-(t - l.q)⁻¹ : ℝ) : ℂ) + (l.opening : ℂ)) = pt ((pre l t : ℝ) : ℂ)
    unfold pre
    rw [← Complex.ofReal_add, ← inv_neg, neg_sub, add_comm]
  show (value (l.f (l.invM (realPt t)))).re = _
  rw [h1, show realPt (pre l t) = pt ((pre l t : ℝ) : ℂ) from rfl, hf _ (ofReal_Hbar _)]
  rfl

theorem M_lt {x y : ℝ} (hx : l.opening < x) (hxy : x < y) : l.M x < l.M y := by
  unfold ArmSlit.M
  have := inv_strictAnti₀ (sub_pos.2 hx) (sub_lt_sub_right hxy l.opening)
  linarith

theorem M_zero : l.M 0 = 0 := by
  unfold ArmSlit.M ArmSlit.q
  rw [zero_sub, inv_neg]; ring

theorem pre_top {t : ℝ} (ht : l.q < t) : pre l t < l.opening := by
  unfold pre; linarith [inv_lt_zero.2 (sub_neg.2 ht)]

theorem pre_far {t : ℝ} (h1 : l.M l.other < t) (h2 : t < l.q) : l.other < pre l t := by
  have h0 : l.opening < pre l t := by unfold pre; linarith [inv_pos.2 (sub_pos.2 h2)]
  by_contra h
  rcases (not_lt.1 h).eq_or_lt with h | h
  · rw [← h, M_pre] at h1; exact lt_irrefl _ h1
  · have := M_lt h0 h; rw [M_pre] at this; linarith

section Geo

variable {Φ : ℂ → ℂ} {τ : ℂ → ℝ} (P : Pln a Φ τ l.opening l.seed l.other)
include P

theorem q_pos : 0 < l.q := by
  unfold ArmSlit.q; have := inv_lt_zero.2 P.opn; linarith

theorem seed_pos : 0 < l.M l.seed := by
  rw [← M_zero]; exact M_lt P.opn P.sdp

theorem seed_lt : l.M l.seed < l.M l.other := M_lt (P.opn.trans P.sdp) P.otp

theorem other_lt : l.M l.other < l.q := by
  unfold ArmSlit.M
  have := inv_pos.2 (sub_pos.2 (P.opn.trans (P.sdp.trans P.otp)))
  linarith

theorem pre_neg {t : ℝ} (ht : t < 0) : l.opening < pre l t ∧ pre l t < 0 := by
  have hq := q_pos P
  have h1 : 0 < l.q - t := by linarith
  refine ⟨by unfold pre; linarith [inv_pos.2 h1], ?_⟩
  by_contra h
  rcases (not_lt.1 h).eq_or_lt with h | h
  · have := M_pre (l := l) (t := t); rw [← h, M_zero] at this; linarith
  · have := M_lt P.opn h; rw [M_pre, M_zero] at this; linarith

theorem cont_re : Continuous fun r : ℝ => (Φ r).re :=
  Complex.continuous_re.comp (P.cont.comp_continuous Complex.continuous_ofReal ofReal_Hbar)

/-- The only zero on `(-∞, 0]` is the opening. -/
theorem zero_eq (hx : 0 < a.x) {u : ℝ} (hu : u ≤ 0) (e : (Φ u).re = 0) : u = l.opening :=
  P.injO 0 rfl (by exact_mod_cast hx.ne) u _ (Complex.ext (by simpa using e) (by simpa using (P.realL u hu).1)) P.atO

theorem re_top (hx : 0 < a.x) {r : ℝ} (hr : r < l.opening) : (Φ r).re < 0 := by
  have hop := P.opn
  by_contra hn
  obtain ⟨y, hy1, hy2⟩ := ((P.bot.eventually (eventually_le_atBot 0)).and (eventually_le_atBot r)).exists
  obtain ⟨u, hu, e⟩ := intermediate_value_Icc hy2 (cont_re P).continuousOn
    (show (0 : ℝ) ∈ Icc _ _ from ⟨hy1, not_lt.1 hn⟩)
  have := zero_eq P hx (by linarith [hu.2]) e
  linarith [hu.2]

theorem re_low (hx : 0 < a.x) {r : ℝ} (hr : l.opening < r) (hr0 : r < 0) : 0 < (Φ r).re := by
  by_contra hn
  have h0 : (Φ (0 : ℝ)).re = a.x := by rw [P.at0, Complex.ofReal_re]
  obtain ⟨u, hu, e⟩ := intermediate_value_Icc hr0.le (cont_re P).continuousOn
    (show (0 : ℝ) ∈ Icc _ _ from ⟨not_lt.1 hn, by rw [h0]; exact hx.le⟩)
  have := zero_eq P hx hu.2 e
  linarith [hu.1]

/-- An unlisted point of an outer interval does not land at a break. -/
theorem off_break (h : Arc a) (hf : ∀ z ∈ Hbar, l.f (pt z) = pt (Φ z)) {t : ℝ} (ht : t ≠ l.q) (hs : t ∉ l.switches a)
    (ho : pre l t < 0 ∨ l.other < pre l t) (h0 : (Φ (pre l t)).re ≠ 0) : l.realAt t ∉ a.w.breaks := by
  intro hb
  rw [realAt_eq hf ht] at hb
  set b := (Φ (pre l t)).re with hbd
  have him : (Φ (pre l t)).im = 0 := by
    rcases ho with ho | ho
    · exact (P.realL _ ho.le).1
    · exact (P.realR _ ho.le).1
  have e : Φ (pre l t) = (b : ℂ) := Complex.ext (by rw [Complex.ofReal_re]) (by simpa using him)
  have hex : ∃ r : ℝ, (r < 0 ∨ l.other < r) ∧ l.f (realPt r) = realPt b :=
    ⟨pre l t, ho, (hf _ (ofReal_Hbar _)).trans (congrArg pt e)⟩
  have hsp := Classical.epsilon_spec hex
  have hj : Classical.epsilon (fun r : ℝ => (r < 0 ∨ l.other < r) ∧ l.f (realPt r) = realPt b) = pre l t := by
    refine P.injO b (by simp) (fun hh => h.off ?_) _ _ ?_ e
    · have : b = a.x := by exact_mod_cast hh
      rwa [← this]
    · exact OnePoint.coe_injective ((hf _ (ofReal_Hbar _)).symm.trans hsp.2)
  refine hs (Finset.mem_union_right _ (Finset.mem_image.2 ⟨b, Finset.mem_erase.2 ⟨h0, hb⟩, ?_⟩))
  show l.M (Classical.epsilon _) = t
  rw [hj, M_pre]

theorem tendsto_realAt (hf : ∀ z ∈ Hbar, l.f (pt z) = pt (Φ z)) {t : ℝ} (ht : t ≠ l.q) :
    Tendsto l.realAt (𝓝 t) (𝓝 (l.realAt t)) := by
  rw [realAt_eq hf ht]
  have h1 : Tendsto (pre l) (𝓝 t) (𝓝 (pre l t)) :=
    ((tendsto_const_nhds.sub tendsto_id).inv₀ (sub_ne_zero.2 ht.symm)).const_add _
  refine (((cont_re P).tendsto _).comp h1).congr' ?_
  filter_upwards [isOpen_ne.mem_nhds ht] with z hz
  exact (realAt_eq hf hz).symm

end Geo

/-- The cumulative is constant near an unmarked point. -/
theorem cum_near {w : Word} (hw : w.ordered) {e : Side} {x : ℝ} (hx : x ∈ e.ray) (hb : x ∉ w.breaks) :
    ∀ᶠ z in 𝓝 x, w.cum e |z| = w.cum e |x| := by
  have key : ∀ y, y ∉ w.breaks → y ∉ w.marks := fun y hy hm => by
    rcases N6_4Fin.mem_marks.1 hm with rfl | ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
    · exact hy (zero_mem_breaks w)
    · exact hy (mem_breaks_of (t := .left) hp)
    · exact hy (mem_breaks_of (t := .right) hp)
  have h4 : ∀ᶠ z in 𝓝 x, z ∈ e.ray :=
    (isOpen_lt continuous_const (continuous_const.mul continuous_id)).mem_nhds hx
  have h5 : ∀ᶠ z in 𝓝 x, z ∉ w.marks := (N7_1H.finite_marks w).isClosed.isOpen_compl.mem_nhds (key x hb)
  filter_upwards [h4, h5, N42_1Fin.heights_near 1 w (key x hb)] with z h6 h7 h8
  rw [N42_1Fin.cum_heights one_pos hw h6 h7, N42_1Fin.cum_heights one_pos hw hx (key x hb), h8]

end IGBlueprint.Lib.N43_3Fin.Cho
