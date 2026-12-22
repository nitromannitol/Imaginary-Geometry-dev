import IGBlueprint.Lib.N11_1FinOneLau
import IGBlueprint.Lib.N4_6FlaredChoice
import IGBlueprint.Lib.N4_6CommonClock
import IGBlueprint.Lib.N4_1PartsCurve
import IGBlueprint.Lib.N4_1StopFacts

/-! # Node 11.1, `PhaseOne`: equal segments on all nests give agreement of the curves

* `exists_clock`: raw curves which are injective before their end and have the same oriented curve differ by
  an increasing homeomorphism of the clock.
* `exists_stopAt`: a path hits the image of the inner edge or dies before.
* `seg_raw`: the segment of a launch read in the common coordinate.
* `follows_of`: the deterministic conclusion. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N11_1FinOne

open IGBlueprint IGBlueprint.Lib.N11_1FinDefs
open IGBlueprint.Lib.N4_1 IGBlueprint.Lib.N4_1Parts IGBlueprint.Lib.N4_3Rep
open IGBlueprint.Lib.N4_6Flare IGBlueprint.Lib.N4_6FlaredCap IGBlueprint.Lib.N4_6FlaredNest

variable {k : ℝ} {s : Twin} {t : Bool} {N : Nest} {A : Launch}

local notation "I" => unitInterval

/-! ### Clocks -/

theorem clock_pos' {p : RawCurve} (hp : InjOn p {u : I | (u : ℝ) < 1}) : 0 < Curve.clock p 1 := by
  refine (clock_nonneg p 1).lt_of_ne fun h => ?_
  let m : I := ⟨1 / 2, by norm_num, by norm_num⟩
  have h1 : Curve.clock p m = 0 := le_antisymm ((clock_mono p (show m ≤ 1 from m.2.2)).trans h.ge)
    (clock_nonneg p m)
  have h2 : p 0 = p m := eq_of_clock_eq p (a := 0) (b := m) m.2.1 (by rw [clock_zero, h1])
  have h3 := congrArg Subtype.val (hp (show ((0 : I) : ℝ) < 1 by simp) (show (1 / 2 : ℝ) < 1 by norm_num) h2)
  norm_num [m] at h3

theorem Phi_strict {p : RawCurve} (hp : InjOn p {u : I | (u : ℝ) < 1}) : StrictMono (Phi p) := by
  intro u v huv
  have huv' : (u : ℝ) < v := huv
  have hv1 : (v : ℝ) ≤ 1 := v.2.2
  let m : I := ⟨((u : ℝ) + v) / 2, by have := u.2.1; have := v.2.1; constructor <;> linarith⟩
  have h1 : u < m := show (u : ℝ) < ((u : ℝ) + v) / 2 by linarith
  have h2 : m ≤ v := show ((u : ℝ) + v) / 2 ≤ v by linarith
  refine lt_of_lt_of_le ((Phi_mono p h1.le).lt_of_ne fun e => ?_) (Phi_mono p h2)
  exact h1.ne (hp (show (u : ℝ) < 1 by linarith) (show ((u : ℝ) + v) / 2 < 1 by linarith)
    (eq_of_Phi_eq p (clock_pos' hp) e))

theorem exists_clock {p q : RawCurve} (hp : InjOn p {u : I | (u : ℝ) < 1})
    (hq : InjOn q {u : I | (u : ℝ) < 1}) (he : Curve.ofRaw p = Curve.ofRaw q) :
    ∃ e : I ≃o I, ∀ u, p u = q (e u) := by
  let ep : I ≃o I := StrictMono.orderIsoOfSurjective (Phi p) (Phi_strict hp) (Phi_surj p (clock_pos' hp))
  let eq : I ≃o I := StrictMono.orderIsoOfSurjective (Phi q) (Phi_strict hq) (Phi_surj q (clock_pos' hq))
  have hep : ∀ u, ep u = Phi p u := fun u => congrFun (StrictMono.coe_orderIsoOfSurjective _ _ _) u
  have heq : ∀ u, eq u = Phi q u := fun u => congrFun (StrictMono.coe_orderIsoOfSurjective _ _ _) u
  refine ⟨ep.trans eq.symm, fun u => ?_⟩
  have hc : Phi q ((ep.trans eq.symm) u) = Phi p u := by
    rw [← heq, ← hep]
    exact eq.apply_symm_apply (ep u)
  rw [← N1_1.rep_ofRaw_Phi (clock_pos' hp) u, ← N1_1.rep_ofRaw_Phi (clock_pos' hq) ((ep.trans eq.symm) u),
    he, hc]

/-! ### The stop -/

/-- A path hits the image of the inner edge, or dies before. -/
theorem exists_stopAt (hN : N.valid) (hA : A.valid N) {a : Stage} (ha : a.generated) :
    ∃ S, StopAt N A a S := by
  have hγ : Continuous fun u => pt (a.η u) := OnePoint.continuous_coe.comp (N4_3Start.eta_continuous ha)
  by_cases hex : ∃ u : ℝ≥0, (u : ℝ≥0∞) ≤ a.life ∧ pt (a.η u) ∈ A.embed '' N.inner.edge.trace
  · obtain ⟨u, hu, hE⟩ := hex
    let T : Set ℝ≥0 := {u | pt (a.η u) ∈ A.embed '' N.inner.edge.trace}
    have hT : IsClosed T := (isClosed_E hN hA).preimage hγ
    have hne : T.Nonempty := ⟨u, hE⟩
    refine ⟨sInf T, ?_, fun r hr => notMem_of_lt_csInf (s := T) hr (OrderBot.bddBelow T),
      Or.inl (hT.csInf_mem hne (OrderBot.bddBelow T))⟩
    exact le_trans (by exact_mod_cast csInf_le (OrderBot.bddBelow T) hE) hu
  · push Not at hex
    have hl : a.life ≠ ⊤ := fun hl => by
      obtain ⟨u, hu⟩ := exit_of_life_top hN hA ha hl
      exact hex u (by rw [hl]; exact le_top) hu
    have hc := ENNReal.coe_toNNReal hl
    refine ⟨a.life.toNNReal, hc.le, fun r hr => hex r ?_, Or.inr hc⟩
    rw [← hc]
    exact_mod_cast hr.le

/-- The segment of a launch, read in the common coordinate. -/
theorem seg_raw (hN : N.valid) (hA : A.valid N) {a : Stage} (ha : a.generated) {S : ℝ≥0}
    (hS : StopAt N A a S) : ∃ p : RawCurve, A.segment N a.path = Curve.ofRaw p ∧
      ∀ u : I, p u ∈ closure (onSphere N.outer.inside) ∧
        A.embed (p u) = pt (a.η ((S : ℝ) * u).toNNReal) := by
  have hc := N4_3Start.eta_continuous ha
  have hle : ∀ u : I, ((S : ℝ) * u).toNNReal ≤ S := fun u => by
    rw [Real.toNNReal_le_iff_le_coe]
    exact mul_le_of_le_one_right S.2 u.2.2
  have hin : ∀ u, segRaw a hc S u ∈ A.embed '' closure (onSphere N.inner.inside) := fun u =>
    N4_1Cut.mem_of_local (isCompact_F hN hA).isClosed (hloc_launch hN hA)
      (γ := fun u => pt (a.η u)) (OnePoint.continuous_coe.comp hc)
      (by rw [eta_zero ha]; exact pt_zero_mem_capF hN hA)
      (fun u => pt_mem_closure_half (im_nonneg ha u)) hS.before _ (hle u)
  refine ⟨N17_2Chart.comp _ (segRaw a hc S) (continuousOn_inverseOn hN hA) hin, ?_, fun u => ?_⟩
  · unfold Launch.segment
    rw [through_eq_segment ha hS, segment_eq_raw a hc S,
      N17_2Chart.map_ofRaw (isCompact_F hN hA) hin (continuousOn_inverseOn hN hA)]
  · obtain ⟨x, hx, he⟩ := hin u
    have e : N17_2Chart.comp _ (segRaw a hc S) (continuousOn_inverseOn hN hA) hin u = x := by
      rw [N17_2Chart.comp_apply, ← he]
      exact inv_embed hN hA hx
    rw [e]
    exact ⟨closure_inner_subset hN hx, he⟩

theorem seg_inj {a : Stage} (hi : InjOn a.η {u : ℝ≥0 | (u : ℝ≥0∞) < a.life}) {S : ℝ≥0} (h0 : 0 < S)
    (hl : (S : ℝ≥0∞) ≤ a.life) {p : RawCurve}
    (hp : ∀ u : I, A.embed (p u) = pt (a.η ((S : ℝ) * u).toNNReal)) :
    InjOn p {u : I | (u : ℝ) < 1} := by
  have h0' : (0 : ℝ) < S := h0
  have hm : ∀ u : I, (u : ℝ) < 1 → ((((S : ℝ) * u).toNNReal : ℝ≥0) : ℝ≥0∞) < a.life := fun u hu => by
    refine lt_of_lt_of_le ?_ hl
    have : ((S : ℝ) * u).toNNReal < S := by
      rw [Real.toNNReal_lt_iff_lt_coe (mul_nonneg h0'.le u.2.1)]
      exact mul_lt_of_lt_one_right h0' hu
    exact_mod_cast this
  intro u hu v hv he
  have h1 := hi (hm u hu) (hm v hv) (OnePoint.coe_injective ((hp u).symm.trans ((congrArg A.embed he).trans (hp v))))
  have h2 := (Real.toNNReal_eq_toNNReal_iff (mul_nonneg h0'.le u.2.1) (mul_nonneg h0'.le v.2.1)).1 h1
  exact Subtype.ext (mul_left_cancel₀ h0'.ne' h2)

/-! ### The nests -/

theorem flared_off {c m h ρ R S : ℝ} (hm : 0 ≤ m) (hh : 0 < h)
    (hN : (flaredNest c m h ρ R S hm hh).valid) {z : ℂ}
    (hz : z ∈ flareHomeo c m h hm hh '' (ball (0 : ℂ) ρ ∩ QuantumZipper.Hbar)) :
    pt z ∈ closure (onSphere (flaredNest c m h ρ R S hm hh).inner.inside) ∧
      pt z ∉ (flaredNest c m h ρ R S hm hh).inner.edge.trace := by
  have h1 : c - ρ < 0 := hN.1.1
  have h2 : 0 < c + ρ := hN.1.2.1
  have hρ : 0 < ρ := by linarith
  let F := (flareHomeo c m h hm hh).onePointCongr
  obtain ⟨y, ⟨hy, hy0⟩, rfl⟩ := hz
  have hF : pt (flareHomeo c m h hm hh y) = F (pt y) := rfl
  rw [mem_ball_zero_iff] at hy
  constructor
  · show pt _ ∈ closure (onSphere (flaredWindow c m h ρ hm hh))
    rw [flaredWindow_sphere, ← F.image_closure, N6_3Nest.onSphere_hCap, N6_3Nest.closure_semi hρ, hF]
    exact ⟨pt y, ⟨y, ⟨hy0, by simpa using hy.le⟩, rfl⟩, rfl⟩
  · show pt _ ∉ (flaredArc c m h ρ).trace
    rw [flaredArc_trace hm hh hρ, hF]
    rintro ⟨x, hx, he⟩
    obtain ⟨u, -, hu⟩ := N6_3Nest.mem_arc_trace hx
    have e : y = N6_3Nest.arcF ρ u := OnePoint.coe_injective ((F.injective he).symm.trans hu)
    rw [e, N6_3Nest.norm_arcF hρ.le] at hy
    exact lt_irrefl _ hy

/-- A compact part of the common domain has its real points in a bounded genuine interval around zero. -/
theorem exists_lr (h : s.Ok k) (hc : s.G.OrdConnected) {K : Set ℂ} (hK : IsCompact K) (hd : K ⊆ s.dom) :
    ∃ l r : ℝ, l < 0 ∧ 0 < r ∧ Ioo l r ⊆ s.G ∧ ∀ z ∈ K, z.im = 0 → z.re ∈ Ioo l r := by
  let T : Set ℝ := insert 0 (re '' (K ∩ {z : ℂ | z.im = 0}))
  have hT : IsCompact T :=
    ((hK.inter_right (isClosed_eq continuous_im continuous_const)).image continuous_re).insert _
  have hne : T.Nonempty := ⟨0, mem_insert _ _⟩
  have hTG : T ⊆ s.G := by
    rintro x (rfl | ⟨z, ⟨hz, h0⟩, rfl⟩)
    · exact h.zero
    · rcases dom_cases (hd hz) with e | ⟨x, hx, rfl⟩
      · exact absurd h0 (ne_of_gt e)
      · simpa using hx
  obtain ⟨l, r, hl, hr, hs⟩ := exists_Ioo h hc (hTG (hT.sInf_mem hne)) (hTG (hT.sSup_mem hne))
  have hin : ∀ x ∈ T, x ∈ Ioo l r := fun x hx =>
    ⟨hl.trans_le (csInf_le hT.bddBelow hx), (le_csSup hT.bddAbove hx).trans_lt hr⟩
  exact ⟨l, r, (hin 0 (mem_insert _ _)).1, (hin 0 (mem_insert _ _)).2, hs, fun z hz h0 =>
    hin _ (mem_insert_of_mem _ ⟨z, ⟨hz, h0⟩, rfl⟩)⟩

end IGBlueprint.Lib.N11_1FinOne
