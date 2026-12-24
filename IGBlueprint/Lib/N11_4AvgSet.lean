import IGBlueprint.Lib.N11_4AvgTgt
import IGBlueprint.Lib.N11_4AvgMod
import IGBlueprint.Lib.N11_4Rga

/-!
# Node 11.4, the arrival gates: the sets of a chart

`Tn`: the component of `∞` over the levels up to `4L`; it holds `0` (`SlitDomain.join`). `Wn s`: the component of the mark on
the side `s` over the levels beyond `5L`. `base_facts`: the base point of `Place` lies in `Wn s`, and it is not near the line.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric

namespace IGBlueprint.Lib.N11_4Avg

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4R IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Fre IGBlueprint.Lib.N11_4Arv
open IGBlueprint.Lib.N11_4Rga (conn_pre closure_half_compact comp_closed relC relC_pos zp_of_good)
open IGBlueprint.Lib.N9_3Fin (ext)
open IGBlueprint.Lib.N14_1FinTrcFwd (Tfn)

variable {J : Junction} {r : Side → ℝ} {k : Key} {a : ChordData} {b ℓ : Side → ℝ}

/-- The levels up to `4L`, closed. -/
def S4 (J : Junction) : Set Sph := closure (J.e.near (-(4 * J.L)))
/-- The levels from `5L` on. -/
def O5 (J : Junction) : Set Sph := (J.e.near (-(5 * J.L)))ᶜ

theorem O5_closed (J : Junction) : IsClosed (O5 J) := (isOpen_near J.e _).isClosed_compl

theorem O5_S4 (hJ : J.OK) : Disjoint (O5 J) (S4 J) :=
  disjoint_left.2 fun _ h1 h2 => h1 (closure_near J.e (by linarith [hJ.pos] : 4 * J.L < 5 * J.L) h2)

theorem far_O5 (hJ : J.OK) : far J ⊆ O5 J := fun _ h k => h (near_sub J.e (by linarith [hJ.pos]) k)

/-- The mark on the side `s`. -/
def mk (b : Side → ℝ) (s : Side) : Sph := realPt (s.sign * b s)

def Tn (J : Junction) (a : ChordData) : Set Sph := connectedComponentIn (closure half ∩ a.f ⁻¹' S4 J) pole
def Wn (J : Junction) (a : ChordData) (b : Side → ℝ) (s : Side) : Set Sph :=
  connectedComponentIn (closure half ∩ a.f ⁻¹' O5 J) (mk b s)

/-- `p` is seen exactly once. -/
def Once (a : ChordData) (p : Sph) : Prop := ∃ u ∈ closure half, a.f u = p ∧ ∀ v ∈ closure half, a.f v = p → v = u

theorem lift (hc : ContinuousOn a.f (closure half)) {D : Set Sph} (hD : IsPreconnected D) (h : ∀ p ∈ D, Once a p) :
    IsPreconnected (closure half ∩ a.f ⁻¹' D) := by
  refine conn_pre closure_half_compact hc hD (fun p hp => ?_) fun x hx y hy hxD e => ?_
  · obtain ⟨u, hu, e, -⟩ := h p hp
    exact ⟨u, hu, e⟩
  · obtain ⟨u, -, -, hu⟩ := h _ hxD
    rw [hu x hx rfl, hu y hy e]

section
variable (hJ : J.OK) (hk : SlitKey J k) (hd : SlitDomain J k) (C : SlitChart J r k a b ℓ)
include C

theorem once_dom {p : Sph} (hp : p ∈ (acut J k)ᶜ) : Once a p := by
  obtain ⟨u, hu, e⟩ := (show a.f '' half = (acut J k)ᶜ from C.region).symm ▸ hp
  exact ⟨u, subset_closure hu, e, fun v hv h => C.dom_once (subset_closure hu) hv (e.symm ▸ hp) (h.trans e.symm)⟩

theorem once_line {p : Sph} (h1 : p ∈ closure half) (h2 : p ∉ far J) (h3 : p ∉ k.2.trace) : Once a p := by
  have hext : Extended a.f half (acut J k)ᶜ := by
    have := C.good.2.1
    rwa [show a.region = (acut J k)ᶜ from C.region] at this
  have hcl : p ∈ closure (acut J k)ᶜ := by
    refine mem_closure_iff_nhds.2 fun t ht => ?_
    have h4 : (far J ∪ k.2.trace)ᶜ ∈ 𝓝 p := ((isClosed_far J).union (isClosed_trace k.2)).isOpen_compl.mem_nhds
      (fun h => h.elim h2 h3)
    obtain ⟨q, ⟨h5, h6⟩, h7⟩ := mem_closure_iff_nhds.1 h1 _ (inter_mem ht h4)
    exact ⟨q, h5, mem_dom.2 ⟨h7, fun h => h6 (Or.inl h), fun h => h6 (Or.inr h)⟩⟩
  rw [N77_3Fin.closure_eq hext] at hcl
  obtain ⟨u, hu, e⟩ := hcl
  exact ⟨u, hu, e, fun v hv h => C.inj u hu v hv (e.symm ▸ h2) (e.symm ▸ h3) (h.trans e.symm)⟩

include hJ in
theorem f_pole : a.f pole = J.e.turn (pt 0) := (show a.f pole = _ from C.goal).trans (point_eq hJ)

include hJ hk in
theorem once_end : Once a (J.e.turn (pt 0)) := by
  refine ⟨pole, N17_2Chart.pole_mem, f_pole hJ C, fun v hv h => ?_⟩
  refine C.inj pole N17_2Chart.pole_mem v hv ?_ ?_ (h.trans (f_pole hJ C).symm) <;> rw [f_pole hJ C]
  · exact fun h => h (point_near J _)
  · exact fun h => disjoint_left.1 (hk.off_end hJ) h (subset_closure (point_near J _))

theorem f_zero : a.f (pt 0) = k.2.start := C.launch

omit C in
theorem mk_cl (s : Side) : mk b s ∈ closure half := N2_9.realPt_mem_closure_half _

include hJ in
theorem mk_W (s : Side) : mk b s ∈ closure half ∩ a.f ⁻¹' O5 J :=
  ⟨mk_cl s, far_O5 hJ (C.middle s (b s) ⟨(C.short s).2.le, le_rfl⟩)⟩

include hJ in
theorem pole_T : pole ∈ closure half ∩ a.f ⁻¹' S4 J :=
  ⟨N17_2Chart.pole_mem, by rw [mem_preimage, f_pole hJ C]; exact subset_closure (point_near J _)⟩

include hJ hk hd in
/-- **The tip belongs to the component of the end.** -/
theorem zero_T : pt 0 ∈ Tn J a := by
  obtain ⟨D, hD, hDc, hs, he, hoff⟩ := hd.join
  have h1 : IsPreconnected (closure half ∩ a.f ⁻¹' D) := lift C.cont hDc.isPreconnected fun p hp => by
    by_cases e1 : p = k.2.start
    · rw [e1]
      exact ⟨pt 0, zero_mem_closure_half, f_zero C, fun v hv h => C.tip v hv h⟩
    · by_cases e2 : p = J.e.turn (pt 0)
      · rw [e2]; exact once_end hJ hk C
      · exact once_dom C (hoff ⟨hp, fun h => h.elim e1 e2⟩)
  have h2 : pole ∈ closure half ∩ a.f ⁻¹' D := ⟨N17_2Chart.pole_mem, by rw [mem_preimage, f_pole hJ C]; exact he⟩
  exact h1.subset_connectedComponentIn (F := closure half ∩ a.f ⁻¹' S4 J) h2 (fun p hp => ⟨hp.1, subset_closure (hD hp.2)⟩)
    ⟨zero_mem_closure_half, by rw [mem_preimage, f_zero C]; exact hs⟩

omit C in
theorem T_sub : Tn J a ⊆ closure half ∩ a.f ⁻¹' S4 J := connectedComponentIn_subset _ _
omit C in
theorem W_sub (s : Side) : Wn J a b s ⊆ closure half ∩ a.f ⁻¹' O5 J := connectedComponentIn_subset _ _

theorem T_closed (h : pole ∈ closure half ∩ a.f ⁻¹' S4 J) : IsClosed (Tn J a) :=
  comp_closed (C.cont.preimage_isClosed_of_isClosed isClosed_closure isClosed_closure) h

include hJ in
theorem W_closed (s : Side) : IsClosed (Wn J a b s) :=
  comp_closed (C.cont.preimage_isClosed_of_isClosed isClosed_closure (O5_closed J)) (mk_W hJ C s)

include hJ in
theorem T_W (s : Side) : Disjoint (Tn J a) (Wn J a b s) :=
  disjoint_left.2 fun _ h1 h2 => disjoint_left.1 (O5_S4 hJ) (W_sub s h2).2 (T_sub h1).2

include hJ hk in
/-- A connected set over the levels beyond `5L` with a point over the far levels belongs to a mark. -/
theorem far_mark {W : Set Sph} (hW : IsPreconnected W) (hWc : W ⊆ closure half) (hWf : a.f '' W ⊆ O5 J) {u : Sph} (hu : u ∈ W)
    (huf : a.f u ∈ far J) : ∃ s, W ⊆ Wn J a b s := by
  have hun : u ∉ half := fun h => (mem_dom.1 (C.maps h)).2.1 huf
  rcases boundary_cases (hWc hu) hun with rfl | rfl | ⟨s, y, hy, rfl⟩
  · rw [f_zero C] at huf
    exact absurd (hk.before 0 ⟨le_rfl, one_pos⟩) huf
  · rw [f_pole hJ C] at huf
    exact absurd (point_near J _) huf
  · rw [ray_abs hy] at huf hu
    have hy0 : 0 ≤ |y| := abs_nonneg y
    have h1 : ℓ s ≤ |y| := by
      by_contra h
      obtain ⟨t, ht, e, -⟩ := C.bank s |y| ⟨hy0, not_le.1 h⟩
      rw [e] at huf
      exact huf (hk.before t ht)
    have h2 : |y| ≤ b s := by
      by_contra h
      exact (C.outer s |y| (not_le.1 h)).2 huf
    set I₀ : Set Sph := (fun v => realPt (s.sign * v)) '' Icc |y| (b s) with hI
    have h3 : IsPreconnected (I₀ ∪ W) := by
      refine IsPreconnected.union (realPt (s.sign * |y|)) ⟨_, ⟨le_rfl, h2⟩, rfl⟩ hu ?_ hW
      exact isPreconnected_Icc.image _ (side_line s).continuousOn
    refine ⟨s, subset_union_right.trans (h3.subset_connectedComponentIn (Or.inl ⟨_, ⟨h2, le_rfl⟩, rfl⟩) ?_)⟩
    refine union_subset ?_ fun p hp => ⟨hWc hp, hWf ⟨p, hp, rfl⟩⟩
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨N2_9.realPt_mem_closure_half _, far_O5 hJ (C.middle s v ⟨h1.trans hv.1, hv.2⟩)⟩

/-! ### The base point -/

include hJ hk hd in
/-- **The base point in the chart.** -/
theorem base_facts {s : Side} {t : ℝ} (hts : corner J (arriveSide J.e s) = J.e.turn (realPt (t * Real.exp (20 * J.L))))
    {P : ℂ} {σ : ℝ} {B O A V : Set Sph} {P' : Sph} (X : Place J t P σ B O A V P')
    {u₁ u₂ : ℂ → ℝ} {E₁ E₂ c₀ c₁ b₀ b₁ : ℝ} (h1 : Tfn u₁ E₁) (hc : (c₀ - c₁) ^ 2 = 1) (h1O : ∀ p ∈ O5 J, ext u₁ p = c₀)
    (h1S : ∀ p ∈ S4 J, ext u₁ p = c₁) (h2 : Tfn u₂ E₂) (hb : (b₀ - b₁) ^ 2 = 1) (h2B : ∀ p ∈ B, ext u₂ p = b₀)
    (h2O : ∀ p, p ∉ O → ext u₂ p = b₁) {m : ℂ} (hm : pt m ∈ Wn J a b s) (hm0 : 0 < ‖m - (s.sign * b s : ℝ)‖) :
    ∃ z : ℂ, 0 < z.im ∧ a.f (pt z) = pt P ∧ pt z ∈ Wn J a b s ∧ relC E₂ * (relC E₁ * ‖m - (s.sign * b s : ℝ)‖) ≤ z.im := by
  have hzp := zp_of_good C.good
  -- the base point and the mark
  have hPd : pt P ∈ (acut J k)ᶜ := X.ball k hk ⟨P, mem_ball_self X.pos, rfl⟩
  obtain ⟨_, ⟨z, hz, rfl⟩, hzP⟩ := (show a.f '' half = (acut J k)ᶜ from C.region).symm ▸ hPd
  have hzcl : pt z ∈ closure half := subset_closure ⟨z, hz, rfl⟩
  have hVc : IsPreconnected (closure half ∩ a.f ⁻¹' V) := lift C.cont X.vconn fun p hp => by
    rcases X.voff k hk p hp with rfl | ⟨h, h', h''⟩
    · rw [← hts]
      exact ⟨mk b s, mk_cl s, C.mark s, fun v hv e => C.corner_once hd s hv e⟩
    · exact once_line C h h' h''
  have hzW : pt z ∈ Wn J a b s := hVc.subset_connectedComponentIn (F := closure half ∩ a.f ⁻¹' O5 J) 
    ⟨mk_cl s, by rw [mem_preimage, show a.f (mk b s) = _ from C.mark s, hts]; exact X.vend⟩
    (fun p hp => ⟨hp.1, X.vfar hp.2⟩) ⟨hzcl, by rw [mem_preimage, hzP]; exact X.vbase⟩
  -- the other end of the arc `B`
  have hP'd : P' ∈ (acut J k)ᶜ := X.off k hk (X.sub X.other)
  obtain ⟨_, ⟨z', hz', rfl⟩, hzP'⟩ := (show a.f '' half = (acut J k)ᶜ from C.region).symm ▸ hP'd
  have hzcl' : pt z' ∈ closure half := subset_closure ⟨z', hz', rfl⟩
  have hAc : IsPreconnected (closure half ∩ a.f ⁻¹' A) := lift C.cont X.aconn fun p hp => by
    by_cases e : p = J.e.turn (pt 0)
    · rw [e]; exact once_end hJ hk C
    · exact once_dom C (X.aoff k hk ⟨hp, e⟩)
  have hzT : pt z' ∈ Tn J a := hAc.subset_connectedComponentIn (F := closure half ∩ a.f ⁻¹' S4 J) 
    ⟨N17_2Chart.pole_mem, by rw [mem_preimage, f_pole hJ C]; exact X.aend⟩ (fun p hp => ⟨hp.1, subset_closure (X.anear hp.2)⟩)
    ⟨hzcl', by rw [mem_preimage, hzP']; exact X.abase⟩
  have hdist := rel_dist₂ hzp h1 hc (K := Wn J a b s) (T := Tn J a) isPreconnected_connectedComponentIn
    (fun p hp => (W_sub s hp).1) (fun p hp => h1O _ (W_sub s hp).2) isPreconnected_connectedComponentIn
    (fun p hp => (T_sub hp).1) (mem_connectedComponentIn (pole_T hJ C)) (fun p hp => h1S _ (T_sub hp).2)
    (β := ((s.sign * b s : ℝ) : ℂ)) (mem_connectedComponentIn (mk_W hJ C s)) hm hm0 hzW hzT
  have hBc : IsPreconnected (closure half ∩ a.f ⁻¹' B) := lift C.cont X.bconn fun p hp => once_dom C (X.off k hk (X.sub hp))
  refine ⟨z, hz, hzP, hzW, rel_height₂ hzp h2 hb hBc inter_subset_left (fun p hp => h2B _ hp.2) hz
    ⟨hzcl, by rw [mem_preimage, hzP]; exact X.base⟩ ⟨hzcl', by rw [mem_preimage, hzP']; exact X.other⟩
    (mul_pos (relC_pos _) hm0) (hdist.trans_eq (norm_sub_rev _ _)) fun x => h2O _ fun h => ?_⟩
  have h3 := X.off k hk h
  obtain ⟨v, hv, ev⟩ := (show a.f '' half = (acut J k)ᶜ from C.region).symm ▸ h3
  have h4 := C.dom_once (subset_closure hv) (N2_9.realPt_mem_closure_half x) (ev.symm ▸ h3) ev.symm
  exact N11_4Rga.realPt_not_half x (h4 ▸ hv)

end

end IGBlueprint.Lib.N11_4Avg
