import IGBlueprint.Lib.N11_4SqqGat
import IGBlueprint.Lib.N11_4SqgDefs
import IGBlueprint.Lib.N11_4SscHul
import IGBlueprint.Lib.N11_4SsnMid
import IGBlueprint.Lib.N11_4SqfReg
import IGBlueprint.Lib.N11_4ShaGeo
import IGBlueprint.Lib.PocketExist
import IGBlueprint.Lib.N11_4SsaPos

/-! # Node 11.4, the middle of a walk: after the first stroke the gate `0` lies off the domain

`sit_of`: a state after a stroke is a plane situation `Sit`. `below`: in the window the wall lies below the launch point. `sealStep`: the part T4 of `GateStep`.
`goal_off`: the clause `Held.goal`, for the part S1. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Sqq
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4
open IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Sdm
open IGBlueprint.Lib.N11_4Scw (Rdy long inner_conn)
open IGBlueprint.Lib.N11_4Sqg (Pair Held RefGate Rails cutOf lft rgt orient up)
open IGBlueprint.Lib.N7_3Fin (realPt_mem)
open IGBlueprint.Lib.N12_2Fin (tip)

variable {A : Scheme} {Φ : Strand A} {N₀ : ℕ} {B₀ : ℝ} {z : Pt}

theorem way_trace_eq (h : Ready Φ N₀ B₀ z) (hi : z.μ ≠ .idle) : z.P.trace = (way z.u z.m).trace := by rw [(N11_4Sqf.P_eq h hi).1]

/-- The path of a state after a stroke does not come to the goal. -/
theorem goal_off (B₀' : Strand.Based Φ.p Φ.L A Φ.a Φ.J₀) (B₁ : Strand.Based Φ.p Φ.L A Φ.b Φ.J₁) {Dm : ℝ} (hD : 80 * Φ.L ≤ Dm) (ok : Φ.OK Dm)
    (h : Ready Φ N₀ B₀ z) (hi : z.μ ≠ .idle) : z.d.goal ∉ z.P.trace := by
  have hv : ∀ e, (A e).valid Φ.p e Φ.L := fun e => by
    have key : ∀ {e : End} {J : Junction}, Strand.Based Φ.p Φ.L A e J → (A e).valid Φ.p e Φ.L := fun {e J} B => by
      have := B.ok.valid
      rwa [B.lab, B.prof, B.at_, B.len] at this
    rcases N11_4Sdj.end_cases Φ.i e with k | k
    · subst k; exact key B₀'
    · subst k; exact key B₁
  rw [h.goal, way_trace_eq h hi]
  exact N11_4Ssa.aim (N11_4Sdc.geo_of hv B₀' B₁ hD ok) B₀' h

theorem flanks_eq (z : Pt) : (⋃ t, (flk Φ z.x z.y t).trace) = wal Φ z.y ∪ z.x.trace := by
  have e : flk Φ z.x z.y Φ.s.opp = z.x := ite_eq_right (by cases Φ.s <;> simp [Side.opp])
  ext p
  rw [mem_iUnion]
  constructor
  · rintro ⟨t, ht⟩
    by_cases k : t = Φ.s
    · subst k; exact Or.inl (N11_4Sha.flk_wal z.x z.y ▸ ht)
    · rw [show flk Φ z.x z.y t = z.x from ite_eq_right k] at ht; exact Or.inr ht
  · rintro (h | h)
    · exact ⟨Φ.s, by rw [N11_4Sha.flk_wal]; exact h⟩
    · exact ⟨Φ.s.opp, by rw [e]; exact h⟩

/-- The wall in the chart of the lane. -/
theorem wal_img {φ : SphereMap} {V : Region} (L : N11_4Sdp.Lane Φ.a Φ.s (flk Φ z.x z.y Φ.s) z.x (N11_4Sdp.chartSide Φ.i Φ.s) φ V) :
    wal Φ z.y = φ '' (alongRay (N11_4Sdp.chartSide Φ.i Φ.s)).trace := by
  rw [← N19_2.trace_map_eq (by rw [N10_7Fin.rim_trace]; exact N9_3Fin.rim_sub _) L.chart.2, L.wall, N11_4Sha.out_tr, N11_4Sha.flk_wal]

/-- **The plane situation of a state after a stroke.** -/
theorem sit_of (h : Ready Φ N₀ B₀ z) (hi : z.μ ≠ .idle) (hg : z.d.goal ∉ z.P.trace) {φ : SphereMap} {V : Region}
    (L : N11_4Sdp.Lane Φ.a Φ.s (flk Φ z.x z.y Φ.s) z.x (N11_4Sdp.chartSide Φ.i Φ.s) φ V) (hw : (way z.u z.m).trace ⊆ closure V) (hr : z.d.region ⊆ V) :
    Sit (N11_4Sdp.chartSide Φ.i Φ.s) φ V (wal Φ z.y) z.x.trace z.P.trace z.d.region := by
  have ep := way_trace_eq h hi
  have eg : φ pole = z.d.goal := by rw [L.goal, h.goal, N11_4Ssn.ends_turn]
  have hop : ∀ r : ℝ, (N11_4Sdp.chartSide Φ.i Φ.s).sign * r < 0 → φ (realPt r) ∈ z.x.openTrace := fun r hr => by
    rw [← L.bank_mid]
    refine mem_image_of_mem φ ⟨r, ?_, rfl⟩
    show 0 < (N11_4Sdp.chartSide Φ.i Φ.s).opp.sign * r
    generalize N11_4Sdp.chartSide Φ.i Φ.s = t at hr ⊢
    cases t <;> simp only [Side.sign, Side.opp] at hr ⊢ <;> linarith
  have hcl : closure V ⊆ φ '' closure half := by
    have h1 : V = φ '' half := L.chart.1.2.2.1.image_eq.symm
    refine closure_minimal (by rw [h1]; exact image_mono subset_closure) (isClosed_closure.isCompact.image_of_continuousOn L.chart.2).isClosed
  exact
    { chart := L.chart
      inj := L.inj
      sub := L.sub
      comp := N11_4Sha.flk_wal (Φ := Φ) z.x z.y ▸ L.comp
      own := fun r hr => by
        rw [wal_img L, N10_7Fin.rim_trace]
        refine mem_image_of_mem φ ?_
        rw [← N10_7Fin.rim_trace, N7_3Fin.alongRay_trace]; exact Or.inr ⟨r, hr, rfl⟩
      opp := fun r hr => N11_4Ssn.open_sub _ (hop r hr)
      closed := N9_8.isClosed_trace _
      conn := N12_2Fin.conn_trace _
      img := by rw [ep]; exact hw.trans hcl
      miss := fun r hr hp => disjoint_left.1 h.way.off (ep ▸ hp) (hop r hr)
      far := by rw [eg]; exact hg
      zero := by rw [L.launch, ep, ← h.way.start]; exact ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
      region := flanks_eq (Φ := Φ) z ▸ h.region
      rsub := hr
      goal := by
        rw [eg]
        exact ((h.good.2.1.2 _ N17_2Chart.pole_mem).mono subset_closure).mem_closure N17_2Chart.pole_mem h.good.2.1.1.2.2.1.mapsTo }

theorem boxed_le (hb : Boxed Φ.i Φ.a Φ.u) : Φ.i = false → Φ.a.wallValue Φ.u ≤ 0 := fun hi => by
  unfold N11_4Sde.Boxed at hb
  rw [hi] at hb
  exact le_of_lt hb

theorem ray_flat {s : Side} {p : Sph} (h : p ∈ closure s.physicalRay) : p ∉ half := by
  rw [N10_7Fin.closure_ray] at h
  rcases N9_3Fin.rim_cases h with rfl | ⟨r, -, rfl⟩
  · exact N17_2Comp.pole_not_mem_half
  · exact N15_1.pt_notMem_half (Complex.ofReal_im r)

/-- In the window the wall lies below the launch point. -/
theorem below (h : Ready Φ N₀ B₀ z) (hm : z.μ = .launch) (hb : Boxed Φ.i Φ.a Φ.u) (hg : z.d.goal ∉ z.P.trace) {φ : SphereMap} {V : Region}
    (L : N11_4Sdp.Lane Φ.a Φ.s (flk Φ z.x z.y Φ.s) z.x (N11_4Sdp.chartSide Φ.i Φ.s) φ V) {p : Sph} (hp : p ∈ wal Φ z.y ∩ wnd Φ Φ.a) (hn : p ∉ z.P.trace) :
    ∃ r l : ℝ, 0 < (N11_4Sdp.chartSide Φ.i Φ.s).sign * r ∧ (N11_4Sdp.chartSide Φ.i Φ.s).sign * r < (N11_4Sdp.chartSide Φ.i Φ.s).sign * l ∧
      φ (realPt r) = p ∧ φ (realPt l) ∈ z.P.trace := by
  have hi : z.μ ≠ .idle := by rw [hm]; exact Mode.noConfusion
  have ep := way_trace_eq h hi
  have hy : N11_4Sdj.Before Φ z.y := h.around.first
  have rw_ := N11_4Sha.ray_wal hy (boxed_le hb)
  obtain ⟨-, l1, l2, -⟩ := h.launch hm
  have lP : z.m.finish ∈ z.P.trace := by
    rw [N11_4Sqf.P_trace h hi]; exact Or.inr ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  have eg : φ pole = z.d.goal := by rw [L.goal, h.goal, N11_4Ssn.ends_turn]
  have e0 : φ (pt 0) ∈ z.P.trace := by rw [L.launch, ep, ← h.way.start]; exact ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  have co : ∀ q ∈ wal Φ z.y, q ≠ φ pole → ∃ r : ℝ, 0 ≤ (N11_4Sdp.chartSide Φ.i Φ.s).sign * r ∧ φ (realPt r) = q := fun q hq hne => by
    rw [wal_img L, N7_3Fin.alongRay_trace] at hq
    obtain ⟨w, hw, rfl⟩ := hq
    rcases hw with rfl | ⟨r, hr, rfl⟩
    · exact absurd rfl hne
    · exact ⟨r, hr, rfl⟩
  have pf : p ≠ φ pole := fun e => N11_4Sdj.pole_far Φ.a (Φ.h Φ.a - 40 * Φ.L) (by rw [← L.goal, ← e]; exact hp.2)
  obtain ⟨r, hr, er⟩ := co p hp.1 pf
  obtain ⟨l, hl, el⟩ := co _ l1 fun e => hg (by rw [← eg, ← e]; exact lP)
  set c := Φ.a.outward (flk Φ z.x z.y Φ.s) with hc
  have ct : c.trace = wal Φ z.y := by rw [hc, N11_4Sha.out_tr, N11_4Sha.flk_wal]
  obtain ⟨T, hT, -, k1, -, k3⟩ := N12_2Fin.on_wall (a := c) (e := Φ.a) (d := Φ.h Φ.a - 40 * Φ.L) (σ := Φ.s) (N12_2Fin.out_simple L.simple) (N12_2Fin.out_start L.chord)
    (by rw [(N11_4Rdn.outward_ends L.chord).2]; exact N11_4Sdj.pole_far _ _) (by rw [ct]; exact fun q hq => (rw_.subset hq).1)
  obtain ⟨u, hu, eu⟩ : p ∈ c.trace := ct ▸ hp.1
  obtain ⟨v, hv, ev⟩ : z.m.finish ∈ c.trace := ct ▸ l1
  have uT : u < T := not_le.1 fun k => k3 u ⟨k, hu.2⟩ (by rw [eu]; exact hp.2)
  have Tv : T ≤ v := not_lt.1 fun k => l2 (Or.inl (by rw [← ev]; exact k1 v ⟨hv.1, k⟩))
  have sq : ∀ x : ℝ, (N11_4Sdp.chartSide Φ.i Φ.s).sign * ((N11_4Sdp.chartSide Φ.i Φ.s).sign * x) = x := fun x => by
    cases N11_4Sdp.chartSide Φ.i Φ.s <;> simp [Side.sign]
  have ord := N11_4Ssn.lane_order L hl hr hv hu (by rw [sq, el]; exact ev) (by rw [sq, er]; exact eu)
  refine ⟨r, l, lt_of_le_of_ne hr fun e => hn ?_, not_le.1 fun k => absurd (ord.2 k) (not_le.2 (uT.trans_le Tv)), er, by rw [el]; exact lP⟩
  have : r = 0 := (mul_eq_zero.1 e.symm).resolve_left (N7_3Fin.sign_ne _)
  rw [← er, this, N7_3Fin.realPt_zero]; exact e0

theorem up_inj (Φ : Strand A) (e : End) : Function.Injective (up Φ e) := (dilationHomeo (Real.exp_pos (e.sign * Φ.h e)).ne').injective

theorem up_half (Φ : Strand A) (e : End) {p : Sph} (hp : p ∈ half) : up Φ e p ∈ half := PocketExist.mapsTo_dil (Real.exp_pos _) hp

theorem long_cl : long ⊆ closure N11_4Scw.inner := fun p hp => by
  let F : ℝ → ℂ := fun t => ⟨p.re, p.im + t * (1/2 - p.im)⟩
  have hF : Continuous F := by
    have : F = fun t : ℝ => (p.re : ℂ) + ((p.im + t * (1/2 - p.im) : ℝ) : ℂ) * Complex.I := by funext t; apply Complex.ext <;> simp [F]
    rw [this]; fun_prop
  have h1 : Tendsto F (𝓝[>] 0) (𝓝 p) := by
    have h2 := (hF.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    have : F 0 = p := Complex.ext rfl (by simp [F])
    rwa [this] at h2
  refine mem_closure_of_tendsto h1 ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
  obtain ⟨h3, h4, h5⟩ := hp
  have h6 : (F t).im = (1 - t) * p.im + t * (1/2) := by show p.im + t * (1/2 - p.im) = _; ring
  have h7 : 0 < (F t).im := by rw [h6]; have := mul_nonneg (sub_nonneg.2 ht.2.le) h4; linarith [ht.1]
  have h8 : (F t).im < 1 := by rw [h6]; have := mul_le_mul_of_nonneg_left h5 (sub_nonneg.2 ht.2.le); linarith [ht.1]
  exact ⟨⟨h3, h7.le, h8.le⟩, h7, h8⟩

/-- **T4. After the first stroke the gate `0` lies off the domain.** -/
theorem sealStep : N11_4Sqg.SealStep := by
  intro A Φ N₀ B₀ δ z N C a b g hz hf hb hp hh ⟨N', C', hp', hN, hC, G⟩
  have h : Ready Φ N₀ B₀ z := hz.1
  have hg := hh.goal
  have hm : z.μ = .launch := by
    cases k : z.μ with
    | fresh => exact absurd k hf
    | launch => rfl
    | idle => exact absurd hb (h.idle k).1
  have hi : z.μ ≠ .idle := by rw [hm]; exact Mode.noConfusion
  obtain ⟨φ, V, L, hw, hr⟩ := h.lane
  have S := sit_of h hi hg L hw hr
  have hy : N11_4Sdj.Before Φ z.y := h.around.first
  have rw_ := N11_4Sha.ray_wal hy (boxed_le hb)
  have line : ∀ p ∈ wal Φ z.y ∩ wnd Φ Φ.a, p ∉ half := fun p hp => ray_flat (rw_.subset hp).1
  have hU := up_inj Φ Φ.a
  -- off the two sets one is in the window
  have win : ∀ p ∈ closure half, p ∉ N' ∪ C' → up Φ Φ.a p ∈ wnd Φ Φ.a := fun p hp hn =>
    hh.near _ (N11_4GeoA.dil_half hp) fun ⟨q, hq, e⟩ => hn (union_subset_union hN hC (hU e ▸ hq))
  have gc : ContinuousOn (up Φ Φ.a ∘ g) long := (N17_2Rev.continuous_dilation (Real.exp_pos _)).comp_continuousOn G.cont
  have ins : ∀ p ∈ N11_4Scw.inner, (up Φ Φ.a ∘ g) p ∈ half \ (wal Φ z.y ∪ z.P.trace) := fun p hp => by
    have k := G.inside p hp.1 hp.2
    unfold cutOf at k
    simp only [mem_compl_iff, mem_union, not_or, not_not] at k
    obtain ⟨⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, k5⟩ := k
    have k6 : up Φ Φ.a (g p) ∈ half := up_half Φ _ k1
    refine ⟨k6, fun k7 => k7.elim (fun k7 => line _ ⟨k7, win _ (subset_closure k1) (fun k => k.elim k2 k3)⟩ k6) fun k7 => ?_⟩
    obtain ⟨q, hq, e⟩ := hh.path k7
    rw [hU e] at hq
    rcases hq with (hq | hq) | hq
    · exact k2 (hN hq)
    · exact k3 (hC hq)
    · cases ho : orient Φ 0 <;> rw [ho] at k4 k5
      · exact k4 hq
      · exact k5 hq
  -- the rail on the wall
  obtain ⟨c, rail⟩ : ∃ c : Bool, ∀ x ∈ Icc (-4 : ℝ) 4, (up Φ Φ.a ∘ g) ⟨x, if c then 1 else 0⟩ ∈ wal Φ z.y ∩ wnd Φ Φ.a := by
    obtain ⟨s₀, s₁, t₀, t₁, h1, h2, α, β, -, m1, e1, -, m2, e2⟩ := G.rails
    have key : ∀ {s₀ s₁ s : ℝ}, N11_4Sqg.Str N' C' a s₀ s₁ → s ∈ Ioo s₀ s₁ → up Φ Φ.a (a.run s) ∈ wal Φ z.y ∩ wnd Φ Φ.a := fun {s₀ s₁ s} k hs => by
      have k1 : a.run s ∈ a.trace := ⟨s, ⟨k.lo.trans hs.1.le, hs.2.le.trans k.hi⟩, rfl⟩
      have k2 := hh.line (mem_image_of_mem _ k1)
      refine ⟨k2.1, hh.near _ ?_ fun ⟨q, hq, e⟩ => k.off s hs (union_subset_union hN hC (hU e ▸ hq))⟩
      have k3 := k2.2
      rw [N10_7Fin.closure_ray] at k3
      exact N9_3Fin.rim_sub _ k3
    cases ho : orient Φ 0 <;> rw [ho] at h1 h2 e1 e2
    · exact ⟨true, fun x hx => by
        have : g ⟨x, 1⟩ = a.run (β x) := e2 x hx
        show up Φ Φ.a (g ⟨x, 1⟩) ∈ _
        rw [this]; exact key h2 (m2 hx)⟩
    · exact ⟨false, fun x hx => by
        have : g ⟨x, 0⟩ = a.run (α x) := e1 x hx
        show up Φ Φ.a (g ⟨x, 0⟩) ∈ _
        rw [this]; exact key h1 (m1 hx)⟩
  have eg : z.d.f pole = Φ.a.turn pole := by rw [N11_4Ssn.ends_turn, ← h.goal]; rfl
  have main := S.off (Z := wnd Φ Φ.a) h.good.2.1 (N12_2Fin.near_open _ _) (N9_8.isClosed_trace _) (by rw [eg]; exact N11_4Sdj.pole_far _ _)
    (h.thin hb) ?_ line ?_ (fun p hp hn => below h hm hb hg L hp hn) gc (hU.comp_injOn G.inj) c rail ins
  · rw [disjoint_left]
    rintro _ hq ⟨p, hp, rfl⟩
    have hO : IsOpen z.d.region := h.good.2.1.1.2.1.1
    obtain ⟨U, hU, hUs⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 ((gc p hp).preimage_mem_nhdsWithin (hO.mem_nhds hq))
    obtain ⟨p', hp', hp2⟩ := mem_closure_iff_nhds.1 (long_cl hp) U hU
    exact disjoint_left.1 main ⟨p', hp2, rfl⟩ (hUs ⟨hp', hp2.1⟩)
  · rw [wal_img L]
    rintro _ ⟨p, hp, rfl⟩
    have hp' : p ∈ closure half := by rw [N10_7Fin.rim_trace] at hp; exact N9_3Fin.rim_sub _ hp
    exact ((L.chart.2 _ hp').mono subset_closure).mem_closure hp' L.chart.1.2.2.1.mapsTo
  · rintro p ⟨h1, h2⟩
    rcases N11_4Sha.x_open L.mid h2 with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd h (disjoint_left.1 L.apart (N11_4Sha.flk_wal (Φ := Φ) z.x z.y ▸ h1))

end IGBlueprint.Lib.N11_4Sqq
