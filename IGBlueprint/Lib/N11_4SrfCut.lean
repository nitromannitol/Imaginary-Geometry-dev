import IGBlueprint.Lib.N11_4SrnCom
import IGBlueprint.Lib.N11_4SsnLnk
import IGBlueprint.Lib.N11_4SsrLan
import IGBlueprint.Lib.N11_4SscSep

/-! # Node 11.4, the middle of a walk, `OrderStepBox`: a path in the lane from the walk to the middle, on the line of the chart

`stay`: a point of the closure of a component has all near points of the closed half plane in this closure, as long as the cut is not met.
`link`: a path `κ` in the closed half plane which begins on the path `z.P`, comes to the line outside the wall, and meets the wall only on the line, crosses
the domain: a connected set of the closed half plane of the chart, seen on `κ`, comes from `z.P` to the middle. -/

set_option autoImplicit false
open Set Filter Topology
open scoped Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Srf
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Sdm
open IGBlueprint.Lib.N11_4Ssn (Posed comp_sub comp_max wal_eq ends_turn ray_conn ray_mem)
open IGBlueprint.Lib.N11_4Srn (Beside beside_spread beside_of)

local notation "I" => unitInterval

theorem stay {F : Set Sph} {V : Region} {q : Sph} (hV : IsComp (half \ F) V) (h : q ∈ closure V) {N : Set Sph} (hN : N ∈ 𝓝 q)
    (hF : ∀ p ∈ N, p ∈ half → p ∉ F) : closure V ∈ 𝓝[closure half] q := by
  obtain ⟨W, w1, w2, w3, w4⟩ := half_local (inter_mem_nhdsWithin half hN)
  obtain ⟨O, hO, hqO, hOW⟩ := mem_nhdsWithin.1 w2
  obtain ⟨y, hy, hyV⟩ := mem_closure_iff.1 h O hO hqO
  have hs : W ⊆ V := comp_max hV w3 (fun p hp => ⟨w4 hp, hF p (w1 hp).2 (w4 hp)⟩) ⟨y, hOW ⟨hy, (comp_sub hV hyV).1⟩, hyV⟩
  refine mem_nhdsWithin.2 ⟨O, hO, hqO, ?_⟩
  exact (hO.inter_closure).trans (closure_mono (hOW.trans hs))

variable {A : Scheme} {Φ : Strand A} {Z : Set Sph} {z : Pt}

/-- The closure of the lane. -/
theorem lane_cases {φ : SphereMap} {V : Region} (L : N11_4Sdp.Lane Φ.a Φ.s (flk Φ z.x z.y Φ.s) z.x (N11_4Sdp.chartSide Φ.i Φ.s) φ V) {u : Sph}
    (hu : u ∈ closure half) : φ u ∈ V ∨ φ u ∈ wal Φ z.y ∨ φ u ∈ z.x.openTrace := by
  by_cases hh : u ∈ half
  · exact Or.inl (L.chart.1.2.2.1.mapsTo hh)
  have tips : ∀ e : End, e.turn (pt 0) ∈ wal Φ z.y ∧ e.turn pole ∈ wal Φ z.y := by
    have a1 : pt 0 ∈ wal Φ z.y := by rw [wal_eq z.x, ← L.chord.1]; exact ⟨0, N11_3Fin.I0, rfl⟩
    have a2 : pole ∈ wal Φ z.y := by rw [wal_eq z.x, ← L.chord.2.1]; exact ⟨1, N11_3Fin.I1, rfl⟩
    intro e
    rcases N11_4Ssr.ends_or e with ⟨b, c⟩ | ⟨b, c⟩ <;> rw [b, c]
    exacts [⟨a1, a2⟩, ⟨a2, a1⟩]
  refine Or.inr ?_
  rcases N11_4Srn.line_or hu hh with rfl | ⟨x, rfl⟩
  · exact Or.inl (L.goal ▸ (tips _).2)
  set t := N11_4Sdp.chartSide Φ.i Φ.s
  have side : ∀ s : Side, x ∈ s.ray → φ (realPt x) ∈ wal Φ z.y ∨ φ (realPt x) ∈ z.x.openTrace := fun s hs => by
    have hb : φ (realPt x) ∈ bank φ s := mem_image_of_mem _ (mem_image_of_mem _ hs)
    by_cases e : s = t
    · rw [e, L.bank_wall] at hb
      rw [wal_eq z.x]; exact Or.inl (image_mono Ioo_subset_Icc_self hb)
    · rw [show s = t.opp by revert e; cases s <;> cases t <;> simp [Side.opp], L.bank_mid] at hb
      exact Or.inr hb
  rcases lt_trichotomy x 0 with k | k | k
  · exact side .left (by show 0 < -1 * x; linarith)
  · rw [k, show realPt 0 = pt 0 by simp [realPt], L.launch]; exact Or.inl (tips _).1
  · exact side .right (by show 0 < 1 * x; linarith)

theorem link (h : Posed Φ Z z) {κ : ℝ → Sph} (kc : ContinuousOn κ I) (kh : ∀ r ∈ I, κ r ∈ closure half) {O : Set Sph} (hO : IsOpen O)
    (hOw : ∀ p ∈ O, p ∈ half → p ∉ wal Φ z.y) (kO : ∀ r ∈ I, κ r ∈ O) (k0 : κ 0 ∈ z.P.trace) (k1 : κ 1 ∉ half) (k1' : κ 1 ∉ wal Φ z.y)
    (kx : ∀ r ∈ I, κ r ∈ z.P.trace → κ r ∉ z.x.trace) (kg : ∀ r ∈ I, ∀ e : End, κ r ∉ z.P.trace → κ r ≠ e.turn (pt 0)) :
    ∃ E : Set Sph, IsPreconnected E ∧ E ⊆ closure half ∧ z.d.f '' E ⊆ κ '' I ∧ (∃ e ∈ E, z.d.f e ∈ z.P.trace) ∧ ∃ e ∈ E, z.d.f e ∈ z.x.openTrace := by
  obtain ⟨φ, V, L, hPV, hRV⟩ := h.lane
  have fc := h.chart.2
  have φc : ContinuousOn φ (closure half) := L.chart.2
  have cH : IsClosed (closure half : Set Sph) := isClosed_closure
  have K : IsCompact (closure half : Set Sph) := cH.isCompact
  have Pc : IsClosed z.P.trace := N9_8.isClosed_trace _
  have xc : IsClosed z.x.trace := N9_8.isClosed_trace _
  have wc : IsClosed (wal Φ z.y) := by rw [wal_eq z.x]; exact N9_8.isClosed_trace _
  -- the last time on the path
  obtain ⟨s, ⟨hsI, hsP⟩, hsm⟩ : ∃ s ∈ I ∩ κ ⁻¹' z.P.trace, ∀ r ∈ I ∩ κ ⁻¹' z.P.trace, r ≤ s :=
    (isCompact_Icc.of_isClosed_subset (kc.preimage_isClosed_of_isClosed isClosed_Icc Pc) inter_subset_left).exists_isGreatest ⟨0, N11_3Fin.I0, k0⟩
  have offP : ∀ r ∈ I, s < r → κ r ∉ z.P.trace := fun r hr hsr hp => absurd (hsm r ⟨hr, hp⟩) (not_le.2 hsr)
  -- in the lane up to the middle
  have comp : IsComp (half \ ((flk Φ z.x z.y Φ.s).trace ∪ z.x.trace)) V := L.comp
  have inV : ∀ r ∈ Icc s 1, (∀ r' ∈ Icc s r, r' < r → κ r' ∉ z.x.trace) → κ r ∈ closure V := by
    intro r hr hn
    have sI : Icc s r ⊆ I := Icc_subset_Icc hsI.1 hr.2
    have hcl : IsClosed ({r' | κ r' ∈ closure V} ∩ Icc s r) := by
      rw [inter_comm]; exact (kc.mono sI).preimage_isClosed_of_isClosed isClosed_Icc isClosed_closure
    refine hcl.Icc_subset_of_forall_mem_nhdsWithin (hPV hsP) (fun y hy => ?_) ⟨hr.1, le_rfl⟩
    have yI : y ∈ I := sI ⟨hy.2.1, hy.2.2.le⟩
    have h1 : closure V ∈ 𝓝[closure half] κ y := by
      refine stay comp hy.1 (N := O ∩ z.x.traceᶜ) (inter_mem (hO.mem_nhds (kO y yI)) (xc.isOpen_compl.mem_nhds (hn y ⟨hy.2.1, hy.2.2.le⟩ hy.2.2))) ?_
      rintro p ⟨p1, p2⟩ p3 (p4 | p4)
      · exact hOw p p1 p3 (by rw [wal_eq z.x]; exact p4)
      · exact p2 p4
    have h2 : Tendsto κ (𝓝[I] y) (𝓝[closure half] κ y) := tendsto_nhdsWithin_iff.2 ⟨kc y yI, eventually_mem_nhdsWithin.mono fun w hw => kh w hw⟩
    have h3 : I ∈ 𝓝[>] y := mem_of_superset (Ioo_mem_nhdsGT hy.2.2) fun w hw => sI ⟨hy.2.1.trans hw.1.le, hw.2.le⟩
    exact (nhdsWithin_le_iff.2 h3) (h2 h1)
  have cases : ∀ {p}, p ∈ closure V → p ∈ V ∨ p ∈ wal Φ z.y ∨ p ∈ z.x.openTrace := fun {p} hp => by
    obtain ⟨u, hu, rfl⟩ := (N11_4Ssn.lane_image L).symm ▸ hp
    exact lane_cases L hu
  have opn : z.x.openTrace ⊆ z.x.trace := image_mono Ioo_subset_Icc_self
  -- the first time on the middle after it
  obtain ⟨T, ⟨hT, hTx⟩, hTm⟩ : ∃ T ∈ Icc s 1 ∩ κ ⁻¹' z.x.trace, ∀ r ∈ Icc s 1 ∩ κ ⁻¹' z.x.trace, T ≤ r := by
    refine (isCompact_Icc.of_isClosed_subset ((kc.mono (Icc_subset_Icc_left hsI.1)).preimage_isClosed_of_isClosed isClosed_Icc xc) inter_subset_left).exists_isLeast ?_
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    have hn : ∀ r' ∈ Icc s 1, κ r' ∉ z.x.trace := fun r' hr' hx => (hne ▸ (⟨hr', hx⟩ : r' ∈ Icc s 1 ∩ κ ⁻¹' z.x.trace) : r' ∈ (∅ : Set ℝ))
    rcases cases (inV 1 ⟨hsI.2, le_rfl⟩ fun r' hr' _ => hn r' hr') with k | k | k
    · exact k1 (L.sub k)
    · exact k1' k
    · exact hn 1 ⟨hsI.2, le_rfl⟩ (opn k)
  have TI : T ∈ I := ⟨hsI.1.trans hT.1, hT.2⟩
  have sT : s < T := lt_of_le_of_ne hT.1 fun e => kx s hsI hsP (e ▸ hTx)
  have sub : Icc s T ⊆ I := Icc_subset_Icc hsI.1 hT.2
  have clV : ∀ r ∈ Icc s T, κ r ∈ closure V := fun r hr => inV r ⟨hr.1, hr.2.trans hT.2⟩ fun r' hr' hlt hx =>
    absurd (hTm r' ⟨⟨hr'.1, hr'.2.trans (hr.2.trans hT.2)⟩, hx⟩) (not_le.2 (hlt.trans_le hr.2))
  have hTo : κ T ∈ z.x.openTrace := by
    rcases N11_4Ssr.trace_cases L.mid.1 hTx with k | k | k
    · refine absurd ?_ (kg T TI .bottom (offP T TI sT)); exact k
    · refine absurd ?_ (kg T TI .top (offP T TI sT)); exact k.trans N15_7.stripChart_exchange.1.2.1.symm
    · exact k
  -- in the chart of the lane
  have mem : ∀ r ∈ Icc s T, κ r ∈ φ '' closure half := fun r hr => (N11_4Ssn.lane_image L).symm ▸ clV r hr
  set θ : ℝ → Sph := fun r => InverseOn φ (closure half) (κ r) with hθ
  have θs : ∀ r ∈ Icc s T, θ r ∈ closure half ∧ φ (θ r) = κ r := fun r hr => N14_1.inverseOn_spec (mem r hr)
  have θc : ContinuousOn θ (Icc s T) := (N14_1.continuousOn_inverseOn K φc L.inj).comp (kc.mono sub) mem
  set t := (N11_4Sdp.chartSide Φ.i Φ.s).opp with ht
  set R : Set Sph := realPt '' t.ray with hR
  have Rc : IsPreconnected R := (ray_conn t).image _ (OnePoint.continuous_coe.comp Complex.continuous_ofReal).continuousOn
  have Rp : pole ∈ closure R := mem_closure_of_tendsto (N11_4Rtw.line_pole t) ((eventually_gt_atTop 0).mono fun m hm => mem_image_of_mem _ (ray_mem hm))
  have Rh : R ⊆ closure half := by rintro _ ⟨r, -, rfl⟩; exact N11_4Rtw.real_cl r
  have TR : θ T ∈ R := by
    obtain ⟨_, ⟨r, hr, rfl⟩, e⟩ := (L.bank_mid ▸ hTo : κ T ∈ bank φ t)
    have := L.inj (N11_4Rtw.real_cl r) (θs T ⟨sT.le, le_rfl⟩).1 (e.trans (θs T ⟨sT.le, le_rfl⟩).2.symm)
    exact this ▸ mem_image_of_mem _ hr
  have Tc : IsPreconnected (θ '' Ioc s T) := isPreconnected_Ioc.image _ (θc.mono Ioc_subset_Icc_self)
  set B : Set Sph := insert pole R ∪ θ '' Ioc s T with hB
  have Bc : IsPreconnected B := IsPreconnected.union (θ T) (Or.inr TR) (mem_image_of_mem _ ⟨sT, le_rfl⟩)
    (Rc.subset_closure (subset_insert _ _) (insert_subset Rp subset_closure)) Tc
  have pp : (pole : Sph) ∈ closure half := N4_5.pole_mem_closure_half
  have Bh : B ⊆ closure half := by
    rintro p ((rfl | hp) | ⟨r, hr, rfl⟩)
    exacts [pp, Rh hp, (θs r (Ioc_subset_Icc_self hr)).1]
  have gp : z.d.f pole = φ pole := h.goal.trans ((ends_turn Φ).symm.trans L.goal.symm)
  have nP : φ pole ∉ z.P.trace := by rw [L.goal, ends_turn]; exact h.aim
  have Bn : ∀ u ∈ B, φ u ∉ z.P.trace := by
    rintro p ((rfl | ⟨r, hr, rfl⟩) | ⟨r, hr, rfl⟩)
    · exact nP
    · exact fun k => disjoint_left.1 h.off k (L.bank_mid ▸ mem_image_of_mem φ (mem_image_of_mem realPt hr))
    · rw [(θs r (Ioc_subset_Icc_self hr)).2]; exact offP r (sub (Ioc_subset_Icc_self hr)) hr.1
  have hsub : ⋃ t, (flk Φ z.x z.y t).trace ⊆ (flk Φ z.x z.y Φ.s).trace ∪ z.x.trace := iUnion_subset fun t => by
    by_cases h : t = Φ.s
    · rw [h]; exact subset_union_left
    · rw [show flk Φ z.x z.y t = z.x from ite_eq_right h]; exact subset_union_right
  have hVo : V ⊆ half \ ⋃ t, (flk Φ z.x z.y t).trace := (comp_sub L.comp).trans (sdiff_subset_sdiff_right hsub)
  have bp : Beside φ z.d.region pole := beside_of L.chart L.inj h.chart hRV Pc h.region hVo pp nP pp gp
  have bB : ∀ u ∈ B, Beside φ z.d.region u := fun u hu => beside_spread L.chart Pc h.region hVo Bc Bh Bn (Or.inl (Or.inl rfl)) bp hu
  obtain ⟨ψ, c1, e1, -, m2, -⟩ := chart_change (g := φ) h.chart h.sub φc
    (fun q hq => L.chart.1.2.2.2.2 q hq.1 fun k => N14_1FinTrcFwd.pole_not (k ▸ h.sub hq.2)) Bh bB
  have sB : θ '' Ioc s T ⊆ B := subset_union_right
  have fψ : ∀ r ∈ Ioc s T, z.d.f (ψ (θ r)) = κ r := fun r hr => (e1 (Or.inl (sB (mem_image_of_mem _ hr)))).trans (θs r (Ioc_subset_Icc_self hr)).2
  set E₀ : Set Sph := ψ '' (θ '' Ioc s T) with hE₀
  have E₀h : E₀ ⊆ closure half := by rintro _ ⟨u, hu, rfl⟩; exact m2 (sB hu)
  have hE : closure E₀ ⊆ closure half := closure_minimal E₀h cH
  have f0 : z.d.f '' E₀ = κ '' Ioc s T := by
    rw [hE₀, image_image, image_image]; exact image_congr fun r hr => fψ r hr
  have Kc : IsClosed (κ '' Icc s T) := (isCompact_Icc.image_of_continuousOn (kc.mono sub)).isClosed
  refine ⟨closure E₀, (Tc.image ψ (c1.mono fun p hp => Or.inl (sB hp))).closure, hE, ?_, ?_, ψ (θ T), subset_closure (mem_image_of_mem _ (mem_image_of_mem _ ⟨sT, le_rfl⟩)), ?_⟩
  · have h1 : z.d.f '' closure E₀ ⊆ closure (z.d.f '' E₀) := (fc.mono hE).image_closure
    rw [f0] at h1
    exact (h1.trans (closure_minimal (image_mono Ioc_subset_Icc_self) Kc)).trans (image_mono sub)
  · have h1 : IsClosed (z.d.f '' closure E₀) := (isClosed_closure.isCompact.image_of_continuousOn (fc.mono hE)).isClosed
    have h2 : κ s ∈ closure (κ '' Ioc s T) := by
      have h3 : ContinuousWithinAt κ (Ioc s T) s := (kc s hsI).mono (Ioc_subset_Icc_self.trans sub)
      exact h3.mem_closure_image (by rw [closure_Ioc sT.ne]; exact ⟨le_rfl, sT.le⟩)
    obtain ⟨e, he, e'⟩ := (closure_minimal (f0 ▸ image_mono subset_closure) h1) h2
    exact ⟨e, he, e' ▸ hsP⟩
  · rw [fψ T ⟨sT, le_rfl⟩]; exact hTo

end IGBlueprint.Lib.N11_4Srf
