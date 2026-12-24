import IGBlueprint.Lib.N78_MuaSch
import IGBlueprint.Lib.N78_MuaRch
import IGBlueprint.Lib.N78_MxsLow
import IGBlueprint.Lib.N78_MucRef
import IGBlueprint.Lib.N77_4FinCht

/-!
# Node 78.1: a chamber at the outer edge has its turn from the side chart

`chartTurn_terminal` (`HeldMean.lean` l. 136 of the other group, commit 8e0a8bb3, exact words). The lift `E` is the lower one (`arc_pos`, `sideLowerStep`), the
side chart is `side_chart`. With `ψ = Φ⁻¹ ∘ chart : H → H` the condition is that one branch of `arg ψ'` tends to 0 at all arcs `x > 0` of `E`. The wall has an arc
of the outer edge, at `x₃`. In the side chart the arcs of `E` are left of the points of the outer edge (`Hul.beyond`), and in the chart of the chamber they
are all on one side of `x₃` (`edge_set`, `edge_one`); so `order_turn` against `x₃` gives the same multiple of `2π` for all of them.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Function
open scoped Real

namespace IGBlueprint.Lib.N78_Mua

open IGBlueprint IGBlueprint.Lib.N79_1RulHld
open IGBlueprint.E3 (HeldPath ChartTurn SideChart)
open IGBlueprint.Lib.N79_1Rul (IsLast)

variable {I : AnnularCut} {A : Curve} {second : Bool} {D : Chamber}

theorem argOf_mul {x y : ℂ} {a b : ℝ} (h : ArgOf a x) (h' : ArgOf b y) : ArgOf (a + b) (x * y) := by
  refine ⟨mul_ne_zero h.1 h'.1, ?_⟩
  have e : cis (a + b) = cis a * cis b := by unfold cis; rw [← Complex.exp_add]; congr 1; push_cast; ring
  calc x * y = ((‖x‖ : ℂ) * cis a) * ((‖y‖ : ℂ) * cis b) := by rw [← h.2, ← h'.2]
    _ = _ := by rw [e, norm_mul]; push_cast; ring

/-- **An arc of the outer edge** in the chart of the last chamber, at a height between the two lifts. -/
theorem edge_arc {f g : ℝ → ℂ} {e e' s₀ s₀' h Y Y' ρ σ : ℝ} (S : N79_1RulPas.Stage I A second f g e e' s₀ s₀' h Y Y' ρ σ) (hI : I.marked) (hD : IsLast I A second D) :
    ∃ x y : ℝ, Y < y ∧ D.chart (realPt x) = pt ((I.modulus : ℂ) + y * Complex.I) ∧ ∀ᶠ t in 𝓝 x, D.chart (realPt t) ∈ I.oneEdge := by
  have hm := hD.1.2.1
  have hM : 0 < I.modulus := hI.2.2.2.1
  obtain ⟨V, -, hVo, hV, hU, -⟩ := N79_1RulWtr.last_region S hD
  have hp := (S.last_spec hD).2.1
  obtain ⟨y, hy, hyn⟩ : ∃ y ∈ Ioo Y Y', pt ((I.modulus : ℂ) + y * Complex.I) ≠ D.leave := by
    obtain ⟨a, ha⟩ := exists_between S.frame.X.ends
    obtain ⟨b, hb⟩ := exists_between ha.1
    by_cases h : pt ((I.modulus : ℂ) + a * Complex.I) = D.leave
    · refine ⟨b, ⟨hb.1, hb.2.trans ha.2⟩, fun h' => hb.2.ne ?_⟩
      have := congrArg Complex.im (pt_emb.injective (h'.trans h.symm))
      simpa using this
    · exact ⟨a, ha, h⟩
  set z : ℂ := (I.modulus : ℂ) + y * Complex.I with hz
  have hre : z.re = I.modulus := by simp [hz]
  have him : z.im = y := by simp [hz]
  have hcl : pt z ∈ closure D.U := by
    rw [hU]
    refine closure_pt.2 (mem_closure_iff_nhds.2 fun N hN => ?_)
    obtain ⟨δ, hδ, hδ'⟩ := Metric.mem_nhds_iff.1 (inter_mem hN (hVo.mem_nhds (hV ⟨hre, by rwa [him]⟩)))
    have hub : z - ((δ / 2 : ℝ) : ℂ) ∈ ball z δ := by
      rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hδ)]
      linarith
    refine ⟨_, (hδ' hub).1, (hδ' hub).2, ?_⟩
    show (z - ((δ / 2 : ℝ) : ℂ)).re < I.modulus
    rw [Complex.sub_re, hre, Complex.ofReal_re]; linarith
  have himg : closure D.U ⊆ D.chart '' closure half := by
    refine closure_minimal ?_ (isClosed_closure.isCompact.image_of_continuousOn (N79_1Rul.chart_cont hm)).isClosed
    rw [← (N79_1Rul.chart_strip hm).1.1.1.2.2.1.image_eq]
    exact image_mono subset_closure
  obtain ⟨q, hq, e⟩ := himg hcl
  have hqp : q ≠ pole := by
    rintro rfl
    exact hyn (e.symm.trans (N79_1Rul.chart_strip hm).1.2.2)
  obtain ⟨u, rfl⟩ := exists_pt hqp
  have hu := (N79_1RulWtr.edge_set S hD hm).2.2.2.2 u (N59_2Fin.closure_half_im hq) (by rw [e]; exact ⟨z, hre, rfl⟩)
  have hu' : pt u = realPt u.re := by
    show pt u = pt ((u.re : ℝ) : ℂ)
    congr 1; exact Complex.ext rfl (by simpa using hu.1)
  rw [hu'] at e
  refine ⟨u.re, y, hy.1, e, ?_⟩
  have hc := (N79_1Rul.wall_cont hm).continuousAt (x := u.re)
  have hR : IsOpen (pt '' {z : ℂ | 0 < z.re}) := pt_emb.isOpenMap _ (isOpen_lt continuous_const Complex.continuous_re)
  have X := S.frame.X
  have n1 : pt z ∉ (I.pieces A second).1.trace := fun h => by
    obtain ⟨⟨t, ht⟩, -⟩ := (S.frame.B.mem z).1 h
    have K := side_dev X.D X.wide X.s1 X.re X.right
    have := K.im_right (K.edge (ht ▸ hre)).ge
    rw [ht, him] at this; exact hy.1.ne' this
  have n2 : pt z ∉ (I.pieces A second).2.trace := fun h => by
    obtain ⟨⟨t, ht⟩, -⟩ := (S.frame.C.mem z).1 h
    have K := side_dev X.D' X.wide X.s1' X.re' X.right'
    have := K.im_right (K.edge (ht ▸ hre)).ge
    rw [ht, him] at this; exact hy.2.ne this
  filter_upwards [hc.eventually ((E3.Piece.trace_closed _).isOpen_compl.mem_nhds (e ▸ n1)), hc.eventually ((E3.Piece.trace_closed _).isOpen_compl.mem_nhds (e ▸ n2)),
    hc.eventually (hR.mem_nhds (by show D.chart (realPt u.re) ∈ _; rw [e]; exact ⟨z, by show 0 < z.re; rw [hre]; exact hM, rfl⟩))] with t h1 h2 h3
  rcases wall_on hD.1 hp t with ((h | h) | h) | h
  · exact absurd h h1
  · exact absurd h h2
  · obtain ⟨a, ha, ea⟩ := h
    obtain ⟨b, hb, eb⟩ := h3
    have ha : a.re = 0 := ha
    have hb : 0 < b.re := hb
    rw [pt_emb.injective (eb.trans ea.symm), ha] at hb
    exact absurd hb (lt_irrefl _)
  · exact h

theorem chart_turn (hI : I.marked) (hA : HeldPath I A second) (hD : IsLast I A second D) :
    ∃ τ, ChartTurn I (I.pieces A second).1 (I.pieces A second).2 D τ := by
  have hm := hD.1.2.1
  have hM : 0 < I.modulus := hI.2.2.2.1
  have hs : D.U ⊆ I.strip := by
    obtain ⟨w, -, e⟩ := hD.1.1
    exact fun y hy => (connectedComponentIn_subset _ _ (e ▸ hy)).1
  obtain ⟨d1, d2, d3⟩ := disk_map hm hs
  -- the arc on the lower lift
  obtain ⟨E, hE, x₀, hx₀, harc₀⟩ := arc_pos hI hA hD
  obtain rfl : E = (I.pieces A second).1 := N78_Mxs.sideLowerStep I hI A second hA D hD.1 E hE x₀ hx₀ harc₀
  set E := (I.pieces A second).1 with hEdef
  set G := localCoord D.chart with hG
  obtain ⟨f, g, e, e', s₀, s₀', H₀, Y, Y', ρ, σ, S⟩ := seat_of hI hA
  have X := S.frame.X
  have K := side_dev X.D X.wide X.s1 X.re X.right
  have hY : ∀ w : ℂ, pt w ∈ E.trace → w.re = I.modulus → w.im = Y := fun w hw hre => by
    obtain ⟨⟨t, rfl⟩, -⟩ := (S.frame.B.mem w).1 hw
    exact K.im_right (K.edge hre).ge
  have hF : ∀ w : ℂ, pt w ∈ E.trace → w.re ∈ Icc 0 I.modulus := fun w hw => ((S.frame.B.mem w).1 hw).2
  have hrange : E.trace ⊆ range pt := fun q hq => by
    obtain ⟨z, rfl⟩ := exists_pt fun h => S.frame.B.pole (h ▸ hq); exact ⟨z, rfl⟩
  have hc : IsCompact (pt ⁻¹' E.trace) := (pt_emb.isInducing.isCompact_preimage_iff hrange).2 (N77_4Cht.trace_compact E)
  have hcon : IsPreconnected (pt ⁻¹' E.trace) := by
    rw [← preconn_pt, image_preimage_eq_of_subset hrange]; exact (N77_4Cht.trace_connected E).isPreconnected
  have hb : ∃ w : ℂ, pt w ∈ E.trace ∧ w.re = 0 := ⟨(H₀ : ℂ) * Complex.I, by rw [← S.begin_]; exact ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩, by simp⟩
  have hΩ : ∀ z ∈ H, G z ∈ connectedComponentIn (I.openStrip \ pt ⁻¹' E.trace) (G Complex.I) := fun z hz => E3.Piece.chart_mem I A second D hD.1 z hz
  have hi : Complex.I ∈ H := show (0 : ℝ) < Complex.I.im by simp
  have hΩ0 := connectedComponentIn_subset _ _ (hΩ _ hi)
  -- the arc on the outer edge
  obtain ⟨x₃, y₃, hy₃, e₃, harc₃⟩ := edge_arc S hI hD
  have G3 := disk_lim hm e₃
  have b3 := real_bot x₃
  have hcl : (I.modulus : ℂ) + y₃ * Complex.I ∈ closure (connectedComponentIn (I.openStrip \ pt ⁻¹' E.trace) (G Complex.I)) :=
    mem_closure_of_tendsto G3 (eventually_mem_nhdsWithin.mono hΩ)
  obtain ⟨h, α, hSC, hH⟩ := side_chart hM hc hcon hF hb (fun w hw hre => (hY w hw hre).le) hΩ0.1 hΩ0.2 hy₃ hcl
  set Φ : ℂ → ℂ := fun z => om I.modulus (h z) with hΦ
  obtain ⟨c1, c2, c3, -⟩ := id hSC
  set ψ : ℂ → ℂ := fun z => invFunOn Φ H (G z) with hψ
  have ex : ∀ z ∈ H, ∃ u ∈ H, Φ u = G z := fun z hz => by
    have := hΩ z hz; rw [← c1.image_eq] at this; exact this
  have ψm : MapsTo ψ H H := fun z hz => invFunOn_mem (ex z hz)
  have ψe : ∀ z ∈ H, Φ (ψ z) = G z := fun z hz => invFunOn_eq (ex z hz)
  have ψi : InjOn ψ H := fun a ha b hb e => d2 ha hb (by rw [← ψe a ha, e, ψe b hb])
  have hbij := (InteractingSLE.isConformalBijection_iff_isConformalOnto H_open').2 c1
  have ψd : DifferentiableOn ℂ ψ H := (InteractingSLE.isConformalBijection_invFunOn H_open' hbij).1.comp d1 hΩ
  obtain ⟨θ, hθ⟩ := N27_1.exists_lift_H ψd ψi
  -- the wall goes to the real line
  have small : ∀ (t : ℝ) (q : ℂ), D.chart (realPt t) = pt q → q ∉ connectedComponentIn (I.openStrip \ pt ⁻¹' E.trace) (G Complex.I) →
      Tendsto (fun z => (ψ z).im) (𝓝[H] (t : ℂ)) (𝓝 0) := fun t q hq hqΩ => by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    filter_upwards [(disk_lim hm hq).eventually (N78_Muc.inv_small c1 c2 hqΩ hε), self_mem_nhdsWithin] with z h1 h2
    have h3 := h1 _ (ψm h2) (ψe z h2)
    have h4 : 0 < (ψ z).im := ψm h2
    rwa [Real.dist_eq, sub_zero, abs_of_pos h4]
  have regE : ∀ x : ℝ, (∀ᶠ ξ in 𝓝 x, D.chart (realPt ξ) ∈ E.trace) → ∃ s, Reg ψ x s := fun x hx =>
    reg_of ψd ψm (hx.mono fun t ht => by
      obtain ⟨q, hq⟩ := hrange ht
      exact small t q hq.symm fun h => (connectedComponentIn_subset _ _ h).2 (by show pt q ∈ E.trace; rw [hq]; exact ht))
  obtain ⟨s₃, r₃⟩ : ∃ s, Reg ψ x₃ s := reg_of ψd ψm (harc₃.mono fun t ht => by
    obtain ⟨q, hq, e⟩ := ht
    exact small t q e.symm fun h => by
      have h1 := (connectedComponentIn_subset _ _ h).1.2
      have hq : q.re = I.modulus := hq
      rw [hq] at h1; exact lt_irrefl _ h1)
  have hm3 : pt ((I.modulus : ℂ) + y₃ * Complex.I) ∉ E.trace := fun h => hy₃.ne' (by simpa using hY _ h (by simp))
  -- the chart `Φ` at `s₃`
  have Φ3 : Tendsto Φ (𝓝[H] (s₃ : ℂ)) (𝓝 ((I.modulus : ℂ) + y₃ * Complex.I)) := by
    have l1 : map ψ (𝓝[H] (x₃ : ℂ)) ≤ 𝓟 H := tendsto_principal.2 (eventually_mem_nhdsWithin.mono ψm)
    have l2 : Tendsto Φ (map ψ (𝓝[H] (x₃ : ℂ))) (𝓝 ((I.modulus : ℂ) + y₃ * Complex.I)) :=
      tendsto_map'_iff.2 (G3.congr' (eventually_mem_nhdsWithin.mono fun z hz => (ψe z hz).symm))
    obtain ⟨ξ, h1, h2⟩ := N78_Muc.bdry_point hc.isClosed hM c1 c2 (by simp) hm3 l1 l2
    have : s₃ = ξ := by exact_mod_cast tendsto_nhds_unique r₃.lim (show Tendsto ψ (𝓝[H] (x₃ : ℂ)) (𝓝 (ξ : ℂ)) from h1)
    rwa [this]
  have hmH : ∀ z ∈ H, h z ∈ H := fun z hz => by
    have : h z ∈ connectedComponentIn _ _ := hH.onto.image_eq ▸ mem_image_of_mem h hz
    exact (connectedComponentIn_subset _ _ this).1
  have h3 : Tendsto h (𝓝[H] (s₃ : ℂ)) (𝓝 ((Real.exp (π / I.modulus * y₃) : ℝ) : ℂ)) := by
    rw [← ze_edge hM]
    exact (((ze_cont _).tendsto _).comp Φ3).congr' (eventually_mem_nhdsWithin.mono fun z hz => ze_om hM (H_ne (hmH z hz)))
  have hpos : 0 < π / I.modulus := div_pos Real.pi_pos hM
  -- the arcs of `E` are left of `s₃`
  have left : ∀ x s : ℝ, D.chart (realPt x) ∈ E.trace → Reg ψ x s → s < s₃ := by
    intro x s hx hs'
    by_contra hn
    obtain ⟨p', h4, h5⟩ := hH.beyond _ _ _ (Real.exp_lt_exp.2 (mul_lt_mul_of_pos_left hy₃ hpos)) h3 (not_lt.1 hn)
    have hp' : 0 < p' := (Real.exp_pos _).trans_le h4
    obtain ⟨q, hq⟩ := hrange hx
    have bx := real_bot x
    have h6 : Tendsto ψ (𝓝[H] (x : ℂ)) (𝓝[H] (s : ℂ)) := tendsto_nhdsWithin_iff.2 ⟨hs'.lim, eventually_mem_nhdsWithin.mono ψm⟩
    have h7 : Tendsto Φ (𝓝[H] (s : ℂ)) (𝓝 (om I.modulus p')) := (om_deriv (Complex.ofReal_mem_slitPlane.2 hp')).continuousAt.tendsto.comp h5
    have h8 : Tendsto G (𝓝[H] (x : ℂ)) (𝓝 (om I.modulus p')) := (h7.comp h6).congr' (eventually_mem_nhdsWithin.mono fun z hz => ψe z hz)
    have h9 : q = om I.modulus p' := tendsto_nhds_unique (disk_lim hm hq.symm) h8
    rw [om_edge hM hp'] at h9
    have h10 := hY q (by rw [hq]; exact hx) (by rw [h9]; simp)
    have h11 : q.im = I.modulus / π * Real.log p' := by rw [h9]; simp
    have h12 : π / I.modulus * y₃ ≤ Real.log p' := by rw [← Real.log_exp (π / I.modulus * y₃)]; exact Real.log_le_log (Real.exp_pos _) h4
    have h13 : y₃ ≤ I.modulus / π * Real.log p' := by
      have := mul_le_mul_of_nonneg_left h12 (div_pos hM Real.pi_pos).le
      have e : I.modulus / π * (π / I.modulus * y₃) = y₃ := by have := Real.pi_ne_zero; have := hM.ne'; field_simp
      linarith
    linarith
  -- one multiple of the full turn
  obtain ⟨-, k2, k3, k4, -⟩ := N79_1RulWtr.edge_set S hD hm
  have x3e : x₃ ∈ N79_1RulWtr.edgeSet I D := harc₃.self_of_nhds
  obtain ⟨k, hk⟩ : ∃ k : ℤ, ∀ x : ℝ, 0 < x → (∀ᶠ ξ in 𝓝 x, D.chart (realPt ξ) ∈ E.trace) → Tendsto θ (𝓝[H] (x : ℂ)) (𝓝 (2 * π * k)) := by
    obtain ⟨k₃, hk₃⟩ := r₃.turn hθ
    rcases lt_trichotomy x₃ 0 with h0 | h0 | h0
    · refine ⟨k₃ + 1, fun x hx harc => ?_⟩
      obtain ⟨s, hs'⟩ := regE x harc
      have hlt := left x s harc.self_of_nhds hs'
      obtain ⟨j, j1, j2⟩ := order_turn ψd ψi ψm (h0.trans hx) r₃ hs' hlt.ne' hθ
      rw [ite_eq_right hlt.not_gt] at j2
      have := tendsto_nhds_unique hk₃ j1
      refine j2.trans_eq (congrArg 𝓝 ?_)
      push_cast; linear_combination -this
    · exact absurd (h0 ▸ x3e) k2
    · refine ⟨k₃, fun x hx harc => ?_⟩
      obtain ⟨s, hs'⟩ := regE x harc
      have hlt := left x s harc.self_of_nhds hs'
      have hxx : x < x₃ := by
        by_contra hn
        have near : ∀ᶠ t in 𝓝[>] x, D.chart (realPt t) ∈ E.trace := harc.filter_mono nhdsWithin_le_nhds
        obtain ⟨t, ht, hxt⟩ := (near.and self_mem_nhdsWithin).exists
        have hxt : x < t := hxt
        obtain ⟨a, ha, ea⟩ := k3 x₃ x3e h0 x (not_lt.1 hn)
        obtain ⟨b, hb', eb⟩ := k3 x₃ x3e h0 t ((not_lt.1 hn).trans hxt.le)
        have ha' : pt a ∈ E.trace := by rw [ea]; exact harc.self_of_nhds
        have hb'' : pt b ∈ E.trace := by rw [eb]; exact ht
        have hab : a = b := Complex.ext ((show a.re = _ from ha).trans (show b.re = _ from hb').symm) ((hY a ha' ha).trans (hY b hb'' hb').symm)
        have h14 : D.chart (realPt x) = D.chart (realPt t) := ea.symm.trans ((congrArg pt hab).trans eb)
        exact hxt.ne (Complex.ofReal_injective (OnePoint.coe_injective (N79_1Rul.chart_inj hm (real_mem x) (real_mem t) h14)))
      obtain ⟨j, j1, j2⟩ := order_turn ψd ψi ψm hxx hs' r₃ hlt.ne hθ
      rw [ite_eq_left hlt, add_zero] at j2
      rwa [tendsto_nhds_unique hk₃ j2]
  -- the turn
  have hθk := lift_turn hθ (-k)
  refine ⟨fun z => (θ z + fullTurn * ((-k : ℤ) : ℝ)) + α (ψ z), ⟨hθk.1.add (c3.1.comp ψd.continuousOn ψm), fun z hz => ?_⟩, E, .inl rfl, ⟨x₀, hx₀, harc₀⟩, Φ, α, hSC,
    fun x hx harc => ?_⟩
  · have e1 : deriv G z = deriv ψ z * deriv Φ (ψ z) := by
      have h1 := (c1.diffOn.differentiableAt (H_open'.mem_nhds (ψm hz))).hasDerivAt.comp z (ψd.differentiableAt (H_open'.mem_nhds hz)).hasDerivAt
      have h2 : Φ ∘ ψ =ᶠ[𝓝 z] G := by filter_upwards [H_open'.mem_nhds hz] with u hu using ψe u hu
      rw [mul_comm, ← h1.deriv, h2.deriv_eq]
    rw [e1]
    exact argOf_mul (hθk.2 z hz) (c3.2 _ (ψm hz))
  · have h1 := (hk x hx harc).add_const (fullTurn * ((-k : ℤ) : ℝ))
    refine (h1.congr fun z => ?_).trans_eq (congrArg 𝓝 ?_)
    · show _ = θ z + fullTurn * ((-k : ℤ) : ℝ) + α (ψ z) - α (ψ z); ring
    · unfold fullTurn; push_cast; ring

end IGBlueprint.Lib.N78_Mua

namespace IGBlueprint.E3

theorem chartTurn_terminal (I : AnnularCut) (hI : I.marked) (A : Curve) (second : Bool) (hA : HeldPath I A second)
    (D : Chamber) (hD : D ∈ I.disks A second) (hE : (closure D.U ∩ I.oneEdge).Nonempty) :
    ∃ τ, ChartTurn I (I.pieces A second).1 (I.pieces A second).2 D τ := by
  obtain ⟨f, g, e, e', s₀, s₀', H, Y, Y', ρ, σ, S⟩ := Lib.N78_Mua.seat_of hI hA
  exact Lib.N78_Mua.chart_turn hI hA (Lib.N78_Mhd.last_of S hD hE)

end IGBlueprint.E3
