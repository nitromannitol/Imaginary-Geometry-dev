import IGBlueprint.Lib.N78_MxmTot
import IGBlueprint.Lib.N78_MxsLow

/-!
# Node 78.1, `terminal_limit`

The words are those of `MeansFlowRoot.lean` (commit 8e0a8bb3a3db, l. 2406) of the other group. The points `g w` tend to one place `ξ` of the wall (after their half
proof, `TerminalLimit.lean`); it is not the entrance, since this is not on the outer edge. A real place is `total_lim` with `β = 0`, breaks of the word included. The leave is
`total_lim` with `β = -1/x₀`, where `x₀` is a place of the chart turn: in this coordinate the leave is the real point `x₀` and the place is `x₀/2`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Function
open scoped Real

namespace IGBlueprint.Lib.N78_Mxm

open IGBlueprint IGBlueprint.Lib.N78_Mhd IGBlueprint.Lib.N79_1RulHld IGBlueprint.Lib.N78_Mua
open IGBlueprint.E3 (HeldPath SideChart ChartTurn)
open IGBlueprint.Lib.N79_1Rul (IsLast)

variable {I : AnnularCut} {A : Curve} {second : Bool} {D : Chamber}

/-- A place of the wall on the positive side is before the edge. -/
theorem arc_before (hI : I.marked) (hA : HeldPath I A second) (hD : IsLast I A second D) {x₀ x : ℝ} (hx : 0 < x) (h : D.chart (realPt x) ∈ I.oneEdge)
    (harc : ∀ᶠ ξ in 𝓝 x₀, D.chart (realPt ξ) ∈ (I.pieces A second).1.trace) : x₀ < x := by
  have hm : D.marked := hD.1.2.1
  obtain ⟨B, o⟩ := id hA
  have up := (N78_Mto.last_facts hI o hD.1 ⟨_, N79_1Rul.leave_mem hm, hD.2⟩).2.1
  by_contra hn
  have hn := not_lt.1 hn
  obtain ⟨Y, hY⟩ := edge_one hI hA (E := (I.pieces A second).1) (.inl rfl)
  obtain ⟨ε, hε, h1⟩ := Metric.eventually_nhds_iff.1 harc
  have pts : ∀ t : ℝ, x₀ ≤ t → t < x₀ + ε → D.chart (realPt t) = pt (ed I.modulus Y) := fun t h2 h3 => by
    have h4 := up x (t / x) h ((one_le_div hx).2 (hn.trans h2))
    rw [div_mul_cancel₀ _ hx.ne'] at h4
    have h5 := h1 (y := t) (by rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith)
    obtain ⟨w, hw, e⟩ := h4
    have hw : w.re = I.modulus := hw
    rw [← e] at h5 ⊢
    exact congrArg pt (Complex.ext (by rw [ed_re]; simp [hw]) (by rw [ed_im]; simp [hY w h5 hw]))
  have h6 := N79_1Rul.chart_inj hm (N9_8.realPt_mem_closure_half x₀) (N9_8.realPt_mem_closure_half (x₀ + ε / 2))
    ((pts x₀ le_rfl (by linarith)).trans (pts (x₀ + ε / 2) (by linarith) (by linarith)).symm)
  have h7 : x₀ = x₀ + ε / 2 := Complex.ofReal_injective (pt_emb.injective h6)
  linarith

theorem mob_zero (z : ℂ) : mob 1 0 z = z := by simp [mob]

/-- The coordinate in which the leave is `x₀`, and its inverse. -/
theorem mob_back {b : ℝ} {z : ℂ} (hz : z ∈ H) : mob 1 (-b) (mob 1 b z) = z := by
  have h := den_ne (β := b) hz
  unfold mob
  have e : ((-b : ℝ) : ℂ) * (((1 : ℝ) : ℂ) * z / ((b : ℂ) * z + 1)) + 1 = 1 / ((b : ℂ) * z + 1) := by
    push_cast; field_simp; ring
  rw [e, div_div_eq_mul_div, div_one, Complex.ofReal_one, one_mul, one_mul, div_mul_cancel₀ _ h]

theorem mob_far {b : ℝ} (hb : 0 < b) : Tendsto (mob 1 b) (cocompact ℂ ⊓ 𝓟 H) (𝓝[H] ((1 / b : ℝ) : ℂ)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_inf_principal.2 (Eventually.of_forall fun z hz => mob_mem one_pos hz)⟩
  have h1 : Tendsto (fun z : ℂ => z⁻¹) (cocompact ℂ ⊓ 𝓟 H) (𝓝 0) := by
    refine (tendsto_inv₀_cobounded (α := ℂ)).mono_left ?_
    rw [Metric.cobounded_eq_cocompact]; exact inf_le_left
  have hb' : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hb.ne'
  have h2 := (h1.const_add (b : ℂ)).inv₀ (by simpa using hb')
  rw [add_zero, show (b : ℂ)⁻¹ = ((1 / b : ℝ) : ℂ) by push_cast; rw [one_div]] at h2
  refine h2.congr' (eventually_inf_principal.2 (Eventually.of_forall fun z hz => ?_))
  have hz0 : z ≠ 0 := fun h => by have h1 : 0 < z.im := hz; rw [h] at h1; simp at h1
  have h := den_ne (β := b) hz
  show ((b : ℂ) + z⁻¹)⁻¹ = mob 1 b z
  unfold mob
  rw [show (b : ℂ) + z⁻¹ = ((b : ℂ) * z + 1) / z by field_simp, inv_div]; simp

end IGBlueprint.Lib.N78_Mxm

namespace IGBlueprint.E3

open IGBlueprint.Lib IGBlueprint.Lib.N78_Mxm IGBlueprint.Lib.N79_1RulHld IGBlueprint.Lib.N78_Mhd IGBlueprint.Lib.N78_Mua

variable (p : PairParameters)

/-- The limit on the outer edge of the chamber formula, in the terminal chamber. -/
theorem terminal_limit (hp : p.good) (I : AnnularCut) (hI : I.marked) (A : Curve) (second : Bool)
    (hA : HeldPath I A second) (D : Chamber) (hD : D ∈ I.disks A second)
    (hE : (closure D.U ∩ I.oneEdge).Nonempty) (v : Word) (hv : I.terminalWord p second A D v) (τ : ℂ → ℝ)
    (hτ : ChartTurn I (I.pieces A second).1 (I.pieces A second).2 D τ) (y : ℝ)
    (hy : y - fullTurn * (⌊y / fullTurn⌋ : ℤ) ∉ I.rightBank.changes) (g : ℂ → ℂ)
    (hg : ∀ᶠ w in 𝓝[I.openStrip] ((I.modulus : ℂ) + y * Complex.I),
      g w ∈ QuantumZipper.H ∧ D.chart (pt (g w)) = pt w) :
    Tendsto (fun w => v.mean p.q (g w) + chi p.q * τ (g w) - (if second then p.d else 0))
      (𝓝[I.openStrip] ((I.modulus : ℂ) + y * Complex.I)) (𝓝 (I.rightHeight p y)) := by
  have hm : 0 < I.modulus := hI.2.2.2.1
  have hM : D.marked := hD.2.1
  obtain ⟨B, o⟩ := id hA
  obtain ⟨f, g', e, e', s₀, s₀', H₀, Y, Y', ρ, σ, S⟩ := seat_of hI hA
  have hL := last_of S hD hE
  have hb : D.chart '' half = D.U := (N79_1Rul.chart_strip hM).1.1.1.2.2.1.image_eq
  -- a half disc in the chamber
  obtain ⟨δ, hδ, hsub⟩ : ∃ δ > 0, pt '' Dsc I.modulus y δ ⊆ D.U := by
    obtain ⟨ε, hε, h1⟩ := Metric.mem_nhdsWithin_iff.1 hg
    refine ⟨min ε I.modulus, lt_min hε hm, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    have h2 : w ∈ I.openStrip := ⟨by
      have h3 := (Complex.abs_re_le_norm (w - ed I.modulus y)).trans_lt (by
        have := hw.1.trans_le (min_le_right _ _); rwa [dist_eq_norm] at this)
      rw [Complex.sub_re, ed_re] at h3
      simp at h3
      linarith [neg_abs_le (w.re - I.modulus)], hw.2⟩
    obtain ⟨h3, h4⟩ := h1 ⟨hw.1.trans_le (min_le_left _ _), h2⟩
    rw [← h4, ← hb]; exact ⟨_, ⟨_, h3, rfl⟩, rfl⟩
  have bot := I.edge_neBot hm y
  set l := 𝓝[I.openStrip] ((I.modulus : ℂ) + y * Complex.I) with hl
  -- the points converge to one place of the wall
  obtain ⟨ξ, ξK, ξp, ξlim⟩ : ∃ ξ ∈ closure half, D.chart ξ = pt (ed I.modulus y) ∧ Tendsto (fun w => pt (g w)) l (𝓝 ξ) := by
    have hK : IsCompact (closure half) := isClosed_closure.isCompact
    have h1 : Tendsto (fun w => D.chart (pt (g w))) l (𝓝 (pt (ed I.modulus y))) :=
      ((OnePoint.continuous_coe.tendsto _).mono_left nhdsWithin_le_nhds).congr' (hg.mono fun w hw => hw.2.symm)
    have inK : ∀ᶠ w in l, pt (g w) ∈ closure half := hg.mono fun w hw => subset_closure ⟨_, hw.1, rfl⟩
    have key : ∀ ζ ∈ closure half, MapClusterPt ζ l (fun w => pt (g w)) → D.chart ζ = pt (ed I.modulus y) := by
      intro ζ hζ hcl
      by_contra hne
      obtain ⟨U1, U2, hU1, hU2, a1, a2, hd⟩ := t2_separation hne
      obtain ⟨N, hNo, hNz, hNs⟩ := mem_nhdsWithin.1 ((N79_1Rul.chart_cont hM) ζ hζ (hU1.mem_nhds a1))
      obtain ⟨w, hwN, hwK, hw2⟩ := ((mapClusterPt_iff_frequently.1 hcl N (hNo.mem_nhds hNz)).and_eventually (inK.and (h1.eventually (hU2.mem_nhds a2)))).exists
      exact Set.disjoint_left.1 hd (hNs ⟨hwN, hwK⟩) hw2
    obtain ⟨ξ, ξK, ξcl⟩ := hK.exists_mapClusterPt (tendsto_principal.2 inK)
    exact ⟨ξ, ξK, key ξ ξK ξcl, hK.tendsto_nhds_of_unique_mapClusterPt inK fun ζ hζ hc =>
      N79_1Rul.chart_inj hM hζ ξK ((key ζ hζ hc).trans (key ξ ξK ξcl).symm)⟩
  have hedge : pt (ed I.modulus y) ∈ I.oneEdge := ⟨_, by show (ed I.modulus y).re = _; rw [ed_re]; simp, rfl⟩
  have hgH : ∀ᶠ w in l, g w ∈ H := hg.mono fun w hw => hw.1
  -- the data of the turn
  obtain ⟨h1, E, hEE, ⟨x₀, hx₀, harc⟩, Φ, α, hS, hall⟩ := hτ
  obtain rfl := N78_Mxs.sideLowerStep I hI A second hA D hD E hEE x₀ hx₀ harc
  have ht := hall x₀ hx₀ harc
  suffices h : Tendsto (fun w => v.mean p.q (g w) + chi p.q * τ (g w)) l (𝓝 (I.rightHeight p y + (if second then p.d else 0))) by
    have := h.sub_const (if second then p.d else 0)
    rwa [add_sub_cancel_right] at this
  by_cases hpole : ξ = pole
  · -- the leave
    subst hpole
    have e1 : 1 * (x₀ / 2) / (-(1 / x₀) * (x₀ / 2) + 1) = x₀ := by field_simp; norm_num
    have e2 : -(1 / x₀) * (x₀ / 2) + 1 = 1 / 2 := by field_simp; norm_num
    have k := total_lim (β := -(1 / x₀)) (x₀ := x₀ / 2) (x := x₀) hI hA hL hv h1 hS hy hδ hsub (half_pos hx₀) (by rw [e2]; norm_num)
      (by rw [e1]; exact harc) (by rw [e1]; exact ht) hx₀.ne' (half_lt_self hx₀).ne (by simp [hx₀])
      (by unfold Qp; rw [ite_eq_left (by field_simp; norm_num)]; exact ξp)
    have k1 : Tendsto g l (cocompact ℂ ⊓ 𝓟 H) := by
      refine tendsto_inf.2 ⟨?_, tendsto_principal.2 hgH⟩
      have := tendsto_comap_iff.2 ξlim
      exact (this.mono_right (le_of_eq ((OnePoint.comap_coe_nhds_infty (X := ℂ)).trans coclosedCompact_eq_cocompact)))
    have k2 := (mob_far (one_div_pos.2 hx₀)).comp k1
    rw [one_div_one_div] at k2
    refine (k.comp k2).congr' (hgH.mono fun w hw => ?_)
    show v.mean p.q (mob 1 (-(1 / x₀)) (mob 1 (1 / x₀) (g w))) + _ * τ (mob 1 (-(1 / x₀)) (mob 1 (1 / x₀) (g w))) = _
    rw [mob_back hw]
  · -- a real place
    obtain ⟨z, rfl⟩ := exists_pt hpole
    have hz : 0 ≤ z.im := N59_2Fin.closure_half_im ξK
    have hz0 : z.im = 0 := by
      refine le_antisymm (not_lt.1 fun h => ?_) hz
      have h2 : pt (ed I.modulus y) ∈ D.U := by rw [← ξp, ← hb]; exact ⟨_, ⟨z, h, rfl⟩, rfl⟩
      obtain ⟨⟨c, -, hc⟩, -⟩ := hD
      obtain ⟨⟨u, hu, e3⟩, -⟩ := connectedComponentIn_subset _ _ (hc ▸ h2)
      have h3 : u.re < I.modulus := hu.2
      rw [pt_emb.injective e3, ed_re] at h3; simp at h3
    obtain ⟨x, rfl⟩ : ∃ x : ℝ, z = x := ⟨z.re, Complex.ext (by simp) (by simpa using hz0)⟩
    have hx : x ≠ 0 := by
      rintro rfl
      refine (S.last_spec hL).2.2 ?_
      rw [← N79_1Rul.chart_zero hM, show pt 0 = pt ((0 : ℝ) : ℂ) by simp, ξp]; exact hedge
    have hiff : x₀ < x ↔ 0 < x := ⟨fun h => hx₀.trans h, fun h => arc_before hI hA hL h (by show D.chart (pt (x : ℂ)) ∈ _; rw [ξp]; exact hedge) harc⟩
    have e1 : 1 * x₀ / (0 * x₀ + 1) = x₀ := by simp
    have k := total_lim (β := 0) (x₀ := x₀) (x := x) hI hA hL hv h1 hS hy hδ hsub hx₀ (by simp)
      (by rw [e1]; exact harc) (by rw [e1]; exact ht) hx (fun h => by
        have := hiff.2 (h ▸ hx₀); exact this.ne h) hiff
      (by unfold Qp; rw [ite_eq_right (by simp), show 1 * x / (0 * x + 1) = x by simp]; exact ξp)
    have k1 : Tendsto g l (𝓝[H] (x : ℂ)) := tendsto_nhdsWithin_iff.2 ⟨(OnePoint.isOpenEmbedding_coe (X := ℂ)).tendsto_nhds_iff.2 ξlim, hgH⟩
    refine (k.comp k1).congr fun w => ?_
    show v.mean p.q (mob 1 0 (g w)) + _ * τ (mob 1 0 (g w)) = _
    rw [mob_zero]

end IGBlueprint.E3
