import IGBlueprint.Lib.N78_MueSec
import IGBlueprint.Lib.N78_MuaSch
import IGBlueprint.Lib.N78_MuaRch
import IGBlueprint.Lib.N77_4FinCht

/-!
# Node 78.1, `pair_agree_boundary`: every chamber has a turn from the secants, and it is the turn of the side chart

`secant_core`: every chamber of a held path has a `SecantTurn`; it fits the walls (79.1) and, if the lower lift lets the chamber reach the outer edge, it is the
`ChartTurn`. There is only one (`N78_MytSec.secant_unique`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N78_Mue

open IGBlueprint IGBlueprint.E3 N29_1 N29_2 N29_5Fin N79_1RulHld N79_1RulWal
open IGBlueprint.Lib.N79_1Cross (ext)
open IGBlueprint.Lib.N78_Mua (Reg H_open' real_cl real_bot om side_chart)
open Function (invFunOn)

variable {I : AnnularCut} {A : Curve} {second : Bool} {D : Chamber}
variable {l l' : ℝ → ℂ} {φ φ' : ℝ → ℝ} {e e' s₀ s₀' h₀ Y Y' : ℝ}

theorem row_diag {T : ℂ → ℂ → ℝ} {z : ℂ} {c : ℝ} (h : Tendsto (Function.uncurry T) (𝓝[{w | w.1 ≠ w.2}] (z,z)) (𝓝 c)) : Tendsto (T z) (𝓝[≠] z) (𝓝 c) := by
  refine h.comp (f := fun w : ℂ => (z, w)) (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
  · exact ((continuous_const.prodMk continuous_id).tendsto z).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with w hw using Ne.symm hw

/-- **The side chart of a chamber which reaches the outer edge gives the turn on the diagonal.** -/
theorem chart_of_reach (X : Set2 I A second l l' φ φ' e e' s₀ s₀' h₀ Y Y') (hD : D ∈ I.disks A second) (P : Plane I D (localCoord D.chart) l l')
    {T : ℂ → ℂ → ℝ} (hT : PairLift (closure H) (localCoord D.chart) T) {Fh : ℝ → ℂ} {ρ : ℝ → ℝ} {T₁ h a a' : ℝ}
    (XF : N79_1RulWal.Fin (dev l s₀ h₀) Fh (2 - s₀) T₁ I.modulus Y h) (L : Flank .right (localCoord D.chart) Fh a a' T ρ)
    (up : ∀ z ∈ H, localCoord D.chart z ∈ upSet Fh) (hYh : Y ≤ h) {τ : ℂ → ℝ} (hτ : Lift H (localCoord D.chart) τ)
    (hk : ∀ z ∈ H, Tendsto (Function.uncurry T) (𝓝[{w | w.1 ≠ w.2}] (z,z)) (𝓝 (τ z))) {x₀ : ℝ} (hx₀ : 0 < x₀)
    (harc : ∀ᶠ ξ in 𝓝 x₀, D.chart (realPt ξ) ∈ (I.pieces A second).1.trace) {y : ℝ} (hy : pt ((I.modulus : ℂ) + y * Complex.I) ∉ (I.pieces A second).1.trace)
    (hcl : (I.modulus : ℂ) + y * Complex.I ∈ closure (connectedComponentIn (I.openStrip \ pt ⁻¹' (I.pieces A second).1.trace) (localCoord D.chart Complex.I))) :
    ChartTurn I (I.pieces A second).1 (I.pieces A second).2 D τ := by
  set f := localCoord D.chart with hf
  set E := (I.pieces A second).1 with hE
  have Dt := duet_of X.P
  have M0 : 0 < I.modulus := X.P.X.wide
  have HF := Dt.sF
  have hFT : dev l s₀ h₀ (2 - s₀) = (I.modulus : ℂ) + (Y : ℂ) * Complex.I := by rw [HF.right _ le_rfl]; simp
  have edge : ∀ w : ℂ, pt w ∈ E.trace → w.re = I.modulus → w.im = Y := fun w hw hre => by
    obtain ⟨⟨t, rfl⟩, -⟩ := (X.P.B.mem w).1 hw
    rw [HF.edge hre]; exact HF.im_right le_rfl
  have hrange : E.trace ⊆ range pt := fun q hq => by
    obtain ⟨z, rfl⟩ := exists_pt fun h => X.P.B.pole (h ▸ hq); exact ⟨z, rfl⟩
  have hc : IsCompact (pt ⁻¹' E.trace) := (pt_emb.isInducing.isCompact_preimage_iff hrange).2 (N77_4Cht.trace_compact E)
  have hcon : IsPreconnected (pt ⁻¹' E.trace) := by
    rw [← preconn_pt, image_preimage_eq_of_subset hrange]; exact (N77_4Cht.trace_connected E).isPreconnected
  have hb : ∃ w : ℂ, pt w ∈ E.trace ∧ w.re = 0 := ⟨(h₀ : ℂ) * Complex.I, by rw [← X.start]; exact ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩, by simp⟩
  set Ω := connectedComponentIn (I.openStrip \ pt ⁻¹' E.trace) (f Complex.I) with hΩ
  have Ωs : ∀ w ∈ Ω, w.re ∈ Ioo 0 I.modulus ∧ pt w ∉ E.trace := fun w hw => by
    have := connectedComponentIn_subset _ _ hw
    exact ⟨this.1, this.2⟩
  have fΩ : MapsTo f H Ω := fun z hz => E3.Piece.chart_mem I A second D hD z hz
  have off : ∀ w ∈ Ω, w ∉ range Fh := fun w hw h' => by
    obtain ⟨h1, h2⟩ := Ωs w hw
    obtain ⟨t, -, h3, -⟩ := XF.mem_old h' h1.2
    exact h2 ((X.P.B.mem w).2 ⟨⟨t, h3⟩, Ioo_subset_Icc_self h1⟩)
  have Ωup : Ω ⊆ upSet Fh := stay_up XF.proper isPreconnected_connectedComponentIn off (fΩ I_mem) (up _ I_mem)
  -- the place on the edge is above the end of the lower lift
  have hYy : Y < y := by
    by_contra h1
    have h2 : y < Y := lt_of_le_of_ne (not_lt.1 h1) fun h2 => hy ((X.P.B.mem _).2 ⟨⟨2 - s₀, by rw [hFT, h2]⟩, by simpa using M0.le⟩)
    have h3 : (I.modulus : ℂ) + y * Complex.I ∈ downSet Fh := ray_down XF.proper fun t ht => by
      have h4 := XF.mem_edge HF ⟨t, rfl⟩ (by rw [ht]; simp)
      rw [uIcc_of_le hYh] at h4
      have : ((I.modulus : ℂ) + y * Complex.I).im = y := by simp
      rw [this]; exact h2.trans_le h4.1
    obtain ⟨-, hDo, hdis, -, -⟩ := XF.proper.sides
    obtain ⟨w, hw, hw'⟩ := mem_closure_iff.1 hcl _ hDo h3
    exact disjoint_left.1 hdis (Ωup hw') hw
  have hΩ0 := Ωs _ (fΩ I_mem)
  obtain ⟨g, α, hSC, -⟩ := side_chart M0 hc hcon (fun w hw => ((X.P.B.mem w).1 hw).2) hb (fun w hw hre => (edge w hw hre).le) hΩ0.1 hΩ0.2 hYy hcl
  set Φ : ℂ → ℂ := fun z => om I.modulus (g z) with hΦd
  obtain ⟨hΦ, hinf, hα, -, -⟩ := id hSC
  refine ⟨hτ, E, .inl rfl, ⟨x₀, hx₀, harc⟩, Φ, α, hSC, fun x hx hxa => ?_⟩
  have arc : ∀ᶠ t : ℝ in 𝓝 x, f t ∉ Ω := hxa.mono fun t ht h' => by
    refine (Ωs _ h').2 ?_
    rw [← P.val _ (N79_1RulWal.real_cl t)]; exact ht
  obtain ⟨⟨ψd, ψm, ψe⟩, p₀, hψ⟩ := line_reg hΦ hinf P.diff P.cont fΩ arc
  set ψ : ℂ → ℂ := fun z => invFunOn Φ H (f z) with hψd
  have hθ : ContinuousOn (fun z => τ z - α (ψ z)) H ∧ ∀ z ∈ H, ArgOf (τ z - α (ψ z)) (deriv ψ z) := by
    refine ⟨hτ.1.sub (hα.1.comp ψd.continuousOn ψm), fun z hz => ?_⟩
    have h1 := (hΦ.diffOn.differentiableAt (H_open'.mem_nhds (ψm hz))).hasDerivAt.comp z (ψd.differentiableAt (H_open'.mem_nhds hz)).hasDerivAt
    have h2 : Φ ∘ ψ =ᶠ[𝓝 z] f := by filter_upwards [H_open'.mem_nhds hz] with u hu using ψe u hu
    have h3 : deriv f z = deriv Φ (ψ z) * deriv ψ z := by rw [← h2.deriv_eq, h1.deriv]
    have h4 := argOf_div (hτ.2 z hz) (hα.2 _ (ψm hz))
    rwa [h3, mul_div_cancel_left₀ _ (hα.2 _ (ψm hz)).1] at h4
  obtain ⟨m, hm⟩ := hψ.turn hθ
  have hm0 : m = 0 := disk_zero X hD P hT XF L up (τ := fun z => τ z - fullTurn * m) (k := m) (fun z hz => by simpa using hk z hz) hx hxa hSC (by
    have := hm.sub_const (fullTurn * (m : ℝ))
    rw [show 2 * π * (m : ℝ) - fullTurn * m = 0 by unfold fullTurn; ring] at this
    exact this.congr fun z => by show τ z - α (ψ z) - _ = τ z - _ - α (ψ z); ring)
  rw [hm0, Int.cast_zero, mul_zero] at hm; exact hm

/-- Two points of the positive side on the lower lift. -/
theorem two_points (X : Set2 I A second l l' φ φ' e e' s₀ s₀' h₀ Y Y') (P : Plane I D (localCoord D.chart) l l')
    {T : ℂ → ℂ → ℝ} {Fh : ℝ → ℂ} {ρ : ℝ → ℝ} {T₁ h a a' : ℝ} (XF : N79_1RulWal.Fin (dev l s₀ h₀) Fh (2 - s₀) T₁ I.modulus Y h)
    (L : Flank .right (localCoord D.chart) Fh a a' T ρ) (ha : a < 2 - s₀) :
    ∃ x y : ℝ, 0 < x ∧ x < y ∧ ∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1, D.chart (realPt x) = (I.pieces A second).1.run s ∧
      D.chart (realPt y) = (I.pieces A second).1.run t := by
  have h1 : ∀ᶠ x in 𝓝[Ici 0] (0 : ℝ), ρ x < 2 - s₀ := by
    have := L.run.cont 0 (mem_Ici.2 le_rfl)
    unfold ContinuousWithinAt at this
    rw [L.run.zero] at this
    exact this.eventually (gt_mem_nhds ha)
  have h2 : ∀ᶠ x in 𝓝[>] (0 : ℝ), ρ x < 2 - s₀ := h1.filter_mono (nhdsWithin_mono _ Ioi_subset_Ici_self)
  obtain ⟨y, hy, hy0⟩ := (h2.and self_mem_nhdsWithin).exists
  have hy0 : 0 < y := hy0
  have key : ∀ x : ℝ, 0 < x → x ≤ y → ∃ s ∈ Icc (0 : ℝ) 1, D.chart (realPt x) = (I.pieces A second).1.run s := fun x hx hxy => by
    have hr : x ∈ Side.ray .right := by simpa [Side.ray, Side.sign] using hx
    have h3 : ρ x < 2 - s₀ := (L.run.mono.monotoneOn (mem_Ici.2 hx.le) (mem_Ici.2 hy0.le) hxy).trans_lt hy
    have h4 := L.eq hr
    rw [abs_of_pos hx, XF.early _ h3.le] at h4
    have h5 : (localCoord D.chart (x : ℂ)).re ∈ Icc 0 I.modulus := by
      have hcl : closure H ⊆ closure H := subset_rfl
      have h6 : MapsTo (localCoord D.chart) (closure H) (closure {w : ℂ | w.re ∈ Ioo 0 I.modulus}) :=
        MapsTo.closure_of_continuousOn (fun z hz => P.strip z hz) P.cont
      have h7 : closure {w : ℂ | w.re ∈ Ioo 0 I.modulus} ⊆ {w : ℂ | w.re ∈ Icc 0 I.modulus} :=
        closure_minimal (fun w hw => Ioo_subset_Icc_self hw) (isClosed_Icc.preimage Complex.continuous_re)
      exact h7 (h6 (N79_1RulWal.real_cl x))
    obtain ⟨s, hs, e1⟩ := (X.P.B.mem _).2 ⟨⟨_, h4⟩, h5⟩
    exact ⟨s, hs, by rw [e1]; exact P.val _ (N79_1RulWal.real_cl x)⟩
  obtain ⟨s, hs, e1⟩ := key (y / 2) (by linarith) (by linarith)
  obtain ⟨t, ht, e2⟩ := key y hy0 le_rfl
  exact ⟨y / 2, y, by linarith, by linarith, s, hs, t, ht, e1, e2⟩

/-- **Every chamber has a turn from the secants**; it fits the walls and is the turn of the side chart if there is one. -/
theorem secant_set (hI : I.marked) (X : Set2 I A second l l' φ φ' e e' s₀ s₀' h₀ Y Y') (hB : (I.pieces A second).1.Simple) (hD : D ∈ I.disks A second)
    (hlow : ∀ E : Curve, (E = (I.pieces A second).1 ∨ E = (I.pieces A second).2) → ∀ x : ℝ, 0 < x →
      (∀ᶠ ξ in 𝓝 x, D.chart (realPt ξ) ∈ E.trace) → E = (I.pieces A second).1) :
    (∃ τ, SecantTurn I (I.pieces A second).1 D τ ∧ FitsWalls I A second D τ ∧
      (SideReached I (I.pieces A second).1 (I.pieces A second).2 D → ChartTurn I (I.pieces A second).1 (I.pieces A second).2 D τ)) ∧
    ∃ x y : ℝ, 0 < x ∧ x < y ∧ ∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1, s < t ∧ D.chart (realPt x) = (I.pieces A second).1.run s ∧
      D.chart (realPt y) = (I.pieces A second).1.run t := by
  obtain ⟨T, P, hT, S, Fh, ρ, T₁, h, a, a', XF, L, up, hYh, ha⟩ := halves_low X hD
  have Dt := duet_of X.P
  have s1 := X.P.X.s1
  have PB : Arm (I.pieces A second).1 h₀ I.modulus Y := arm_low Dt.sF Dt.lF (by linarith) X.P.X.wide X.P.B hB X.start
  have hTH : PairLift H (localCoord D.chart) T := N27_3Fin.pairLift_mono hT (subset_closure (s := H))
  obtain ⟨τ, hτ, hlim⟩ := diag_lift P.diff (P.inj.mono subset_closure) hTH
  have sl : ∀ x y : ℝ, 0 < x → x < y → ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, D.chart (realPt x) = (I.pieces A second).1.run s →
      D.chart (realPt y) = (I.pieces A second).1.run t → s < t ∧ logSecants univ (I.extendedLine (I.pieces A second).1).pos s t = T x y := by
    intro x y hx hxy s hs t ht e1 e2
    have hxr : x ∈ Side.ray .right := by simpa [Side.ray, Side.sign] using hx
    have hyr : y ∈ Side.ray .right := by simpa [Side.ray, Side.sign] using hx.trans hxy
    have ab : |x| < |y| := by rwa [abs_of_pos hx, abs_of_pos (hx.trans hxy)]
    have v1 := (P.val _ (N79_1RulWal.real_cl x)).symm.trans e1
    have v2 := (P.val _ (N79_1RulWal.real_cl y)).symm.trans e2
    rw [← L.eq hxr] at v1
    rw [← L.eq hyr] at v2
    obtain ⟨h0, h1⟩ := sec_low PB Dt.sF Dt.lF X.P.B XF hs ht (L.mono ab) v1.symm v2.symm
    refine ⟨h0, ?_⟩
    have h2 := L.sec x hxr y hyr ab
    rw [show (I.extendedLine (I.pieces A second).1).pos = ext (I.pieces A second).1 from rfl, h1, h2]
    simp [Side.select]
  refine ⟨⟨τ, ⟨hτ, T, hT, fun z hz => row_diag (hlim z hz), fun x y hx hxy s hs t ht e1 e2 => (sl x y hx hxy s hs t ht e1 e2).2⟩,
    ⟨T, wall_diag hI X hD P hT S hlim⟩, fun hR => ?_⟩, ?_⟩
  · obtain ⟨E, hE, ⟨x, hx, harc⟩, y, hy, hcl⟩ := hR
    obtain rfl := hlow E hE x hx harc
    exact chart_of_reach X hD P hT XF L up hYh hτ hlim hx harc hy hcl
  · obtain ⟨x, y, hx, hxy, s, hs, t, ht, e1, e2⟩ := two_points X P XF L ha
    exact ⟨x, y, hx, hxy, s, hs, t, ht, (sl x y hx hxy s hs t ht e1 e2).1, e1, e2⟩

/-- `secant_set` for a held path. -/
theorem secant_core (hI : I.marked) (hA : HeldPath I A second) (hD : D ∈ I.disks A second) :
    (∃ τ, SecantTurn I (I.pieces A second).1 D τ ∧ FitsWalls I A second D τ ∧
      (SideReached I (I.pieces A second).1 (I.pieces A second).2 D → ChartTurn I (I.pieces A second).1 (I.pieces A second).2 D τ)) ∧
    ∃ x y : ℝ, 0 < x ∧ x < y ∧ ∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1, s < t ∧ D.chart (realPt x) = (I.pieces A second).1.run s ∧
      D.chart (realPt y) = (I.pieces A second).1.run t := by
  have hlow := fun E hE x hx harc => N78_Mxs.sideLowerStep I hI A second hA D hD E hE x hx harc
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, S⟩ := N78_Mua.seat_of hI hA
  obtain ⟨B, o⟩ := hA
  obtain ⟨hs, hT, ⟨y, P⟩, -⟩ := N78_Mhd.exists_seat hI o
  cases second
  · obtain ⟨φ, φ', s₀, s₀', X⟩ := set_second hs P hT
    exact secant_set hI X S.simple hD hlow
  · obtain ⟨φ, φ', X⟩ := set_first hs P hT
    exact secant_set hI X S.simple hD hlow

end IGBlueprint.Lib.N78_Mue
