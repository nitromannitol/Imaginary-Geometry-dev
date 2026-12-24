import IGBlueprint.Lib.N78_MueSid
import IGBlueprint.Lib.N78_MueReg
import IGBlueprint.Lib.N78_MueTrn
import IGBlueprint.Lib.N78_MxsLow
import IGBlueprint.Lib.N78_MuaSidA

/-!
# Node 78.1, `pair_agree_boundary`: `ChartFitStep` is proved

`disk_zero`: a turn read from a side chart along the lower line is the diagonal of the turn `T` of 79.1 whose values on the walls are the secants. `halves_low`,
`wall_zero` are `halves`, `wall_one` of `N79_1RulWalTop` with the lower line named and with the multiple of `2π` found.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N78_Mue

open IGBlueprint IGBlueprint.E3 N29_1 N29_2 N29_5Fin N79_1RulHld N79_1RulWal
open IGBlueprint.Lib.N79_1Rul (rail baseRange Fits IsFirst)
open Function (invFunOn)

variable {I : AnnularCut} {A : Curve} {second : Bool} {D : Chamber}
variable {l l' : ℝ → ℂ} {φ φ' : ℝ → ℝ} {e e' s₀ s₀' h₀ Y Y' : ℝ}

/-- `N79_1RulWal.halves` with the lower line named: `Fh` is the lower line continued along the edge. -/
theorem halves_low (X : Set2 I A second l l' φ φ' e e' s₀ s₀' h₀ Y Y') (hD : D ∈ I.disks A second) :
    ∃ (T : ℂ → ℂ → ℝ), Plane I D (localCoord D.chart) l l' ∧ PairLift (closure H) (localCoord D.chart) T ∧
      (∀ s : Side, ∃ (m G : ℝ → ℂ) (ψ ρ : ℝ → ℝ) (c r₀ T₁ y h a a' : ℝ),
        Half2 I A second D (localCoord D.chart) T s m G ψ ρ c r₀ h₀ T₁ y h a a') ∧
      ∃ (Fh : ℝ → ℂ) (ρ : ℝ → ℝ) (T₁ h a a' : ℝ), Fin (dev l s₀ h₀) Fh (2 - s₀) T₁ I.modulus Y h ∧ Flank .right (localCoord D.chart) Fh a a' T ρ ∧
        (∀ z ∈ H, localCoord D.chart z ∈ upSet Fh) ∧ Y ≤ h ∧ a < 2 - s₀ := by
  obtain ⟨Fh, Kh, T₁, T₁', h, h', a, a', b, b', P, a0, b0, hen, hab, G⟩ := chart_good X hD
  obtain ⟨T, τ, σ, hT, L, L'⟩ := G.W.flanks P.diff G.dis
  have Q := X.P.X
  have Dt := duet_of X.P
  obtain ⟨caT, cbT⟩ := Dt.contact hab
  have B1 := lt_one Q.s1 Q.wide Q.D.re0 Q.right
  have B2 := lt_one Q.s1' Q.wide Q.D'.re0 Q.right'
  have one : ∀ t ≤ 1, Fh t = dev l s₀ h₀ t ∧ Kh t = dev l' s₀' h₀ t := fun t ht =>
    ⟨G.X.early t (by linarith), G.X'.early t (by linarith)⟩
  have ends : second = false → (a = 0 ∧ 1 < a' ∨ 1 < a) ∧ (b = 0 ∧ 1 < b' ∨ 1 < b) := fun hs => by
    subst hs
    rcases X.contact a0 b0 hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · have p1 : 0 < a' := ha ▸ G.W.haa
      have p2 : 0 < b' := hb ▸ G.W.hbb
      have top := G.W.top
      have key : 1 < a' ∧ 1 < b' := by
        have both : a' < 2 - s₀ → b' < 2 - s₀' → 1 < a' ∧ 1 < b' := fun q1 q2 => by
          rw [G.X.early _ q1.le, G.X'.early _ q2.le] at top
          rcases X.contact p1.le p2.le top with h | h
          · exact absurd h.1 p1.ne'
          · exact h
        rcases lt_or_ge a' (2 - s₀) with q1 | q1 <;> rcases lt_or_ge b' (2 - s₀') with q2 | q2
        · exact both q1 q2
        · have h1 := G.X'.re_ge q2
          have h2 := Dt.sF.re _ q1
          rw [← G.X.early _ q1.le, top] at h2
          linarith
        · have h1 := G.X.re_ge q1
          have h2 := Dt.sK.re _ q2
          rw [← G.X'.early _ q2.le, ← top] at h2
          linarith
        · exact ⟨by linarith, by linarith⟩
      exact ⟨Or.inl ⟨ha, key.1⟩, Or.inl ⟨hb, key.2⟩⟩
    · exact ⟨Or.inr ha, Or.inr hb⟩
  refine ⟨T, P, hT, fun s => ?_, Fh, τ, T₁, h, a, a', G.X, L, G.W.up, G.low, caT⟩
  cases s
  · exact ⟨l', Kh, φ', σ, e', s₀', T₁', Y', h', b, b', ⟨⟨Q.D', X.joint', Dt.sK, G.X', X.rep', B2, Q.re'⟩, L', b0, G.hb, Q.lt', G.high,
      fun y hy => X.base' hy, by rw [hen, hab, G.X'.early b cbT.le], X.height, fun hs => (X.near hs).2, fun hs => (ends hs).2⟩⟩
  · exact ⟨l, Fh, φ, τ, e, s₀, T₁, Y, h, a, a', ⟨⟨Q.D, X.joint, Dt.sF, G.X, X.rep, B1, Q.re⟩, L, a0, G.ha, Q.lt, G.low,
      fun y hy => X.base hy, by rw [hen, G.X.early a caT.le], X.height, fun hs => (X.near hs).1, fun hs => (ends hs).1⟩⟩

/-- The continued line runs in the strip. -/
theorem lane_of {F Fh : ℝ → ℂ} {T T₁ M Y h h₀ : ℝ} (hF : Side1 F T M Y) (hl : ∀ t ≤ 0, F t = (t : ℂ) + (h₀ : ℂ) * Complex.I) (X : N79_1RulWal.Fin F Fh T T₁ M Y h) :
    ∃ C, Lane Fh M h C T₁ := by
  obtain ⟨C, hC⟩ := im_bdd hF hl
  refine ⟨|C| + |Y| + |h|, X.proper, X.late, fun t ht => ?_, fun t ht => ?_⟩
  · by_contra h1
    have h1 := not_lt.1 h1
    rcases le_total t T with h2 | h2
    · rw [X.early t h2] at ht
      rcases h2.eq_or_lt with h3 | h3
      · have := hF.re_right h3.ge; rw [h3] at ht this; linarith
      · linarith [hF.re t h3]
    · linarith [X.re t ⟨h2, h1⟩]
  · rcases le_total t T with h2 | h2
    · rw [X.early t h2] at ht ⊢
      have h3 : (F t).re ≤ M := by
        rcases h2.eq_or_lt with h3 | h3
        · have := hF.re_right h3.ge; rw [h3] at this ⊢; linarith
        · exact (hF.re t h3).le
      linarith [hC t ⟨ht, h3⟩, le_abs_self C, abs_nonneg Y, abs_nonneg h]
    · have h5 : (Fh t).im ∈ uIcc Y h := by
        rcases le_total t T₁ with h3 | h3
        · exact X.im t ⟨h2, h3⟩
        · rw [X.late t h3]; simp
      have h6 : |(Fh t).im| ≤ |Y| + |h| := by
        rcases le_total Y h with h7 | h7
        · rw [uIcc_of_le h7] at h5
          rw [abs_le]; constructor <;> linarith [h5.1, h5.2, neg_abs_le Y, le_abs_self h, abs_nonneg Y, abs_nonneg h]
        · rw [uIcc_of_ge h7] at h5
          rw [abs_le]; constructor <;> linarith [h5.1, h5.2, neg_abs_le h, le_abs_self Y, abs_nonneg Y, abs_nonneg h]
      linarith [abs_nonneg C]

/-- **The multiple of `2π` is 0.** -/
theorem disk_zero (X : Set2 I A second l l' φ φ' e e' s₀ s₀' h₀ Y Y') (hD : D ∈ I.disks A second) (P : Plane I D (localCoord D.chart) l l')
    {T : ℂ → ℂ → ℝ} (hT : PairLift (closure H) (localCoord D.chart) T) {Fh : ℝ → ℂ} {ρ : ℝ → ℝ} {T₁ h a a' : ℝ}
    (XF : N79_1RulWal.Fin (dev l s₀ h₀) Fh (2 - s₀) T₁ I.modulus Y h) (L : Flank .right (localCoord D.chart) Fh a a' T ρ)
    (up : ∀ z ∈ H, localCoord D.chart z ∈ upSet Fh) {τ : ℂ → ℝ} {k : ℤ}
    (hk : ∀ z ∈ H, Tendsto (Function.uncurry T) (𝓝[{w | w.1 ≠ w.2}] (z,z)) (𝓝 (τ z + fullTurn * k))) {x₀ : ℝ} (hx₀ : 0 < x₀)
    (harc : ∀ᶠ ξ in 𝓝 x₀, D.chart (realPt ξ) ∈ (I.pieces A second).1.trace) {Φ : ℂ → ℂ} {α : ℂ → ℝ}
    (hS : SideChart I (I.pieces A second).1 (localCoord D.chart Complex.I) Φ α)
    (hτ : Tendsto (fun ζ => τ ζ - α (invFunOn Φ H (localCoord D.chart ζ))) (𝓝[H] (x₀ : ℂ)) (𝓝 0)) : k = 0 := by
  set f := localCoord D.chart with hf
  set E := (I.pieces A second).1 with hE
  have Dt := duet_of X.P
  have M0 : 0 < I.modulus := X.P.X.wide
  obtain ⟨C, hL⟩ := lane_of Dt.sF Dt.lF XF
  obtain ⟨hΦ, hinf, hα, ⟨q₀, y₀, hy, hq⟩, hall⟩ := hS
  set Ω := connectedComponentIn (I.openStrip \ pt ⁻¹' E.trace) (f Complex.I) with hΩ
  have Ωs : ∀ w ∈ Ω, w.re ∈ Ioo 0 I.modulus ∧ pt w ∉ E.trace := fun w hw => by
    have := connectedComponentIn_subset _ _ hw
    exact ⟨this.1, this.2⟩
  have fΩ : MapsTo f H Ω := fun z hz => E3.Piece.chart_mem I A second D hD z hz
  have off : ∀ w ∈ Ω, w ∉ range Fh := fun w hw h' => by
    obtain ⟨h1, h2⟩ := Ωs w hw
    obtain ⟨t, -, h3, -⟩ := XF.mem_old h' h1.2
    exact h2 ((X.P.B.mem w).2 ⟨⟨t, h3⟩, Ioo_subset_Icc_self h1⟩)
  have Ωup : Ω ⊆ upSet Fh := stay_up hL.proper isPreconnected_connectedComponentIn off (fΩ I_mem) (up _ I_mem)
  have hin : ∀ w ∈ H, Φ w ∈ Ω := fun w hw => hΦ.image_eq ▸ mem_image_of_mem Φ hw
  have hEc : IsClosed (pt ⁻¹' E.trace) := (E3.Piece.trace_closed E).preimage pt_emb.continuous
  have hg := edge_reg hEc M0 (w₀ := f Complex.I) (Φ := Φ) hΦ hy hq
  have arc : ∀ᶠ t : ℝ in 𝓝 x₀, f t ∉ Ω := harc.mono fun t ht h' => by
    refine (Ωs _ h').2 ?_
    rw [← P.val _ (N79_1RulWal.real_cl t)]; exact ht
  obtain ⟨⟨ψd, ψm, ψe⟩, p₀, hψ⟩ := line_reg hΦ hinf P.diff P.cont fΩ arc
  have x0r : x₀ ∈ Side.ray .right := by simpa [Side.ray, Side.sign] using hx₀
  have x1r : x₀ + 1 ∈ Side.ray .right := by simpa [Side.ray, Side.sign] using (by linarith : 0 < x₀ + 1)
  have ab : |x₀| < |x₀ + 1| := by rw [abs_of_pos hx₀, abs_of_pos (by linarith)]; linarith
  have hsec := L.sec x₀ x0r (x₀ + 1) x1r ab
  refine side_zero (x₀ := x₀) (x₁ := x₀ + 1) (β := fun z => τ z + fullTurn * k) (α := α) (ψ := fun z => invFunOn Φ H (f z)) hL P.diff P.cont (P.inj.mono subset_closure) hT
    (fun z hz => ?_) hΦ.diffOn hΦ.injOn hinf hα (fun w hw => ⟨Ωup (hin w hw), (Ωs _ (hin w hw)).1⟩) ψd ψm ψe hg (hall q₀ y₀ hy hq) hψ ?_ (by linarith) (L.mono ab)
    (L.eq x0r).symm (L.eq x1r).symm (by simpa [Side.select] using hsec)
  · refine (hk z hz).comp (f := fun w : ℂ => (z, w)) (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · exact ((continuous_const.prodMk continuous_id).tendsto z).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with w hw using Ne.symm hw
  · have := hτ.add_const (fullTurn * (k : ℝ))
    rw [zero_add] at this
    exact this.congr fun z => by ring

/-- `N79_1RulWal.wall_one` with the turn on the diagonal: it fits. -/
theorem wall_diag (hI : I.marked) (X : Set2 I A second l l' φ φ' e e' s₀ s₀' h₀ Y Y') (hD : D ∈ I.disks A second) (P : Plane I D (localCoord D.chart) l l')
    {T : ℂ → ℂ → ℝ} (hT : PairLift (closure H) (localCoord D.chart) T) (S : ∀ s : Side, ∃ (m G : ℝ → ℂ) (ψ ρ : ℝ → ℝ) (c r₀ T₁ y h a a' : ℝ),
        Half2 I A second D (localCoord D.chart) T s m G ψ ρ c r₀ h₀ T₁ y h a a') {a : ℂ → ℝ}
    (hlim : ∀ z ∈ H, Tendsto (Function.uncurry T) (𝓝[{w | w.1 ≠ w.2}] (z,z)) (𝓝 (a z))) : Fits I A second D T a ∧ N79_1Rul.Walls I A second D a := by
  have hm : D.marked := hD.2.1
  have val : ∀ x : ℝ, D.chart (realPt x) = pt (localCoord D.chart (x : ℂ)) := fun x => P.val _ (real_cl x)
  choose m G ψ ρ c r₀ T₁ y h b b' S using S
  refine ⟨⟨hT, hlim, ?_⟩, way_inj hI hD X P, P.far, ?_, ?_, ?_, ?_⟩
  · intro s x hx z hz hxz u hu v hv h1 h2
    exact rail_fits (S s).B (S s).L (S s).a0 hx hz hxz hu.2 hv.2 (pt_emb.injective ((val x).symm.trans h1))
      (pt_emb.injective ((val z).symm.trans h2))
  · -- the entrance is off the edge
    have hc := N79_1Rul.chart_zero hm
    rw [← hc, show D.chart (pt 0) = pt (localCoord D.chart 0) from P.val 0 (mem_cl.2 le_rfl)]
    rintro ⟨w, hw, h1⟩
    have h2 := pt_emb.injective h1
    subst h2
    obtain ⟨Fh, Kh, _, _, _, _, a₁, _, b₁, _, _, _, _, hen, hab, Gd⟩ := chart_good X hD
    have h3 := (duet_of X.P).sF.re a₁ ((duet_of X.P).contact hab).1
    rw [← Gd.W.zF.trans (Gd.X.early a₁ ((duet_of X.P).contact hab).1.le)] at h3
    exact h3.ne hw
  · intro hF s
    obtain ⟨x, -, -, h1⟩ := (S s).nearest P hm hF
    rw [h1]; exact abs_nonneg x
  · intro s x hx h1
    exact (S s).dense P hT hlim hx h1
  · have hfin : (⋃ s : Side, ({x ∈ s.ray | ρ s |x| = 1} ∪ {x ∈ s.ray | ρ s |x| = 2 - r₀ s})).Finite := by
      have : Finite Side := Finite.of_injective (fun s : Side => decide (s = .left)) fun s t => by cases s <;> cases t <;> simp
      exact Set.finite_iUnion fun s => ((S s).finite 1).union ((S s).finite _)
    refine ⟨hfin.toFinset, fun s x hx hxE => (S s).places P hT hlim hm hx (fun h1 => hxE ?_) fun h1 => hxE ?_⟩
    · exact hfin.mem_toFinset.2 (mem_iUnion.2 ⟨s, Or.inl ⟨hx, h1⟩⟩)
    · exact hfin.mem_toFinset.2 (mem_iUnion.2 ⟨s, Or.inr ⟨hx, h1⟩⟩)

/-- `N79_1RulWal.wall_one` for a turn read from a side chart along the lower line: the multiple is 0. -/
theorem wall_zero (hI : I.marked) (X : Set2 I A second l l' φ φ' e e' s₀ s₀' h₀ Y Y') (hD : D ∈ I.disks A second) {a : ℂ → ℝ}
    (hC : ChartTurn I (I.pieces A second).1 (I.pieces A second).2 D a) (hlow : ∀ E : Curve, (E = (I.pieces A second).1 ∨ E = (I.pieces A second).2) → ∀ x : ℝ, 0 < x →
      (∀ᶠ ξ in 𝓝 x, D.chart (realPt ξ) ∈ E.trace) → E = (I.pieces A second).1) :
    ∃ T : ℂ → ℂ → ℝ, Fits I A second D T a ∧ N79_1Rul.Walls I A second D a := by
  obtain ⟨ha, E, hE, ⟨x₀, hx₀, harc⟩, Φ, α, hSC, hτ⟩ := hC
  obtain ⟨T, P, hT, S, Fh, ρ₁, T₁₁, h₁, a₁, a₁', XF, LF, up, -, -⟩ := halves_low X hD
  have hTH : PairLift H (localCoord D.chart) T :=
    ⟨hT.1.mono fun x hx => ⟨subset_closure hx.1, subset_closure hx.2.1, hx.2.2⟩,
      fun z hz w hw => hT.2 z (subset_closure hz) w (subset_closure hw)⟩
  obtain ⟨α, hα, hαT⟩ := diag_lift P.diff (P.inj.mono subset_closure) hTH
  have hHc : IsPreconnected H := (convex_halfSpace_im_gt 0).isPreconnected
  obtain ⟨k, hk⟩ := N29_13Fin.lift_const hHc ⟨Complex.I, show 0 < Complex.I.im by simp⟩ hα.1 ha.1 hα.2 ha.2
  have hlim : ∀ z ∈ H, Tendsto (Function.uncurry T) (𝓝[{w | w.1 ≠ w.2}] (z,z)) (𝓝 (a z + fullTurn * k)) := fun z hz => by
    rw [← hk z hz]; exact hαT z hz
  obtain rfl := hlow E hE x₀ hx₀ harc
  have hk0 := disk_zero X hD P hT XF LF up hlim hx₀ harc hSC (hτ x₀ hx₀ harc)
  have hlim : ∀ z ∈ H, Tendsto (Function.uncurry T) (𝓝[{w | w.1 ≠ w.2}] (z,z)) (𝓝 (a z)) := fun z hz => by
    have := hlim z hz; rw [hk0] at this; simpa using this
  exact ⟨T, wall_diag hI X hD P hT S hlim⟩

/-- **`ChartFitStep` holds**, also without `NoBank`. -/
theorem chart_fits (hI : I.marked) (hA : HeldPath I A second) (hD : D ∈ I.disks A second) {τ : ℂ → ℝ}
    (h : ChartTurn I (I.pieces A second).1 (I.pieces A second).2 D τ) : FitsWalls I A second D τ := by
  have hlow := fun E hE x hx harc => N78_Mxs.sideLowerStep I hI A second hA D hD E hE x hx harc
  obtain ⟨B, o⟩ := hA
  obtain ⟨hs, hT, ⟨y, P⟩, -⟩ := N78_Mhd.exists_seat hI o
  cases second
  · obtain ⟨φ, φ', s₀, s₀', X⟩ := set_second hs P hT
    exact wall_zero hI X hD h hlow
  · obtain ⟨φ, φ', X⟩ := set_first hs P hT
    exact wall_zero hI X hD h hlow

theorem chartFitStep : ChartFitStep := fun _ hI _ _ hA _ _ hD _ h => chart_fits hI hA hD h

/-- **The turn of every chamber fits its walls.** -/
theorem turnFit : TurnFit := turnFit_of chartFitStep

end IGBlueprint.Lib.N78_Mue
