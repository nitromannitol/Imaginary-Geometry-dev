import IGBlueprint.Lib.N78_MzwCor
import IGBlueprint.Lib.N78_MzoStp
import IGBlueprint.Lib.N78_MzoLoc
import IGBlueprint.Lib.N78_MzlCrv
import IGBlueprint.Lib.N79_1DlvCor
import IGBlueprint.Lib.N6_3Zip

/-!
# Node 78.1, `PathFarStep`, 6: the runs, and the statement

`window`: a small half disc at a run point. `at_run`: the value there. `far_det`: `FarOff` for the part of the path after `t'`, without probability. `pathFarStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Mzw

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib IGBlueprint.Lib.N78_Mvp
open IGBlueprint.Lib.N42_1Fin (Reg)
open IGBlueprint.Lib.N7_3Fin (Facts)
open IGBlueprint.Lib.N78_Kmv (drv stageOf_path regular_of_facts)
open IGBlueprint.Lib.N78_Mva (bar Rec bot_real)
open IGBlueprint.Lib.N78_Mvc (OnWide)
open IGBlueprint.Lib.N29_8Fin (Edge exists_edge)
open QuantumZipper (fwdHull fwdMap logDerivFwd Hbar)

attribute [-instance] IGBlueprint.curveTopology

variable {q : ℝ} {w : Word} {a : Stage} {G : ℂ → ℝ} {φ : ℂ → ℂ} {A : ℂ → ℝ} {κ : ℝ → ℝ≥0} {s t : ℝ} {σ : ℝ → ℝ}

/-- **A small half disc at a run point.** -/
theorem window (hX : a.path.Simple) (hd : DifferentiableOn ℂ φ H) (hi : InjOn φ H) (hm : MapsTo φ H H) (hA : Lift H φ A) (hc : ContinuousOn φ (H ∪ bar s t))
    (h : OnWide φ a.path σ s t) (hmo : StrictMonoOn σ (Ioo s t) ∨ StrictAntiOn σ (Ioo s t)) {x₀ : ℝ} (hx : x₀ ∈ Ioo s t) :
    ∃ (e : ℂ → ℂ) (mm : ℝ → ℝ) (C : ℂ → ℝ) (nC : ℤ) (ze : ℝ → ℝ), DifferentiableOn ℂ e H ∧ InjOn e H ∧ MapsTo e H H ∧ Edge e 0 2 ze ∧ ze 1 = x₀ ∧
      Ch a (φ ∘ e) (fun u => A (e u) + C u) 0 2 ∧ OnWide (φ ∘ e) a.path (σ ∘ mm) 0 2 ∧ StrictMonoOn mm (Ioo 0 2) ∧ mm 1 = x₀ ∧ MapsTo mm (Ioo 0 2) (Ioo s t) ∧
      Tendsto C (𝓝[H] ((1 : ℝ) : ℂ)) (𝓝 (2 * π * nC)) ∧
      ∀ (F : ℂ → ℝ) (l : ℝ), Tendsto (fun u => F (e u)) (𝓝[H] ((1 : ℝ) : ℂ)) (𝓝 l) → Tendsto F (𝓝[H] (x₀ : ℂ)) (𝓝 l) := by
  obtain ⟨r₀, hr₀, hoff⟩ := N78_Mzg.off_near hX hd hi hc h hmo hx
  set ρ := min r₀ (min (x₀ - s) (t - x₀)) with hρd
  have hρ : 0 < ρ := lt_min hr₀ (lt_min (sub_pos.2 hx.1) (sub_pos.2 hx.2))
  have hρ1 : ρ ≤ r₀ := min_le_left _ _
  have hρ2 : ρ ≤ x₀ - s := (min_le_right _ _).trans (min_le_left _ _)
  have hρ3 : ρ ≤ t - x₀ := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨e, ed, ei, em, ec, m, m1, m2, m3, m4⟩ := N78_Mvq.exists_window x₀ hρ
  have emH : MapsTo e H H := fun u hu => (em hu).1
  have hmst : ∀ x ∈ Ioo (0 : ℝ) 2, m x ∈ Ioo s t := fun x hx' => ⟨by linarith [(m4 x hx').2.1], by linarith [(m4 x hx').2.2]⟩
  have fr : ∀ x ∈ Ioo (0 : ℝ) 2, (φ ∘ e) (x : ℂ) = φ ((m x : ℝ) : ℂ) := fun x hx' => by rw [Function.comp_apply, (m4 x hx').1]
  have fc : ContinuousOn (φ ∘ e) (H ∪ bar 0 2) := hc.comp ec (by
    rintro u (hu | ⟨x, hx', rfl⟩)
    · exact .inl (emH hu)
    · exact .inr ⟨m x, hmst x hx', (m4 x hx').1.symm⟩)
  obtain ⟨C, hC⟩ := N27_1.exists_lift_H ed ei
  have him : ∀ x ∈ Ioo (0 : ℝ) 2, Tendsto (fun u => (e u).im) (𝓝[H] (x : ℂ)) (𝓝 0) := fun x hx' => by
    have h1 := (Complex.continuous_im.tendsto _).comp (N78_Mzg.lim_at ec hx')
    rw [(m4 x hx').1, Complex.ofReal_im] at h1
    exact h1
  obtain ⟨n, m', -, -, w3, w4, Θ, w5⟩ := N78_Mvq.wall_lift ed emH ei hC (s := 0) (t := 2) two_pos him
  obtain ⟨ze, hE⟩ := exists_edge ed emH ei (a := 0) (b := 2) him
  have i0 : (1 : ℝ) ∈ Ioo (0 : ℝ) 2 := by constructor <;> norm_num
  have hb := bot_real 1
  have l1 := N78_Mzg.lim_at ec i0
  rw [(m4 1 i0).1, m3] at l1
  have hmm : m' 1 = x₀ := by exact_mod_cast tendsto_nhds_unique ((w3 1 i0).mono_right nhdsWithin_le_nhds) l1
  have hze : ze 1 = x₀ := by exact_mod_cast tendsto_nhds_unique (hE.lim 1 i0) l1
  refine ⟨e, m, C, n, ze, ed, ei, emH, hE, hze, ⟨hd.comp ed emH, hi.comp ei emH, fun u hu => ⟨hm (emH hu), hoff _ ⟨emH hu, ball_subset_ball hρ1 (em hu).2⟩⟩,
    (convex_halfSpace_im_gt 0).isPreconnected.image _ (hd.comp ed emH).continuousOn, N78_Mvq.lift_comp ed emH hd (fun u _ => rfl) hA hC, fc⟩,
    ⟨h.1.comp m2 hmst, fun x hx' => by rw [fr x hx']; exact h.2 _ (hmst x hx')⟩, m1, m3, hmst, w4 1 i0, fun F l hF => ?_⟩
  obtain ⟨c1, c2⟩ := w5 1 i0
  rw [hmm] at c1 c2
  refine (hF.comp c1).congr' ?_
  filter_upwards [c2] with u hu
  show F (e (Θ u)) = F u
  rw [hu]

/-- What is given for one map: `φ` avoids the path from the time `t'` on, and it has a wall. -/
structure Giv (a : Stage) (κ : ℝ → ℝ≥0) (φ : ℂ → ℂ) (A : ℂ → ℝ) (t' s' u' : ℝ) (m : ℤ) (s t : ℝ) (σ : ℝ → ℝ) : Prop where
  ck : Ck a κ
  diff : DifferentiableOn ℂ φ H
  inj : InjOn φ H
  maps : MapsTo φ H H
  lift : Lift H φ A
  pos : 0 ≤ t'
  off : ∀ u ∈ H, ∀ r ∈ Ico t' 1, φ u ≠ a.η (κ r)
  lt : s' < u'
  cw : ContinuousOn φ (H ∪ bar s' u')
  wall : OnWall φ A s' u' m
  cr : ContinuousOn φ (H ∪ bar s t)
  wide : OnWide φ a.path σ s t
  late : ∀ x ∈ Ioo s t, t' ≤ σ x

section
variable {t' s' u' : ℝ} {m : ℤ}

/-- **The value at a run point from what is seen at a later time.** `y₁` is the place in the window where the later time is taken. -/
theorem at_run (E : Env q w a G) (D : Giv a κ φ A t' s' u' m s t σ) {x₀ : ℝ} (hx : x₀ ∈ Ioo s t)
    {e : ℂ → ℂ} {mm : ℝ → ℝ} {C : ℂ → ℝ} {nC : ℤ} {ze : ℝ → ℝ} (ed : DifferentiableOn ℂ e H) (ei : InjOn e H) (em : MapsTo e H H) (hE : Edge e 0 2 ze) (hze : ze 1 = x₀)
    (Cf : Ch a (φ ∘ e) (fun u => A (e u) + C u) 0 2) (h1 : OnWide (φ ∘ e) a.path (σ ∘ mm) 0 2)
    (hC : Tendsto C (𝓝[H] ((1 : ℝ) : ℂ)) (𝓝 (2 * π * nC)))
    (back : ∀ (F : ℂ → ℝ) (l : ℝ), Tendsto (fun u => F (e u)) (𝓝[H] ((1 : ℝ) : ℂ)) (𝓝 l) → Tendsto F (𝓝[H] (x₀ : ℂ)) (𝓝 l))
    {θ : ℝ → ℝ≥0} (hθ : Tme a (φ ∘ e) θ 0 2) {y₁ y₂ : ℝ} (hy₁ : y₁ ∈ Ioo (0 : ℝ) 2) (hy₂ : y₂ ∈ Ioo (0 : ℝ) 2) (h12 : σ (mm y₁) < σ (mm y₂)) (h01 : σ x₀ < σ (mm y₁))
    {u v p p' : ℝ} (hp : bL (drv a) (θ y₁) ≤ p) (hp' : p' ≤ bR (drv a) (θ y₁)) (hpp : p = 0 ∨ p' = 0) (h1uv : (1 : ℝ) ∈ Ioo u v) {mz : ℝ → ℝ} {n : ℤ}
    (V : View a (φ ∘ e) (fun u => A (e u) + C u) (θ y₁) u v p p' mz n) {v₀ : ℝ}
    (hv : HasVal q G (φ ∘ e) (fun u => A (e u) + C u) u v (v₀ - 2 * π * chi q * (n : ℝ))) :
    ∃ I I' : ℝ, Tendsto (fun u => G (φ u) - chi q * A u) (𝓝[H] (x₀ : ℂ)) (𝓝 (v₀ - 2 * π * chi q * (I' - I + m))) ∧
      (u' ≤ x₀ → I = 0) ∧ (x₀ ≤ s' → I = 1) ∧ (0 < mz 1 → I' = 1) ∧ (mz 1 < 0 → I' = 0) := by
  have K := D.ck
  have i0 : (1 : ℝ) ∈ Ioo (0 : ℝ) 2 := by constructor <;> norm_num
  have hb := bot_real 1
  have hρ : σ (mm y₁) ∈ Ico (0 : ℝ) 1 := ⟨(h1.2 y₁ hy₁).1.1, h12.trans_le (h1.2 y₂ hy₂).1.2⟩
  have hτ : σ x₀ ∈ Ico t' 1 := ⟨D.late x₀ hx, h01.trans hρ.2⟩
  have hθκ : θ y₁ = κ (σ (mm y₁)) := by
    refine E.reg.inj (hθ.lt y₁ hy₁).le (K.lt _ hρ).le (OnePoint.coe_injective ?_)
    have h2 := (h1.2 y₁ hy₁).2
    rw [hθ.val y₁ hy₁] at h2
    exact h2.trans (K.run _ hρ)
  have e0 : φ x₀ = a.η (κ (σ x₀)) := OnePoint.coe_injective ((D.wide.2 x₀ hx).2.trans (K.run _ ⟨D.pos.trans hτ.1, hτ.2⟩))
  have harg := V.fr.arg 1 h1uv
  have hmem := V.mem 1 h1uv
  have hlim := V.fr.lim
  have hal := V.alive
  rw [hθκ] at hp hp' harg hlim hal
  obtain ⟨zν, hEν⟩ := exists_edge (mu_diff E Cf hal) (mu_maps E Cf hal) (mu_inj E Cf hal) (a := u) (b := v) fun x hx => by
    have h2 := (Complex.continuous_im.tendsto _).comp ((hlim x hx).mono_right nhdsWithin_le_nhds)
    rw [Complex.ofReal_im] at h2
    exact h2
  have hzν : zν 1 = mz 1 := by exact_mod_cast tendsto_nhds_unique (hEν.lim 1 h1uv) ((hlim 1 h1uv).mono_right nhdsWithin_le_nhds)
  have hn : Tendsto (fun v => A (e v) + (logDerivFwd (drv a) (κ (σ (mm y₁))) (φ (e v))).im) (𝓝[H] ((1 : ℝ) : ℂ)) (𝓝 (2 * π * ((n : ℝ) - nC))) := by
    have h2 := harg.sub hC
    rw [← mul_sub] at h2
    refine h2.congr fun v => ?_
    unfold Am
    simp only [Function.comp_apply]; ring
  obtain ⟨I, I', g1, g2, g3, g4, g5⟩ := core E K D.diff D.inj D.maps D.lift D.pos D.off D.lt D.cw D.wall D.cr hx hτ hρ h01 e0 ed em ei hE i0 hze Cf hal hEν h1uv
    (by rw [hzν]; exact ⟨hp.trans_lt hmem.1, hmem.2.trans_le hp'⟩) (by rw [hzν]; rcases hpp with h | h; exacts [(h ▸ hmem.1).ne', (h ▸ hmem.2).ne]) hn
  rw [hzν] at g4 g5
  refine ⟨I, I', back _ _ ?_, g2, g3, g4, g5⟩
  have h2 := (hv 1 h1uv).add (hC.const_mul (chi q))
  rw [← g1, show v₀ - 2 * π * chi q * ((n : ℝ) - nC) = v₀ - 2 * π * chi q * n + chi q * (2 * π * nC) by ring]
  refine h2.congr fun v => ?_
  simp only [Function.comp_apply]; ring

/-- **A run forward.** -/
theorem fwd_run (E : Env q w a G) (D : Giv a κ φ A t' s' u' m s t σ) (hmo : StrictMonoOn σ (Ioo s t)) :
    (u' ≤ s → HasVal q G φ A s t (-lam q - 2 * π * chi q * (m : ℝ))) ∧ (t ≤ s' → HasVal q G φ A s t (-lam q - 2 * π * chi q * ((m : ℝ) - 1))) := by
  have key : ∀ x₀ ∈ Ioo s t, ∃ I : ℝ, Tendsto (fun u => G (φ u) - chi q * A u) (𝓝[H] (x₀ : ℂ)) (𝓝 (-lam q - 2 * π * chi q * (0 - I + m))) ∧ (u' ≤ x₀ → I = 0) ∧ (x₀ ≤ s' → I = 1) := by
    intro x₀ hx
    obtain ⟨e, mm, C, nC, ze, ed, ei, em, hE, hze, Cf, h1, m1, m2, m3, hC, back⟩ := window D.ck.simple D.diff D.inj D.maps D.lift D.cr D.wide (.inl hmo) hx
    have hc : StrictMonoOn (σ ∘ mm) (Ioo 0 2) := hmo.comp m1 m3
    obtain ⟨θ, hθ, hθm⟩ := (times E.reg E.pos h1.1 h1.2).1 hc
    have i0 : (1 : ℝ) ∈ Ioo (0 : ℝ) 2 := by constructor <;> norm_num
    have i1 : (3 / 2 : ℝ) ∈ Ioo (0 : ℝ) 2 := by constructor <;> norm_num
    have i2 : (7 / 4 : ℝ) ∈ Ioo (0 : ℝ) 2 := by constructor <;> norm_num
    obtain ⟨mz, n, V⟩ := fwd_frame E Cf hθ hθm i1
    have i3 : (1 : ℝ) ∈ Ioo (0 : ℝ) (3 / 2) := by constructor <;> norm_num
    obtain ⟨I, I', g1, g2, g3, -, g5⟩ := at_run E D hx ed ei em hE hze Cf h1 hC back hθ i1 i2 (hc i1 i2 (by norm_num)) (m2 ▸ hc i0 i1 (by norm_num))
      le_rfl (le_bR E _) (.inr rfl) i3 V (V.left E Cf)
    rw [g5 (V.mem 1 i3).2] at g1
    exact ⟨I, g1, g2, g3⟩
  constructor <;> intro hs x₀ hx <;> obtain ⟨I, g1, g2, g3⟩ := key x₀ hx
  · rw [g2 (hs.trans hx.1.le)] at g1; convert g1 using 2; ring
  · rw [g3 (hx.2.le.trans hs)] at g1; convert g1 using 2; ring

/-- **A run backward.** -/
theorem bwd_run (E : Env q w a G) (D : Giv a κ φ A t' s' u' m s t σ) (hmo : StrictAntiOn σ (Ioo s t)) :
    (u' ≤ s → HasVal q G φ A s t (lam q - 2 * π * chi q * ((m : ℝ) + 1))) ∧ (t ≤ s' → HasVal q G φ A s t (lam q - 2 * π * chi q * (m : ℝ))) := by
  have key : ∀ x₀ ∈ Ioo s t, ∃ I : ℝ, Tendsto (fun u => G (φ u) - chi q * A u) (𝓝[H] (x₀ : ℂ)) (𝓝 (lam q - 2 * π * chi q * (1 - I + m))) ∧ (u' ≤ x₀ → I = 0) ∧ (x₀ ≤ s' → I = 1) := by
    intro x₀ hx
    obtain ⟨e, mm, C, nC, ze, ed, ei, em, hE, hze, Cf, h1, m1, m2, m3, hC, back⟩ := window D.ck.simple D.diff D.inj D.maps D.lift D.cr D.wide (.inr hmo) hx
    have hc : StrictAntiOn (σ ∘ mm) (Ioo 0 2) := hmo.comp_strictMonoOn m1 m3
    obtain ⟨θ, hθ, hθm⟩ := (times E.reg E.pos h1.1 h1.2).2 hc
    have i0 : (1 : ℝ) ∈ Ioo (0 : ℝ) 2 := by constructor <;> norm_num
    have i1 : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 2 := by constructor <;> norm_num
    have i2 : (1 / 4 : ℝ) ∈ Ioo (0 : ℝ) 2 := by constructor <;> norm_num
    obtain ⟨mz, n, V⟩ := bwd_frame E Cf hθ hθm i1
    have i3 : (1 : ℝ) ∈ Ioo (1 / 2 : ℝ) 2 := by constructor <;> norm_num
    obtain ⟨I, I', g1, g2, g3, g4, -⟩ := at_run E D hx ed ei em hE hze Cf h1 hC back hθ i1 i2 (hc i2 i1 (by norm_num)) (m2 ▸ hc i1 i0 (by norm_num))
      (bL_le E _) le_rfl (.inl rfl) i3 V (V.right E Cf)
    rw [g4 (V.mem 1 i3).1] at g1
    exact ⟨I, g1, g2, g3⟩
  constructor <;> intro hs x₀ hx <;> obtain ⟨I, g1, g2, g3⟩ := key x₀ hx
  · rw [g2 (hs.trans hx.1.le)] at g1; convert g1 using 2; ring
  · rw [g3 (hx.2.le.trans hs)] at g1; convert g1 using 2; ring

end

/-- The clock of the later part. -/
theorem tail_clock {X : Curve} (hX : X.Simple) {t' : ℝ} (h0 : 0 ≤ t') (h1 : t' < 1) : ∃ ψ : ℝ → ℝ, StrictMonoOn ψ (Icc 0 1) ∧ ContinuousOn ψ (Icc 0 1) ∧ MapsTo ψ (Icc 0 1) (Icc t' 1) ∧
    ∀ r ∈ Icc (0 : ℝ) 1, (X.part t' 1).run r = X.run (ψ r) := by
  obtain ⟨f, f1, f2, f3, f4⟩ := N79_1Dlv.part_clock hX h0 h1 le_rfl
  choose! g g3 g7 using fun r (hr : r ∈ Icc (0 : ℝ) 1) => f3 hr
  have g1 : StrictMonoOn g (Icc 0 1) := fun x hx y hy hxy => (f1.lt_iff_lt (g3 x hx) (g3 y hy)).1 (by rwa [g7 x hx, g7 y hy])
  have g2 : ContinuousOn g (Icc 0 1) := N78_Mzl.mono_cont g1 (fun r hr => g3 r hr) fun v hv => ⟨f v, f2 hv, f1.injOn (g3 _ (f2 hv)) hv (g7 _ (f2 hv))⟩
  have hd := sub_pos.2 h1
  refine ⟨fun r => t' + (1 - t') * g r, fun x hx y hy hxy => by have := g1 hx hy hxy; show t' + _ < t' + _; nlinarith, by fun_prop, fun r hr => ?_, fun r hr => ?_⟩
  · have := g3 r hr
    constructor <;> nlinarith [this.1, this.2]
  · rw [← f4 (g r) (g3 r hr), g7 r hr]

/-- **`FarOff` for the later part of the path of a stage.** -/
theorem far_det (E : Env q w a G) (hX : a.path.Simple) (h1 : a.path.run 1 = pole) {t' : ℝ} (ht' : t' ∈ Icc (0 : ℝ) 1) (hlt : t' < 1) : N78_Mzo.FarOff q G (a.path.part t' 1) 0 fun _ => True := by
  intro φ A hd hi hm hA s' u' m hsu hcw hw _ s t hst hcr τ hτ
  obtain ⟨κ, K⟩ := exists_ck E hX h1
  have hoff : ∀ u ∈ H, ∀ r ∈ Icc t' 1, pt (φ u) ≠ a.path.run r := fun u hu r hr he => (hm hu).2 (by
    show pt (φ u) ∈ (a.path.part t' 1).trace
    rw [N15_1.trace_part _ ht'.1 ht'.2 le_rfl]
    exact ⟨r, hr, he.symm⟩)
  obtain ⟨ψ, p1, p2, p3, p4⟩ := tail_clock hX ht'.1 hlt
  have hmt : MapsTo τ (Ioo s t) (Icc 0 1) := fun x hx => (hτ.2 x hx).1
  have D : Giv a κ φ A t' s' u' m s t (ψ ∘ τ) := ⟨K, hd, hi, fun u hu => (hm hu).1, hA, ht'.1, fun u hu r hr he => hoff u hu r ⟨hr.1, hr.2.le⟩ (by
      rw [K.run r ⟨ht'.1.trans hr.1, hr.2⟩, he]), hsu, hcw, hw, hcr, ⟨p2.comp hτ.1 hmt, fun x hx => ⟨⟨ht'.1.trans (p3 (hmt hx)).1, (p3 (hmt hx)).2⟩, by
        rw [(hτ.2 x hx).2, p4 _ (hmt hx)]; rfl⟩⟩, fun x hx => (p3 (hmt hx)).1⟩
  simp only [zero_mul, sub_zero]
  exact ⟨fun h => fwd_run E D (p1.comp h hmt), fun h => bwd_run E D (p1.comp_strictAntiOn h hmt)⟩

/-- Almost every line of a legal word is the path of a regular stage which does not end. -/
theorem ae_stage_top (hq : flowing q) (hl : w.legal) : ∀ᵐ h ∂w.field q, ∃ a : Stage, a.path = graphPath q w h ∧ Facts w a ∧ Reg w a ∧ 0 < a.life ∧ a.life = ⊤ := by
  have hw : w.ready := N5_2.ready_of_legal hl
  obtain ⟨h1, h2, h3, -⟩ := N8_1Fin.rdr_spec (k := q) ⟨hq.1, hq.2.le⟩ hw
  have h4 := (N40_1Fin.ae_reg hq hw).and (N6_3.ae_life_legal hq.1 hl)
  rw [← h2] at h4
  have h5 : ∀ᵐ c ∂chordal q w, ∃ a : Stage, a.path = c ∧ Facts w a ∧ Reg w a ∧ 0 < a.life ∧ a.life = ⊤ := by
    filter_upwards [h3, ae_of_ae_map h1.aemeasurable h4] with c a b using ⟨_, a.1, a.2, b.1.1, b.1.2, b.2⟩
  rw [← N78_Mae.graph_law hq.1 hw.1] at h5
  exact ae_of_ae_map (N47_3Fin.graph_spec hq.1 hw.1).1.aemeasurable h5

/-- `FarOff` depends only on the values off the line. -/
theorem far_congr {g g' : ℂ → ℝ} {X c : Curve} (hgg : EqOn g g' (H \ X.finiteTrace)) {O : ℝ → Prop} {θ : ℝ} (hX : X.Simple) {t' : ℝ} (h0 : 0 ≤ t') (h1 : t' < 1) (hc : c = X.part t' 1)
    (h : N78_Mzo.FarOff q g' c θ O) : N78_Mzo.FarOff q g c θ O := by
  subst hc
  intro φ A hd hi hm hA s' u' m hsu hcw hw hO s t hst hcr
  obtain ⟨ψ, p1, p2, p3, p4⟩ := tail_clock hX h0 h1
  refine N78_Mzo.val_of (h φ A hd hi hm hA s' u' m hsu hcw hw hO s t hst hcr) fun τ hτ hmo x hx => ?_
  have hmt : MapsTo τ (Ioo s t) (Icc 0 1) := fun x hx => (hτ.2 x hx).1
  have hw : OnWide φ X (ψ ∘ τ) s t := ⟨p2.comp hτ.1 hmt, fun x hx => ⟨⟨h0.trans (p3 (hmt hx)).1, (p3 (hmt hx)).2⟩, by rw [(hτ.2 x hx).2, p4 _ (hmt hx)]; rfl⟩⟩
  obtain ⟨r, hr, hoff⟩ := N78_Mzg.off_near hX hd hi hcr hw (hmo.imp (fun h => p1.comp h hmt) fun h => p1.comp_strictAntiOn h hmt) hx
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (x : ℂ) hr)] with u h2 h3
  rw [hgg ⟨(hm h2).1, hoff u ⟨h2, h3⟩⟩, sub_self]

/-- **`PathFarStep`.** -/
theorem pathFarStep : N78_Mzo.PathFarStep := by
  intro q w hq hl g R
  have hw : w.ready := N5_2.ready_of_legal hl
  have e0 : (fun h => (graphPath q w h).through ∅) = graphPath q w := funext fun h => N78_Kmn.through_none _
  have hs := same_mean hq hw isClosed_empty (g := g) (by rw [e0]; exact R)
  filter_upwards [hs, cvg_ae hq hw (C := ∅) isClosed_empty, ae_stage_top hq hl, N79_1PosSta.ae_graph hq hw] with h e c ⟨a, he, hF, hR, hlf, htop⟩ hgr
  rw [N78_Kmn.through_none] at e c
  have hX := hgr.1
  rw [← he] at e c hX ⊢
  have E := env_of hF hR hw.1 hlf (stageOf_path (regular_of_facts hF hlf) hF) c
  have h1 : a.path.run 1 = pole := StrongMarkov.path_finish' hF.gen htop
  intro t' ht'
  rcases ht'.2.eq_or_lt with rfl | hlt
  · intro φ A hd hi hm hA s' u' m hsu hcw hw hO s t hst hcr τ hτ
    exfalso
    obtain ⟨x, hx⟩ := nonempty_Ioo.2 hst
    have h2 := (hτ.2 x hx).2
    have h3 : (a.path.part 1 1).run (τ x) ∈ (a.path.part 1 1).trace := ⟨τ x, (hτ.2 x hx).1, rfl⟩
    rw [N15_1.trace_part _ zero_le_one le_rfl le_rfl, Icc_self, image_singleton, h1, ← h2] at h3
    exact OnePoint.coe_ne_infty _ h3
  · exact far_congr e hX ht'.1 hlt rfl (far_det E hX h1 ht' hlt)

end IGBlueprint.Lib.N78_Mzw
