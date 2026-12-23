import IGBlueprint.Lib.N78_MldDir
import IGBlueprint.Lib.N78_MomTop
import IGBlueprint.Lib.N79_1FedMrgLin
import IGBlueprint.Lib.N68_2FinCor
import IGBlueprint.Lib.N62_5FinCrv

/-!
# Node 78.1, `LandStep`: the common last arc of the seed line and the boundary line

`Arc q w z h x t u f`: the seed line from `z` ends at the real point `x`, the boundary line is there at the time `t`, and on `[u,t)` it runs along the ray of the seed line,
forward, with the clock `f`. `ae_arc`: almost surely this holds when the seed line has merged with the boundary line and does not end at the pole.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N78_Mld

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib IGBlueprint.Lib.N78_Moc IGBlueprint.Lib.N78_Mom
open IGBlueprint.Lib.N43_2Fin (Xr Lv)
open IGBlueprint.Lib.N43_3Fin (whl whl_one whl_mid)
open IGBlueprint.Lib.N79_1FedMrg (Turns ae_turns ae_rides)

variable {q : ℝ} {w : Word} {z : ℂ} {h : HField}

/-- The ray of the seed line. -/
abbrev ry (q : ℝ) (w : Word) (z : ℂ) (h : HField) : ℝ → ℂ := Xr q 0 (N7_1H.stepsOf q w) z h

/-- Its live times. -/
abbrev lv (q : ℝ) (w : Word) (z : ℂ) (h : HField) : Set ℝ := Lv q 0 (N7_1H.stepsOf q w) z h

/-- **The last arc.** -/
structure Arc (q : ℝ) (w : Word) (z : ℂ) (h : HField) (x t u : ℝ) (f : ℝ → ℝ) : Prop where
  finish : (seedCurve q w z 0 h).finish = realPt x
  time : t < 1
  start : u ∈ Ioo 0 t
  last : (graphPath q w h).run t = realPt x
  mono : StrictMonoOn f (Ico u t)
  cont : ContinuousOn f (Ico u t)
  clock : ∀ r ∈ Ico u t, f r ∈ lv q w z h ∧ (graphPath q w h).run r = pt (ry q w z h (f r))

/-- A late part of the ray is on the end of the seed line. -/
theorem late_on {γ : Ray} {L : Curve} {x : ℝ} (hW : N62_2Fin.Wlk z γ L (realPt x)) (hz : z ∈ H) {t : ℝ} (ht : t < 1) :
    ∃ s₀ ∈ N25_6Fin.Alive (around hWin z) γ, ∀ s ∈ N25_6Fin.Alive (around hWin z) γ, s₀ ≤ s → pt (N43_1Fin.pos hWin z γ s) ∈ L.run '' Icc t 1 := by
  obtain ⟨φ, E, hw⟩ := N62_5Fin.whole_of hW
  obtain ⟨ψ, hψ, -⟩ := hw.strict (hW.lnd hz)
  have h1 : ψ 1 = 1 := hψ.toClk.one
  have h2 : ∀ᶠ r in 𝓝[Icc 0 1] (1:ℝ), t < ψ r := (hψ.toClk.cont 1 ⟨zero_le_one, le_rfl⟩).eventually (lt_mem_nhds (by rw [h1]; exact ht))
  rw [nhdsWithin_Icc_eq_nhdsLE one_pos] at h2
  obtain ⟨u, hu, h3⟩ := mem_nhdsLE_iff_exists_Icc_subset.1 h2
  have hu : u < 1 := hu
  set v := max u (1 / 2)
  have hv : v ∈ Ioo (0:ℝ) 1 := ⟨by linarith [le_max_right u (1 / 2)], max_lt hu (by norm_num)⟩
  refine ⟨φ v, hw.clk.maps hv, fun s hs hvs => ?_⟩
  have h4 := hw.clk.back s hs
  have h5 : v ≤ E s := by
    have := hw.clk.mono_E (hw.clk.maps hv) hs hvs
    rwa [hw.clk.inv hv] at this
  have h6 : E s ∈ Icc (0:ℝ) 1 := ⟨h4.1.1.le, h4.1.2.le⟩
  refine ⟨ψ (E s), ⟨(h3 ⟨(le_max_left _ _).trans h5, h6.2⟩).le, (hψ.maps h6).2⟩, ?_⟩
  rw [hw.eq, hψ.run _ h6]
  exact hw.mid hs

/-- **Almost surely the last arc of a merged seed line is an arc of the boundary line, in the same direction.** -/
theorem ae_arc (hq : flowing q) (hw : w.legal) (hz : z ∈ H) : ∀ᵐ h ∂w.field q,
    Merged (graphPath q w h) (seedCurve q w z 0 h) → (seedCurve q w z 0 h).finish ≠ pole → ∃ x t u f, Arc q w z h x t u f := by
  set b := N7_1H.stepsOf q w with hb0
  have hb : b.valid := N7_1H.stepsOf_valid _ _
  obtain ⟨d, hd⟩ : ∃ d : ℕ → ℂ, denseList hWin d := N43_1Fin.exists_dense hWin ⟨z, hz⟩
  have hdH : ∀ i, d i ∈ H := fun i => hd.1 ⟨i, rfl⟩
  have e : ∀ h, b.line q 0 0 h = graphPath q w h := N65_1Fin.ArmS.line_zero hq.1 hw.1
  have hr := ready_steps hq hw
  have g1 := ae_turns hq hb hr
  have g2 := ae_rides hq hb hr hd
  have g3 : ∀ᵐ h ∂b.law, ∀ j, N68_2Fin.PairFact q 0 0 b z (d j) h := ae_all_iff.2 fun j => N68_2Fin.pair_fact hq hb hz (hdH j)
  have g4 := N62_2Fin.ae_wlk (θ := 0) hq hb hz
  rw [law_eq] at g1 g2 g3 g4
  filter_upwards [ae_chordX hq hw, ae_stem (w := w) hq hz, g1, g2, g3, g4] with h hX hst ⟨S, hS⟩ hR hP ⟨y, hW⟩ hM hf
  rw [e] at hS hR
  set X := graphPath q w h
  have hst' : halfPath q 0 b z h = seedCurve q w z 0 h := hst
  rw [hst'] at hW
  set L := seedCurve q w z 0 h
  have hO' : IsOpen half := N59_1Fin.half_open
  obtain ⟨x, hx⟩ : ∃ x : ℝ, y = realPt x := by
    rcases half_or_real (frontier_subset_closure hW.front) (hW.finish ▸ hf) with h1 | h1
    · exact absurd (hO'.interior_eq.symm ▸ h1) hW.front.2
    · exact h1
  subst hx
  obtain ⟨t₀, ht₀, -, hsub⟩ := hM
  obtain ⟨s₀, hs₀, hlate⟩ := late_on hW hz ht₀.2
  have hLX : realPt x ∈ X.trace := by rw [← hW.finish]; exact hsub ⟨1, ⟨ht₀.2.le, le_rfl⟩, rfl⟩
  obtain ⟨t, ht, htx⟩ := hLX
  have ht1 : t < 1 := ht.2.lt_of_ne fun h1 => OnePoint.coe_ne_infty _ (htx.symm.trans (by rw [h1]; exact hX.2.1))
  have hPa := N43_2Fin.path_of_fine hW.fine
  have hO : IsOpen (lv q w z h) := hPa.op
  have hne : (late (lv q w z h)).NeBot := N43_2Fin.neBot_late hPa.ne hPa.op
  have hA : (lv q w z h ∩ Ici s₀).OrdConnected := hPa.oc.inter ordConnected_Ici
  have hhalf : ∀ s ∈ lv q w z h ∩ Ici s₀, pt (ry q w z h s) ∈ half := fun s hs => ⟨_, hPa.maps hs.1, rfl⟩
  have hup : ∀ s ∈ lv q w z h, ∃ s' ∈ lv q w z h, s < s' := fun s hs => by
    obtain ⟨ε, hε, h1⟩ := Metric.isOpen_iff.1 hO s hs
    exact ⟨s + ε / 2, h1 (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith), by linarith⟩
  obtain ⟨u, hu, f, f1, f2, f3⟩ := run_clock (X := X) (p := ry q w z h) (A := lv q w z h ∩ Ici s₀) hX.1 hA (s₀ := s₀) ⟨⟨hs₀, self_mem_Ici⟩, fun s hs => hs.2⟩
    (fun s hs => by
      obtain ⟨s', h1, h2⟩ := hup s hs.1
      exact ⟨s', ⟨h1, (show s₀ ≤ s from hs.2).trans h2.le⟩, h2⟩)
    (fun s hs => N43_2Fin.locArc_of_fine hW.fine s hs.1) (fun s hs => hsub (hlate s hs.1 hs.2))
    (fun s hs h1 => by
      obtain ⟨v, hv, h2⟩ := hhalf s hs
      rw [h1, hS.start] at h2
      have h3 : 0 < v.im := hv
      rw [OnePoint.coe_injective h2, Complex.ofReal_im] at h3
      exact lt_irrefl _ h3)
    (fun s hs h1 => OnePoint.coe_ne_infty _ (h1.trans hX.2.1))
    (fun s hs τ hτ h1 => by
      obtain ⟨j, τ', h2⟩ := hR τ hτ (h1 ▸ hhalf s hs)
      exact ⟨_, τ', h2.germ, N68_2Fin.no_co_neg hq (hP j).fz (hP j).fw' (hP j).maps (hP j).delta hs.1 h2.mem⟩)
    ht (l := late (lv q w z h)) (by
      rw [le_principal_iff]
      filter_upwards [N25_6Fin.late_mem hs₀] with s hs using ⟨hs.1, (show s₀ < s from hs.2).le⟩)
    (fun s hs => by filter_upwards [N25_6Fin.late_mem hs.1] with r hr using hr.2) (by rw [htx]; exact hW.lim)
  exact ⟨x, t, u, f, hW.finish, ht1, hu, htx, f1, f2, fun r hr => ⟨(f3 r hr).1.1, (f3 r hr).2⟩⟩

end IGBlueprint.Lib.N78_Mld
