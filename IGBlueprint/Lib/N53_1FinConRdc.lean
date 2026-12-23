import IGBlueprint.Lib.N53_1FinConLaw
import IGBlueprint.Lib.N53_1FinConRs
import IGBlueprint.Lib.N53_1FinConFlo
import IGBlueprint.Lib.N53_1FinKClk
import IGBlueprint.Lib.N53_1FinKHit
import IGBlueprint.Lib.N46_3FinGdXArb

/-!
# Node 53.1: the arms follow the curves of the list inside the cell

`Smx`: what is used of the fields of the disks and of the start of the arms. `Smp.cover`: around each time at which an arm is in the cell it runs along a curve of the list.
`Smp.ini`: at the start it runs along each curve of the label. `Smp.rdc`: so `Rdc` holds.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N53_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_2Fin (Fol arc ratC)
open IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N29_12Fin (Lab Fits Gd Fl rs Beg ini)
open IGBlueprint.Lib.N32_1Fin (World rays pth)
open IGBlueprint.Lib.N43_1Fin (Basis codeO ratW ratW_basis contOn_atInfinity injOn_atInfinity)
open IGBlueprint.Lib.N47_2Fin.Pie (cds Ix)
open IGBlueprint.Lib.N36_2Fin (ang Wp)
open IGBlueprint.Lib.N62_8Fin (Sample)
open IGBlueprint.Lib.N63_1Fin (Mvs)

local notation "I" => unitInterval

/-- **A curve whose image is a given path**: the clock from the path to the curve. -/
theorem follow_zero {C : Curve} {Φ : SphereMap} (hΦ : ContinuousOn Φ C.trace) (hi : InjOn Φ C.trace) {y : ℝ → ℂ} (hy : ContinuousOn y I) (hm : Mvs fun r => pt (y r))
    (h : C.map Φ = Curve.ofFun fun r => pt (y r)) :
    ∃ τ : ℝ → ℝ, ContinuousOn τ I ∧ StrictMonoOn τ I ∧ MapsTo τ I I ∧ τ 0 = 0 ∧ ∀ r ∈ I, Φ (C.run (τ r)) = pt (y r) := by
  have i0 : (0:ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
  have hrc : ContinuousOn C.run I := (N17_2Window.continuous_run C).continuousOn
  obtain ⟨φ₂, h2⟩ := N17_3Fin.clocked_fun (q := fun r => pt (y r)) (OnePoint.continuous_coe.comp_continuousOn hy)
  obtain ⟨φ₁, h1⟩ := N17_3Fin.clocked_fun (q := Φ ∘ C.run) (hΦ.comp hrc fun r hr => ⟨r, hr, rfl⟩)
  rw [← N17_3Fin.map_fun, h] at h1
  have hm1 : Mvs (Φ ∘ C.run) := by
    obtain ⟨r, hr, hne⟩ := hm 0 i0 1 ⟨zero_le_one, le_rfl⟩ zero_lt_one
    obtain ⟨a, ha, ea⟩ := h1.surj (h2.maps hr)
    obtain ⟨b, hb, eb⟩ := h1.surj (h2.maps i0)
    have e1 : Φ (C.run a) = pt (y r) := by have := h1.run a ha; rw [ea, h2.run r hr] at this; exact this.symm
    have e2 : Φ (C.run b) = pt (y 0) := by have := h1.run b hb; rw [eb, h2.run 0 i0] at this; exact this.symm
    have h3 := mvs_run ha hb (c := C) fun e => hne (by show pt _ = pt _; rw [← e1, ← e2, e])
    intro a ha b hb hab
    obtain ⟨x, hx, hn⟩ := h3 a ha b hb hab
    exact ⟨x, hx, fun e => hn (hi ⟨x, ⟨ha.1.trans hx.1, hx.2.trans hb.2⟩, rfl⟩ ⟨a, ha, rfl⟩ e)⟩
  obtain ⟨ψ, p1, p2, p3, p4, p5⟩ := N63_1Fin.clk_inv h1 hm1
  have z2 : ∀ {q : ℝ → Sph} {φ : ℝ → ℝ} {c : Curve}, N17_3Fin.Clocked c q φ → φ 0 = 0 := fun {q φ c} hc => by
    obtain ⟨a, ha, e⟩ := hc.surj i0
    exact le_antisymm (e ▸ hc.mono i0 ha ha.1) (hc.maps i0).1
  refine ⟨ψ ∘ φ₂, p1.comp (N63_1Fin.clk_cont h2) h2.maps, p2.comp (N63_1Fin.clk_strict h2 hm) h2.maps, p3.comp h2.maps, ?_, fun r hr => ?_⟩
  · show ψ (φ₂ 0) = 0
    rw [z2 h2]
    exact (N63_1Fin.clk_strict h1 hm1).injOn (p3 i0) i0 ((p5 0 i0).trans (z2 h1).symm)
  · have := p4 _ (h2.maps hr)
    rw [h2.run r hr] at this
    exact this.symm

variable {p : Seed} {d : Walls} {l : Lens} {hk : flowing p.q} {hG : PlaneGraph (sd p.q)} {F : WPField (sd p.q).r → PlaneRay} {w u x : ℂ} {S : Set Sample}
  {g : PlaneField} {c : Side → ℝ → ℂ} {T : Set ℂ} {ι : Type} {q : ℕ → ℂ} {v : ι → Window × Window}

/-- **The fields of the disks and the start of the arms.** -/
structure Smx (p : Seed) (hk : flowing p.q) (hG : PlaneGraph (sd p.q)) (F : WPField (sd p.q).r → PlaneRay) (w u : ℂ) (T : Set ℂ) (g : PlaneField) (c : Side → ℝ → ℂ) : Prop where
  disk : ∀ L : Lab, L.ok ⊤ → ∃ g', (∀ e, Gd hk hG F (aa e) w g') ∧ Rs F T g' ∧ Fits p.q p g L g'
  beg : ∀ e, Beg hk hG F (aa e) w g u (c e)
  pt : Complex.exp u = w
  dy : N31_2Fin.dy ⊆ T
  rs : ∀ j, rs j ∈ T
  lab : w ∈ T

/-- The field near a point of the cell. -/
theorem part_near (hL : N29_7Fin.LiftOK l) {y : ℂ} {η : ℝ} {m : ℤ} {h : PlaneField} (hf : ∀ V : Window, points V ⊆ H ∩ ball y η →
      restrictField V (shift (l.field p 0 g) (π * chi p.q)) = coordField V (localCoord (cht l)) (chg l (2 * π * m)) (chi p.q) h)
    {b : ℚ × ℚ} {ρ : ℚ} (hb : ball (ratC b) ρ ⊆ H ∩ ball y η) : Part p.q (ballWin (ratC b) ρ) l.project (chg l (2 * π * m)) (ufd p l g) h := fun O _ hO => by
  have e : points (ballWin (ratC b) (ρ:ℝ)) = ball (ratC b) ρ := isOpen_ball.interior_eq
  rw [e] at hO
  have h1 : points O ⊆ H ∩ ball y η := subset_closure.trans (hO.trans hb)
  exact (hf O h1).trans (N14_1.pullAdd_congrOn (fun z hz => cht_coord hL (H_cl (h1 hz).1)) (fun _ _ => rfl) _)

theorem Smx.rays_world (_ : Smx p hk hG F w u T g c) {g' : PlaneField} (hR : Rs F T g') (e : Side) :
    World p.q (rays F (ang e) (shift g' (π * chi p.q))) (rays F (ang e.opp) (shift g' (π * chi p.q))) T := by
  cases e
  · exact hR.world
  · exact hR.world.sw

namespace Smp
variable (M : Smp p d l hk hG F w u S g c)
include M

theorem proj_open {b : ℚ × ℚ} {ρ : ℚ} (hb : ball (ratC b) ρ ⊆ H) : IsOpen (l.project '' ball (ratC b) ρ) :=
  SmallGammaGeodesics.CC.isOpen_image_conf isOpen_ball ((cht_diff M.val).mono hb) ((cht_inj M.gd M.occ).mono hb)

/-- The point of a curve over a point of the band. -/
theorem run_eq {C : Curve} (hC : C.trace ⊆ pt '' H) {r : ℝ} (hr : r ∈ I) {z : ℂ} (hz : z ∈ points l.dom)
    (h : atInfinity l.project (C.run r) = pt (Complex.exp z)) : pt (bk l z) = C.run r := by
  obtain ⟨y, hy, e⟩ := hC ⟨r, hr, rfl⟩
  have h1 := bk_mem (dom_cl M.lok hz)
  rw [← e] at h ⊢
  have h2 : l.project y = l.project (bk l z) := by
    have h3 : l.project y = Complex.exp z := OnePoint.coe_injective h
    rw [h3]; show _ = Complex.exp (l.liftMap (bk l z)); rw [h1.2]
  rw [cht_inj M.gd M.occ hy ((dom_iff M.lok (dom_cl M.lok hz)).2 hz) h2]

/-- **An arm in the cell runs along the curves of the list.** -/
theorem cover (X : Smx p hk hG F w u T g c) (C : Cod p.q l q v x w (ufd p l g)) (e : Side) {t : ℝ} (ht : 0 < t) (hd : c e t ∈ points l.dom) :
    ∃ a < t, ∃ b > t, ∃ i : Ix q v, ∃ σ, 0 < σ a ∧ Along (cds p.q (ang e) q v (ufd p l g) i) (bth l c e) a b σ := by
  have hL := M.lok
  have hi := cht_inj M.gd M.occ
  have hdf := cht_diff M.val
  obtain ⟨hy1, hy2⟩ := bk_mem (dom_cl hL hd)
  have hyH := (dom_iff hL (dom_cl hL hd)).2 hd
  set y := bk l (c e t) with hy
  obtain ⟨L, _, hLo, -, -, hon, -⟩ := N29_13Fin.exists_lab (c e t)
  obtain ⟨g', hg, hR, hf⟩ := X.disk L hLo
  obtain ⟨m, η, hη, hfld⟩ := fld_near hk hL M.val hi hLo hf hy1 (hy2.symm ▸ hon.1) (hy2.symm ▸ hon.2) (π * chi p.q)
  obtain ⟨b, ρ, hρ, hB, hyB⟩ := N27_5Fin.exists_ratball2 (O := H ∩ ball y η) (N29_7Fin.H_open.inter isOpen_ball) ⟨hyH, mem_ball_self hη⟩
  have hBH : ball (ratC b) (ρ:ℝ) ⊆ H := hB.trans inter_subset_left
  have hP := part_near hL hfld hB
  obtain ⟨j, s, s', -, -, hgm, -⟩ := (M.arm e t ht).chart hLo (hg e) hf hon.1 hon.2 one_pos
  have hDo := M.proj_open hBH
  have hproj : l.project y = Complex.exp (c e t) := by show Complex.exp (l.liftMap y) = _; rw [hy2]
  set h' := shift g' (π * chi p.q) with hh'
  have hpth : ∀ a, pth (rays F (ang e) h') a = ln F (aa e) a g' := fun a => ln_up e a g'
  have hr : pth (rays F (ang e) h') (rs j) s ∈ l.project '' ball (ratC b) ρ := by
    rw [hpth, hgm.pos, ← hproj]
    exact ⟨y, ball_subset_ball (by linarith) hyB, rfl⟩
  obtain ⟨i, t₁, ht₁, t₂, ht₂, σ, s1, s2, s3⟩ := ray_cover (X.rays_world hR e) X.dy (X.rs j) (hR.fork e _ (X.rs j)) hDo
    (c := fun p' => cds p.q (ang e) q v (ufd p l g) p') (Φ := atInfinity l.project)
    (fun p' => (contOn_atInfinity N29_7Fin.H_open hdf.continuousOn).mono (C.tr e p')) (fun p' => (injOn_atInfinity hi).mono (C.tr e p'))
    (fun a ha i₂ h1 h2 => by rw [← hR.cod e a (X.dy ha) i₂ h1]; exact C.str e b ρ m hBH _ hP a ha i₂ h1 h2) hr
  obtain ⟨ε, hε, κ, hκ, hF⟩ := hgm
  -- a small interval of time
  have hκc : ContinuousAt κ t := hF.cont.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
  have hev : ∀ᶠ r in 𝓝 t, r ∈ Icc (t - ε) (t + ε) ∧ κ r ∈ Icc t₁ t₂ ∧ c e r ∈ points l.dom :=
    by
    have a1 : ∀ᶠ r in 𝓝 t, r ∈ Icc (t - ε) (t + ε) := Icc_mem_nhds (by linarith) (by linarith)
    have a2 : ∀ᶠ r in 𝓝 t, κ r ∈ Icc t₁ t₂ := hκc.eventually_mem (hκ.symm ▸ Icc_mem_nhds ht₁ ht₂)
    exact a1.and (a2.and ((M.cont e).continuousAt.eventually_mem (l.dom.isOpen.mem_nhds hd)))
  obtain ⟨δ, hδ, h1⟩ := Metric.eventually_nhds_iff_ball.1 hev
  have hI : ∀ r ∈ Icc (t - δ / 2) (t + δ / 2), r ∈ Icc (t - ε) (t + ε) ∧ κ r ∈ Icc t₁ t₂ ∧ c e r ∈ points l.dom := fun r hr => h1 r (by
    rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1, hr.2])
  have ma : t - δ / 2 ∈ Icc (t - δ / 2) (t + δ / 2) := ⟨le_rfl, by linarith⟩
  refine ⟨t - δ / 2, by linarith, t + δ / 2, by linarith, i, σ ∘ κ, (s3 _ (hI _ ma).2.1).1.1, s1.comp (hF.cont.mono fun r hr => (hI r hr).1) fun r hr => (hI r hr).2.1,
    fun r hr r' hr' h => s2 (hI r hr).2.1 (hI r' hr').2.1 (hF.mono (hI r hr).1 (hI r' hr').1 h), fun r hr => ?_⟩
  obtain ⟨h2, h3⟩ := s3 _ (hI r hr).2.1
  refine ⟨⟨h2.1.le, h2.2⟩, M.run_eq (C.tr e i) ⟨h2.1.le, h2.2.le⟩ (hI r hr).2.2 (h3.trans ?_)⟩
  rw [hpth, hF.pos r (hI r hr).1]

/-- **An arm starts along each curve of its label.** -/
theorem ini (X : Smx p hk hG F w u T g c) (C : Cod p.q l q v x w (ufd p l g)) (hx : bk l u = x) (e : Side) (i : Ix q v) (hi : q i.1.1 = x) :
    ∃ t > 0, ∃ σ, σ 0 = 0 ∧ Along (cds p.q (ang e) q v (ufd p l g) i) (bth l c e) 0 t σ := by
  have hL := M.lok
  have hinj := cht_inj M.gd M.occ
  have hdf := cht_diff M.val
  obtain ⟨hx1, hx2⟩ := bk_mem (dom_cl hL M.mem)
  have hxH := (dom_iff hL (dom_cl hL M.mem)).2 M.mem
  rw [hx] at hx1 hx2 hxH
  obtain ⟨L, hLo, k1, k2, k3⟩ := N46_3Fin.beg_to X.pt (X.beg e)
  obtain ⟨g', hg, hR, hf⟩ := X.disk L hLo
  obtain ⟨ρ₀, hρ₀, σ₀, z0, hF⟩ := k3 g' (hg e) hf
  obtain ⟨m, η, hη, hfld⟩ := fld_near hk hL M.val hinj hLo hf hx1 (hx2.symm ▸ k1) (hx2.symm ▸ k2) (π * chi p.q)
  have hxW : x ∈ points (v i.1.2).1 := hi ▸ i.2
  obtain ⟨b, ρ, hρ, hB, hxB'⟩ := N27_5Fin.exists_ratball2 (O := (H ∩ ball x η) ∩ points (v i.1.2).1) ((N29_7Fin.H_open.inter isOpen_ball).inter (v i.1.2).1.isOpen)
    ⟨⟨hxH, mem_ball_self hη⟩, hxW⟩
  have hxB : x ∈ ball (ratC b) (ρ:ℝ) := ball_subset_ball (by linarith) hxB'
  have hBH : ball (ratC b) (ρ:ℝ) ⊆ H := (hB.trans inter_subset_left).trans inter_subset_left
  have hP := part_near hL hfld (hB.trans inter_subset_left)
  have hDo := M.proj_open hBH
  have hproj : l.project x = w := by show Complex.exp (l.liftMap x) = _; rw [hx2, X.pt]
  obtain ⟨i₂, w1, w2⟩ := (ratW_basis (univ : Set ℂ)).ex {w} _ isCompact_singleton isConnected_singleton hDo (singleton_subset_iff.2 ⟨x, hxB, hproj⟩) (subset_univ _)
  have w1 := w1 rfl
  obtain ⟨C₀, c1, c2, c3⟩ := C.ini e b ρ m hBH hxB _ hP i₂ w1 w2 i hi (hB.trans inter_subset_right)
  rw [hR.cod e w X.lab i₂ w1] at c3
  have hn : Nice (ray F (ang e) w (shift g' (π * chi p.q))) := by
    have := (X.rays_world hR e).nL w X.lab; exact this
  set T₀ := (ray F (ang e) w (shift g' (π * chi p.q))).exitTime (around (ratW _ i₂).1 w) with hT₀
  have hrid := hn.ridge w
  have hrid' : Ridge (ln F (aa e) w g') w := by have := ln_up (F := F) e w g'; unfold ln at this; rw [this] at hrid; exact hrid
  have e1 : C₀.map (atInfinity l.project) = Curve.ofFun fun r => pt (N29_12Fin.ini w (ln F (aa e) w g') T₀ r) := by
    rw [c3]
    refine (N29_12Fin.exit_arc hn (around (ratW _ i₂).1 w) w).trans ?_
    unfold arc
    have := ln_up (F := F) e w g'
    unfold ln at this
    rw [this]
    simp only [sub_zero, one_mul, zero_add]; rfl
  have hic := N29_12Fin.ini_continuous hrid' T₀
  have hmv : Mvs fun r => pt (N29_12Fin.ini w (ln F (aa e) w g') T₀ r) := fun a ha a' ha' haa => by
    obtain ⟨δ, hδ, -, h1⟩ := N29_12Fin.ini_arc (T := T₀) hrid' (show 0 < (a + a') / 2 by linarith [ha.1])
    by_contra hcon
    push Not at hcon
    have h2 : ∀ r ∈ Icc a a', N29_12Fin.ini w (ln F (aa e) w g') T₀ r = N29_12Fin.ini w (ln F (aa e) w g') T₀ a := fun r hr => OnePoint.coe_injective (hcon r hr)
    set δ' := min δ ((a' - a) / 2) with hδ'
    have hδ0 : 0 < δ' := lt_min hδ (by linarith)
    have hδ1 : δ' ≤ δ := min_le_left _ _
    have hδ2 : δ' ≤ (a' - a) / 2 := min_le_right _ _
    have h3 := h1 (x₁ := (a + a') / 2) ⟨by linarith, by linarith⟩ (x₂ := (a + a') / 2 + δ') ⟨by linarith, by linarith⟩
      ((h2 _ ⟨by linarith, by linarith⟩).trans (h2 _ ⟨by linarith, by linarith⟩).symm)
    linarith
  obtain ⟨τ, t1, t2, t3, t4, t5⟩ := follow_zero ((contOn_atInfinity N29_7Fin.H_open hdf.continuousOn).mono (c2.trans (image_mono hBH)))
    ((injOn_atInfinity hinj).mono (c2.trans (image_mono hBH))) hic.continuousOn hmv e1
  have i0 : (0:ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
  have i1 : (1:ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
  obtain ⟨σ₁, s1, s2, s3, s4, s5⟩ := pre_clk c1 (by
    obtain ⟨r, hr, hne⟩ := hmv 0 i0 1 i1 zero_lt_one
    refine ⟨τ r, t3 hr, fun h => hne ?_⟩
    show pt _ = pt _
    rw [← t5 r hr, ← t5 0 i0, t4, h])
  -- the clock of the arm
  obtain ⟨R, r0, r1, r2⟩ := fol_inv hF z0 hρ₀.le
  have hE : 0 < Real.exp (-T₀) := Real.exp_pos _
  have hσρ : 0 < σ₀ ρ₀ := by rw [← z0]; exact hF.mono ⟨le_rfl, hρ₀.le⟩ ⟨hρ₀.le, le_rfl⟩ hρ₀
  have hev : ∀ᶠ r in 𝓝[≥] (0:ℝ), r ∈ Icc 0 (σ₀ ρ₀) ∧ R r * Real.exp (-T₀) < 1 ∧ c e r ∈ points l.dom := by
    have hRc : ContinuousWithinAt R (Ici 0) 0 := (r2.cont 0 ⟨le_rfl, hσρ.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hσρ)
    have a1 : ∀ᶠ r in 𝓝[≥] (0:ℝ), r ∈ Icc 0 (σ₀ ρ₀) := Icc_mem_nhdsGE hσρ
    refine a1.and (.and ?_ ?_)
    · have h1 : Tendsto (fun r => R r * Real.exp (-T₀)) (𝓝[≥] 0) (𝓝 (R 0 * Real.exp (-T₀))) := hRc.mul_const _
      rw [r0, zero_mul] at h1
      exact h1.eventually_lt_const one_pos
    · exact ((M.cont e).continuousAt.eventually_mem (l.dom.isOpen.mem_nhds (by rw [M.zero e 0 le_rfl]; exact M.mem))).filter_mono nhdsWithin_le_nhds
  obtain ⟨δ, hδ, h1⟩ := Metric.mem_nhdsWithin_iff.1 hev
  have hI : ∀ r ∈ Icc 0 (δ / 2), r ∈ Icc 0 (σ₀ ρ₀) ∧ R r * Real.exp (-T₀) < 1 ∧ c e r ∈ points l.dom := fun r hr => h1 ⟨by
    rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1, hr.2], hr.1⟩
  have hR0 : ∀ r ∈ Icc 0 (δ / 2), 0 ≤ R r := fun r hr => by
    rw [← r0]; exact r2.mono.monotoneOn ⟨le_rfl, hσρ.le⟩ (hI r hr).1 hr.1
  have hRI : ∀ r ∈ Icc 0 (δ / 2), R r * Real.exp (-T₀) ∈ I := fun r hr => ⟨mul_nonneg (hR0 r hr) hE.le, (hI r hr).2.1.le⟩
  refine ⟨δ / 2, by linarith, fun r => σ₁ (τ (R r * Real.exp (-T₀))), by simp [r0, t4, s4], ?_, fun r hr r' hr' h => ?_, fun r hr => ?_⟩
  · exact s1.comp (t1.comp ((r2.cont.mono fun r hr => (hI r hr).1).mul continuousOn_const) hRI) fun r hr => t3 (hRI r hr)
  · exact s2 (t3 (hRI r hr)) (t3 (hRI r' hr')) (t2 (hRI r hr) (hRI r' hr') (mul_lt_mul_of_pos_right (r2.mono (hI r hr).1 (hI r' hr').1 h) hE))
  have m1 := t3 (hRI r hr)
  have h2 : σ₁ (τ (R r * Real.exp (-T₀))) < 1 := (s2 m1 (t3 i1) (t2 (hRI r hr) i1 (hI r hr).2.1)).trans_le (s3 (t3 i1)).2
  refine ⟨⟨(s3 m1).1, h2⟩, ?_⟩
  refine M.run_eq (C.tr e i) (s3 m1) (hI r hr).2.2 ?_
  rw [s5 _ m1, t5 _ (hRI r hr)]
  refine congrArg pt (Eq.trans ?_ (r2.pos r (hI r hr).1))
  rcases (hR0 r hr).eq_or_lt with h3 | h3
  · rw [← h3, zero_mul, N29_12Fin.ini_nonpos le_rfl, N29_12Fin.ini_nonpos le_rfl]
  · rw [N29_12Fin.ini_pos (mul_pos h3 hE), N29_12Fin.ini_pos h3, Real.log_mul h3.ne' hE.ne', Real.log_exp]
    congr 1; ring

/-- **The arms follow the curves of the list.** -/
theorem rdc {K : ℝ} (hq : p.q = dual K) (X : Smx p hk hG F w u T g c) (C : Cod p.q l q v x w (ufd p l g)) (hx : bk l u = x) : Rdc K p l g c q v x := by
  refine ⟨fun e i hi => ?_, fun e t ht hd => ?_⟩
  · rw [← hq]; exact M.ini X C hx e i hi
  · rw [← hq]; exact M.cover X C e ht hd

end Smp
end IGBlueprint.Lib.N53_1Fin
