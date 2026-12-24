import IGBlueprint.Lib.N78_MzoDif
import IGBlueprint.Lib.N78_MzeGo
import IGBlueprint.Lib.N11_4GeoArcs

/-!
# Node 78.1, `cx_mass`: `FarStep` from its three parts

`farStep_of`: `RayFarStep`, `PathFarStep` and `PoleFarStep` give `FarStep`. The chart of the record is a map into the half plane off each of the three lines. Along `L` and `Lh` the density of the
record has the boundary values of the density of this ray alone (`ray_diff`), along `Cn`, a part of `X`, those of the density of `X` (`path_same`, `near_diff`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Mzo

open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.E3 IGBlueprint.Lib.N78_Mva IGBlueprint.Lib.N78_Mxf IGBlueprint.Lib.N78_Mzg IGBlueprint.Lib.N78_Mzd
open IGBlueprint.Lib.N78_Mvc (OnWide)
open IGBlueprint.Lib.N78_Mct (SetRec setRec_trace)
open IGBlueprint.Lib.N78_Myr (text_rec rec_kern cut_open)

attribute [-instance] IGBlueprint.curveTopology

/-- A landing ray ends at its landing point. -/
theorem ae_fin {q : ℝ} {w : Word} {z : ℂ} {θ : ℝ} (hq : flowing q) (hz : z ∈ H) : ∀ᵐ h ∂w.field q, ∀ y : ℝ, GapLands z (seedLine q w z θ h) y →
    (seedCurve q w z θ h).finish = realPt y := by
  have h1 := N62_2Fin.ae_wlk (θ := θ) hq (N7_1H.stepsOf_valid q w) hz
  rw [N43_2Fin.law_stepsOf] at h1
  filter_upwards [h1] with h ⟨p, a⟩ y hy
  have e : seedLine q w z θ h = halfRay q θ (N7_1H.stepsOf q w) z h := congrFun (N78_Myu.line_ray hz) h
  rw [N78_Mpk.seedCurve_eq hz, a.finish]
  have h2 := N43_2Fin.lands_iff.1 (show N43_2Fin.Lands q θ (N7_1H.stepsOf q w) z h (realPt y) by have h3 := hy.2.1; rw [e] at h3; exact h3)
  have hP := N43_2Fin.path_of_fine a.fine
  have : (late (N25_6Fin.Alive (around hWin z) (halfRay q θ (N7_1H.stepsOf q w) z h))).NeBot := N43_2Fin.neBot_late hP.ne hP.op
  exact tendsto_nhds_unique a.lim h2

/-- A run along the last part of `X` is a run along `X`. -/
theorem part_wide {X : Curve} (hX : X.Simple) {t' : ℝ} (h0 : 0 ≤ t') (h1 : t' < 1) {φ : ℂ → ℂ} {τ : ℝ → ℝ} {s t : ℝ} (h : Along φ (X.part t' 1) τ s t)
    (hm : StrictMonoOn τ (Ioo s t) ∨ StrictAntiOn τ (Ioo s t)) : ∃ τ', OnWide φ X τ' s t ∧ (StrictMonoOn τ' (Ioo s t) ∨ StrictAntiOn τ' (Ioo s t)) := by
  have hmem : ∀ x ∈ Icc (0 : ℝ) 1, t' + (1 - t') * x ∈ Icc (0 : ℝ) 1 := fun x hx =>
    ⟨by nlinarith [mul_nonneg (sub_nonneg.2 h1.le) hx.1], by nlinarith [mul_nonneg (sub_nonneg.2 h1.le) (sub_nonneg.2 hx.2)]⟩
  obtain ⟨θ, t1, t2, t3, -, -, -, t7⟩ := N11_4Ar.run_ofFun_inj (G := fun x => X.run (t' + (1 - t') * x))
    (((N17_2Window.continuous_run X).comp (by fun_prop)).continuousOn) fun x hx y hy e => by
      have := hX (hmem x hx) (hmem y hy) e
      have h2 : (1 - t') * (x - y) = 0 := by linarith
      rcases mul_eq_zero.1 h2 with h3 | h3 <;> linarith
  have hI : MapsTo τ (Ioo s t) (Icc 0 1) := fun x hx => (h.2 x hx).1
  have hp : (0 : ℝ) < 1 - t' := by linarith
  refine ⟨fun x => t' + (1 - t') * θ (τ x), ⟨continuousOn_const.add (continuousOn_const.mul (t2.comp h.1 hI)), fun x hx => ⟨hmem _ (t3 (hI hx)), ?_⟩⟩, ?_⟩
  · rw [(h.2 x hx).2]; exact t7 _ (hI hx)
  · refine hm.imp (fun hm x hx y hy hxy => ?_) fun hm x hx y hy hxy => ?_
    · have := t1 (hI hx) (hI hy) (hm hx hy hxy)
      show t' + (1 - t') * θ (τ x) < t' + (1 - t') * θ (τ y)
      nlinarith
    · have := t1 (hI hy) (hI hx) (hm hx hy hxy)
      show t' + (1 - t') * θ (τ y) < t' + (1 - t') * θ (τ x)
      nlinarith

/-- Changing the property of the walls. -/
theorem FarOff.imp {q θ : ℝ} {g : ℂ → ℝ} {c : Curve} {O O' : ℝ → Prop} (h : FarOff q g c θ O) (hO : ∀ x, O' x → O x) : FarOff q g c θ O' :=
  fun φ a h1 h2 h3 h4 s' t' m h5 h6 h7 h8 => h φ a h1 h2 h3 h4 s' t' m h5 h6 h7 fun x hx => hO _ (h8 x hx)

/-- **`FarStep`** from its three parts. -/
theorem farStep_of (hR : RayFarStep) (hX : PathFarStep) (hP : PoleFarStep) : FarStep := by
  intro p hp j σ zm zh hm hh Cn hCn S hS g hg
  set w := movingWord p j with hw
  have hq := hp.1
  have hl : w.legal := N78_Moc.moving_legal hp j
  have hrd : w.ready := N78_Mst.moving_ready p hp j
  obtain ⟨g₁, R₁⟩ := ray_rec (w := w) (θ := 0) N78_Mth.seedThin hq hm
  obtain ⟨g₃, R₃⟩ := ray_rec (w := w) (θ := turn p j σ) N78_Mth.seedThin hq hh
  obtain ⟨gX, R₀, -⟩ := line_wide hq hl
  have d₁ := ray_diff hp hm hh hCn hS hg (fun y => y.1.1) (by fun_prop) (fun _ => rfl) (fun _ _ hx => .inl (.inl (.inl hx))) R₁
  have d₃ := ray_diff hp hm hh hCn hS hg (fun y => y.1.2.2) (by fun_prop) (fun _ => rfl) (fun _ _ hx => .inl (.inr hx)) R₃
  filter_upwards [d₁, d₃, path_same hp hm hh hCn hS hg R₀, hR p.q w zm 0 hq hl hm g₁ R₁, hR p.q w zh _ hq hl hh g₃ R₃, hX p.q w hq hl gX R₀, hP p.q w zm hq hl hm g₁ R₁,
    N78_Mze.goes_on hp j σ hm hCn, N78_Mco.seedCurve_eq (w := w) (θ := 0) hq hm, N78_Mco.seedCurve_eq (w := w) (θ := turn p j σ) hq hh,
    ae_fin (w := w) (θ := 0) hq hm, ae_fin (w := w) (θ := turn p j σ) hq hh, N79_1PosSta.ae_graph hq hrd, N78_Mom.ae_chordX hq hl, hCn.2.1]
    with h D₁ D₃ DX v₁ v₃ vX vP hgo e₁ e₃ f₁ f₃ hs hc hmer hJ ⟨yh, hyh⟩
  obtain ⟨hRo, hsame⟩ := DX hJ
  intro r φ a hch s' t' m hst' hc' hwall hin s t hst hct
  have hch0 := hch
  obtain ⟨z₀, hz₀, hd, hi, him, la⟩ := hch0
  have hφR : MapsTo φ H (H \ recSet zm zh r) := fun u hu => connectedComponentIn_subset _ _ (him ▸ mem_image_of_mem φ hu)
  have off : ∀ {c : Curve}, c.finiteTrace ⊆ recSet zm zh r → MapsTo φ H (H \ c.finiteTrace) := fun hcs u hu => ⟨(hφR hu).1, fun h' => (hφR hu).2 (hcs h')⟩
  have a₁ : N62_2Fin.curveOf zm (seedLine p.q w zm 0 h) = Ray.limitPath hWin zm r.1.1 := e₁
  have a₃ : N62_2Fin.curveOf zh (seedLine p.q w zh (turn p j σ) h) = Ray.limitPath hWin zh r.1.2.2 := e₃
  have s₁ : (Ray.limitPath hWin zm r.1.1).finiteTrace ⊆ recSet zm zh r := fun x hx => .inl (.inl (.inl hx))
  have s₂ : r.1.2.1.finiteTrace ⊆ recSet zm zh r := fun x hx => .inl (.inl (.inr hx))
  have s₃ : (Ray.limitPath hWin zh r.1.2.2).finiteTrace ⊆ recSet zm zh r := fun x hx => .inl (.inr hx)
  have on : ∀ {c : Curve} {τ : ℝ → ℝ}, Along φ c τ s t → ∀ x ∈ Ioo s t, φ (x : ℂ) ∈ c.finiteTrace := fun hτ x hx => ⟨_, (hτ.2 x hx).1, (hτ.2 x hx).2.symm⟩
  refine ⟨?_, ?_, ?_⟩
  · -- the seed line `L`
    have key : FarOff p.q (g₁ (seedLine p.q w zm 0 h)) (N62_2Fin.curveOf zm (seedLine p.q w zm 0 h)) 0 (Inner zm zh r.1) := by
      rcases hgo hJ with h1 | ⟨⟨y, hy⟩, -, -⟩
      · exact (vP hJ h1).imp fun _ _ => trivial
      · refine (v₁ y hy).imp fun x hx => hx y (.inl (.inl ?_))
        exact ⟨1, ⟨zero_le_one, le_rfl⟩, f₁ y hy⟩
    rw [a₁] at key
    refine val_of (key φ a hd hi (off s₁) la s' t' m hst' hc' hwall hin s t hst hct) fun τ hτ _ => D₁ φ a hch s t hct ?_
    rw [a₁]; exact on hτ
  · -- the continuation
    obtain ⟨t₀, t₁, h0, h1, h2, h3⟩ := hJ
    have hr : r.1.2.1 = (graphPath p.q w h).part t₁ 1 := N78_Myu.joined_rest hs.1 hc.2.1 h0 h1 h2 h3 (hmer (N78_Myu.Joined.merged hs.1 ⟨t₀, t₁, h0, h1, h2, h3⟩))
    rw [hr] at s₂ ⊢
    refine val_of (vX t₁ ⟨(h0.trans h1).le, h2⟩ φ a hd hi (off s₂) la s' t' m hst' hc' hwall (fun _ _ => trivial) s t hst hct) fun τ hτ hmo => ?_
    have h4 : t₁ < 1 := h2.lt_of_ne fun h4 => by
      obtain ⟨x, hx⟩ := exists_between hst
      have h5 : pt (φ x) ∈ ((graphPath p.q w h).part t₁ 1).trace := ⟨_, (hτ.2 x hx).1, (hτ.2 x hx).2.symm⟩
      rw [N47_3Fin.trace_part _ (h0.trans h1).le h2 le_rfl, h4, Icc_self, image_singleton, mem_singleton_iff, hc.2.1] at h5
      exact OnePoint.coe_ne_infty _ h5
    obtain ⟨τ', w1, w2⟩ := part_wide hs.1 (h0.trans h1).le h4 hτ hmo
    exact fun x hx => near_diff hs.1 hRo hsame hch hct w1 w2 hx
  · -- the held line
    have key : FarOff p.q (g₃ (seedLine p.q w zh (turn p j σ) h)) (N62_2Fin.curveOf zh (seedLine p.q w zh (turn p j σ) h)) (turn p j σ) (Inner zm zh r.1) := by
      refine (v₃ yh hyh).imp fun x hx => hx yh (.inr ?_)
      exact ⟨1, ⟨zero_le_one, le_rfl⟩, f₃ yh hyh⟩
    rw [a₃] at key
    refine val_of (key φ a hd hi (off s₃) la s' t' m hst' hc' hwall hin s t hst hct) fun τ hτ _ => D₃ φ a hch s t hct ?_
    rw [a₃]; exact on hτ

end IGBlueprint.Lib.N78_Mzo
