import IGBlueprint.Lib.N24_3FinRead
import IGBlueprint.Lib.N24_3FinWin
import IGBlueprint.Lib.N22_1FinPathMeas
import IGBlueprint.Lib.CurvePartClock

/-! # Node 24.3: the image of a stopped ray

For a ray stopped at the exit from `B`, its image is stopped at the exit from the image window, at
the image time (`exit_img`), is admissible (`adm_ray`), has the image trace as a directed curve
(`path_img`), and the inverse chart gives back the ray (`ray_inv`). -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped NNReal Real

namespace IGBlueprint.Lib.N24_3Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N22_1Fin

section Ray
variable {U V : Set ℂ} {f g : ℂ → ℂ} {a : ℂ → ℝ} {C O : Set ℂ} {h : ℝ} {C' O' : Set ℂ} {h' : ℝ}
  (S : Setup U V f g a C O h C' O' h') {e : PlaneRay} {T : ℝ} (m : Emb f C C' e T)

omit S in
include m in
theorem Emb.mono {r : ℝ} (hr : r ≤ T) : Emb f C C' e r :=
  ⟨N30_1PastGeometry.geometricTo_mono m.geo hr,(trace_mono e hr).trans m.sub,(image_mono (trace_mono e hr)).trans m.sub'⟩

omit S in
include m in
theorem Emb.congr {e' : PlaneRay} (hs : SamePast e e' T) : Emb f C C' e' T := by
  have h1 := hs.trace le_rfl
  exact ⟨hs.geometricTo m.geo,h1 ▸ m.sub,h1 ▸ m.sub'⟩

theorem clk_congr {e' : PlaneRay} (hs : SamePast e e' T) {s : ℝ} (h1 : s ≤ T) : clk f e' s = clk f e s := by
  unfold clk; rw [hs.trace h1]

include S m

/-- Only the past enters the image ray. -/
theorem img_congr {e' : PlaneRay} (hs : SamePast e e' T) : imgRay f a h e' T = imgRay f a h e T := by
  have m' := m.congr hs
  have hb : ∀ r, back f e' T r = back f e T r := fun r => by
    refine (clk_strict S m).injOn (back_le S m' r) (back_le S m r) ?_
    rw [← clk_congr hs (back_le S m' r),clk_back S m',clk_back S m,clk_congr hs le_rfl]
  have hl := fun r => back_le S m r
  unfold imgRay PlaneRay.V
  simp only [hb,PlaneRay.mk.injEq]
  refine ⟨funext fun r => ?_,funext fun r => ?_,funext fun r => ?_⟩
  · rw [hs.trace (hl r),hs.U (hl r)]
  · rw [hs.trace (hl r),hs.U (hl r),hs.X (hl r)]
  · rw [hs.η (hl r)]

/-- The past of the image ray is the image of the past. -/
theorem img_past {r : ℝ} (hr : r ≤ T) : (imgRay f a h e T).absolute (clk f e r) = imgRay f a h e r := by
  have m' := m.mono hr
  have hb : ∀ u, back f e T (min (clk f e r) u) = back f e r u := fun u => by
    refine (clk_strict S m).injOn (back_le S m _) ((back_le S m' u).trans hr) ?_
    rw [clk_back S m,clk_back S m',min_eq_left ((min_le_left _ _).trans (clk_le S m hr)),min_comm]
  unfold imgRay PlaneRay.absolute
  simp only [PlaneRay.mk.injEq]
  refine ⟨funext fun u => ?_,funext fun u => ?_,funext fun u => ?_⟩ <;> simp only [Function.comp,hb]

/-- The history form of the previous statement. -/
theorem img_hist {r : ℝ} (hr : r ≤ T) : (imgRay f a h e T).absolute (clk f e r) = imgRay f a h (e.absolute r) r := by
  rw [img_past S m hr,img_congr S (m.mono hr) (SamePast.absolute e r)]

theorem img_frozen : (imgRay f a h e T).absolute (clk f e T) = imgRay f a h e T := img_past S m le_rfl

/-- The inverse chart gives back the history. -/
theorem hist_inv {r : ℝ} (hr : r ≤ T) :
    (imgRay g (fun z => -a (f z)) h' ((imgRay f a h e T).absolute (clk f e r)) (clk f e r)) = e.absolute r := by
  have m' := m.mono hr
  rw [img_past S m hr]
  have h1 := img_img S m'
  have h2 := img_frozen S.symm (Emb.img S m')
  rw [clk_img S m' le_rfl] at h2
  rw [← h2]
  exact h1.absolute_eq le_rfl

end Ray

/-- The chart, the levels, and the window. -/
structure Ctx (U V : Window) (f g : ℂ → ℂ) (a : ℂ → ℝ) (C O : Set ℂ) (h : ℝ) (C' O' : Set ℂ) (h' : ℝ) (B : Window) : Prop where
  S : Setup (points U) (points V) f g a C O h C' O' h'
  exB : exitWindow B U
  sC : closure (points B) ⊆ C
  sC' : f '' closure (points B) ⊆ C'

variable {U V : Window} {f g : ℂ → ℂ} {a : ℂ → ℝ} {C O : Set ℂ} {h : ℝ} {C' O' : Set ℂ} {h' : ℝ} {B : Window}
  (X : Ctx U V f g a C O h C' O' h' B)
include X

theorem Ctx.le : B ≤ U := le_of_inside X.exB.2.2

theorem Ctx.pts : points (win (f '' points B)) = f '' points B := img_points X.S.c X.le

theorem Ctx.symm : Ctx V U g f (fun z => -a (f z)) C' O' h' C O h (win (f '' points B)) := by
  have h1 := img_closure X.S.c X.exB.2.2
  refine ⟨X.S.symm,img_exit X.S.c X.exB,?_,?_⟩
  · rw [X.pts,h1]; exact X.sC'
  · rw [X.pts,h1,X.S.c.image_image X.exB.2.2.2]; exact X.sC

theorem Ctx.back_win : win (g '' points (win (f '' points B))) = B := by
  rw [X.pts,X.S.c.image_image (show points B ⊆ points U from X.le)]
  exact TopologicalSpace.Opens.ext B.isOpen.interior_eq

variable {p : Seed} {e : PlaneRay} (hA : Adm p B e)

omit X in
/-- The image of a stopped ray. -/
def imgE (f : ℂ → ℂ) (a : ℂ → ℝ) (h : ℝ) (B : Window) (e : PlaneRay) : PlaneRay := imgRay f a h e (e.exitTime B)

include hA

theorem emb_of : Emb f C C' e (e.exitTime B) := by
  have h1 := hA.trace_subset X.exB.1 (le_refl _)
  exact ⟨hA.geometricTo_le le_rfl,h1.trans X.sC,(image_mono h1).trans X.sC'⟩

theorem exit_img : (imgE f a h B e).exitTime (win (f '' points B)) = clk f e (e.exitTime B) ∧
    (∀ r < clk f e (e.exitTime B), (imgE f a h B e).η r ∈ f '' points B) ∧ (imgE f a h B e).η (clk f e (e.exitTime B)) ∉ f '' points B := by
  have m := emb_of X hA
  have hl := hA.leaves
  have hin : e.η (e.exitTime B) ∈ points U := X.S.cl.KU (m.sC le_rfl) (mem_insert_of_mem _ ⟨_,self_mem_Iic,rfl⟩)
  have h1 : (imgE f a h B e).η (clk f e (e.exitTime B)) ∉ f '' points B := by
    show (imgRay f a h e _).η _ ∉ _
    rw [img_eta X.S m le_rfl]
    rintro ⟨y,hy,hye⟩
    exact hl.1 (X.S.c.bij.injOn (X.le hy) hin hye ▸ hy)
  have h2 : ∀ r < clk f e (e.exitTime B), (imgE f a h B e).η r ∈ f '' points B := fun r hr => by
    obtain ⟨s,hs,rfl⟩ := exists_clk X.S m hr.le
    have h3 : s < e.exitTime B := lt_of_le_of_ne hs fun h4 => absurd hr (by rw [h4]; exact lt_irrefl _)
    show (imgRay f a h e _).η _ ∈ _
    rw [img_eta X.S m hs]
    exact ⟨_,hl.2 s h3,rfl⟩
  refine ⟨?_,h2,h1⟩
  unfold PlaneRay.exitTime
  rw [X.pts]
  refine IsLeast.csInf_eq ⟨h1,fun r hr => ?_⟩
  by_contra! h3
  exact hr (h2 r h3)

theorem adm_ray : Adm p (win (f '' points B)) (imgE f a h B e) := by
  have m := emb_of X hA
  obtain ⟨h1,h2,h3⟩ := exit_img X hA
  refine ⟨⟨?_,?_,?_⟩,?_,fun hρ => ?_⟩
  · rw [h1,X.pts]; exact h3
  · rw [h1,X.pts]; exact h2
  · show (imgE f a h B e).absolute _ = _
    rw [h1]; exact img_frozen X.S m
  · rw [h1]; exact ⟨geo_img X.S m,coherent_img X.S m hA.2.1.2⟩
  · rw [h1]; exact passive_img X.S m (hA.2.2 hρ)

/-- **The inverse chart gives back the ray.** -/
theorem ray_inv : imgE g (fun z => -a (f z)) h' (win (f '' points B)) (imgE f a h B e) = e := by
  have m := emb_of X hA
  have h1 := hist_inv X.S m le_rfl
  rw [img_frozen X.S m] at h1
  show imgRay g _ h' _ ((imgE f a h B e).exitTime _) = e
  rw [(exit_img X hA).1]
  exact h1.trans hA.fixed

theorem clk_inv : clk g (imgE f a h B e) ((imgE f a h B e).exitTime (win (f '' points B))) = e.exitTime B := by
  rw [(exit_img X hA).1]; exact clk_img X.S (emb_of X hA) le_rfl

end IGBlueprint.Lib.N24_3Fin
