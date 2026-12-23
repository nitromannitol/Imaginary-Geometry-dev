import IGBlueprint.Lib.N65_4FinT2
import IGBlueprint.Lib.N53_1FinPrs
import IGBlueprint.Lib.N64_3FinLcs
import IGBlueprint.Lib.N69_1FinDefs
import IGBlueprint.Lib.N50_2FinYTrf

/-!
# Node 69.1: near an interior point the field of the half-plane is a field of the plane

`near_ae`: for almost every outward field `h` there is a sample `x` of the whole-plane field with a given almost sure property such that near the point `z`
the field `h - π χ` is `x` modulo the period, and the rays from `z` with countably many angles start as the rays of `x` from the origin.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N69_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_4Fin (sd nf plaw pos Nice ray Germ)
open IGBlueprint.Lib.N36_2Fin (stp ae_codeO restrict_two codeO_congr exit_trk)
open IGBlueprint.Lib.N43_1Fin (codeO Pair ratW ratW_basis RatIx Trk)
open IGBlueprint.Lib.N43_2Fin (Xr Lv)
open IGBlueprint.Lib.N29_11Fin (Stp)
open IGBlueprint.Lib.N28_2Fin (moveField_apply)
open IGBlueprint.Lib.N64_3Fin (Good)

variable {k α : ℝ} {b : Steps} {z : ℂ} {h : HField}

theorem maps_top (z : ℂ) : ∀ w ∈ points (⊤ : Window), w + z ∈ points (⊤ : Window) := fun _ _ => trivial

theorem pull_restr {U V : Window} (hV : V ≤ U) {G : ℂ → ℂ} {a : ℂ → ℝ} (h1 : DifferentiableOn ℂ G H) (h2 : InjOn G H) (h3 : MapsTo G H (points V))
    (h4 : ContinuousOn a H) (h : Fld U) : pullAdd hWin G a (restrictField V h) = pullAdd hWin G a h := by
  rw [← N27_3Fin.pullAdd_self hV]
  refine (N4_6FieldCompose.pullAdd_comp (U := U) (V := V) (W := hWin) (f := fun u => u) (g := G) (a := fun _ => 0) (b := a) differentiableOn_id
    (fun _ _ _ _ h => h) (fun _ hz => hV hz) continuousOn_const h1 h2 h3 h4 h).trans ?_
  congr 1
  funext z; exact zero_add _

theorem pull_shft {U : Window} {G : ℂ → ℂ} {a : ℂ → ℝ} (h1 : DifferentiableOn ℂ G H) (h2 : InjOn G H) (h3 : MapsTo G H (points U))
    (h4 : ContinuousOn a H) (h : Fld U) (c : ℝ) : pullAdd hWin G a (shift h c) = shift (pullAdd hWin G a h) c := by
  rw [← N50_2Fin.LowY.id_shift c h, ← N50_2Fin.LowY.id_shift c (pullAdd hWin G a h)]
  rw [N4_6FieldCompose.pullAdd_comp (U := U) (V := U) (W := hWin) (f := fun u => u) (g := G) (a := fun _ => c) (b := a) differentiableOn_id
    (fun _ _ _ _ h => h) (fun _ hz => hz) continuousOn_const h1 h2 h3 h4 h]
  rw [N4_6FieldCompose.pullAdd_comp (U := U) (V := hWin) (W := hWin) (f := G) (g := fun u => u) (a := a) (b := fun _ => c) h1 h2 h3 h4
    differentiableOn_id (fun _ _ _ _ h => h) (fun _ hz => hz) continuousOn_const h]
  congr 1
  funext z; exact add_comm _ _

theorem rep_nf {r : ℝ} (hr : 0 < r) (z : ℂ) (c : ℝ) (y : PlaneField) : ∃ m : ℤ, (nf r z c y).rep = shift (moveField ⊤ z c y) (m * r) :=
  ⟨_, N21_2.rep_reduce hr _⟩

theorem move_top (z : ℂ) (c d : ℝ) (y : PlaneField) : shift (moveField ⊤ z c y) d = moveField ⊤ z (c + d) y := by
  refine N25_2.fld_ext fun φ => ?_
  rw [N25_2Pin.shift_apply, moveField_apply (maps_top z), moveField_apply (maps_top z)]
  ring

/-- The field at `z` with another constant. -/
theorem nf_shift {r : ℝ} (hr : 0 < r) (z : ℂ) (c d : ℝ) (y : PlaneField) : reduceField r (shift (nf r z c y).rep d) = nf r z (c + d) y := by
  obtain ⟨m, hm⟩ := rep_nf hr z c y
  rw [hm, show shift (shift (moveField ⊤ z c y) (m * r)) d = shift (shift (moveField ⊤ z c y) d) (m * r) by unfold shift; abel,
    N28_4Fin.reduce_shift_int, move_top]; rfl

/-- The two fields in one chart near `z`. -/
def Agr (r : ℝ) (z : ℂ) (c : ℝ) (V : Window) (h : HField) (x : PlaneField) : Prop :=
  ∃ j : ℤ, ∀ (G : ℂ → ℂ) (a : ℂ → ℝ), DifferentiableOn ℂ G H → InjOn G H → (∀ w ∈ H, G w + z ∈ points V) → ContinuousOn a H →
    pullAdd hWin (fun w => G w + z) a h = shift (pullAdd hWin G a x) (c + j * r)

/-- The ray of `h` starts as the ray `e` moved to `z`. -/
def Starts (k α : ℝ) (b : Steps) (z : ℂ) (h : HField) (e : PlaneRay) : Prop :=
  ∃ T ∈ Lv k α b z h, ∃ T' : ℝ, ∃ ι : Iic T ≃o Iic T', ∀ s (hs : s < T), Germ (Xr k α b z h) (pos e z) s (ι ⟨s, hs.le⟩)

theorem agr_of {r : ℝ} (hr : 0 < r) {V : Window} (hV : V ≤ hWin) {y : PlaneField} (c : ℝ) (H1 : fieldCongr r (restrictField V h) (restrictField V y)) :
    Agr r z c V h (nf r z (-c) y).rep := by
  obtain ⟨m, hm⟩ := rep_nf hr z (-c) y
  obtain ⟨j, hj⟩ := H1
  refine ⟨-j - m, fun G a d1 d2 d3 d4 => ?_⟩
  have d1' : DifferentiableOn ℂ (fun w => G w + z) H := d1.add_const z
  have d2' : InjOn (fun w => G w + z) H := fun x hx y hy e => d2 hx hy (add_right_cancel e)
  have e1 := pull_restr hV d1' d2' d3 d4 h
  have e2 := pull_restr (le_top : V ≤ ⊤) d1' d2' d3 d4 y
  rw [hj, pull_shft d1' d2' d3 d4, e1] at e2
  have e3 : pullAdd hWin G a (moveField ⊤ z (-c) y) = shift (pullAdd hWin (fun w => G w + z) a y) (-c) := by
    refine (N4_6FieldCompose.pullAdd_comp (U := ⊤) (V := ⊤) (W := hWin) (f := fun u => u + z) (g := G) (a := fun _ => -c) (b := a)
      (differentiableOn_id.add_const z) (fun _ _ _ _ h => add_right_cancel h) (maps_top z) continuousOn_const d1 d2 (fun _ _ => mem_univ _) d4 y).trans ?_
    rw [← N50_2Fin.LowY.id_shift, N4_6FieldCompose.pullAdd_comp (U := ⊤) (V := hWin) (W := hWin) (f := fun w => G w + z) (g := fun u => u) (a := a)
      (b := fun _ => -c) d1' d2' (fun _ _ => mem_univ _) d4 differentiableOn_id (fun _ _ _ _ h => h) (fun _ hz => hz) continuousOn_const y]
    congr 1
    funext w; exact add_comm _ _
  rw [hm, pull_shft d1 d2 (fun _ _ => mem_univ _) d4, e3, ← e2]
  simp only [N25_2Pin.shift_shift]
  rw [show (j:ℝ) * r + -c + m * r + (c + ((-j - m : ℤ) : ℝ) * r) = 0 by push_cast; ring, N25_2Pin.shift_zero]

theorem starts_of (hk : flowing k) (hG : Good k α b z h) {l : RatIx (points hWin)} (hl : z ∈ points (ratW (points hWin) l).1) {e : PlaneRay} (he : Nice e)
    (H1 : codeO (sd k) z (α * (sd k).σ) (ratW (points hWin) l).1 (ratW (points hWin) l).2 (restrictField (ratW (points hWin) l).2 h) =
      stp e (ratW (points hWin) l).1 z) : Starts k α b z h e := by
  have hr := hG.1.2 l hl
  obtain ⟨T, hT, -, -, x, e1⟩ := hr
  have x₀ : Trk (Xr k α b z h) z T := x
  have ex : x₀.crv = x.crv := rfl
  obtain ⟨n, S, a1⟩ := N65_4Fin.stp_ray hG hT x₀
  obtain ⟨T', -, -, x', e2⟩ := exit_trk he hl ((ratW_basis (points hWin)).pair l).ins.1
  have hg := (he.full.can.2 T').1
  have S' : Stp e T' (x'.crv.map (translate (-z))) := by
    refine ⟨hg, fun s _ => ?_, ?_⟩
    · obtain ⟨d, hd, c1, c2⟩ := (he.ridge z).arc s
      exact ⟨d, hd, (c1.sub continuousOn_const).congr fun r _ => (add_sub_cancel_right (e.η r) z).symm, fun p hp q hq E =>
        c2 hp hq (show e.η p + z = e.η q + z by rw [E])⟩
    · have hc : x'.crv = (e.prefixTo T').map (translate z) := by
        rw [N30_1RayPrefix.prefixTo_map_eq_raw hg z]; rfl
      rw [hc, N17_2Chart.map_map isCompact_univ isCompact_univ (subset_univ _) (N5_2.continuous_translate _).continuousOn (mapsTo_univ _ _)
        (N5_2.continuous_translate _).continuousOn, show translate (-z) ∘ translate z = id from funext fun p => N65_4Fin.trn _ p, N1_1.map_id]
  have H2 : x₀.crv = x'.crv := ex.trans <| e1.symm.trans (H1.trans e2)
  rw [H2] at S
  obtain ⟨ι, hι⟩ := S.iso S' z
  refine ⟨T, hT, T', ι, fun s hs => (N65_4Fin.germ_eq ?_).trans (hι s hs)⟩
  filter_upwards [Iio_mem_nhds hs] with r hr using (a1 r (le_of_lt hr)).symm

/-- **Near an interior point.** -/
theorem near_ae (hk : flowing k) (hb : b.valid) (hz : z ∈ H) {Good' : WPField (sd k).r → Prop} (hG : ∀ᵐ x ∂wpField (sd k).r, Good' x)
    {F : WPField (sd k).r → PlaneRay} (hF : PlaneVersion (sd k) F) {A : Set ℝ} (hA : A.Countable) (c : ℝ) :
    ∀ᵐ h ∂b.law, ∃ x : WPField (sd k).r, Good' x ∧ (∃ V : Window, z ∈ points V ∧ V ≤ hWin ∧ Agr (sd k).r z c V h x.rep) ∧
      ∀ α ∈ A, Starts k α b z h (F (reduceField (sd k).r (shift x.rep (α * (sd k).σ + c)))) := by
  have hw := ratW_basis (points hWin)
  obtain ⟨l, l1, l2⟩ := hw.ex {z} (points hWin) isCompact_singleton isConnected_singleton hWin.isOpen (singleton_subset_iff.2 hz) subset_rfl
  have hzl : z ∈ points (ratW (points hWin) l).1 := l1 rfl
  set W := ratW (points hWin) l with hW
  have hp : Pair (points hWin) W := hw.pair l
  have hV : W.2 ≤ hWin := subset_closure.trans l2
  have hr : 0 < (sd k).r := N21_2.seed_r_pos (N28_4Fin.good hk)
  have h1 : ∀ᵐ y ∂plaw (sd k), Good' (nf (sd k).r z (-c) y) := by
    have := hG
    rw [← N28_4Fin.law_nf (N28_4Fin.good hk) z (-c)] at this
    exact ae_of_ae_map (N28_4Fin.measurable_nf _ _ _).aemeasurable this
  have h2 : ∀ᵐ y ∂plaw (sd k), ∀ α ∈ A, codeO (sd k) z (α * (sd k).σ) W.1 W.2 (restrictField W.2 y) = stp (ray F α z y) W.1 z ∧ Nice (ray F α z y) :=
    (ae_ball_iff hA).2 fun α _ => (ae_codeO hk hF (hp.mono (subset_univ _)) hzl).and (N28_4Fin.ae_ray hk hF α z)
  have h3 := N53_1Fin.to_half' hk (m := b.mean) (N25_6Fin.mean_spec hb).1 (V := W.2) (hp.inside subset_rfl) ⟨z, subset_closure.trans hp.ins.2 hzl⟩
    (Q := fun f => ∃ y : PlaneField, (Good' (nf (sd k).r z (-c) y) ∧ ∀ α ∈ A, codeO (sd k) z (α * (sd k).σ) W.1 W.2 (restrictField W.2 y) =
      stp (ray F α z y) W.1 z ∧ Nice (ray F α z y)) ∧ fieldCongr (sd k).r f (restrictField W.2 y)) (fun f f' H => ⟨fun ⟨y, h1, h2⟩ =>
        ⟨y, h1, N29_12Fin.fc_trans (N29_12Fin.fc_symm H) h2⟩, fun ⟨y, h1, h2⟩ => ⟨y, h1, N29_12Fin.fc_trans H h2⟩⟩) (by
      filter_upwards [h1, h2] with y a1 a2
      exact ⟨y, ⟨a1, a2⟩, 0, by simp [N25_2Pin.shift_zero]⟩)
  have h4 : ∀ᵐ h ∂b.law, ∀ α ∈ A, Good k α b z h := (ae_ball_iff hA).2 fun α _ => N64_3Fin.ae_good hk hb hz
  filter_upwards [show ∀ᵐ h ∂b.law, _ from h3, h4] with h ⟨y, ⟨a1, a2⟩, a3⟩ a4
  refine ⟨_, a1, ⟨W.2, subset_closure.trans hp.ins.2 hzl, hV, agr_of hr hV c a3⟩, fun α hα => ?_⟩
  rw [nf_shift hr, show -c + (α * (sd k).σ + c) = α * (sd k).σ by ring]
  exact starts_of hk (a4 α hα) hzl (a2 α hα).2 ((codeO_congr a3).trans (a2 α hα).1)

end IGBlueprint.Lib.N69_1Fin
