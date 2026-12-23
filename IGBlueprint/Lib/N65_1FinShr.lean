import IGBlueprint.Lib.N65_1FinWld
import IGBlueprint.Lib.N67_1FinClk
import IGBlueprint.Lib.N29_5FinUnif

/-!
# Node 65.1: the line behind the cut, in the coordinates of a base time (`shore_core`)

`a` is the line after the base time, with the field `h`; `a'` is a reference stage whose field agrees with `h` on a window `V` which contains the line until
the time `u₃`, so that both lines agree until `u₃`. A line of the gap `b`, given in a chart around a point over the time `t' < T`, runs along each sample
with the turned field at `t'`. The radius does not depend on `t'`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric Complex
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N65_1Fin

open IGBlueprint IGBlueprint.Lib InteractingSLE IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N27_4Fin (zipMap zipArg drv_cont drv_zero zip_eq zip_plate trace_eta)
open IGBlueprint.Lib.N43_1Fin (Rst)
open IGBlueprint.Lib.N62_8Fin (later later_rst later_reg later_active)
open IGBlueprint.Lib.N63_6Fin (Sym Follow lft hd scale_sym lft_cont lft_inj)
open IGBlueprint.Lib.N4_6Gen (Gen)
open IGBlueprint.Lib.N62_4 (futureStage)
open QuantumZipper (Hbar fwdHull fwdMap fwdMapInv)

variable {ι : Type} {w w' v : Word} {a a' : Stage} {σ : Side} {k b : ℝ} {U : Set (Word × (Curve × HField))} {h h' : HField}

theorem hd_compact (r : ℝ) : IsCompact (pt '' hd r) := by
  have h1 : hd r = closedBall 0 r ∩ {u : ℂ | 0 ≤ u.im} := by ext u; simp [hd, and_comm]
  rw [h1]
  exact ((isCompact_closedBall _ _).inter_right (isClosed_le continuous_const Complex.continuous_im)).image OnePoint.continuous_coe

/-- A curve in a half-disk is determined by its image in a chart. -/
theorem map_det {L : ℂ → ℂ} (hc : ContinuousOn L (ball 0 1)) (hi : InjOn L (ball 0 1)) {r : ℝ} (hr : r < 1) {c d : Curve} (hct : c.trace ⊆ pt '' hd r)
    (hdt : d.trace ⊆ pt '' hd r) (he : c.map (lft L) = d.map (lft L)) : c = d := by
  have h1 := lft_cont hc hr
  have h2 := lft_inj hi hr
  have hK := hd_compact r
  have h3 : ContinuousOn (InverseOn (lft L) (pt '' hd r)) (lft L '' (pt '' hd r)) := N14_1.continuousOn_inverseOn hK h1 h2
  have key : ∀ {e : Curve}, e.trace ⊆ pt '' hd r → (e.map (lft L)).map (InverseOn (lft L) (pt '' hd r)) = e := fun {e} het => by
    rw [N67_1Fin.map_map' (h1.mono het) (h3.mono (image_mono het))]
    have h5 : EqOn (InverseOn (lft L) (pt '' hd r) ∘ lft L) id e.trace := fun x hx => N6_4Fin.inverseOn_eq h2 (het hx)
    rw [N67_1Fin.map_congr' ((h3.comp h1 (mapsTo_image _ _)).mono het) h5, N1_1.map_id]
  rw [← key hct, he, key hdt]

/-- **The line behind the cut, in the coordinates of the base time.** -/
theorem shore_core {T : ι → Stage → ℝ≥0∞} {B : Set ℝ} (hk : 0 < k) (hU : MarkSet k U) (ha : Reg w a) (X : World k σ U T B w' a' h') {V : Set ℂ}
    (hV : IsOpen V) (hA : Agr V h h') {T₀ t₁ : ℝ≥0} (hT0 : 0 < T₀) (hT : T₀ < t₁) (hl : (t₁ : ℝ≥0∞) ≤ a.life)
    (he : ∀ s ≤ t₁, a.η s = a'.η s ∧ a.W s = a'.W s) (h0 : a'.η T₀ ∈ V) (hK : fwdHull a'.toDrive.realDriver T₀ ⊆ V) (hbB : b ∈ B) (hb : 0 < b)
    (hb2 : b < 2 * lam k) {p₀ r : ℝ} (hr : 0 < r) (hσ : p₀ ∈ σ.ray) (hO : Over a' t₁ (Ioo (p₀-r) (p₀+r))) (he₀ : zipMap a' t₁ p₀ = a'.η T₀) :
    ∃ r₁ > 0, ∃ t₂ : ℝ≥0, 0 < t₂ ∧ t₂ < T₀ ∧ ∀ t', t₂ ≤ t' → t' < T₀ → ∀ i, T i a' = t' → ∀ p : ℝ, zipMap a' t₁ p = a'.η t' →
      ∀ E θE : ℂ → ℂ, Sym E θE → (∀ z ∈ ball (0:ℂ) 1, ‖(p:ℂ) + E z - p₀‖ < r₁) → ∀ (v : Word) (β : Curve) (g : HField), (v, (β, g)) ∈ U →
      (∃ ε > 0, ∀ x : ℝ, x ≠ 0 → |x| < ε → x ∉ v.marks ∧ v.heights k x = σ.sign * (lam k - b)) → ∀ (L θ : ℂ → ℂ), Sym L θ → ∀ e : ℝ,
      coordField (hCap 1) L (fun u => (θ u).im) (chi k) g =
        coordField (hCap 1) (fun z => (p:ℂ) + E z) (fun u => (θE u).im) (chi k) (shift (a.active k h t₁) e) → ∀ r' ∈ Ioo (0:ℝ) 1,
      ∀ t ∈ unitInterval, ∀ D : Curve, D.trace ⊆ pt '' hd r' → D.map (lft L) = β.part 0 t →
      ∀ (v₂ : Word) (γ : Curve), (v₂, (γ, tf σ b (a.active k h t'))) ∈ U → ∃ M : ℂ → ℂ, ContinuousOn M (ball 0 1 ∩ Hbar) ∧
        (∀ z ∈ ball (0:ℂ) 1, z ∈ Hbar → M z ∈ Hbar ∧ zipMap a' t' (M z) = zipMap a' t₁ (p + E z)) ∧ ∃ s ∈ unitInterval, D.map (lft M) = γ.part 0 s := by
  have hrg := X.reg
  have htop := le_top' X.top
  have ht₁ : 0 < t₁ := hT0.trans hT
  have hzip : zipMap a t₁ = zipMap a' t₁ := same_zip ha hrg fun s hs => (he s hs).2
  -- the radii
  obtain ⟨r₂, hr₂, hoff⟩ := off_trace hrg X.top hT (N59_1Fin.real_mem p₀) he₀
  obtain ⟨r₃, hr₃, hin3⟩ := Metric.mem_nhdsWithin_iff.1 (((zip_plate hrg ht₁ (htop _)).cont p₀ (N59_1Fin.real_mem p₀)).preimage_mem_nhdsWithin
    (hV.mem_nhds (by rw [he₀]; exact h0)))
  obtain ⟨ρ, hρ, s₂, a1, a2, a3⟩ := zip_into hrg hT0 (htop _) hV h0 (N59_1Fin.zip_zero hrg hT0 (htop _)) hK
  obtain ⟨r₄, hr₄, s₃, b1, b2, b3⟩ := gap_small hrg X.top hT0 hT.le (N59_1Fin.real_mem p₀) he₀ (half_pos hρ)
  have hp0 : 0 < |p₀| := abs_pos.2 fun e => by rw [e] at hσ; simp [Side.ray] at hσ
  refine ⟨min (min r r₂) (min r₃ (min r₄ |p₀|)), lt_min (lt_min hr hr₂) (lt_min hr₃ (lt_min hr₄ hp0)), max s₂ s₃, lt_max_of_lt_left a1, max_lt a2 b2, ?_⟩
  set r₁ := min (min r r₂) (min r₃ (min r₄ |p₀|)) with hr₁
  have l1 : r₁ ≤ r := (min_le_left _ _).trans (min_le_left _ _)
  have l2 : r₁ ≤ r₂ := (min_le_left _ _).trans (min_le_right _ _)
  have l3 : r₁ ≤ r₃ := (min_le_right _ _).trans (min_le_left _ _)
  have l4 : r₁ ≤ r₄ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have l5 : r₁ ≤ |p₀| := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  intro t' ht2 htT i hi p hp E θE S hE v β g hv hval L θ SL e hf r' hr' t ht D hD hDL v₂ γ hγ
  have ht0 : 0 < t' := (lt_max_of_lt_left a1).trans_le ht2
  have htt := htT.trans hT
  obtain ⟨hG, ho, -⟩ := X.test i t' hi ht0
  obtain ⟨R, hb', hbl⟩ := later_facts hrg X.top ht0 hG ho
  have hOv : Over a' t₁ (Ioo (p₀-r₁) (p₀+r₁)) := by
    have hsub : Ioo (p₀-r₁) (p₀+r₁) ⊆ Ioo (p₀-r) (p₀+r) := Ioo_subset_Ioo (by linarith) (by linarith)
    exact ⟨hO.inj.mono hsub, fun x hx => hO.into x (hsub hx)⟩
  have hoff' : ∀ z ∈ QuantumZipper.H, ‖z - p₀‖ < r₁ → ∀ s, zipMap a' t₁ z ≠ a'.η s := fun z hz h1 => hoff z hz (h1.trans_le l2)
  have hray : ∀ x : ℝ, |x - p₀| < r₁ → x ∈ σ.ray := fun x hx => by
    have h1 := hx.trans_le l5
    have h2 : |p₀| = σ.sign * p₀ := N42_1Fin.abs_ray hσ
    have h3 : |σ.sign * (x - p₀)| < σ.sign * p₀ := by rw [abs_mul, N29_4Fin.abs_sign, one_mul, ← h2]; exact h1
    show 0 < σ.sign * x
    have := (abs_lt.1 h3).1
    linarith
  have hcap : points (hCap 1) = halfDisk 1 := N6_3Arg.points_hCap 1
  have hEm : MapsTo (fun z => (p:ℂ) + E z) (halfDisk 1) QuantumZipper.H := fun z hz => sym_up S p hz
  -- the field at the time `t₁`
  have hf' : coordField (hCap 1) L (fun u => (θ u).im) (chi k) g =
      coordField (hCap 1) (fun z => (p:ℂ) + E z) (fun u => (θE u).im) (chi k) (shift (a'.active k h' t₁) e) := by
    rw [hf]
    refine near_fields ha hrg ht₁ hl (htop _) (fun s hs => (he s hs).2) hV hA ((differentiableOn_const _).add (S.hol.mono inter_subset_right))
      (fun z hz y hy h => S.inj hz.2 hy.2 (add_left_cancel h)) hEm (Complex.continuous_im.comp_continuousOn (S.thol.continuousOn.mono inter_subset_right))
      (fun z hz => ?_) e
    rw [hzip]
    exact hin3 ⟨by rw [mem_ball, dist_eq_norm]; exact (hE z hz.2).trans_le l3, up_bar (hEm hz)⟩
  have hinc : β.run '' Icc 0 t ⊆ (fun u => pt (L u)) '' hd r' := by
    have h1 : (D.map (lft L)).trace = β.run '' Icc 0 t := by rw [hDL, N15_1.trace_part _ le_rfl ht.1 ht.2]
    rw [← h1, N67_1Fin.trace_map' ((lft_cont SL.hol.continuousOn hr'.2).mono hD)]
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨u, hu, rfl⟩ := hD hx
    exact ⟨u, hu, rfl⟩
  obtain ⟨W, hW, dd, c1, -, c3, s, hs, c4⟩ := world_follow hk hU X hT ht0 htT hi hbB hb hb2 hOv he₀ hoff' hray hp S hE hv hval SL hf' hr' ht hinc
  obtain rfl : dd = D := map_det SL.hol.continuousOn SL.inj hr'.2 c1 hD (c3.trans hDL.symm)
  have C := cut_chart hrg X.top hT ht0 htT hG ho hOv he₀ hoff' hray hp S hE
  set M := cutM a' w' t' t₁ p E with hM
  have hu : 0 < t₁ - t' := tsub_pos_of_lt htt
  have hMb : ∀ z ∈ ball (0:ℂ) 1, z ∈ Hbar → M z ∈ Hbar := fun z hz hz0 => (zip_plate hb' hu (le_top' hbl _)).maps (sym_bar S p hz hz0)
  -- the chart is small
  have hsm : ∀ z ∈ ball (0:ℂ) 1, z ∈ Hbar → ‖M z‖ ≤ ρ/2 := by
    have h1 : ∀ z ∈ halfDisk 1, ‖M z‖ ≤ ρ/2 := fun z hz => by
      have h2 : M z = gap a' t' t₁ (p + E z) := by
        have := later_gap hrg R hb' (le_top' hbl (t₁ - t')) (hEm hz)
        rw [add_tsub_cancel_of_le htt.le] at this; exact this
      rw [h2]
      exact (b3 t' ((le_max_right _ _).trans ht2) htT.le _ (hEm hz) ((hE z hz.2).trans_le l4)).le
    intro z hz hz0
    rcases (show (0:ℝ) ≤ z.im from hz0).lt_or_eq with h2 | h2
    · exact h1 z ⟨h2, hz⟩
    · have e2 : z = ((z.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [← h2])
      have h3 : (𝓝[halfDisk 1] z).NeBot := by rw [e2] at hz ⊢; exact disk_bot hz
      have h4 : Tendsto M (𝓝[halfDisk 1] z) (𝓝 (M z)) :=
        (C.cont z ⟨hz, hz0⟩).tendsto.mono_left (nhdsWithin_mono _ fun x hx => ⟨hx.2, up_bar hx.1⟩)
      exact le_of_tendsto h4.norm (eventually_mem_nhdsWithin.mono h1)
  have hin2 : ∀ s' ∈ Icc 0 s, ∃ z ∈ Hbar, ‖z‖ ≤ ρ/2 ∧ (tp k σ b W (a'.active k h' t')).run s' = pt z := by
    intro s' hs'
    have hMc : ContinuousOn (lft M) dd.trace := by
      intro x hx
      obtain ⟨u, hu, rfl⟩ := hD hx
      have h3 : ContinuousWithinAt M (ball 0 1 ∩ Hbar) (value (pt u)) := C.cont u ⟨N63_6Fin.hd_ball hr'.2 hu, hu.1⟩
      have h4 : ContinuousWithinAt value dd.trace (pt u) := (N4_5.continuousAt_value (OnePoint.coe_ne_infty _)).continuousWithinAt
      have h5 : ContinuousWithinAt (M ∘ value) dd.trace (pt u) := h3.comp h4 fun y hy => by
        obtain ⟨u', hu', rfl⟩ := hD hy
        exact ⟨N63_6Fin.hd_ball hr'.2 hu', hu'.1⟩
      exact OnePoint.continuous_coe.continuousAt.comp_continuousWithinAt h5
    have h3 : (tp k σ b W (a'.active k h' t')).run s' ∈ (dd.map (lft M)).trace := by
      rw [c4, N15_1.trace_part _ le_rfl hs.1 hs.2]; exact ⟨s', hs', rfl⟩
    rw [N67_1Fin.trace_map' hMc] at h3
    obtain ⟨x, hx, h4⟩ := h3
    obtain ⟨u, hu, rfl⟩ := hD hx
    have hub := N63_6Fin.hd_ball hr'.2 hu
    exact ⟨M u, hMb u hub hu.1, hsm u hub hu.1, h4.symm⟩
  obtain ⟨s₄, hs₄, c5⟩ := near_same hU hW.two hγ hρ (near_fields ha hrg ht0 ((ENNReal.coe_le_coe.2 htt.le).trans hl) (htop _)
    (fun s hs => (he s (hs.trans htt.le)).2) hV hA (f := fun u => (ρ:ℂ)*u) (β := fun _ => ((Real.log ρ : ℝ):ℂ).im)
    (by fun_prop) (fun z _ y _ h => mul_left_cancel₀ (ofReal_ne_zero.2 hρ.ne') h) (fun z hz => (scale_maps hρ hz).1) continuousOn_const
    (fun z hz => by
      rw [same_zip ha hrg fun s hs => (he s (hs.trans htt.le)).2]
      exact a3 t' ((le_max_left _ _).trans ht2) htT.le _ (scale_maps hρ hz).1 (scale_maps hρ hz).2) (-(σ.sign * b))).symm hs hin2
  exact ⟨M, C.cont, fun z hz hz0 => ⟨hMb z hz hz0, cutM_comp hrg X.top ht0 htt hG ho (sym_bar S p hz hz0)⟩, s₄, hs₄, c4.trans c5⟩

end IGBlueprint.Lib.N65_1Fin
