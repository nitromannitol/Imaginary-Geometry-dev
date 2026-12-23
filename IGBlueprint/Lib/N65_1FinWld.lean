import IGBlueprint.Lib.N65_1FinFol
import IGBlueprint.Lib.N65_1FinCut
import IGBlueprint.Lib.N28_2P2aZip

/-!
# Node 65.1: the reference stage

`World`: a stage which lives for all time and whose restarts at the tests `T i` lie in the full set of pairs. `same_zip`: two stages with the same
driver until `t` have the same inverse maps at `t`. `world_follow`: a line in a chart around a point over the restart runs along the turned line of the
restart. `turned_same`: the turned lines of two restarts whose fields agree near the root run together near the root.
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
open IGBlueprint.Lib.N63_6Fin (Sym Follow lft hd scale_sym)
open IGBlueprint.Lib.N4_6Gen (Gen)
open IGBlueprint.Lib.N62_4 (futureStage)
open QuantumZipper (Hbar fwdHull fwdMap fwdMapInv)

variable {ι : Type} {w w' v : Word} {a a' : Stage} {σ : Side} {k b : ℝ} {U : Set (Word × (Curve × HField))} {h h' : HField}

structure World (k : ℝ) (σ : Side) (U : Set (Word × (Curve × HField))) (T : ι → Stage → ℝ≥0∞) (B : Set ℝ) (w : Word) (a : Stage) (h : HField) :
    Prop where
  reg : Reg w a
  top : a.life = ⊤
  samp : ∃ v, (v, (a.path, h)) ∈ U
  test : ∀ i, ∀ t : ℝ≥0, T i a = t → 0 < t → futureStage a t ∈ Gen ∧ (a.reword w t).ordered ∧
    ∀ b ∈ B, ∃ W, PairOK k σ b U W (later a w t).path (a.active k h t)

/-! ### Stages with the same driver -/

theorem same_unzip (ha : Reg w a) (ha' : Reg w' a') {t : ℝ≥0} (he : ∀ s ≤ t, a.W s = a'.W s) :
    EqOn (a.unzip t) (a'.unzip t) QuantumZipper.H := fun z hz =>
  N28_2P2a.unzip_congr ha.fr.1 ha.zero ha'.fr.1 ha'.zero (fun s hs => by
    show a.W s.toNNReal = a'.W s.toNNReal
    exact he _ (Real.toNNReal_le_iff_le_coe.2 hs.2)) hz

theorem same_zip (ha : Reg w a) (ha' : Reg w' a') {t : ℝ≥0} (he : ∀ s ≤ t, a.W s = a'.W s) : zipMap a t = zipMap a' t := by
  have e : a.zipChart t = a'.zipChart t := by
    unfold Stage.zipChart
    congr 1
    funext f
    refine propext (and_congr_right fun _ => forall₂_congr fun z hz => ?_)
    rw [same_unzip ha ha' he hz]
  funext z
  unfold zipMap
  rw [e]

theorem same_arg (ha : Reg w a) (ha' : Reg w' a') {t : ℝ≥0} (he : ∀ s ≤ t, a.W s = a'.W s) : EqOn (zipArg a t) (zipArg a' t) QuantumZipper.H := by
  intro z hz
  unfold zipArg
  rw [same_unzip ha ha' he hz, InteractingSLE.Ito.logDerivFwd_congr_of_eqOn (t := (t : ℝ)) (fun s hs => by
    show a.W s.toNNReal = a'.W s.toNNReal
    exact he _ (Real.toNNReal_le_iff_le_coe.2 hs.2)) t.coe_nonneg le_rfl]
  rfl

theorem scale_maps {ρ : ℝ} (hρ : 0 < ρ) {z : ℂ} (hz : z ∈ halfDisk 1) : (ρ:ℂ) * z ∈ QuantumZipper.H ∧ ‖(ρ:ℂ) * z‖ < ρ := by
  refine ⟨(scale_sym hρ).maps hz, ?_⟩
  rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos hρ]
  exact mul_lt_of_lt_one_right hρ (mem_ball_zero_iff.1 hz.2)

/-- **The active fields agree in a chart** if the fields agree on a window which contains the image of the chart. -/
theorem near_fields (ha : Reg w a) (ha' : Reg w' a') {t : ℝ≥0} (ht0 : 0 < t) (ht : (t : ℝ≥0∞) ≤ a.life) (ht' : (t : ℝ≥0∞) ≤ a'.life)
    (he : ∀ s ≤ t, a.W s = a'.W s) {V : Set ℂ} (hV : IsOpen V) (hA : Agr V h h') {f : ℂ → ℂ} {β : ℂ → ℝ} (hdd : DifferentiableOn ℂ f (halfDisk 1))
    (hii : InjOn f (halfDisk 1)) (hm : MapsTo f (halfDisk 1) QuantumZipper.H) (hβ : ContinuousOn β (halfDisk 1))
    (hin : ∀ z ∈ halfDisk 1, zipMap a t (f z) ∈ V) (c : ℝ) :
    coordField (hCap 1) f β (chi k) (shift (a.active k h t) c) = coordField (hCap 1) f β (chi k) (shift (a'.active k h' t) c) := by
  have hcap : points (hCap 1) = halfDisk 1 := N6_3Arg.points_hCap 1
  have hP := zip_plate ha ht0 ht
  rw [← hcap] at hdd hii hm hβ hin
  have key : ∀ {w} {a : Stage} {h : HField}, Reg w a → (t : ℝ≥0∞) ≤ a.life →
      coordField (hCap 1) f β (chi k) (a.active k h t) =
      coordField (hCap 1) (fun u => zipMap a t (f u)) (fun u => zipArg a t (f u) + β u) (chi k) h := by
    intro w a h ha ht
    have hP := zip_plate ha ht0 ht
    rw [← N63_6Fin.active_eq ha ht]
    exact N14_1.coordField_comp_on (U := hWin) (V := hWin) (W := hCap 1) (chi k) hP.hol hP.inj hP.up hP.lift.1 hdd hii hm hβ
      (fun _ _ => rfl) (fun z _ => rfl) _
  rw [N40_3Fin.coord_shift (U := hWin) (V := hCap 1) hdd hii hm hβ, N40_3Fin.coord_shift (U := hWin) (V := hCap 1) hdd hii hm hβ,
    key ha ht, key ha' ht', hA.coord hV (W := hCap 1) (f := fun u => zipMap a t (f u)) (a := fun u => zipArg a t (f u) + β u) (chi k)
    (hP.hol.comp hdd hm) (fun z hz y hy hzy => hii hz hy (hP.inj (hm hz) (hm hy) hzy))
    (fun z hz => ⟨hP.up (hm hz), hin _ hz⟩) ((hP.lift.1.comp hdd.continuousOn hm).add hβ)]
  congr 1
  exact N4_6FieldRead.pullAdd_congr_on h' (fun z hz => by rw [same_zip ha ha' he]) fun z hz => by
    show -chi k * (zipArg a t (f z) + β z) = -chi k * (zipArg a' t (f z) + β z)
    rw [same_arg ha ha' he (hm hz)]

/-- **Two samples whose fields agree near the root** have the same initial parts near the root. -/
theorem near_same (hU : MarkSet k U) {c c' : Curve} {g g' : HField} (hc : (w, (c, g)) ∈ U) (hc' : (w', (c', g')) ∈ U) {ρ : ℝ} (hρ : 0 < ρ)
    (he : coordField (hCap 1) (fun u => (ρ:ℂ)*u) (fun _ => ((Real.log ρ : ℝ):ℂ).im) (chi k) g =
      coordField (hCap 1) (fun u => (ρ:ℂ)*u) (fun _ => ((Real.log ρ : ℝ):ℂ).im) (chi k) g') {t : ℝ} (ht : t ∈ unitInterval)
    (hin : ∀ s ∈ Icc 0 t, ∃ z ∈ Hbar, ‖z‖ ≤ ρ/2 ∧ c.run s = pt z) : ∃ t' ∈ unitInterval, c.part 0 t = c'.part 0 t' := by
  have S := scale_sym hρ
  have h1 := (hU.same _ hc _ hc' _ _ _ _ 0 S S (by rw [N25_2Pin.shift_zero]; exact he)).2 rfl (1/2) (by norm_num) t ht (by
    rintro _ ⟨s, hs, rfl⟩
    obtain ⟨z, hz, hz1, hz2⟩ := hin s hs
    have hρ' : (ρ:ℂ) ≠ 0 := ofReal_ne_zero.2 hρ.ne'
    refine ⟨(ρ:ℂ)⁻¹ * z, ⟨?_, ?_⟩, ?_⟩
    · rw [← ofReal_inv, im_ofReal_mul]; exact mul_nonneg (inv_nonneg.2 hρ.le) hz
    · rw [norm_mul, norm_inv, norm_real, Real.norm_eq_abs, abs_of_pos hρ, inv_mul_le_iff₀ hρ]; linarith
    · show pt ((ρ:ℂ) * ((ρ:ℂ)⁻¹ * z)) = c.run s
      rw [mul_inv_cancel_left₀ hρ', hz2])
  obtain ⟨d, -, -, h2, t', ht', h3⟩ := h1
  exact ⟨t', ht', by rw [← h2, h3]⟩

/-- **A line around a point over the restart** runs along the turned line of the restart. -/
theorem world_follow {T : ι → Stage → ℝ≥0∞} {B : Set ℝ} (hk : 0 < k) (hU : MarkSet k U) (X : World k σ U T B w a h) {T₀ t₁ t' : ℝ≥0} (hT : T₀ < t₁)
    (ht0 : 0 < t') (ht : t' < T₀) {i : ι} (hi : T i a = t') (hbB : b ∈ B) (hb : 0 < b) (hb2 : b < 2 * lam k) {p₀ p r : ℝ}
    (hO : Over a t₁ (Ioo (p₀-r) (p₀+r))) (he₀ : zipMap a t₁ p₀ = a.η T₀) (hoff : ∀ z ∈ QuantumZipper.H, ‖z - p₀‖ < r → ∀ s, zipMap a t₁ z ≠ a.η s)
    (hσ : ∀ x : ℝ, |x - p₀| < r → x ∈ σ.ray) (he : zipMap a t₁ p = a.η t') {E θE : ℂ → ℂ} (S : Sym E θE)
    (hE : ∀ z ∈ ball (0:ℂ) 1, ‖(p:ℂ) + E z - p₀‖ < r) {β : Curve} {g : HField} (hv : (v, (β, g)) ∈ U)
    (hval : ∃ ε > 0, ∀ x : ℝ, x ≠ 0 → |x| < ε → x ∉ v.marks ∧ v.heights k x = σ.sign * (lam k - b)) {L θ : ℂ → ℂ} (SL : Sym L θ) {e : ℝ}
    (hf : coordField (hCap 1) L (fun u => (θ u).im) (chi k) g =
      coordField (hCap 1) (fun z => (p:ℂ) + E z) (fun u => (θE u).im) (chi k) (shift (a.active k h t₁) e)) {r' : ℝ} (hr' : r' ∈ Ioo (0:ℝ) 1)
    {t : ℝ} (htI : t ∈ unitInterval) (hin : β.run '' Icc 0 t ⊆ (fun u => pt (L u)) '' hd r') :
    ∃ W, PairOK k σ b U W (later a w t').path (a.active k h t') ∧ ∃ d : Curve, d.trace ⊆ pt '' hd r' ∧ ContinuousOn d.run unitInterval ∧
      d.map (lft L) = β.part 0 t ∧ ∃ s ∈ unitInterval, d.map (lft (cutM a w t' t₁ p E)) = (tp k σ b W (a.active k h t')).part 0 s := by
  obtain ⟨hG, ho, hP⟩ := X.test i t' hi ht0
  obtain ⟨W, hW⟩ := hP b hbB
  have C := cut_chart X.reg X.top hT ht0 ht hG ho hO he₀ hoff hσ he S hE
  obtain ⟨R, hb', hbl⟩ := later_facts X.reg X.top ht0 hG ho
  have hu : 0 < t₁ - t' := tsub_pos_of_lt (ht.trans hT)
  have hPl := zip_plate hb' hu (le_top' hbl _)
  have hcap : points (hCap 1) = halfDisk 1 := N6_3Arg.points_hCap 1
  refine ⟨W, hW, pocket_follow hk hb hb2 hU hW C.diff C.inj C.cont C.off C.real C.beyond C.zero C.lift hv hval SL (e := e) ?_ hr' htI hin⟩
  have h1 : a.active k h t₁ = coordField hWin (zipMap (later a w t') (t₁ - t')) (zipArg (later a w t') (t₁ - t')) (chi k) (a.active k h t') := by
    rw [N63_6Fin.active_eq hb' (le_top' hbl _), later_active X.reg, add_tsub_cancel_of_le (ht.trans hT).le]
  rw [hf, h1, ← N40_3Fin.coord_shift (U := hWin) (V := hWin) hPl.hol hPl.inj hPl.up hPl.lift.1]
  exact N14_1.coordField_comp_on (U := hWin) (V := hWin) (W := hCap 1) (chi k) hPl.hol hPl.inj hPl.up hPl.lift.1
    (by rw [hcap]; exact (differentiableOn_const _).add (S.hol.mono inter_subset_right))
    (by rw [hcap]; exact fun z hz y hy h => S.inj hz.2 hy.2 (add_left_cancel h)) (by rw [hcap]; exact fun z hz => sym_up S p hz)
    (by rw [hcap]; exact S.lift.1) (fun _ _ => rfl) (fun _ _ => rfl) _

end IGBlueprint.Lib.N65_1Fin
