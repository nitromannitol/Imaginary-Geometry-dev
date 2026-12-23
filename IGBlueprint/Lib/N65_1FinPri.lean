import IGBlueprint.Lib.N65_1FinWin
import IGBlueprint.Lib.N65_1FinGluP
import IGBlueprint.Lib.N65_1FinGeoDir
import IGBlueprint.Lib.N65_1FinAsm
import IGBlueprint.Lib.N40_3FinPerSlf
import IGBlueprint.Lib.N27_3K8Ref

/-!
# Node 65.1: the chart of the cell near a real point of the front

`prior_real`: real points of the cell before `y₀` with a real image are contacts of the line right before `T`. `sub_field`: the fields of the chart in a smaller
half-disk. `over_base`: the interval over the trace, for the rest of the line.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N65_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N27_4Fin (zipMap zip_plate trace_eta pt_zip)
open IGBlueprint.Lib.N43_1Fin (Rst)
open IGBlueprint.Lib.N62_8Fin (later)
open IGBlueprint.Lib.N63_6Fin (Sym)
open QuantumZipper (Hbar)

variable {d : Fusion} {c : Candidate} {T t₁ : ℝ≥0} {y₀ p₀ ρ₀ e₀ : ℝ} {E₀ θ₀ : ℂ → ℂ}

/-- The chart is small near its center. -/
theorem sym_small {E θ : ℂ → ℂ} (S : Sym E θ) {r : ℝ} (hr : 0 < r) : ∃ δ > 0, δ ≤ 1 ∧ ∀ z : ℂ, ‖z‖ < δ → ‖E z‖ < r := by
  have h0 : (0:ℂ) ∈ ball (0:ℂ) 1 := mem_ball_self one_pos
  have h1 : Tendsto E (𝓝 0) (𝓝 0) := by
    have := S.hol.continuousOn.continuousAt (isOpen_ball.mem_nhds h0)
    rwa [ContinuousAt, S.zero] at this
  obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff.1 (h1.norm.eventually (gt_mem_nhds (by rwa [norm_zero])))
  exact ⟨min δ 1, lt_min hδ one_pos, min_le_right _ _, fun z hz => h2 (by rw [dist_zero_right]; exact hz.trans_le (min_le_left _ _))⟩

/-- Points of the upper half-plane do not go to the real line of the parent. -/
theorem place_up (hF : Fit d c) {z : ℂ} (hz : z ∈ Hbar) (h : place d c (pt z) ∈ range realPt) : z.im = 0 := by
  by_contra h1
  have h2 : z ∈ H := lt_of_le_of_ne (show (0:ℝ) ≤ z.im from hz) (Ne.symm h1)
  obtain ⟨x, hx⟩ := (outward_facts hF).2 _ h
  have h3 : (slt d c).state.chart (pt z) ∈ half := (hF.slit.geo.up ⟨z, h2, rfl⟩).1
  rw [← hx] at h3
  exact N7_3Fin.realPt_not_half x h3

/-- **Real images before `y₀` are contacts of the line before `T`.** -/
theorem prior_real (hF : Fit d c) (hC : Chart d c y₀ T t₁ p₀ ρ₀ e₀ E₀ θ₀) (hacc : ∀ ε > 0, ∃ y ∈ Prior d y₀ ε, outChart d (realPt y) ∈ range realPt)
    {s₂ : ℝ≥0} (hs : s₂ < T) : ∃ s₁, s₂ < s₁ ∧ s₁ < T ∧ ((str d c).η s₁).im = 0 := by
  have hreg := hF.ok.reg
  obtain ⟨r, hr, hrs⟩ := sym_covers hC.sym p₀
  have hO : Over (str d c) t₁ (Ioo (p₀ - r) (p₀ + r)) := ⟨hC.traced.inj.mono hrs, fun x hx => hC.traced.into x (hrs hx)⟩
  obtain ⟨r', hr', h1⟩ := over_later hreg hC.lt hC.life.le hr hC.ray hO hC.hit hs
  obtain ⟨δ, hδ, hδ1, h2⟩ := sym_small hC.sym (lt_min hr hr')
  obtain ⟨y, ⟨hy1, hy2⟩, hy3⟩ := hacc (δ*ρ₀) (mul_pos hδ hC.rho)
  set u : ℝ := (y - y₀)/ρ₀ with hu
  have hu1 : |u| < δ := by rw [hu, abs_div, abs_of_pos hC.rho, div_lt_iff₀ hC.rho]; exact hy2
  have hu2 : u ∈ Ioo (-1:ℝ) 1 := abs_lt.1 (hu1.trans_le hδ1)
  have hyu : (y₀:ℂ) + ρ₀*(u:ℂ) = (y:ℂ) := by
    have h3 : y₀ + ρ₀*u = y := by rw [hu]; field_simp [hC.rho.ne']; ring
    rw [← h3]; push_cast; ring
  set q : ℝ := p₀ + (E₀ u).re with hq
  have hqE : (p₀:ℂ) + E₀ u = (q:ℂ) := by rw [hC.sym.real hu2, hq]; push_cast; simp
  have hqd : |q - p₀| < min r r' := by
    have h3 := h2 u (by rw [norm_real, Real.norm_eq_abs]; exact hu1)
    rw [hC.sym.real hu2, norm_real, Real.norm_eq_abs] at h3
    rw [hq, add_sub_cancel_left]; exact h3
  obtain ⟨-, s, h3, h4, h5⟩ := h1 q (hqd.trans_le (min_le_right _ _))
  have hside : (Fusion.side d).sign * p₀ < (Fusion.side d).sign * q := by
    have h0 : (0:ℝ) ∈ Ioo (-1:ℝ) 1 := by norm_num
    have hz : (E₀ ((0:ℝ):ℂ)).re = 0 := by rw [ofReal_zero, hC.sym.zero]; rfl
    have hu3 : 0 < (Fusion.side d).sign * u := by rw [hu, ← mul_div_assoc]; exact div_pos hy1 hC.rho
    rw [hq, mul_add]
    refine lt_add_of_pos_right _ ?_
    cases hsd : Fusion.side d <;> rw [hsd] at hu3 <;> simp only [Side.sign] at hu3 ⊢
    · have h6 := hC.sym.mono hu2 h0 (by linarith)
      simp only [hz] at h6; linarith
    · have h6 := hC.sym.mono h0 hu2 (by linarith)
      simp only [hz] at h6; linarith
  have hqI : q ∈ Ioo (p₀ - r) (p₀ + r) := by
    have h6 := abs_lt.1 (hqd.trans_le (min_le_left _ _))
    constructor <;> linarith [h6.1, h6.2]
  have h6 := time_dir hreg hC.lt hC.life hC.hit hC.ray hr hO (fun t₂ h => hF.dense h ((ENNReal.coe_lt_coe.2 hC.lt).trans hC.life)) hqI hside h4 h5
  refine ⟨s, h3, h6, place_up hF (N63_6Fin.eta_bar hreg s) ?_⟩
  have h7 := hC.chart u (N63_6Fin.real_ball hu2) (by rw [ofReal_im])
  rw [hyu, hqE, h5] at h7
  rw [← h7]; exact hy3

/-- **The fields in a smaller half-disk.** -/
theorem sub_field (hC : Chart d c y₀ T t₁ p₀ ρ₀ e₀ E₀ θ₀) {u m ξ ρ p : ℝ} (hm : 0 < m) (h : |u| + m ≤ 1) (hξ : y₀ + ρ₀*u = ξ) (hρ : ρ₀*m = ρ)
    (hp : (p:ℂ) = p₀ + E₀ u) (e : ℝ) :
    coordField (hCap 1) (fun z => (ξ:ℂ) + ρ*z) (fun _ => 0) (chi (dual d.K)) (shift (Fusion.unsigned d) e) =
      coordField (hCap 1) (fun z => (p:ℂ) + (E₀ ((u:ℂ) + (m:ℂ)*z) - E₀ u)) (fun z => (θ₀ ((u:ℂ) + (m:ℂ)*z) + (Real.log m : ℝ)).im) (chi (dual d.K))
        (shift ((str d c).active (dual d.K) (strF d c) t₁) (e₀ + e)) := by
  have hcap : points (hCap 1) = halfDisk 1 := N63_6Fin.cap_points 1
  have S := hC.sym
  have S' := sub_sym S hm h
  have hs : halfDisk 1 ⊆ ball (0:ℂ) 1 := inter_subset_right
  have hg : MapsTo (fun z : ℂ => (u:ℂ) + (m:ℂ)*z) (points (hCap 1)) (points (hCap 1)) := by
    rw [hcap]; exact fun z hz => ⟨sub_up hm hz.1, sub_maps hm h hz.2⟩
  have c1 : ContinuousOn (fun z => (θ₀ z).im) (ball 0 1) := continuous_im.comp_continuousOn S.thol.continuousOn
  have aff : ∀ {x r : ℝ}, 0 < r → DifferentiableOn ℂ (fun z : ℂ => (x:ℂ) + r*z) (points (hCap 1)) ∧ InjOn (fun z : ℂ => (x:ℂ) + r*z) (points (hCap 1)) ∧
      MapsTo (fun z : ℂ => (x:ℂ) + r*z) (points (hCap 1)) (points hWin) := fun {x r} hr =>
    ⟨sub_diff.differentiableOn, (sub_inj hr).injOn, fun z hz => by rw [hcap] at hz; exact sub_up hr hz.1⟩
  have hreal : ∀ {x : ℝ} {F : ℂ → ℂ}, MapsTo F (halfDisk 1) QuantumZipper.H → MapsTo (fun z => (x:ℂ) + F z) (points (hCap 1)) (points hWin) := fun {x F} hF z hz => by
    rw [hcap] at hz
    have h1 : 0 < (F z).im := hF hz
    show 0 < ((x:ℂ) + F z).im
    rw [add_im, ofReal_im, zero_add]; exact h1
  have hρ0 : 0 < ρ := hρ ▸ mul_pos hC.rho hm
  obtain ⟨b1, b2, b3⟩ := aff (x := ξ) hρ0
  obtain ⟨b1', b2', b3'⟩ := aff (x := y₀) hC.rho
  have a1 : DifferentiableOn ℂ (fun z => (p₀:ℂ) + E₀ z) (points (hCap 1)) := by rw [hcap]; exact (differentiableOn_const _).add (S.hol.mono hs)
  have a2 : InjOn (fun z => (p₀:ℂ) + E₀ z) (points (hCap 1)) := by
    rw [hcap]; exact fun z hz y hy h => S.inj (hs hz) (hs hy) (add_left_cancel h)
  have a1' : DifferentiableOn ℂ (fun z => (p:ℂ) + (E₀ ((u:ℂ) + (m:ℂ)*z) - E₀ u)) (points (hCap 1)) := by
    rw [hcap]; exact (differentiableOn_const _).add (S'.hol.mono hs)
  have a2' : InjOn (fun z => (p:ℂ) + (E₀ ((u:ℂ) + (m:ℂ)*z) - E₀ u)) (points (hCap 1)) := by
    rw [hcap]; exact fun z hz y hy h => S'.inj (hs hz) (hs hy) (add_left_cancel h)
  have a4' : ContinuousOn (fun z => (θ₀ ((u:ℂ) + (m:ℂ)*z) + (Real.log m : ℝ)).im) (points (hCap 1)) := by
    rw [hcap]; exact (continuous_im.comp_continuousOn S'.thol.continuousOn).mono hs
  rw [N40_3Fin.coord_shift b1 b2 b3 continuousOn_const, N40_3Fin.coord_shift a1' a2' (hreal S'.maps) a4']
  have hf := hC.field
  rw [N40_3Fin.coord_shift a1 a2 (hreal S.maps) (by rw [hcap]; exact c1.mono hs)] at hf
  have e1 : coordField (hCap 1) (fun z => (ξ:ℂ) + ρ*z) (fun _ => 0) (chi (dual d.K)) (Fusion.unsigned d) =
      coordField (hCap 1) (fun z : ℂ => (u:ℂ) + (m:ℂ)*z) (fun _ => 0) (chi (dual d.K))
        (coordField (hCap 1) (fun z => (y₀:ℂ) + ρ₀*z) (fun _ => 0) (chi (dual d.K)) (Fusion.unsigned d)) :=
    (N14_1.coordField_comp_on (U := hWin) (V := hCap 1) (W := hCap 1) _ b1' b2' b3' continuousOn_const sub_diff.differentiableOn (sub_inj hm).injOn hg
      continuousOn_const (fun z _ => by
        show (y₀:ℂ) + ρ₀*((u:ℂ) + (m:ℂ)*z) = ξ + ρ*z
        rw [← hξ, ← hρ]; push_cast; ring) (fun _ _ => add_zero _) _).symm
  have e2 : coordField (hCap 1) (fun z => (p:ℂ) + (E₀ ((u:ℂ) + (m:ℂ)*z) - E₀ u)) (fun z => (θ₀ ((u:ℂ) + (m:ℂ)*z) + (Real.log m : ℝ)).im) (chi (dual d.K))
        ((str d c).active (dual d.K) (strF d c) t₁) =
      coordField (hCap 1) (fun z : ℂ => (u:ℂ) + (m:ℂ)*z) (fun _ => 0) (chi (dual d.K))
        (coordField (hCap 1) (fun z => (p₀:ℂ) + E₀ z) (fun z => (θ₀ z).im) (chi (dual d.K)) ((str d c).active (dual d.K) (strF d c) t₁)) :=
    (N14_1.coordField_comp_on (U := hWin) (V := hCap 1) (W := hCap 1) _ a1 a2 (hreal S.maps) (by rw [hcap]; exact c1.mono hs) sub_diff.differentiableOn
      (sub_inj hm).injOn hg continuousOn_const (fun z _ => by
        show (p₀:ℂ) + E₀ ((u:ℂ) + (m:ℂ)*z) = p + (E₀ ((u:ℂ) + (m:ℂ)*z) - E₀ u)
        rw [hp]; ring) (fun z _ => by
        show (θ₀ ((u:ℂ) + (m:ℂ)*z)).im + 0 = (θ₀ ((u:ℂ) + (m:ℂ)*z) + (Real.log m : ℝ)).im
        rw [add_im, ofReal_im]) _).symm
  rw [e1, e2, hf, N40_3Fin.coord_shift sub_diff.differentiableOn (sub_inj hm).injOn hg continuousOn_const, N27_3K8.shift_shift]

/-- **The interval over the trace, for the rest of the line.** -/
theorem over_base {w v : Word} {a : Stage} {σ : Side} {t₀ : ℝ≥0} (h : Reg w a) (R : Rst a (later a w t₀) t₀) (hb : Reg v (later a w t₀)) (h0T : t₀ < T)
    (hT : T < t₁) (hl : (t₁ : ℝ≥0∞) ≤ a.life) {r : ℝ} (hr : 0 < r) (hσ : p₀ ∈ σ.ray) (hO : Over a t₁ (Ioo (p₀-r) (p₀+r))) (he₀ : zipMap a t₁ p₀ = a.η T) :
    ∃ r' > 0, Over (later a w t₀) (t₁ - t₀) (Ioo (p₀-r') (p₀+r')) := by
  obtain ⟨r₁, hr₁, h1⟩ := over_later h hT hl hr hσ hO he₀ h0T
  have h01 : t₀ < t₁ := h0T.trans hT
  have hadd : t₀ + (t₁ - t₀) = t₁ := add_tsub_cancel_of_le h01.le
  have hcomp : ∀ x : ℝ, zipMap a t₁ x = zipMap a t₀ (zipMap (later a w t₀) (t₁ - t₀) x) := fun x => by
    have := N59_1Fin.zip_comp h R hb (tsub_pos_of_lt h01) (N59_1Fin.later_le R (by rw [hadd]; exact hl)) _ (N59_1Fin.real_mem x)
    rwa [hadd] at this
  refine ⟨min r r₁, lt_min hr hr₁, fun x hx y hy e => hO.inj ?_ ?_ ?_, fun x hx => ?_⟩
  · constructor <;> linarith [hx.1, hx.2, min_le_left r r₁]
  · constructor <;> linarith [hy.1, hy.2, min_le_left r r₁]
  · have e' : zipMap (later a w t₀) (t₁ - t₀) x = zipMap (later a w t₀) (t₁ - t₀) y := e
    show zipMap a t₁ x = zipMap a t₁ y
    rw [hcomp, hcomp, e']
  · obtain ⟨hxσ, s, h2, h3, h4⟩ := h1 x (by rw [abs_lt]; constructor <;> linarith [hx.1, hx.2, min_le_right r r₁])
    rw [late_zip h R hb h01 hl hxσ h2 h3 h4]
    exact ⟨_, ⟨zero_le, tsub_le_tsub_right h3 _⟩, rfl⟩

end IGBlueprint.Lib.N65_1Fin
