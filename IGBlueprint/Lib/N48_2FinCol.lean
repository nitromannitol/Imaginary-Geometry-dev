import IGBlueprint.Lib.N48_2FinNrl
import IGBlueprint.Lib.N48_2FinRal
import IGBlueprint.Lib.N48_3FinDrz

/-!
# Node 48.2: the colors of the two new sides

`side_color`: one side. `Tw.color`: the frozen `colorOn` on both sides of the change of the color.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Function
open scoped Real Classical

namespace IGBlueprint.Lib.N48_2Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N32_1Fin hiding CodeStep
open IGBlueprint.Lib.N34_5Fin (Geo Sites wls)
open IGBlueprint.Lib.N31_6Fin (Hub)
open IGBlueprint.Lib.N31_2Fin (dy)
open IGBlueprint.Lib.N28_2Fin (arc)

/-! ### The chart on the real line -/

section Line
variable {A : Curve} (h : Cut A)
include h

theorem Cut.f_line (x : ℝ) : A.hydroChart (realPt x) = pt (Fc A x) := by
  rw [← vp_f, Fc_eq]; exact N48_3Fin.f_real h.valid 1 x

theorem Cut.f_cont : ContinuousOn A.hydroChart (closure half) := by
  rw [← vp_f]; exact (N29_4Fin.hydro h.valid 1).1.2

theorem Cut.fc_cont : Continuous fun x : ℝ => Fc A x := by
  rw [Fc_eq]; exact N48_3Fin.fi_cont h.valid 1

theorem Cut.fc_ncst {x y : ℝ} (hxy : x < y) (c : ℂ) : ∃ v ∈ Icc x y, Fc A v ≠ c := by
  by_contra hn
  push Not at hn
  rw [Fc_eq] at hn
  exact N48_3Fin.fi_ncst h.valid (t := 1) hxy c hn

theorem Cut.arc_trace (x y : ℝ) : (A.imageArc x y).trace = (fun v : ℝ => pt (Fc A v)) '' uIcc x y := by
  have h1 : (linePiece x y).trace ⊆ closure half := by
    rw [N62_7Fin.Slit.line_trace]; rintro _ ⟨v, -, rfl⟩; exact N4_5.pt_mem_closure_half (by simp)
  show ((linePiece x y).map A.hydroChart).trace = _
  rw [N19_2.trace_map_eq h1 h.f_cont, N62_7Fin.Slit.line_trace, image_image]
  exact image_congr fun v _ => h.f_line v

end Line

theorem iv_at {l : Lens} (hv : l.valid) (z : ℂ) {w : ℂ} (hw : w ∈ H) : l.chartAt z (exchange (pt w)) = pt (Iv l z w) := by
  rw [exch_pt (N43_5Fin.ne_zero_of_H hw)]
  exact N34_5FinPrj.chartAt_pt hv z (inv_H hw)

theorem uIoo_seg {W a x y : ℝ} (hx : x ∈ uIcc W a) (hy : y ∈ uIcc W a) (hxy : x ≠ y) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    x + (y - x) * t ∈ Ioo (min W a) (max W a) := by
  have h1 : min W a ≤ x ∧ x ≤ max W a := hx
  have h2 : min W a ≤ y ∧ y ≤ max W a := hy
  rcases hxy.lt_or_gt with h | h
  · constructor <;> nlinarith [ht.1, ht.2]
  · constructor <;> nlinarith [ht.1, ht.2]

/-- **One side.** On this side of the change of the color the boundary values run along the ray from `v`, away from the change of the color. -/
theorem side_color {A : Curve} (hc : Cut A) {l : Lens} (hv : l.valid) (hi : InjOn l.project H) {z : ℂ} {K W : ℝ} {g : HField} {zs : SeedList} {s : Side}
    {e : ℂ → PlaneRay} {v : ℂ} (hub : Hub (e v) v) (hn : ∀ u ∈ dy, Nice (e u)) (fork : N31_7Fin.Fork (pos (e v) v) fun u => pos (e u) u)
    (cov : ∀ u ∈ dy, Cvr (dual K) s.θ ((criticalPair K).unsigned K) l z (-g) (e u) u)
    (lab : ∀ u ∈ dy, u ∈ points (l.window z) → ∃ i, zs i ∈ H ∧ Iv l z (zs i) = u) {κ : ℝ → ℝ}
    (hκc : ContinuousOn κ (Ioo (min W (A.endImage s)) (max W (A.endImage s))))
    (hκm : ∀ x ∈ Ioo (min W (A.endImage s)) (max W (A.endImage s)), ∀ y ∈ Ioo (min W (A.endImage s)) (max W (A.endImage s)), 0 < s.sign * (y - x) → κ x < κ y)
    (hκ : ∀ x ∈ Ioo (min W (A.endImage s)) (max W (A.endImage s)), l.chartAt z (exchange (pt (Fc A x))) = pt (pos (e v) v (κ x)))
    (hnr : ∀ a b, a < b → Ioo a b ⊆ Ioo (min W (A.endImage s)) (max W (A.endImage s)) → ¬ ∀ x ∈ Ioo a b, (Fc A x).im = 0) :
    A.colorOn K W g zs s := by
  intro x y hx hy hs a
  have hxy : x ≠ y := fun h0 => by rw [h0, sub_self, mul_zero] at hs; exact lt_irrefl _ hs
  have hseg : ∀ t ∈ Ioo (0 : ℝ) 1, x + (y - x) * t ∈ Ioo (min W (A.endImage s)) (max W (A.endImage s)) := fun t ht => uIoo_seg hx hy hxy ht
  have htr : a.trace = (fun v : ℝ => pt (Fc A v)) '' uIcc x y := hc.arc_trace x y
  constructor
  · intro hf
    exfalso
    have h1 : min x y < max x y := min_lt_max.2 hxy
    refine hnr _ _ h1 (Ioo_subset_Ioo (le_min hx.1 hy.1) (max_le hx.2 hy.2)) fun w hw => ?_
    have h2 : pt (Fc A w) ∈ frontier half := hf (by rw [htr]; exact ⟨w, Ioo_subset_Icc_self hw, rfl⟩)
    have := N43_5Fin.Two.neBot w
    have h3 : (Fc A w) ∈ closure H := mem_closure_of_tendsto (hc.lim w) (by
      filter_upwards [self_mem_nhdsWithin] with r hr using Fc_mem hc hr)
    rw [N17_2Far.isOpen_half.frontier_eq] at h2
    refine le_antisymm (not_lt.1 fun h4 => h2.2 ⟨_, h4, rfl⟩) (N29_7Fin.mem_clH.1 h3)
  · intro hh p hp q' hq'
    have hin : ∀ w ∈ uIcc x y, Fc A w ∈ H := fun w hw => by
      obtain ⟨r, hr, hre⟩ : pt (Fc A w) ∈ half := hh (by rw [htr]; exact ⟨w, hw, rfl⟩)
      rwa [← OnePoint.coe_injective hre]
    have huI : ∀ t ∈ Icc (0 : ℝ) 1, x + (y - x) * t ∈ uIcc x y := fun t ht => by rw [uIcc_img]; exact ⟨t, ht, rfl⟩
    have hne : ∃ w ∈ uIcc x y, Fc A w ≠ Fc A x := hc.fc_ncst (min_lt_max.2 hxy) _
    obtain ⟨s₁, t₁, h0, h1, h2, hpart⟩ := line_part hc.f_cont (A := fun x : ℝ => Fc A x) hc.f_line hne hp hq'
    obtain ⟨u, hud, huw, hu⟩ := rail hv hi (z := z) (B := fun t : ℝ => Fc A ((x + (y - x) * t : ℝ) : ℂ)) (μ := fun t => κ (x + (y - x) * t)) hub hn fork cov
      (hc.fc_cont.comp (by fun_prop : Continuous fun t : ℝ => x + (y - x) * t))
      (fun t ht => hin _ (huI t (Ioo_subset_Icc_self ht))) (fun r t hrt => by
        have h3 : min (x + (y - x) * r) (x + (y - x) * t) < max (x + (y - x) * r) (x + (y - x) * t) := min_lt_max.2 fun h4 => by
          have h5 : (y - x) * (t - r) = 0 := by linear_combination -h4
          rcases mul_eq_zero.1 h5 with h6 | h6
          · exact hxy (by linarith)
          · linarith
        obtain ⟨w, hw, hwn⟩ := hc.fc_ncst h3 (Fc A ((x + (y - x) * r : ℝ) : ℂ))
        have hw' : w ∈ uIcc (x + (y - x) * r) (x + (y - x) * t) := hw
        rw [uIcc_img] at hw'
        obtain ⟨o, ho, rfl⟩ := hw'
        refine ⟨r + (t - r) * o, ⟨by nlinarith [ho.1], by nlinarith [ho.2]⟩, ?_⟩
        have h7 : x + (y - x) * (r + (t - r) * o) = x + (y - x) * r + (x + (y - x) * t - (x + (y - x) * r)) * o := by ring
        rw [h7]; exact hwn)
      (hκc.comp (Continuous.continuousOn (by fun_prop)) hseg)
      (fun r hr t ht hrt => hκm _ (hseg r hr) _ (hseg t ht) (by
        rw [show x + (y - x) * t - (x + (y - x) * r) = (y - x) * (t - r) by ring, ← mul_assoc]
        exact mul_pos hs (sub_pos.2 hrt)))
      (fun t ht => OnePoint.coe_injective ((iv_at hv z (hin _ (huI t (Ioo_subset_Icc_self ht)))).symm.trans (hκ _ (hseg t ht)))) h0 h1 h2
    obtain ⟨i, hiH, hiu⟩ := lab u hud huw
    obtain ⟨n, r, hr, t, ht, e1⟩ := hu _ hiH hiu
    refine ⟨i, n, r, hr, t, ht, e1.trans ?_⟩
    rw [show a.part p q' = _ from hpart]
    refine N1_2.ofFun_congr fun o _ => ?_
    show pt (Fc A ((x + (y - x) * (s₁ + (t₁ - s₁) * o) : ℝ) : ℂ)) = pt (Fc A ((x + (y - x) * s₁ + (x + (y - x) * t₁ - (x + (y - x) * s₁)) * o : ℝ) : ℂ))
    congr 3; ring

variable {k : ℝ} {u : ℂ} {q : ℕ → ℂ} {L R L' R' : ℕ → Ray} {c c' : Contour} {i m : ℕ} {l l' : Lens} {B : Curve} {ℓ : ℂ}

/-- **The colors of the two new sides.** Here `e`, `e'` are the rays of the contour `c'` of the exchanged field. -/
theorem Tw.color (S : Tw k q u L R L' R' c c' i m l l' B ℓ) {K : ℝ} {e e' : ℂ → PlaneRay} (Wd : World k e' e (range q))
    (Wd' : World k e e' (range q)) (hdy : dy ⊆ range q)
    (hi : ∃ n : ℤ, wls (L i) (R i) = ((e' (q i)).sequence, ((e (q i)).addIndex n).sequence))
    (hm : ∃ n : ℤ, wls (L' m) (R' m) = ((e (q m)).sequence, ((e' (q m)).addIndex n).sequence))
    (fL : N31_7Fin.Fork (pos (e (q m)) (q m)) fun u => pos (e u) u) (fR : N31_7Fin.Fork (pos (e' (q m)) (q m)) fun u => pos (e' u) u)
    {g : HField} {zs : SeedList} (cL : ∀ u ∈ dy, Cvr (dual K) Side.left.θ ((criticalPair K).unsigned K) l (q i) (-g) (e u) u)
    (cR : ∀ u ∈ dy, Cvr (dual K) Side.right.θ ((criticalPair K).unsigned K) l (q i) (-g) (e' u) u)
    (lab : ∀ u ∈ dy, u ∈ points (l.window (q i)) → ∃ j, zs j ∈ H ∧ Iv l (q i) (zs j) = u)
    {α : ℂ → ℝ} {W : ℝ} {i₀ n₀ : ℤ} (hR : Rsp (Bb l l' (q i) (q m) (B.byLabel ℓ)) α ((B.byLabel ℓ).endImage .left) ((B.byLabel ℓ).endImage .right) i₀ W n₀)
    (s : Side) : (B.byLabel ℓ).colorOn K W g zs s := by
  have mm := mem_range_self (f := q) m
  have hin : InjOn l.project H := fun w hw v hv e => S.prj_inj hw hv (congrArg (· + q i) e)
  obtain ⟨n, hm'⟩ := id hm
  obtain ⟨⟨κl, l1, l2, l3⟩, κr, r1, r2, r3⟩ := S.ride (Wd'.nL _ mm) (Wd'.nR _ mm) hm' rfl rfl hR
  cases s
  · have e1 : min W ((B.byLabel ℓ).endImage .left) = (B.byLabel ℓ).endImage .left := min_eq_right hR.mem.1
    have e2 : max W ((B.byLabel ℓ).endImage .left) = W := max_eq_left hR.mem.1
    refine side_color S.cut S.val hin (Wd'.hub mm) (fun u hu => Wd'.nL u (hdy hu)) fL cL lab (κ := κl) ?_ ?_ ?_ ?_ <;> rw [e1, e2]
    · exact l1
    · intro x hx y hy hxy
      refine l2 hy hx ?_
      simp only [Side.sign] at hxy; linarith
    · exact l3
    · intro a b hab hsub
      exact S.no_real Wd hi hm rfl rfl hR hab (.inl hsub)
  · have e1 : min W ((B.byLabel ℓ).endImage .right) = W := min_eq_left hR.mem.2
    have e2 : max W ((B.byLabel ℓ).endImage .right) = (B.byLabel ℓ).endImage .right := max_eq_right hR.mem.2
    refine side_color S.cut S.val hin (Wd.hub mm) (fun u hu => Wd'.nR u (hdy hu)) fR cR lab (κ := κr) ?_ ?_ ?_ ?_ <;> rw [e1, e2]
    · exact r1
    · intro x hx y hy hxy
      refine r2 hx hy ?_
      simp only [Side.sign] at hxy; linarith
    · exact r3
    · intro a b hab hsub
      exact S.no_real Wd hi hm rfl rfl hR hab (.inr hsub)

end IGBlueprint.Lib.N48_2Fin
