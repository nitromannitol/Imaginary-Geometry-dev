import IGBlueprint.Lib.N48_2FinFld

/-!
# Node 48.2: the mean of the surviving field in the scene

`Sc.comp_half`: the domain of the label, seen in the first disk, is a component off the rays. `Tw.bb_lift`: the argument of the derivative of the
chart in the second disk. `Tw.mean`: the mean of the plane field, read in the chart of the label, is the mean of `twoNewBanks`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Function
open scoped Real Classical
open SupercriticalConformalCovariance (IsConformalBijection)

namespace IGBlueprint.Lib.N48_2Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N36_2Fin (prj arl)

/-- A component of one of two disjoint open sets is a component of their union. -/
theorem comp_add {X : Type} [TopologicalSpace X] {O₁ O₂ W : Set X} (h1 : IsOpen O₁) (h2 : IsOpen O₂) (hd : Disjoint O₁ O₂) (h : IsComp O₁ W) :
    IsComp (O₁ ∪ O₂) W := by
  obtain ⟨x, hx, rfl⟩ := h
  refine ⟨x, .inl hx, Subset.antisymm (connectedComponentIn_mono x subset_union_left) ?_⟩
  refine isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn (.inl hx)) ?_
  exact isPreconnected_connectedComponentIn.subset_left_of_subset_union h1 h2 hd (connectedComponentIn_subset _ _)
    ⟨x, mem_connectedComponentIn (.inl hx), hx⟩

/-- The points of the half-plane which are off the open set `O` in the plane. -/
def Sx (l : Lens) (z : ℂ) (O : Set ℂ) : Set ℂ := {w | prj l z w ∉ O}

theorem mem_sx {l : Lens} {z : ℂ} {O : Set ℂ} {w : ℂ} : w ∈ H \ Sx l z O ↔ w ∈ H ∧ prj l z w ∈ O :=
  and_congr_right fun _ => not_not

theorem uns_val {k : ℝ} (hk : 0 < k) {l : Lens} {z : ℂ} (hv : l.valid) (hi : InjOn (prj l z) H) {O : Set ℂ} (hO : IsOpen O) {M : PlaneField}
    (hM : HarmonicDist M O) (c : ℝ) {w : ℂ} (hw : w ∈ H) (hwO : prj l z w ∈ O) :
    hvalue (l.unsigned k z (shift M c)) w = hvalue M (prj l z w) + (-chi k * arl l w + c) := by
  have h1 := N43_3Fin.Rst.lift_harm (prj_diff (z := z) hv) (prj_lift hv)
  have h2 : Harmonic H (fun w => -chi k * arl l w + c) :=
    (InteractingSLE.Impl.harmonicOnNhd_const_mul (-chi k) h1).add fun _ _ => InnerProductSpace.harmonicAt_const _
  have hal : ContinuousOn (fun ζ => -chi k * arl l ζ) H := continuousOn_const.mul (prj_lift (z := z) hv).1
  rw [N36_2Fin.uns_eq hk hv (fun a ha b hb e => hi ha hb (congrArg (· + z) e)), pull_shift (prj_diff hv) hi hal]
  exact (pull_harm (prj_diff hv) hi h2 hO hM).2.2 w hw hwO

namespace Sc
variable {k : ℝ} {u : ℂ} {q : ℕ → ℂ} {L R : ℕ → Ray} {c : Contour} {i m : ℕ} {l : Lens} {B : Curve} {ℓ : ℂ}
variable (S : Sc k q u L R c i m l B ℓ) {O : Set ℂ}
  (hO : ∀ x ∈ points (l.window (q i)), x ∈ O ↔ x ∈ points (c.openSide (q m) .left) ∨ x ∈ points (c.openSide (q m) .right))
include S hO

theorem dom_off : Dm l (q i) (B.byLabel ℓ) ⊆ O := fun x hx => (hO x (S.dom_sub hx).1).2 (.inl (S.dom_sub hx).2)

/-- The domain is a component of the disk off the rays of the mark. -/
theorem comp_off : IsComp (points (l.window (q i)) ∩ O) (Dm l (q i) (B.byLabel ℓ)) := by
  have e : points (l.window (q i)) ∩ O = points (l.window (q i)) ∩ points (c.openSide (q m) .left) ∪
      points (l.window (q i)) ∩ points (c.openSide (q m) .right) := by
    ext x
    rw [← inter_union_distrib_left]
    exact and_congr_right fun hx => hO x hx
  rw [e]
  have hw := (l.window (q i)).isOpen
  exact comp_add (hw.inter (c.openSide (q m) .left).isOpen) (hw.inter (c.openSide (q m) .right).isOpen)
    ((S.geo.prj_disj S.sites m).mono inter_subset_right inter_subset_right) S.dom_comp

/-- **The domain in the first disk is a component off the rays.** -/
theorem comp_half : IsComp (H \ Sx l (q i) O) (Jc (B.byLabel ℓ) '' H) := by
  have h2 := S.conf
  have hinv := InteractingSLE.isConformalBijection_invFunOn QuantumZipper.isOpen_H h2
  set F := localCoord (l.chartAt (q i)) with hF
  have hl : ∀ w ∈ H, invFunOn F H (F w) = w := fun w hw => h2.2.injOn.leftInvOn_invFunOn hw
  have hr : ∀ x ∈ points (l.window (q i)), F (invFunOn F H x) = x := fun x hx => invFunOn_eq (h2.2.surjOn hx)
  have e1 : invFunOn F H '' (points (l.window (q i)) ∩ O) = H \ Sx l (q i) O := by
    ext w
    rw [mem_sx]
    constructor
    · rintro ⟨x, ⟨hx, hxO⟩, rfl⟩
      refine ⟨hinv.2.mapsTo hx, ?_⟩
      have h3 : F (invFunOn F H x) = prj l (q i) (invFunOn F H x) := prj_eq S.val (hinv.2.mapsTo hx)
      show prj l (q i) (invFunOn F H x) ∈ O
      rwa [← h3, hr x hx]
    · rintro ⟨hw, hwO⟩
      rw [← prj_eq S.val hw] at hwO
      exact ⟨F w, ⟨h2.2.mapsTo hw, hwO⟩, hl w hw⟩
  have e2 : invFunOn F H '' Dm l (q i) (B.byLabel ℓ) = Jc (B.byLabel ℓ) '' H := by
    rw [Dm, image_image]
    exact image_congr fun w hw => hl _ (S.jc_mem hw)
  rw [← e1, ← e2]
  refine comp_img (χ := F) (hinv.1.continuousOn.mono inter_subset_left) (h2.1.continuousOn.mono ?_) (fun x hx => hr x hx.1) (S.comp_off hO)
  rintro _ ⟨x, hx, rfl⟩
  exact hinv.2.mapsTo hx.1

end Sc

namespace Tw
variable {k : ℝ} {u : ℂ} {q : ℕ → ℂ} {L R L' R' : ℕ → Ray} {c c' : Contour} {i m : ℕ} {l l' : Lens} {B : Curve} {ℓ : ℂ}
variable (S : Tw k q u L R L' R' c c' i m l l' B ℓ)
include S

theorem val' : l'.valid := S.fit'.1.1.1

theorem bb_prj {w : ℂ} (hw : w ∈ H) : prj l' (q m) (Bb l l' (q i) (q m) (B.byLabel ℓ) w) = Ps l (q i) (B.byLabel ℓ) w := by
  rw [← prj_eq S.val' (S.bb_mem hw)]; exact S.bb_eq hw

theorem prj_inj' : InjOn (prj l' (q m)) H := S.conf'.2.injOn.congr fun _ hw => prj_eq S.val' hw

/-- **The argument of the derivative of the chart in the second disk.** -/
theorem bb_lift : Lift H (Bb l l' (q i) (q m) (B.byLabel ℓ)) fun w => At l (B.byLabel ℓ) w - arl l' (Bb l l' (q i) (q m) (B.byLabel ℓ) w) := by
  have h1 : Lift H (localCoord (l'.chartAt (q m))) (arl l') :=
    N6_4Fin.lift_congr (prj_lift (z := q m) S.val') fun w hw => prj_eq S.val' hw
  exact N28_2FinPer.lift_pull S.conf'.1 S.conf'.2.injOn h1 S.conf_ps.1
    (by rw [S.conf'.2.image_eq]; exact fun w hw => S.ps_mem hw) S.toSc.ps_lift

/-- **The mean of the plane field in the chart of the label.** The constant `c₁` is the change of the section at the second disk. -/
theorem mean {K : ℝ} (hK : 0 < K) (hk : k = dual K) (hv : (1 + crit K) * lam K = -lam K + π * chi (dual K)) {O : Set ℂ} (hOo : IsOpen O)
    (hO : ∀ x ∈ points (l.window (q i)), x ∈ O ↔ x ∈ points (c.openSide (q m) .left) ∨ x ∈ points (c.openSide (q m) .right))
    {M : PlaneField} (hM : HarmonicDist M O) {c₁ : ℝ} (j : ℤ) (hc : c₁ = j * period k + π * chi k)
    (B₀ : Bnd K (Sx l (q i) O) (l.unsigned k (q i) M)) (B₁ : Bnd K (Sx l' (q m) O) (l'.unsigned k (q m) (shift M c₁))) :
    ∃ (W : ℝ) (n : ℤ), W ∈ Icc ((B.byLabel ℓ).endImage .left) ((B.byLabel ℓ).endImage .right) ∧
      (∀ w ∈ H, hvalue M (Ps l (q i) (B.byLabel ℓ) w) + Bt k l (B.byLabel ℓ) w =
        (twoNewBanks K ((B.byLabel ℓ).endImage .left) ((B.byLabel ℓ).endImage .right) W n).mean w) ∧
      ∀ x ∈ Ioo ((B.byLabel ℓ).endImage .left) ((B.byLabel ℓ).endImage .right), ∀ y : ℝ,
        Tendsto (Bb l l' (q i) (q m) (B.byLabel ℓ)) (𝓝[H] (x : ℂ)) (𝓝[H] (y : ℂ)) → (x < W → y < 0) ∧ (W < x → 0 < y) := by
  have hk0 : 0 < k := by rw [hk]; exact div_pos (by norm_num) hK
  set A := B.byLabel ℓ with hA
  have e0 : ∀ w ∈ H, hvalue M (Ps l (q i) A w) + Bt k l A w = hvalue (l.unsigned k (q i) M) (Jc A w) -
      chi (dual K) * (Ac A w - 2 * (Fc A w).arg) - π * chi (dual K) := fun w hw => by
    have h1 := uns_val hk0 S.toSc.val S.toSc.prj_inj hOo hM 0 (S.toSc.jc_mem hw)
      (by rw [← S.toSc.ps_eq hw]; exact S.toSc.dom_off hO ⟨w, hw, rfl⟩)
    rw [N25_2Pin.shift_zero, ← S.toSc.ps_eq hw] at h1
    rw [h1, ← hk]
    unfold Bt At; ring
  obtain ⟨W, n, h1, h2, h3⟩ := mean_fib S.toSc.cut B₀ B₁ (S.toSc.comp_half hO) S.along S.bb_lift
    (fun w hw => mem_sx.2 ⟨S.bb_mem hw, by rw [S.bb_prj hw]; exact S.toSc.dom_off hO ⟨w, hw, rfl⟩⟩) (-j - 1) (fun w hw => by
      rw [← e0 w hw, uns_val hk0 S.val' S.prj_inj' hOo hM c₁ (S.bb_mem hw)
        (by rw [S.bb_prj hw]; exact S.toSc.dom_off hO ⟨w, hw, rfl⟩), S.bb_prj hw, hc, ← hk]
      unfold Bt period
      push_cast; ring) hv
  exact ⟨W, n, h1, fun w hw => (e0 w hw).trans (h2 w hw), h3⟩

end Tw
end IGBlueprint.Lib.N48_2Fin
