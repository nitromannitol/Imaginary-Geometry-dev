import IGBlueprint.Lib.N63_6FinSwl
import IGBlueprint.Lib.N62_7FinGeo

/-!
# Node 63.6: a slit inside a window

`Gc G`: a real chart of the disk of radius `2`. `Slc f U T x w`: a chart `f` of the outer component `U` of the half-plane off a landed
curve with points `T`; `x` is the landing point, `0` and `-w` are the corners. If `T` lies in the image of the closed half-disk of
radius `ρ < 2`: the image of the outer half-ring lies in `U` (`ring_sub`), the part of `U` in the image of a larger half-disk is connected
(`part_conn`), and every point off the image of the small half-disk is reached (`outside`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped ComplexConjugate

namespace IGBlueprint.Lib.N63_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N59_2Fin (Hc)

/-- A real chart of the disk of radius `2`. -/
structure Gc (G : ℂ → ℂ) : Prop where
  hol : DifferentiableOn ℂ G (ball 0 2)
  inj : InjOn G (ball 0 2)
  up : ∀ z ∈ ball (0:ℂ) 2, 0 < z.im → 0 < (G z).im
  re : ∀ z ∈ ball (0:ℂ) 2, z.im = 0 → (G z).im = 0
  dn : ∀ z ∈ ball (0:ℂ) 2, z.im < 0 → (G z).im < 0

/-- A chart of the outer component of the half-plane off a landed curve. -/
structure Slc (f : ℂ → ℂ) (U T : Set ℂ) (x w : ℝ) : Prop where
  hol : DifferentiableOn ℂ f H
  cont : ContinuousOn f Hc
  sph : ContinuousOn (atInfinity f) (closure half)
  bij : BijOn f H U
  im : ∀ v ∈ Hc, f v ∈ Hc
  rl : ∀ v : ℝ, f v ∉ U
  bdd : ∃ M, ∀ v ∈ Hc, ‖f v - v‖ ≤ M
  uo : IsOpen U
  uc : IsConnected U
  sub : U ⊆ H \ T
  comp : ∀ C : Set ℂ, IsPreconnected C → C ⊆ H \ T → (C ∩ U).Nonempty → C ⊆ U
  tc : IsCompact T
  ts : T ⊆ Hc
  tr : ∀ w ∈ T, w.im = 0 → w = x
  tx : (x:ℂ) ∈ T
  tn : (T ∩ H).Nonempty
  rcl : ∀ w : ℝ, w ≠ x → (w:ℂ) ∈ closure U
  surj : ∀ w : ℝ, w ≠ x → ∃ v : ℝ, f v = w
  fib : ∀ c, {v ∈ Hc | f v = c}.Finite
  rinj : ∀ v v' : ℝ, f v ∉ T → f v = f v' → v = v'
  tip : ∀ v : ℝ, f v = x ↔ v = 0 ∨ v = -w
  pos : 0 < w

theorem hd_two {ρ : ℝ} (h : ρ < 2) : hd ρ ⊆ ball (0:ℂ) 2 := fun _ hu => mem_ball_zero_iff.2 (hu.2.trans_lt h)

/-- The open half-ring. -/
def Ar (ρ r : ℝ) : Set ℂ := {u | 0 < u.im ∧ ρ < ‖u‖ ∧ ‖u‖ < r}

theorem polar {u : ℂ} (h : 0 < u.im) : u = Complex.exp ((Real.log ‖u‖ : ℝ) + (u.arg : ℝ) * I) ∧ u.arg ∈ Ioo 0 Real.pi := by
  have h0 : u ≠ 0 := fun h' => by rw [h'] at h; simp at h
  have h1 : u.arg ∈ Ioo 0 Real.pi := by
    have h2 := Complex.arg_nonneg_iff.2 h.le
    refine ⟨lt_of_le_of_ne h2 fun h3 => ?_, lt_of_le_of_ne (Complex.arg_le_pi u) fun h3 => ?_⟩
    · exact h.ne' (Complex.arg_eq_zero_iff.1 h3.symm).2
    · exact h.ne' (Complex.arg_eq_pi_iff.1 h3).2
  refine ⟨?_, h1⟩
  rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.2 h0), Complex.norm_mul_exp_arg_mul_I]

theorem ar_conn {ρ r : ℝ} (h0 : 0 < ρ) : IsPreconnected (Ar ρ r) := by
  by_cases hr : 0 < r
  · have h1 : Ar ρ r = Complex.exp '' (Ioo (Real.log ρ) (Real.log r) ×ℂ Ioo 0 Real.pi) := by
      ext u
      constructor
      · rintro ⟨h1, h2, h3⟩
        obtain ⟨e, h4⟩ := polar h1
        have hu : 0 < ‖u‖ := h0.trans h2
        refine ⟨_, ?_, e.symm⟩
        rw [mem_reProdIm]
        refine ⟨?_, ?_⟩
        · simpa using ⟨Real.log_lt_log h0 h2, Real.log_lt_log hu h3⟩
        · simpa using h4
      · rintro ⟨s, hs, rfl⟩
        rw [mem_reProdIm] at hs
        refine ⟨?_, ?_, ?_⟩
        · rw [Complex.exp_im]; exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_mem_Ioo hs.2)
        · rw [Complex.norm_exp]; exact (Real.log_lt_iff_lt_exp h0).1 hs.1.1
        · rw [Complex.norm_exp]; exact (Real.lt_log_iff_exp_lt hr).1 hs.1.2
    rw [h1]
    refine IsPreconnected.image ?_ _ Complex.continuous_exp.continuousOn
    exact (((convex_Ioo (Real.log ρ) (Real.log r)).is_linear_preimage Complex.reLm.isLinear).inter
      ((convex_Ioo 0 Real.pi).is_linear_preimage Complex.imLm.isLinear)).isPreconnected
  · have : Ar ρ r = ∅ := by
      ext u; simp only [Ar, mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rintro ⟨-, h2, h3⟩; linarith
    rw [this]; exact isPreconnected_empty

theorem Hc_conn : IsPreconnected Hc := (convex_halfSpace_im_ge 0).isPreconnected

theorem H_conn : IsPreconnected H := (convex_halfSpace_im_gt 0).isPreconnected

namespace Gc

variable {G : ℂ → ℂ} (W : Gc G)
include W

theorem op {V : Set ℂ} (hV : IsOpen V) (h : V ⊆ ball 0 2) : IsOpen (G '' V) :=
  QuantumZipper.CA.isOpen_image_of_injOn' hV (W.hol.mono h) (W.inj.mono h)

theorem cpt {K : Set ℂ} (hK : IsCompact K) (h : K ⊆ ball 0 2) : IsCompact (G '' K) :=
  hK.image_of_continuousOn (W.hol.continuousOn.mono h)

theorem im_pos {u : ℂ} (hu : u ∈ ball (0:ℂ) 2) : 0 < (G u).im ↔ 0 < u.im := by
  refine ⟨fun h => ?_, W.up u hu⟩
  rcases lt_trichotomy u.im 0 with h1 | h1 | h1
  · exact absurd (W.dn u hu h1) (not_lt.2 h.le)
  · exact absurd (W.re u hu h1) h.ne'
  · exact h1

theorem im_nn {u : ℂ} (hu : u ∈ ball (0:ℂ) 2) : 0 ≤ (G u).im ↔ 0 ≤ u.im := by
  constructor
  · intro h; by_contra h1; exact absurd (W.dn u hu (not_le.1 h1)) (not_lt.2 h)
  · intro h
    rcases h.eq_or_lt with h1 | h1
    · exact (W.re u hu h1.symm).ge
    · exact (W.up u hu h1).le

theorem im_zero {u : ℂ} (hu : u ∈ ball (0:ℂ) 2) (h : (G u).im = 0) : u.im = 0 :=
  le_antisymm (not_lt.1 fun h1 => (W.up u hu h1).ne' h) ((W.im_nn hu).1 h.ge)

end Gc

section Ring

variable {G f : ℂ → ℂ} {U T : Set ℂ} {x w ρ : ℝ} (W : Gc G) (S : Slc f U T x w) (h0 : 0 < ρ) (h2 : ρ < 2) (hT : T ⊆ G '' hd ρ)
include W S h0 h2 hT

omit S h0 in
theorem ring_off {r : ℝ} (hr : r ≤ 2) : G '' Ar ρ r ⊆ H \ T := by
  rintro _ ⟨u, hu, rfl⟩
  have hub : u ∈ ball (0:ℂ) 2 := mem_ball_zero_iff.2 (hu.2.2.trans_le hr)
  refine ⟨W.up u hub hu.1, fun h => ?_⟩
  obtain ⟨u', hu', e⟩ := hT h
  rw [W.inj (hd_two h2 hu') hub e] at hu'
  exact absurd hu'.2 (not_le.2 hu.2.1)

/-- **The half-ring lies in the outer component.** -/
theorem ring_sub {r : ℝ} (h1 : ρ < r) (hr : r ≤ 2) : G '' Ar ρ r ⊆ U := by
  have hsub : Ar ρ r ⊆ ball (0:ℂ) 2 := fun u hu => mem_ball_zero_iff.2 (hu.2.2.trans_le hr)
  refine S.comp _ ((ar_conn h0).image _ (W.hol.continuousOn.mono hsub)) (ring_off W h2 hT hr) ?_
  set y : ℝ := (ρ + r) / 2 with hy
  have hyn : ‖(y:ℂ)‖ = y := by rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hyb : (y:ℂ) ∈ ball (0:ℂ) 2 := by rw [mem_ball_zero_iff, hyn]; linarith
  have hre : G y = (((G y).re : ℝ) : ℂ) := Complex.ext rfl (by rw [W.re _ hyb (ofReal_im y)]; simp)
  have hne : (G y).re ≠ x := fun h => by
    obtain ⟨u, hu, e⟩ := hT S.tx
    have h3 := W.inj (hd_two h2 hu) hyb (by rw [e, hre, h])
    rw [h3] at hu
    have := hu.2; rw [hyn] at this; linarith
  have h3 := S.rcl _ hne
  rw [← hre] at h3
  have ho : IsOpen (ball (0:ℂ) 2 ∩ {u | ρ < ‖u‖ ∧ ‖u‖ < r}) :=
    isOpen_ball.inter ((isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const))
  obtain ⟨_, ⟨u, hu, rfl⟩, h4⟩ := mem_closure_iff.1 h3 _ (W.op ho inter_subset_left)
    ⟨y, ⟨hyb, by rw [mem_ofPred_eq, hyn]; constructor <;> linarith⟩, rfl⟩
  have h5 : 0 < (G u).im := (S.sub h4).1
  exact ⟨_, ⟨u, ⟨(W.im_pos hu.1).1 h5, hu.2⟩, rfl⟩, h4⟩

/-- **The part of the outer component inside a larger half-disk is connected.** -/
theorem part_conn {r : ℝ} (h1 : ρ < r) (hr : r ≤ 2) : IsPreconnected (U ∩ G '' halfDisk r) := by
  have hD : halfDisk r ⊆ ball (0:ℂ) 2 := fun u hu => mem_ball_zero_iff.2 ((mem_ball_zero_iff.1 hu.2).trans_le hr)
  have hDo : IsOpen (halfDisk r) := QuantumZipper.isOpen_H.inter isOpen_ball
  set M := U ∩ G '' halfDisk r with hM
  have hMo : IsOpen M := S.uo.inter (W.op hDo hD)
  have hA : G '' Ar ρ r ⊆ M := fun y hy => ⟨ring_sub W S h0 h2 hT h1 hr hy, by
    obtain ⟨u, hu, rfl⟩ := hy; exact ⟨u, ⟨hu.1, mem_ball_zero_iff.2 hu.2.2⟩, rfl⟩⟩
  have hAc : IsPreconnected (G '' Ar ρ r) := (ar_conn h0).image _ (W.hol.continuousOn.mono fun u hu =>
    mem_ball_zero_iff.2 (hu.2.2.trans_le hr))
  have hAn : (G '' Ar ρ r).Nonempty := by
    refine ⟨_, ⟨(((ρ + r) / 2 : ℝ) : ℂ) * I, ⟨?_, ?_⟩, rfl⟩⟩
    · simp; linarith
    · rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]; constructor <;> linarith
  have key : ∀ u v : Set ℂ, IsOpen u → IsOpen v → M ⊆ u ∪ v → M ∩ (u ∩ v) = ∅ → G '' Ar ρ r ⊆ u → M ∩ v = ∅ := by
    intro u v hu hv huv he hAu
    by_contra hne
    have hPo : IsOpen (M ∩ v) := hMo.inter hv
    have hPh : M ∩ v ⊆ G '' hd ρ := by
      rintro _ ⟨⟨hyU, q, hq, rfl⟩, hyv⟩
      refine ⟨q, ⟨le_of_lt hq.1, not_lt.1 fun h => ?_⟩, rfl⟩
      have h3 : G q ∈ G '' Ar ρ r := ⟨q, ⟨hq.1, h, mem_ball_zero_iff.1 hq.2⟩, rfl⟩
      have h4 : G q ∈ M ∩ (u ∩ v) := ⟨hA h3, hAu h3, hyv⟩
      rw [he] at h4; exact h4
    have hcl : IsClosed (G '' hd ρ) := (W.cpt (hd_compact ρ) (hd_two h2)).isClosed
    have h3 : U ⊆ (M ∩ v) ∪ (closure (M ∩ v))ᶜ := by
      intro y hy
      by_cases hyc : y ∈ closure (M ∩ v)
      · left
        obtain ⟨q, hq, rfl⟩ := closure_minimal hPh hcl hyc
        have hqb := hd_two h2 hq
        have hqM : G q ∈ M := ⟨hy, q, ⟨(W.im_pos hqb).1 (S.sub hy).1, mem_ball_zero_iff.2 (hq.2.trans_lt h1)⟩, rfl⟩
        refine ⟨hqM, (huv hqM).resolve_left fun hqu => ?_⟩
        obtain ⟨p, hp1, hp2, hp3⟩ := mem_closure_iff.1 hyc _ hu hqu
        have : p ∈ M ∩ (u ∩ v) := ⟨hp2, hp1, hp3⟩
        rw [he] at this; exact this
      · exact Or.inr hyc
    have h4 := isPreconnected_iff_subset_of_disjoint.1 S.uc.isPreconnected _ _ hPo isClosed_closure.isOpen_compl h3 (by
      ext y; simp only [mem_inter_iff, mem_empty_iff_false, iff_false]
      exact fun h => h.2.2 (subset_closure h.2.1))
    obtain ⟨a, ha⟩ := hAn
    rcases h4 with h4 | h4
    · have h5 := h4 (hA ha).1
      have : a ∈ M ∩ (u ∩ v) := ⟨h5.1, hAu ha, h5.2⟩
      rw [he] at this; exact this
    · obtain ⟨b, hb⟩ := nonempty_iff_ne_empty.2 hne
      exact h4 hb.1.1 (subset_closure hb)
  rw [isPreconnected_iff_subset_of_disjoint]
  intro u v hu hv huv he
  rcases isPreconnected_iff_subset_of_disjoint.1 hAc u v hu hv (hA.trans huv) (by
    rw [← subset_empty_iff, ← he]; exact inter_subset_inter_left _ hA) with h | h
  · left; intro y hy
    refine (huv hy).resolve_right fun hv' => ?_
    have : y ∈ M ∩ v := ⟨hy, hv'⟩
    rw [key u v hu hv huv he h] at this; exact this
  · right; intro y hy
    refine (huv hy).resolve_left fun hv' => ?_
    have : y ∈ M ∩ u := ⟨hy, hv'⟩
    rw [key v u hv hu (by rwa [union_comm]) (by rwa [inter_comm v u]) h] at this; exact this

/-- **Every point of the closed half-plane off the small half-disk is reached.** -/
theorem outside {y : ℂ} (hy : y ∈ Hc) (hn : y ∉ G '' hd ρ) : ∃ v ∈ Hc, f v = y := by
  rcases (show 0 ≤ y.im from hy).eq_or_lt with h | h
  · have e : y = ((y.re : ℝ) : ℂ) := Complex.ext rfl (by simp [← h])
    obtain ⟨v, hv⟩ := S.surj y.re fun hx => hn (hT (by rw [e, hx]; exact S.tx))
    exact ⟨v, by simp [Hc], by rw [hv, ← e]⟩
  suffices hyU : y ∈ U by
    obtain ⟨v, hv, e⟩ := S.bij.surjOn hyU
    exact ⟨v, N59_2Fin.H_sub hv, e⟩
  by_contra hyU
  have hcl : IsClosed (G '' hd ρ) := (W.cpt (hd_compact ρ) (hd_two h2)).isClosed
  set B : Set ℂ := (H ∩ (G '' hd ρ)ᶜ) \ U with hB
  have hBo : IsOpen B := by
    rw [Metric.isOpen_iff]
    rintro b ⟨⟨hb1, hb2⟩, hb3⟩
    obtain ⟨ε, hε, hs⟩ := Metric.isOpen_iff.1 (QuantumZipper.isOpen_H.inter hcl.isOpen_compl) b ⟨hb1, hb2⟩
    refine ⟨ε, hε, fun c hc => ⟨hs hc, fun hcU => hb3 ?_⟩⟩
    exact S.comp _ (convex_ball b ε).isPreconnected (fun d hd => ⟨(hs hd).1, fun h => (hs hd).2 (hT h)⟩) ⟨c, hc, hcU⟩
      (mem_ball_self hε)
  have hDo : IsOpen (G '' halfDisk 2) := W.op (QuantumZipper.isOpen_H.inter isOpen_ball) inter_subset_right
  have hoff : ∀ q ∈ halfDisk 2, G q ∉ B := fun q hq hqB => by
    by_cases h3 : ‖q‖ ≤ ρ
    · exact hqB.1.2 ⟨q, ⟨le_of_lt hq.1, h3⟩, rfl⟩
    · exact hqB.2 (ring_sub W S h0 h2 hT h2 le_rfl ⟨q, ⟨hq.1, not_le.1 h3, mem_ball_zero_iff.1 hq.2⟩, rfl⟩)
  rcases isPreconnected_iff_subset_of_disjoint.1 H_conn B (U ∪ G '' halfDisk 2) hBo (S.uo.union hDo) (fun c hc => by
      by_cases h3 : c ∈ U
      · exact Or.inr (Or.inl h3)
      · by_cases h4 : c ∈ G '' hd ρ
        · obtain ⟨q, hq, rfl⟩ := h4
          exact Or.inr (Or.inr ⟨q, ⟨(W.im_pos (hd_two h2 hq)).1 hc, hd_two h2 hq⟩, rfl⟩)
        · exact Or.inl ⟨⟨hc, h4⟩, h3⟩) (by
      ext c; simp only [mem_inter_iff, mem_union, mem_empty_iff_false, iff_false]
      rintro ⟨-, h3, h4 | ⟨q, hq, rfl⟩⟩
      · exact h3.2 h4
      · exact hoff q hq h3) with h3 | h3
  · obtain ⟨t, ht, htH⟩ := S.tn
    exact (h3 htH).1.2 (hT ht)
  · rcases h3 h with h4 | ⟨q, hq, rfl⟩
    · exact hyU h4
    · exact hoff q hq ⟨⟨h, hn⟩, hyU⟩

end Ring

/-- Off the curve the chart is injective. -/
theorem Slc.uniq {f : ℂ → ℂ} {U T : Set ℂ} {x w : ℝ} (S : Slc f U T x w) {v v' : ℂ} (hv : v ∈ Hc) (hv' : v' ∈ Hc) (hn : f v ∉ T)
    (e : f v = f v') : v = v' := by
  have hr : ∀ {v : ℂ}, v ∈ Hc → v ∉ H → v = ((v.re : ℝ) : ℂ) := fun {v} h h' =>
    Complex.ext rfl (by have h1 : 0 ≤ v.im := h; have h2 : ¬ 0 < v.im := h'; simp; linarith)
  by_cases h1 : v ∈ H
  · have h3 : v' ∈ H := by
      by_contra h2
      refine S.rl v'.re ?_
      rw [← hr hv' h2, ← e]; exact S.bij.mapsTo h1
    exact S.bij.injOn h1 h3 e
  · by_cases h2 : v' ∈ H
    · exfalso
      refine S.rl v.re ?_
      rw [← hr hv h1, e]; exact S.bij.mapsTo h2
    · have e1 := hr hv h1
      have e2 := hr hv' h2
      rw [e1, e2]
      rw [e1] at hn e
      rw [e2] at e
      exact congrArg _ (S.rinj _ _ hn e)

end IGBlueprint.Lib.N63_6Fin
