import InteractingSLE.Foundations.Topology.ThetaCurve
import InteractingSLE.Foundations.Loewner.HullBasic

/-!
# Node 5.4, unforced launch: the pocket cut off by a crosscut

`γ` is a simple arc of the closed half-plane from `0` to `x₀ > 0`, inside `ℍ` in between. With its
mirror image it bounds a Jordan domain `D`, symmetric in the real line, with `D ∩ ℝ = (0, x₀)`; the
filled hull of `γ` is `γ` together with the upper half of `D`.
-/

set_option autoImplicit false
noncomputable section

open Set Metric Bornology Filter Topology Complex
open scoped ComplexConjugate

namespace IGBlueprint.Lib.N5_4Fin

open QuantumZipper (H)
open InteractingSLE (fillH)
open InteractingSLE.WangWu
open InteractingSLE.Foundations.ThetaCurve (IsArcFrom arc isJordanCurve_arc_union
  mem_jordanIn_or_mem_jordanOut subset_jordanOut_of_not_isBounded)

/-- A simple arc from `0` to `x₀ > 0`, in `ℍ` in between. -/
structure Arc (γ : ℝ → ℂ) (x₀ : ℝ) : Prop where
  cont : ContinuousOn γ (Icc 0 1)
  inj : InjOn γ (Icc 0 1)
  zero : γ 0 = 0
  one : γ 1 = x₀
  pos : 0 < x₀
  mem : MapsTo γ (Ioo 0 1) H

/-- The arc and its mirror image. -/
def dbl (γ : ℝ → ℂ) : Set ℂ := arc γ ∪ arc fun t => conj (γ t)

/-- The symmetric pocket. -/
def pocket (γ : ℝ → ℂ) : Set ℂ := jordanIn (dbl γ)

theorem not_isBounded_ray_left (a h : ℝ) : ¬ IsBounded {w : ℂ | w.im = h ∧ w.re ≤ a} := by
  intro hb
  obtain ⟨R, hR⟩ := hb.subset_closedBall 0
  have h1 : (⟨min a (-|R| - 1), h⟩ : ℂ) ∈ closedBall (0 : ℂ) R := hR ⟨rfl, min_le_left _ _⟩
  rw [mem_closedBall, dist_zero_right] at h1
  have h2 := (abs_re_le_norm _).trans h1
  have h3 : min a (-|R| - 1) ≤ -|R| - 1 := min_le_right _ _
  have h4 := neg_le_abs (min a (-|R| - 1))
  simp only at h2
  linarith [le_abs_self R]

theorem not_isBounded_ray_right (a h : ℝ) : ¬ IsBounded {w : ℂ | w.im = h ∧ a ≤ w.re} := by
  intro hb
  obtain ⟨R, hR⟩ := hb.subset_closedBall 0
  have h1 : (⟨max a (|R| + 1), h⟩ : ℂ) ∈ closedBall (0 : ℂ) R := hR ⟨rfl, le_max_left _ _⟩
  rw [mem_closedBall, dist_zero_right] at h1
  have h2 := (abs_re_le_norm _).trans h1
  have h3 : |R| + 1 ≤ max a (|R| + 1) := le_max_right _ _
  have h4 := le_abs_self (max a (|R| + 1))
  simp only at h2
  linarith [le_abs_self R]

theorem isPreconnected_ray_left (a h : ℝ) : IsPreconnected {w : ℂ | w.im = h ∧ w.re ≤ a} := by
  refine Convex.isPreconnected ?_
  have e : {w : ℂ | w.im = h ∧ w.re ≤ a} = {w : ℂ | w.im = h} ∩ {w : ℂ | w.re ≤ a} := rfl
  rw [e]
  exact (convex_hyperplane (f := fun w : ℂ => w.im) Complex.imLm.isLinear h).inter
    (convex_halfSpace_le (f := fun w : ℂ => w.re) Complex.reLm.isLinear a)

theorem isPreconnected_ray_right (a h : ℝ) : IsPreconnected {w : ℂ | w.im = h ∧ a ≤ w.re} := by
  refine Convex.isPreconnected ?_
  have e : {w : ℂ | w.im = h ∧ a ≤ w.re} = {w : ℂ | w.im = h} ∩ {w : ℂ | a ≤ w.re} := rfl
  rw [e]
  exact (convex_hyperplane (f := fun w : ℂ => w.im) Complex.imLm.isLinear h).inter
    (convex_halfSpace_ge (f := fun w : ℂ => w.re) Complex.reLm.isLinear a)

/-- Low points above a real closed set off a compact set are off the compact set. -/
theorem exists_height {K : Set ℂ} (hK : IsCompact K) {S : Set ℝ} (hS : IsClosed S)
    (hd : ∀ x ∈ S, (x : ℂ) ∉ K) : ∃ d > 0, ∀ q : ℂ, |q.im| < d → q.re ∈ S → q ∉ K := by
  have hA : IsClosed {w : ℂ | w.im = 0 ∧ w.re ∈ S} :=
    (isClosed_eq continuous_im continuous_const).inter (hS.preimage continuous_re)
  have hdis : Disjoint K {w : ℂ | w.im = 0 ∧ w.re ∈ S} := by
    refine Set.disjoint_left.2 fun w hw hw' => hd w.re hw'.2 ?_
    rwa [show ((w.re : ℝ) : ℂ) = w from Complex.ext (by simp) (by simp [hw'.1])]
  obtain ⟨d, hd0, hdd⟩ := hdis.exists_thickenings hK hA
  refine ⟨d, hd0, fun q hq hqS hqK => Set.disjoint_left.1 hdd (self_subset_thickening hd0 _ hqK) ?_⟩
  refine mem_thickening_iff.2 ⟨(q.re : ℂ), ⟨by simp, by simpa using hqS⟩, ?_⟩
  rw [dist_eq, show q - (q.re : ℂ) = (q.im : ℂ) * I from Complex.ext (by simp) (by simp)]
  simpa using hq

namespace Arc

variable {γ : ℝ → ℂ} {x₀ : ℝ} (h : Arc γ x₀)
include h

theorem im_nonneg {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 0 ≤ (γ t).im := by
  rcases ht.1.eq_or_lt with h0 | h0
  · rw [← h0, h.zero]; simp
  rcases ht.2.eq_or_lt with h1 | h1
  · rw [h1, h.one]; simp
  · exact (show 0 < (γ t).im from h.mem ⟨h0, h1⟩).le

theorem mem_arc_real {z : ℂ} (hz : z ∈ arc γ) (him : z.im ≤ 0) : z = 0 ∨ z = x₀ := by
  obtain ⟨t, ht, rfl⟩ := hz
  rcases ht.1.eq_or_lt with h0 | h0
  · left; rw [← h0, h.zero]
  rcases ht.2.eq_or_lt with h1 | h1
  · right; rw [h1, h.one]
  · exact absurd (h.mem ⟨h0, h1⟩) (not_lt.2 him)

theorem isCompact_arc : IsCompact (arc γ) := isCompact_Icc.image_of_continuousOn h.cont

theorem zero_mem_arc : (0 : ℂ) ∈ arc γ := ⟨0, ⟨le_rfl, zero_le_one⟩, h.zero⟩

theorem one_mem_arc : (x₀ : ℂ) ∈ arc γ := ⟨1, ⟨zero_le_one, le_rfl⟩, h.one⟩

omit h in
theorem mem_dbl_iff {z : ℂ} : z ∈ dbl γ ↔ z ∈ arc γ ∨ conj z ∈ arc γ := by
  unfold dbl
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨t, ht, rfl⟩; exact ⟨t, ht, by simp⟩
  · rintro ⟨t, ht, e⟩; exact ⟨t, ht, by simp [e]⟩

omit h in
theorem conj_mem_dbl {z : ℂ} : conj z ∈ dbl γ ↔ z ∈ dbl γ := by
  rw [mem_dbl_iff, mem_dbl_iff, conj_conj, or_comm]

theorem mem_dbl_of_im_pos {z : ℂ} (hz : 0 < z.im) : z ∈ dbl γ ↔ z ∈ arc γ := by
  rw [mem_dbl_iff]
  refine or_iff_left fun hc => ?_
  obtain ⟨t, ht, e⟩ := hc
  have := h.im_nonneg ht
  rw [e, conj_im] at this
  linarith

theorem real_mem_dbl {x : ℝ} : (x : ℂ) ∈ dbl γ ↔ x = 0 ∨ x = x₀ := by
  rw [mem_dbl_iff, conj_ofReal, or_self]
  constructor
  · intro hx
    rcases h.mem_arc_real hx (by simp) with e | e
    · left; exact_mod_cast e
    · right; exact_mod_cast e
  · rintro (rfl | rfl)
    · simpa using h.zero_mem_arc
    · exact h.one_mem_arc

theorem isJordan : LQGMetric.JordanMap.IsJordanCurve (dbl γ) := by
  refine isJordanCurve_arc_union (a := 0) (b := x₀) ⟨h.cont, h.inj, h.zero, h.one⟩
    ⟨Complex.continuous_conj.comp_continuousOn h.cont, fun s hs t ht e => h.inj hs ht ?_,
      by simp [h.zero], by simp [h.one]⟩ ?_
  · simpa using congrArg conj e
  · rintro z ⟨hz, ⟨t, ht, rfl⟩⟩
    have h1 := h.im_nonneg ht
    exact h.mem_arc_real hz (by rw [conj_im]; linarith)

theorem isOpen_pocket : IsOpen (pocket γ) := isOpen_jordanIn h.isJordan
theorem isPreconnected_pocket : IsPreconnected (pocket γ) := isPreconnected_jordanIn h.isJordan
theorem isBounded_pocket : IsBounded (pocket γ) := isBounded_jordanIn h.isJordan
theorem nonempty_pocket : (pocket γ).Nonempty := (JordanSides h.isJordan).2.2.2.1
theorem frontier_pocket : frontier (pocket γ) = dbl γ := frontier_jordanIn h.isJordan

theorem conj_mem_pocket {z : ℂ} (hz : z ∈ pocket γ) : conj z ∈ pocket γ := by
  have hzJ : conj z ∉ dbl γ := fun hc => hz.1 (conj_mem_dbl.1 hc)
  refine (mem_jordanIn_or_mem_jordanOut hzJ).resolve_right fun hout => ?_
  have hsub : (conj '' jordanOut (dbl γ)) ⊆ jordanOut (dbl γ) := by
    refine subset_jordanOut_of_not_isBounded
      ((isPreconnected_jordanOut h.isJordan).image _ Complex.continuous_conj.continuousOn) ?_ ?_
    · rintro _ ⟨w, hw, rfl⟩ hc
      exact hw.1 (conj_mem_dbl.1 hc)
    · intro hb
      refine (JordanSides h.isJordan).2.2.2.2.2.2.1 ?_
      obtain ⟨R, hR⟩ := hb.subset_closedBall 0
      refine isBounded_closedBall (x := (0 : ℂ)) (r := R) |>.subset fun w hw => ?_
      have := hR ⟨w, hw, rfl⟩
      simpa using this
  have h1 := hsub ⟨conj z, hout, rfl⟩
  rw [conj_conj] at h1
  exact Set.disjoint_left.1 (disjoint_jordanIn_jordanOut _) hz h1

/-- Real points left of `0` and right of `x₀` are outside. -/
theorem real_mem_out {x : ℝ} (hx : x < 0 ∨ x₀ < x) : (x : ℂ) ∈ jordanOut (dbl γ) := by
  rcases hx with hx | hx
  · refine subset_jordanOut_of_not_isBounded (isPreconnected_ray_left x 0) ?_
      (not_isBounded_ray_left x 0) ⟨by simp, by simp⟩
    rintro w ⟨hw0, hw⟩ hc
    rw [show w = ((w.re : ℝ) : ℂ) from Complex.ext (by simp) (by simp [hw0]), h.real_mem_dbl] at hc
    rcases hc with hc | hc <;> linarith [h.pos]
  · refine subset_jordanOut_of_not_isBounded (isPreconnected_ray_right x 0) ?_
      (not_isBounded_ray_right x 0) ⟨by simp, by simp⟩
    rintro w ⟨hw0, hw⟩ hc
    rw [show w = ((w.re : ℝ) : ℂ) from Complex.ext (by simp) (by simp [hw0]), h.real_mem_dbl] at hc
    rcases hc with hc | hc <;> linarith [h.pos]

theorem real_mem_pocket {x : ℝ} : (x : ℂ) ∈ pocket γ ↔ x ∈ Ioo 0 x₀ := by
  constructor
  · intro hx
    have h1 : ¬ (x < 0 ∨ x₀ < x) := fun hc =>
      Set.disjoint_left.1 (disjoint_jordanIn_jordanOut _) hx (h.real_mem_out hc)
    have h2 : ¬ (x = 0 ∨ x = x₀) := fun hc => hx.1 (h.real_mem_dbl.2 hc)
    push Not at h1 h2
    exact ⟨lt_of_le_of_ne h1.1 (Ne.symm h2.1), lt_of_le_of_ne h1.2 h2.2⟩
  · intro hx
    set S : Set ℂ := (fun y : ℝ => (y : ℂ)) '' Ioo 0 x₀ with hS
    have hSc : IsPreconnected S := isPreconnected_Ioo.image _ continuous_ofReal.continuousOn
    have hSJ : Disjoint S (dbl γ) := by
      refine Set.disjoint_left.2 ?_
      rintro _ ⟨y, hy, rfl⟩ hc
      rcases h.real_mem_dbl.1 hc with e | e <;> linarith [hy.1, hy.2]
    rcases IsPreconnected.subset_jordanIn_or_subset_jordanOut h.isJordan hSc hSJ with hin | hout
    · exact hin ⟨x, hx, rfl⟩
    exfalso
    -- the pocket misses the real line, so it lies on one side: impossible by symmetry
    have hreal : ∀ y : ℝ, (y : ℂ) ∉ pocket γ := by
      intro y hy
      have hy' : ¬ (y < 0 ∨ x₀ < y) := fun hc =>
        Set.disjoint_left.1 (disjoint_jordanIn_jordanOut _) hy (h.real_mem_out hc)
      have h2 : ¬ (y = 0 ∨ y = x₀) := fun hc => hy.1 (h.real_mem_dbl.2 hc)
      push Not at hy' h2
      exact Set.disjoint_left.1 (disjoint_jordanIn_jordanOut _) hy
        (hout ⟨y, ⟨lt_of_le_of_ne hy'.1 (Ne.symm h2.1), lt_of_le_of_ne hy'.2 h2.2⟩, rfl⟩)
    obtain ⟨z, hz⟩ := h.nonempty_pocket
    have hz' := h.conj_mem_pocket hz
    have hsub : pocket γ ⊆ {w | w.im < 0} ∪ {w | 0 < w.im} := by
      intro w hw
      rcases lt_trichotomy w.im 0 with hl | hl | hl
      · exact Or.inl hl
      · exact absurd hw (by
          rw [show w = ((w.re : ℝ) : ℂ) from Complex.ext (by simp) (by simp [hl])]
          exact hreal _)
      · exact Or.inr hl
    have hone := IsPreconnected.subset_or_subset (isOpen_lt continuous_im continuous_const)
      (isOpen_lt continuous_const continuous_im)
      (Set.disjoint_left.2 fun w (h1 : w.im < 0) (h2 : 0 < w.im) => absurd h1 (not_lt.2 h2.le))
      hsub h.isPreconnected_pocket
    rcases hone with ho | ho
    · have a1 : z.im < 0 := ho hz
      have a2 : (conj z).im < 0 := ho hz'
      rw [conj_im] at a2; linarith
    · have a1 : 0 < z.im := ho hz
      have a2 : 0 < (conj z).im := ho hz'
      rw [conj_im] at a2; linarith

/-- **The filled hull of the crosscut**. -/
theorem fillH_eq : fillH (arc γ) = γ '' Ioo 0 1 ∪ pocket γ ∩ H := by
  have hcl : closure (arc γ) = arc γ := h.isCompact_arc.isClosed.closure_eq
  have hopen : IsOpen (H \ arc γ) := QuantumZipper.isOpen_H.sdiff h.isCompact_arc.isClosed
  have hsubJ : H \ arc γ ⊆ (dbl γ)ᶜ := fun w hw hc => hw.2 ((h.mem_dbl_of_im_pos hw.1).1 hc)
  ext z
  constructor
  · rintro ⟨hzH, hz⟩
    rw [hcl] at hz
    by_cases hza : z ∈ arc γ
    · left
      obtain ⟨t, ht, rfl⟩ := hza
      have hpos : 0 < (γ t).im := hzH
      refine ⟨t, ⟨lt_of_le_of_ne ht.1 fun e => ?_, lt_of_le_of_ne ht.2 fun e => ?_⟩, rfl⟩
      · rw [← e, h.zero] at hpos; simp at hpos
      · rw [e, h.one] at hpos; simp at hpos
    right
    refine ⟨?_, hzH⟩
    have hb := hz.resolve_left hza
    set C := connectedComponentIn (H \ arc γ) z with hC
    have hzC : z ∈ C := mem_connectedComponentIn ⟨hzH, hza⟩
    have hCsub : C ⊆ H \ arc γ := connectedComponentIn_subset _ _
    refine (mem_jordanIn_or_mem_jordanOut (hsubJ ⟨hzH, hza⟩)).resolve_right fun hout => ?_
    have hsub : jordanOut (dbl γ) ⊆ C := by
      refine (isPreconnected_jordanOut h.isJordan).subset_of_closure_inter_subset
        hopen.connectedComponentIn ⟨z, hout, hzC⟩ ?_
      rintro p ⟨hpC, hpO⟩
      have him : 0 ≤ p.im :=
        (closure_minimal (fun w hw => (show (0 : ℝ) < w.im from (hCsub hw).1).le)
          (isClosed_le continuous_const continuous_im)) hpC
      have hpJ : p ∉ dbl γ := hpO.1
      rcases him.lt_or_eq with hpos | h0
      · have hpU : p ∈ H \ arc γ := ⟨hpos, fun hc => hpJ ((h.mem_dbl_of_im_pos hpos).2 hc)⟩
        obtain ⟨q, hqC', hqC⟩ := mem_closure_iff.1 hpC _ hopen.connectedComponentIn
          (mem_connectedComponentIn hpU)
        rw [hC, connectedComponentIn_eq hqC, ← connectedComponentIn_eq hqC']
        exact mem_connectedComponentIn hpU
      exfalso
      have hpr : p = ((p.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [← h0])
      have hcases : p.re < 0 ∨ x₀ < p.re := by
        by_contra hc
        push Not at hc
        have h2 : ¬ (p.re = 0 ∨ p.re = x₀) := fun hc' => hpJ (by
          rw [hpr]; exact h.real_mem_dbl.2 hc')
        push Not at h2
        refine Set.disjoint_left.1 (disjoint_jordanIn_jordanOut _) ?_ hpO
        rw [hpr]
        exact h.real_mem_pocket.2 ⟨lt_of_le_of_ne hc.1 (Ne.symm h2.1), lt_of_le_of_ne hc.2 h2.2⟩
      rcases hcases with hlt | hgt
      · obtain ⟨d, hd, hoff⟩ := exists_height h.isCompact_arc (isClosed_Iic (a := p.re / 2))
          fun x (hx : x ≤ p.re / 2) hc => by
            rcases h.mem_arc_real hc (by simp) with e | e
            · have : x = 0 := by exact_mod_cast e
              linarith
            · have : x = x₀ := by exact_mod_cast e
              linarith [h.pos]
        obtain ⟨q, hqC, hqd⟩ := Metric.mem_closure_iff.1 hpC (min d (-p.re / 2))
          (lt_min hd (by linarith))
        rw [dist_comm, dist_eq] at hqd
        have h1 := (abs_re_le_norm (q - p)).trans_lt (hqd.trans_le (min_le_right _ _))
        have h2 := (abs_im_le_norm (q - p)).trans_lt (hqd.trans_le (min_le_left _ _))
        rw [sub_re] at h1
        rw [sub_im, ← h0, sub_zero] at h2
        have h3 := (abs_lt.1 h1).2
        have hray : {w : ℂ | w.im = q.im ∧ w.re ≤ q.re} ⊆ C := by
          rw [hC, connectedComponentIn_eq hqC]
          refine (isPreconnected_ray_left _ _).subset_connectedComponentIn ⟨rfl, le_rfl⟩ ?_
          rintro w ⟨hw1, hw2⟩
          refine ⟨?_, hoff w (by rw [hw1]; exact h2) (show w.re ≤ p.re / 2 by linarith)⟩
          show 0 < w.im
          rw [hw1]; exact (hCsub hqC).1
        exact not_isBounded_ray_left _ _ (hb.subset hray)
      · obtain ⟨d, hd, hoff⟩ := exists_height h.isCompact_arc
          (isClosed_Ici (a := (p.re + x₀) / 2)) fun x (hx : (p.re + x₀) / 2 ≤ x) hc => by
            rcases h.mem_arc_real hc (by simp) with e | e
            · have : x = 0 := by exact_mod_cast e
              linarith [h.pos]
            · have : x = x₀ := by exact_mod_cast e
              linarith
        obtain ⟨q, hqC, hqd⟩ := Metric.mem_closure_iff.1 hpC (min d ((p.re - x₀) / 2))
          (lt_min hd (by linarith))
        rw [dist_comm, dist_eq] at hqd
        have h1 := (abs_re_le_norm (q - p)).trans_lt (hqd.trans_le (min_le_right _ _))
        have h2 := (abs_im_le_norm (q - p)).trans_lt (hqd.trans_le (min_le_left _ _))
        rw [sub_re] at h1
        rw [sub_im, ← h0, sub_zero] at h2
        have h3 := (abs_lt.1 h1).1
        have hray : {w : ℂ | w.im = q.im ∧ q.re ≤ w.re} ⊆ C := by
          rw [hC, connectedComponentIn_eq hqC]
          refine (isPreconnected_ray_right _ _).subset_connectedComponentIn ⟨rfl, le_rfl⟩ ?_
          rintro w ⟨hw1, hw2⟩
          refine ⟨?_, hoff w (by rw [hw1]; exact h2) (show (p.re + x₀) / 2 ≤ w.re by linarith)⟩
          show 0 < w.im
          rw [hw1]; exact (hCsub hqC).1
        exact not_isBounded_ray_right _ _ (hb.subset hray)
    exact (JordanSides h.isJordan).2.2.2.2.2.2.1 (hb.subset hsub)
  · rintro (⟨t, ht, rfl⟩ | ⟨hzD, hzH⟩)
    · exact ⟨h.mem ht, Or.inl (subset_closure ⟨t, Ioo_subset_Icc_self ht, rfl⟩)⟩
    · refine ⟨hzH, Or.inr ?_⟩
      rw [hcl]
      have hza : z ∉ arc γ := fun hc => hzD.1 (Or.inl hc)
      refine h.isBounded_pocket.subset (IsPreconnected.subset_jordanIn h.isJordan
        isPreconnected_connectedComponentIn (Set.disjoint_left.2 fun w hw hc => ?_)
        ⟨z, mem_connectedComponentIn ⟨hzH, hza⟩, hzD⟩)
      exact hsubJ (connectedComponentIn_subset _ _ hw) hc

end Arc

end IGBlueprint.Lib.N5_4Fin
