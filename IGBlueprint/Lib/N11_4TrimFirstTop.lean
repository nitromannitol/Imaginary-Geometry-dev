import IGBlueprint.Lib.N7_4ShieldUniq
import IGBlueprint.Lib.N4_5B
import QuantumZipper.Proofs.Complex.TopoJaniszewski

/-!
# Separation in the half plane (node 11.4, chart of the first part)

Janiszewski's theorem moved to the upper half plane: two closed sets whose common points hang,
by connected pieces of the common part, on the outside of the half plane.
-/

namespace IGBlueprint.Lib.N11_4

open Set Filter Topology Metric Complex
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N7_4

/-- The inverse of the Cayley map on the closed half plane. -/
noncomputable def diskOf (x : Sph) : ℂ := x.elim 1 (fun v => (v - I) / (v + I))

theorem diskOf_im_nonneg {v : ℂ} (h : pt v ∈ closure half) : 0 ≤ v.im := by
  by_contra hw
  have hopen : IsOpen (pt '' {z : ℂ | z.im < 0}) :=
    OnePoint.isOpenEmbedding_coe.isOpenMap _ (isOpen_lt Complex.continuous_im continuous_const)
  obtain ⟨q, ⟨a, ha, haq⟩, b, hb, hbq⟩ :=
    mem_closure_iff.1 h _ hopen ⟨v, lt_of_not_ge hw, rfl⟩
  have e : b = a := OnePoint.coe_injective (hbq.trans haq.symm)
  have hb' : 0 < b.im := hb
  have ha' : a.im < 0 := ha
  rw [e] at hb'
  linarith

theorem diskOf_add_ne {v : ℂ} (hv : 0 ≤ v.im) : v + I ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  simp at this
  linarith

theorem diskOf_cayley (w : ℂ) : diskOf (cayley w) = w := by
  unfold cayley
  split_ifs with h
  · rw [h]; rfl
  · have h1 : (1 : ℂ) - w ≠ 0 := sub_ne_zero.2 (Ne.symm h)
    show (cayleyℂ w - I) / (cayleyℂ w + I) = w
    have a : cayleyℂ w - I = 2 * I * w / (1 - w) := by unfold cayleyℂ; field_simp; ring
    have b : cayleyℂ w + I = 2 * I / (1 - w) := by unfold cayleyℂ; field_simp; ring
    rw [a, b]; field_simp

theorem cayley_diskOf {p : Sph} (hp : p ∈ closure half) : cayley (diskOf p) = p := by
  induction p using OnePoint.rec with
  | infty => exact if_pos rfl
  | coe v =>
    have hv : 0 ≤ v.im := diskOf_im_nonneg hp
    have h0 := diskOf_add_ne hv
    have h1 : (v - I) / (v + I) ≠ 1 := by
      intro h
      rw [div_eq_one_iff_eq h0] at h
      have := congrArg Complex.im h
      simp at this
      linarith
    show cayley ((v - I) / (v + I)) = pt v
    rw [cayley, if_neg h1]
    congr 1
    have a : 1 - (v - I) / (v + I) = 2 * I / (v + I) := by field_simp; ring
    have b : 1 + (v - I) / (v + I) = 2 * v / (v + I) := by field_simp; ring
    unfold cayleyℂ
    rw [a, b]; field_simp

theorem norm_diskOf_le {p : Sph} (hp : p ∈ closure half) : ‖diskOf p‖ ≤ 1 := by
  induction p using OnePoint.rec with
  | infty => simp [diskOf]
  | coe v =>
    have hv : 0 ≤ v.im := diskOf_im_nonneg hp
    have h0 := diskOf_add_ne hv
    show ‖(v - I) / (v + I)‖ ≤ 1
    rw [norm_div, div_le_one (norm_pos_iff.2 h0)]
    have h : Complex.normSq (v - I) ≤ Complex.normSq (v + I) := by
      simp only [Complex.normSq_apply, sub_re, add_re, sub_im, add_im, I_re, I_im]
      nlinarith
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at h
    nlinarith [norm_nonneg (v - I), norm_nonneg (v + I)]

theorem norm_diskOf_lt {p : Sph} (hp : p ∈ half) : ‖diskOf p‖ < 1 := by
  obtain ⟨v, hv, rfl⟩ := hp
  have hv' : 0 < v.im := hv
  have h0 := diskOf_add_ne hv'.le
  show ‖(v - I) / (v + I)‖ < 1
  rw [norm_div, div_lt_one (norm_pos_iff.2 h0)]
  have h : Complex.normSq (v - I) < Complex.normSq (v + I) := by
    simp only [Complex.normSq_apply, sub_re, add_re, sub_im, add_im, I_re, I_im]
    nlinarith
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at h
  nlinarith [norm_nonneg (v - I), norm_nonneg (v + I)]

theorem one_le_norm_diskOf {p : Sph} (hp : p ∈ closure half) (h : p ∉ half) : 1 ≤ ‖diskOf p‖ := by
  by_contra hc
  exact h (cayley_diskOf hp ▸ cayley_mapsTo_half (lt_of_not_ge hc))

theorem continuousOn_diskOf : ContinuousOn diskOf (closure half) := by
  rw [continuousOn_iff_isClosed]
  intro t ht
  refine ⟨cayley '' (closedBall 0 1 ∩ t), ?_, ?_⟩
  · exact (((isCompact_closedBall _ _).inter_right ht).image_of_continuousOn
      (continuousOn_cayley.mono inter_subset_left)).isClosed
  · ext p
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨_, ⟨mem_closedBall_zero_iff.2 (norm_diskOf_le h2), h1⟩, cayley_diskOf h2⟩, h2⟩
    · rintro ⟨⟨w, hw, rfl⟩, h2⟩
      refine ⟨?_, h2⟩
      show diskOf (cayley w) ∈ t
      rw [diskOf_cayley]; exact hw.2

theorem ann_preconnected : IsPreconnected (closedBall (0 : ℂ) 2 \ ball 0 1) := by
  have h : closedBall (0 : ℂ) 2 \ ball 0 1 =
      (fun p : ℝ × ℝ => (p.1 : ℂ) * Complex.exp (p.2 * I)) '' (Icc 1 2 ×ˢ univ) := by
    ext z
    simp only [mem_diff, mem_closedBall_zero_iff, mem_ball_zero_iff, not_lt, mem_image, mem_prod,
      mem_Icc, mem_univ, and_true, Prod.exists]
    constructor
    · rintro ⟨h2, h1⟩
      exact ⟨‖z‖, z.arg, ⟨h1, h2⟩, Complex.norm_mul_exp_arg_mul_I z⟩
    · rintro ⟨r, θ, ⟨h1, h2⟩, rfl⟩
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by linarith)]
      exact ⟨h2, h1⟩
  rw [h]
  exact ((isPreconnected_Icc).prod isPreconnected_univ).image _ (by fun_prop)

/-- Janiszewski in the half plane.  Every common point of `A` and `B` in the half plane lies on a
connected common piece that reaches the outside of the half plane. -/
theorem janis_half {A B : Set Sph} (hA : IsClosed A) (hB : IsClosed B)
    (hAB : ∀ p ∈ A ∩ B ∩ half, ∃ C : Set Sph, IsPreconnected C ∧ p ∈ C ∧ C ⊆ A ∩ B ∧
      C ⊆ closure half ∧ (C \ half).Nonempty)
    {u v : Sph} (hu : u ∈ half \ (A ∪ B)) (h1 : v ∈ connectedComponentIn (half \ A) u)
    (h2 : v ∈ connectedComponentIn (half \ B) u) :
    v ∈ connectedComponentIn (half \ (A ∪ B)) u := by
  let K : Set Sph → Set ℂ := fun X => closedBall 0 2 \ (ball 0 1 ∩ cayley ⁻¹' Xᶜ)
  have hK : ∀ X, IsClosed X → IsCompact (K X) := fun X hX =>
    (isCompact_closedBall _ _).diff
      ((continuousOn_cayley.mono ball_subset_closedBall).isOpen_inter_preimage isOpen_ball
        hX.isOpen_compl)
  have hunion : K A ∪ K B = K (A ∪ B) := by
    ext z
    simp only [K, mem_union, mem_diff, mem_inter_iff, mem_preimage, mem_compl_iff]
    tauto
  have hinter : K A ∩ K B = K (A ∩ B) := by
    ext z
    simp only [K, mem_inter_iff, mem_diff, mem_preimage, mem_compl_iff]
    tauto
  have hnot : ∀ X, ∀ p ∈ half \ X, diskOf p ∉ K X := fun X p hp h =>
    h.2 ⟨mem_ball_zero_iff.2 (norm_diskOf_lt hp.1), by
      rw [mem_preimage, cayley_diskOf (subset_closure hp.1)]; exact hp.2⟩
  have hann : closedBall (0 : ℂ) 2 \ ball 0 1 ⊆ K (A ∩ B) := fun z hz => ⟨hz.1, fun h => hz.2 h.1⟩
  have h2mem : (2 : ℂ) ∈ closedBall (0 : ℂ) 2 \ ball 0 1 := by
    simp [mem_closedBall_zero_iff, mem_ball_zero_iff]
  have hpre : IsPreconnected (K A ∩ K B) := by
    rw [hinter]
    refine isPreconnected_of_forall 2 fun z hz => ?_
    by_cases hz1 : z ∈ ball (0 : ℂ) 1
    · have hzh : cayley z ∈ half := cayley_mapsTo_half (mem_ball_zero_iff.1 hz1)
      have hzAB : cayley z ∈ A ∩ B := by
        by_contra hc
        exact hz.2 ⟨hz1, hc⟩
      obtain ⟨C, hC, hpC, hCAB, hCh, q, hqC, hq⟩ := hAB _ ⟨hzAB, hzh⟩
      have hCK : diskOf '' C ⊆ K (A ∩ B) := by
        rintro _ ⟨r, hr, rfl⟩
        refine ⟨mem_closedBall_zero_iff.2 ((norm_diskOf_le (hCh hr)).trans one_le_two), ?_⟩
        rintro ⟨-, h⟩
        rw [mem_preimage, cayley_diskOf (hCh hr)] at h
        exact h (hCAB hr)
      have hq1 : diskOf q ∈ closedBall (0 : ℂ) 2 \ ball 0 1 :=
        ⟨mem_closedBall_zero_iff.2 ((norm_diskOf_le (hCh hqC)).trans one_le_two),
          fun h => not_lt.2 (one_le_norm_diskOf (hCh hqC) hq) (mem_ball_zero_iff.1 h)⟩
      refine ⟨diskOf '' C ∪ (closedBall (0 : ℂ) 2 \ ball 0 1), union_subset hCK hann,
        Or.inr h2mem, Or.inl ⟨_, hpC, diskOf_cayley z⟩, ?_⟩
      exact IsPreconnected.union (diskOf q) ⟨q, hqC, rfl⟩ hq1
        (hC.image _ (continuousOn_diskOf.mono hCh)) ann_preconnected
    · exact ⟨_, hann, h2mem, ⟨hz.1, hz1⟩, ann_preconnected⟩
  have hmove : ∀ X, v ∈ connectedComponentIn (half \ X) u → u ∈ half \ X →
      diskOf v ∈ connectedComponentIn (K X)ᶜ (diskOf u) := by
    intro X hv huX
    refine (IsPreconnected.subset_connectedComponentIn
      (isPreconnected_connectedComponentIn.image diskOf (continuousOn_diskOf.mono
        ((connectedComponentIn_subset _ _).trans (diff_subset.trans subset_closure))))
      ⟨u, mem_connectedComponentIn huX, rfl⟩ ?_) ⟨v, hv, rfl⟩
    rintro _ ⟨r, hr, rfl⟩
    exact hnot X r (connectedComponentIn_subset _ _ hr)
  have huA : u ∈ half \ A := ⟨hu.1, fun h => hu.2 (Or.inl h)⟩
  have huB : u ∈ half \ B := ⟨hu.1, fun h => hu.2 (Or.inr h)⟩
  have hvA := connectedComponentIn_subset _ _ h1
  have hvB := connectedComponentIn_subset _ _ h2
  have hna : diskOf u ∉ K A ∪ K B := by rw [hunion]; exact hnot _ u hu
  have hnb : diskOf v ∉ K A ∪ K B := by
    rw [hunion]
    exact hnot _ v ⟨hvA.1, fun h => h.elim hvA.2 hvB.2⟩
  have key := QuantumZipper.CA.Topo.janiszewski (hK A hA) (hK B hB) hpre hna hnb
    (hmove A h1 huA) (hmove B h2 huB)
  set S := connectedComponentIn (K A ∪ K B)ᶜ (diskOf u) with hS
  have haS : diskOf u ∈ S := mem_connectedComponentIn hna
  have hSsub : ∀ z ∈ S, z ∉ K (A ∪ B) := fun z hz => by
    rw [← hunion]; exact connectedComponentIn_subset _ _ hz
  have hSball : S ⊆ ball 0 1 := by
    refine isPreconnected_connectedComponentIn.subset_left_of_subset_union isOpen_ball
      (isClosed_closedBall (x := (0 : ℂ)) (ε := 2)).isOpen_compl ?_ ?_
      ⟨_, haS, mem_ball_zero_iff.2 (norm_diskOf_lt hu.1)⟩
    · exact disjoint_compl_right_iff_subset.2
        (ball_subset_closedBall.trans (closedBall_subset_closedBall one_le_two))
    · intro z hz
      by_cases h : z ∈ closedBall (0 : ℂ) 2
      · left
        by_contra hc
        exact hSsub z hz ⟨h, fun h' => hc h'.1⟩
      · exact Or.inr h
  have himg : cayley '' S ⊆ half \ (A ∪ B) := by
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨cayley_mapsTo_half (mem_ball_zero_iff.1 (hSball hz)), fun h => ?_⟩
    exact hSsub z hz ⟨ball_subset_closedBall.trans (closedBall_subset_closedBall one_le_two)
      (hSball hz), fun h' => h'.2 h⟩
  have := (isPreconnected_connectedComponentIn.image cayley
    (continuousOn_cayley.mono (hSball.trans ball_subset_closedBall))).subset_connectedComponentIn
    (x := u) ⟨_, haS, cayley_diskOf (subset_closure hu.1)⟩ himg
  exact this ⟨_, key, cayley_diskOf (subset_closure hvA.1)⟩

/-- A curve starting outside the half plane hangs: each of its points in the half plane is joined,
inside the trace and the closed half plane, to the outside. -/
theorem curve_hang {c : Curve} (hcont : Continuous c.run) (h0 : c.run 0 ∉ half) {p : Sph}
    (hp : p ∈ c.trace) (hph : p ∈ half) :
    ∃ C : Set Sph, IsPreconnected C ∧ p ∈ C ∧ C ⊆ c.trace ∧ C ⊆ closure half ∧
      (C \ half).Nonempty := by
  obtain ⟨t, ht, rfl⟩ := hp
  have hho : IsOpen half :=
    OnePoint.isOpenEmbedding_coe.isOpenMap _ (isOpen_lt continuous_const Complex.continuous_im)
  set E := Icc (0 : ℝ) t ∩ c.run ⁻¹' halfᶜ with hE
  have hEc : IsCompact E := isCompact_Icc.inter_right (hho.isClosed_compl.preimage hcont)
  obtain ⟨τ, hτ, hmax⟩ := hEc.exists_isGreatest ⟨0, ⟨le_rfl, ht.1⟩, h0⟩
  have hτt : τ < t := lt_of_le_of_ne hτ.1.2 (fun e => hτ.2 (e ▸ hph))
  have hIoc : ∀ s ∈ Ioc τ t, c.run s ∈ half := by
    intro s hs
    by_contra h
    exact absurd (hmax ⟨⟨hτ.1.1.trans hs.1.le, hs.2⟩, h⟩) (not_le.2 hs.1)
  refine ⟨c.run '' Icc τ t, isPreconnected_Icc.image _ hcont.continuousOn,
    ⟨t, ⟨hτt.le, le_rfl⟩, rfl⟩, ?_, ?_, c.run τ, ⟨τ, ⟨le_rfl, hτt.le⟩, rfl⟩, hτ.2⟩
  · rintro _ ⟨s, hs, rfl⟩
    exact ⟨s, ⟨hτ.1.1.trans hs.1, hs.2.trans ht.2⟩, rfl⟩
  · rw [← closure_Ioc hτt.ne]
    refine (image_closure_subset_closure_image hcont).trans (closure_mono ?_)
    rintro _ ⟨s, hs, rfl⟩
    exact hIoc s hs

end IGBlueprint.Lib.N11_4
